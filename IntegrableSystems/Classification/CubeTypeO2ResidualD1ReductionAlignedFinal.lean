module

public import IntegrableSystems.Classification.CubeTypeO2ResidualD1ReductionAlignedHigher
public import IntegrableSystems.Classification.CubeTypeO2ResidualD1Reduction
public import IntegrableSystems.Classification.CubeTypeO2ResidualD1Reduction13

/-!
# Alternating D1 Higher Jets: Proposition 25.1, Aligned Block Jet, and `D1BinaryAffineToAlternatingJet`

Notes: `docs/conjectures/o2-rds-astra.md` §§25, 27.

This module completes the affine-binary D1 higher-jet reduction from Proposition 24.1
(`CubeTypeO2ResidualD1ReductionAlignedHigher`) all the way to `AlternatingD1AlignedJet` and
`D1BinaryAffineToAlternatingJet`:

1. **Order-5 jet ring `Jet5 L ≅ L[ε]/(ε⁶)`** and the degree-5 cleared GA identity (25.3):
   `w_u a_k - w_k a_u = κ (ℓ_u - ℓ_k) a_u a_k`
   using `W = B + (κ (X 1 - X 2 + X 3) + c) A`, whose 0th, 1st, and 2nd derivatives at `μ`
   all vanish identically by Proposition 24.1.
2. **Tangent identities (§25.1–§25.2)**:
   `∂_E N = 0`, `∂_F N = 0`, `N_mat 3 3 = N_mat 4 4 = N_mat 5 5 = 0`, and uniform-left
   translation invariance of `A₂|_H` and `W₃|_H`.
3. **Lemma 25.2 and Proposition 25.1 (`affine_binary_alternating_N_eq_lambda_h`)**:
   unconditionally from `G 3 = G 4 = G 5 = 0`, all four composed quadratic pivots `a_u` vanish,
   `N` is pair-independent (`N_mat i j = 0` for `j ∈ {3, 4, 5}`), and `N = λ (X₁ - X₂)(X₂ - X₃)`
   (in particular `N_mat 0 0 = 0`, `N_mat 2 2 = 0`, `N_mat 0 2 = 0`).
4. **One-sided aligned block jet (`alternatingBlockJet_alignEquiv_of_level2_vanish`)**:
   proves `AlternatingBlockJet (alignEquiv hκ c R)` directly from `G = ![κ, -κ, κ, 0, 0, 0]`
   and Proposition 25.1 (without needing §26!).
5. **Two-sided aligned jet and `D1BinaryAffineToAlternatingJet` consumer**:
   transports affine-binary D1 along `revPoly R` (`(κ, c) ↦ (κ⁻¹, -c / κ)`), proves
   `AlternatingD1AlignedJet (alignEquiv hκ c R)` from the two one-sided `AlternatingBlockJet`s,
   and discharges `D1BinaryAffineToAlternatingJet K` from the single explicit level-2 vanishing
   hypothesis `D1BinaryLevel2VanishHyp K` (Theorem 99.5 + §21.1).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ResidualD1ReductionAlignedFinal

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.CornerReversal
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2Residual
open IntegrableSystems.CubeType.O2ResidualPivot
open IntegrableSystems.CubeType.O2ResidualWeightedCube
open IntegrableSystems.CubeType.O2ResidualJacobianRational
open IntegrableSystems.CubeType.O2ResidualD1Reduction
open IntegrableSystems.CubeType.O2ResidualD1ReductionAligned
open IntegrableSystems.CubeType.O2ResidualD1ReductionAlignedHigher
open IntegrableSystems.CubeType.O2ConjS
open IntegrableSystems.CubeType.O2ConjS2
open IntegrableSystems.CubeType.O2ConjSInfra

noncomputable section

/-! ## Section 1: Order-5 truncated power series ring `Jet5 L ≅ L[ε]/(ε⁶)` -/

/-- Truncated power series `c0 + c1 ε + c2 ε² + c3 ε³ + c4 ε⁴ + c5 ε⁵ (mod ε⁶)` over a commutative ring `L`. -/
@[ext]
structure Jet5 (L : Type*) where
  c0 : L
  c1 : L
  c2 : L
  c3 : L
  c4 : L
  c5 : L

namespace Jet5

variable {L : Type*} [CommRing L]

instance : Zero (Jet5 L) := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
instance : One (Jet5 L) := ⟨⟨1, 0, 0, 0, 0, 0⟩⟩
instance : Add (Jet5 L) := ⟨fun x y =>
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3, x.c4 + y.c4, x.c5 + y.c5⟩⟩
instance : Neg (Jet5 L) := ⟨fun x => ⟨-x.c0, -x.c1, -x.c2, -x.c3, -x.c4, -x.c5⟩⟩
instance : Sub (Jet5 L) := ⟨fun x y =>
  ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3, x.c4 - y.c4, x.c5 - y.c5⟩⟩
instance : Mul (Jet5 L) := ⟨fun x y =>
  ⟨x.c0 * y.c0,
   x.c0 * y.c1 + x.c1 * y.c0,
   x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0,
   x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0,
   x.c0 * y.c4 + x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1 + x.c4 * y.c0,
   x.c0 * y.c5 + x.c1 * y.c4 + x.c2 * y.c3 + x.c3 * y.c2 + x.c4 * y.c1 + x.c5 * y.c0⟩⟩

@[simp] lemma zero_c0 : (0 : Jet5 L).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : Jet5 L).c1 = 0 := rfl
@[simp] lemma zero_c2 : (0 : Jet5 L).c2 = 0 := rfl
@[simp] lemma zero_c3 : (0 : Jet5 L).c3 = 0 := rfl
@[simp] lemma zero_c4 : (0 : Jet5 L).c4 = 0 := rfl
@[simp] lemma zero_c5 : (0 : Jet5 L).c5 = 0 := rfl
@[simp] lemma one_c0 : (1 : Jet5 L).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : Jet5 L).c1 = 0 := rfl
@[simp] lemma one_c2 : (1 : Jet5 L).c2 = 0 := rfl
@[simp] lemma one_c3 : (1 : Jet5 L).c3 = 0 := rfl
@[simp] lemma one_c4 : (1 : Jet5 L).c4 = 0 := rfl
@[simp] lemma one_c5 : (1 : Jet5 L).c5 = 0 := rfl
@[simp] lemma add_c0 (x y : Jet5 L) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] lemma add_c1 (x y : Jet5 L) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] lemma add_c2 (x y : Jet5 L) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] lemma add_c3 (x y : Jet5 L) : (x + y).c3 = x.c3 + y.c3 := rfl
@[simp] lemma add_c4 (x y : Jet5 L) : (x + y).c4 = x.c4 + y.c4 := rfl
@[simp] lemma add_c5 (x y : Jet5 L) : (x + y).c5 = x.c5 + y.c5 := rfl
@[simp] lemma neg_c0 (x : Jet5 L) : (-x).c0 = -x.c0 := rfl
@[simp] lemma neg_c1 (x : Jet5 L) : (-x).c1 = -x.c1 := rfl
@[simp] lemma neg_c2 (x : Jet5 L) : (-x).c2 = -x.c2 := rfl
@[simp] lemma neg_c3 (x : Jet5 L) : (-x).c3 = -x.c3 := rfl
@[simp] lemma neg_c4 (x : Jet5 L) : (-x).c4 = -x.c4 := rfl
@[simp] lemma neg_c5 (x : Jet5 L) : (-x).c5 = -x.c5 := rfl
@[simp] lemma sub_c0 (x y : Jet5 L) : (x - y).c0 = x.c0 - y.c0 := rfl
@[simp] lemma sub_c1 (x y : Jet5 L) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp] lemma sub_c2 (x y : Jet5 L) : (x - y).c2 = x.c2 - y.c2 := rfl
@[simp] lemma sub_c3 (x y : Jet5 L) : (x - y).c3 = x.c3 - y.c3 := rfl
@[simp] lemma sub_c4 (x y : Jet5 L) : (x - y).c4 = x.c4 - y.c4 := rfl
@[simp] lemma sub_c5 (x y : Jet5 L) : (x - y).c5 = x.c5 - y.c5 := rfl
@[simp] lemma mul_c0 (x y : Jet5 L) : (x * y).c0 = x.c0 * y.c0 := rfl
@[simp] lemma mul_c1 (x y : Jet5 L) : (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 := rfl
@[simp] lemma mul_c2 (x y : Jet5 L) : (x * y).c2 = x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 := rfl
@[simp] lemma mul_c3 (x y : Jet5 L) :
    (x * y).c3 = x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0 := rfl
@[simp] lemma mul_c4 (x y : Jet5 L) :
    (x * y).c4 = x.c0 * y.c4 + x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1 + x.c4 * y.c0 := rfl
@[simp] lemma mul_c5 (x y : Jet5 L) :
    (x * y).c5 = x.c0 * y.c5 + x.c1 * y.c4 + x.c2 * y.c3 + x.c3 * y.c2 + x.c4 * y.c1 + x.c5 * y.c0 := rfl

instance : CommRing (Jet5 L) where
  add := (· + ·)
  add_assoc a b c := by ext <;> simp <;> ring
  zero := 0
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  neg_add_cancel a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul := (· * ·)
  mul_assoc a b c := by ext <;> simp <;> ring
  one := 1
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

/-- Scalar embedding `L →+* Jet5 L`. -/
def ofScalar : L →+* Jet5 L where
  toFun r := ⟨r, 0, 0, 0, 0, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

/-- Infinitesimal generator `ε ∈ Jet5 L`. -/
def eps : Jet5 L := ⟨0, 1, 0, 0, 0, 0⟩

/-- Truncation `Jet5 F →+* Jet4 F`. -/
def toJet4 {F : Type*} [Field F] : Jet5 F →+* Jet4 F where
  toFun x := ⟨x.c0, x.c1, x.c2, x.c3, x.c4⟩
  map_one' := rfl
  map_mul' x y := by ext <;> rfl
  map_zero' := rfl
  map_add' x y := by ext <;> rfl

instance {K : Type*} [CommRing K] [Algebra K L] : Algebra K (Jet5 L) :=
  (ofScalar.comp (algebraMap K L)).toAlgebra

@[simp] lemma algebraMap_c0 {K : Type*} [CommRing K] [Algebra K L] (k : K) :
    (algebraMap K (Jet5 L) k).c0 = algebraMap K L k := rfl
@[simp] lemma algebraMap_c1 {K : Type*} [CommRing K] [Algebra K L] (k : K) :
    (algebraMap K (Jet5 L) k).c1 = 0 := rfl
@[simp] lemma algebraMap_c2 {K : Type*} [CommRing K] [Algebra K L] (k : K) :
    (algebraMap K (Jet5 L) k).c2 = 0 := rfl
@[simp] lemma algebraMap_c3 {K : Type*} [CommRing K] [Algebra K L] (k : K) :
    (algebraMap K (Jet5 L) k).c3 = 0 := rfl
@[simp] lemma algebraMap_c4 {K : Type*} [CommRing K] [Algebra K L] (k : K) :
    (algebraMap K (Jet5 L) k).c4 = 0 := rfl
@[simp] lemma algebraMap_c5 {K : Type*} [CommRing K] [Algebra K L] (k : K) :
    (algebraMap K (Jet5 L) k).c5 = 0 := rfl

/-- Over a field `L`, any `x : Jet5 L` with `x.c0 ≠ 0` is a unit. -/
theorem isUnit_of_c0_ne_zero {F : Type*} [Field F] {x : Jet5 F} (hx : x.c0 ≠ 0) : IsUnit x := by
  let inv0 := x.c0⁻¹
  let inv1 := -(x.c1 * inv0) * inv0
  let inv2 := -(x.c1 * inv1 + x.c2 * inv0) * inv0
  let inv3 := -(x.c1 * inv2 + x.c2 * inv1 + x.c3 * inv0) * inv0
  let inv4 := -(x.c1 * inv3 + x.c2 * inv2 + x.c3 * inv1 + x.c4 * inv0) * inv0
  let inv5 := -(x.c1 * inv4 + x.c2 * inv3 + x.c3 * inv2 + x.c4 * inv1 + x.c5 * inv0) * inv0
  refine isUnit_iff_exists_inv.mpr ⟨⟨inv0, inv1, inv2, inv3, inv4, inv5⟩, ?_⟩
  ext
  · simp [inv0, mul_inv_cancel₀ hx]
  · simp only [mul_c1, one_c1, inv1, inv0]; field_simp [hx]; ring
  · simp only [mul_c2, one_c2, inv2, inv1, inv0]; field_simp [hx]; ring
  · simp only [mul_c3, one_c3, inv3, inv2, inv1, inv0]; field_simp [hx]; ring
  · simp only [mul_c4, one_c4, inv4, inv3, inv2, inv1, inv0]; field_simp [hx]; ring
  · simp only [mul_c5, one_c5, inv5, inv4, inv3, inv2, inv1, inv0]; field_simp [hx]; ring

end Jet5

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Order-5 jet evaluation of `P : MvPolynomial (Fin m) K` along `w₀ + ε v`. -/
def polyJet₅L {m : ℕ} (w₀ v : Fin m → L) : MvPolynomial (Fin m) K →ₐ[K] Jet5 L :=
  aeval (fun j => (⟨w₀ j, v j, 0, 0, 0, 0⟩ : Jet5 L))

/-- `Jet5.toJet4 ∘ polyJet₅L = polyJet₄L`. -/
theorem toJet4_polyJet₅L {m : ℕ} (w₀ v : Fin m → L) (P : MvPolynomial (Fin m) K) :
    Jet5.toJet4 (polyJet₅L w₀ v P) = polyJet₄L w₀ v P := by
  induction P using MvPolynomial.induction_on with
  | C r => ext <;> simp [Jet5.toJet4, polyJet₅L, polyJet₄L]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, hp]; ext <;> simp [Jet5.toJet4, polyJet₅L, polyJet₄L]

/-- Order-5 jet homomorphism lifted to `Localization.Away h` at `w₀` (`aeval w₀ h ≠ 0`). -/
def locJet₅L {m : ℕ} (w₀ v : Fin m → L) {h : MvPolynomial (Fin m) K} (hh : aeval w₀ h ≠ 0) :
    Localization.Away h →+* Jet5 L :=
  IsLocalization.Away.lift (x := h) (g := (polyJet₅L w₀ v).toRingHom)
    (Jet5.isUnit_of_c0_ne_zero (by
      have h4 := congrArg Jet4.c0 (toJet4_polyJet₅L w₀ v h)
      have h3 := congrArg Jet3.c0 (toJet3_polyJet₄L w₀ v h)
      have h1 := congrArg (fun z : DualNumber L => z.fst) (toDual_polyJet₃L w₀ v h)
      simp only [Jet5.toJet4, Jet4.toJet3, Jet3.toDual, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
        add_zero, polyJet₁L_fst] at h4 h3 h1
      change (polyJet₅L w₀ v h).c0 ≠ 0
      rw [h4, h3, h1]; exact hh))

@[simp]
theorem locJet₅L_algebraMap {m : ℕ} (w₀ v : Fin m → L) {h : MvPolynomial (Fin m) K}
    (hh : aeval w₀ h ≠ 0) (P : MvPolynomial (Fin m) K) :
    locJet₅L w₀ v hh (algebraMap (MvPolynomial (Fin m) K) (Localization.Away h) P) = polyJet₅L w₀ v P :=
  IsLocalization.Away.lift_eq _ _ P

/-- `Jet5.toJet4 ∘ locJet₅L = locJet₄L`. -/
theorem toJet4_locJet₅L {m : ℕ} (w₀ v : Fin m → L) {h : MvPolynomial (Fin m) K}
    (hh : aeval w₀ h ≠ 0) (z : Localization.Away h) :
    Jet5.toJet4 (locJet₅L w₀ v hh z) = locJet₄L w₀ v hh z := by
  have hcomp : Jet5.toJet4.comp (locJet₅L w₀ v hh) = locJet₄L w₀ v hh := by
    apply IsLocalization.ringHom_ext (Submonoid.powers h)
    refine RingHom.ext fun P => ?_
    simp only [RingHom.comp_apply, locJet₅L_algebraMap, locJet₄L_algebraMap]
    exact toJet4_polyJet₅L w₀ v P
  exact RingHom.congr_fun hcomp z

/-- If a polynomial `P : MvPolynomial (Fin n) K` has vanishing 0th, 1st, and 2nd derivatives at
`u₀ i = (U i).c0`, then for ANY `U : Fin n → Jet5 L`, `aeval U P` has `c0 = c1 = c2 = 0` and
`c3 = (polyJet₃L u₀ u₁ P).c3` (zero higher-input correction!). -/
theorem aeval_jet5_c3_of_vanish_le2 [CharZero L] {n : ℕ} (U : Fin n → Jet5 L) (P : MvPolynomial (Fin n) K)
    (h0 : aeval (fun i => (U i).c0) P = 0)
    (h1 : ∀ i : Fin n, aeval (fun j => (U j).c0) (pderiv i P) = 0)
    (h2 : ∀ i j : Fin n, aeval (fun k => (U k).c0) (pderiv i (pderiv j P)) = 0) :
    (aeval U P).c0 = 0 ∧ (aeval U P).c1 = 0 ∧ (aeval U P).c2 = 0 ∧
    (aeval U P).c3 = (polyJet₃L (fun i => (U i).c0) (fun i => (U i).c1) P).c3 := by
  let u₀ : Fin n → L := fun i => (U i).c0
  let u₁ : Fin n → L := fun i => (U i).c1
  let δ : Fin n → Jet5 L := fun i => ⟨0, 0, (U i).c2, (U i).c3, (U i).c4, (U i).c5⟩
  -- For EVERY `Q : MvPolynomial (Fin n) K`, `aeval U Q - polyJet₅L u₀ u₁ Q - ∑ i, δ i * polyJet₅L u₀ u₁ (pderiv i Q)`
  -- has vanishing `c0, c1, c2, c3`!
  have hrem : ∀ Q : MvPolynomial (Fin n) K,
      let R := aeval U Q - polyJet₅L u₀ u₁ Q - ∑ i : Fin n, δ i * polyJet₅L u₀ u₁ (pderiv i Q)
      R.c0 = 0 ∧ R.c1 = 0 ∧ R.c2 = 0 ∧ R.c3 = 0 := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C r =>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [polyJet₅L]
    | add p q hp hq =>
      dsimp only at hp hq ⊢
      have hlin : (aeval U (p + q) - polyJet₅L u₀ u₁ (p + q) -
          ∑ i : Fin n, δ i * polyJet₅L u₀ u₁ (pderiv i (p + q))) =
          (aeval U p - polyJet₅L u₀ u₁ p - ∑ i : Fin n, δ i * polyJet₅L u₀ u₁ (pderiv i p)) +
          (aeval U q - polyJet₅L u₀ u₁ q - ∑ i : Fin n, δ i * polyJet₅L u₀ u₁ (pderiv i q)) := by
        simp only [map_add, mul_add, Finset.sum_add_distrib]; ring
      rw [hlin]
      exact ⟨by simp [hp.1, hq.1], by simp [hp.2.1, hq.2.1],
        by simp [hp.2.2.1, hq.2.2.1], by simp [hp.2.2.2, hq.2.2.2]⟩
    | mul_X p j hp =>
      dsimp only at hp ⊢
      set R := aeval U p - polyJet₅L u₀ u₁ p - ∑ i : Fin n, δ i * polyJet₅L u₀ u₁ (pderiv i p)
      set Lj : Jet5 L := ⟨u₀ j, u₁ j, 0, 0, 0, 0⟩
      have hUj : U j = Lj + δ j := by ext <;> simp [Lj, δ, u₀, u₁]
      have hAp : aeval U p = polyJet₅L u₀ u₁ p + (∑ i : Fin n, δ i * polyJet₅L u₀ u₁ (pderiv i p)) + R := by
        simp only [R]; ring
      have hpd : ∑ i : Fin n, δ i * polyJet₅L u₀ u₁ (pderiv i (p * X j)) =
          (∑ i : Fin n, δ i * polyJet₅L u₀ u₁ (pderiv i p)) * Lj + δ j * polyJet₅L u₀ u₁ p := by
        have hterm : ∀ i : Fin n, δ i * polyJet₅L u₀ u₁ (pderiv i (p * X j)) =
            δ i * polyJet₅L u₀ u₁ (pderiv i p) * Lj +
            (if i = j then δ j * polyJet₅L u₀ u₁ p else 0) := fun i => by
          rw [pderiv_mul, pderiv_X]
          by_cases hij : i = j
          · subst hij; simp [Lj, polyJet₅L]; ring
          · simp [hij, Lj, polyJet₅L]; ring
        simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Finset.sum_mul]
      have hR' : aeval U (p * X j) - polyJet₅L u₀ u₁ (p * X j) -
          ∑ i : Fin n, δ i * polyJet₅L u₀ u₁ (pderiv i (p * X j)) =
          (∑ i : Fin n, δ i * δ j * polyJet₅L u₀ u₁ (pderiv i p)) + R * Lj + R * δ j := by
        rw [map_mul, aeval_X, hAp, hUj, map_mul, show polyJet₅L u₀ u₁ (X j) = Lj from by simp [polyJet₅L, Lj],
          hpd]
        have hdd : (∑ i : Fin n, δ i * polyJet₅L u₀ u₁ (pderiv i p)) * δ j =
            ∑ i : Fin n, δ i * δ j * polyJet₅L u₀ u₁ (pderiv i p) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        linear_combination hdd
      rw [hR']
      have hdd0 : ∀ i : Fin n,
          (δ i * δ j * polyJet₅L u₀ u₁ (pderiv i p)).c0 = 0 ∧
          (δ i * δ j * polyJet₅L u₀ u₁ (pderiv i p)).c1 = 0 ∧
          (δ i * δ j * polyJet₅L u₀ u₁ (pderiv i p)).c2 = 0 ∧
          (δ i * δ j * polyJet₅L u₀ u₁ (pderiv i p)).c3 = 0 := fun i => by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [δ]
      have hsum_c : ∀ (f : Fin n → Jet5 L),
          (∀ i, (f i).c0 = 0) → (∀ i, (f i).c1 = 0) → (∀ i, (f i).c2 = 0) → (∀ i, (f i).c3 = 0) →
          (∑ i : Fin n, f i).c0 = 0 ∧ (∑ i : Fin n, f i).c1 = 0 ∧
          (∑ i : Fin n, f i).c2 = 0 ∧ (∑ i : Fin n, f i).c3 = 0 := by
        intro f hf0 hf1 hf2 hf3
        have hc : ∀ (s : Finset (Fin n)),
            (∑ i ∈ s, f i).c0 = 0 ∧ (∑ i ∈ s, f i).c1 = 0 ∧
            (∑ i ∈ s, f i).c2 = 0 ∧ (∑ i ∈ s, f i).c3 = 0 := fun s => by
          induction s using Finset.induction_on with
          | empty => exact ⟨rfl, rfl, rfl, rfl⟩
          | insert a s has ih =>
            rw [Finset.sum_insert has]
            exact ⟨by simp [hf0 a, ih.1], by simp [hf1 a, ih.2.1],
              by simp [hf2 a, ih.2.2.1], by simp [hf3 a, ih.2.2.2]⟩
        exact hc Finset.univ
      have hS := hsum_c (fun i => δ i * δ j * polyJet₅L u₀ u₁ (pderiv i p))
        (fun i => (hdd0 i).1) (fun i => (hdd0 i).2.1) (fun i => (hdd0 i).2.2.1) (fun i => (hdd0 i).2.2.2)
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [hS.1, hS.2.1, hS.2.2.1, hS.2.2.2, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, δ]
  -- Apply `hrem P` and note that every `δ i * polyJet₅L u₀ u₁ (pderiv i P)` has `c0 = c1 = c2 = c3 = 0`!
  have hP := hrem P
  dsimp only at hP
  have hpi : ∀ i : Fin n,
      (polyJet₅L u₀ u₁ (pderiv i P)).c0 = 0 ∧ (polyJet₅L u₀ u₁ (pderiv i P)).c1 = 0 := fun i => by
    have h4 := toJet4_polyJet₅L u₀ u₁ (pderiv i P)
    have h3 := toJet3_polyJet₄L u₀ u₁ (pderiv i P)
    have ht := aeval_jet3_c0_c1_c2 (fun j => (⟨u₀ j, u₁ j, 0, 0⟩ : Jet3 L)) (pderiv i P)
    change (polyJet₃L u₀ u₁ (pderiv i P)).c0 = _ ∧
      (polyJet₃L u₀ u₁ (pderiv i P)).c1 = _ ∧ _ at ht
    have hc0 : (polyJet₅L u₀ u₁ (pderiv i P)).c0 = (polyJet₃L u₀ u₁ (pderiv i P)).c0 := by
      have a := congrArg Jet4.c0 h4; have b := congrArg Jet3.c0 h3; exact a.trans b
    have hc1 : (polyJet₅L u₀ u₁ (pderiv i P)).c1 = (polyJet₃L u₀ u₁ (pderiv i P)).c1 := by
      have a := congrArg Jet4.c1 h4; have b := congrArg Jet3.c1 h3; exact a.trans b
    refine ⟨hc0.trans (ht.1.trans (h1 i)), hc1.trans (ht.2.1.trans ?_)⟩
    exact Finset.sum_eq_zero fun j _ => by rw [h2 j i, mul_zero]
  have hsum0 : (∑ i : Fin n, δ i * polyJet₅L u₀ u₁ (pderiv i P)).c0 = 0 ∧
      (∑ i : Fin n, δ i * polyJet₅L u₀ u₁ (pderiv i P)).c1 = 0 ∧
      (∑ i : Fin n, δ i * polyJet₅L u₀ u₁ (pderiv i P)).c2 = 0 ∧
      (∑ i : Fin n, δ i * polyJet₅L u₀ u₁ (pderiv i P)).c3 = 0 := by
    have hc : ∀ (s : Finset (Fin n)),
        (∑ i ∈ s, δ i * polyJet₅L u₀ u₁ (pderiv i P)).c0 = 0 ∧
        (∑ i ∈ s, δ i * polyJet₅L u₀ u₁ (pderiv i P)).c1 = 0 ∧
        (∑ i ∈ s, δ i * polyJet₅L u₀ u₁ (pderiv i P)).c2 = 0 ∧
        (∑ i ∈ s, δ i * polyJet₅L u₀ u₁ (pderiv i P)).c3 = 0 := fun s => by
      induction s using Finset.induction_on with
      | empty => exact ⟨rfl, rfl, rfl, rfl⟩
      | insert a s has ih =>
        rw [Finset.sum_insert has]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [δ, (hpi a).1, (hpi a).2, ih.1, ih.2.1, ih.2.2.1, ih.2.2.2]
    exact hc Finset.univ
  have h4P := toJet4_polyJet₅L u₀ u₁ P
  have h3P := toJet3_polyJet₄L u₀ u₁ P
  have htP := aeval_jet3_c0_c1_c2 (fun j => (⟨u₀ j, u₁ j, 0, 0⟩ : Jet3 L)) P
  change (polyJet₃L u₀ u₁ P).c0 = _ ∧ (polyJet₃L u₀ u₁ P).c1 = _ ∧ _ at htP
  have hp0 : (polyJet₅L u₀ u₁ P).c0 = 0 := by
    have a := congrArg Jet4.c0 h4P; have b := congrArg Jet3.c0 h3P
    exact a.trans (b.trans (htP.1.trans h0))
  have hp1 : (polyJet₅L u₀ u₁ P).c1 = 0 := by
    have a := congrArg Jet4.c1 h4P; have b := congrArg Jet3.c1 h3P
    exact a.trans (b.trans (htP.2.1.trans (Finset.sum_eq_zero fun j _ => by rw [h1 j, mul_zero])))
  have hp2 : (polyJet₅L u₀ u₁ P).c2 = 0 := by
    have a := congrArg Jet4.c2 h4P; have b := congrArg Jet3.c2 h3P
    have h2m := two_mul_polyJet₃L_c2 u₀ u₁ P
    have h2z : 2 * (polyJet₃L u₀ u₁ P).c2 = 0 := by
      rw [h2m]; exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [h2 i j, mul_zero]
    exact a.trans (b.trans ((mul_eq_zero.mp h2z).resolve_left two_ne_zero))
  have hp3 : (polyJet₅L u₀ u₁ P).c3 = (polyJet₃L u₀ u₁ P).c3 :=
    (congrArg Jet4.c3 h4P).trans (congrArg Jet3.c3 h3P)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := hP.1; simp only [Jet5.sub_c0, hp0, hsum0.1, sub_zero] at this; exact this
  · have := hP.2.1; simp only [Jet5.sub_c1, hp1, hsum0.2.1, sub_zero] at this; exact this
  · have := hP.2.2.1; simp only [Jet5.sub_c2, hp2, hsum0.2.2.1, sub_zero] at this; exact this
  · have := hP.2.2.2; simp only [Jet5.sub_c3, hp3, hsum0.2.2.2, sub_zero] at this; exact sub_eq_zero.mp this

/-- Exact cubic Taylor coefficient: `6 * (polyJet₃L w₀ v P).c3 = ∑ i, ∑ j, ∑ k, v i * v j * v k * aeval w₀ (∂_i ∂_j ∂_k P)`. -/
theorem six_mul_polyJet₃L_c3 {n : ℕ} (w₀ v : Fin n → L) (P : MvPolynomial (Fin n) K) :
    6 * (polyJet₃L w₀ v P).c3 =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        v i * v j * v k * aeval w₀ (pderiv i (pderiv j (pderiv k P))) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [polyJet₃L]
  | add p q hp hq =>
    simp only [map_add, Jet3.add_c3, mul_add, hp, hq, ← Finset.sum_add_distrib]
  | mul_X p m hp =>
    simp only [map_mul, polyJet₃L, aeval_X, Jet3.mul_c3, mul_zero, add_zero, zero_add]
    change 6 * ((polyJet₃L w₀ v p).c2 * v m + (polyJet₃L w₀ v p).c3 * w₀ m) = _
    have h2p := two_mul_polyJet₃L_c2 w₀ v p
    have hpd3 : ∀ i j k : Fin n,
        aeval w₀ (pderiv i (pderiv j (pderiv k (p * X m)))) =
          w₀ m * aeval w₀ (pderiv i (pderiv j (pderiv k p))) +
          (if k = m then aeval w₀ (pderiv i (pderiv j p)) else 0) +
          (if j = m then aeval w₀ (pderiv i (pderiv k p)) else 0) +
          (if i = m then aeval w₀ (pderiv j (pderiv k p)) else 0) := fun i j k => by
      have hx : ∀ r : Fin n, pderiv r (X m : MvPolynomial (Fin n) K) = if r = m then 1 else 0 := fun r => by
        rw [pderiv_X]; by_cases h : r = m
        · subst h; simp
        · simp [h]
      rw [pderiv_mul, hx k]
      by_cases hkm : k = m
      · subst hkm
        simp only [↓reduceIte, mul_one, map_add, pderiv_mul, hx j, hx i]
        by_cases hjm : j = k
        · subst hjm; by_cases him : i = j
          · subst him; simp; ring
          · simp [him]; ring
        · by_cases him : i = k
          · subst him; simp [hjm]; ring
          · simp [hjm, him]; ring
      · simp only [hkm, ↓reduceIte, mul_zero, add_zero, pderiv_mul, hx j]
        by_cases hjm : j = m
        · subst hjm; by_cases him : i = j
          · subst him; simp; ring
          · simp [him]; try ring
        · simp only [hjm, ↓reduceIte, mul_zero, add_zero, pderiv_mul, hx i]
          by_cases him : i = m
          · subst him; simp; ring
          · simp [him]; ring
    simp_rw [hpd3, mul_add]
    simp only [Finset.sum_add_distrib]
    have hS0 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        v i * v j * v k * (w₀ m * aeval w₀ (pderiv i (pderiv j (pderiv k p)))) =
        w₀ m * (6 * (polyJet₃L w₀ v p).c3) := by
      rw [hp, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    have hS1 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        v i * v j * v k * (if k = m then aeval w₀ (pderiv i (pderiv j p)) else 0) =
        v m * (2 * (polyJet₃L w₀ v p).c2) := by
      rw [h2p, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    have hS2 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        v i * v j * v k * (if j = m then aeval w₀ (pderiv i (pderiv k p)) else 0) =
        v m * (2 * (polyJet₃L w₀ v p).c2) := by
      rw [h2p, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    have hS3 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        v i * v j * v k * (if i = m then aeval w₀ (pderiv j (pderiv k p)) else 0) =
        v m * (2 * (polyJet₃L w₀ v p).c2) := by
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
      rw [h2p, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    rw [hS0, hS1, hS2, hS3]; ring

/-- The global polynomial `W = B + (κ (X 1 - X 2 + X 3) + c) A` of §§24–25. -/
def Wpoly (R : MvPolynomial (Fin 8) K) (κ c : K) : MvPolynomial (Fin 7) K :=
  const7Free R + (C κ * (X 1 - X 2 + X 3) + C c) * pivot7Free R

/-- Alternating sum of the 3 raw pair deviations in upper cube `u : Fin 4`. -/
def ellVal (u : Fin 4) (v : Fin 10 → L) : L :=
  match u with
  | 0 => v 4 - v 5 + v 6
  | 1 => v 4 - v 7 + v 8
  | 2 => v 5 - v 7 + v 9
  | 3 => v 6 - v 8 + v 9

/-- Polynomial version of `ellVal u` in `MvPolynomial (Fin 10) L`. -/
def ellPoly (u : Fin 4) : MvPolynomial (Fin 10) L :=
  match u with
  | 0 => X 4 - X 5 + X 6
  | 1 => X 4 - X 7 + X 8
  | 2 => X 5 - X 7 + X 9
  | 3 => X 6 - X 8 + X 9

@[simp]
lemma eval_ellPoly (u : Fin 4) (v : Fin 10 → L) : eval v (ellPoly u) = ellVal u v := by
  fin_cases u <;> simp [ellPoly, ellVal]

/-- **Order-5 cleared GA identity (25.3) for actual `GoodRule R`**:
when `W = B + (κ (X₁ - X₂ + X₃) + c) A` has vanishing 0th, 1st, and 2nd derivatives at `μ`,
and `A(μ) = 0`, `A₁(V_u v) = 0`, then for all `u, k : Fin 4` and all `v : Fin 10 → L`:
`w₃ u * aQuad k - w₃ k * aQuad u = κL * (ellVal u v - ellVal k v) * aQuad u * aQuad k`! -/
theorem cleared_cross_order5 [CharZero K] [CharZero L] {R : MvPolynomial (Fin 8) K}
    (hGood : GoodRule R) {κ c : K}
    {a₀ a₁ a₂ a₃ : L} {G : Fin 6 → L}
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
        (algebraMap K L κ * a₂ + algebraMap K L c) *
          aeval (upperLevel7 a₁ a₂ a₃) (pderiv j (pivot7Free R)) = 0)
    (hA1_zero : ∀ (i : Fin 4) (v : Fin 10 → L),
      ∑ j : Fin 7, upperJetMap G i v j *
        aeval (upperLevel7 a₁ a₂ a₃) (pderiv j (pivot7Free R)) = 0)
    (hW2 : ∀ i j : Fin 7,
      aeval (upperLevel7 a₁ a₂ a₃) (pderiv i (pderiv j (Wpoly R κ c))) = 0)
    (u k : Fin 4) (v : Fin 10 → L) :
    let μ := upperLevel7 a₁ a₂ a₃
    let w₃ : Fin 4 → L := fun i => (polyJet₃L μ (upperJetMap G i v) (Wpoly R κ c)).c3
    let aQuad : Fin 4 → L := fun i =>
      (polyJet₃L μ (upperJetMap G i v) (pivot7Free R)).c2 +
        ∑ j : Fin 3, lowerQuad R a₀ a₁ a₂ a₃ G (fun r => lowVec (upLowerIdx i j) v r.succ) *
          aeval μ (pderiv ⟨j.val + 4, by omega⟩ (pivot7Free R))
    w₃ u * aQuad k - w₃ k * aQuad u =
      algebraMap K L κ * (ellVal u v - ellVal k v) * aQuad u * aQuad k := by
  intro μ w₃ aQuad
  set w₀ := lowerLevel11 a₀ a₁ a₂
  set a₄ : L := algebraMap K L κ * a₂ + algebraMap K L c
  set κL : L := algebraMap K L κ
  obtain ⟨_, hq_ev, _⟩ := aeval_lowDen_and_upNum hGood.1 ha_ne hsol
  have hq_ne : aeval w₀ (lowDen R) ≠ 0 := by
    rw [show w₀ = lowerLevel11 a₀ a₁ a₂ from rfl, hq_ev]; exact pow_ne_zero 4 ha_ne
  have hlow_ne : lowDen R ≠ 0 := fun h => hq_ne (by rw [h, map_zero])
  have hcross := cross_identity_away_of_dvd hGood.1 hGood.2.2.2 hlow_ne (dvd_refl (lowDen R)) u k
  have hjet := congrArg (locJet₅L w₀ (Fin.cons 0 v) hq_ne) hcross
  simp only [map_mul] at hjet
  let U : Fin 4 → Fin 7 → Jet5 L := fun i j =>
    locJet₅L w₀ (Fin.cons 0 v) hq_ne (ratLocMapHom (upNum R i) (dvd_refl _) (X j))
  have hrat_eq : ∀ (i : Fin 4) (P : MvPolynomial (Fin 7) K),
      locJet₅L w₀ (Fin.cons 0 v) hq_ne (ratLocMapHom (upNum R i) (dvd_refl _) P) = aeval (U i) P := by
    intro i P
    induction P using MvPolynomial.induction_on with
    | C r =>
      have h1 : ratLocMapHom (upNum R i) (dvd_refl _) (C r) =
          algebraMap (MvPolynomial (Fin 11) K) (Localization.Away (lowDen R)) (C r) := by
        simp [ratLocMapHom]
      rw [h1, locJet₅L_algebraMap]
      ext <;> simp [polyJet₅L]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp => simp only [map_mul, hp, aeval_X]; rfl
  have hU_to4 : ∀ i j, Jet5.toJet4 (U i j) =
      locJet₄L w₀ (Fin.cons 0 v) hq_ne (ratLocMapHom (upNum R i) (dvd_refl _) (X j)) :=
    fun i j => toJet4_locJet₅L w₀ (Fin.cons 0 v) hq_ne _
  have hU0 : ∀ i : Fin 4, (fun j => (U i j).c0) = μ := fun i => by
    funext j
    have h4 := congrArg Jet4.c0 (hU_to4 i j)
    rw [locJet₄L_c0, locEvalL_ratLocMapHom_X] at h4
    obtain ⟨_, hq', hup'⟩ := aeval_lowDen_and_upNum hGood.1 ha_ne hsol
    rw [hq', hup' i j, mul_div_cancel_left₀ _ (pow_ne_zero 4 ha_ne)] at h4
    exact h4
  have hU1 : ∀ i : Fin 4, (fun j => (U i j).c1) = upperJetMap G i v := fun i => by
    funext j
    have h4 := congrArg Jet4.c1 (hU_to4 i j)
    rw [locJet₄L_c1, locJet₁L_snd_upNum_X hGood.1 ha_ne hsol hgrad (dvd_refl _) hq_ne i v j] at h4
    exact h4
  -- Raw coordinates `U i 1, U i 2, U i 3` are purely linear in `Jet5 L` (`c2 = c3 = c4 = c5 = 0`)!
  have hU_raw : ∀ (i : Fin 4) (j : Fin 7) (m : Fin 10),
      upNum R i j = lowDen R * X m.succ → U i j = ⟨w₀ m.succ, v m, 0, 0, 0, 0⟩ := by
    intro i j m hjm
    have hmul : U i j * polyJet₅L w₀ (Fin.cons 0 v) (lowDen R) =
        polyJet₅L w₀ (Fin.cons 0 v) (upNum R i j) := by
      have h1 := ratLocHom_X_mul_q (upNum R i) (dvd_refl (lowDen R)) (Localization.Away (lowDen R)) j
      have h2 := congrArg (locJet₅L w₀ (Fin.cons 0 v) hq_ne) h1
      dsimp only [U, ratLocMapHom]
      simpa only [map_mul, locJet₅L_algebraMap] using h2
    rw [hjm, map_mul] at hmul
    have hunit : IsUnit (polyJet₅L w₀ (Fin.cons 0 v) (lowDen R)) :=
      Jet5.isUnit_of_c0_ne_zero (by
        have h4 := congrArg Jet4.c0 (toJet4_polyJet₅L w₀ (Fin.cons 0 v) (lowDen R))
        have h3 := congrArg Jet3.c0 (toJet3_polyJet₄L w₀ (Fin.cons 0 v) (lowDen R))
        have h1 := congrArg (fun z : DualNumber L => z.fst) (toDual_polyJet₃L w₀ (Fin.cons 0 v) (lowDen R))
        simp only [Jet5.toJet4, Jet4.toJet3, Jet3.toDual, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
          add_zero, polyJet₁L_fst] at h4 h3 h1
        change (polyJet₅L w₀ (Fin.cons 0 v) (lowDen R)).c0 ≠ 0
        rw [h4, h3, h1]; exact hq_ne)
    have hUeq : U i j = polyJet₅L w₀ (Fin.cons 0 v) (X m.succ) :=
      hunit.mul_right_cancel (by rw [hmul, mul_comm])
    rw [hUeq]; ext <;> simp [polyJet₅L, Jet5.ofScalar, Jet5.eps]
  have hLlin : ∀ i : Fin 4,
      aeval (U i) (C κ * (X 1 - X 2 + X 3) + C c : MvPolynomial (Fin 7) K) =
        Jet5.ofScalar a₄ + Jet5.eps * Jet5.ofScalar (κL * ellVal i v) := fun i => by
    simp only [map_add, map_sub, map_mul, aeval_C, aeval_X]
    match i with
    | 0 =>
      rw [hU_raw 0 1 4 rfl, hU_raw 0 2 5 rfl, hU_raw 0 3 6 rfl]
      ext <;> simp [w₀, lowerLevel11, a₄, κL, ellVal, Jet5.ofScalar, Jet5.eps] <;> ring
    | 1 =>
      rw [hU_raw 1 1 4 rfl, hU_raw 1 2 7 rfl, hU_raw 1 3 8 rfl]
      ext <;> simp [w₀, lowerLevel11, a₄, κL, ellVal, Jet5.ofScalar, Jet5.eps] <;> ring
    | 2 =>
      rw [hU_raw 2 1 5 rfl, hU_raw 2 2 7 rfl, hU_raw 2 3 9 rfl]
      ext <;> simp [w₀, lowerLevel11, a₄, κL, ellVal, Jet5.ofScalar, Jet5.eps] <;> ring
    | 3 =>
      rw [hU_raw 3 1 6 rfl, hU_raw 3 2 8 rfl, hU_raw 3 3 9 rfl]
      ext <;> simp [w₀, lowerLevel11, a₄, κL, ellVal, Jet5.ofScalar, Jet5.eps] <;> ring
  set Au := aeval (U u) (pivot7Free R)
  set Ak := aeval (U k) (pivot7Free R)
  set Bu := aeval (U u) (const7Free R)
  set Bk := aeval (U k) (const7Free R)
  set Wu := aeval (U u) (Wpoly R κ c)
  set Wk := aeval (U k) (Wpoly R κ c)
  rw [hrat_eq u, hrat_eq k, hrat_eq u, hrat_eq k] at hjet
  have hWu : Wu = Bu + (Jet5.ofScalar a₄ + Jet5.eps * Jet5.ofScalar (κL * ellVal u v)) * Au := by
    simp only [Wu, Wpoly, map_add, map_mul, hLlin u]; rfl
  have hWk : Wk = Bk + (Jet5.ofScalar a₄ + Jet5.eps * Jet5.ofScalar (κL * ellVal k v)) * Ak := by
    simp only [Wk, Wpoly, map_add, map_mul, hLlin k]; rfl
  have hcrossW : Wu * Ak - Wk * Au =
      Jet5.eps * Jet5.ofScalar (κL * (ellVal u v - ellVal k v)) * Au * Ak := by
    have hdiff : Jet5.ofScalar (κL * (ellVal u v - ellVal k v)) =
        Jet5.ofScalar (κL * ellVal u v) - Jet5.ofScalar (κL * ellVal k v) := by
      ext <;> simp [Jet5.ofScalar] <;> ring
    rw [hWu, hWk, hdiff]
    linear_combination hjet
  -- Show `Au, Ak` have `c0 = 0, c1 = 0, c2 = aQuad` via `Jet5.toJet4` + `aeval_jet4_c0_c1_c2`!
  have hA_info : ∀ i : Fin 4,
      (aeval (U i) (pivot7Free R)).c0 = 0 ∧
      (aeval (U i) (pivot7Free R)).c1 = 0 ∧
      (aeval (U i) (pivot7Free R)).c2 = aQuad i := fun i => by
    let U4 : Fin 7 → Jet4 L := fun j => Jet5.toJet4 (U i j)
    have h4eq : Jet5.toJet4 (aeval (U i) (pivot7Free R)) = aeval U4 (pivot7Free R) := by
      induction (pivot7Free R) using MvPolynomial.induction_on with
      | C r => ext <;> simp [Jet5.toJet4]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p j hp => simp only [map_mul, aeval_X, hp]; rfl
    obtain ⟨hc0, hc1, hc2⟩ := aeval_jet4_c0_c1_c2 U4 (pivot7Free R)
    have hU40 : (fun j => (U4 j).c0) = μ := hU0 i
    have hU41 : (fun j => (U4 j).c1) = upperJetMap G i v := hU1 i
    have hU41' : ∀ j, (U4 j).c1 = upperJetMap G i v j := fun j => congrFun hU41 j
    rw [hU40] at hc0 hc1 hc2; rw [hU41] at hc2; simp_rw [hU41'] at hc1
    obtain ⟨h0, h1, h2, h3, h456⟩ := locJet₄L_c2_upNum_X hGood.1 ha_ne hsol hgrad hq_ne i v
    have h0' : (U4 0).c2 = 0 := by rw [show U4 0 = _ from hU_to4 i 0]; exact h0
    have h1' : (U4 1).c2 = 0 := by rw [show U4 1 = _ from hU_to4 i 1]; exact h1
    have h2' : (U4 2).c2 = 0 := by rw [show U4 2 = _ from hU_to4 i 2]; exact h2
    have h3' : (U4 3).c2 = 0 := by rw [show U4 3 = _ from hU_to4 i 3]; exact h3
    have h456' : ∀ j : Fin 3, (U4 ⟨j.val + 4, by omega⟩).c2 =
        lowerQuad R a₀ a₁ a₂ a₃ G (fun r : Fin 6 => lowVec (upLowerIdx i j) v r.succ) := fun j => by
      rw [show U4 ⟨j.val + 4, by omega⟩ = _ from hU_to4 i ⟨j.val + 4, by omega⟩]; exact h456 j
    refine ⟨(congrArg Jet4.c0 h4eq).trans (hc0.trans hupA),
            (congrArg Jet4.c1 h4eq).trans (hc1.trans (hA1_zero i v)),
            (congrArg Jet4.c2 h4eq).trans ?_⟩
    rw [hc2]; dsimp only [aQuad]; congr 1
    rw [Fin.sum_univ_seven, Fin.sum_univ_three]
    change (U4 0).c2 * _ + (U4 1).c2 * _ + (U4 2).c2 * _ + (U4 3).c2 * _ +
        (U4 ⟨(0 : Fin 3).val + 4, by omega⟩).c2 * _ +
        (U4 ⟨(1 : Fin 3).val + 4, by omega⟩).c2 * _ +
        (U4 ⟨(2 : Fin 3).val + 4, by omega⟩).c2 * _ = _
    rw [h0', h1', h2', h3', h456' 0, h456' 1, h456' 2]
    simp only [zero_mul, zero_add]; rfl
  -- Show `Wpoly R κ c` has vanishing 0th, 1st, 2nd derivatives at `μ`, hence `Wu, Wk` have `c0=c1=c2=0, c3=w₃`!
  have hW0 : aeval μ (Wpoly R κ c) = 0 := by
    dsimp only [μ]
    simp only [Wpoly, map_add, map_sub, map_mul, aeval_C, aeval_X, hupB, hupA, mul_zero, add_zero]
  have hW1 : ∀ j : Fin 7, aeval μ (pderiv j (Wpoly R κ c)) = 0 := fun j => by
    dsimp only [μ]
    have hLμ : aeval (upperLevel7 a₁ a₂ a₃) (C κ * (X 1 - X 2 + X 3) + C c : MvPolynomial (Fin 7) K) = a₄ := by
      simp only [map_add, map_sub, map_mul, aeval_C, aeval_X, upperLevel7, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, a₄]; ring
    rw [Wpoly, map_add, pderiv_mul, map_add, map_add, map_mul, map_mul, hupA, mul_zero, zero_add, hLμ]
    exact hC1 j
  have hW_info : ∀ i : Fin 4,
      (aeval (U i) (Wpoly R κ c)).c0 = 0 ∧ (aeval (U i) (Wpoly R κ c)).c1 = 0 ∧
      (aeval (U i) (Wpoly R κ c)).c2 = 0 ∧ (aeval (U i) (Wpoly R κ c)).c3 = w₃ i := fun i => by
    have h := aeval_jet5_c3_of_vanish_le2 (U i) (Wpoly R κ c)
      (by rw [hU0 i]; exact hW0) (fun j => by rw [hU0 i]; exact hW1 j)
      (fun r s => by rw [hU0 i]; exact hW2 r s)
    rw [hU0 i, hU1 i] at h
    exact h
  have hc5 := congrArg Jet5.c5 hcrossW
  obtain ⟨hAu0, hAu1, hAu2⟩ := hA_info u
  obtain ⟨hAk0, hAk1, hAk2⟩ := hA_info k
  obtain ⟨hWu0, hWu1, hWu2, hWu3⟩ := hW_info u
  obtain ⟨hWk0, hWk1, hWk2, hWk3⟩ := hW_info k
  change Au.c0 = 0 at hAu0; change Au.c1 = 0 at hAu1; change Au.c2 = aQuad u at hAu2
  change Ak.c0 = 0 at hAk0; change Ak.c1 = 0 at hAk1; change Ak.c2 = aQuad k at hAk2
  change Wu.c0 = 0 at hWu0; change Wu.c1 = 0 at hWu1; change Wu.c2 = 0 at hWu2; change Wu.c3 = w₃ u at hWu3
  change Wk.c0 = 0 at hWk0; change Wk.c1 = 0 at hWk1; change Wk.c2 = 0 at hWk2; change Wk.c3 = w₃ k at hWk3
  simp only [Jet5.sub_c5, Jet5.mul_c5, Jet5.mul_c4, Jet5.mul_c3, Jet5.mul_c2, Jet5.mul_c1, Jet5.mul_c0,
    Jet5.eps, Jet5.ofScalar, hWu0, hWu1, hWu2, hWu3, hWk0, hWk1, hWk2, hWk3,
    hAu0, hAu1, hAu2, hAk0, hAk1, hAk2, zero_mul, mul_zero, zero_add, add_zero, one_mul] at hc5
  exact hc5

/-! ## Section 2: Tangent identities via `pderiv` on `MvPolynomial (Fin 3) K` -/

lemma pderiv1_aeval_lowerLevel7 (P : MvPolynomial (Fin 7) K) :
    pderiv 1 (aeval (lowerLevel7 (X 0 : MvPolynomial (Fin 3) K) (X 1) (X 2)) P) =
      aeval (lowerLevel7 (X 0 : MvPolynomial (Fin 3) K) (X 1) (X 2))
        (pderiv 1 P + pderiv 2 P + pderiv 3 P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [pderiv_C]
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p j hp =>
    simp only [map_mul, pderiv_mul, hp, aeval_X]
    have hX : pderiv 1 (lowerLevel7 (X 0 : MvPolynomial (Fin 3) K) (X 1) (X 2) j) =
        aeval (lowerLevel7 (X 0 : MvPolynomial (Fin 3) K) (X 1) (X 2))
          (pderiv 1 (X j : MvPolynomial (Fin 7) K) + pderiv 2 (X j) + pderiv 3 (X j)) := by
      fin_cases j <;> simp [lowerLevel7, pderiv_X]
    rw [hX]; simp only [map_add, map_mul, aeval_X]; ring

lemma pderiv2_aeval_lowerLevel7 (P : MvPolynomial (Fin 7) K) :
    pderiv 2 (aeval (lowerLevel7 (X 0 : MvPolynomial (Fin 3) K) (X 1) (X 2)) P) =
      aeval (lowerLevel7 (X 0 : MvPolynomial (Fin 3) K) (X 1) (X 2))
        (pderiv 4 P + pderiv 5 P + pderiv 6 P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [pderiv_C]
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p j hp =>
    simp only [map_mul, pderiv_mul, hp, aeval_X]
    have hX : pderiv 2 (lowerLevel7 (X 0 : MvPolynomial (Fin 3) K) (X 1) (X 2) j) =
        aeval (lowerLevel7 (X 0 : MvPolynomial (Fin 3) K) (X 1) (X 2))
          (pderiv 4 (X j : MvPolynomial (Fin 7) K) + pderiv 5 (X j) + pderiv 6 (X j)) := by
      fin_cases j <;> simp [lowerLevel7, pderiv_X]
    rw [hX]; simp only [map_add, map_mul, aeval_X]; ring

lemma pderiv2_aeval_upperLevel7 (κ c : K) (P : MvPolynomial (Fin 7) K) :
    pderiv 2 (aeval (upperLevel7 (X 1 : MvPolynomial (Fin 3) K) (X 2) (C κ * X 1 + C c)) P) =
      aeval (upperLevel7 (X 1 : MvPolynomial (Fin 3) K) (X 2) (C κ * X 1 + C c))
        (pderiv 1 P + pderiv 2 P + pderiv 3 P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [pderiv_C]
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p j hp =>
    simp only [map_mul, pderiv_mul, hp, aeval_X]
    have hX : pderiv 2 (upperLevel7 (X 1 : MvPolynomial (Fin 3) K) (X 2) (C κ * X 1 + C c) j) =
        aeval (upperLevel7 (X 1 : MvPolynomial (Fin 3) K) (X 2) (C κ * X 1 + C c))
          (pderiv 1 (X j : MvPolynomial (Fin 7) K) + pderiv 2 (X j) + pderiv 3 (X j)) := by
      fin_cases j <;> simp [upperLevel7, pderiv_X, pderiv_C]
    rw [hX]; simp only [map_add, map_mul, aeval_X]; ring

/-! ## Section 3: Abstract Lemma 25.2 and Proposition 25.1 (§25) -/

section AbstractProp25

variable {M : Type*} [Field M] [CharZero M]

/-- In characteristic zero, `pderiv i P = 0` implies `P.degreeOf i = 0`. -/
lemma degreeOf_eq_zero_of_pderiv_eq_zero {n : ℕ} {i : Fin n} {P : MvPolynomial (Fin n) M}
    (h : pderiv i P = 0) : P.degreeOf i = 0 := by
  rw [degreeOf_eq_sup]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => ?_)
  by_contra hpos
  have hne : m i ≠ 0 := by omega
  have hc := congrArg (fun Q => Q.coeff (m - Finsupp.single i 1)) h
  rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero] at hc
  have hadd : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
    ext j; by_cases hj : j = i
    · subst hj; simp; omega
    · simp [hj]
  rw [hadd] at hc
  have hcast : (((m - Finsupp.single i 1 : Fin n →₀ ℕ) i : ℕ) + 1 : M) ≠ 0 := by norm_cast
  exact mul_ne_zero (mem_support_iff.mp hm) hcast hc

/-- `(pderiv i P).degreeOf j ≤ P.degreeOf j`. -/
lemma degreeOf_pderiv_le {n : ℕ} (i j : Fin n) (P : MvPolynomial (Fin n) M) :
    (pderiv i P).degreeOf j ≤ P.degreeOf j := by
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm => ?_
  have hc : (pderiv i P).coeff m ≠ 0 := mem_support_iff.mp hm
  rw [coeff_pderiv] at hc
  have hmem : m + Finsupp.single i 1 ∈ P.support := mem_support_iff.mpr (left_ne_zero_of_mul hc)
  have hle := le_degreeOf_of_mem_support j hmem
  have hmj : m j ≤ (m + Finsupp.single i 1 : Fin n →₀ ℕ) j := by
    rw [Finsupp.add_apply]; omega
  exact le_trans hmj hle

/-- Index table for `lowPull ℓ r = X (lowPullIdx ℓ r)`. -/
def lowPullIdx : Fin 4 → Fin 6 → Fin 10
  | 0 => ![0, 1, 2, 4, 5, 7]
  | 1 => ![0, 1, 3, 4, 6, 8]
  | 2 => ![0, 2, 3, 5, 6, 9]
  | 3 => ![1, 2, 3, 7, 8, 9]

lemma lowPullIdx_injective (ℓ : Fin 4) : Function.Injective (lowPullIdx ℓ) := by
  intro a b hab; fin_cases ℓ <;> fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert hab; decide)

/-- The 4 lower-cube pullback variable maps `lowPull ℓ : Fin 6 → MvPolynomial (Fin 10) M`. -/
def lowPull (ℓ : Fin 4) (r : Fin 6) : MvPolynomial (Fin 10) M := X (lowPullIdx ℓ r)

/-- Quadratic lower-correction polynomial `N_poly N_mat ℓ = ∑ i j, C (N_mat i j) * lowPull ℓ i * lowPull ℓ j`. -/
def Npoly (N_mat : Fin 6 → Fin 6 → M) (ℓ : Fin 4) : MvPolynomial (Fin 10) M :=
  ∑ i : Fin 6, ∑ j : Fin 6, C (N_mat i j) * lowPull ℓ i * lowPull ℓ j

/-- Composed quadratic pivot polynomial `aPoly κ α₀ A2_poly N_mat u`. -/
def aPolyDef (κ α₀ : M) (A2_poly : MvPolynomial (Fin 6) M) (N_mat : Fin 6 → Fin 6 → M) (u : Fin 4) :
    MvPolynomial (Fin 10) M :=
  altPullHom κ u A2_poly -
    C (α₀ / κ) * (Npoly N_mat (upLowerIdx u 0) - Npoly N_mat (upLowerIdx u 1) + Npoly N_mat (upLowerIdx u 2))

private lemma pderiv_altPullHom_eq_zero {κ : M} (u : Fin 4) (vidx : Fin 10) (P : MvPolynomial (Fin 6) M)
    (h0 : ∀ r : Fin 6, (altPullHom κ u (X r)).degreeOf vidx = 0) :
    pderiv vidx (altPullHom κ u P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [altPullHom, MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | mul_X p r hp =>
    rw [map_mul, pderiv_mul, hp, zero_mul, zero_add, pderiv_eq_zero_of_degreeOf_eq_zero (h0 r), mul_zero]

private lemma pderiv_Npoly_eq_zero (N_mat : Fin 6 → Fin 6 → M) (ℓ : Fin 4) (vidx : Fin 10)
    (h0 : ∀ r : Fin 6, (lowPull (M := M) ℓ r).degreeOf vidx = 0) :
    pderiv vidx (Npoly N_mat ℓ) = 0 := by
  simp only [Npoly, map_sum]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [pderiv_mul, pderiv_mul, pderiv_C, zero_mul, zero_add,
    pderiv_eq_zero_of_degreeOf_eq_zero (h0 i), pderiv_eq_zero_of_degreeOf_eq_zero (h0 j),
    mul_zero, zero_mul, mul_zero, add_zero]

/-- If `pderiv vidx (Npoly N_mat ℓ) = 0` where `vidx` appears in `lowPull ℓ` ONLY at slot `s`,
and `N_mat` is symmetric, then `N_mat i s = 0` for all `i : Fin 6`! -/
private lemma N_mat_col_eq_zero_of_pderiv_Npoly_eq_zero
    {N_mat : Fin 6 → Fin 6 → M} (hN_symm : ∀ i j, N_mat i j = N_mat j i)
    {ℓ : Fin 4} {vidx : Fin 10} {s : Fin 6}
    (hs : lowPull (M := M) ℓ s = X vidx)
    (hother : ∀ r : Fin 6, r ≠ s → (lowPull (M := M) ℓ r).degreeOf vidx = 0)
    (hpd : pderiv vidx (Npoly N_mat ℓ) = 0) :
    ∀ i : Fin 6, N_mat i s = 0 := by
  have h1 : pderiv vidx (Npoly N_mat ℓ) = 2 * ∑ i : Fin 6, C (N_mat i s) * lowPull ℓ i := by
    have hpd_lp : ∀ r : Fin 6, pderiv vidx (lowPull (M := M) ℓ r) = if r = s then 1 else 0 := fun r => by
      by_cases hrs : r = s
      · subst hrs; rw [hs, pderiv_X_self, if_pos rfl]
      · rw [pderiv_eq_zero_of_degreeOf_eq_zero (hother r hrs), if_neg hrs]
    simp only [Npoly, map_sum, pderiv_mul, pderiv_C, zero_mul, zero_add, hpd_lp]
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_add_distrib]
    have hA : ∑ i : Fin 6, ∑ j : Fin 6, (if i = s then C (N_mat i j) * lowPull ℓ j else 0) =
        ∑ j : Fin 6, C (N_mat j s) * lowPull ℓ j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_ite_eq' Finset.univ s (fun i => C (N_mat i j) * lowPull ℓ j)]
      simp [hN_symm s j]
    have hB : ∑ i : Fin 6, ∑ j : Fin 6, (if j = s then C (N_mat i j) * lowPull ℓ i else 0) =
        ∑ i : Fin 6, C (N_mat i s) * lowPull ℓ i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_ite_eq' Finset.univ s (fun j => C (N_mat i j) * lowPull ℓ i)]
      simp
    rw [hA, hB]; ring
  rw [h1] at hpd
  have hsum0 : ∑ i : Fin 6, C (N_mat i s) * lowPull ℓ i = 0 :=
    (mul_eq_zero.mp hpd).resolve_left two_ne_zero
  intro i
  have hev := congrArg (MvPolynomial.eval (Pi.single (lowPullIdx ℓ i) (1 : M))) hsum0
  rw [map_sum, map_zero, Finset.sum_eq_single i] at hev
  · simp [lowPull] at hev; exact hev
  · intro j _ hji
    have hne : lowPullIdx ℓ j ≠ lowPullIdx ℓ i := fun h => hji (lowPullIdx_injective ℓ h)
    simp [lowPull, Pi.single_eq_of_ne hne]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- **Abstract Lemma 25.2**: if `aPolyDef κ α₀ A2_poly N_mat 1 = 0` (with `∂_E N = 0`, `∂_F N = 0`,
and uniform-right translation invariance of `A2_poly`), then `N_mat` is pair-independent
(`N_mat i 3 = N_mat i 4 = N_mat i 5 = 0`) AND `N = (2 N_mat 0 1) (X₁ - X₂)(X₂ - X₃)`
(`N_mat 0 0 = 0`, `N_mat 2 2 = 0`, `N_mat 0 2 = -N_mat 0 1`, `N_mat 1 1 = -2 N_mat 0 1`, `N_mat 1 2 = N_mat 0 1`). -/
theorem lemma_25_2_abstract {κ α₀ : M} (hκ : κ ≠ 0) (hα₀ : α₀ ≠ 0)
    {A2_poly : MvPolynomial (Fin 6) M} {N_mat : Fin 6 → Fin 6 → M}
    (hN_symm : ∀ i j, N_mat i j = N_mat j i)
    (hE : ∀ j : Fin 6, N_mat 0 j + N_mat 1 j + N_mat 2 j = 0)
    (hF : ∀ j : Fin 6, N_mat 3 j + N_mat 4 j + N_mat 5 j = 0)
    (hA2_right : ∀ (t : M) (w : Fin 6 → M),
      eval (fun i : Fin 6 => w i + if 3 ≤ i.val then t else 0) A2_poly = eval w A2_poly)
    (ha1 : aPolyDef κ α₀ A2_poly N_mat 1 = 0) :
    (∀ i : Fin 6, N_mat i 3 = 0 ∧ N_mat i 4 = 0 ∧ N_mat i 5 = 0) ∧
    N_mat 0 0 = 0 ∧ N_mat 2 2 = 0 ∧ N_mat 0 2 = -N_mat 0 1 ∧
    N_mat 1 1 = -(2 * N_mat 0 1) ∧ N_mat 1 2 = N_mat 0 1 := by
  have hακ : α₀ / κ ≠ 0 := div_ne_zero hα₀ hκ
  -- Step 1: `pderiv 5 (aPolyDef ... 1) = 0` kills column 4 of `N_mat`
  have hcol4 : ∀ i : Fin 6, N_mat i 4 = 0 := by
    have hpd := congrArg (pderiv 5) ha1
    rw [map_zero] at hpd
    dsimp only [aPolyDef, upLowerIdx] at hpd
    rw [map_sub, pderiv_altPullHom_eq_zero 1 5 A2_poly (fun r => by
        fin_cases r <;> simp [altPullHom, degreeOf_X] <;>
          exact Nat.eq_zero_of_le_zero (le_trans (degreeOf_mul_le _ _ _) (by
            rw [degreeOf_C, zero_add]
            refine le_trans (degreeOf_add_le _ _ _) (max_le (le_trans (degreeOf_sub_le _ _ _)
              (max_le (by simp [degreeOf_X]) (by simp [degreeOf_X]))) (by simp [degreeOf_X]))))),
      zero_sub, neg_eq_zero, pderiv_mul, pderiv_C, zero_mul, zero_add,
      map_add, map_sub,
      pderiv_Npoly_eq_zero N_mat 1 5 (fun r => by fin_cases r <;> simp [lowPull, lowPullIdx, degreeOf_X]),
      pderiv_Npoly_eq_zero N_mat 3 5 (fun r => by fin_cases r <;> simp [lowPull, lowPullIdx, degreeOf_X]),
      sub_zero, add_zero] at hpd
    have hN0 : pderiv 5 (Npoly N_mat 0) = 0 :=
      (mul_eq_zero.mp hpd).resolve_left (by simp [hακ])
    exact N_mat_col_eq_zero_of_pderiv_Npoly_eq_zero hN_symm (ℓ := 0) (vidx := 5) (s := 4)
      rfl (fun r hr => by fin_cases r <;> first | exact absurd rfl hr | simp [lowPull, lowPullIdx, degreeOf_X]) hN0
  -- Step 2: `pderiv 9 (aPolyDef ... 1) = 0` kills column 5 of `N_mat`
  have hcol5 : ∀ i : Fin 6, N_mat i 5 = 0 := by
    have hpd := congrArg (pderiv 9) ha1
    rw [map_zero] at hpd
    dsimp only [aPolyDef, upLowerIdx] at hpd
    rw [map_sub, pderiv_altPullHom_eq_zero 1 9 A2_poly (fun r => by
        fin_cases r <;> simp [altPullHom, degreeOf_X] <;>
          exact Nat.eq_zero_of_le_zero (le_trans (degreeOf_mul_le _ _ _) (by
            rw [degreeOf_C, zero_add]
            refine le_trans (degreeOf_add_le _ _ _) (max_le (le_trans (degreeOf_sub_le _ _ _)
              (max_le (by simp [degreeOf_X]) (by simp [degreeOf_X]))) (by simp [degreeOf_X]))))),
      zero_sub, neg_eq_zero, pderiv_mul, pderiv_C, zero_mul, zero_add,
      map_add, map_sub,
      pderiv_Npoly_eq_zero N_mat 0 9 (fun r => by fin_cases r <;> simp [lowPull, lowPullIdx, degreeOf_X]),
      pderiv_Npoly_eq_zero N_mat 1 9 (fun r => by fin_cases r <;> simp [lowPull, lowPullIdx, degreeOf_X]),
      sub_zero, zero_add] at hpd
    have hN3 : pderiv 9 (Npoly N_mat 3) = 0 :=
      (mul_eq_zero.mp hpd).resolve_left (by simp [hακ])
    exact N_mat_col_eq_zero_of_pderiv_Npoly_eq_zero hN_symm (ℓ := 3) (vidx := 9) (s := 5)
      rfl (fun r hr => by fin_cases r <;> first | exact absurd rfl hr | simp [lowPull, lowPullIdx, degreeOf_X]) hN3
  -- Step 3: `∂_F N = 0` kills column 3 of `N_mat`
  have hcol3 : ∀ i : Fin 6, N_mat i 3 = 0 := fun i => by
    have h := hF i
    rw [hN_symm 3 i, hN_symm 4 i, hN_symm 5 i, hcol4 i, hcol5 i] at h
    linear_combination h
  -- Step 4: Evaluate `aPolyDef ... 1 = 0` at two pairs shifted by `(2, 1, 0, 0)` to kill `N_mat 0 0` and `N_mat 1 1 + 2 N_mat 0 1`!
  have hshift_eq : ∀ a b c : M,
      eval (![a + 2, b + 1, c, 0, 0, 0, 0, 0, 0, 0] : Fin 10 → M)
        (Npoly N_mat 0 - Npoly N_mat 1 + Npoly N_mat 3) =
      eval (![a, b, c, 0, 0, 0, 0, 0, 0, 0] : Fin 10 → M)
        (Npoly N_mat 0 - Npoly N_mat 1 + Npoly N_mat 3) := by
    intro a b c
    set v1 : Fin 10 → M := ![a, b, c, 0, 0, 0, 0, 0, 0, 0]
    set v2 : Fin 10 → M := ![a + 2, b + 1, c, 0, 0, 0, 0, 0, 0, 0]
    have h1 := congrArg (MvPolynomial.eval v1) ha1
    have h2 := congrArg (MvPolynomial.eval v2) ha1
    simp only [aPolyDef, upLowerIdx, map_sub, map_mul, eval_C, map_zero, sub_eq_zero] at h1 h2
    have hA_eq : eval v2 (altPullHom κ 1 A2_poly) = eval v1 (altPullHom κ 1 A2_poly) := by
      rw [eval_altPullHom, eval_altPullHom]
      have hw : (fun k : Fin 6 => upperJetMap ![κ, -κ, κ, 0, 0, 0] 1 v2 k.succ) =
          (fun i : Fin 6 => upperJetMap ![κ, -κ, κ, 0, 0, 0] 1 v1 i.succ + if 3 ≤ i.val then κ else 0) := by
        funext i; fin_cases i <;> simp [upperJetMap, lowerOutJet, v1, v2] <;> ring
      rw [hw]; exact hA2_right κ _
    rw [hA_eq] at h2
    have heq : (α₀ / κ) * (eval v2 (Npoly N_mat 0 - Npoly N_mat 1 + Npoly N_mat 3) -
        eval v1 (Npoly N_mat 0 - Npoly N_mat 1 + Npoly N_mat 3)) = 0 := by
      linear_combination h1 - h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hακ)
  have hN02 : N_mat 0 2 = -(N_mat 0 0 + N_mat 0 1) := by
    have h := hE 0; rw [hN_symm 1 0, hN_symm 2 0] at h; linear_combination h
  have hN12 : N_mat 1 2 = -(N_mat 0 1 + N_mat 1 1) := by
    have h := hE 1; rw [hN_symm 2 1] at h; linear_combination h
  have hN22 : N_mat 2 2 = N_mat 0 0 + 2 * N_mat 0 1 + N_mat 1 1 := by
    have h := hE 2; linear_combination h - hN02 - hN12
  have hpair_zero : ∀ i j : Fin 6, 3 ≤ i.val ∨ 3 ≤ j.val → N_mat i j = 0 := fun i j hij => by
    rcases hij with hi | hj
    · rw [hN_symm]
      match i with
      | 3 => exact hcol3 j
      | 4 => exact hcol4 j
      | 5 => exact hcol5 j
    · match j with
      | 3 => exact hcol3 i
      | 4 => exact hcol4 i
      | 5 => exact hcol5 i
  have hev_N : ∀ (ℓ : Fin 4) (x0 x1 x2 x3 : M),
      eval (![x0, x1, x2, x3, 0, 0, 0, 0, 0, 0] : Fin 10 → M) (Npoly N_mat ℓ) =
      let z0 := match ℓ with | 0 => x0 | 1 => x0 | 2 => x0 | 3 => x1
      let z1 := match ℓ with | 0 => x1 | 1 => x1 | 2 => x2 | 3 => x2
      let z2 := match ℓ with | 0 => x2 | 1 => x3 | 2 => x3 | 3 => x3
      N_mat 0 0 * z0 * z0 + 2 * N_mat 0 1 * z0 * z1 + 2 * N_mat 0 2 * z0 * z2 +
        N_mat 1 1 * z1 * z1 + 2 * N_mat 1 2 * z1 * z2 + N_mat 2 2 * z2 * z2 := by
    intro ℓ x0 x1 x2 x3
    simp only [Npoly, map_sum, map_mul, eval_C, Fin.sum_univ_six, hN_symm 1 0, hN_symm 2 0, hN_symm 2 1,
      hpair_zero _ 3 (Or.inr (by decide)), hpair_zero _ 4 (Or.inr (by decide)), hpair_zero _ 5 (Or.inr (by decide)),
      hpair_zero 3 _ (Or.inl (by decide)), hpair_zero 4 _ (Or.inl (by decide)), hpair_zero 5 _ (Or.inl (by decide)),
      zero_mul, add_zero, zero_add]
    fin_cases ℓ <;> simp [lowPull, lowPullIdx] <;> ring
  have hpt1 := hshift_eq 0 0 0
  simp only [map_add, map_sub, hev_N] at hpt1
  have hN00 : N_mat 0 0 = 0 := by linear_combination hpt1
  have hpt2 := hshift_eq 0 0 1
  simp only [map_add, map_sub, hev_N, hN00, hN02, hN12, hN22] at hpt2
  have hN11 : N_mat 1 1 = -(2 * N_mat 0 1) := by
    have h2 : 2 * (N_mat 1 1 + 2 * N_mat 0 1) = 0 := by linear_combination -hpt2
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
  refine ⟨fun i => ⟨hcol3 i, hcol4 i, hcol5 i⟩, hN00, ?_, ?_, hN11, ?_⟩
  · rw [hN22, hN00, hN11]; ring
  · rw [hN02, hN00]; ring
  · rw [hN12, hN11]; ring

/-- Helper: if `w₁ * a₃ - w₃ * a₁ = r * a₁ * a₃` in `MvPolynomial (Fin 10) M` with `w₁, w₃, r`
independent of `X 5`, `a₁, a₃` of degree `≤ 1` in `X 5`, and `w₁, w₃, r, a₁, a₃` all nonzero,
then `a₁` and `a₃` are BOTH independent of `X 5`! -/
private lemma linear_den_indep_of_cross {w1 w3 r a1 a3 : MvPolynomial (Fin 10) M}
    (hw1_ne : w1 ≠ 0) (hw3_ne : w3 ≠ 0) (hr_ne : r ≠ 0) (ha1_ne : a1 ≠ 0) (ha3_ne : a3 ≠ 0)
    (hw1_d : w1.degreeOf 5 = 0) (hw3_d : w3.degreeOf 5 = 0) (hr_d : r.degreeOf 5 = 0)
    (ha1_d : a1.degreeOf 5 ≤ 1) (ha3_d : a3.degreeOf 5 ≤ 1)
    (hcross : w1 * a3 - w3 * a1 = r * a1 * a3) :
    pderiv 5 a1 = 0 ∧ pderiv 5 a3 = 0 := by
  set P1 := pderiv (5 : Fin 10) a1
  set Q1 := aeval (Function.update (X : Fin 10 → MvPolynomial (Fin 10) M) 5 0) a1
  obtain ⟨ha1_eq, hP1, hQ1⟩ := affine_decomp_var 5 ha1_d
  set P3 := pderiv (5 : Fin 10) a3
  set Q3 := aeval (Function.update (X : Fin 10 → MvPolynomial (Fin 10) M) 5 0) a3
  obtain ⟨ha3_eq, hP3, hQ3⟩ := affine_decomp_var 5 ha3_d
  have h1 := congrArg (pderiv (5 : Fin 10)) hcross
  have h2 := congrArg (pderiv (5 : Fin 10)) h1
  have hpd0 : ∀ f : MvPolynomial (Fin 10) M, f.degreeOf 5 = 0 → pderiv 5 f = 0 :=
    fun f hf => pderiv_eq_zero_of_degreeOf_eq_zero hf
  have hpd_a1 : pderiv 5 a1 = P1 := rfl
  have hpd_a3 : pderiv 5 a3 = P3 := rfl
  have hpd2_a1 : pderiv 5 (pderiv 5 a1) = 0 := hpd0 P1 hP1
  have hpd2_a3 : pderiv 5 (pderiv 5 a3) = 0 := hpd0 P3 hP3
  simp only [map_sub, map_add, pderiv_mul, hpd0 w1 hw1_d, hpd0 w3 hw3_d, hpd0 r hr_d, hpd_a1, hpd_a3,
    hpd0 P1 hP1, hpd0 P3 hP3, hpd2_a1, hpd2_a3, zero_mul, mul_zero, zero_add, add_zero, sub_self] at h1 h2
  have hP1P3 : P1 * P3 = 0 := by
    have h2' : 2 * r * (P1 * P3) = 0 := by linear_combination -h2
    exact (mul_eq_zero.mp h2').resolve_left (mul_ne_zero two_ne_zero hr_ne)
  rcases mul_eq_zero.mp hP1P3 with hP1z | hP3z
  · by_cases hP3z : P3 = 0
    · exact ⟨hP1z, hP3z⟩
    · simp only [hP1z, mul_zero, zero_mul, zero_add, sub_zero] at h1
      have hw1_eq : w1 = r * a1 :=
        sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h1 : (w1 - r * a1) * P3 = 0)).resolve_right hP3z)
      rw [hw1_eq] at hcross
      have hw3a1 : w3 * a1 = 0 := by linear_combination -hcross
      exact absurd ((mul_eq_zero.mp hw3a1).resolve_left hw3_ne) ha1_ne
  · by_cases hP1z : P1 = 0
    · exact ⟨hP1z, hP3z⟩
    · simp only [hP3z, mul_zero, zero_mul, zero_sub, add_zero] at h1
      have hw3_eq : w3 = -(r * a3) :=
        eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp (by linear_combination -h1 : (w3 + r * a3) * P1 = 0)).resolve_right hP1z)
      rw [hw3_eq] at hcross
      have hw1a3 : w1 * a3 = 0 := by linear_combination hcross
      exact absurd ((mul_eq_zero.mp hw1a3).resolve_left hw1_ne) ha3_ne

set_option maxHeartbeats 1200000 in
/-- **Abstract Proposition 25.1 (§25.2)**:
from `(25.3)` (`wPoly u * aPoly k - wPoly k * aPoly u = C κ * (ellPoly u - ellPoly k) * aPoly u * aPoly k`),
tangent identities (`∂_E N = 0`, `∂_F N = 0`, `N_mat 3 3 = N_mat 4 4 = N_mat 5 5 = 0`),
uniform-left translation invariance of `A2_poly` and `W3_poly`, and uniform-right translation
invariance of `A2_poly`, conclude `aPoly 1 = 0` and hence the full Lemma 25.2 conclusion! -/
theorem prop_25_1_abstract {κ α₀ : M} (hκ : κ ≠ 0) (hα₀ : α₀ ≠ 0)
    {A2_poly W3_poly : MvPolynomial (Fin 6) M} {N_mat : Fin 6 → Fin 6 → M}
    (hN_symm : ∀ i j, N_mat i j = N_mat j i)
    (hE : ∀ j : Fin 6, N_mat 0 j + N_mat 1 j + N_mat 2 j = 0)
    (hF : ∀ j : Fin 6, N_mat 3 j + N_mat 4 j + N_mat 5 j = 0)
    (hN33 : N_mat 3 3 = 0) (hN44 : N_mat 4 4 = 0) (hN55 : N_mat 5 5 = 0)
    (hA2_left : ∀ (t : M) (w : Fin 6 → M),
      eval (fun i : Fin 6 => w i + if i.val < 3 then t else 0) A2_poly = eval w A2_poly)
    (hA2_right : ∀ (t : M) (w : Fin 6 → M),
      eval (fun i : Fin 6 => w i + if 3 ≤ i.val then t else 0) A2_poly = eval w A2_poly)
    (hW3_left : ∀ (t : M) (w : Fin 6 → M),
      eval (fun i : Fin 6 => w i + if i.val < 3 then t else 0) W3_poly = eval w W3_poly)
    (hcross : ∀ u k : Fin 4,
      altPullHom κ u W3_poly * aPolyDef κ α₀ A2_poly N_mat k -
        altPullHom κ k W3_poly * aPolyDef κ α₀ A2_poly N_mat u =
      C κ * (ellPoly u - ellPoly k) * aPolyDef κ α₀ A2_poly N_mat u * aPolyDef κ α₀ A2_poly N_mat k) :
    (∀ i : Fin 6, N_mat i 3 = 0 ∧ N_mat i 4 = 0 ∧ N_mat i 5 = 0) ∧
    N_mat 0 0 = 0 ∧ N_mat 2 2 = 0 ∧ N_mat 0 2 = -N_mat 0 1 ∧
    N_mat 1 1 = -(2 * N_mat 0 1) ∧ N_mat 1 2 = N_mat 0 1 := by
  let aP : Fin 4 → MvPolynomial (Fin 10) M := aPolyDef κ α₀ A2_poly N_mat
  let wP : Fin 4 → MvPolynomial (Fin 10) M := fun u => altPullHom κ u W3_poly
  by_cases ha1_zero : aP 1 = 0
  · exact lemma_25_2_abstract hκ hα₀ hN_symm hE hF hA2_right ha1_zero
  -- Otherwise `aP 1 ≠ 0`: derive a contradiction via §25.2!
  exfalso
  have hακ : α₀ / κ ≠ 0 := div_ne_zero hα₀ hκ
  -- Helper: `altPullHom κ u` is injective
  have hpull_inj : ∀ u : Fin 4, Function.Injective (altPullHom κ u) := fun u P Q hPQ => by
    have h1 := congrArg (coordFwd κ) hPQ
    rw [coordFwd_altPullHom hκ u P, coordFwd_altPullHom hκ u Q] at h1
    exact rename_injective (pullIdx u) (pullIdx_injective u) h1
  have hpd_alt0 : ∀ (u : Fin 4) (j : Fin 10) (P : MvPolynomial (Fin 6) M),
      (u = 2 ∧ (j = 4 ∨ j = 8)) ∨ (u = 1 ∧ (j = 5 ∨ j = 6)) ∨ (u = 3 ∧ j = 5) →
      pderiv j (altPullHom κ u P) = 0 := by
    intro u j P huj
    refine pderiv_altPullHom_eq_zero u j P fun r => degreeOf_eq_zero_of_pderiv_eq_zero ?_
    rcases huj with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
      fin_cases r <;> simp [altPullHom, pderiv_mul, pderiv_C, pderiv_X]
  -- Step 1: `W3_poly ≠ 0` (else `C κ * (ellPoly 1 - ellPoly 2) * aP 1 * aP 2 = 0`, forcing `aP 2 = 0`,
  -- which kills `N_mat` pair columns and forces `aP 1 = 0` — wait: even simpler, if `W3_poly = 0` then
  -- `aP 2 = 0` AND `aP 0 = 0` AND `aP 3 = 0` since `ellPoly 1 ≠ ellPoly k` for all `k ≠ 1`,
  -- so `aP 0 = 0` kills `X 4`? No: `aP 2 = 0` kills `X 4` (slot 3 in `N_poly 0`) and `X 8` (slot 4 in `N_poly 3`)!)
  have hW3_ne : W3_poly ≠ 0 := by
    intro hW0
    have hw0 : ∀ u : Fin 4, wP u = 0 := fun u => by simp [wP, hW0]
    have ha2_zero : aP 2 = 0 := by
      have hc := hcross 1 2
      change wP 1 * aP 2 - wP 2 * aP 1 = C κ * (ellPoly 1 - ellPoly 2) * aP 1 * aP 2 at hc
      rw [hw0 1, hw0 2, zero_mul, zero_mul, sub_self] at hc
      have hell_ne : (ellPoly 1 - ellPoly 2 : MvPolynomial (Fin 10) M) ≠ 0 := fun h => by
        have := congrArg (MvPolynomial.eval (Pi.single 4 (1 : M))) h; simp [ellPoly] at this
      have h1 : C κ * (ellPoly 1 - ellPoly 2) * aP 1 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by simp [hκ]) hell_ne) ha1_zero
      exact (mul_eq_zero.mp hc.symm).resolve_left h1
    have ha3_zero : aP 3 = 0 := by
      have hc := hcross 1 3
      change wP 1 * aP 3 - wP 3 * aP 1 = C κ * (ellPoly 1 - ellPoly 3) * aP 1 * aP 3 at hc
      rw [hw0 1, hw0 3, zero_mul, zero_mul, sub_self] at hc
      have hell_ne : (ellPoly 1 - ellPoly 3 : MvPolynomial (Fin 10) M) ≠ 0 := fun h => by
        have := congrArg (MvPolynomial.eval (Pi.single 4 (1 : M))) h; simp [ellPoly] at this
      exact (mul_eq_zero.mp hc.symm).resolve_left (mul_ne_zero (mul_ne_zero (by simp [hκ]) hell_ne) ha1_zero)
    -- From `aP 2 = 0`: `pderiv 4` kills col 3 (`Npoly 0` slot 3), `pderiv 8` kills col 4 (`Npoly 3` slot 4), `∂_F` kills col 5!
    have hcol3 : ∀ i : Fin 6, N_mat i 3 = 0 := by
      have hpd := congrArg (pderiv 4) ha2_zero
      rw [map_zero] at hpd; dsimp only [aP, aPolyDef, upLowerIdx] at hpd
      rw [map_sub, hpd_alt0 2 4 A2_poly (Or.inl ⟨rfl, Or.inl rfl⟩),
        zero_sub, neg_eq_zero, pderiv_mul, pderiv_C, zero_mul, zero_add, map_add, map_sub,
        pderiv_Npoly_eq_zero N_mat 2 4 (fun r => by fin_cases r <;> simp [lowPull, lowPullIdx, degreeOf_X]),
        pderiv_Npoly_eq_zero N_mat 3 4 (fun r => by fin_cases r <;> simp [lowPull, lowPullIdx, degreeOf_X]),
        sub_zero, add_zero] at hpd
      exact N_mat_col_eq_zero_of_pderiv_Npoly_eq_zero hN_symm (ℓ := 0) (vidx := 4) (s := 3) rfl
        (fun r hr => by fin_cases r <;> first | exact absurd rfl hr | simp [lowPull, lowPullIdx, degreeOf_X])
        ((mul_eq_zero.mp hpd).resolve_left (by simp [hακ]))
    have hcol4 : ∀ i : Fin 6, N_mat i 4 = 0 := by
      have hpd := congrArg (pderiv 8) ha2_zero
      rw [map_zero] at hpd; dsimp only [aP, aPolyDef, upLowerIdx] at hpd
      rw [map_sub, hpd_alt0 2 8 A2_poly (Or.inl ⟨rfl, Or.inr rfl⟩),
        zero_sub, neg_eq_zero, pderiv_mul, pderiv_C, zero_mul, zero_add, map_add, map_sub,
        pderiv_Npoly_eq_zero N_mat 0 8 (fun r => by fin_cases r <;> simp [lowPull, lowPullIdx, degreeOf_X]),
        pderiv_Npoly_eq_zero N_mat 2 8 (fun r => by fin_cases r <;> simp [lowPull, lowPullIdx, degreeOf_X]),
        sub_zero, zero_add] at hpd
      exact N_mat_col_eq_zero_of_pderiv_Npoly_eq_zero hN_symm (ℓ := 3) (vidx := 8) (s := 4) rfl
        (fun r hr => by fin_cases r <;> first | exact absurd rfl hr | simp [lowPull, lowPullIdx, degreeOf_X])
        ((mul_eq_zero.mp hpd).resolve_left (by simp [hακ]))
    have hcol5 : ∀ i : Fin 6, N_mat i 5 = 0 := fun i => by
      have h := hF i; rw [hN_symm 3 i, hN_symm 4 i, hN_symm 5 i, hcol3 i, hcol4 i] at h; linear_combination h
    -- Now `aP 2 = 0` determines `A2_poly` on `Fin 6 → M` via `aP 2 = 0` AND `aP 3 = 0`:
    -- In fact, `aP 2 = 0` forces `N_mat 0 0 = N_mat 2 2 = 0`, `N_mat 1 1 = -2 N_mat 0 1`, `N_mat 0 2 = -N_mat 0 1`, `N_mat 1 2 = N_mat 0 1`
    -- (mirror of Lemma 25.2!), which forces `aP 1 = 0`, contradicting `ha1_zero`!
    have hshift2 : ∀ a b c d : M,
        eval (![a, b, c + 1, d + 2, 0, 0, 0, 0, 0, 0] : Fin 10 → M)
          (Npoly N_mat 0 - Npoly N_mat 2 + Npoly N_mat 3) =
        eval (![a, b, c, d, 0, 0, 0, 0, 0, 0] : Fin 10 → M)
          (Npoly N_mat 0 - Npoly N_mat 2 + Npoly N_mat 3) := by
      intro a b c d
      set v1 : Fin 10 → M := ![a, b, c, d, 0, 0, 0, 0, 0, 0]
      set v2 : Fin 10 → M := ![a, b, c + 1, d + 2, 0, 0, 0, 0, 0, 0]
      have h1 := congrArg (MvPolynomial.eval v1) ha2_zero
      have h2 := congrArg (MvPolynomial.eval v2) ha2_zero
      simp only [aP, aPolyDef, upLowerIdx, map_sub, map_mul, eval_C, map_zero, sub_eq_zero] at h1 h2
      have hA_eq : eval v2 (altPullHom κ 2 A2_poly) = eval v1 (altPullHom κ 2 A2_poly) := by
        rw [eval_altPullHom, eval_altPullHom]
        have hw : (fun k : Fin 6 => upperJetMap ![κ, -κ, κ, 0, 0, 0] 2 v2 k.succ) =
            (fun i : Fin 6 => upperJetMap ![κ, -κ, κ, 0, 0, 0] 2 v1 i.succ + if 3 ≤ i.val then κ else 0) := by
          funext i; fin_cases i <;> simp [upperJetMap, lowerOutJet, v1, v2] <;> ring
        rw [hw]; exact hA2_right κ _
      rw [hA_eq] at h2
      have heq : (α₀ / κ) * (eval v2 (Npoly N_mat 0 - Npoly N_mat 2 + Npoly N_mat 3) -
          eval v1 (Npoly N_mat 0 - Npoly N_mat 2 + Npoly N_mat 3)) = 0 := by
        linear_combination h1 - h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hακ)
    have hN02 : N_mat 0 2 = -(N_mat 0 0 + N_mat 0 1) := by
      have h := hE 0; rw [hN_symm 1 0, hN_symm 2 0] at h; linear_combination h
    have hN12 : N_mat 1 2 = -(N_mat 0 1 + N_mat 1 1) := by
      have h := hE 1; rw [hN_symm 2 1] at h; linear_combination h
    have hN22 : N_mat 2 2 = N_mat 0 0 + 2 * N_mat 0 1 + N_mat 1 1 := by
      have h := hE 2; linear_combination h - hN02 - hN12
    have hpair_zero : ∀ i j : Fin 6, 3 ≤ i.val ∨ 3 ≤ j.val → N_mat i j = 0 := fun i j hij => by
      rcases hij with hi | hj
      · rw [hN_symm]; match i with | 3 => exact hcol3 j | 4 => exact hcol4 j | 5 => exact hcol5 j
      · match j with | 3 => exact hcol3 i | 4 => exact hcol4 i | 5 => exact hcol5 i
    have hev_N : ∀ (ℓ : Fin 4) (v : Fin 10 → M),
        eval v (Npoly N_mat ℓ) =
        let z0 := match ℓ with | 0 => v 0 | 1 => v 0 | 2 => v 0 | 3 => v 1
        let z1 := match ℓ with | 0 => v 1 | 1 => v 1 | 2 => v 2 | 3 => v 2
        let z2 := match ℓ with | 0 => v 2 | 1 => v 3 | 2 => v 3 | 3 => v 3
        N_mat 0 0 * z0 * z0 + 2 * N_mat 0 1 * z0 * z1 + 2 * N_mat 0 2 * z0 * z2 +
          N_mat 1 1 * z1 * z1 + 2 * N_mat 1 2 * z1 * z2 + N_mat 2 2 * z2 * z2 := by
      intro ℓ v
      simp only [Npoly, map_sum, map_mul, eval_C, Fin.sum_univ_six, hN_symm 1 0, hN_symm 2 0, hN_symm 2 1,
        hpair_zero _ 3 (Or.inr (by decide)), hpair_zero _ 4 (Or.inr (by decide)), hpair_zero _ 5 (Or.inr (by decide)),
        hpair_zero 3 _ (Or.inl (by decide)), hpair_zero 4 _ (Or.inl (by decide)), hpair_zero 5 _ (Or.inl (by decide)),
        zero_mul, add_zero, zero_add]
      fin_cases ℓ <;> simp [lowPull, lowPullIdx] <;> ring
    have hpt1 := hshift2 0 0 0 0
    have hpt2 := hshift2 0 1 0 0
    simp only [map_add, map_sub, hev_N] at hpt1 hpt2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
      Matrix.tail_cons, zero_add] at hpt1 hpt2
    have hN22z : N_mat 2 2 = 0 := by linear_combination hpt1
    have hN11 : N_mat 1 1 = -(2 * N_mat 0 1) := by
      have h2 : 2 * (N_mat 1 1 + 2 * N_mat 0 1) = 0 := by
        linear_combination hpt2 - 4 * hN02 - 2 * hN12 - 4 * hN22 + 3 * hN22z
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
    have hN00z : N_mat 0 0 = 0 := by linear_combination hN22z - hN22 - hN11
    -- Hence `A2_poly = -(2 α₀ N_mat 0 1 / κ³) * (X 3 - X 4) * (X 4 - X 5)` via injectivity of `altPullHom κ 2`,
    -- which forces `aP 1 = 0`, contradicting `ha1_zero`!
    let lam : M := 2 * N_mat 0 1
    let Hpoly : MvPolynomial (Fin 6) M := C (-(α₀ * lam / κ ^ 3)) * (X 3 - X 4) * (X 4 - X 5)
    have hA2_eq : A2_poly = Hpoly := by
      apply hpull_inj 2
      apply MvPolynomial.funext; intro v
      have h2v := congrArg (MvPolynomial.eval v) ha2_zero
      simp only [aP, aPolyDef, upLowerIdx, map_sub, map_add, map_mul, eval_C, map_zero, sub_eq_zero] at h2v
      rw [h2v, hev_N 0 v, hev_N 2 v, hev_N 3 v, hN02, hN12, hN00z, hN22z, hN11, eval_altPullHom]
      simp [Hpoly, upperJetMap, lowerOutJet, lam]
      field_simp [hκ]; ring
    apply ha1_zero
    apply MvPolynomial.funext; intro v
    simp only [aP, aPolyDef, upLowerIdx, map_sub, map_add, map_mul, eval_C, map_zero, hA2_eq,
      eval_altPullHom, hev_N 0 v, hev_N 1 v, hev_N 3 v, hN02, hN12, hN00z, hN22z, hN11]
    simp [Hpoly, upperJetMap, lowerOutJet, lam]
    field_simp [hκ]; ring
  -- Step 2: All four `wP u ≠ 0` and hence all four `aP u ≠ 0`!
  have hw_ne : ∀ u : Fin 4, wP u ≠ 0 := fun u hz => hW3_ne (hpull_inj u (by simpa [wP] using hz))
  have ha_ne : ∀ u : Fin 4, aP u ≠ 0 := fun u hz => by
    have hc := hcross u 1
    change wP u * aP 1 - wP 1 * aP u = C κ * (ellPoly u - ellPoly 1) * aP u * aP 1 at hc
    rw [hz, mul_zero, mul_zero, zero_mul, sub_zero] at hc
    exact (mul_eq_zero.mp hc).elim (hw_ne u) ha1_zero
  -- Step 3: Apply `linear_den_indep_of_cross` to `(u, k) = (1, 3)` in variable `X 5`!
  have hw_d5 : ∀ u : Fin 4, u = 1 ∨ u = 3 → (wP u).degreeOf 5 = 0 := by
    intro u hu
    refine degreeOf_eq_zero_of_pderiv_eq_zero ?_
    rcases hu with rfl | rfl
    · exact hpd_alt0 1 5 W3_poly (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
    · exact hpd_alt0 3 5 W3_poly (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hell_d5 : (C κ * (ellPoly 1 - ellPoly 3) : MvPolynomial (Fin 10) M).degreeOf 5 = 0 := by
    refine degreeOf_eq_zero_of_pderiv_eq_zero ?_
    simp [ellPoly, pderiv_mul, pderiv_C, pderiv_X]
  have hell_ne : (C κ * (ellPoly 1 - ellPoly 3) : MvPolynomial (Fin 10) M) ≠ 0 :=
    mul_ne_zero (by simp [hκ]) (fun h => by
      have := congrArg (eval (Pi.single 4 (1 : M))) h; simp [ellPoly] at this)
  have ha_d5 : ∀ u : Fin 4, u = 1 ∨ u = 3 → (aP u).degreeOf 5 ≤ 1 := by
    intro u hu
    -- `pderiv 5 (pderiv 5 (aP u)) = 0` since `N_mat 4 4 = 0` and `N_mat 3 3 = 0`!
    have hpd2 : pderiv 5 (pderiv 5 (aP u)) = 0 := by
      rcases hu with rfl | rfl
      · -- `u = 1`: `X 5` appears only in `Npoly 0` at slot 4; second derivative is `2 * C (N_mat 4 4) = 0`!
        have h1 : pderiv 5 (aP 1) = -(C (α₀ / κ) * pderiv 5 (Npoly N_mat 0)) := by
          dsimp only [aP, aPolyDef, upLowerIdx]
          rw [map_sub, hpd_alt0 1 5 A2_poly (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)),
            zero_sub, pderiv_mul, pderiv_C, zero_mul, zero_add, map_add, map_sub,
            pderiv_Npoly_eq_zero N_mat 1 5 (fun r => by fin_cases r <;> simp [lowPull, lowPullIdx, degreeOf_X]),
            pderiv_Npoly_eq_zero N_mat 3 5 (fun r => by fin_cases r <;> simp [lowPull, lowPullIdx, degreeOf_X]),
            sub_zero, add_zero]
        rw [h1, map_neg, pderiv_mul, pderiv_C, zero_mul, zero_add]
        have h2 : pderiv 5 (pderiv 5 (Npoly N_mat 0)) = 0 := by
          simp only [Npoly, map_sum, pderiv_mul, pderiv_C, zero_mul, zero_add]
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
          fin_cases i <;> fin_cases j <;> simp [lowPull, lowPullIdx, pderiv_X, pderiv_C, hN44]
        rw [h2, mul_zero, neg_zero]
      · -- `u = 3`: `X 5` appears only in `Npoly 2` at slot 3; second derivative is `2 * C (N_mat 3 3) = 0`!
        have h1 : pderiv 5 (aP 3) = C (α₀ / κ) * pderiv 5 (Npoly N_mat 2) := by
          dsimp only [aP, aPolyDef, upLowerIdx]
          rw [map_sub, hpd_alt0 3 5 A2_poly (Or.inr (Or.inr ⟨rfl, rfl⟩)),
            zero_sub, pderiv_mul, pderiv_C, zero_mul, zero_add, map_add, map_sub,
            pderiv_Npoly_eq_zero N_mat 1 5 (fun r => by fin_cases r <;> simp [lowPull, lowPullIdx, degreeOf_X]),
            pderiv_Npoly_eq_zero N_mat 3 5 (fun r => by fin_cases r <;> simp [lowPull, lowPullIdx, degreeOf_X]),
            zero_sub, add_zero, mul_neg, neg_neg]
        rw [h1, pderiv_mul, pderiv_C, zero_mul, zero_add]
        have h2 : pderiv 5 (pderiv 5 (Npoly N_mat 2)) = 0 := by
          simp only [Npoly, map_sum, pderiv_mul, pderiv_C, zero_mul, zero_add]
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
          fin_cases i <;> fin_cases j <;> simp [lowPull, lowPullIdx, pderiv_X, pderiv_C, hN33]
        rw [h2, mul_zero]
    -- `pderiv 5 (pderiv 5 P) = 0` in `CharZero M` implies `P.degreeOf 5 ≤ 1`!
    by_contra hgt
    have hge : 2 ≤ (aP u).degreeOf 5 := by omega
    -- Wait: `degreeOf_eq_zero_of_pderiv_eq_zero` applied to `pderiv 5 (aP u)` gives `(pderiv 5 (aP u)).degreeOf 5 = 0`,
    -- which implies `(aP u).degreeOf 5 ≤ 1`!
    have hpd1_0 : (pderiv 5 (aP u)).degreeOf 5 = 0 := degreeOf_eq_zero_of_pderiv_eq_zero hpd2
    obtain ⟨m, hm, hmd⟩ : ∃ m ∈ (aP u).support, m 5 = (aP u).degreeOf 5 := by
      have hne_s : (aP u).support.Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr fun h => ha_ne u (support_eq_empty.mp h)
      obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (aP u).support (fun m => m 5) hne_s
      refine ⟨m, hm, le_antisymm (le_degreeOf_of_mem_support 5 hm) ?_⟩
      rw [degreeOf_eq_sup]
      exact Finset.sup_le fun n hn => hmax n hn
    have hpos : m 5 ≠ 0 := by omega
    have hcoeff : (pderiv 5 (aP u)).coeff (m - Finsupp.single 5 1) ≠ 0 := by
      rw [coeff_pderiv]
      have hadd : m - Finsupp.single 5 1 + Finsupp.single 5 1 = m := by
        ext j; by_cases hj : j = 5
        · subst hj; simp; omega
        · simp [hj, Finsupp.single_eq_of_ne (Ne.symm hj)]
      rw [hadd]
      have hcast : (((m - Finsupp.single 5 1 : Fin 10 →₀ ℕ) 5 : ℕ) + 1 : M) ≠ 0 := by norm_cast
      exact mul_ne_zero (mem_support_iff.mp hm) hcast
    have hle := le_degreeOf_of_mem_support 5 (mem_support_iff.mpr hcoeff)
    rw [hpd1_0] at hle
    simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same] at hle
    omega
  obtain ⟨hpd5_a1, hpd5_a3⟩ := linear_den_indep_of_cross (hw_ne 1) (hw_ne 3) hell_ne (ha_ne 1) (ha_ne 3)
    (hw_d5 1 (Or.inl rfl)) (hw_d5 3 (Or.inr rfl)) hell_d5 (ha_d5 1 (Or.inl rfl)) (ha_d5 3 (Or.inr rfl))
    (hcross 1 3)
  -- Step 4: `hpd5_a1` kills column 4, `hpd5_a3` kills column 3, `∂_F N = 0` kills column 5!
  have hcol4 : ∀ i : Fin 6, N_mat i 4 = 0 := by
    dsimp only [aP, aPolyDef, upLowerIdx] at hpd5_a1
    rw [map_sub, hpd_alt0 1 5 A2_poly (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)),
      zero_sub, neg_eq_zero, pderiv_mul, pderiv_C, zero_mul, zero_add, map_add, map_sub,
      pderiv_Npoly_eq_zero N_mat 1 5 (fun r => by fin_cases r <;> simp [lowPull, lowPullIdx, degreeOf_X]),
      pderiv_Npoly_eq_zero N_mat 3 5 (fun r => by fin_cases r <;> simp [lowPull, lowPullIdx, degreeOf_X]),
      sub_zero, add_zero] at hpd5_a1
    exact N_mat_col_eq_zero_of_pderiv_Npoly_eq_zero hN_symm (ℓ := 0) (vidx := 5) (s := 4) rfl
      (fun r hr => by fin_cases r <;> first | exact absurd rfl hr | simp [lowPull, lowPullIdx, degreeOf_X])
      ((mul_eq_zero.mp hpd5_a1).resolve_left (by simp [hακ]))
  have hcol3 : ∀ i : Fin 6, N_mat i 3 = 0 := by
    dsimp only [aP, aPolyDef, upLowerIdx] at hpd5_a3
    rw [map_sub, hpd_alt0 3 5 A2_poly (Or.inr (Or.inr ⟨rfl, rfl⟩)),
      zero_sub, neg_eq_zero, pderiv_mul, pderiv_C, zero_mul, zero_add, map_add, map_sub,
      pderiv_Npoly_eq_zero N_mat 1 5 (fun r => by fin_cases r <;> simp [lowPull, lowPullIdx, degreeOf_X]),
      pderiv_Npoly_eq_zero N_mat 3 5 (fun r => by fin_cases r <;> simp [lowPull, lowPullIdx, degreeOf_X]),
      zero_sub, add_zero, mul_neg, neg_eq_zero] at hpd5_a3
    exact N_mat_col_eq_zero_of_pderiv_Npoly_eq_zero hN_symm (ℓ := 2) (vidx := 5) (s := 3) rfl
      (fun r hr => by fin_cases r <;> first | exact absurd rfl hr | simp [lowPull, lowPullIdx, degreeOf_X])
      ((mul_eq_zero.mp hpd5_a3).resolve_left (by simp [hακ]))
  have hcol5 : ∀ i : Fin 6, N_mat i 5 = 0 := fun i => by
    have h := hF i; rw [hN_symm 3 i, hN_symm 4 i, hN_symm 5 i, hcol3 i, hcol4 i] at h; linear_combination h
  -- Step 5: Now `Npoly N_mat ℓ` is completely independent of all pair variables `X 4..X 9`!
  -- Work in `F = FractionRing (MvPolynomial (Fin 10) M)` and show `T = C κ * ellPoly u - wP u / aP u`
  -- is fixed by shifting each of `X 4, X 5, X 6` by `+1`, hence by shifting `(X 4, X 5, X 6) ↦ (X 4 + 1, X 5 + 1, X 6 + 1)`,
  -- which fixes `wP 0` and `aP 0` while adding `κ` to `C κ * ellPoly 0`, contradiction!
  let F := FractionRing (MvPolynomial (Fin 10) M)
  let ι : MvPolynomial (Fin 10) M →+* F := algebraMap (MvPolynomial (Fin 10) M) F
  let T : F := ι (C κ * ellPoly 0) - ι (wP 0) / ι (aP 0)
  have hι_ne : ∀ P : MvPolynomial (Fin 10) M, P ≠ 0 → ι P ≠ 0 := fun P hP hz =>
    hP (IsFractionRing.injective (MvPolynomial (Fin 10) M) F (by rwa [map_zero]))
  have hT_eq : ∀ u : Fin 4, T = ι (C κ * ellPoly u) - ι (wP u) / ι (aP u) := fun u => by
    have hc := congrArg ι (hcross 0 u)
    change ι (wP 0 * aP u - wP u * aP 0) = ι (C κ * (ellPoly 0 - ellPoly u) * aP 0 * aP u) at hc
    simp only [map_sub, map_mul] at hc
    have h0 := hι_ne _ (ha_ne 0)
    have hu := hι_ne _ (ha_ne u)
    dsimp only [T]
    apply mul_right_cancel₀ (mul_ne_zero h0 hu)
    have hd0 : ι (wP 0) / ι (aP 0) * (ι (aP 0) * ι (aP u)) = ι (wP 0) * ι (aP u) := by
      rw [← mul_assoc, div_mul_cancel₀ _ h0]
    have hdu : ι (wP u) / ι (aP u) * (ι (aP 0) * ι (aP u)) = ι (wP u) * ι (aP 0) := by
      rw [mul_comm (ι (aP 0)) (ι (aP u)), ← mul_assoc, div_mul_cancel₀ _ hu]
    simp only [sub_mul, hd0, hdu, map_mul]
    linear_combination -hc
  -- Single-variable shift automorphism `shiftVar j : MvPolynomial (Fin 10) M →ₐ[M] MvPolynomial (Fin 10) M`
  let shiftVar (j : Fin 10) : MvPolynomial (Fin 10) M →ₐ[M] MvPolynomial (Fin 10) M :=
    aeval (fun i => if i = j then X i + 1 else X i)
  have hshift_inj : ∀ j : Fin 10, Function.Injective (shiftVar j) := fun j => by
    let invShift : MvPolynomial (Fin 10) M →ₐ[M] MvPolynomial (Fin 10) M :=
      aeval (fun i => if i = j then X i - 1 else X i)
    have hcomp : invShift.comp (shiftVar j) = AlgHom.id M _ := by
      apply MvPolynomial.algHom_ext; intro i
      by_cases hij : i = j
      · subst hij; simp [shiftVar, invShift]
      · simp [shiftVar, invShift, hij]
    exact Function.LeftInverse.injective (g := invShift) (fun P => AlgHom.congr_fun hcomp P)
  have hshift_fix_of_deg0 : ∀ (j : Fin 10) (P : MvPolynomial (Fin 10) M),
      P.degreeOf j = 0 → shiftVar j P = P := fun j P h0 => by
    conv_lhs => rw [P.as_sum]
    conv_rhs => rw [P.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmj : m j = 0 := Nat.eq_zero_of_le_zero (h0 ▸ le_degreeOf_of_mem_support j hm)
    rw [monomial_eq, map_mul, map_finsuppProd]
    have hCm : shiftVar j (C (P.coeff m)) = C (P.coeff m) := by simp [shiftVar, MvPolynomial.algebraMap_eq]
    rw [hCm]; congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hij : i ≠ j := fun h => by subst h; exact Finsupp.mem_support_iff.mp hi hmj
    simp [shiftVar, hij]
  -- Lift `shiftVar j` to `F →+* F` and show it fixes `T` for `j = 4, 5, 6`!
  let shiftF (j : Fin 10) : F →+* F :=
    IsFractionRing.lift (g := ι.comp (shiftVar j).toRingHom) (fun a b hab =>
      hshift_inj j (IsFractionRing.injective (MvPolynomial (Fin 10) M) F hab))
  have hshiftF_fix_T : ∀ j : Fin 10, j = 4 ∨ j = 5 ∨ j = 6 → shiftF j T = T := by
    intro j hj
    -- Pick a cube `u` missing pair variable `j`: `u = 2` for `4`, `u = 1` for `5`, `u = 1` for `6`!
    obtain ⟨u, hu_pull, hu_ell⟩ : ∃ u : Fin 4,
        (∀ P : MvPolynomial (Fin 6) M, pderiv j (altPullHom κ u P) = 0) ∧ (ellPoly u).degreeOf j = 0 := by
      rcases hj with rfl | rfl | rfl
      · refine ⟨2, fun P => hpd_alt0 2 4 P (Or.inl ⟨rfl, Or.inl rfl⟩),
          degreeOf_eq_zero_of_pderiv_eq_zero (M := M) (by simp [ellPoly, pderiv_X])⟩
      · refine ⟨1, fun P => hpd_alt0 1 5 P (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)),
          degreeOf_eq_zero_of_pderiv_eq_zero (M := M) (by simp [ellPoly, pderiv_X])⟩
      · refine ⟨1, fun P => hpd_alt0 1 6 P (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)),
          degreeOf_eq_zero_of_pderiv_eq_zero (M := M) (by simp [ellPoly, pderiv_X])⟩
    have hlow_lt4 : ∀ (ℓ : Fin 4) (a : Fin 6), a.val < 3 → (lowPullIdx ℓ a).val < 4 := by
      intro ℓ a ha; fin_cases ℓ <;> fin_cases a <;> (try (dsimp at ha; omega)) <;> decide
    have hj_ge4 : 4 ≤ j.val := by rcases hj with rfl | rfl | rfl <;> decide
    have hN_deg0 : ∀ ℓ : Fin 4, (Npoly N_mat ℓ).degreeOf j = 0 := fun ℓ => by
      refine degreeOf_eq_zero_of_pderiv_eq_zero ?_
      have hpair_z : ∀ a b : Fin 6, 3 ≤ a.val ∨ 3 ≤ b.val → N_mat a b = 0 := fun a b hab => by
        rcases hab with ha | hb
        · rw [hN_symm]; match a with | 3 => exact hcol3 b | 4 => exact hcol4 b | 5 => exact hcol5 b
        · match b with | 3 => exact hcol3 a | 4 => exact hcol4 a | 5 => exact hcol5 a
      simp only [Npoly, map_sum]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases hab : 3 ≤ a.val ∨ 3 ≤ b.val
      · simp [hpair_z a b hab]
      · have ha3 : a.val < 3 := by omega
        have hb3 : b.val < 3 := by omega
        have hda : (lowPull (M := M) ℓ a).degreeOf j = 0 := by
          have hne : lowPullIdx ℓ a ≠ j := fun h => by
            have := hlow_lt4 ℓ a ha3; rw [h] at this; omega
          simp [lowPull, degreeOf_X, hne.symm]
        have hdb : (lowPull (M := M) ℓ b).degreeOf j = 0 := by
          have hne : lowPullIdx ℓ b ≠ j := fun h => by
            have := hlow_lt4 ℓ b hb3; rw [h] at this; omega
          simp [lowPull, degreeOf_X, hne.symm]
        rw [pderiv_mul, pderiv_mul, pderiv_C, zero_mul, zero_add,
          pderiv_eq_zero_of_degreeOf_eq_zero hda, pderiv_eq_zero_of_degreeOf_eq_zero hdb,
          mul_zero, zero_mul, mul_zero, add_zero]
    have hw_d0 : (wP u).degreeOf j = 0 :=
      degreeOf_eq_zero_of_pderiv_eq_zero (hu_pull W3_poly)
    have ha_d0 : (aP u).degreeOf j = 0 := by
      refine degreeOf_eq_zero_of_pderiv_eq_zero ?_
      dsimp only [aP, aPolyDef]
      rw [map_sub, hu_pull A2_poly, zero_sub, neg_eq_zero,
        pderiv_mul, pderiv_C, zero_mul, zero_add, map_add, map_sub,
        pderiv_eq_zero_of_degreeOf_eq_zero (hN_deg0 _),
        pderiv_eq_zero_of_degreeOf_eq_zero (hN_deg0 _),
        pderiv_eq_zero_of_degreeOf_eq_zero (hN_deg0 _), sub_zero, add_zero, mul_zero]
    rw [hT_eq u, map_sub, map_div₀]
    have hsf : ∀ P : MvPolynomial (Fin 10) M, shiftF j (ι P) = ι (shiftVar j P) := fun P =>
      IsFractionRing.lift_algebraMap _ P
    rw [hsf, hsf, hsf,
      hshift_fix_of_deg0 j (C κ * ellPoly u) (by rw [Nat.eq_zero_of_le_zero (le_trans (degreeOf_mul_le _ _ _) (by rw [degreeOf_C, zero_add, hu_ell]))]),
      hshift_fix_of_deg0 j (wP u) hw_d0,
      hshift_fix_of_deg0 j (aP u) ha_d0]
  -- Compose `shiftF 4 ∘ shiftF 5 ∘ shiftF 6`: fixes `T`, fixes `wP 0` and `aP 0`, adds `κ` to `C κ * ellPoly 0`!
  have hcomp_fix : shiftF 4 (shiftF 5 (shiftF 6 T)) = T := by
    rw [hshiftF_fix_T 6 (Or.inr (Or.inr rfl)), hshiftF_fix_T 5 (Or.inr (Or.inl rfl)),
      hshiftF_fix_T 4 (Or.inl rfl)]
  have hsf : ∀ (j : Fin 10) (P : MvPolynomial (Fin 10) M), shiftF j (ι P) = ι (shiftVar j P) :=
    fun j P => IsFractionRing.lift_algebraMap _ P
  let S456 : MvPolynomial (Fin 10) M →ₐ[M] MvPolynomial (Fin 10) M :=
    (shiftVar 4).comp ((shiftVar 5).comp (shiftVar 6))
  have hS456_eval : ∀ (P : MvPolynomial (Fin 10) M) (v : Fin 10 → M),
      eval v (S456 P) = eval (fun i : Fin 10 => v i + if i = 4 ∨ i = 5 ∨ i = 6 then 1 else 0) P := by
    intro P v
    induction P using MvPolynomial.induction_on with
    | C r => simp [S456, shiftVar]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul]
      refine congrArg₂ (· * ·) hp ?_
      simp only [S456, AlgHom.comp_apply, shiftVar, aeval_X, eval_X]
      by_cases h6 : i = 6
      · subst h6; simp
      · by_cases h5 : i = 5
        · subst h5; simp
        · by_cases h4 : i = 4
          · subst h4; simp
          · simp [h4, h5, h6]
  have hS456_w0 : S456 (wP 0) = wP 0 := by
    apply MvPolynomial.funext; intro v
    rw [hS456_eval, eval_altPullHom, eval_altPullHom]
    have hw : (fun k : Fin 6 => upperJetMap ![κ, -κ, κ, 0, 0, 0] 0
        (fun i : Fin 10 => v i + if i = 4 ∨ i = 5 ∨ i = 6 then 1 else 0) k.succ) =
        (fun i : Fin 6 => upperJetMap ![κ, -κ, κ, 0, 0, 0] 0 v i.succ + if i.val < 3 then 1 else 0) := by
      funext i; fin_cases i <;> simp [upperJetMap, lowerOutJet] <;> ring
    rw [hw]; exact hW3_left 1 _
  have hS456_a0 : S456 (aP 0) = aP 0 := by
    apply MvPolynomial.funext; intro v
    rw [hS456_eval]
    dsimp only [aP, aPolyDef]
    simp only [map_sub, map_add, map_mul, eval_C, eval_altPullHom]
    have hw : (fun k : Fin 6 => upperJetMap ![κ, -κ, κ, 0, 0, 0] 0
        (fun i : Fin 10 => v i + if i = 4 ∨ i = 5 ∨ i = 6 then 1 else 0) k.succ) =
        (fun i : Fin 6 => upperJetMap ![κ, -κ, κ, 0, 0, 0] 0 v i.succ + if i.val < 3 then 1 else 0) := by
      funext i; fin_cases i <;> simp [upperJetMap, lowerOutJet] <;> ring
    rw [hw, hA2_left 1 _]
    have hN_fix : ∀ ℓ : Fin 4,
        eval (fun i : Fin 10 => v i + if i = 4 ∨ i = 5 ∨ i = 6 then 1 else 0) (Npoly N_mat ℓ) =
        eval v (Npoly N_mat ℓ) := fun ℓ => by
      have hpair_z : ∀ a b : Fin 6, 3 ≤ a.val ∨ 3 ≤ b.val → N_mat a b = 0 := fun a b hab => by
        rcases hab with ha | hb
        · rw [hN_symm]; match a with | 3 => exact hcol3 b | 4 => exact hcol4 b | 5 => exact hcol5 b
        · match b with | 3 => exact hcol3 a | 4 => exact hcol4 a | 5 => exact hcol5 a
      simp only [Npoly, map_sum, map_mul, eval_C]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : 3 ≤ a.val ∨ 3 ≤ b.val
      · simp [hpair_z a b hab]
      · have ha3 : a.val < 3 := by omega
        have hb3 : b.val < 3 := by omega
        have hlp : ∀ r : Fin 6, r.val < 3 →
            eval (fun i : Fin 10 => v i + if i = 4 ∨ i = 5 ∨ i = 6 then 1 else 0) (lowPull (M := M) ℓ r) =
            eval v (lowPull (M := M) ℓ r) := fun r hr => by
          fin_cases ℓ <;> fin_cases r <;> first | (dsimp at hr; omega) | simp [lowPull, lowPullIdx]
        rw [hlp a ha3, hlp b hb3]
    rw [hN_fix, hN_fix, hN_fix]
  have hS456_ell0 : S456 (C κ * ellPoly 0) = C κ * ellPoly 0 + C κ := by
    apply MvPolynomial.funext; intro v
    rw [hS456_eval]; simp [ellPoly]; ring
  have hT_shift : shiftF 4 (shiftF 5 (shiftF 6 T)) = T + ι (C κ) := by
    dsimp only [T]
    simp only [map_sub, map_div₀, hsf]
    change ι (S456 (C κ * ellPoly 0)) - ι (S456 (wP 0)) / ι (S456 (aP 0)) = _
    rw [hS456_ell0, hS456_w0, hS456_a0, map_add]
    ring
  rw [hcomp_fix] at hT_shift
  have hκ0 : ι (C κ) = 0 := by linear_combination -hT_shift
  exact hι_ne (C κ) (by simp [hκ]) hκ0

end AbstractProp25

/-! ## Section 4: Proposition 25.1 for actual `GoodRule R` and `AlternatingBlockJet (alignEquiv hκ c R)` -/

lemma pderiv1_aeval_upperLevel7 (κ c : K) (P : MvPolynomial (Fin 7) K) :
    pderiv 1 (aeval (upperLevel7 (X 1 : MvPolynomial (Fin 3) K) (X 2) (C κ * X 1 + C c)) P) =
      aeval (upperLevel7 (X 1 : MvPolynomial (Fin 3) K) (X 2) (C κ * X 1 + C c))
        (pderiv 0 P + C κ * (pderiv 4 P + pderiv 5 P + pderiv 6 P)) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add]; ring
  | mul_X p j hp =>
    simp only [map_mul, pderiv_mul, hp, aeval_X]
    have hX : pderiv 1 (upperLevel7 (X 1 : MvPolynomial (Fin 3) K) (X 2) (C κ * X 1 + C c) j) =
        aeval (upperLevel7 (X 1 : MvPolynomial (Fin 3) K) (X 2) (C κ * X 1 + C c))
          (pderiv 0 (X j) + C κ * (pderiv 4 (X j) + pderiv 5 (X j) + pderiv 6 (X j))) := by
      fin_cases j <;> simp [upperLevel7, pderiv_X, MvPolynomial.algebraMap_eq]
    rw [hX]; simp only [map_add, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq]; ring

private lemma quad_shift_left_inv {M : Type*} [CommRing M] (H : Fin 6 → Fin 6 → M)
    (hsymm : ∀ i j, H i j = H j i) (hsum : ∀ j, H 0 j + H 1 j + H 2 j = 0)
    (t : M) (w : Fin 6 → M) :
    eval (fun i : Fin 6 => w i + if i.val < 3 then t else 0)
      (∑ i : Fin 6, ∑ j : Fin 6, C (H i j) * X i * X j) =
    eval w (∑ i : Fin 6, ∑ j : Fin 6, C (H i j) * X i * X j) := by
  let e : Fin 6 → M := fun i => if i.val < 3 then t else 0
  simp only [map_sum, map_mul, eval_C, eval_X]
  have hlin : ∀ i : Fin 6, ∑ j : Fin 6, e j * H i j = 0 := fun i => by
    rw [Fin.sum_univ_six]; dsimp only [e]; norm_num
    rw [hsymm i 0, hsymm i 1, hsymm i 2]; linear_combination t * hsum i
  have hlin' : ∀ j : Fin 6, ∑ i : Fin 6, e i * H i j = 0 := fun j => by
    rw [Fin.sum_univ_six]; dsimp only [e]; norm_num
    linear_combination t * hsum j
  have hexp : ∀ i j : Fin 6, H i j * (w i + e i) * (w j + e j) =
      H i j * w i * w j + w i * (e j * H i j) + w j * (e i * H i j) + e i * (e j * H i j) :=
    fun i j => by ring
  change ∑ i : Fin 6, ∑ j : Fin 6, H i j * (w i + e i) * (w j + e j) = _
  simp_rw [hexp, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin 6, ∑ j : Fin 6, w i * (e j * H i j) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, hlin, mul_zero]
  have h2 : ∑ i : Fin 6, ∑ j : Fin 6, w j * (e i * H i j) = 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun j _ => by rw [← Finset.mul_sum, hlin', mul_zero]
  have h3 : ∑ i : Fin 6, ∑ j : Fin 6, e i * (e j * H i j) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, hlin, mul_zero]
  rw [h1, h2, h3, add_zero, add_zero, add_zero]

private lemma quad_shift_right_inv {M : Type*} [CommRing M] (H : Fin 6 → Fin 6 → M)
    (hsymm : ∀ i j, H i j = H j i) (hsum : ∀ j, H 3 j + H 4 j + H 5 j = 0)
    (t : M) (w : Fin 6 → M) :
    eval (fun i : Fin 6 => w i + if 3 ≤ i.val then t else 0)
      (∑ i : Fin 6, ∑ j : Fin 6, C (H i j) * X i * X j) =
    eval w (∑ i : Fin 6, ∑ j : Fin 6, C (H i j) * X i * X j) := by
  let e : Fin 6 → M := fun i => if 3 ≤ i.val then t else 0
  simp only [map_sum, map_mul, eval_C, eval_X]
  have hlin : ∀ i : Fin 6, ∑ j : Fin 6, e j * H i j = 0 := fun i => by
    rw [Fin.sum_univ_six]; dsimp only [e]; norm_num
    rw [hsymm i 3, hsymm i 4, hsymm i 5]; linear_combination t * hsum i
  have hlin' : ∀ j : Fin 6, ∑ i : Fin 6, e i * H i j = 0 := fun j => by
    rw [Fin.sum_univ_six]; dsimp only [e]; norm_num
    linear_combination t * hsum j
  have hexp : ∀ i j : Fin 6, H i j * (w i + e i) * (w j + e j) =
      H i j * w i * w j + w i * (e j * H i j) + w j * (e i * H i j) + e i * (e j * H i j) :=
    fun i j => by ring
  change ∑ i : Fin 6, ∑ j : Fin 6, H i j * (w i + e i) * (w j + e j) = _
  simp_rw [hexp, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin 6, ∑ j : Fin 6, w i * (e j * H i j) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, hlin, mul_zero]
  have h2 : ∑ i : Fin 6, ∑ j : Fin 6, w j * (e i * H i j) = 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun j _ => by rw [← Finset.mul_sum, hlin', mul_zero]
  have h3 : ∑ i : Fin 6, ∑ j : Fin 6, e i * (e j * H i j) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, hlin, mul_zero]
  rw [h1, h2, h3, add_zero, add_zero, add_zero]

private lemma cubic_shift_left_inv {M : Type*} [CommRing M] (c0 : M)
    (W3 : Fin 7 → Fin 7 → Fin 7 → M) (embLin : Fin 7 → MvPolynomial (Fin 6) M)
    (h12 : ∀ r s b, W3 r s b = W3 s r b) (h23 : ∀ r s b, W3 r s b = W3 r b s)
    (hsum : ∀ s b, W3 1 s b + W3 2 s b + W3 3 s b = 0)
    (t : M) (w : Fin 6 → M)
    (hshift : ∀ r : Fin 7, eval (fun i : Fin 6 => w i + if i.val < 3 then t else 0) (embLin r) =
      eval w (embLin r) + (![0, t, t, t, 0, 0, 0] : Fin 7 → M) r) :
    eval (fun i : Fin 6 => w i + if i.val < 3 then t else 0)
      (C c0 * ∑ r : Fin 7, ∑ s : Fin 7, ∑ b : Fin 7, C (W3 r s b) * embLin r * embLin s * embLin b) =
    eval w
      (C c0 * ∑ r : Fin 7, ∑ s : Fin 7, ∑ b : Fin 7, C (W3 r s b) * embLin r * embLin s * embLin b) := by
  let u : Fin 7 → M := fun r => eval w (embLin r)
  let e : Fin 7 → M := ![0, t, t, t, 0, 0, 0]
  have hS1 : ∀ s b : Fin 7, ∑ r : Fin 7, e r * W3 r s b = 0 := fun s b => by
    simp only [Fin.sum_univ_seven, e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, zero_add, add_zero]
    linear_combination t * hsum s b
  have hS2 : ∀ r b : Fin 7, ∑ s : Fin 7, e s * W3 r s b = 0 := fun r b => by
    simp_rw [h12 r]; exact hS1 r b
  have hS3 : ∀ r s : Fin 7, ∑ b : Fin 7, e b * W3 r s b = 0 := fun r s => by
    simp_rw [h23 r s]; exact hS2 r s
  simp only [map_mul, map_sum, eval_C, hshift]
  congr 1
  have hexp : ∀ r s b : Fin 7,
      W3 r s b * (u r + e r) * (u s + e s) * (u b + e b) =
      W3 r s b * u r * u s * u b +
      (u r * u s) * (e b * W3 r s b) +
      (u r * (u b + e b)) * (e s * W3 r s b) +
      ((u s + e s) * (u b + e b)) * (e r * W3 r s b) := fun r s b => by ring
  change ∑ r : Fin 7, ∑ s : Fin 7, ∑ b : Fin 7, W3 r s b * (u r + e r) * (u s + e s) * (u b + e b) =
    ∑ r : Fin 7, ∑ s : Fin 7, ∑ b : Fin 7, W3 r s b * u r * u s * u b
  simp_rw [hexp, Finset.sum_add_distrib]
  have hT1 : ∑ r : Fin 7, ∑ s : Fin 7, ∑ b : Fin 7, (u r * u s) * (e b * W3 r s b) = 0 :=
    Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => by rw [← Finset.mul_sum, hS3, mul_zero]
  have hT2 : ∑ r : Fin 7, ∑ s : Fin 7, ∑ b : Fin 7, (u r * (u b + e b)) * (e s * W3 r s b) = 0 :=
    Finset.sum_eq_zero fun r _ => by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun b _ => by rw [← Finset.mul_sum, hS2, mul_zero]
  have hT3 : ∑ r : Fin 7, ∑ s : Fin 7, ∑ b : Fin 7, ((u s + e s) * (u b + e b)) * (e r * W3 r s b) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun b _ => by rw [← Finset.mul_sum, hS1, mul_zero]
  rw [hT1, hT2, hT3, add_zero, add_zero, add_zero]

set_option maxHeartbeats 1200000 in
/-- **Proposition 25.1 for actual `GoodRule R` (unconditional from `G 3 = G 4 = G 5 = 0`)**:
in the alternating D1 residue (`G 3 = G 4 = G 5 = 0`), the quadratic lower correction `N_mat`
is pair-independent (`N_mat i 3 = N_mat i 4 = N_mat i 5 = 0` for all `i : Fin 6`) and satisfies
`N_mat 0 0 = 0`, `N_mat 2 2 = 0`, `N_mat 0 2 = -N_mat 0 1`, `N_mat 1 1 = -2 N_mat 0 1`, `N_mat 1 2 = N_mat 0 1`
(i.e. `N = λ (X₁ - X₂)(X₂ - X₃)` with `λ = 2 N_mat 0 1`). -/
theorem affine_binary_alternating_N_eq_lambda_h [CharZero K]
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
    let N_mat : Fin 6 → Fin 6 → L := lowerQuadMat R x p q y G
    (∀ i : Fin 6, N_mat i 3 = 0 ∧ N_mat i 4 = 0 ∧ N_mat i 5 = 0) ∧
    N_mat 0 0 = 0 ∧ N_mat 2 2 = 0 ∧ N_mat 0 2 = -N_mat 0 1 ∧
    N_mat 1 1 = -(2 * N_mat 0 1) ∧ N_mat 1 2 = N_mat 0 1 := by
  intro L emb x p q y a G N_mat
  set κL : L := algebraMap K L κ
  set a₄ : L := κL * q + algebraMap K L c
  set μ := upperLevel7 p q y
  set α₀ := aeval μ (pderiv 0 (pivot7Free R))
  have hκL : κL ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ (RingHom.injective (algebraMap K L))
      (mem_nonZeroDivisors_of_ne_zero hκ)
  have : CharZero L := charZero_of_injective_algebraMap (RingHom.injective (algebraMap K L))
  obtain ⟨ha_ne, hsol, hgrad, hupA, hα₀, _, _, _, _⟩ :=
    affine_binary_generic_levelDatum hGood.1 hκ hL hdvdR hdvdL
  obtain ⟨hupB, _, _, _⟩ :=
    affine_binary_upper_identities hGood.1 hκ hL hdvdR hdvdL
  have hAlt := affine_binary_eq_alternating_of_level2_zero hGood hκ hL hdvdR hdvdL hL2
  have hC1 := affine_binary_alternating_C1_eq_zero hGood hκ hL hdvdR hdvdL hL2
  change a ≠ 0 at ha_ne
  change aeval (lowerLevel7 x p q) (const7Free R) + y * a = 0 at hsol
  change ∀ k : Fin 6, aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
    y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R)) = -(a * G k) at hgrad
  change aeval (upperLevel7 p q y) (pivot7Free R) = 0 at hupA
  change α₀ ≠ 0 at hα₀
  change aeval (upperLevel7 p q y) (const7Free R) = 0 at hupB
  change G = ![κL, -κL, κL, 0, 0, 0] at hAlt
  change ∀ j : Fin 7, aeval μ (pderiv j (const7Free R)) + a₄ * aeval μ (pderiv j (pivot7Free R)) = 0 at hC1
  obtain ⟨hα1, hα2, hα3, hα4, hα5, hα6⟩ :=
    affine_binary_alternating_A1_eq_alpha0_H hGood hκ hL hdvdR hdvdL hL2
  change aeval μ (pderiv 1 (pivot7Free R)) = 0 at hα1
  change aeval μ (pderiv 2 (pivot7Free R)) = 0 at hα2
  change aeval μ (pderiv 3 (pivot7Free R)) = 0 at hα3
  change aeval μ (pderiv 4 (pivot7Free R)) = -(α₀ / κL) at hα4
  change aeval μ (pderiv 5 (pivot7Free R)) = α₀ / κL at hα5
  change aeval μ (pderiv 6 (pivot7Free R)) = -(α₀ / κL) at hα6
  obtain ⟨hbase, hpure, _⟩ :=
    affine_binary_alternating_C2_bilinear_H hGood hκ hL hdvdR hdvdL hL2
  have hC2H := affine_binary_alternating_C2_H_eq_zero hGood hκ hL hdvdR hdvdL hL2
  -- Helper: lift any identity `aeval (lowerLevel7 x p q) P = 0` or `aeval μ P = 0` to `MvPolynomial (Fin 3) K`!
  have hlift_emb : ∀ P : MvPolynomial (Fin 3) K, aeval (fun i : Fin 3 => emb (X i)) P = 0 → P = 0 := fun P hP =>
    IsFractionRing.injective (MvPolynomial (Fin 3) K) L (by rw [map_zero, ← aeval_levelField_X P]; exact hP)
  -- 1. All 2nd derivatives of `Wpoly R κ c` vanish at `μ`!
  have hW2 : ∀ i j : Fin 7, aeval μ (pderiv i (pderiv j (Wpoly R κ c))) = 0 := by
    let Q₀ : Fin 7 → Fin 7 → L := fun i j =>
      aeval μ (pderiv i (pderiv j (const7Free R))) + a₄ * aeval μ (pderiv i (pderiv j (pivot7Free R)))
    change (Q₀ 0 1 = -(κL * α₀) ∧ Q₀ 0 2 = κL * α₀ ∧ Q₀ 0 3 = -(κL * α₀) ∧
      Q₀ 0 4 = 0 ∧ Q₀ 0 5 = 0 ∧ Q₀ 0 6 = 0) at hbase
    change (Q₀ 1 2 = 0 ∧ Q₀ 1 3 = 0 ∧ Q₀ 2 3 = 0 ∧
      Q₀ 4 5 = 0 ∧ Q₀ 4 6 = 0 ∧ Q₀ 5 6 = 0) at hpure
    have hQ₀_symm : ∀ r s : Fin 7, Q₀ r s = Q₀ s r := fun r s => by simp only [Q₀, pderiv_comm_fin r s]
    have hQ₀_diag : ∀ r : Fin 7, Q₀ r r = 0 := fun r => by
      have hBrr : pderiv r (pderiv r (const7Free R)) = 0 :=
        pderiv_eq_zero_of_degreeOf_eq_zero (affine_decomp_var r (degreeOf_const7Free_le_one hGood.1 r)).2.1
      have hArr : pderiv r (pderiv r (pivot7Free R)) = 0 :=
        pderiv_eq_zero_of_degreeOf_eq_zero (affine_decomp_var r (degreeOf_pivot7Free_le_one hGood.1 r)).2.1
      simp [Q₀, hBrr, hArr]
    set Lin : MvPolynomial (Fin 7) K := C κ * (X 1 - X 2 + X 3) + C c
    have hL_ev : aeval μ Lin = a₄ := by
      simp only [Lin, map_add, map_sub, map_mul, aeval_C, aeval_X, μ, upperLevel7, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, a₄, κL]; ring
    have hL_pd : ∀ r : Fin 7, aeval μ (pderiv r Lin) = ![0, κL, -κL, κL, 0, 0, 0] r := fun r => by
      fin_cases r <;> simp [Lin, pderiv_mul, pderiv_X, pderiv_C, κL]
    have hL_pd2 : ∀ r s : Fin 7, pderiv r (pderiv s Lin) = 0 := fun r s => by
      fin_cases r <;> fin_cases s <;> simp [Lin, pderiv_mul, pderiv_X, pderiv_C]
    have hC2H' : ∀ a b : Fin 3, Q₀ ⟨a.val + 1, by omega⟩ ⟨b.val + 4, by omega⟩ =
        (![1, -1, 1] : Fin 3 → L) a * (![1, -1, 1] : Fin 3 → L) b * α₀ := hC2H
    have hκinv : κL * (α₀ / κL) = α₀ := mul_div_cancel₀ _ hκL
    have hW2_le : ∀ i j : Fin 7, i.val ≤ j.val →
        Q₀ i j + (![0, κL, -κL, κL, 0, 0, 0] : Fin 7 → L) i * aeval μ (pderiv j (pivot7Free R)) +
          (![0, κL, -κL, κL, 0, 0, 0] : Fin 7 → L) j * aeval μ (pderiv i (pivot7Free R)) = 0 := by
      intro i j hij
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by fin_cases i <;> decide
      have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by fin_cases j <;> decide
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp [hQ₀_diag 0]
        · simp [hbase.1, hα1]; change -(κL * α₀) + κL * α₀ = 0; ring
        · simp [hbase.2.1, hα2, α₀]
        · simp [hbase.2.2.1, hα3]; change -(κL * α₀) + κL * α₀ = 0; ring
        · simp [hbase.2.2.2.1]
        · simp [hbase.2.2.2.2.1]
        · simp [hbase.2.2.2.2.2]
      · rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp at hij
        · simp [hQ₀_diag 1, hα1]
        · simp [hpure.1, hα1, hα2]
        · simp [hpure.2.1, hα1, hα3]
        · simp [show Q₀ 1 4 = _ from hC2H' 0 0, hα4]; linear_combination -hκinv
        · simp [show Q₀ 1 5 = _ from hC2H' 0 1, hα5]; linear_combination hκinv
        · simp [show Q₀ 1 6 = _ from hC2H' 0 2, hα6]; linear_combination -hκinv
      · rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp at hij
        · simp at hij
        · simp [hQ₀_diag 2, hα2]
        · simp [hpure.2.2.1, hα2, hα3]
        · simp [show Q₀ 2 4 = _ from hC2H' 1 0, hα4]; linear_combination hκinv
        · simp [show Q₀ 2 5 = _ from hC2H' 1 1, hα5]; linear_combination -hκinv
        · simp [show Q₀ 2 6 = _ from hC2H' 1 2, hα6]; linear_combination hκinv
      · rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp at hij
        · simp at hij
        · simp at hij
        · simp [hQ₀_diag 3, hα3]
        · simp [show Q₀ 3 4 = _ from hC2H' 2 0, hα4]; linear_combination -hκinv
        · simp [show Q₀ 3 5 = _ from hC2H' 2 1, hα5]; linear_combination hκinv
        · simp [show Q₀ 3 6 = _ from hC2H' 2 2, hα6]; linear_combination -hκinv
      · rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp at hij
        · simp at hij
        · simp at hij
        · simp at hij
        · simp [hQ₀_diag 4]
        · simp [hpure.2.2.2.1]
        · simp [hpure.2.2.2.2.1]
      · rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp at hij
        · simp at hij
        · simp at hij
        · simp at hij
        · simp at hij
        · simp [hQ₀_diag 5]
        · simp [hpure.2.2.2.2.2]
      · rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp at hij
        · simp at hij
        · simp at hij
        · simp at hij
        · simp at hij
        · simp at hij
        · simp [hQ₀_diag 6]
    intro i j
    have hexp : aeval μ (pderiv i (pderiv j (Wpoly R κ c))) =
        Q₀ i j + (![0, κL, -κL, κL, 0, 0, 0] : Fin 7 → L) i * aeval μ (pderiv j (pivot7Free R)) +
          (![0, κL, -κL, κL, 0, 0, 0] : Fin 7 → L) j * aeval μ (pderiv i (pivot7Free R)) := by
      have hW : Wpoly R κ c = const7Free R + Lin * pivot7Free R := rfl
      rw [hW]
      simp only [map_add, pderiv_mul, hL_pd2 i j, zero_mul, zero_add,
        map_mul, hL_ev, hL_pd i, hL_pd j, Q₀]
      ring
    rw [hexp]
    rcases le_total i.val j.val with hij | hji
    · exact hW2_le i j hij
    · have h := hW2_le j i hji
      rw [hQ₀_symm j i] at h
      linear_combination h
  -- 2. Tangent identities on `N_mat`: `hE`, `hF`, `hN33`, `hN44`, `hN55`!
  have hG_K : ∀ j : Fin 6, ∃ g : K, G j = algebraMap K L g := fun j => by
    fin_cases j <;> rw [hAlt]
    · exact ⟨κ, rfl⟩
    · exact ⟨-κ, by simp [κL]⟩
    · exact ⟨κ, rfl⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
  have hcomp_low : ∀ Q : MvPolynomial (Fin 7) K,
      aeval (fun i : Fin 3 => emb (X i)) (aeval (lowerLevel7 (X 0 : MvPolynomial (Fin 3) K) (X 1) (X 2)) Q) =
        aeval (lowerLevel7 x p q) Q := fun Q => by
    have hc : (aeval (R := K) (fun i : Fin 3 => emb (X i))).comp
          (aeval (R := K) (lowerLevel7 (X 0 : MvPolynomial (Fin 3) K) (X 1) (X 2))) =
        aeval (R := K) (lowerLevel7 x p q) := by
      apply MvPolynomial.algHom_ext; intro r; fin_cases r <;> simp [lowerLevel7, x, p, q]
    exact AlgHom.congr_fun hc Q
  have hcomp_up : ∀ Q : MvPolynomial (Fin 7) K,
      aeval (fun i : Fin 3 => emb (X i)) (aeval (upperLevel7 (X 1) (X 2) (C κ * X 1 + C c)) Q) =
        aeval μ Q := fun Q => by
    have hc : (aeval (fun i : Fin 3 => emb (X i))).comp
          (aeval (upperLevel7 (X 1) (X 2) (C κ * X 1 + C c))) = aeval μ := by
      apply MvPolynomial.algHom_ext; intro r; fin_cases r <;> simp [μ, upperLevel7, y, κL, p, q]
    exact AlgHom.congr_fun hc Q
  have hE : ∀ j : Fin 6, N_mat 0 j + N_mat 1 j + N_mat 2 j = 0 := fun j => by
    obtain ⟨g, hg⟩ := hG_K j
    let low3 : Fin 7 → MvPolynomial (Fin 3) K := lowerLevel7 (X 0) (X 1) (X 2)
    let Pj : MvPolynomial (Fin 3) K :=
      aeval low3 (pderiv j.succ (const7Free R)) + (C κ * X 1 + C c) * aeval low3 (pderiv j.succ (pivot7Free R)) +
        C g * aeval low3 (pivot7Free R)
    have hPj0 : Pj = 0 := hlift_emb Pj (by
      simp only [Pj, low3, map_add, map_mul, aeval_C, aeval_X, hcomp_low]
      have hgj := hgrad j
      rw [hg] at hgj
      change aeval (lowerLevel7 x p q) (pderiv j.succ (const7Free R)) +
        y * aeval (lowerLevel7 x p q) (pderiv j.succ (pivot7Free R)) +
        algebraMap K L g * a = 0
      linear_combination hgj)
    have hdp := congrArg (aeval (fun i : Fin 3 => emb (X i))) (congrArg (pderiv (1 : Fin 3)) hPj0)
    simp only [Pj, low3, map_add, pderiv_mul, pderiv_C, pderiv_X_self, pderiv1_aeval_lowerLevel7,
      zero_mul, zero_add, add_zero, mul_one, map_zero, map_mul, aeval_C, aeval_X, hcomp_low] at hdp
    have hG0 : G 0 = κL := by rw [hAlt]; rfl
    have hG1 : G 1 = -κL := by rw [hAlt]; rfl
    have hG2 : G 2 = κL := by rw [hAlt]; rfl
    have hs0 : (0 : Fin 6).succ = 1 := rfl
    have hs1 : (1 : Fin 6).succ = 2 := rfl
    have hs2 : (2 : Fin 6).succ = 3 := rfl
    dsimp only [N_mat, lowerQuadMat]
    rw [hG0, hG1, hG2, hs0, hs1, hs2, hg, ← add_div, ← add_div, div_eq_zero_iff]
    left
    change -(_ + _ + _ + _) + -(_ + _ + _ + _) + -(_ + _ + _ + _) = 0
    linear_combination -hdp
  have hF : ∀ j : Fin 6, N_mat 3 j + N_mat 4 j + N_mat 5 j = 0 := fun j => by
    obtain ⟨g, hg⟩ := hG_K j
    let low3 : Fin 7 → MvPolynomial (Fin 3) K := lowerLevel7 (X 0) (X 1) (X 2)
    let Pj : MvPolynomial (Fin 3) K :=
      aeval low3 (pderiv j.succ (const7Free R)) + (C κ * X 1 + C c) * aeval low3 (pderiv j.succ (pivot7Free R)) +
        C g * aeval low3 (pivot7Free R)
    have hPj0 : Pj = 0 := hlift_emb Pj (by
      simp only [Pj, low3, map_add, map_mul, aeval_C, aeval_X, hcomp_low]
      have hgj := hgrad j; rw [hg] at hgj
      change aeval (lowerLevel7 x p q) (pderiv j.succ (const7Free R)) +
        y * aeval (lowerLevel7 x p q) (pderiv j.succ (pivot7Free R)) +
        algebraMap K L g * a = 0
      linear_combination hgj)
    have hdp := congrArg (aeval (fun i : Fin 3 => emb (X i))) (congrArg (pderiv (2 : Fin 3)) hPj0)
    have hX1 : pderiv (2 : Fin 3) (X 1 : MvPolynomial (Fin 3) K) = 0 := by simp
    simp only [Pj, low3, map_add, pderiv_mul, pderiv_C, hX1, pderiv2_aeval_lowerLevel7,
      zero_mul, mul_zero, zero_add, add_zero, map_zero, map_mul, aeval_C, aeval_X, hcomp_low] at hdp
    have hG3 : G 3 = 0 := by rw [hAlt]; rfl
    have hG4 : G 4 = 0 := by rw [hAlt]; rfl
    have hG5 : G 5 = 0 := by rw [hAlt]; rfl
    have hs3 : (3 : Fin 6).succ = 4 := rfl
    have hs4 : (4 : Fin 6).succ = 5 := rfl
    have hs5 : (5 : Fin 6).succ = 6 := rfl
    dsimp only [N_mat, lowerQuadMat]
    rw [hG3, hG4, hG5, hs3, hs4, hs5, hg, ← add_div, ← add_div, div_eq_zero_iff]
    left
    simp only [zero_mul, add_zero]
    linear_combination -hdp
  have hN_pair_diag : ∀ j : Fin 6, G j = 0 → N_mat j j = 0 := fun j hj => by
    have hBjj : pderiv j.succ (pderiv j.succ (const7Free R)) = 0 :=
      pderiv_eq_zero_of_degreeOf_eq_zero (affine_decomp_var j.succ (degreeOf_const7Free_le_one hGood.1 j.succ)).2.1
    have hAjj : pderiv j.succ (pderiv j.succ (pivot7Free R)) = 0 :=
      pderiv_eq_zero_of_degreeOf_eq_zero (affine_decomp_var j.succ (degreeOf_pivot7Free_le_one hGood.1 j.succ)).2.1
    simp [N_mat, lowerQuadMat, hBjj, hAjj, hj]
  have hN33 : N_mat 3 3 = 0 := hN_pair_diag 3 (by rw [hAlt]; rfl)
  have hN44 : N_mat 4 4 = 0 := hN_pair_diag 4 (by rw [hAlt]; rfl)
  have hN55 : N_mat 5 5 = 0 := hN_pair_diag 5 (by rw [hAlt]; rfl)
  -- 3. Build `A2_poly` and `W3_poly` in `MvPolynomial (Fin 6) L` and prove their translation invariances!
  let cH : Fin 6 → L := ![0, 0, 0, κL⁻¹, -κL⁻¹, κL⁻¹]
  let cHK : Fin 6 → K := ![0, 0, 0, κ⁻¹, -κ⁻¹, κ⁻¹]
  let A2_mat : Fin 7 → Fin 7 → L := fun r s => aeval μ (pderiv r (pderiv s (pivot7Free R)))
  let A2_H : Fin 6 → Fin 6 → L := fun i j =>
    A2_mat i.succ j.succ + cH i * A2_mat 0 j.succ + cH j * A2_mat 0 i.succ
  let A2_poly : MvPolynomial (Fin 6) L :=
    ∑ i : Fin 6, ∑ j : Fin 6, C (A2_H i j) * X i * X j
  let W3_mat : Fin 7 → Fin 7 → Fin 7 → L := fun r s t =>
    aeval μ (pderiv r (pderiv s (pderiv t (Wpoly R κ c))))
  let embedLin : Fin 7 → MvPolynomial (Fin 6) L :=
    ![C κL⁻¹ * (X 3 - X 4 + X 5), X 0, X 1, X 2, X 3, X 4, X 5]
  let W3_poly : MvPolynomial (Fin 6) L :=
    C (3 : L)⁻¹ * ∑ r : Fin 7, ∑ s : Fin 7, ∑ t : Fin 7,
      C (W3_mat r s t) * embedLin r * embedLin s * embedLin t
  have hA2_H_symm : ∀ i j : Fin 6, A2_H i j = A2_H j i := fun i j => by
    simp only [A2_H, A2_mat, pderiv_comm_fin i.succ j.succ]; ring
  have hA2_left_sum : ∀ j : Fin 6, A2_H 0 j + A2_H 1 j + A2_H 2 j = 0 := fun j => by
    let up3 : Fin 7 → MvPolynomial (Fin 3) K := upperLevel7 (X 1) (X 2) (C κ * X 1 + C c)
    let Qj : MvPolynomial (Fin 3) K :=
      aeval up3 (pderiv j.succ (pivot7Free R)) + C (cHK j) * aeval up3 (pderiv 0 (pivot7Free R))
    have hQj0 : Qj = 0 := hlift_emb Qj (by
      simp only [Qj, up3, map_add, map_mul, aeval_C, hcomp_up]
      fin_cases j <;> simp [cHK, hα1, hα2, hα3, hα4, hα5, hα6, α₀, κL, div_eq_inv_mul] <;> try ring)
    have hdp := congrArg (aeval (fun i : Fin 3 => emb (X i))) (congrArg (pderiv (2 : Fin 3)) hQj0)
    simp only [Qj, up3, map_add, pderiv_mul, pderiv_C, pderiv2_aeval_upperLevel7, zero_mul, zero_add,
      map_zero, map_mul, aeval_C, hcomp_up] at hdp
    have hcH_eq : algebraMap K L (cHK j) = cH j := by fin_cases j <;> simp [cHK, cH, κL]
    rw [hcH_eq] at hdp
    have hs0 : (0 : Fin 6).succ = 1 := rfl
    have hs1 : (1 : Fin 6).succ = 2 := rfl
    have hs2 : (2 : Fin 6).succ = 3 := rfl
    dsimp only [A2_H, A2_mat, cH]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero,
      hs0, hs1, hs2]
    rw [pderiv_comm_fin (0 : Fin 7) 1, pderiv_comm_fin (0 : Fin 7) 2, pderiv_comm_fin (0 : Fin 7) 3]
    linear_combination hdp
  have hA2_right_sum : ∀ j : Fin 6, A2_H 3 j + A2_H 4 j + A2_H 5 j = 0 := fun j => by
    let up3 : Fin 7 → MvPolynomial (Fin 3) K := upperLevel7 (X 1) (X 2) (C κ * X 1 + C c)
    let Qj : MvPolynomial (Fin 3) K :=
      aeval up3 (pderiv j.succ (pivot7Free R)) + C (cHK j) * aeval up3 (pderiv 0 (pivot7Free R))
    have hQj0 : Qj = 0 := hlift_emb Qj (by
      simp only [Qj, up3, map_add, map_mul, aeval_C, hcomp_up]
      fin_cases j <;> simp [cHK, hα1, hα2, hα3, hα4, hα5, hα6, α₀, κL, div_eq_inv_mul] <;> try ring)
    have hdp := congrArg (aeval (fun i : Fin 3 => emb (X i))) (congrArg (pderiv (1 : Fin 3)) hQj0)
    simp only [Qj, up3, map_add, pderiv_mul, pderiv_C, pderiv1_aeval_upperLevel7, zero_mul, zero_add,
      map_zero, map_mul, aeval_C, AlgHom.commutes, hcomp_up] at hdp
    have hcH_eq : algebraMap K L (cHK j) = cH j := by fin_cases j <;> simp [cHK, cH, κL]
    have hA00 : A2_mat 0 0 = 0 := by
      have h00 : pderiv (0 : Fin 7) (pderiv 0 (pivot7Free R)) = 0 :=
        pderiv_eq_zero_of_degreeOf_eq_zero (affine_decomp_var 0 (degreeOf_pivot7Free_le_one hGood.1 0)).2.1
      simp [A2_mat, h00]
    rw [hcH_eq] at hdp
    have hmul : κL * (A2_H 3 j + A2_H 4 j + A2_H 5 j) = 0 := by
      have hs3 : (3 : Fin 6).succ = 4 := rfl
      have hs4 : (4 : Fin 6).succ = 5 := rfl
      have hs5 : (5 : Fin 6).succ = 6 := rfl
      dsimp only [A2_H, A2_mat, cH]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hs3, hs4, hs5]
      have hinv : κL * κL⁻¹ = 1 := mul_inv_cancel₀ hκL
      rw [pderiv_comm_fin (0 : Fin 7) 4, pderiv_comm_fin (0 : Fin 7) 5, pderiv_comm_fin (0 : Fin 7) 6]
      have hκ_eq : algebraMap K L κ = κL := rfl
      rw [hκ_eq] at hdp
      change aeval μ (pderiv 0 (pderiv 0 (pivot7Free R))) = 0 at hA00
      linear_combination hdp - cH j * hA00 + aeval μ (pderiv 0 (pderiv j.succ (pivot7Free R))) * (hinv - 1)
    exact (mul_eq_zero.mp hmul).resolve_left hκL
  have hA2_left : ∀ (t : L) (w : Fin 6 → L),
      eval (fun i : Fin 6 => w i + if i.val < 3 then t else 0) A2_poly = eval w A2_poly :=
    quad_shift_left_inv A2_H hA2_H_symm hA2_left_sum
  have hA2_right : ∀ (t : L) (w : Fin 6 → L),
      eval (fun i : Fin 6 => w i + if 3 ≤ i.val then t else 0) A2_poly = eval w A2_poly :=
    quad_shift_right_inv A2_H hA2_H_symm hA2_right_sum
  have hW3_left_sum : ∀ r s : Fin 7, W3_mat 1 r s + W3_mat 2 r s + W3_mat 3 r s = 0 := fun r s => by
    let up3 : Fin 7 → MvPolynomial (Fin 3) K := upperLevel7 (X 1) (X 2) (C κ * X 1 + C c)
    have h0 : aeval up3 (pderiv r (pderiv s (Wpoly R κ c))) = 0 :=
      hlift_emb _ (by rw [hcomp_up]; exact hW2 r s)
    have hdp := congrArg (aeval (fun i : Fin 3 => emb (X i))) (congrArg (pderiv (2 : Fin 3)) h0)
    simp only [up3, pderiv2_aeval_upperLevel7, map_zero, map_add, hcomp_up] at hdp
    exact hdp
  have hW3_symm12 : ∀ r s t : Fin 7, W3_mat r s t = W3_mat s r t := fun r s t => by
    simp only [W3_mat, pderiv_comm_fin r s]
  have hW3_symm23 : ∀ r s t : Fin 7, W3_mat r s t = W3_mat r t s := fun r s t => by
    simp only [W3_mat, pderiv_comm_fin s t]
  have hW3_left : ∀ (t : L) (w : Fin 6 → L),
      eval (fun i : Fin 6 => w i + if i.val < 3 then t else 0) W3_poly = eval w W3_poly := fun t w =>
    cubic_shift_left_inv (3 : L)⁻¹ W3_mat embedLin hW3_symm12 hW3_symm23 hW3_left_sum t w
      (fun r => by fin_cases r <;> simp [embedLin] <;> try ring)
  -- 4. Verify `(25.3)` in `MvPolynomial (Fin 10) L` using `cleared_cross_order5` + `MvPolynomial.funext`!
  have hA2_diag : ∀ r : Fin 7, A2_mat r r = 0 := fun r => by
    have hArr : pderiv r (pderiv r (pivot7Free R)) = 0 :=
      pderiv_eq_zero_of_degreeOf_eq_zero (affine_decomp_var r (degreeOf_pivot7Free_le_one hGood.1 r)).2.1
    simp [A2_mat, hArr]
  have hA2_symm : ∀ r s : Fin 7, A2_mat r s = A2_mat s r := fun r s => by
    simp only [A2_mat, pderiv_comm_fin r s]
  have hA2_eval : ∀ w : Fin 6 → L,
      eval w A2_poly = 2 * (polyJet₃L μ (alternatingEmbedH κL w) (pivot7Free R)).c2 := fun w => by
    rw [two_mul_polyJet₃L_c2]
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
    simp only [A2_poly, A2_H, map_sum, map_mul, eval_C, eval_X, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hW3_eval : ∀ w : Fin 6 → L,
      eval w W3_poly = 2 * (polyJet₃L μ (alternatingEmbedH κL w) (Wpoly R κ c)).c3 := fun w => by
    have h6 := six_mul_polyJet₃L_c3 μ (alternatingEmbedH κL w) (Wpoly R κ c)
    have hem : ∀ r : Fin 7, eval w (embedLin r) = alternatingEmbedH κL w r := fun r => by
      fin_cases r <;> simp [embedLin, alternatingEmbedH, div_eq_inv_mul] <;> ring
    have hsum : eval w W3_poly = (3 : L)⁻¹ * (6 * (polyJet₃L μ (alternatingEmbedH κL w) (Wpoly R κ c)).c3) := by
      rw [h6]; simp only [W3_poly, map_mul, map_sum, eval_C, hem]
      apply congrArg ((3 : L)⁻¹ * ·)
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
        Finset.sum_congr rfl fun t _ => by dsimp only [W3_mat]; ring
    rw [hsum]
    have h3 : (3 : L) ≠ 0 := by norm_num
    have h32 : (3 : L)⁻¹ * 6 = 2 := by
      rw [show (6 : L) = 3 * 2 by norm_num, ← mul_assoc, inv_mul_cancel₀ h3, one_mul]
    rw [← mul_assoc, h32]
  have hN_eval : ∀ (ℓ : Fin 4) (v : Fin 10 → L),
      eval v (Npoly N_mat ℓ) = 2 * lowerQuad R x p q y G (fun r : Fin 6 => lowVec ℓ v r.succ) := fun ℓ v => by
    rw [two_mul_lowerQuad]
    simp only [Npoly, N_mat, map_sum, map_mul, eval_C]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hlp : ∀ r : Fin 6, eval v (lowPull (M := L) ℓ r) = lowVec ℓ v r.succ := fun r => by
      fin_cases ℓ <;> fin_cases r <;> simp [lowPull, lowPullIdx, lowVec]
    rw [hlp i, hlp j]; ring
  have hA1_zero : ∀ (i : Fin 4) (v : Fin 10 → L),
      ∑ j : Fin 7, upperJetMap G i v j * aeval (upperLevel7 p q y) (pderiv j (pivot7Free R)) = 0 := fun i v => by
    rw [show upperLevel7 p q y = μ from rfl, hAlt, upperJetMap_alternating_eq_embedH hκL i v]
    simp only [Fin.sum_univ_seven, alternatingEmbedH, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hα1, hα2, hα3, hα4, hα5, hα6, mul_zero, add_zero]
    ring
  have hcross_poly : ∀ u k : Fin 4,
      altPullHom κL u W3_poly * aPolyDef κL α₀ A2_poly N_mat k -
        altPullHom κL k W3_poly * aPolyDef κL α₀ A2_poly N_mat u =
      C κL * (ellPoly u - ellPoly k) * aPolyDef κL α₀ A2_poly N_mat u * aPolyDef κL α₀ A2_poly N_mat k := by
    intro u k
    apply MvPolynomial.funext; intro v
    simp only [map_sub, map_mul, eval_C, eval_ellPoly, eval_altPullHom, hW3_eval]
    have hc5 := cleared_cross_order5 hGood ha_ne hsol hgrad hupA hupB hC1 hA1_zero hW2 u k v
    dsimp only at hc5
    rw [show upperLevel7 p q y = μ from rfl] at hc5
    have ha_ev : ∀ i : Fin 4, eval v (aPolyDef κL α₀ A2_poly N_mat i) =
        2 * ((polyJet₃L μ (upperJetMap G i v) (pivot7Free R)).c2 +
          ∑ j : Fin 3, lowerQuad R x p q y G (fun r : Fin 6 => lowVec (upLowerIdx i j) v r.succ) *
            aeval μ (pderiv ⟨j.val + 4, by omega⟩ (pivot7Free R))) := fun i => by
      simp only [aPolyDef, map_sub, map_add, map_mul, eval_C, eval_altPullHom, hA2_eval, hN_eval,
        Fin.sum_univ_three]
      change 2 * (polyJet₃L μ (alternatingEmbedH κL (fun r : Fin 6 => upperJetMap ![κL, -κL, κL, 0, 0, 0] i v r.succ))
          (pivot7Free R)).c2 - _ = _
      have hf4 : (⟨(0 : Fin 3).val + 4, by omega⟩ : Fin 7) = 4 := rfl
      have hf5 : (⟨(1 : Fin 3).val + 4, by omega⟩ : Fin 7) = 5 := rfl
      have hf6 : (⟨(2 : Fin 3).val + 4, by omega⟩ : Fin 7) = 6 := rfl
      rw [hAlt, ← upperJetMap_alternating_eq_embedH hκL i v, hf4, hf5, hf6, hα4, hα5, hα6]
      ring
    rw [ha_ev u, ha_ev k, hAlt, ← upperJetMap_alternating_eq_embedH hκL u v,
      ← upperJetMap_alternating_eq_embedH hκL k v]
    rw [hAlt] at hc5
    linear_combination 4 * hc5
  -- 5. Apply `prop_25_1_abstract`!
  exact prop_25_1_abstract hκL hα₀ (fun i j => lowerQuadMat_symm R x p q y G i j)
    hE hF hN33 hN44 hN55 hA2_left hA2_right hW3_left hcross_poly

set_option maxHeartbeats 800000 in
/-- **One-sided aligned block jet (`AlternatingBlockJet (alignEquiv hκ c R)`) from `G 3 = G 4 = G 5 = 0`**:
combines `affine_binary_eq_alternating_of_level2_zero` and Proposition 25.1
(`affine_binary_alternating_N_eq_lambda_h`) directly — no §26 needed! -/
theorem alternatingBlockJet_alignEquiv_of_level2_vanish [CharZero K]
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
    AlternatingBlockJet (alignEquiv hκ c R) := by
  let L := LevelField K
  let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
  set x : L := emb (X 0)
  set p : L := emb (X 1)
  set q : L := emb (X 2)
  set κL : L := algebraMap K L κ
  set cL : L := algebraMap K L c
  set y : L := κL * p + cL
  set a : L := aeval (lowerLevel7 x p q) (pivot7Free R)
  set G : Fin 6 → L := fun k =>
    -(aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
      y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R))) / a
  have hκL : κL ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ (RingHom.injective (algebraMap K L))
      (mem_nonZeroDivisors_of_ne_zero hκ)
  have : CharZero L := charZero_of_injective_algebraMap (RingHom.injective (algebraMap K L))
  obtain ⟨ha_ne, hsol, hgrad, _, _, _, _, _, _⟩ :=
    affine_binary_generic_levelDatum hGood.1 hκ hL hdvdR hdvdL
  have hAlt := affine_binary_eq_alternating_of_level2_zero hGood hκ hL hdvdR hdvdL hL2
  change a ≠ 0 at ha_ne
  change aeval (lowerLevel7 x p q) (const7Free R) + y * a = 0 at hsol
  change ∀ k : Fin 6, aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
    y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R)) = -(a * G k) at hgrad
  change G = ![κL, -κL, κL, 0, 0, 0] at hAlt
  obtain ⟨hN_pair, hN00, hN22, _, _, _⟩ :=
    affine_binary_alternating_N_eq_lambda_h hGood hκ hL hdvdR hdvdL hL2
  change ∀ i : Fin 6, lowerQuadMat R x p q y G i 3 = 0 ∧
      lowerQuadMat R x p q y G i 4 = 0 ∧ lowerQuadMat R x p q y G i 5 = 0 at hN_pair
  change lowerQuadMat R x p q y G 0 0 = 0 at hN00
  change lowerQuadMat R x p q y G 2 2 = 0 at hN22
  -- Helper: to prove `aeval ![X 0, X 0, X 0, X 0, X 1, X 2, X 2, X 2] Q = 0` in `MvPolynomial (Fin 3) K`,
  -- it suffices to prove `aeval ![p, p, p, p, κL * x + cL, q, q, q] Q = 0` in `L = LevelField K`!
  have hdiag_of_L : ∀ Q : MvPolynomial (Fin 8) K,
      aeval (![p, p, p, p, κL * x + cL, q, q, q] : Fin 8 → L) Q = 0 →
      aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 2, X 2] : Fin 8 → MvPolynomial (Fin 3) K) Q = 0 := by
    intro Q hQ
    let σ : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 3) K :=
      aeval ![X 1, C κ * X 0 + C c, X 2]
    let σInv : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 3) K :=
      aeval ![C κ⁻¹ * (X 1 - C c), X 0, X 2]
    have hσ_inv : σInv.comp σ = AlgHom.id K _ := by
      apply MvPolynomial.algHom_ext; intro i
      match i with
      | 0 => simp [σ, σInv]
      | 1 =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, σ, σInv, aeval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, map_add, map_sub, map_mul, aeval_C, MvPolynomial.algebraMap_eq]
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hκ, map_one, one_mul, sub_add_cancel]
      | 2 => simp [σ, σInv]
    have hcomp : aeval (fun i : Fin 3 => emb (X i)) (σ (aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 2, X 2] : Fin 8 → MvPolynomial (Fin 3) K) Q)) =
        aeval (![p, p, p, p, κL * x + cL, q, q, q] : Fin 8 → L) Q := by
      have hc : (aeval (fun i : Fin 3 => emb (X i))).comp (σ.comp (aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 2, X 2] : Fin 8 → MvPolynomial (Fin 3) K))) =
          aeval (![p, p, p, p, κL * x + cL, q, q, q] : Fin 8 → L) := by
        apply MvPolynomial.algHom_ext; intro r; fin_cases r <;> simp [σ, x, p, q, κL, cL]
      exact AlgHom.congr_fun hc Q
    have hσ0 : σ (aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 2, X 2] : Fin 8 → MvPolynomial (Fin 3) K) Q) = 0 :=
      IsFractionRing.injective (MvPolynomial (Fin 3) K) L (by
        rw [map_zero, ← aeval_levelField_X]; exact hcomp.trans hQ)
    have h2 : (σInv.comp σ) (aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 2, X 2] : Fin 8 → MvPolynomial (Fin 3) K) Q) = 0 := by
      simp only [AlgHom.comp_apply, hσ0, map_zero]
    exact (AlgHom.congr_fun hσ_inv _).symm.trans h2
  -- Relate `S = alignEquiv hκ c R` and its partial derivatives at `![p, p, p, p, κL * x + cL, q, q, q]`
  -- to `const7Free R` and `pivot7Free R` at `lowerLevel7 x p q`!
  set S : MvPolynomial (Fin 8) K := alignEquiv hκ c R
  let pt8 : Fin 8 → L := ![p, p, p, p, κL * x + cL, q, q, q]
  let low8 : Fin 8 → L := ![x, p, p, p, q, q, q, y]
  have hS_ev : ∀ P : MvPolynomial (Fin 8) K, aeval pt8 (alignEquiv hκ c P) = aeval low8 P := fun P => by
    have hc : (aeval pt8).comp (alignEquiv hκ c).toAlgHom = aeval low8 := by
      apply MvPolynomial.algHom_ext; intro r
      match r with
      | 0 =>
        simp [alignEquiv, pt8, low8, y, κL, cL]
        rw [← mul_assoc, inv_mul_cancel₀ hκL, one_mul]
      | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp [alignEquiv, pt8, low8, y, κL, cL]
    exact AlgHom.congr_fun hc P
  have hR_decomp : R = rename Fin.castSucc (const7Free R) + X 7 * rename Fin.castSucc (pivot7Free R) := by
    have hR7 := eq_X7_mul_pivot7Free_add_const7Free hGood.1
    linear_combination hR7
  have hev_low8 : ∀ P : MvPolynomial (Fin 7) K,
      aeval low8 (rename Fin.castSucc P) = aeval (lowerLevel7 x p q) P := fun P => by
    rw [aeval_rename]
    have hfun : low8 ∘ Fin.castSucc = lowerLevel7 x p q := by funext r; fin_cases r <;> rfl
    rw [hfun]
  -- Chain rule for `pderiv` on `alignEquiv hκ c P`:
  have hpd_align : ∀ (i : Fin 8) (P : MvPolynomial (Fin 8) K),
      pderiv i (alignEquiv hκ c P) =
      match i with
      | 0 => alignEquiv hκ c (pderiv 1 P)
      | 1 => alignEquiv hκ c (pderiv 2 P)
      | 2 => alignEquiv hκ c (pderiv 3 P)
      | 3 => C κ * alignEquiv hκ c (pderiv 7 P)
      | 4 => C κ⁻¹ * alignEquiv hκ c (pderiv 0 P)
      | 5 => alignEquiv hκ c (pderiv 4 P)
      | 6 => alignEquiv hκ c (pderiv 5 P)
      | 7 => alignEquiv hκ c (pderiv 6 P) := by
    intro i P
    induction P using MvPolynomial.induction_on with
    | C r => fin_cases i <;> simp [alignEquiv, pderiv_C]
    | add f g hf hg => fin_cases i <;> simp only [map_add, hf, hg] <;> ring
    | mul_X f j hf =>
      have hXj : pderiv i (alignEquiv hκ c (X j)) =
          match i with
          | 0 => alignEquiv hκ c (pderiv 1 (X j))
          | 1 => alignEquiv hκ c (pderiv 2 (X j))
          | 2 => alignEquiv hκ c (pderiv 3 (X j))
          | 3 => C κ * alignEquiv hκ c (pderiv 7 (X j))
          | 4 => C κ⁻¹ * alignEquiv hκ c (pderiv 0 (X j))
          | 5 => alignEquiv hκ c (pderiv 4 (X j))
          | 6 => alignEquiv hκ c (pderiv 5 (X j))
          | 7 => alignEquiv hκ c (pderiv 6 (X j)) := by
        fin_cases i <;> fin_cases j <;> simp [alignEquiv, pderiv_X, pderiv_mul, pderiv_C, MvPolynomial.algebraMap_eq]
      fin_cases i <;> simp only [map_mul, map_add, pderiv_mul, hf, hXj] <;> ring
  have hpd7_R : pderiv 7 R = rename Fin.castSucc (pivot7Free R) := by
    conv_lhs => rw [hR_decomp]
    rw [map_add, pderiv_mul, pderiv_X_self, one_mul]
    have h0 : ∀ Q : MvPolynomial (Fin 7) K, pderiv (7 : Fin 8) (rename Fin.castSucc Q) = 0 := fun Q =>
      pderiv_eq_zero_of_notMem_vars fun hm => by
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
        exact Fin.castSucc_ne_last a ha
    rw [h0, h0, mul_zero, zero_add, add_zero]
  have hpd_cast_R : ∀ k : Fin 7,
      pderiv k.castSucc R = rename Fin.castSucc (pderiv k (const7Free R)) +
        X 7 * rename Fin.castSucc (pderiv k (pivot7Free R)) := fun k => by
    conv_lhs => rw [hR_decomp]
    rw [map_add, pderiv_mul, pderiv_X]
    have hne : (7 : Fin 8) ≠ k.castSucc := (Fin.castSucc_ne_last k).symm
    rw [Pi.single_eq_of_ne hne, zero_mul, zero_add]
    have hren : ∀ Q : MvPolynomial (Fin 7) K,
        pderiv k.castSucc (rename Fin.castSucc Q) = rename Fin.castSucc (pderiv k Q) := fun Q => by
      induction Q using MvPolynomial.induction_on with
      | C r => simp [pderiv_C]
      | add f g hf hg => simp only [map_add, hf, hg]
      | mul_X f j hf =>
        simp only [map_mul, pderiv_mul, hf, rename_X, pderiv_X]
        by_cases hkj : k = j
        · subst hkj; simp
        · have hne' : j.castSucc ≠ k.castSucc := fun h => hkj (Fin.castSucc_injective 7 h).symm
          simp [Pi.single_eq_of_ne (Ne.symm hkj), Pi.single_eq_of_ne hne']
    rw [hren, hren]
  have hpd_cast2_R : ∀ r s : Fin 7,
      pderiv r.castSucc (pderiv s.castSucc R) = rename Fin.castSucc (pderiv r (pderiv s (const7Free R))) +
        X 7 * rename Fin.castSucc (pderiv r (pderiv s (pivot7Free R))) := fun r s => by
    rw [hpd_cast_R s, map_add, pderiv_mul, pderiv_X]
    have hne : (7 : Fin 8) ≠ r.castSucc := (Fin.castSucc_ne_last r).symm
    rw [Pi.single_eq_of_ne hne, zero_mul, zero_add]
    have hren : ∀ Q : MvPolynomial (Fin 7) K,
        pderiv r.castSucc (rename Fin.castSucc Q) = rename Fin.castSucc (pderiv r Q) := fun Q => by
      induction Q using MvPolynomial.induction_on with
      | C c0 => simp [pderiv_C]
      | add f g hf hg => simp only [map_add, hf, hg]
      | mul_X f j hf =>
        simp only [map_mul, pderiv_mul, hf, rename_X, pderiv_X]
        by_cases hkj : r = j
        · subst hkj; simp
        · simp [Pi.single_eq_of_ne (Ne.symm hkj),
            Pi.single_eq_of_ne (fun h => hkj (Fin.castSucc_injective 7 h).symm)]
    rw [hren, hren]
  have hpd_cast_7_R : ∀ k : Fin 7,
      pderiv k.castSucc (pderiv 7 R) = rename Fin.castSucc (pderiv k (pivot7Free R)) := fun k => by
    rw [hpd7_R]
    induction (pivot7Free R) using MvPolynomial.induction_on with
    | C c0 => simp [pderiv_C]
    | add f g hf hg => simp only [map_add, hf, hg]
    | mul_X f j hf =>
      simp only [map_mul, pderiv_mul, hf, rename_X, pderiv_X]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [Pi.single_eq_of_ne (Ne.symm hkj),
          Pi.single_eq_of_ne (fun h => hkj (Fin.castSucc_injective 7 h).symm)]
  have hG0 : G 0 = κL := by rw [hAlt]; rfl
  have hG1 : G 1 = -κL := by rw [hAlt]; rfl
  have hG2 : G 2 = κL := by rw [hAlt]; rfl
  have hG3 : G 3 = 0 := by rw [hAlt]; rfl
  have hG4 : G 4 = 0 := by rw [hAlt]; rfl
  have hG5 : G 5 = 0 := by rw [hAlt]; rfl
  have hs0 : (0 : Fin 6).succ = 1 := rfl
  have hs1 : (1 : Fin 6).succ = 2 := rfl
  have hs2 : (2 : Fin 6).succ = 3 := rfl
  have hs3 : (3 : Fin 6).succ = 4 := rfl
  have hs4 : (4 : Fin 6).succ = 5 := rfl
  have hs5 : (5 : Fin 6).succ = 6 := rfl
  have hlow8_7 : low8 7 = y := rfl
  have hκL_eq : algebraMap K L κ = κL := rfl
  -- Now verify all 10 fields of `AlternatingBlockJet S`!
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `diag_val`
    apply hdiag_of_L
    change aeval pt8 (alignEquiv hκ c R) = 0
    rw [hS_ev, hR_decomp, map_add, map_mul, hev_low8, hev_low8, aeval_X, hlow8_7]
    exact hsol
  · -- `diag_U_grad`
    intro j; apply hdiag_of_L
    change aeval pt8 (pderiv ⟨j.val + 5, by omega⟩ (alignEquiv hκ c R)) = 0
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
    rcases hj with rfl | rfl | rfl
    · change aeval pt8 (pderiv 5 (alignEquiv hκ c R)) = 0
      rw [hpd_align 5 R, hS_ev, show (4 : Fin 8) = (4 : Fin 7).castSucc from rfl,
        hpd_cast_R 4, map_add, map_mul, hev_low8, hev_low8, aeval_X, hlow8_7]
      have hg := hgrad 3; rw [hG3, hs3, mul_zero, neg_zero] at hg; exact hg
    · change aeval pt8 (pderiv 6 (alignEquiv hκ c R)) = 0
      rw [hpd_align 6 R, hS_ev, show (5 : Fin 8) = (5 : Fin 7).castSucc from rfl,
        hpd_cast_R 5, map_add, map_mul, hev_low8, hev_low8, aeval_X, hlow8_7]
      have hg := hgrad 4; rw [hG4, hs4, mul_zero, neg_zero] at hg; exact hg
    · change aeval pt8 (pderiv 7 (alignEquiv hκ c R)) = 0
      rw [hpd_align 7 R, hS_ev, show (6 : Fin 8) = (6 : Fin 7).castSucc from rfl,
        hpd_cast_R 6, map_add, map_mul, hev_low8, hev_low8, aeval_X, hlow8_7]
      have hg := hgrad 5; rw [hG5, hs5, mul_zero, neg_zero] at hg; exact hg
  · -- `diag_L03`
    apply hdiag_of_L
    change aeval pt8 (pderiv 0 (alignEquiv hκ c R) + pderiv 3 (alignEquiv hκ c R)) = 0
    rw [map_add, hpd_align 0 R, hpd_align 3 R, map_mul, aeval_C, hκL_eq, hS_ev, hS_ev,
      show (1 : Fin 8) = (1 : Fin 7).castSucc from rfl, hpd_cast_R 1, hpd7_R,
      map_add, map_mul, hev_low8, hev_low8, hev_low8, aeval_X, hlow8_7]
    have hg := hgrad 0; rw [hG0, hs0] at hg
    linear_combination hg
  · -- `diag_L13`
    apply hdiag_of_L
    change aeval pt8 (pderiv 1 (alignEquiv hκ c R) - pderiv 3 (alignEquiv hκ c R)) = 0
    rw [map_sub, hpd_align 1 R, hpd_align 3 R, map_mul, aeval_C, hκL_eq, hS_ev, hS_ev,
      show (2 : Fin 8) = (2 : Fin 7).castSucc from rfl, hpd_cast_R 2, hpd7_R,
      map_add, map_mul, hev_low8, hev_low8, hev_low8, aeval_X, hlow8_7]
    have hg := hgrad 1; rw [hG1, hs1] at hg
    linear_combination hg
  · -- `diag_L23`
    apply hdiag_of_L
    change aeval pt8 (pderiv 2 (alignEquiv hκ c R) + pderiv 3 (alignEquiv hκ c R)) = 0
    rw [map_add, hpd_align 2 R, hpd_align 3 R, map_mul, aeval_C, hκL_eq, hS_ev, hS_ev,
      show (3 : Fin 8) = (3 : Fin 7).castSucc from rfl, hpd_cast_R 3, hpd7_R,
      map_add, map_mul, hev_low8, hev_low8, hev_low8, aeval_X, hlow8_7]
    have hg := hgrad 2; rw [hG2, hs2] at hg
    linear_combination hg
  · -- `diag_L03_U`
    intro j; apply hdiag_of_L
    have hN0 := hN_pair 0
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
    rcases hj with rfl | rfl | rfl
    · change aeval pt8 (pderiv 5 (pderiv 0 (alignEquiv hκ c R) + pderiv 3 (alignEquiv hκ c R))) = 0
      rw [map_add, hpd_align 0 R, hpd_align 3 R, pderiv_mul, pderiv_C, zero_mul, zero_add,
        hpd_align 5, hpd_align 5, map_add, map_mul, aeval_C, hκL_eq, hS_ev, hS_ev,
        show (4 : Fin 8) = (4 : Fin 7).castSucc from rfl,
        show (1 : Fin 8) = (1 : Fin 7).castSucc from rfl,
        hpd_cast2_R 4 1, hpd_cast_7_R 4, map_add, map_mul, hev_low8, hev_low8, hev_low8, aeval_X, hlow8_7]
      have h := hN0.1; dsimp only [lowerQuadMat] at h
      rw [hG0, hG3, hs0, hs3, zero_mul, add_zero, div_eq_zero_iff] at h
      have h' := neg_eq_zero.mp (h.resolve_right ha_ne)
      rw [pderiv_comm_fin (4 : Fin 7) 1 (const7Free R), pderiv_comm_fin (4 : Fin 7) 1 (pivot7Free R)]
      linear_combination h'
    · change aeval pt8 (pderiv 6 (pderiv 0 (alignEquiv hκ c R) + pderiv 3 (alignEquiv hκ c R))) = 0
      rw [map_add, hpd_align 0 R, hpd_align 3 R, pderiv_mul, pderiv_C, zero_mul, zero_add,
        hpd_align 6, hpd_align 6, map_add, map_mul, aeval_C, hκL_eq, hS_ev, hS_ev,
        show (5 : Fin 8) = (5 : Fin 7).castSucc from rfl,
        show (1 : Fin 8) = (1 : Fin 7).castSucc from rfl,
        hpd_cast2_R 5 1, hpd_cast_7_R 5, map_add, map_mul, hev_low8, hev_low8, hev_low8, aeval_X, hlow8_7]
      have h := hN0.2.1; dsimp only [lowerQuadMat] at h
      rw [hG0, hG4, hs0, hs4, zero_mul, add_zero, div_eq_zero_iff] at h
      have h' := neg_eq_zero.mp (h.resolve_right ha_ne)
      rw [pderiv_comm_fin (5 : Fin 7) 1 (const7Free R), pderiv_comm_fin (5 : Fin 7) 1 (pivot7Free R)]
      linear_combination h'
    · change aeval pt8 (pderiv 7 (pderiv 0 (alignEquiv hκ c R) + pderiv 3 (alignEquiv hκ c R))) = 0
      rw [map_add, hpd_align 0 R, hpd_align 3 R, pderiv_mul, pderiv_C, zero_mul, zero_add,
        hpd_align 7, hpd_align 7, map_add, map_mul, aeval_C, hκL_eq, hS_ev, hS_ev,
        show (6 : Fin 8) = (6 : Fin 7).castSucc from rfl,
        show (1 : Fin 8) = (1 : Fin 7).castSucc from rfl,
        hpd_cast2_R 6 1, hpd_cast_7_R 6, map_add, map_mul, hev_low8, hev_low8, hev_low8, aeval_X, hlow8_7]
      have h := hN0.2.2; dsimp only [lowerQuadMat] at h
      rw [hG0, hG5, hs0, hs5, zero_mul, add_zero, div_eq_zero_iff] at h
      have h' := neg_eq_zero.mp (h.resolve_right ha_ne)
      rw [pderiv_comm_fin (6 : Fin 7) 1 (const7Free R), pderiv_comm_fin (6 : Fin 7) 1 (pivot7Free R)]
      linear_combination h'
  · -- `diag_L13_U`
    intro j; apply hdiag_of_L
    have hN1 := hN_pair 1
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
    rcases hj with rfl | rfl | rfl
    · change aeval pt8 (pderiv 5 (pderiv 1 (alignEquiv hκ c R) - pderiv 3 (alignEquiv hκ c R))) = 0
      rw [map_sub, hpd_align 1 R, hpd_align 3 R, pderiv_mul, pderiv_C, zero_mul, zero_add,
        hpd_align 5, hpd_align 5, map_sub, map_mul, aeval_C, hκL_eq, hS_ev, hS_ev,
        show (4 : Fin 8) = (4 : Fin 7).castSucc from rfl,
        show (2 : Fin 8) = (2 : Fin 7).castSucc from rfl,
        hpd_cast2_R 4 2, hpd_cast_7_R 4, map_add, map_mul, hev_low8, hev_low8, hev_low8, aeval_X, hlow8_7]
      have h := hN1.1; dsimp only [lowerQuadMat] at h
      rw [hG1, hG3, hs1, hs3, zero_mul, add_zero, div_eq_zero_iff] at h
      have h' := neg_eq_zero.mp (h.resolve_right ha_ne)
      rw [pderiv_comm_fin (4 : Fin 7) 2 (const7Free R), pderiv_comm_fin (4 : Fin 7) 2 (pivot7Free R)]
      linear_combination h'
    · change aeval pt8 (pderiv 6 (pderiv 1 (alignEquiv hκ c R) - pderiv 3 (alignEquiv hκ c R))) = 0
      rw [map_sub, hpd_align 1 R, hpd_align 3 R, pderiv_mul, pderiv_C, zero_mul, zero_add,
        hpd_align 6, hpd_align 6, map_sub, map_mul, aeval_C, hκL_eq, hS_ev, hS_ev,
        show (5 : Fin 8) = (5 : Fin 7).castSucc from rfl,
        show (2 : Fin 8) = (2 : Fin 7).castSucc from rfl,
        hpd_cast2_R 5 2, hpd_cast_7_R 5, map_add, map_mul, hev_low8, hev_low8, hev_low8, aeval_X, hlow8_7]
      have h := hN1.2.1; dsimp only [lowerQuadMat] at h
      rw [hG1, hG4, hs1, hs4, zero_mul, add_zero, div_eq_zero_iff] at h
      have h' := neg_eq_zero.mp (h.resolve_right ha_ne)
      rw [pderiv_comm_fin (5 : Fin 7) 2 (const7Free R), pderiv_comm_fin (5 : Fin 7) 2 (pivot7Free R)]
      linear_combination h'
    · change aeval pt8 (pderiv 7 (pderiv 1 (alignEquiv hκ c R) - pderiv 3 (alignEquiv hκ c R))) = 0
      rw [map_sub, hpd_align 1 R, hpd_align 3 R, pderiv_mul, pderiv_C, zero_mul, zero_add,
        hpd_align 7, hpd_align 7, map_sub, map_mul, aeval_C, hκL_eq, hS_ev, hS_ev,
        show (6 : Fin 8) = (6 : Fin 7).castSucc from rfl,
        show (2 : Fin 8) = (2 : Fin 7).castSucc from rfl,
        hpd_cast2_R 6 2, hpd_cast_7_R 6, map_add, map_mul, hev_low8, hev_low8, hev_low8, aeval_X, hlow8_7]
      have h := hN1.2.2; dsimp only [lowerQuadMat] at h
      rw [hG1, hG5, hs1, hs5, zero_mul, add_zero, div_eq_zero_iff] at h
      have h' := neg_eq_zero.mp (h.resolve_right ha_ne)
      rw [pderiv_comm_fin (6 : Fin 7) 2 (const7Free R), pderiv_comm_fin (6 : Fin 7) 2 (pivot7Free R)]
      linear_combination h'
  · -- `diag_L23_U`
    intro j; apply hdiag_of_L
    have hN2 := hN_pair 2
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
    rcases hj with rfl | rfl | rfl
    · change aeval pt8 (pderiv 5 (pderiv 2 (alignEquiv hκ c R) + pderiv 3 (alignEquiv hκ c R))) = 0
      rw [map_add, hpd_align 2 R, hpd_align 3 R, pderiv_mul, pderiv_C, zero_mul, zero_add,
        hpd_align 5, hpd_align 5, map_add, map_mul, aeval_C, hκL_eq, hS_ev, hS_ev,
        show (4 : Fin 8) = (4 : Fin 7).castSucc from rfl,
        show (3 : Fin 8) = (3 : Fin 7).castSucc from rfl,
        hpd_cast2_R 4 3, hpd_cast_7_R 4, map_add, map_mul, hev_low8, hev_low8, hev_low8, aeval_X, hlow8_7]
      have h := hN2.1; dsimp only [lowerQuadMat] at h
      rw [hG2, hG3, hs2, hs3, zero_mul, add_zero, div_eq_zero_iff] at h
      have h' := neg_eq_zero.mp (h.resolve_right ha_ne)
      rw [pderiv_comm_fin (4 : Fin 7) 3 (const7Free R), pderiv_comm_fin (4 : Fin 7) 3 (pivot7Free R)]
      linear_combination h'
    · change aeval pt8 (pderiv 6 (pderiv 2 (alignEquiv hκ c R) + pderiv 3 (alignEquiv hκ c R))) = 0
      rw [map_add, hpd_align 2 R, hpd_align 3 R, pderiv_mul, pderiv_C, zero_mul, zero_add,
        hpd_align 6, hpd_align 6, map_add, map_mul, aeval_C, hκL_eq, hS_ev, hS_ev,
        show (5 : Fin 8) = (5 : Fin 7).castSucc from rfl,
        show (3 : Fin 8) = (3 : Fin 7).castSucc from rfl,
        hpd_cast2_R 5 3, hpd_cast_7_R 5, map_add, map_mul, hev_low8, hev_low8, hev_low8, aeval_X, hlow8_7]
      have h := hN2.2.1; dsimp only [lowerQuadMat] at h
      rw [hG2, hG4, hs2, hs4, zero_mul, add_zero, div_eq_zero_iff] at h
      have h' := neg_eq_zero.mp (h.resolve_right ha_ne)
      rw [pderiv_comm_fin (5 : Fin 7) 3 (const7Free R), pderiv_comm_fin (5 : Fin 7) 3 (pivot7Free R)]
      linear_combination h'
    · change aeval pt8 (pderiv 7 (pderiv 2 (alignEquiv hκ c R) + pderiv 3 (alignEquiv hκ c R))) = 0
      rw [map_add, hpd_align 2 R, hpd_align 3 R, pderiv_mul, pderiv_C, zero_mul, zero_add,
        hpd_align 7, hpd_align 7, map_add, map_mul, aeval_C, hκL_eq, hS_ev, hS_ev,
        show (6 : Fin 8) = (6 : Fin 7).castSucc from rfl,
        show (3 : Fin 8) = (3 : Fin 7).castSucc from rfl,
        hpd_cast2_R 6 3, hpd_cast_7_R 6, map_add, map_mul, hev_low8, hev_low8, hev_low8, aeval_X, hlow8_7]
      have h := hN2.2.2; dsimp only [lowerQuadMat] at h
      rw [hG2, hG5, hs2, hs5, zero_mul, add_zero, div_eq_zero_iff] at h
      have h' := neg_eq_zero.mp (h.resolve_right ha_ne)
      rw [pderiv_comm_fin (6 : Fin 7) 3 (const7Free R), pderiv_comm_fin (6 : Fin 7) 3 (pivot7Free R)]
      linear_combination h'
  · -- `mixed_03`
    apply hdiag_of_L
    change aeval pt8 (pderiv 0 (pderiv 3 (alignEquiv hκ c R))) = 0
    rw [hpd_align 3 R, pderiv_mul, pderiv_C, zero_mul, zero_add, hpd_align 0,
      map_mul, aeval_C, hκL_eq, hS_ev, show (1 : Fin 8) = (1 : Fin 7).castSucc from rfl,
      hpd_cast_7_R 1, hev_low8]
    have hB11 : pderiv (1 : Fin 7) (pderiv 1 (const7Free R)) = 0 :=
      pderiv_eq_zero_of_degreeOf_eq_zero (affine_decomp_var 1 (degreeOf_const7Free_le_one hGood.1 1)).2.1
    have hA11 : pderiv (1 : Fin 7) (pderiv 1 (pivot7Free R)) = 0 :=
      pderiv_eq_zero_of_degreeOf_eq_zero (affine_decomp_var 1 (degreeOf_pivot7Free_le_one hGood.1 1)).2.1
    dsimp only [lowerQuadMat] at hN00
    rw [hs0, hB11, hA11, map_zero, mul_zero, zero_add, hG0, div_eq_zero_iff] at hN00
    have h2κ : 2 * (κL * aeval (lowerLevel7 x p q) (pderiv 1 (pivot7Free R))) = 0 := by
      have h' := neg_eq_zero.mp (hN00.resolve_right ha_ne); linear_combination h'
    exact (mul_eq_zero.mp h2κ).resolve_left two_ne_zero
  · -- `mixed_23`
    apply hdiag_of_L
    change aeval pt8 (pderiv 2 (pderiv 3 (alignEquiv hκ c R))) = 0
    rw [hpd_align 3 R, pderiv_mul, pderiv_C, zero_mul, zero_add, hpd_align 2,
      map_mul, aeval_C, hκL_eq, hS_ev, show (3 : Fin 8) = (3 : Fin 7).castSucc from rfl,
      hpd_cast_7_R 3, hev_low8]
    have hB33 : pderiv (3 : Fin 7) (pderiv 3 (const7Free R)) = 0 :=
      pderiv_eq_zero_of_degreeOf_eq_zero (affine_decomp_var 3 (degreeOf_const7Free_le_one hGood.1 3)).2.1
    have hA33 : pderiv (3 : Fin 7) (pderiv 3 (pivot7Free R)) = 0 :=
      pderiv_eq_zero_of_degreeOf_eq_zero (affine_decomp_var 3 (degreeOf_pivot7Free_le_one hGood.1 3)).2.1
    dsimp only [lowerQuadMat] at hN22
    rw [hs2, hB33, hA33, map_zero, mul_zero, zero_add, hG2, div_eq_zero_iff] at hN22
    have h2κ : 2 * (κL * aeval (lowerLevel7 x p q) (pderiv 3 (pivot7Free R))) = 0 := by
      have h' := neg_eq_zero.mp (hN22.resolve_right ha_ne); linear_combination h'
    exact (mul_eq_zero.mp h2κ).resolve_left two_ne_zero

/-! ## Section 5: `revPoly` transport, `AlternatingD1AlignedJet`, and `D1BinaryAffineToAlternatingJet` consumer -/

/-- Block reversal permutation `(0,1,2,3; 4,5,6,7) ↦ (3,2,1,0; 7,6,5,4)`. -/
def revBlocks : Fin 8 → Fin 8 := ![3, 2, 1, 0, 7, 6, 5, 4]

lemma revBlocks_invol : ∀ i : Fin 8, revBlocks (revBlocks i) = i := by
  intro i; fin_cases i <;> rfl

lemma alignEquiv_revPoly_eq {κ c : K} (hκ : κ ≠ 0) (R : MvPolynomial (Fin 8) K) :
    alignEquiv (inv_ne_zero hκ) (-c / κ) (revPoly R) = rename revBlocks (swapLU (alignEquiv hκ c R)) := by
  have hcomp : ((alignEquiv (inv_ne_zero hκ) (-c / κ)).toAlgHom.comp (rename (Fin.rev : Fin 8 → Fin 8))) =
      (rename revBlocks).comp (swapLU.comp (alignEquiv hκ c).toAlgHom) := by
    apply MvPolynomial.algHom_ext; intro i
    match i with
    | 0 =>
      have hr0 : Fin.rev (0 : Fin 8) = 7 := rfl
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, alignEquiv,
        AlgEquiv.ofAlgHom_apply, rename_X, swapLU, revBlocks, hr0, aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        map_add, map_sub, map_mul, aeval_C, rename_C, MvPolynomial.algebraMap_eq,
        map_div₀, map_neg, inv_inv, mul_sub, mul_add, div_eq_inv_mul]
      ring
    | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp [alignEquiv, swapLU, revBlocks, Fin.rev]
    | 7 =>
      have hr7 : Fin.rev (7 : Fin 8) = 0 := rfl
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, alignEquiv,
        AlgEquiv.ofAlgHom_apply, rename_X, swapLU, revBlocks, hr7, aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        map_add, map_sub, map_mul, aeval_C, rename_C, MvPolynomial.algebraMap_eq,
        map_div₀, map_neg, inv_inv, mul_sub, div_eq_inv_mul]
      have h1 : (C κ * C κ⁻¹ : MvPolynomial (Fin 8) K) = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hκ, map_one]
      linear_combination C c * h1
  exact AlgHom.congr_fun hcomp R

set_option maxHeartbeats 800000 in
open IntegrableSystems.CubeType.O2ResidualD1 in
/-- Transport `AlternatingBlockJet` across `revBlocks` when `PolyMA S` and `AlternatingBlockJet S` hold:
if `S` and `rename revBlocks (swapLU S)` both satisfy `AlternatingBlockJet`, then `AlternatingD1AlignedJet S`! -/
theorem alternatingD1AlignedJet_of_blockJet_and_revBlockJet [CharZero K]
    {S : MvPolynomial (Fin 8) K} (hMA : PolyMA S)
    (hL : AlternatingBlockJet S)
    (hRevU : AlternatingBlockJet (rename revBlocks (swapLU S))) :
    AlternatingD1AlignedJet S := by
  refine ⟨hL, ?_⟩
  set T : MvPolynomial (Fin 8) K := rename revBlocks (swapLU S)
  have hS_eq : swapLU S = rename revBlocks T := by
    rw [show T = rename revBlocks (swapLU S) from rfl, rename_rename]
    have h1 : revBlocks ∘ revBlocks = id := funext revBlocks_invol
    rw [h1, rename_id_apply]
  have hMA_swap : PolyMA (swapLU S) := fun i => by
    have hbij : Function.Injective (![4, 5, 6, 7, 0, 1, 2, 3] : Fin 8 → Fin 8) := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
    have := degreeOf_rename_of_injective (p := S) hbij (![4, 5, 6, 7, 0, 1, 2, 3] i)
    have hid : (![4, 5, 6, 7, 0, 1, 2, 3] : Fin 8 → Fin 8) (![4, 5, 6, 7, 0, 1, 2, 3] i) = i := by
      fin_cases i <;> rfl
    rw [hid] at this; rw [swapLU, this]; exact hMA _
  have hMA_T : PolyMA T := fun i => by
    have hbij : Function.Injective revBlocks := Function.Involutive.injective revBlocks_invol
    have := degreeOf_rename_of_injective (p := swapLU S) hbij (revBlocks i)
    rw [revBlocks_invol] at this; rw [show T = rename revBlocks (swapLU S) from rfl, this]; exact hMA_swap _
  -- Helper: from `Q` multiaffine in `5, 6, 7` vanishing to order 1 on `(p,p,p,p; u,q,q,q)`,
  -- `Q` vanishes on ALL `(p,p,p,p; U₀,U₁,U₂,U₃)`!
  have hfull_diag : ∀ Q : MvPolynomial (Fin 8) K,
      Q.degreeOf 5 ≤ 1 → Q.degreeOf 6 ≤ 1 → Q.degreeOf 7 ≤ 1 →
      aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 2, X 2] : Fin 8 → MvPolynomial (Fin 3) K) Q = 0 →
      (∀ j : Fin 3, aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 2, X 2] : Fin 8 → MvPolynomial (Fin 3) K)
        (pderiv ⟨j.val + 5, by omega⟩ Q) = 0) →
      aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 3, X 4] : Fin 8 → MvPolynomial (Fin 5) K) Q = 0 := by
    intro Q h5 h6 h7 hv hg
    let A := MvPolynomial (Fin 2) K
    let Φ : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 3) A :=
      aeval ![C (X 0), C (X 0), C (X 0), C (X 0), C (X 1), X 0, X 1, X 2]
    set P : MvPolynomial (Fin 3) A := Φ Q
    have hP_MA : ∀ i : Fin 3, P.degreeOf i ≤ 1 := fun i => by
      let target : Fin 8 := ⟨i.val + 5, by omega⟩
      have hgen : ∀ j : Fin 8, (Φ (X j)).degreeOf i ≤ if j = target then 1 else 0 := fun j => by
        fin_cases j <;> fin_cases i <;> simp [Φ, target, degreeOf_C, degreeOf_X]
      rw [show P = Φ Q from rfl, Q.as_sum, map_sum]
      refine le_trans (degreeOf_sum_le _ _ _) (Finset.sup_le fun d hd => ?_)
      rw [monomial_eq, map_mul, map_finsuppProd]
      have hC0 : (Φ (C (Q.coeff d))).degreeOf i = 0 := by simp [Φ, MvPolynomial.algebraMap_eq]
      refine le_trans (degreeOf_mul_le _ _ _) ?_; rw [hC0, zero_add]
      refine le_trans (degreeOf_prod_le _ _ _) ?_
      refine le_trans (Finset.sum_le_sum (g := fun j => d j * if j = target then 1 else 0) fun j _ => by
        dsimp only; rw [map_pow]; exact le_trans (degreeOf_pow_le _ _ _) (Nat.mul_le_mul_left _ (hgen j))) ?_
      have hdt : d target ≤ 1 := le_trans (le_degreeOf_of_mem_support target hd) (by
        fin_cases i <;> assumption)
      refine le_trans (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _) ?_
      simpa using hdt
    let ι3 : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 1) A := aeval ![C (X 0), C (X 1), X 0]
    have hP_val : aeval (![X 0, X 0, X 0] : Fin 3 → MvPolynomial (Fin 1) A) P = 0 := by
      have hcomp : ((aeval (![X 0, X 0, X 0] : Fin 3 → MvPolynomial (Fin 1) A)).restrictScalars K).comp Φ =
          ι3.comp (aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 2, X 2] : Fin 8 → MvPolynomial (Fin 3) K)) := by
        apply MvPolynomial.algHom_ext; intro j; fin_cases j <;> simp [Φ, ι3, MvPolynomial.algebraMap_eq]
      have := AlgHom.congr_fun hcomp Q
      simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars'] at this
      rw [show P = Φ Q from rfl, this, hv, map_zero]
    have hP_grad : ∀ i : Fin 3, aeval (![X 0, X 0, X 0] : Fin 3 → MvPolynomial (Fin 1) A) (pderiv i P) = 0 := by
      intro i
      have hpd_comm : ∀ F : MvPolynomial (Fin 8) K, pderiv i (Φ F) = Φ (pderiv ⟨i.val + 5, by omega⟩ F) := fun F => by
        induction F using MvPolynomial.induction_on with
        | C r => simp [Φ]
        | add f g hf hg => simp only [map_add, hf, hg]
        | mul_X f j hf =>
          simp only [map_mul, pderiv_mul, hf]
          have hXj : pderiv i (Φ (X j)) = Φ (pderiv ⟨i.val + 5, by omega⟩ (X j)) := by
            fin_cases i <;> fin_cases j <;> simp [Φ, pderiv_X]
          rw [hXj, map_add, map_mul, map_mul]
      rw [show P = Φ Q from rfl, hpd_comm Q]
      have hcomp : ((aeval (![X 0, X 0, X 0] : Fin 3 → MvPolynomial (Fin 1) A)).restrictScalars K).comp Φ =
          ι3.comp (aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 2, X 2] : Fin 8 → MvPolynomial (Fin 3) K)) := by
        apply MvPolynomial.algHom_ext; intro j; fin_cases j <;> simp [Φ, ι3, MvPolynomial.algebraMap_eq]
      have := AlgHom.congr_fun hcomp (pderiv ⟨i.val + 5, by omega⟩ Q)
      simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars'] at this
      rw [this, hg i, map_zero]
    have hP0 : P = 0 := polyMA3_eq_zero_of_diag_val_grad (K := K) hP_MA hP_val hP_grad
    let recomb : MvPolynomial (Fin 3) A →+* MvPolynomial (Fin 5) K :=
      MvPolynomial.eval₂Hom (rename (![0, 1] : Fin 2 → Fin 5)).toRingHom ![X 2, X 3, X 4]
    have hrec : recomb.comp Φ.toRingHom =
        (aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 3, X 4] : Fin 8 → MvPolynomial (Fin 5) K)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [recomb, Φ, MvPolynomial.algebraMap_eq]
      · intro j; fin_cases j <;> simp [recomb, Φ] <;> rw [rename_X] <;> rfl
    have := RingHom.congr_fun hrec Q
    simpa [RingHom.comp_apply, show Φ Q = P from rfl, hP0] using this.symm
  -- Helper: `pderiv` commutes with `rename revBlocks`
  have hpd_rev : ∀ (i : Fin 8) (F : MvPolynomial (Fin 8) K),
      pderiv i (rename revBlocks F) = rename revBlocks (pderiv (revBlocks i) F) := fun i F => by
    induction F using MvPolynomial.induction_on with
    | C r => simp [pderiv_C]
    | add f g hf hg => simp only [map_add, hf, hg]
    | mul_X f j hf =>
      simp only [map_mul, pderiv_mul, hf, rename_X, pderiv_X]
      by_cases hij : i = revBlocks j
      · subst hij; rw [revBlocks_invol]; simp
      · have hij' : revBlocks i ≠ j := fun h => hij (by rw [← h, revBlocks_invol])
        simp [Pi.single_eq_of_ne (Ne.symm hij), Pi.single_eq_of_ne (Ne.symm hij')]
  -- Helper: if `Q` vanishes on ALL `(p, p, p, p; U₀, U₁, U₂, U₃)`, then `rename revBlocks Q`
  -- vanishes (and its `5, 6, 7`-derivatives vanish!) on `(p, p, p, p; u, q, q, q)`!
  have hrev_val_grad : ∀ Q : MvPolynomial (Fin 8) K,
      aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 3, X 4] : Fin 8 → MvPolynomial (Fin 5) K) Q = 0 →
      aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 2, X 2] : Fin 8 → MvPolynomial (Fin 3) K) (rename revBlocks Q) = 0 ∧
      ∀ j : Fin 3, aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 2, X 2] : Fin 8 → MvPolynomial (Fin 3) K)
        (pderiv ⟨j.val + 5, by omega⟩ (rename revBlocks Q)) = 0 := by
    intro Q hQ0
    refine ⟨?_, ?_⟩
    · have hcomp : (aeval (![X 0, X 2, X 2, X 2, X 1] : Fin 5 → MvPolynomial (Fin 3) K)).comp
          (aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 3, X 4] : Fin 8 → MvPolynomial (Fin 5) K)) =
          (aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 2, X 2] : Fin 8 → MvPolynomial (Fin 3) K)).comp
            (rename revBlocks) := by
        apply MvPolynomial.algHom_ext; intro r; fin_cases r <;> simp [revBlocks]
      have := AlgHom.congr_fun hcomp Q
      simp only [AlgHom.comp_apply] at this
      rw [← this, hQ0, map_zero]
    · intro j
      -- Differentiate `aeval ![X 0, X 0, X 0, X 0, X 1, X 2, X 3, X 4] Q = 0` w.r.t. `X (4 - j)`!
      let idx5 : Fin 5 := match j with | 0 => 3 | 1 => 2 | 2 => 1
      have hpd_chain : ∀ F : MvPolynomial (Fin 8) K,
          pderiv idx5 (aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 3, X 4] : Fin 8 → MvPolynomial (Fin 5) K) F) =
          aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 3, X 4] : Fin 8 → MvPolynomial (Fin 5) K)
            (pderiv (revBlocks ⟨j.val + 5, by omega⟩) F) := fun F => by
        induction F using MvPolynomial.induction_on with
        | C r => simp [pderiv_C]
        | add f g hf hg => simp only [map_add, hf, hg]
        | mul_X f r hf =>
          simp only [map_mul, pderiv_mul, hf, aeval_X]
          have hXr : pderiv idx5 ((![X 0, X 0, X 0, X 0, X 1, X 2, X 3, X 4] : Fin 8 → MvPolynomial (Fin 5) K) r) =
              aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 3, X 4] : Fin 8 → MvPolynomial (Fin 5) K)
                (pderiv (revBlocks ⟨j.val + 5, by omega⟩) (X r : MvPolynomial (Fin 8) K)) := by
            fin_cases j <;> fin_cases r <;> simp [idx5, revBlocks, pderiv_X]
          rw [hXr, map_add, map_mul, map_mul, aeval_X]
      have hpdQ0 : aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 3, X 4] : Fin 8 → MvPolynomial (Fin 5) K)
          (pderiv (revBlocks ⟨j.val + 5, by omega⟩) Q) = 0 := by
        rw [← hpd_chain Q, hQ0, map_zero]
      rw [hpd_rev]
      have hcomp : (aeval (![X 0, X 2, X 2, X 2, X 1] : Fin 5 → MvPolynomial (Fin 3) K)).comp
          (aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 3, X 4] : Fin 8 → MvPolynomial (Fin 5) K)) =
          (aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 2, X 2] : Fin 8 → MvPolynomial (Fin 3) K)).comp
            (rename revBlocks) := by
        apply MvPolynomial.algHom_ext; intro r; fin_cases r <;> simp [revBlocks]
      have := AlgHom.congr_fun hcomp (pderiv (revBlocks ⟨j.val + 5, by omega⟩) Q)
      simp only [AlgHom.comp_apply] at this
      rw [← this, hpdQ0, map_zero]
  -- Apply `hfull_diag` to `T`, `∂₀ T + ∂₃ T`, `∂₁ T - ∂₃ T`, `∂₂ T + ∂₃ T`!
  have hMA_pd : ∀ (i j : Fin 8), (pderiv i T).degreeOf j ≤ 1 := fun i j =>
    le_trans (degreeOf_pderiv_le i j T) (hMA_T j)
  have hT_full := hfull_diag T (hMA_T 5) (hMA_T 6) (hMA_T 7) hRevU.diag_val hRevU.diag_U_grad
  have hT03_full := hfull_diag (pderiv 0 T + pderiv 3 T)
    (le_trans (degreeOf_add_le _ _ _) (max_le (hMA_pd 0 5) (hMA_pd 3 5)))
    (le_trans (degreeOf_add_le _ _ _) (max_le (hMA_pd 0 6) (hMA_pd 3 6)))
    (le_trans (degreeOf_add_le _ _ _) (max_le (hMA_pd 0 7) (hMA_pd 3 7)))
    hRevU.diag_L03 hRevU.diag_L03_U
  have hT13_full := hfull_diag (pderiv 1 T - pderiv 3 T)
    (le_trans (degreeOf_sub_le _ _ _) (max_le (hMA_pd 1 5) (hMA_pd 3 5)))
    (le_trans (degreeOf_sub_le _ _ _) (max_le (hMA_pd 1 6) (hMA_pd 3 6)))
    (le_trans (degreeOf_sub_le _ _ _) (max_le (hMA_pd 1 7) (hMA_pd 3 7)))
    hRevU.diag_L13 hRevU.diag_L13_U
  have hT23_full := hfull_diag (pderiv 2 T + pderiv 3 T)
    (le_trans (degreeOf_add_le _ _ _) (max_le (hMA_pd 2 5) (hMA_pd 3 5)))
    (le_trans (degreeOf_add_le _ _ _) (max_le (hMA_pd 2 6) (hMA_pd 3 6)))
    (le_trans (degreeOf_add_le _ _ _) (max_le (hMA_pd 2 7) (hMA_pd 3 7)))
    hRevU.diag_L23 hRevU.diag_L23_U
  have hT20_full : aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 3, X 4] : Fin 8 → MvPolynomial (Fin 5) K)
      (pderiv 2 T - pderiv 0 T) = 0 := by
    have h := congrArg₂ (· - ·) hT23_full hT03_full
    simp only [sub_self, ← map_sub] at h
    convert h using 2; ring
  have hT10_full : aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 3, X 4] : Fin 8 → MvPolynomial (Fin 5) K)
      (pderiv 1 T + pderiv 0 T) = 0 := by
    have h := congrArg₂ (· + ·) hT13_full hT03_full
    simp only [add_zero, ← map_add] at h
    convert h using 2; ring
  have h0_vg := hrev_val_grad T hT_full
  have h03_vg := hrev_val_grad (pderiv 0 T + pderiv 3 T) hT03_full
  have h20_vg := hrev_val_grad (pderiv 2 T - pderiv 0 T) hT20_full
  have h10_vg := hrev_val_grad (pderiv 1 T + pderiv 0 T) hT10_full
  -- First 8 fields of `AlternatingBlockJet (swapLU S)` are immediate!
  have hdiag_val : aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 2, X 2] : Fin 8 → MvPolynomial (Fin 3) K) (swapLU S) = 0 := by
    rw [hS_eq]; exact h0_vg.1
  have hdiag_U_grad : ∀ j : Fin 3, aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 2, X 2] : Fin 8 → MvPolynomial (Fin 3) K)
      (pderiv ⟨j.val + 5, by omega⟩ (swapLU S)) = 0 := fun j => by
    rw [hS_eq]; exact h0_vg.2 j
  have h03_eq : pderiv 0 (swapLU S) + pderiv 3 (swapLU S) = rename revBlocks (pderiv 0 T + pderiv 3 T) := by
    have hr0 : revBlocks 0 = 3 := rfl
    have hr3 : revBlocks 3 = 0 := rfl
    rw [hS_eq, hpd_rev 0 T, hpd_rev 3 T, hr0, hr3, map_add, add_comm]
  have h13_eq : pderiv 1 (swapLU S) - pderiv 3 (swapLU S) = rename revBlocks (pderiv 2 T - pderiv 0 T) := by
    have hr1 : revBlocks 1 = 2 := rfl
    have hr3 : revBlocks 3 = 0 := rfl
    rw [hS_eq, hpd_rev 1 T, hpd_rev 3 T, hr1, hr3, map_sub]
  have h23_eq : pderiv 2 (swapLU S) + pderiv 3 (swapLU S) = rename revBlocks (pderiv 1 T + pderiv 0 T) := by
    have hr2 : revBlocks 2 = 1 := rfl
    have hr3 : revBlocks 3 = 0 := rfl
    rw [hS_eq, hpd_rev 2 T, hpd_rev 3 T, hr2, hr3, map_add]
  -- Now prove `mixed_03` and `mixed_23` of `swapLU S` by showing `T` lies in `J_L ⊗ J_U` with `P_FE = 0`!
  -- Notice `swapLU S = rename revBlocks T`, and `Evec i (X 3) (X 2) (X 1) (X 0) = -Evec i (X 0) (X 1) (X 2) (X 3)`
  -- and `Fvec a (X 3) (X 2) (X 1) (X 0) = Fvec a (X 0) (X 1) (X 2) (X 3)`!
  -- First expand `T` in `J_L(T) ⊗ Poly(U)` AND `S` in `J_L(S) ⊗ Poly(U)` using `existsUnique_J_basis_of_diag_alternating`!
  have hT_E_F : ∃ (M : Fin 3 → Fin 3 → K) (P_EF : Fin 3 → Fin 2 → K) (P_FE : Fin 2 → Fin 3 → K) (N : Fin 2 → Fin 2 → K),
      T =
        (∑ i : Fin 3, ∑ j : Fin 3, C (M i j) * (Evec i (X 0) (X 1) (X 2) (X 3) * Evec j (X 4) (X 5) (X 6) (X 7))) +
        (∑ i : Fin 3, ∑ b : Fin 2, C (P_EF i b) * (Evec i (X 0) (X 1) (X 2) (X 3) * Fvec b (X 4) (X 5) (X 6) (X 7))) +
        (∑ a : Fin 2, ∑ j : Fin 3, C (P_FE a j) * (Fvec a (X 0) (X 1) (X 2) (X 3) * Evec j (X 4) (X 5) (X 6) (X 7))) +
        (∑ a : Fin 2, ∑ b : Fin 2, C (N a b) * (Fvec a (X 0) (X 1) (X 2) (X 3) * Fvec b (X 4) (X 5) (X 6) (X 7))) := by
    -- Expand `T` along `L` (`X 0..3`) and `swapLU T` along `L` (`X 4..7`), then intersect!
    let splitLU' : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 4) (MvPolynomial (Fin 4) K) :=
      aeval ![X 0, X 1, X 2, X 3, C (X 0), C (X 1), C (X 2), C (X 3)]
    let joinLU' : MvPolynomial (Fin 4) (MvPolynomial (Fin 4) K) →+* MvPolynomial (Fin 8) K :=
      MvPolynomial.eval₂Hom (rename (![4, 5, 6, 7] : Fin 4 → Fin 8)).toRingHom ![X 0, X 1, X 2, X 3]
    have hjoin : ∀ P : MvPolynomial (Fin 8) K, joinLU' (splitLU' P) = P := fun P => by
      have hc : joinLU'.comp splitLU'.toRingHom = RingHom.id _ := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp [joinLU', splitLU', MvPolynomial.algebraMap_eq]
        · intro i; fin_cases i <;> simp [joinLU', splitLU']
      exact RingHom.congr_fun hc P
    have hexpand : ∀ Q : MvPolynomial (Fin 8) K, PolyMA Q →
        aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 3, X 4] : Fin 8 → MvPolynomial (Fin 5) K) Q = 0 →
        aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 3, X 4] : Fin 8 → MvPolynomial (Fin 5) K) (pderiv 0 Q + pderiv 3 Q) = 0 →
        aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 3, X 4] : Fin 8 → MvPolynomial (Fin 5) K) (pderiv 1 Q - pderiv 3 Q) = 0 →
        aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 3, X 4] : Fin 8 → MvPolynomial (Fin 5) K) (pderiv 2 Q + pderiv 3 Q) = 0 →
        ∃ (eU : Fin 3 → MvPolynomial (Fin 4) K) (fU : Fin 2 → MvPolynomial (Fin 4) K),
          Q = (∑ i : Fin 3, rename (![4, 5, 6, 7] : Fin 4 → Fin 8) (eU i) * Evec i (X 0) (X 1) (X 2) (X 3)) +
              ∑ a : Fin 2, rename (![4, 5, 6, 7] : Fin 4 → Fin 8) (fU a) * Fvec a (X 0) (X 1) (X 2) (X 3) := by
      intro Q hQMA hQv hQ03 hQ13 hQ23
      let A := MvPolynomial (Fin 4) K
      let ι5 : MvPolynomial (Fin 5) K →ₐ[K] MvPolynomial (Fin 1) A :=
        aeval ![X 0, C (X 0), C (X 1), C (X 2), C (X 3)]
      have hdiag_sp : ∀ F : MvPolynomial (Fin 8) K,
          aeval (![X 0, X 0, X 0, X 0] : Fin 4 → MvPolynomial (Fin 1) A) (splitLU' F) =
          ι5 (aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 3, X 4] : Fin 8 → MvPolynomial (Fin 5) K) F) := fun F => by
        have hc : ((aeval (![X 0, X 0, X 0, X 0] : Fin 4 → MvPolynomial (Fin 1) A)).restrictScalars K).comp splitLU' =
            ι5.comp (aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 3, X 4] : Fin 8 → MvPolynomial (Fin 5) K)) := by
          apply MvPolynomial.algHom_ext; intro j; fin_cases j <;> simp [splitLU', ι5, MvPolynomial.algebraMap_eq]
        exact AlgHom.congr_fun hc F
      have hpd_sp : ∀ (i : Fin 4) (F : MvPolynomial (Fin 8) K),
          pderiv i (splitLU' F) = splitLU' (pderiv (i.castAdd 4) F) := fun i F => by
        induction F using MvPolynomial.induction_on with
        | C r => simp [splitLU', MvPolynomial.algebraMap_eq]
        | add f g hf hg => simp only [map_add, hf, hg]
        | mul_X f j hf =>
          simp only [map_mul, pderiv_mul, hf]
          have hXj : pderiv i (splitLU' (X j)) = splitLU' (pderiv (i.castAdd 4) (X j)) := by
            fin_cases i <;> fin_cases j <;> simp [splitLU', pderiv_X]
          rw [hXj, map_add, map_mul, map_mul]
      have hsp_MA : ∀ i : Fin 4, (splitLU' Q).degreeOf i ≤ 1 := fun i => by
        have hgen : ∀ j : Fin 8, (splitLU' (X j)).degreeOf i ≤ if j = i.castAdd 4 then 1 else 0 := fun j => by
          fin_cases j <;> fin_cases i <;> simp [splitLU', degreeOf_C, degreeOf_X]
        rw [Q.as_sum, map_sum]
        refine le_trans (degreeOf_sum_le _ _ _) (Finset.sup_le fun d hd => ?_)
        rw [monomial_eq, map_mul, map_finsuppProd]
        have hC0 : (splitLU' (C (Q.coeff d))).degreeOf i = 0 := by simp [splitLU', MvPolynomial.algebraMap_eq]
        refine le_trans (degreeOf_mul_le _ _ _) ?_; rw [hC0, zero_add]
        refine le_trans (degreeOf_prod_le _ _ _) ?_
        refine le_trans (Finset.sum_le_sum (g := fun j => d j * if j = i.castAdd 4 then 1 else 0) fun j _ => by
          dsimp only; rw [map_pow]; exact le_trans (degreeOf_pow_le _ _ _) (Nat.mul_le_mul_left _ (hgen j))) ?_
        have hdi : d (i.castAdd 4) ≤ 1 := le_trans (le_degreeOf_of_mem_support (i.castAdd 4) hd) (hQMA _)
        refine le_trans (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _) ?_
        simpa using hdi
      obtain ⟨⟨eU, fU⟩, hQ_eq, _⟩ := existsUnique_J_basis_of_diag_alternating hsp_MA
        (by rw [hdiag_sp, hQv, map_zero])
        (by rw [hpd_sp 0, hpd_sp 3, ← map_add, hdiag_sp]; exact (congrArg ι5 hQ03).trans (map_zero _))
        (by rw [hpd_sp 1, hpd_sp 3, ← map_sub, hdiag_sp]; exact (congrArg ι5 hQ13).trans (map_zero _))
        (by rw [hpd_sp 2, hpd_sp 3, ← map_add, hdiag_sp]; exact (congrArg ι5 hQ23).trans (map_zero _))
      refine ⟨eU, fU, ?_⟩
      have hj := congrArg joinLU' hQ_eq
      rw [hjoin] at hj; rw [hj]
      simp only [joinLU', map_add, map_sum, map_mul, map_Evec, map_Fvec, eval₂Hom_C, eval₂Hom_X',
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Matrix.cons_val]
    obtain ⟨eU, fU, hT_L⟩ := hexpand T hMA_T hT_full hT03_full hT13_full hT23_full
    -- Also expand `swapLU T = rename revBlocks S` along `L` (`S`'s `L`-block reversed!)!
    have hST : swapLU T = rename revBlocks S := by
      have hc : (swapLU (K := K)).comp (rename revBlocks) = (rename revBlocks).comp (swapLU (K := K)) := by
        apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [swapLU, revBlocks]
      rw [show T = rename revBlocks (swapLU S) from rfl, ← AlgHom.comp_apply, hc]
      have hss : (swapLU (K := K)).comp (swapLU (K := K)) = AlgHom.id K (MvPolynomial (Fin 8) K) := by
        apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [swapLU]
      change rename revBlocks (((swapLU (K := K)).comp (swapLU (K := K))) S) = rename revBlocks S
      rw [hss, AlgHom.id_apply]
    have hMA_pdS : ∀ (i j : Fin 8), (pderiv i S).degreeOf j ≤ 1 := fun i j =>
      le_trans (degreeOf_pderiv_le i j S) (hMA j)
    have hS_full := hfull_diag S (hMA 5) (hMA 6) (hMA 7) hL.diag_val hL.diag_U_grad
    have hS03_full := hfull_diag (pderiv 0 S + pderiv 3 S)
      (le_trans (degreeOf_add_le _ _ _) (max_le (hMA_pdS 0 5) (hMA_pdS 3 5)))
      (le_trans (degreeOf_add_le _ _ _) (max_le (hMA_pdS 0 6) (hMA_pdS 3 6)))
      (le_trans (degreeOf_add_le _ _ _) (max_le (hMA_pdS 0 7) (hMA_pdS 3 7)))
      hL.diag_L03 hL.diag_L03_U
    have hS13_full := hfull_diag (pderiv 1 S - pderiv 3 S)
      (le_trans (degreeOf_sub_le _ _ _) (max_le (hMA_pdS 1 5) (hMA_pdS 3 5)))
      (le_trans (degreeOf_sub_le _ _ _) (max_le (hMA_pdS 1 6) (hMA_pdS 3 6)))
      (le_trans (degreeOf_sub_le _ _ _) (max_le (hMA_pdS 1 7) (hMA_pdS 3 7)))
      hL.diag_L13 hL.diag_L13_U
    have hS23_full := hfull_diag (pderiv 2 S + pderiv 3 S)
      (le_trans (degreeOf_add_le _ _ _) (max_le (hMA_pdS 2 5) (hMA_pdS 3 5)))
      (le_trans (degreeOf_add_le _ _ _) (max_le (hMA_pdS 2 6) (hMA_pdS 3 6)))
      (le_trans (degreeOf_add_le _ _ _) (max_le (hMA_pdS 2 7) (hMA_pdS 3 7)))
      hL.diag_L23 hL.diag_L23_U
    obtain ⟨eL, fL, hS_L⟩ := hexpand S hMA hS_full hS03_full hS13_full hS23_full
    have huniq_EF : ∀ (e1 : Fin 3 → MvPolynomial (Fin 4) K) (f1 : Fin 2 → MvPolynomial (Fin 4) K),
        ((∑ j : Fin 3, C (e1 j) * Evec j (X 0) (X 1) (X 2) (X 3)) +
          (∑ a : Fin 2, C (f1 a) * Fvec a (X 0) (X 1) (X 2) (X 3)) : MvPolynomial (Fin 4) (MvPolynomial (Fin 4) K)) = 0 →
        (∀ j, e1 j = 0) ∧ (∀ a, f1 a = 0) := by
      intro e1 f1 h0
      have hpair := (existsUnique_J_basis_of_diag_alternating (A := MvPolynomial (Fin 4) K) (Q := 0)
        (fun _ => by simp) (by simp) (by simp) (by simp) (by simp)).unique
        (y₁ := (e1, f1)) (y₂ := (0, 0)) (by simpa using h0.symm) (by simp)
      exact ⟨fun j => congrFun (congrArg Prod.fst hpair) j, fun a => congrFun (congrArg Prod.snd hpair) a⟩
    have hpd_ren4 : ∀ (k : Fin 4) (P : MvPolynomial (Fin 4) K),
        pderiv ⟨k.val + 4, by omega⟩ (rename (![4, 5, 6, 7] : Fin 4 → Fin 8) P) =
        rename (![4, 5, 6, 7] : Fin 4 → Fin 8) (pderiv k P) := fun k P => by
      have heq : ∀ r : Fin 4, (![4, 5, 6, 7] : Fin 4 → Fin 8) r = ⟨r.val + 4, by omega⟩ := fun r => by
        fin_cases r <;> rfl
      induction P using MvPolynomial.induction_on with
      | C r => simp [pderiv_C]
      | add f g hf hg => simp only [map_add, hf, hg]
      | mul_X f r hf =>
        simp only [map_mul, pderiv_mul, hf, rename_X, pderiv_X]
        by_cases hkr : k = r
        · subst hkr; simp [heq]
        · have hne : (⟨r.val + 4, by omega⟩ : Fin 8) ≠ ⟨k.val + 4, by omega⟩ := fun h => by
            apply hkr; ext; have := congrArg Fin.val h; dsimp at this; omega
          simp [heq, Pi.single_eq_of_ne (Ne.symm hkr), Pi.single_eq_of_ne hne]
    have hpd_EF4 : ∀ (k : Fin 4) (F : MvPolynomial (Fin 8) K), (∀ r ∈ F.vars, r.val < 4) →
        pderiv ⟨k.val + 4, by omega⟩ F = 0 := fun k F hF =>
      pderiv_eq_zero_of_notMem_vars fun hm => by have := hF _ hm; dsimp at this; omega
    have hvars_E4 : ∀ j : Fin 3, ∀ r ∈ (Evec j (X 0) (X 1) (X 2) (X 3) : MvPolynomial (Fin 8) K).vars, r.val < 4 := by
      intro j r hr
      have : (Evec j (X 0) (X 1) (X 2) (X 3) : MvPolynomial (Fin 8) K) =
          rename (![0, 1, 2, 3] : Fin 4 → Fin 8) (Evec j (X 0) (X 1) (X 2) (X 3)) := by simp [map_Evec]
      rw [this] at hr; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hr); fin_cases a <;> decide
    have hvars_F4 : ∀ a : Fin 2, ∀ r ∈ (Fvec a (X 0) (X 1) (X 2) (X 3) : MvPolynomial (Fin 8) K).vars, r.val < 4 := by
      intro a r hr
      have : (Fvec a (X 0) (X 1) (X 2) (X 3) : MvPolynomial (Fin 8) K) =
          rename (![0, 1, 2, 3] : Fin 4 → Fin 8) (Fvec a (X 0) (X 1) (X 2) (X 3)) := by simp [map_Fvec]
      rw [this] at hr; obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hr); fin_cases b <;> decide
    have hsp_ren4 : ∀ P : MvPolynomial (Fin 4) K, splitLU' (rename (![4, 5, 6, 7] : Fin 4 → Fin 8) P) = C P := fun P => by
      induction P using MvPolynomial.induction_on with
      | C r => simp [splitLU', MvPolynomial.algebraMap_eq]
      | add f g hf hg => simp only [map_add, hf, hg]
      | mul_X f r hf => simp only [map_mul, hf, rename_X]; fin_cases r <;> simp [splitLU']
    have hMA_eU_fU : (∀ i : Fin 3, ∀ k : Fin 4, (eU i).degreeOf k ≤ 1) ∧
        (∀ a : Fin 2, ∀ k : Fin 4, (fU a).degreeOf k ≤ 1) := by
      have hkk_both : ∀ k : Fin 4, (∀ j : Fin 3, pderiv k (pderiv k (eU j)) = 0) ∧
          (∀ b : Fin 2, pderiv k (pderiv k (fU b)) = 0) := fun k => by
        have hTkk : pderiv ⟨k.val + 4, by omega⟩ (pderiv ⟨k.val + 4, by omega⟩ T) = 0 :=
          pderiv_eq_zero_of_degreeOf_eq_zero (affine_decomp_var ⟨k.val + 4, by omega⟩ (hMA_T ⟨k.val + 4, by omega⟩)).2.1
        have h2 := congrArg splitLU' hTkk
        rw [hT_L] at h2
        simp only [map_add, map_sum, pderiv_mul, hpd_EF4 k _ (hvars_E4 _), hpd_EF4 k _ (hvars_F4 _),
          mul_zero, add_zero, hpd_ren4, map_zero] at h2
        simp only [map_mul, hsp_ren4, map_Evec, map_Fvec, splitLU', aeval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val] at h2
        exact huniq_EF _ _ h2
      have hdeg_le1 : ∀ (P : MvPolynomial (Fin 4) K) (k : Fin 4), pderiv k (pderiv k P) = 0 → P.degreeOf k ≤ 1 := by
        intro P k hkk0
        by_contra hgt
        have hpd1_0 : (pderiv k P).degreeOf k = 0 := degreeOf_eq_zero_of_pderiv_eq_zero hkk0
        have hne0 : P ≠ 0 := fun h => by rw [h, degreeOf_zero] at hgt; omega
        obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image P.support (fun m => m k)
          (Finset.nonempty_iff_ne_empty.mpr fun h => hne0 (support_eq_empty.mp h))
        have hmd : m k = P.degreeOf k :=
          le_antisymm (le_degreeOf_of_mem_support k hm) (by rw [degreeOf_eq_sup]; exact Finset.sup_le fun n hn => hmax n hn)
        have hcoeff : (pderiv k P).coeff (m - Finsupp.single k 1) ≠ 0 := by
          rw [coeff_pderiv]
          have hadd : m - Finsupp.single k 1 + Finsupp.single k 1 = m := by
            ext j; by_cases hj : j = k
            · subst hj; simp; omega
            · simp [hj, Finsupp.single_eq_of_ne (Ne.symm hj)]
          rw [hadd]
          have hcast : (((m - Finsupp.single k 1 : Fin 4 →₀ ℕ) k : ℕ) + 1 : K) ≠ 0 := by norm_cast
          exact mul_ne_zero (mem_support_iff.mp hm) hcast
        have hle := le_degreeOf_of_mem_support k (mem_support_iff.mpr hcoeff)
        rw [hpd1_0] at hle; simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same] at hle; omega
      exact ⟨fun i k => hdeg_le1 (eU i) k ((hkk_both k).1 i), fun a k => hdeg_le1 (fU a) k ((hkk_both k).2 a)⟩
    have hMA_eU := hMA_eU_fU.1
    have hMA_fU := hMA_eU_fU.2
    -- Similarly `fU a` is `PolyMA`, and both `eU i` and `fU a` lie in `J_U` because `swapLU T = rename revBlocks S`
    -- satisfies the `L`-diagonal alternating identities!
    -- Even better: directly substitute `hS_L` into `T = rename revBlocks (swapLU S)` and apply `existsUnique_J_basis_of_diag_alternating`!
    -- Wait: `T = rename revBlocks (swapLU S)` already gives `T` in terms of `eL, fL` (polynomials in `X 0..3`) times `Evec/Fvec (X 4..7)`!
    -- And `hT_L` gives `T` in terms of `eU, fU` (polynomials in `X 4..7`) times `Evec/Fvec (X 0..3)`!
    -- Apply `eval` at `U = (t, t, t, t)` (and its `∂₀+∂₃, ∂₁-∂₃, ∂₂+∂₃`) to `hT_L = hT_U`!
    -- Since `Evec/Fvec (t, t, t, t) = 0` and `(∂₀+∂₃, ∂₁-∂₃, ∂₂+∂₃) (Evec/Fvec)(t,t,t,t) = 0`,
    -- uniqueness of `J_L` expansion immediately proves `eU i` and `fU a` satisfy ALL 4 diagonal conditions of
    -- `existsUnique_J_basis_of_diag_alternating` over `K`!!
    have hrev_E47 : ∀ j : Fin 3,
        (Evec j (X 7) (X 6) (X 5) (X 4) : MvPolynomial (Fin 8) K) = -Evec j (X 4) (X 5) (X 6) (X 7) := fun j => by
      fin_cases j <;> simp [Evec, E0, E1, E2] <;> ring
    have hrev_F47 : ∀ a : Fin 2,
        (Fvec a (X 7) (X 6) (X 5) (X 4) : MvPolynomial (Fin 8) K) = Fvec a (X 4) (X 5) (X 6) (X 7) := fun a => by
      fin_cases a <;> simp [Fvec, F0, F1] <;> ring
    have hT_U : T =
        (∑ j : Fin 3, rename (![3, 2, 1, 0] : Fin 4 → Fin 8) (-eL j) * Evec j (X 4) (X 5) (X 6) (X 7)) +
        ∑ b : Fin 2, rename (![3, 2, 1, 0] : Fin 4 → Fin 8) (fL b) * Fvec b (X 4) (X 5) (X 6) (X 7) := by
      have h1 := congrArg (fun P => rename revBlocks (swapLU P)) hS_L
      change T = _ at h1
      rw [h1]
      simp only [map_add, map_sum, map_mul, map_Evec, map_Fvec, swapLU, rename_rename, rename_X,
        revBlocks, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hrev_E47, hrev_F47]
      have hcomp4 : ((![3, 2, 1, 0, 7, 6, 5, 4] : Fin 8 → Fin 8) ∘
          (![4, 5, 6, 7, 0, 1, 2, 3] : Fin 8 → Fin 8) ∘ (![4, 5, 6, 7] : Fin 4 → Fin 8)) =
          (![3, 2, 1, 0] : Fin 4 → Fin 8) := by funext r; fin_cases r <;> rfl
      simp only [Function.comp_assoc, hcomp4, map_neg, mul_neg, neg_mul]
    -- Use `hT_U` to show `eU i` and `fU a` satisfy `existsUnique_J_basis_of_diag_alternating` over `K`!
    -- Check the 4 diagonal conditions on `eU i` and `fU a` via `evalU` (`X 4..7 ↦ X 0` in `MvPolynomial (Fin 1) K`)!
    have hU_diag_zero : ∀ (evU : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 1) K),
        (∀ j : Fin 3, evU (Evec j (X 0) (X 1) (X 2) (X 3)) = 0) →
        (∀ b : Fin 2, evU (Fvec b (X 0) (X 1) (X 2) (X 3)) = 0) →
        (∀ i : Fin 3, evU (eU i) = 0) ∧ (∀ a : Fin 2, evU (fU a) = 0) := by
      intro evU hE0 hF0
      let liftEv : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 4) (MvPolynomial (Fin 1) K) :=
        aeval ![X 0, X 1, X 2, X 3, C (evU (X 0)), C (evU (X 1)), C (evU (X 2)), C (evU (X 3))]
      have hlift_U : ∀ P : MvPolynomial (Fin 4) K,
          liftEv (rename (![4, 5, 6, 7] : Fin 4 → Fin 8) P) = C (evU P) := fun P => by
        induction P using MvPolynomial.induction_on with
        | C r => simp [liftEv, MvPolynomial.algebraMap_eq]
        | add f g hf hg => simp only [map_add, hf, hg]
        | mul_X f r hf => simp only [map_mul, hf, rename_X]; fin_cases r <;> simp [liftEv]
      have hlift_T0 : liftEv T = 0 := by
        rw [hT_U, map_add, map_sum, map_sum]
        have hE' : ∀ j : Fin 3, liftEv (Evec j (X 4) (X 5) (X 6) (X 7)) = 0 := fun j => by
          have : (Evec j (X 4) (X 5) (X 6) (X 7) : MvPolynomial (Fin 8) K) =
              rename (![4, 5, 6, 7] : Fin 4 → Fin 8) (Evec j (X 0) (X 1) (X 2) (X 3)) := by simp [map_Evec]
          rw [this, hlift_U, hE0 j, map_zero]
        have hF' : ∀ b : Fin 2, liftEv (Fvec b (X 4) (X 5) (X 6) (X 7)) = 0 := fun b => by
          have : (Fvec b (X 4) (X 5) (X 6) (X 7) : MvPolynomial (Fin 8) K) =
              rename (![4, 5, 6, 7] : Fin 4 → Fin 8) (Fvec b (X 0) (X 1) (X 2) (X 3)) := by simp [map_Fvec]
          rw [this, hlift_U, hF0 b, map_zero]
        simp [hE', hF']
      rw [hT_L, map_add, map_sum, map_sum] at hlift_T0
      simp only [map_mul, hlift_U, map_Evec, map_Fvec, liftEv, aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] at hlift_T0
      have hpair := (existsUnique_J_basis_of_diag_alternating (A := MvPolynomial (Fin 1) K) (Q := 0)
        (fun _ => by simp) (by simp) (by simp) (by simp) (by simp)).unique
        (y₁ := (fun i => evU (eU i), fun a => evU (fU a))) (y₂ := (0, 0))
        (by simpa using hlift_T0.symm) (by simp)
      exact ⟨fun i => congrFun (congrArg Prod.fst hpair) i, fun a => congrFun (congrArg Prod.snd hpair) a⟩
    -- Same for `pderiv` combinations on `eU i, fU a`!
    have hU_pd_zero : ∀ (D : MvPolynomial (Fin 4) K →ₗ[K] MvPolynomial (Fin 4) K)
        (D8 : MvPolynomial (Fin 8) K →ₗ[K] MvPolynomial (Fin 8) K),
        (∀ P : MvPolynomial (Fin 4) K, D8 (rename (![4, 5, 6, 7] : Fin 4 → Fin 8) P) =
          rename (![4, 5, 6, 7] : Fin 4 → Fin 8) (D P)) →
        (∀ (F G : MvPolynomial (Fin 8) K), (∀ r ∈ F.vars, r.val < 4) → D8 (G * F) = D8 G * F) →
        (∀ (F G : MvPolynomial (Fin 8) K), (∀ r ∈ F.vars, r.val < 4) → D8 (F * G) = F * D8 G) →
        (∀ j : Fin 3, aeval (![X 0, X 0, X 0, X 0] : Fin 4 → MvPolynomial (Fin 1) K) (D (Evec j (X 0) (X 1) (X 2) (X 3))) = 0) →
        (∀ b : Fin 2, aeval (![X 0, X 0, X 0, X 0] : Fin 4 → MvPolynomial (Fin 1) K) (D (Fvec b (X 0) (X 1) (X 2) (X 3))) = 0) →
        (∀ i : Fin 3, aeval (![X 0, X 0, X 0, X 0] : Fin 4 → MvPolynomial (Fin 1) K) (D (eU i)) = 0) ∧
        (∀ a : Fin 2, aeval (![X 0, X 0, X 0, X 0] : Fin 4 → MvPolynomial (Fin 1) K) (D (fU a)) = 0) := by
      intro D D8 hD_ren hD_r hD_l hDE hDF
      let evDiag : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 1) K := aeval ![X 0, X 0, X 0, X 0]
      let liftEv : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 4) (MvPolynomial (Fin 1) K) :=
        aeval ![X 0, X 1, X 2, X 3, C (X 0), C (X 0), C (X 0), C (X 0)]
      have hlift_U : ∀ P : MvPolynomial (Fin 4) K,
          liftEv (rename (![4, 5, 6, 7] : Fin 4 → Fin 8) P) = C (evDiag P) := fun P => by
        induction P using MvPolynomial.induction_on with
        | C r => simp [liftEv, evDiag, MvPolynomial.algebraMap_eq]
        | add f g hf hg => simp only [map_add, hf, hg]
        | mul_X f r hf => simp only [map_mul, hf, rename_X]; fin_cases r <;> simp [liftEv, evDiag]
      have hvars_L4 : ∀ P : MvPolynomial (Fin 4) K, ∀ r ∈ (rename (![3, 2, 1, 0] : Fin 4 → Fin 8) P).vars, r.val < 4 := by
        intro P r hr; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hr); fin_cases a <;> decide
      have hDT0 : liftEv (D8 T) = 0 := by
        have h1 : ∀ j : Fin 3, liftEv (D8 (rename (![3, 2, 1, 0] : Fin 4 → Fin 8) (-eL j) * Evec j (X 4) (X 5) (X 6) (X 7))) = 0 := fun j => by
          rw [hD_l _ _ (hvars_L4 _)]
          have hE' : (Evec j (X 4) (X 5) (X 6) (X 7) : MvPolynomial (Fin 8) K) =
              rename (![4, 5, 6, 7] : Fin 4 → Fin 8) (Evec j (X 0) (X 1) (X 2) (X 3)) := by simp [map_Evec]
          rw [hE', hD_ren, map_mul, hlift_U, hDE j, map_zero, mul_zero]
        have h2 : ∀ b : Fin 2, liftEv (D8 (rename (![3, 2, 1, 0] : Fin 4 → Fin 8) (fL b) * Fvec b (X 4) (X 5) (X 6) (X 7))) = 0 := fun b => by
          rw [hD_l _ _ (hvars_L4 _)]
          have hF' : (Fvec b (X 4) (X 5) (X 6) (X 7) : MvPolynomial (Fin 8) K) =
              rename (![4, 5, 6, 7] : Fin 4 → Fin 8) (Fvec b (X 0) (X 1) (X 2) (X 3)) := by simp [map_Fvec]
          rw [hF', hD_ren, map_mul, hlift_U, hDF b, map_zero, mul_zero]
        rw [hT_U]
        simp only [map_add, map_sum, h1, h2, Finset.sum_const_zero, add_zero]
      rw [hT_L, map_add, map_sum, map_sum] at hDT0
      have h1 : ∀ i : Fin 3, D8 (rename (![4, 5, 6, 7] : Fin 4 → Fin 8) (eU i) * Evec i (X 0) (X 1) (X 2) (X 3)) =
          rename (![4, 5, 6, 7] : Fin 4 → Fin 8) (D (eU i)) * Evec i (X 0) (X 1) (X 2) (X 3) := fun i => by
        rw [hD_r _ _ (hvars_E4 i), hD_ren]
      have h2 : ∀ a : Fin 2, D8 (rename (![4, 5, 6, 7] : Fin 4 → Fin 8) (fU a) * Fvec a (X 0) (X 1) (X 2) (X 3)) =
          rename (![4, 5, 6, 7] : Fin 4 → Fin 8) (D (fU a)) * Fvec a (X 0) (X 1) (X 2) (X 3) := fun a => by
        rw [hD_r _ _ (hvars_F4 a), hD_ren]
      simp_rw [h1, h2] at hDT0
      simp only [map_add, map_sum, map_mul, hlift_U, map_Evec, map_Fvec, liftEv, aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hDT0
      have hpair := (existsUnique_J_basis_of_diag_alternating (A := MvPolynomial (Fin 1) K) (Q := 0)
        (fun _ => by simp) (by simp) (by simp) (by simp) (by simp)).unique
        (y₁ := (fun i => evDiag (D (eU i)), fun a => evDiag (D (fU a)))) (y₂ := (0, 0))
        (by simpa using hDT0.symm) (by simp)
      exact ⟨fun i => congrFun (congrArg Prod.fst hpair) i, fun a => congrFun (congrArg Prod.snd hpair) a⟩
    -- Apply `hU_diag_zero` and `hU_pd_zero` to expand every `eU i` and `fU a` in `J_U`!
    have hD_helper : ∀ (r s : Fin 4) (sg : K),
        let D : MvPolynomial (Fin 4) K →ₗ[K] MvPolynomial (Fin 4) K :=
          (pderiv r).toLinearMap + sg • (pderiv s).toLinearMap
        let D8 : MvPolynomial (Fin 8) K →ₗ[K] MvPolynomial (Fin 8) K :=
          (pderiv ⟨r.val + 4, by omega⟩).toLinearMap + sg • (pderiv ⟨s.val + 4, by omega⟩).toLinearMap
        (∀ P : MvPolynomial (Fin 4) K, D8 (rename (![4, 5, 6, 7] : Fin 4 → Fin 8) P) =
          rename (![4, 5, 6, 7] : Fin 4 → Fin 8) (D P)) ∧
        (∀ (F G : MvPolynomial (Fin 8) K), (∀ k ∈ F.vars, k.val < 4) → D8 (G * F) = D8 G * F) ∧
        (∀ (F G : MvPolynomial (Fin 8) K), (∀ k ∈ F.vars, k.val < 4) → D8 (F * G) = F * D8 G) := by
      intro r s sg D D8
      refine ⟨fun P => by simp [D, D8, hpd_ren4], ?_, ?_⟩
      · intro F G hF
        simp [D8, pderiv_mul, hpd_EF4 _ F hF, Algebra.smul_def]; ring
      · intro F G hF
        simp [D8, pderiv_mul, hpd_EF4 _ F hF, Algebra.smul_def]; ring
    have hv0 := hU_diag_zero (aeval ![X 0, X 0, X 0, X 0])
      (fun j => by fin_cases j <;> simp [Evec, E0, E1, E2] <;> ring)
      (fun b => by fin_cases b <;> simp [Fvec, F0, F1])
    have hv03 := hU_pd_zero ((pderiv 0).toLinearMap + (1 : K) • (pderiv 3).toLinearMap)
      ((pderiv 4).toLinearMap + (1 : K) • (pderiv 7).toLinearMap)
      (hD_helper 0 3 1).1 (hD_helper 0 3 1).2.1 (hD_helper 0 3 1).2.2
      (fun j => by fin_cases j <;> simp [Evec, E0, E1, E2, pderiv_mul, pderiv_X] <;> ring)
      (fun b => by fin_cases b <;> simp [Fvec, F0, F1, pderiv_mul, pderiv_X] <;> ring)
    have hv13 := hU_pd_zero ((pderiv 1).toLinearMap + (-1 : K) • (pderiv 3).toLinearMap)
      ((pderiv 5).toLinearMap + (-1 : K) • (pderiv 7).toLinearMap)
      (hD_helper 1 3 (-1)).1 (hD_helper 1 3 (-1)).2.1 (hD_helper 1 3 (-1)).2.2
      (fun j => by fin_cases j <;> simp [Evec, E0, E1, E2, pderiv_mul, pderiv_X] <;> ring)
      (fun b => by fin_cases b <;> simp [Fvec, F0, F1, pderiv_mul, pderiv_X] <;> ring)
    have hv23 := hU_pd_zero ((pderiv 2).toLinearMap + (1 : K) • (pderiv 3).toLinearMap)
      ((pderiv 6).toLinearMap + (1 : K) • (pderiv 7).toLinearMap)
      (hD_helper 2 3 1).1 (hD_helper 2 3 1).2.1 (hD_helper 2 3 1).2.2
      (fun j => by fin_cases j <;> simp [Evec, E0, E1, E2, pderiv_mul, pderiv_X] <;> ring)
      (fun b => by fin_cases b <;> simp [Fvec, F0, F1, pderiv_mul, pderiv_X] <;> ring)
    have heU_J : ∀ i : Fin 3, ∃ (m : Fin 3 → K) (p : Fin 2 → K),
        eU i = (∑ j : Fin 3, C (m j) * Evec j (X 0) (X 1) (X 2) (X 3)) +
               ∑ b : Fin 2, C (p b) * Fvec b (X 0) (X 1) (X 2) (X 3) := fun i => by
      obtain ⟨⟨m, p⟩, hmp, _⟩ := existsUnique_J_basis_of_diag_alternating (A := K) (hMA_eU i)
        (hv0.1 i) (by simpa using hv03.1 i) (by simpa [sub_eq_add_neg] using hv13.1 i) (by simpa using hv23.1 i)
      exact ⟨m, p, hmp⟩
    have hfU_J : ∀ a : Fin 2, ∃ (p : Fin 3 → K) (n : Fin 2 → K),
        fU a = (∑ j : Fin 3, C (p j) * Evec j (X 0) (X 1) (X 2) (X 3)) +
               ∑ b : Fin 2, C (n b) * Fvec b (X 0) (X 1) (X 2) (X 3) := fun a => by
      obtain ⟨⟨p, n⟩, hpn, _⟩ := existsUnique_J_basis_of_diag_alternating (A := K) (hMA_fU a)
        (hv0.2 a) (by simpa using hv03.2 a) (by simpa [sub_eq_add_neg] using hv13.2 a) (by simpa using hv23.2 a)
      exact ⟨p, n, hpn⟩
    choose M P_EF hM_eq using heU_J
    choose P_FE N hN_eq using hfU_J
    refine ⟨M, P_EF, P_FE, N, ?_⟩
    rw [hT_L]
    simp_rw [hM_eq, hN_eq, map_add, map_sum, map_mul, rename_C, map_Evec, map_Fvec, rename_X,
      add_mul, Finset.sum_mul, Finset.sum_add_distrib]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_assoc, mul_left_comm, mul_comm]
    ring
  obtain ⟨M, P_EF, P_FE, N, hT_block⟩ := hT_E_F
  -- `hRevU.mixed_03` and `hRevU.mixed_23` kill `P_FE` in `T`!
  have hPFE0 : ∀ a : Fin 2, ∀ j : Fin 3, P_FE a j = 0 := by
    let evDiag : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 3) K :=
      aeval ![X 0, X 0, X 0, X 0, X 1, X 2, X 2, X 2]
    have hpd_U : ∀ (k : Fin 8), k.val < 4 → ∀ (G : MvPolynomial (Fin 8) K),
        (∀ i ∈ G.vars, 4 ≤ i.val) → pderiv k G = 0 := fun k hk G hG =>
      pderiv_eq_zero_of_notMem_vars fun hm => by have := hG k hm; omega
    have hvars_EU : ∀ j : Fin 3, ∀ i ∈ (Evec j (X 4) (X 5) (X 6) (X 7) : MvPolynomial (Fin 8) K).vars, 4 ≤ i.val := by
      intro j i hi
      have : (Evec j (X 4) (X 5) (X 6) (X 7) : MvPolynomial (Fin 8) K) =
          rename (![4, 5, 6, 7] : Fin 4 → Fin 8) (Evec j (X 0) (X 1) (X 2) (X 3)) := by simp [map_Evec]
      rw [this] at hi; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hi); fin_cases a <;> decide
    have hvars_FU : ∀ b : Fin 2, ∀ i ∈ (Fvec b (X 4) (X 5) (X 6) (X 7) : MvPolynomial (Fin 8) K).vars, 4 ≤ i.val := by
      intro b i hi
      have : (Fvec b (X 4) (X 5) (X 6) (X 7) : MvPolynomial (Fin 8) K) =
          rename (![4, 5, 6, 7] : Fin 4 → Fin 8) (Fvec b (X 0) (X 1) (X 2) (X 3)) := by simp [map_Fvec]
      rw [this] at hi; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hi); fin_cases a <;> decide
    have h03 := hRevU.mixed_03
    have h23 := hRevU.mixed_23
    rw [hT_block] at h03 h23
    have hpd03 : ∀ (L G : MvPolynomial (Fin 8) K), (∀ i ∈ G.vars, 4 ≤ i.val) →
        pderiv 0 (pderiv 3 (L * G)) = pderiv 0 (pderiv 3 L) * G := fun L G hG => by
      rw [pderiv_mul, hpd_U 3 (by decide) G hG, mul_zero, add_zero,
        pderiv_mul, hpd_U 0 (by decide) G hG, mul_zero, add_zero]
    have hpd23 : ∀ (L G : MvPolynomial (Fin 8) K), (∀ i ∈ G.vars, 4 ≤ i.val) →
        pderiv 2 (pderiv 3 (L * G)) = pderiv 2 (pderiv 3 L) * G := fun L G hG => by
      rw [pderiv_mul, hpd_U 3 (by decide) G hG, mul_zero, add_zero,
        pderiv_mul, hpd_U 2 (by decide) G hG, mul_zero, add_zero]
    have hE_03 : ∀ i : Fin 3, evDiag (pderiv 0 (pderiv 3 (Evec i (X 0) (X 1) (X 2) (X 3)))) = 0 := fun i => by
      fin_cases i <;> simp [evDiag, Evec, E0, E1, E2, pderiv_mul, pderiv_X] <;> ring
    have hE_23 : ∀ i : Fin 3, evDiag (pderiv 2 (pderiv 3 (Evec i (X 0) (X 1) (X 2) (X 3)))) = 0 := fun i => by
      fin_cases i <;> simp [evDiag, Evec, E0, E1, E2, pderiv_mul, pderiv_X] <;> ring
    have hF_U0 : ∀ b : Fin 2, evDiag (Fvec b (X 4) (X 5) (X 6) (X 7)) = 0 := fun b => by
      fin_cases b <;> simp [evDiag, Fvec, F0, F1]
    have hE_U : ∀ j : Fin 3, evDiag (Evec j (X 4) (X 5) (X 6) (X 7)) = (X 1 - X 2) * (X 2) ^ j.val := fun j => by
      fin_cases j <;> simp [evDiag, Evec, E0, E1, E2] <;> ring
    -- Direct computation of `h03` and `h23`!
    have hF0_03 : evDiag (pderiv 0 (pderiv 3 (Fvec 0 (X 0) (X 1) (X 2) (X 3)))) = -1 := by
      simp [evDiag, Fvec, F0, pderiv_mul, pderiv_X]
    have hF1_03 : evDiag (pderiv 0 (pderiv 3 (Fvec 1 (X 0) (X 1) (X 2) (X 3)))) = 0 := by
      simp [evDiag, Fvec, F1, pderiv_mul, pderiv_X]
    have hF0_23 : evDiag (pderiv 2 (pderiv 3 (Fvec 0 (X 0) (X 1) (X 2) (X 3)))) = 0 := by
      simp [evDiag, Fvec, F0, pderiv_mul, pderiv_X]
    have hF1_23 : evDiag (pderiv 2 (pderiv 3 (Fvec 1 (X 0) (X 1) (X 2) (X 3)))) = 1 := by
      simp [evDiag, Fvec, F1, pderiv_mul, pderiv_X]
    have hpd_C_mul : ∀ (r : Fin 8) (c : K) (P : MvPolynomial (Fin 8) K),
        pderiv r (C c * P) = C c * pderiv r P := fun r c P => by
      rw [pderiv_mul, pderiv_C, zero_mul, zero_add]
    have hev_C : ∀ c : K, evDiag (C c) = C c := fun c => by simp [evDiag, MvPolynomial.algebraMap_eq]
    change evDiag _ = 0 at h03 h23
    simp only [map_add, map_sum, hpd_C_mul] at h03 h23
    simp_rw [hpd03 _ _ (hvars_EU _), hpd03 _ _ (hvars_FU _)] at h03
    simp_rw [hpd23 _ _ (hvars_EU _), hpd23 _ _ (hvars_FU _)] at h23
    simp only [map_add, map_sum, map_mul, hev_C, hE_03, hE_23, hF_U0, hE_U,
      Fin.val_zero, Fin.val_one, Fin.val_two,
      zero_mul, mul_zero, Finset.sum_const_zero, zero_add, add_zero, Fin.sum_univ_two, Fin.sum_univ_three,
      hF0_03, hF1_03, hF0_23, hF1_23, MvPolynomial.algebraMap_eq] at h03 h23
    have hkill : ∀ c0 c1 c2 : K,
        (X 1 - X 2 : MvPolynomial (Fin 3) K) * (C c0 + C c1 * X 2 + C c2 * (X 2) ^ 2) = 0 →
        c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := fun c0 c1 c2 h => by
      have hne : (X 1 - X 2 : MvPolynomial (Fin 3) K) ≠ 0 := fun h0 => by
        have := congrArg (MvPolynomial.eval ![0, 1, 0]) h0; simp at this
      have hq := (mul_eq_zero.mp h).resolve_left hne
      have hv0 := congrArg (MvPolynomial.eval ![0, 0, 0]) hq
      have hv1 := congrArg (MvPolynomial.eval ![0, 0, 1]) hq
      have hv2 := congrArg (MvPolynomial.eval ![0, 0, 2]) hq
      simp only [map_add, map_mul, map_pow, eval_C, eval_X, map_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hv0 hv1 hv2
      have hc0 : c0 = 0 := by linear_combination hv0
      have hc2 : c2 = 0 := by
        have : 2 * c2 = 0 := by linear_combination hv2 - 2 * hv1 + hv0
        exact (mul_eq_zero.mp this).resolve_left two_ne_zero
      have hc1 : c1 = 0 := by linear_combination hv1 - hc0 - hc2
      exact ⟨hc0, hc1, hc2⟩
    have h0' := hkill (P_FE 0 0) (P_FE 0 1) (P_FE 0 2) (by linear_combination -h03)
    have h1' := hkill (P_FE 1 0) (P_FE 1 1) (P_FE 1 2) (by linear_combination h23)
    intro a j; fin_cases a <;> fin_cases j <;> simp [h0'.1, h0'.2.1, h0'.2.2, h1'.1, h1'.2.1, h1'.2.2]
  -- Now `swapLU S = rename revBlocks T` ALSO has `P_FE = 0`, so its `mixed_03` and `mixed_23` vanish identically!
  have hS_block : swapLU S =
      (∑ i : Fin 3, ∑ j : Fin 3, C (M i j) * (Evec i (X 0) (X 1) (X 2) (X 3) * Evec j (X 4) (X 5) (X 6) (X 7))) +
      (∑ i : Fin 3, ∑ b : Fin 2, C (-P_EF i b) * (Evec i (X 0) (X 1) (X 2) (X 3) * Fvec b (X 4) (X 5) (X 6) (X 7))) +
      (∑ a : Fin 2, ∑ b : Fin 2, C (N a b) * (Fvec a (X 0) (X 1) (X 2) (X 3) * Fvec b (X 4) (X 5) (X 6) (X 7))) := by
    have hrev_E03 : ∀ j : Fin 3,
        (Evec j (X 3) (X 2) (X 1) (X 0) : MvPolynomial (Fin 8) K) = -Evec j (X 0) (X 1) (X 2) (X 3) := fun j => by
      fin_cases j <;> simp [Evec, E0, E1, E2] <;> ring
    have hrev_F03 : ∀ a : Fin 2,
        (Fvec a (X 3) (X 2) (X 1) (X 0) : MvPolynomial (Fin 8) K) = Fvec a (X 0) (X 1) (X 2) (X 3) := fun a => by
      fin_cases a <;> simp [Fvec, F0, F1] <;> ring
    have hrev_E47 : ∀ j : Fin 3,
        (Evec j (X 7) (X 6) (X 5) (X 4) : MvPolynomial (Fin 8) K) = -Evec j (X 4) (X 5) (X 6) (X 7) := fun j => by
      fin_cases j <;> simp [Evec, E0, E1, E2] <;> ring
    have hrev_F47 : ∀ a : Fin 2,
        (Fvec a (X 7) (X 6) (X 5) (X 4) : MvPolynomial (Fin 8) K) = Fvec a (X 4) (X 5) (X 6) (X 7) := fun a => by
      fin_cases a <;> simp [Fvec, F0, F1] <;> ring
    rw [hS_eq, hT_block]
    simp only [hPFE0, map_zero, zero_mul, Finset.sum_const_zero, add_zero, map_add, map_sum, map_mul,
      rename_C, map_Evec, map_Fvec, rename_X, revBlocks, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hrev_E03, hrev_F03, hrev_E47, hrev_F47, neg_mul, mul_neg, neg_neg, map_neg]
  have hmixed_zero : ∀ k : Fin 8, k = 0 ∨ k = 2 →
      aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 2, X 2] : Fin 8 → MvPolynomial (Fin 3) K)
        (pderiv k (pderiv 3 (swapLU S))) = 0 := by
    intro k hk
    let evDiag : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 3) K :=
      aeval ![X 0, X 0, X 0, X 0, X 1, X 2, X 2, X 2]
    have hpd_U : ∀ (r : Fin 8), r.val < 4 → ∀ (G : MvPolynomial (Fin 8) K),
        (∀ i ∈ G.vars, 4 ≤ i.val) → pderiv r G = 0 := fun r hr G hG =>
      pderiv_eq_zero_of_notMem_vars fun hm => by have := hG r hm; omega
    have hvars_EU : ∀ j : Fin 3, ∀ i ∈ (Evec j (X 4) (X 5) (X 6) (X 7) : MvPolynomial (Fin 8) K).vars, 4 ≤ i.val := by
      intro j i hi
      have : (Evec j (X 4) (X 5) (X 6) (X 7) : MvPolynomial (Fin 8) K) =
          rename (![4, 5, 6, 7] : Fin 4 → Fin 8) (Evec j (X 0) (X 1) (X 2) (X 3)) := by simp [map_Evec]
      rw [this] at hi; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hi); fin_cases a <;> decide
    have hvars_FU : ∀ b : Fin 2, ∀ i ∈ (Fvec b (X 4) (X 5) (X 6) (X 7) : MvPolynomial (Fin 8) K).vars, 4 ≤ i.val := by
      intro b i hi
      have : (Fvec b (X 4) (X 5) (X 6) (X 7) : MvPolynomial (Fin 8) K) =
          rename (![4, 5, 6, 7] : Fin 4 → Fin 8) (Fvec b (X 0) (X 1) (X 2) (X 3)) := by simp [map_Fvec]
      rw [this] at hi; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hi); fin_cases a <;> decide
    have hpd_k3 : ∀ (L G : MvPolynomial (Fin 8) K), (∀ i ∈ G.vars, 4 ≤ i.val) →
        pderiv k (pderiv 3 (L * G)) = pderiv k (pderiv 3 L) * G := fun L G hG => by
      have hk4 : k.val < 4 := by rcases hk with rfl | rfl <;> decide
      rw [pderiv_mul, hpd_U 3 (by decide) G hG, mul_zero, add_zero,
        pderiv_mul, hpd_U k hk4 G hG, mul_zero, add_zero]
    have hE_k3 : ∀ i : Fin 3, evDiag (pderiv k (pderiv 3 (Evec i (X 0) (X 1) (X 2) (X 3)))) = 0 := fun i => by
      rcases hk with rfl | rfl <;> fin_cases i <;> simp [evDiag, Evec, E0, E1, E2, pderiv_mul, pderiv_X] <;> ring
    have hF_U0 : ∀ b : Fin 2, evDiag (Fvec b (X 4) (X 5) (X 6) (X 7)) = 0 := fun b => by
      fin_cases b <;> simp [evDiag, Fvec, F0, F1]
    have hpd_C_mul : ∀ (r : Fin 8) (c : K) (P : MvPolynomial (Fin 8) K),
        pderiv r (C c * P) = C c * pderiv r P := fun r c P => by
      rw [pderiv_mul, pderiv_C, zero_mul, zero_add]
    rw [hS_block]
    change evDiag _ = 0
    simp only [map_add, map_sum, hpd_C_mul]
    simp_rw [hpd_k3 _ _ (hvars_EU _), hpd_k3 _ _ (hvars_FU _)]
    simp [map_add, map_sum, map_mul, hE_k3, hF_U0]
  exact ⟨hdiag_val, hdiag_U_grad,
    by rw [h03_eq]; exact h03_vg.1,
    by rw [h13_eq]; exact h20_vg.1,
    by rw [h23_eq]; exact h10_vg.1,
    fun j => by rw [h03_eq]; exact h03_vg.2 j,
    fun j => by rw [h13_eq]; exact h20_vg.2 j,
    fun j => by rw [h23_eq]; exact h10_vg.2 j,
    hmixed_zero 0 (Or.inl rfl),
    hmixed_zero 2 (Or.inr rfl)⟩

/-- **Exact remaining finite hypothesis (paper §21.1 / Theorem 99.5)**:
for an affine-binary D1 `GoodRule` with nonregular level data in both orientations, the level-two
gradient entries vanish (`G 3 = G 4 = G 5 = 0`). -/
def D1BinaryLevel2VanishHyp (K : Type*) [Field K] : Prop :=
  ∀ (R : MvPolynomial (Fin 8) K) (κ c : K) (_hκ : κ ≠ 0),
    GoodRule R → SplitLevel R → levelPoly R ≠ 0 →
    ¬ LevelDatumReg R → ¬ LevelDatumReg (revPoly R) →
    (X 3 - C κ * X 1 - C c) ∣ levelPoly R →
    (X 2 - C κ * X 0 - C c) ∣ levelPoly R →
    let L := LevelField K
    let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
    let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
    let y : L := algebraMap K L κ * p + algebraMap K L c
    let a : L := aeval (lowerLevel7 x p q) (pivot7Free R)
    let G : Fin 6 → L := fun k =>
      -(aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
        y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R))) / a
    G 3 = 0 ∧ G 4 = 0 ∧ G 5 = 0

/-- **Discharge of `D1BinaryAffineToAlternatingJet K` from `D1BinaryLevel2VanishHyp K`**:
combines `alternatingBlockJet_alignEquiv_of_level2_vanish` for `R` and `revPoly R` with
`alternatingD1AlignedJet_of_blockJet_and_revBlockJet`! -/
theorem d1BinaryAffineToAlternatingJet_of_level2_vanish [CharZero K]
    (hL2Hyp : D1BinaryLevel2VanishHyp K) :
    D1BinaryAffineToAlternatingJet K := by
  intro R κ c hκ hGood hsp hL hnR hnRev hdvdR hdvdL
  dsimp only [D1BinaryLevel2VanishHyp] at hL2Hyp
  have hL2_R := hL2Hyp R κ c hκ hGood hsp hL hnR hnRev hdvdR hdvdL
  have hBlockL : AlternatingBlockJet (alignEquiv hκ c R) :=
    alternatingBlockJet_alignEquiv_of_level2_vanish hGood hκ hL hdvdR hdvdL hL2_R
  -- Transport all affine-binary hypotheses to `revPoly R` with `(κ', c') = (κ⁻¹, -c / κ)`!
  have hκ' : κ⁻¹ ≠ 0 := inv_ne_zero hκ
  have hGoodRev : GoodRule (revPoly R) :=
    ⟨polyMA_revPoly hGood.1, irreducible_revPoly hGood.2.1, vars_revPoly_eq_univ hGood.2.2.1,
      (genericAgree_revPoly_iff hGood.2.1 hGood.1 hGood.2.2.1).mpr hGood.2.2.2⟩
  have hspRev : SplitLevel (revPoly R) := (splitLevel_revPoly_iff R).mpr hsp
  have hLRev : levelPoly (revPoly R) ≠ 0 := by
    rw [levelPoly_revPoly]
    intro h0; exact hL (rename_injective Fin.rev Fin.rev_injective (by simpa using h0))
  have hnRevRev : ¬ LevelDatumReg (revPoly (revPoly R)) := by rwa [revPoly_revPoly]
  have hdvdR_rev : (X 3 - C κ⁻¹ * X 1 - C (-c / κ)) ∣ levelPoly (revPoly R) := by
    rw [levelPoly_revPoly]
    obtain ⟨q, hq⟩ := hdvdL
    refine ⟨C (-κ) * rename Fin.rev q, ?_⟩
    have h1 := congrArg (rename (Fin.rev : Fin 4 → Fin 4)) hq
    rw [map_mul] at h1; rw [h1]
    have hfac : rename (Fin.rev : Fin 4 → Fin 4) (X 2 - C κ * X 0 - C c) =
        (X 3 - C κ⁻¹ * X 1 - C (-c / κ)) * C (-κ) := by
      simp only [map_sub, map_mul, rename_C, rename_X]
      have hr0 : (Fin.rev (0 : Fin 4) : Fin 4) = 3 := rfl
      have hr2 : (Fin.rev (2 : Fin 4) : Fin 4) = 1 := rfl
      rw [hr0, hr2]
      have h1 : C κ⁻¹ * C (-κ) = (-1 : MvPolynomial (Fin 4) K) := by
        rw [← map_mul, mul_neg, inv_mul_cancel₀ hκ, map_neg, map_one]
      have h2 : (C (-c / κ) * C (-κ) : MvPolynomial (Fin 4) K) = C c := by
        rw [← map_mul]; apply congrArg C
        rw [div_eq_mul_inv, mul_neg, neg_mul, neg_mul, neg_neg, mul_assoc, inv_mul_cancel₀ hκ, mul_one]
      have hneg : (C (-κ) : MvPolynomial (Fin 4) K) = -C κ := map_neg _ _
      linear_combination -X 3 * hneg + X 1 * h1 + h2
    rw [hfac]; ring
  have hdvdL_rev : (X 2 - C κ⁻¹ * X 0 - C (-c / κ)) ∣ levelPoly (revPoly R) := by
    rw [levelPoly_revPoly]
    obtain ⟨q, hq⟩ := hdvdR
    refine ⟨C (-κ) * rename Fin.rev q, ?_⟩
    have h1 := congrArg (rename (Fin.rev : Fin 4 → Fin 4)) hq
    rw [map_mul] at h1; rw [h1]
    have hfac : rename (Fin.rev : Fin 4 → Fin 4) (X 3 - C κ * X 1 - C c) =
        (X 2 - C κ⁻¹ * X 0 - C (-c / κ)) * C (-κ) := by
      simp only [map_sub, map_mul, rename_C, rename_X]
      have hr1 : (Fin.rev (1 : Fin 4) : Fin 4) = 2 := rfl
      have hr3 : (Fin.rev (3 : Fin 4) : Fin 4) = 0 := rfl
      rw [hr1, hr3]
      have h1 : C κ⁻¹ * C (-κ) = (-1 : MvPolynomial (Fin 4) K) := by
        rw [← map_mul, mul_neg, inv_mul_cancel₀ hκ, map_neg, map_one]
      have h2 : (C (-c / κ) * C (-κ) : MvPolynomial (Fin 4) K) = C c := by
        rw [← map_mul]; apply congrArg C
        rw [div_eq_mul_inv, mul_neg, neg_mul, neg_mul, neg_neg, mul_assoc, inv_mul_cancel₀ hκ, mul_one]
      have hneg : (C (-κ) : MvPolynomial (Fin 4) K) = -C κ := map_neg _ _
      linear_combination -X 2 * hneg + X 0 * h1 + h2
    rw [hfac]; ring
  have hL2_Rev := hL2Hyp (revPoly R) κ⁻¹ (-c / κ) hκ' hGoodRev hspRev hLRev hnRev hnRevRev hdvdR_rev hdvdL_rev
  have hBlockRevU : AlternatingBlockJet (rename revBlocks (swapLU (alignEquiv hκ c R))) := by
    rw [← alignEquiv_revPoly_eq hκ R]
    exact alternatingBlockJet_alignEquiv_of_level2_vanish hGoodRev hκ' hLRev hdvdR_rev hdvdL_rev hL2_Rev
  exact alternatingD1AlignedJet_of_blockJet_and_revBlockJet (polyMA_alignEquiv hκ hGood.1) hBlockL hBlockRevU

end

end IntegrableSystems.CubeType.O2ResidualD1ReductionAlignedFinal
