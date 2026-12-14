module

public import Mathlib.Algebra.Divisibility.Units
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.Tactic

/-!
# Flat base change for the R-ds pivot-divisibility argument

The algebraic core of `docs/conjectures/o2-rds-astra.md` §§31.1–31.2 and 39.1.
Cancellation of a factor modulo a principal ideal survives a flat base change. This
does not require the pivot to remain prime, irreducible, or square-free after completion.

The submersivity and flatness of the particular cube input maps are separate obligations.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ResidualFlat

open Finset
open scoped TensorProduct

attribute [local instance] MvPolynomial.algebraMvPolynomial

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- Cancellation modulo a principal ideal survives a flat algebra extension. -/
theorem dvd_of_mul_eq_mul_of_flat [Module.Flat R S] {a b : R}
    (hcancel : ∀ c : R, a ∣ b * c → a ∣ c) {x y : S}
    (hxy : algebraMap R S b * x = algebraMap R S a * y) :
    algebraMap R S a ∣ x := by
  classical
  have hrel : ∑ i : Fin 2, (![b, -a] : Fin 2 → R) i • (![x, y] : Fin 2 → S) i = 0 := by
    simpa [Fin.sum_univ_two, Algebra.smul_def, sub_eq_add_neg] using sub_eq_zero.mpr hxy
  obtain ⟨n, c, z, hcz, hc⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (R := R) (M := S) (f := ![b, -a]) (x := ![x, y]) hrel
  have hc0 (j : Fin n) : a ∣ c 0 j := by
    apply hcancel
    refine ⟨c 1 j, ?_⟩
    have hj := hc j
    exact sub_eq_zero.mp (by simpa [Fin.sum_univ_two, sub_eq_add_neg] using hj)
  rw [show x = ∑ j, c 0 j • z j from hcz 0]
  apply Finset.dvd_sum
  intro j _
  obtain ⟨d, hd⟩ := hc0 j
  rw [Algebra.smul_def, hd, map_mul, mul_assoc]
  exact dvd_mul_right _ _

/-- Relatively prime factors in a decomposition ring satisfy the needed cancellation. -/
theorem dvd_of_mul_eq_mul_of_isRelPrime [DecompositionMonoid R] [Module.Flat R S]
    {a b : R} (hab : IsRelPrime a b) {x y : S}
    (hxy : algebraMap R S b * x = algebraMap R S a * y) :
    algebraMap R S a ∣ x :=
  dvd_of_mul_eq_mul_of_flat (fun _ h ↦ hab.dvd_of_dvd_mul_left h) hxy

omit [Algebra R S] in
/-- Ring-map form of the cancellation lemma, so a chosen input map determines the scalar action. -/
theorem dvd_of_cross_of_flat_hom (f : R →+* S) (hf : f.Flat) {a b : R}
    (hcancel : ∀ c : R, a ∣ b * c → a ∣ c) {x y : S}
    (hcross : f b * x = f a * y) : f a ∣ x := by
  let := f.toAlgebra
  let : Module.Flat R S := hf
  exact dvd_of_mul_eq_mul_of_flat hcancel hcross

omit [Algebra R S] in
/-- A zero-pivot family cannot retain an injective second input map when the first input is
flat and the cross identity holds. The two input maps may have different constant points. -/
theorem false_of_flat_cross_specialization {T : Type*} [CommRing T]
    (f g : R →+* S) (π : S →+* T) (hf : f.Flat) {a b : R} (ha : a ≠ 0)
    (hcancel : ∀ c : R, a ∣ b * c → a ∣ c)
    (hcross : f b * g a = f a * g b) (hzero : π (f a) = 0)
    (hdominant : Function.Injective (π.comp g)) : False := by
  obtain ⟨z, hz⟩ := dvd_of_cross_of_flat_hom f hf hcancel hcross
  have hga : π (g a) = 0 := by rw [hz, map_mul, hzero, zero_mul]
  exact ha (hdominant (by simpa using hga))

/-- Power series in finitely many variables are flat over the polynomial ring. -/
theorem powerSeries_flat {σ : Type*} [Finite σ] [IsNoetherianRing R] :
    Module.Flat (MvPolynomial σ R) (MvPowerSeries σ R) :=
  Module.Flat.of_linearEquiv (MvPowerSeries.toAdicCompletionAlgEquiv σ R).toLinearEquiv

/-- The cancellation step in the formal power series ring, allowing repeated pivot factors. -/
theorem dvd_of_mul_eq_mul_powerSeries {σ : Type*} [Finite σ] [IsNoetherianRing R]
    {a b : MvPolynomial σ R} (hcancel : ∀ c, a ∣ b * c → a ∣ c)
    {x y : MvPowerSeries σ R} (hxy : (b : MvPowerSeries σ R) * x = a * y) :
    (a : MvPowerSeries σ R) ∣ x := by
  let := powerSeries_flat (R := R) (σ := σ)
  exact dvd_of_mul_eq_mul_of_flat hcancel hxy

/-- Extension of coefficients along a flat algebra preserves polynomial flatness. -/
theorem polynomial_flat_of_flat {σ : Type*} [Module.Flat R S] :
    Module.Flat (MvPolynomial σ R) (MvPolynomial σ S) := by
  let e := (Algebra.TensorProduct.comm R (MvPolynomial σ R) S).toRingEquiv.trans
    (MvPolynomial.algebraTensorAlgEquiv (σ := σ) R S).toRingEquiv
  have he : ∀ p, e (algebraMap (MvPolynomial σ R) (MvPolynomial σ R ⊗[R] S) p) =
      algebraMap (MvPolynomial σ R) (MvPolynomial σ S) p := by
    intro p
    simp [e, Algebra.TensorProduct.algebraMap_apply]
  exact Module.Flat.of_linearEquiv (AlgEquiv.ofRingEquiv he).symm.toLinearEquiv

/-- Coefficient extension followed by formal completion is flat over the original polynomial
ring. This includes every extension of fields used to choose a generic cube datum. -/
theorem powerSeries_flat_of_flat {σ : Type*} [Finite σ] [Module.Flat R S]
    [IsNoetherianRing S] : Module.Flat (MvPolynomial σ R) (MvPowerSeries σ S) := by
  let := polynomial_flat_of_flat (R := R) (S := S) (σ := σ)
  let := powerSeries_flat (R := S) (σ := σ)
  let : IsScalarTower (MvPolynomial σ R) (MvPolynomial σ S) (MvPowerSeries σ S) :=
    IsScalarTower.of_algebraMap_eq' (by ext p <;> simp [MvPowerSeries.algebraMap_apply'])
  exact Module.Flat.trans (MvPolynomial σ R) (MvPolynomial σ S) (MvPowerSeries σ S)

end

end IntegrableSystems.CubeType.O2ResidualFlat
