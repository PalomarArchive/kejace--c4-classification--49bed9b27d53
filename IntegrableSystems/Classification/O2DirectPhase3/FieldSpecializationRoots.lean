/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FieldSpecializationRelations
public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.Localization.Integral

/-!
# Descent of rational-function roots by specialization

Homogenization turns a rational-function root into a polynomial relation
between its numerator and denominator. The finite coefficient specialization
then preserves that relation and a nonzero denominator.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FieldSpecialization

noncomputable section

/-- Coefficient maps commute with the two-variable homogenization. -/
theorem map_homogenize {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (p : Polynomial R) (n : ℕ) :
    MvPolynomial.map f (p.homogenize n) = (p.map f).homogenize n := by
  simp [Polynomial.homogenize]

/-- Homogeneous evaluation clears the denominator after a coefficient map. -/
theorem eval₂_homogenize_div {R L : Type*} [CommSemiring R] [Field L]
    (f : R →+* L) (p : Polynomial R) {n : ℕ} (hn : p.natDegree ≤ n)
    (x : Fin 2 → L) (hx : x 1 ≠ 0) :
    MvPolynomial.eval₂ f x (p.homogenize n) =
      p.eval₂ f (x 0 / x 1) * x 1 ^ n := by
  rw [MvPolynomial.eval₂_eq_eval_map, map_homogenize]
  rw [Polynomial.eval_homogenize ((Polynomial.natDegree_map_le).trans hn) x hx]
  rw [Polynomial.eval_map]

/-- The coefficient extension on multivariate rational functions. -/
def fractionMap (K F ι : Type*) [Field K] [Field F] [Algebra K F] :
    FractionRing (MvPolynomial ι K) →+* FractionRing (MvPolynomial ι F) :=
  IsFractionRing.lift
    (g := (algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F))).comp
      (MvPolynomial.map (algebraMap K F)))
    ((IsFractionRing.injective _ _).comp
      (MvPolynomial.map_injective _ (algebraMap K F).injective))

/-- The rational-function coefficient extension agrees with polynomial extension. -/
theorem fractionMap_algebraMap {K F ι : Type*} [Field K] [Field F] [Algebra K F]
    (p : MvPolynomial ι K) :
    fractionMap K F ι (algebraMap _ (FractionRing (MvPolynomial ι K)) p) =
      algebraMap _ (FractionRing (MvPolynomial ι F))
        (MvPolynomial.map (algebraMap K F) p) :=
  IsFractionRing.lift_algebraMap _ p

variable {K F ι : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]

/-- A rational-function root over an extension specializes to a root over
the algebraically closed base field, with an explicitly nonzero denominator. -/
theorem exists_fraction_root (p : Polynomial (MvPolynomial ι K))
    (a b : MvPolynomial ι F) (hb : b ≠ 0)
    (hroot : p.eval₂
      ((algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F))).comp
        (MvPolynomial.map (algebraMap K F)))
      (algebraMap _ (FractionRing (MvPolynomial ι F)) a /
        algebraMap _ (FractionRing (MvPolynomial ι F)) b) = 0) :
    ∃ a₀ b₀ : MvPolynomial ι K, b₀ ≠ 0 ∧
      p.eval₂ (algebraMap _ (FractionRing (MvPolynomial ι K)))
        (algebraMap _ (FractionRing (MvPolynomial ι K)) a₀ /
          algebraMap _ (FractionRing (MvPolynomial ι K)) b₀) = 0 := by
  let f : MvPolynomial ι F →+* FractionRing (MvPolynomial ι F) := algebraMap _ _
  let e : MvPolynomial ι K →+* FractionRing (MvPolynomial ι K) := algebraMap _ _
  have hbF : f b ≠ 0 := by
    exact fun h ↦ hb ((IsFractionRing.to_map_eq_zero_iff).mp h)
  obtain ⟨a₀, b₀, hb₀, hrel⟩ := exists_preserving_relations (K := K) a b hb
  refine ⟨a₀, b₀, hb₀, ?_⟩
  have hQ : MvPolynomial.eval₂Hom (MvPolynomial.map (algebraMap K F))
      ![a, b] (p.homogenize p.natDegree) = 0 := by
    apply (IsFractionRing.to_map_eq_zero_iff
      (K := FractionRing (MvPolynomial ι F))).mp
    change f (MvPolynomial.eval₂Hom _ _ _) = 0
    rw [MvPolynomial.map_eval₂Hom]
    change MvPolynomial.eval₂ (f.comp (MvPolynomial.map (algebraMap K F)))
      (fun i ↦ f (![a, b] i)) (p.homogenize p.natDegree) = 0
    rw [eval₂_homogenize_div _ _ le_rfl _ (by simpa using hbF)]
    simpa using congrArg (fun z ↦ z * f b ^ p.natDegree) hroot
  have hQ₀ := hrel _ hQ
  have hbK : e b₀ ≠ 0 := by
    exact fun h ↦ hb₀ ((IsFractionRing.to_map_eq_zero_iff).mp h)
  have h := congrArg e hQ₀
  rw [map_zero, MvPolynomial.map_eval₂Hom, RingHom.comp_id] at h
  change MvPolynomial.eval₂ e (fun i ↦ e (![a₀, b₀] i))
    (p.homogenize p.natDegree) = 0 at h
  rw [eval₂_homogenize_div _ _ le_rfl _ (by simpa using hbK)] at h
  exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hbK)

/-- Any polynomial over the base rational-function field that has a root
after extending constants already has a root over the base field. -/
theorem exists_root (p : Polynomial (FractionRing (MvPolynomial ι K)))
    (z : FractionRing (MvPolynomial ι F))
    (hz : p.eval₂ (fractionMap K F ι) z = 0) :
    ∃ w : FractionRing (MvPolynomial ι K), p.eval w = 0 := by
  let R := MvPolynomial ι K
  let S := MvPolynomial ι F
  let E := FractionRing R
  let L := FractionRing S
  let q : Polynomial R := IsLocalization.integerNormalization (nonZeroDivisors R) p
  have hcomp : (fractionMap K F ι).comp (algebraMap R E) =
      (algebraMap S L).comp (MvPolynomial.map (algebraMap K F)) := by
    apply RingHom.ext
    intro r
    exact fractionMap_algebraMap r
  have hqz : q.eval₂ ((algebraMap S L).comp (MvPolynomial.map (algebraMap K F))) z = 0 := by
    rw [← hcomp]
    exact IsLocalization.integerNormalization_eval₂_eq_zero
      (nonZeroDivisors R) (fractionMap K F ι) p hz
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective S z
  obtain ⟨a₀, b₀, _, hqw⟩ := exists_fraction_root q a b
    (nonZeroDivisors.ne_zero hb) (by rwa [hab])
  let w : E := algebraMap R E a₀ / algebraMap R E b₀
  refine ⟨w, ?_⟩
  obtain ⟨c, hc, heq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) p
  have hw : (q.map (algebraMap R E)).eval w = 0 := by
    rw [Polynomial.eval_map]
    exact hqw
  rw [show q.map (algebraMap R E) = c • p from heq, Polynomial.eval_smul] at hw
  exact (smul_eq_zero.mp hw).resolve_left (nonZeroDivisors.ne_zero hc)

/-- A root of an irreducible base polynomial after extending constants is
the image of a base rational function. -/
theorem exists_preimage_of_irreducible_root
    (p : Polynomial (FractionRing (MvPolynomial ι K))) (hp : Irreducible p)
    (z : FractionRing (MvPolynomial ι F))
    (hz : p.eval₂ (fractionMap K F ι) z = 0) :
    ∃ w : FractionRing (MvPolynomial ι K), fractionMap K F ι w = z := by
  obtain ⟨w, hw⟩ := exists_root p z hz
  have hd : p.natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some
    (Polynomial.degree_eq_one_of_irreducible_of_root hp hw)
  have hdm : (p.map (fractionMap K F ι)).natDegree = 1 := by
    rw [Polynomial.natDegree_map, hd]
  refine ⟨w, Polynomial.subsingleton_isRoot_of_natDegree_eq_one hdm ?_ ?_⟩
  · change (p.map (fractionMap K F ι)).eval (fractionMap K F ι w) = 0
    simp only [Polynomial.eval_map_apply, hw, map_zero]
  · change (p.map (fractionMap K F ι)).eval z = 0
    rwa [Polynomial.eval_map]

/-- Extending the constant field of multivariate rational functions creates
no new elements algebraic over the original rational-function field when
the original constant field is algebraically closed. -/
theorem algebraic_mem_range (z : FractionRing (MvPolynomial ι F)) :
    letI : Algebra (FractionRing (MvPolynomial ι K)) (FractionRing (MvPolynomial ι F)) :=
      (fractionMap K F ι).toAlgebra
    IsAlgebraic (FractionRing (MvPolynomial ι K)) z →
      z ∈ Set.range (fractionMap K F ι) := by
  let : Algebra (FractionRing (MvPolynomial ι K)) (FractionRing (MvPolynomial ι F)) :=
    (fractionMap K F ι).toAlgebra
  intro hz
  exact exists_preimage_of_irreducible_root
    (minpoly (FractionRing (MvPolynomial ι K)) z) (minpoly.irreducible hz.isIntegral) z
    (minpoly.aeval _ _)

end

end IntegrableSystems.CubeType.O2DirectPhase3.FieldSpecialization
