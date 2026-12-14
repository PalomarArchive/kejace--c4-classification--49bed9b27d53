/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# A polynomial relation gives algebraicity over an embedded rational field

The coordinate embedding is explicit. Its injectivity ensures that a
nonzero multivariate relation stays a nonzero polynomial over the rational
function field when the distinguished output variable is separated.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.RationalFunctionRelation

open MvPolynomial

noncomputable section

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L]

/-- Separating the `none` variable commutes with evaluating all variables. -/
theorem eval₂_optionEquivLeft (t : ι → L) (z : L)
    (q : MvPolynomial (Option ι) K) :
    (optionEquivLeft K ι q).eval₂ (aeval t).toRingHom z =
      aeval (fun i ↦ i.elim z t) q := by
  have h : (Polynomial.eval₂RingHom (aeval t).toRingHom z).comp
      (optionEquivLeft K ι).toRingEquiv.toRingHom =
      (aeval (fun i ↦ i.elim z t)).toRingHom := by
    apply ringHom_ext
    · intro c
      simp
    · intro i
      cases i <;> simp
  exact DFunLike.congr_fun h q

/-- A nonzero relation involving an output and independent base coordinates
makes that output algebraic over the embedded rational-function field. -/
theorem isAlgebraic_of_relation (f : FractionRing (MvPolynomial ι K) →+* L)
    (t : ι → L)
    (hf : ∀ p : MvPolynomial ι K,
      f (algebraMap _ (FractionRing (MvPolynomial ι K)) p) = aeval t p)
    (z : L) (q : MvPolynomial (Option ι) K) (hq : q ≠ 0)
    (hz : aeval (fun i ↦ i.elim z t) q = 0) :
    letI : Algebra (FractionRing (MvPolynomial ι K)) L := f.toAlgebra
    IsAlgebraic (FractionRing (MvPolynomial ι K)) z := by
  let : Algebra (FractionRing (MvPolynomial ι K)) L := f.toAlgebra
  let p := (optionEquivLeft K ι q).map
    (algebraMap _ (FractionRing (MvPolynomial ι K)))
  have hp : p ≠ 0 := by
    intro hp0
    have hq0 : optionEquivLeft K ι q = 0 :=
      Polynomial.map_injective _ (IsFractionRing.injective _ _) (by simpa [p] using hp0)
    exact hq ((optionEquivLeft K ι).injective (by simpa using hq0))
  refine ⟨p, hp, ?_⟩
  change p.eval₂ f z = 0
  dsimp only [p]
  rw [Polynomial.eval₂_map]
  have hc : f.comp (algebraMap _ (FractionRing (MvPolynomial ι K))) =
      (aeval t : MvPolynomial ι K →ₐ[K] L).toRingHom := by
    apply RingHom.ext
    exact hf
  rw [hc, eval₂_optionEquivLeft]
  exact hz

end

end IntegrableSystems.CubeType.O2DirectPhase3.RationalFunctionRelation
