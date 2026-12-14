/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FieldSpecializationEmbedded

/-!
# Base-field quotient witnesses after constant descent

The embedded descent conclusion gives an actual polynomial quotient over
`K`, with a nonzero evaluated denominator. It also gives membership in the
ordinary intermediate field generated over `K` by the private coordinates.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FieldSpecialization

open MvPolynomial

noncomputable section

variable {K F L ι : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  [Field L] [Algebra K L] [Algebra F L] [IsScalarTower K F L]

/-- A relation over the base gives a quotient over the base with a surviving denominator. -/
theorem exists_base_quotient_of_relation (t : ι → L)
    (ht : AlgebraicIndependent F t) (z : L)
    (hz : z ∈ IntermediateField.adjoin F (Set.range t))
    (q : MvPolynomial (Option ι) K) (hq : q ≠ 0)
    (hrel : aeval (fun i ↦ i.elim z t) q = 0) :
    ∃ a b : MvPolynomial ι K, b ≠ 0 ∧ aeval t b ≠ 0 ∧
      z = aeval t a / aeval t b := by
  let f := (fractionEval (aeval t).toRingHom ht).comp (fractionMap K F ι)
  obtain ⟨w, hw⟩ := adjoin_mem_base_of_relation t ht z hz q hq hrel
  obtain ⟨a, b, hb, he⟩ := IsFractionRing.div_surjective (MvPolynomial ι K) w
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hmap (p : MvPolynomial ι K) :
      f (algebraMap _ (FractionRing (MvPolynomial ι K)) p) = aeval t p :=
    fractionEval_fractionMap_algebraMap t ht p
  have hbL : aeval t b ≠ 0 := by
    intro hzero
    have hzero' : algebraMap _ (FractionRing (MvPolynomial ι K)) b = 0 := by
      apply f.injective
      rw [hmap, map_zero, hzero]
    exact hb0 (IsFractionRing.injective (MvPolynomial ι K)
      (FractionRing (MvPolynomial ι K)) (by simpa only [map_zero] using hzero'))
  refine ⟨a, b, hb0, hbL, ?_⟩
  change f w = z at hw
  rw [← hw, ← he, map_div₀, hmap, hmap]

/-- The descended element lies in the intermediate field generated over `K`. -/
theorem mem_base_adjoin_of_relation (t : ι → L)
    (ht : AlgebraicIndependent F t) (z : L)
    (hz : z ∈ IntermediateField.adjoin F (Set.range t))
    (q : MvPolynomial (Option ι) K) (hq : q ≠ 0)
    (hrel : aeval (fun i ↦ i.elim z t) q = 0) :
    z ∈ IntermediateField.adjoin K (Set.range t) := by
  obtain ⟨a, b, _, _, he⟩ := exists_base_quotient_of_relation t ht z hz q hq hrel
  exact (IntermediateField.mem_adjoin_range_iff K t z).mpr ⟨a, b, he⟩

end

end IntegrableSystems.CubeType.O2DirectPhase3.FieldSpecialization
