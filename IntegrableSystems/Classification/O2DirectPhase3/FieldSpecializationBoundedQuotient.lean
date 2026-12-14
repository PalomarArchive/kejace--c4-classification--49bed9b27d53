/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FieldSpecializationBounds
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-! # Bounded base-field quotients by specialization -/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FieldSpecialization

open MvPolynomial

noncomputable section

variable {K F L ι : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  [Field L] [Algebra K L] [Algebra F L] [IsScalarTower K F L]

/-- A base-field rational function with a bounded representation over an
extension has a bounded representation over the base. No coprimality
assumption is used, either before or after extending coefficients. -/
theorem exists_bounded_base_quotient (t : ι → L) (ht : AlgebraicIndependent F t)
    (z : L) (u v : MvPolynomial ι K) (hv : aeval t v ≠ 0)
    (huv : z = aeval t u / aeval t v)
    (a b : MvPolynomial ι F) (hb : aeval t b ≠ 0)
    (hab : z = aeval t a / aeval t b)
    (da db : ι → ℕ) (ha : ∀ i, a.degreeOf i ≤ da i) (hbd : ∀ i, b.degreeOf i ≤ db i) :
    ∃ a₀ b₀ : MvPolynomial ι K, b₀ ≠ 0 ∧ aeval t b₀ ≠ 0 ∧
      (∀ i, a₀.degreeOf i ≤ da i) ∧ (∀ i, b₀.degreeOf i ≤ db i) ∧
      z = aeval t a₀ / aeval t b₀ := by
  have hmap (p : MvPolynomial ι K) :
      aeval t (map (algebraMap K F) p) = (aeval t : MvPolynomial ι K →ₐ[K] L) p := by
    simp only [aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq K F L]
  have hcross : map (algebraMap K F) v * a = map (algebraMap K F) u * b := by
    apply ht
    simp only [map_mul, hmap]
    have h := (div_eq_div_iff hv hb).mp (huv.symm.trans hab)
    simpa only [mul_comm] using h.symm
  have hb0 : b ≠ 0 := fun hzero ↦ hb (by rw [hzero, map_zero])
  obtain ⟨a₀, b₀, hb₀, ha₀, hb₀deg, hcross₀⟩ :=
    exists_pair_preserving_cross_degrees a b hb0 u v hcross da db ha hbd
  have htK : AlgebraicIndependent K t := AlgebraicIndependent.restrictScalars (algebraMap K F).injective ht
  have hb₀L : aeval t b₀ ≠ 0 := by
    intro hzero
    exact hb₀ (htK (by simpa only [map_zero] using hzero))
  refine ⟨a₀, b₀, hb₀, hb₀L, ha₀, hb₀deg, ?_⟩
  rw [huv]
  apply (div_eq_div_iff hv hb₀L).mpr
  have he := congrArg (aeval t : MvPolynomial ι K →ₐ[K] L) hcross₀
  simpa only [map_mul, mul_comm] using he.symm

end

end IntegrableSystems.CubeType.O2DirectPhase3.FieldSpecialization
