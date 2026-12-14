/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotPrivateQuadratic

/-!
# Projective factorization of a scalar binary quadratic

All cases, including a repeated root and infinity, for the cancellation
step in the reviewed private-coordinate zero/pole argument (Lemma 10.3).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotQuadraticRootFactors

open Function Finset MvPolynomial O2Direct OneSlotQuadratics
open OneSlotPrivateQuadratic OneSlotPairDiscriminants

noncomputable section

variable {K : Type*} [Field K]

/-- Canonical homogeneous coordinates for a finite point or infinity. -/
def point : Option K → K × K
  | none => (1, 0)
  | some r => (r, 1)

/-- The affine output fibre at a projective point. -/
def linear {σ : Type*} (A B : MvPolynomial σ K) : Option K → MvPolynomial σ K
  | none => A
  | some r => B + C r * A

/-- Different canonical points have nonzero projective determinant. -/
theorem point_det_ne {u v : Option K} (huv : u ≠ v) :
    (point u).1 * (point v).2 - (point v).1 * (point u).2 ≠ 0 := by
  cases u with
  | none => cases v <;> simp_all [point]
  | some u => cases v <;> simp_all [point, sub_ne_zero]

/-- Every nonzero scalar binary quadratic factors projectively, uniformly in its input pencil. -/
theorem exists_projective_factors [CharZero K] [IsAlgClosed K] {q : Quad K} (hq : poly q ≠ 0) :
    ∃ c : K, ∃ u v : Option K, c ≠ 0 ∧
      ∀ {σ : Type*} (A B : MvPolynomial σ K),
        numerator q A B = C c * linear A B u * linear A B v := by
  by_cases ha : q 0 = 0
  · by_cases hb : q 1 = 0
    · have hc : q 2 ≠ 0 := by intro hz; exact hq (by simp [poly, form, ha, hb, hz])
      refine ⟨q 2, none, none, hc, ?_⟩
      intro σ A B
      simp only [numerator, ha, hb, C_0, zero_mul, zero_sub, zero_add, linear]
      ring
    · let r := -q 2 / q 1
      have hr : q 1 * r + q 2 = 0 := by dsimp only [r]; field_simp; ring
      refine ⟨-q 1, none, some r, neg_ne_zero.mpr hb, ?_⟩
      intro σ A B
      have h := congrArg (C : K → MvPolynomial σ K) hr
      simp only [map_add, map_mul, C_0] at h
      simp only [numerator, ha, C_0, zero_mul, zero_sub, linear, map_neg]
      linear_combination A ^ 2 * h
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (discr q) (by decide : 0 < 2)
    let r := (-q 1 + s) / (2 * q 0)
    let t := -q 1 / q 0 - r
    have hr : 2 * q 0 * r + q 1 = s := by dsimp only [r]; field_simp; ring
    have hroot : q 0 * r ^ 2 + q 1 * r + q 2 = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : K) ≠ 0) ha)
      simp only [mul_zero]
      dsimp only [discr] at hs
      linear_combination (2 * q 0 * r + q 1 + s) * hr + hs
    have hsum : q 0 * (r + t) = -q 1 := by dsimp only [t]; field_simp; ring
    have hprod : q 0 * r * t = q 2 := by
      linear_combination r * hsum - hroot
    refine ⟨q 0, some r, some t, ha, ?_⟩
    intro σ A B
    have hsum' := congrArg (C : K → MvPolynomial σ K) hsum
    have hprod' := congrArg (C : K → MvPolynomial σ K) hprod
    simp only [map_add, map_mul, map_neg] at hsum' hprod'
    simp only [numerator, linear]
    linear_combination -A * B * hsum' - A ^ 2 * hprod'

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotQuadraticRootFactors
