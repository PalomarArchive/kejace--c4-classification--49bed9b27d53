/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotQuadraticFrames
public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotMixedSupport

/-!
# A common frame for two distinct double roots

Scalar normalization used in the reviewed additive alignment proof §10.5(b).
Two nonproportional double-root quadratics become X² and a constant in one
common frame. This is only the coefficient action, not a GA assertion.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotDoubleFrames

open Function Finset MvPolynomial O2Direct OneSlotQuadratics OneSlotPairDiscriminants
open OneSlotQuadraticFrames OneSlotQuadraticProportional OneSlotMixedSupport

noncomputable section

variable {K : Type*} [Field K]

/-- The quadratic action composes with matrix multiplication. -/
theorem pull_comp (q : Quad K) (g h : K × K × K × K) :
    pull (pull q g) h = pull q (gmul g h) := by
  funext i
  fin_cases i <;> simp [pull, gmul] <;> ring

/-- Applying the adjugate recovers the original coefficients up to determinant squared. -/
theorem pull_adjugate (q : Quad K) (g : K × K × K × K) :
    pull (pull q g) (gadj g) = fun i ↦ gdet g ^ 2 * q i := by
  funext i
  fin_cases i <;> simp [pull, gadj, gdet] <;> ring

/-- A nonsingular projective frame acts injectively on scalar quadratic coefficients. -/
theorem pull_injective {g : K × K × K × K} (hg : gdet g ≠ 0) :
    Injective (fun q : Quad K ↦ pull q g) := by
  intro q r h
  have he := congrArg (fun s ↦ pull s (gadj g)) h
  rw [pull_adjugate, pull_adjugate] at he
  funext i
  exact mul_left_cancel₀ (pow_ne_zero 2 hg) (congrFun he i)

/-- Two distinct double-root factors can simultaneously be placed at zero and infinity. -/
theorem two_double_frames [CharZero K] {q r : Quad K} (hq : poly q ≠ 0) (hr : poly r ≠ 0)
    (hdq : discr q = 0) (hdr : discr r = 0) (hnp : ¬ Proportional q r) :
    ∃ g : K × K × K × K, ∃ a b : K, gdet g ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧
      pull q g = ![a, 0, 0] ∧ pull r g = ![0, 0, b] := by
  obtain ⟨g, b, hg, hb, hrg⟩ := exists_additive_frame hr hdr
  let Q := pull q g
  have hdQ : discr Q = 0 := by rw [discr_pull, hdq, mul_zero]
  have hA : Q 0 ≠ 0 := by
    intro hz
    have hm : Q 1 = 0 := by
      have hh : Q 1 ^ 2 = 0 := by simpa [discr, hz] using hdQ
      exact sq_eq_zero_iff.mp hh
    have hpull : pull q g = pull (fun i ↦ (Q 2 / b) * r i) g := by
      rw [pull_smul, hrg]
      change Q = _
      funext i
      fin_cases i <;> simp [hz, hm, hb]
    have he := pull_injective hg hpull
    apply hnp
    apply proportional_of_constant_ratio hq
    exact ⟨Q 2 / b, by rw [he, poly_scale]⟩
  let t := -Q 1 / (2 * Q 0)
  have ht : 2 * Q 0 * t + Q 1 = 0 := by dsimp only [t]; field_simp; ring
  have hroot : Q 0 * t ^ 2 + Q 1 * t + Q 2 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : K) ≠ 0) hA)
    simp only [mul_zero]
    dsimp only [discr] at hdQ
    linear_combination (2 * Q 0 * t + Q 1) * ht - hdQ
  let h : K × K × K × K := (1, t, 0, 1)
  refine ⟨gmul g h, Q 0, b, ?_, hA, hb, ?_, ?_⟩
  · rw [gdet_gmul]
    simpa [h, gdet] using hg
  · rw [← pull_comp]
    change pull Q h = _
    funext i
    fin_cases i
    · simp [pull, h]
    · simpa [pull, h] using ht
    · simpa [pull, h] using hroot
  · rw [← pull_comp, hrg]
    funext i
    fin_cases i <;> simp [pull, h]

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotDoubleFrames
