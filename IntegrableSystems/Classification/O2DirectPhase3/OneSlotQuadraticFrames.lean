/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotPairDiscriminants
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Explicit projective frames for binary quadratic factors

The root normalization in reviewed dossier §§10.1,10.4–10.5, written in
scalar coefficients. Double roots move to infinity; two distinct roots
move to zero and infinity. Existence of a frame shared by different
factors is a separate assertion.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotQuadraticFrames

open Function Finset MvPolynomial O2Direct OneSlotQuadratics OneSlotPairDiscriminants

noncomputable section

variable {K : Type*} [Field K]

/-- The action on the three coefficients of a homogeneous binary quadratic. -/
def pull (q : Quad K) (g : K × K × K × K) : Quad K :=
  ![q 0 * g.1 ^ 2 + q 1 * g.1 * g.2.2.1 + q 2 * g.2.2.1 ^ 2,
    2 * q 0 * g.1 * g.2.1 + q 1 * (g.1 * g.2.2.2 + g.2.1 * g.2.2.1) +
      2 * q 2 * g.2.2.1 * g.2.2.2,
    q 0 * g.2.1 ^ 2 + q 1 * g.2.1 * g.2.2.2 + q 2 * g.2.2.2 ^ 2]

/-- The binary discriminant transforms with the square of the determinant. -/
theorem discr_pull (q : Quad K) (g : K × K × K × K) :
    discr (pull q g) = gdet g ^ 2 * discr q := by
  simp only [discr, pull, gdet, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- A nonzero scalar factor commutes with the quadratic pullback. -/
theorem pull_smul (a : K) (q : Quad K) (g : K × K × K × K) :
    pull (fun i ↦ a * q i) g = fun i ↦ a * pull q g i := by
  funext i
  fin_cases i <;> simp [pull] <;> ring

/-- The double-root binary quadratic admits an explicit frame with constant affine chart. -/
theorem exists_additive_frame [CharZero K] {q : Quad K} (hq : poly q ≠ 0)
    (hd : discr q = 0) :
    ∃ g : K × K × K × K, ∃ c : K, gdet g ≠ 0 ∧ c ≠ 0 ∧ pull q g = ![0, 0, c] := by
  by_cases ha : q 0 = 0
  · have hb : q 1 = 0 := by
      have h : q 1 ^ 2 = 0 := by simpa [discr, ha] using hd
      exact sq_eq_zero_iff.mp h
    have hc : q 2 ≠ 0 := by intro hz; exact hq (by simp [poly, form, ha, hb, hz])
    refine ⟨(1, 0, 0, 1), q 2, by simp [gdet], hc, ?_⟩
    funext i
    fin_cases i <;> simp [pull, ha, hb]
  · let r := -q 1 / (2 * q 0)
    have h2 : (2 : K) ≠ 0 := by norm_num
    have hr : 2 * q 0 * r + q 1 = 0 := by dsimp only [r]; field_simp; ring
    have hroot : q 0 * r ^ 2 + q 1 * r + q 2 = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : K) ≠ 0) ha)
      simp only [mul_zero]
      dsimp only [discr] at hd
      linear_combination (2 * q 0 * r + q 1) * hr - hd
    refine ⟨(r, 1, 1, 0), q 0, by simp [gdet], ha, ?_⟩
    funext i
    fin_cases i
    · simpa [pull] using hroot
    · simpa [pull] using hr
    · simp [pull]

/-- A binary quadratic with nonzero discriminant admits a zero/infinity root frame. -/
theorem exists_multiplicative_frame [CharZero K] [IsAlgClosed K] {q : Quad K}
    (hd : discr q ≠ 0) :
    ∃ g : K × K × K × K, ∃ c : K, gdet g ≠ 0 ∧ c ≠ 0 ∧ pull q g = ![0, c, 0] := by
  by_cases ha : q 0 = 0
  · have hb : q 1 ≠ 0 := by intro hz; exact hd (by simp [discr, ha, hz])
    let r := -q 2 / q 1
    have hr : q 1 * r + q 2 = 0 := by dsimp only [r]; field_simp; ring
    refine ⟨(1, r, 0, 1), q 1, by simp [gdet], hb, ?_⟩
    funext i
    fin_cases i <;> simp [pull, ha, hr]
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (discr q) (by decide : 0 < 2)
    have hs0 : s ≠ 0 := by intro hz; exact hd (by simpa [hz] using hs.symm)
    let r := (-q 1 + s) / (2 * q 0)
    let t := (-q 1 - s) / (2 * q 0)
    have h2 : (2 : K) ≠ 0 := by norm_num
    have hr : 2 * q 0 * r + q 1 = s := by dsimp only [r]; field_simp; ring
    have ht : 2 * q 0 * t + q 1 = -s := by dsimp only [t]; field_simp; ring
    have hrt : r ≠ t := by
      intro he
      rw [he] at hr
      have hh : 2 * s = 0 := by linear_combination ht - hr
      exact hs0 ((mul_eq_zero.mp hh).resolve_left h2)
    have hroot (x : K) (hx : 2 * q 0 * x + q 1 = s ∨ 2 * q 0 * x + q 1 = -s) :
        q 0 * x ^ 2 + q 1 * x + q 2 = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : K) ≠ 0) ha)
      simp only [mul_zero]
      dsimp only [discr] at hs
      rcases hx with hx | hx
      · linear_combination (2 * q 0 * x + q 1 + s) * hx + hs
      · linear_combination (2 * q 0 * x + q 1 - s) * hx + hs
    let g : K × K × K × K := (r, t, 1, 1)
    have hg : gdet g ≠ 0 := by simpa [g, gdet] using sub_ne_zero.mpr hrt
    have hlead : pull q g 0 = 0 := by simpa [pull, g] using hroot r (Or.inl hr)
    have hconst : pull q g 2 = 0 := by simpa [pull, g] using hroot t (Or.inr ht)
    have hmid : pull q g 1 ≠ 0 := by
      intro hz
      have he := discr_pull q g
      have hh : discr (pull q g) = 0 := by simp [discr, hlead, hconst, hz]
      rw [hh] at he
      exact (mul_ne_zero (pow_ne_zero 2 hg) hd) he.symm
    refine ⟨g, pull q g 1, hg, hmid, ?_⟩
    funext i
    fin_cases i
    · exact hlead
    · rfl
    · exact hconst

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotQuadraticFrames
