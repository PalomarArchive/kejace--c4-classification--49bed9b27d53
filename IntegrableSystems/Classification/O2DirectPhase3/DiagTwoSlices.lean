/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.DiagRootAlgebra

/-!
# Elementary interpolation on two triple diagonals

A four-variable multi-affine form that vanishes at `(a,b,a,a)` and `(a,b,b,b)`
has an explicit five-parameter expression. This is a coefficient calculation,
independent of cube consistency and of the remaining diagonal-root closure claim.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.DiagTwoSlices

noncomputable section

/-- The sixteen squarefree coefficients, with the last variable varying fastest. -/
def form {R : Type*} [CommRing R] (k : Fin 16 → R) (a b c t : R) : R :=
  k 0 + k 1 * t + k 2 * c + k 3 * c * t +
  k 4 * b + k 5 * b * t + k 6 * b * c + k 7 * b * c * t +
  k 8 * a + k 9 * a * t + k 10 * a * c + k 11 * a * c * t +
  k 12 * a * b + k 13 * a * b * t + k 14 * a * b * c + k 15 * a * b * c * t

variable {K : Type*} [Field K]

private theorem cubic_coefficients [Infinite K] (c₀ c₁ c₂ c₃ : K)
    (h : ∀ a : K, c₀ + c₁ * a + c₂ * a ^ 2 + c₃ * a ^ 3 = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  let p : Polynomial K := Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X +
    Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₃ * Polynomial.X ^ 3
  have hp : p = 0 := Polynomial.funext fun a ↦ by simpa [p] using h a
  exact ⟨by simpa [p] using congrArg (fun q : Polynomial K ↦ q.coeff 0) hp,
    by simpa [p] using congrArg (fun q : Polynomial K ↦ q.coeff 1) hp,
    by simpa [p] using congrArg (fun q : Polynomial K ↦ q.coeff 2) hp,
    by simpa [p] using congrArg (fun q : Polynomial K ↦ q.coeff 3) hp⟩

/-- Two diagonal restrictions determine the form from five of its coefficients. -/
theorem form_eq_of_two_slices [Infinite K] (k : Fin 16 → K)
    (ha : ∀ a b : K, form k a b a a = 0)
    (hb : ∀ a b : K, form k a b b b = 0) (a b c t : K) :
    form k a b c t = k 12 * (c - a) * (t - b) +
      (t - c) * (k 1 + (k 9 + k 12) * a + k 5 * b + k 13 * a * b) := by
  dsimp only [form] at ha hb ⊢
  have hb₀ := cubic_coefficients (k 0) (k 1 + k 2 + k 4)
    (k 3 + k 5 + k 6) (k 7) (fun x ↦ by linear_combination hb 0 x)
  have hb₁ := cubic_coefficients (k 8) (k 9 + k 10 + k 12)
    (k 11 + k 13 + k 14) (k 15) (fun x ↦ by linear_combination hb 1 x - hb 0 x)
  have ha₀ := cubic_coefficients (k 0) (k 1 + k 2 + k 8)
    (k 3 + k 9 + k 10) (k 11) (fun x ↦ by linear_combination ha x 0)
  have ha₁ := cubic_coefficients (k 4) (k 5 + k 6 + k 12)
    (k 7 + k 13 + k 14) (k 15) (fun x ↦ by linear_combination ha x 1 - ha x 0)
  have h₂ : k 2 = -(k 1) := by linear_combination hb₀.2.1 - ha₁.1
  have h₃ : k 3 = k 12 := by linear_combination hb₀.2.2.1 - ha₁.2.1
  have h₆ : k 6 = -(k 5 + k 12) := by linear_combination ha₁.2.1
  have h₁₀ : k 10 = -(k 9 + k 12) := by linear_combination hb₁.2.1
  have h₁₄ : k 14 = -(k 13) := by linear_combination hb₁.2.2.1 - ha₀.2.2.2
  rw [hb₀.1, ha₁.1, hb₁.1, hb₀.2.2.2, ha₀.2.2.2, hb₁.2.2.2,
    h₂, h₃, h₆, h₁₀, h₁₄]
  ring

/-- Every expression in the five-parameter form vanishes on both diagonals. -/
theorem five_parameter_slices (l r₀ r₁ r₂ r₁₂ a b : K) :
    (l * (a - a) * (a - b) + (a - a) * (r₀ + r₁ * a + r₂ * b + r₁₂ * a * b) = 0) ∧
    (l * (b - a) * (b - b) + (b - b) * (r₀ + r₁ * a + r₂ * b + r₁₂ * a * b) = 0) := by
  simp

/-- The five parameters are independent, even over a finite field. -/
theorem five_parameter_zero {l r₀ r₁ r₂ r₁₂ : K}
    (h : ∀ a b c t : K,
      l * (c - a) * (t - b) + (t - c) * (r₀ + r₁ * a + r₂ * b + r₁₂ * a * b) = 0) :
    l = 0 ∧ r₀ = 0 ∧ r₁ = 0 ∧ r₂ = 0 ∧ r₁₂ = 0 := by
  have hl : l = 0 := by simpa using h 1 1 0 0
  have h₀ : r₀ = 0 := by simpa using h 0 0 0 1
  have h₁ : r₁ = 0 := by simpa [hl, h₀] using h 1 0 0 1
  have h₂ : r₂ = 0 := by simpa [hl, h₀] using h 0 1 0 1
  have h₁₂ : r₁₂ = 0 := by simpa [hl, h₀, h₁, h₂] using h 1 1 0 1
  exact ⟨hl, h₀, h₁, h₂, h₁₂⟩

/-- Two five-parameter expressions agree only when all their parameters agree. -/
theorem five_parameter_unique {l r₀ r₁ r₂ r₁₂ l' r₀' r₁' r₂' r₁₂' : K}
    (h : ∀ a b c t : K,
      l * (c - a) * (t - b) + (t - c) * (r₀ + r₁ * a + r₂ * b + r₁₂ * a * b) =
      l' * (c - a) * (t - b) + (t - c) * (r₀' + r₁' * a + r₂' * b + r₁₂' * a * b)) :
    l = l' ∧ r₀ = r₀' ∧ r₁ = r₁' ∧ r₂ = r₂' ∧ r₁₂ = r₁₂' := by
  have hz : ∀ a b c t : K,
      (l - l') * (c - a) * (t - b) +
      (t - c) * ((r₀ - r₀') + (r₁ - r₁') * a + (r₂ - r₂') * b +
        (r₁₂ - r₁₂') * a * b) = 0 := by
    intro a b c t
    linear_combination h a b c t
  obtain ⟨hl, h₀, h₁, h₂, h₁₂⟩ := five_parameter_zero hz
  exact ⟨sub_eq_zero.mp hl, sub_eq_zero.mp h₀, sub_eq_zero.mp h₁,
    sub_eq_zero.mp h₂, sub_eq_zero.mp h₁₂⟩

/-- Eliminating the remaining bilinear value from a third slice gives one product identity. -/
theorem third_slice_product {l R a b t : K}
    (h : ∀ c : K, l * (c - a) * (t - b) + (t - c) * R = 0) :
    l * (t - b) * (t - a) = 0 := by
  linear_combination (1 - t) * h 0 + t * h 1

/-- Away from the two diagonal values, a vanishing third slice kills both coefficients. -/
theorem third_slice_coefficients {l R a b t : K} (hta : t ≠ a) (htb : t ≠ b)
    (h : ∀ c : K, l * (c - a) * (t - b) + (t - c) * R = 0) : l = 0 ∧ R = 0 := by
  have hl : l = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp (third_slice_product h)).resolve_right
    (sub_ne_zero.mpr hta))).resolve_right (sub_ne_zero.mpr htb)
  refine ⟨hl, ?_⟩
  have h0 := h (t - 1)
  simpa [hl] using h0

end

end IntegrableSystems.CubeType.O2DirectPhase3.DiagTwoSlices
