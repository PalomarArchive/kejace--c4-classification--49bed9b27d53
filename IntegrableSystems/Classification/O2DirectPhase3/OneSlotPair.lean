/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.BranchBOneSlot

/-!
# The algebraic pair lemma for one-slot split determinants

Four coefficient vectors in a plane control the two quadratic split determinants.
Their discriminants agree by the Plücker relation. In normalized additive and
multiplicative frames, their vanishing coefficients force the two normal forms
of reviewed dossier §10.4. These are algebraic statements over a domain, before
the separate projective root normalization.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotPair

noncomputable section

variable {R : Type*} [CommRing R]

/-- Bracket of two affine forms, represented by their constant and linear coefficients. -/
def bracket (u v : R × R) : R := u.1 * v.2 - u.2 * v.1

@[simp] theorem bracket_zero_left (u : R × R) : bracket 0 u = 0 := by simp [bracket]
@[simp] theorem bracket_zero_right (u : R × R) : bracket u 0 = 0 := by simp [bracket]
@[simp] theorem bracket_self (u : R × R) : bracket u u = 0 := by simp only [bracket]; ring

theorem bracket_swap (u v : R × R) : bracket u v = -bracket v u := by
  simp only [bracket]; ring

/-- The Plücker relation for the four coefficient vectors. -/
theorem bracket_plucker (i b' b a : R × R) :
    bracket i a * bracket b b' - bracket i b' * bracket b a + bracket i b * bracket b' a = 0 := by
  simp only [bracket]; ring

/-- The two quadratic split determinants have the same discriminant. -/
theorem discriminants_eq (i b' b a : R × R) :
    (bracket i a + bracket b b')^2 - 4 * bracket i b' * bracket b a =
      (bracket i a - bracket b b')^2 - 4 * bracket i b * bracket b' a := by
  linear_combination 4 * bracket_plucker i b' b a

variable [IsDomain R]

/-- Two vectors parallel to the same nonzero vector have zero bracket. -/
theorem bracket_eq_zero_of_parallel {u v w : R × R} (hu : u ≠ 0)
    (huv : bracket u v = 0) (huw : bracket u w = 0) : bracket v w = 0 := by
  by_cases h0 : u.1 = 0
  · have h1 : u.2 ≠ 0 := fun h ↦ hu (Prod.ext h0 h)
    apply mul_left_cancel₀ h1
    simp only [mul_zero]
    dsimp only [bracket] at huv huw ⊢
    linear_combination v.2 * huw - w.2 * huv
  · apply mul_left_cancel₀ h0
    simp only [mul_zero]
    dsimp only [bracket] at huv huw ⊢
    linear_combination v.1 * huw - w.1 * huv

/-- A vector parallel to two nonparallel vectors must vanish. -/
theorem eq_zero_of_two_brackets {u v w : R × R} (huv : bracket u v ≠ 0)
    (hwu : bracket w u = 0) (hwv : bracket w v = 0) : w = 0 := by
  apply Prod.ext
  · change w.1 = 0
    apply mul_right_cancel₀ huv
    simp only [zero_mul]
    dsimp only [bracket] at hwu hwv ⊢
    linear_combination u.1 * hwv - v.1 * hwu
  · change w.2 = 0
    apply mul_right_cancel₀ huv
    simp only [zero_mul]
    dsimp only [bracket] at hwu hwv ⊢
    linear_combination u.2 * hwv - v.2 * hwu

/-- In the additive frame both constant terms vanish, and the middle terms give the two brackets. -/
theorem additive_middle {i b' b a : R × R} (h2 : (2 : R) ≠ 0)
    (hplus : bracket i a + bracket b b' = 0)
    (hminus : bracket i a - bracket b b' = 0) :
    bracket i a = 0 ∧ bracket b b' = 0 := by
  constructor
  · apply mul_left_cancel₀ h2
    simp only [mul_zero]
    linear_combination hplus + hminus
  · apply mul_left_cancel₀ h2
    simp only [mul_zero]
    linear_combination hplus - hminus

/-- Additive normalized pair: the constant coefficient vector vanishes and the two linear ones
are parallel. Nonzero leading determinants also keep both linear forms nonzero. -/
theorem additive_normal_form {i b' b a : R × R} (h2 : (2 : R) ≠ 0)
    (_hib' : bracket i b' = 0) (hib : bracket i b = 0)
    (hplus : bracket i a + bracket b b' = 0)
    (hminus : bracket i a - bracket b b' = 0)
    (hba : bracket b a ≠ 0) (hb'a : bracket b' a ≠ 0) :
    i = 0 ∧ bracket b b' = 0 ∧ b ≠ 0 ∧ b' ≠ 0 := by
  obtain ⟨hia, hbb'⟩ := additive_middle h2 hplus hminus
  have hi := eq_zero_of_two_brackets hba hib hia
  exact ⟨hi, hbb', (fun h ↦ hba (by simp [h])), (fun h ↦ hb'a (by simp [h]))⟩

/-- Multiplicative normalized pair: precisely one of the two opposite coefficient pairs survives. -/
theorem multiplicative_normal_form {i b' b a : R × R}
    (hib' : bracket i b' = 0) (hba : bracket b a = 0)
    (hib : bracket i b = 0) (hb'a : bracket b' a = 0)
    (hmid : bracket i a + bracket b b' ≠ 0) :
    (b = 0 ∧ b' = 0 ∧ bracket i a ≠ 0) ∨
      (i = 0 ∧ a = 0 ∧ bracket b b' ≠ 0) := by
  by_cases hi : i = 0
  · have hbb' : bracket b b' ≠ 0 := by simpa [hi] using hmid
    have ha : a = 0 := eq_zero_of_two_brackets hbb'
      (by rw [bracket_swap]; simp [hba]) (by rw [bracket_swap]; simp [hb'a])
    exact Or.inr ⟨hi, ha, hbb'⟩
  · have hbb' := bracket_eq_zero_of_parallel hi hib hib'
    have hia : bracket i a ≠ 0 := by simpa [hbb'] using hmid
    have hb : b = 0 := eq_zero_of_two_brackets hia (by rw [bracket_swap]; simp [hib]) hba
    have hb' : b' = 0 := eq_zero_of_two_brackets hia (by rw [bracket_swap]; simp [hib']) hb'a
    exact Or.inl ⟨hb, hb', hia⟩

/-- Nonzero scalar factors do not change which of the equal discriminants vanishes. -/
theorem discriminant_zero_iff {r s d e : R} (hr : r ≠ 0) (hs : s ≠ 0)
    (h : r^2 * d = s^2 * e) : d = 0 ↔ e = 0 := by
  constructor
  · intro hd
    rw [hd, mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 2 hs)
  · intro he
    rw [he, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hr)

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotPair
