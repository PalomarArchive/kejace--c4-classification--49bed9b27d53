module

public import IntegrableSystems.Classification.CubeTypeGenericAgreeTransport
public import IntegrableSystems.Classification.CubeTypeSymmetryCore

/-! Shared definitions and transport lemmas for `CubeTypeTwistCharacters`.

The compatibility entry module retains the separate classification and soundness assembly. -/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function

/-! ## Project-local Mathlib supplement — local sign characters -/

section Characters

variable {K : Type*} [Field K]

/-- The local sign character `χ_m = (1, a, b, c, ab, ac, bc, abc)` with `a = (-1)^m₁`,
`b = (-1)^m₂`, `c = (-1)^m₃`, in the weight order of the three-cube. Project-local. -/
def charVec (m₁ m₂ m₃ : Bool) : Fin 8 → K :=
  let a : K := if m₁ then -1 else 1
  let b : K := if m₂ then -1 else 1
  let c : K := if m₃ then -1 else 1
  ![1, a, b, c, a * b, a * c, b * c, a * b * c]

/-- The trivial character is the constant `1`. Project-local. -/
theorem charVec_fff : charVec (K := K) false false false = 1 := by
  ext j; fin_cases j <;> simp [charVec]

/-- The character of the mask `111` is the checkerboard character. Project-local. -/
theorem charVec_ttt : charVec (K := K) true true true = checkerboard := by
  ext j; fin_cases j <;> simp [charVec, checkerboard]

/-- Multiplying a character by the checkerboard complements its mask. Project-local. -/
theorem charVec_not (m₁ m₂ m₃ : Bool) :
    charVec (K := K) (!m₁) (!m₂) (!m₃) = fun j ↦ charVec m₁ m₂ m₃ j * checkerboard j := by
  ext j; cases m₁ <;> cases m₂ <;> cases m₃ <;> fin_cases j <;> simp [charVec, checkerboard]

/-- The trivial twist is the identity. Project-local. -/
theorem twist_one (Q : (Fin 8 → K) → K) : twist 1 Q = Q := by
  funext f; simp [twist]

/-- **A regular disagreeing datum excludes generic agreement**: over an infinite field, if
`Q` is multi-affine and some datum is eight-slope regular for `Q` but does not agree, then
`¬ GenericAgree Q`. Project-local. -/
theorem not_genericAgree_of_regular_disagree [Infinite K] {Q : (Fin 8 → K) → K}
    (hQ : MultiAffine Q) (v : Initial K) (hr : v.EightSlopeRegular Q) (hne : ¬ v.Agree Q) :
    ¬ GenericAgree Q := by
  intro h
  obtain ⟨z, rfl⟩ := initialOfCoords_surjective v
  have hG : MvPolynomial.eval z (regPoly Q) ≠ 0 := (eval_regPoly_ne_zero_iff hQ z).mpr hr
  exact hne ((agree_iff_cross_eval hQ hG).mpr (cross_eval_eq_zero_of_genericAgree hQ h z))

/-- **Parity pairing of twists**: over an infinite field, for multi-affine `Q` with
`Q (-f) = ε Q f`, `ε ≠ 0`, and any `χ`, the twists by `χ · checkerboard` and by `χ` have
generic agreement together. Project-local. -/
theorem genericAgree_twist_mul_checkerboard_iff [Infinite K] {Q : (Fin 8 → K) → K} {ε : K}
    (hQ : MultiAffine Q) (hε : ε ≠ 0) (hodd : ∀ f, Q (fun j ↦ -f j) = ε * Q f)
    (χ : Fin 8 → K) :
    GenericAgree (twist (fun j ↦ χ j * checkerboard j) Q) ↔ GenericAgree (twist χ Q) := by
  have hR : ∀ f, twist χ Q (fun j ↦ -f j) = ε * twist χ Q f := fun f ↦ by
    simp only [twist, mul_neg]; exact hodd _
  have he : twist (fun j ↦ χ j * checkerboard j) Q = twist checkerboard (twist χ Q) := by
    funext f; simp only [twist]; congr 1; ext j; ring
  rw [he]
  exact genericAgree_parityTwist_iff (multiAffine_twist χ hQ) hε hR

end Characters

end IntegrableSystems.CubeType
