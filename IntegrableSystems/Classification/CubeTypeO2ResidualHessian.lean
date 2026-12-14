module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic

/-!
# The four-cubic Hessian split in the zero-gradient R-ds branch

The scalar algebra in `docs/conjectures/o2-rds-astra.md` §§35.2, 36 and 42.3.
The field elements may belong to the function field of generic level parameters.
No algebraic closure or characteristic assumption is used in the scalar alternatives.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ResidualHessian

variable {K : Type*} [Field K]

/-- The four cubic tests from equation (35.3). -/
def FlatnessCubicsZero (a b c d : K) : Prop :=
  (a + b) * (c + d) * (a + b + c + d) = 0 ∧
  b * (b + d) * (a + b) = 0 ∧
  b * (b + d) * (a + c) = 0 ∧
  a * c * (a + c) = 0

/-- The exceptional Hessian locus forced by the five determinant coefficients of §42.3. -/
def Exceptional (a b c d : K) : Prop :=
  (a = 0 ∧ b = 0) ∨ (a + c = 0 ∧ b + d = 0) ∨
    (a + b = 0 ∧ c = b ∧ d = 0)

/-- Five scalar coefficient equations suffice to force the complete exceptional locus. -/
theorem exceptional_of_five_coefficients {a b c d : K}
    (h1 : a ^ 3 * (a + c) = 0) (h2 : b ^ 2 * c * (a + c) = 0)
    (h3 : b ^ 2 * (a + b) * (b + d) = 0)
    (h4 : a * d ^ 2 * (b + d) = 0)
    (h5 : (a + b) * (a * d ^ 2 + b ^ 2 * c) = 0) : Exceptional a b c d := by
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · exact Or.inl ⟨ha, hb⟩
    · have hc : c = 0 := by
        simpa [ha, mul_eq_zero, hb] using h2
      have hbd : b + d = 0 := by
        simpa [ha, mul_eq_zero, hb] using h3
      exact Or.inr (Or.inl ⟨by simp [ha, hc], hbd⟩)
  · have hac : a + c = 0 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 3 ha)
    by_cases hbd : b + d = 0
    · exact Or.inr (Or.inl ⟨hac, hbd⟩)
    · have hd : d = 0 := by
        simpa [mul_eq_zero, ha, hbd] using h4
      have hb : b ≠ 0 := by simpa [hd] using hbd
      have hc : c ≠ 0 := by
        intro hc
        exact ha (by simpa [hc] using hac)
      have hab : a + b = 0 := by
        simpa [hd, mul_eq_zero, hb, hc] using h5
      exact Or.inr (Or.inr ⟨hab, by linear_combination hac - hab, hd⟩)

/-- Every exceptional Hessian annihilates all four flatness cubics. -/
theorem flatnessCubicsZero_of_exceptional {a b c d : K} (h : Exceptional a b c d) :
    FlatnessCubicsZero a b c d := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hac, hbd⟩ | ⟨hab, hcb, rfl⟩
  · simp [FlatnessCubicsZero]
  · have hc : c = -a := by linear_combination hac
    have hd : d = -b := by linear_combination hbd
    subst c d
    simp [FlatnessCubicsZero]
  · have ha : a = -b := by linear_combination hab
    subst a c
    simp [FlatnessCubicsZero]

/-- The branches removed by the preceding rule-level factor exclusions in §36. -/
def ExcludedShape (a b c d : K) : Prop :=
  (a = 0 ∧ b = 0) ∨ (a + c = 0 ∧ b + d = 0) ∨ (b = 0 ∧ c = 0 ∧ d = 0)

/-- The five surviving Hessian shapes, written without choosing a projective scale. -/
def ReducedShape (a b c d : K) : Prop :=
  (b ≠ 0 ∧ a = -b ∧ c = b ∧ b + d ≠ 0) ∨
  (a ≠ 0 ∧ b = 0 ∧ c = 0 ∧ d = -a) ∨
  (a ≠ 0 ∧ b = 0 ∧ c = -a ∧ d = a) ∨
  (b ≠ 0 ∧ a = 0 ∧ c = b ∧ d = -b) ∨
  (b ≠ 0 ∧ a = -b ∧ c = 0 ∧ d = -b)

/-- The four cubics give an exhaustive field-valued classification, including the branches
that must still be excluded using the original cube rule. -/
theorem excluded_or_reduced_of_cubics {a b c d : K} (h : FlatnessCubicsZero a b c d) :
    ExcludedShape a b c d ∨ ReducedShape a b c d := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  by_cases hb : b = 0
  · by_cases ha : a = 0
    · exact Or.inl (Or.inl ⟨ha, hb⟩)
    · have hc : c = 0 ∨ a + c = 0 := by simpa [mul_eq_zero, ha] using h4
      rcases hc with hc | hac
      · have hd : d = 0 ∨ a + d = 0 := by
          simpa [hb, hc, mul_eq_zero, ha] using h1
        rcases hd with hd | had
        · exact Or.inl (Or.inr (Or.inr ⟨hb, hc, hd⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨ha, hb, hc, by linear_combination had⟩))
      · have hc : c = -a := by linear_combination hac
        have hd : -a + d = 0 ∨ d = 0 := by
          simpa [hb, hc, mul_eq_zero, ha] using h1
        rcases hd with had | hd
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hb, hc,
            by linear_combination had⟩)))
        · exact Or.inl (Or.inr (Or.inl ⟨hac, by simp [hb, hd]⟩))
  · by_cases hbd : b + d = 0
    · by_cases hac : a + c = 0
      · exact Or.inl (Or.inr (Or.inl ⟨hac, hbd⟩))
      · have hd : d = -b := by linear_combination hbd
        have hac0 : a = 0 ∨ c = 0 := by simpa [mul_eq_zero, hac] using h4
        rcases hac0 with ha | hc
        · have hc : c ≠ 0 := by simpa [ha] using hac
          have heq : b * (c - b) * c = 0 := by
            rw [ha, hd] at h1
            linear_combination h1
          have hcb : c = b := sub_eq_zero.mp (by simpa [mul_eq_zero, hb, hc] using heq)
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, ha, hcb, hd⟩))))
        · have ha : a ≠ 0 := by simpa [hc] using hac
          have heq : (a + b) * (-b) * a = 0 := by
            rw [hc, hd] at h1
            linear_combination h1
          have hab : a + b = 0 := by simpa [mul_eq_zero, hb, ha] using heq
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hb,
            by linear_combination hab, hc, hd⟩))))
    · have hab : a + b = 0 := by simpa [mul_eq_zero, hb, hbd] using h2
      have hac : a + c = 0 := by simpa [mul_eq_zero, hb, hbd] using h3
      exact Or.inr (Or.inl ⟨hb, by linear_combination hab,
        by linear_combination hac - hab, hbd⟩)

/-- The three-by-three coefficient matrices of the normal quadratic fibres in §35.2. -/
def fiberMatrix (a b c d : K) : Fin 4 → Matrix (Fin 3) (Fin 3) K :=
  ![!![-(c + d), a + b + c + d, 0;
       -(c + d), 0, a + b + c + d;
       0, -(c + d), a + b + c + d],
    !![b, -(b + d), 0; b, 0, -(b + d); 0, -(c + d), a + b + c + d],
    !![a, c, 0; b, 0, -(b + d); 0, b, -(b + d)],
    !![a, c, 0; a, 0, c; 0, a, c]]

/-- The determinants are precisely `F1, F2, F3, -F4`, with their exact signs. -/
theorem det_fiberMatrix (a b c d : K) (i : Fin 4) :
    (fiberMatrix a b c d i).det =
      ![(a + b) * (c + d) * (a + b + c + d),
        b * (b + d) * (a + b), b * (b + d) * (a + c), -a * c * (a + c)] i := by
  fin_cases i <;> simp [fiberMatrix, Matrix.det_fin_three] <;> ring

end IntegrableSystems.CubeType.O2ResidualHessian
