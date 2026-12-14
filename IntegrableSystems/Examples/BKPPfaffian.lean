module

public import IntegrableSystems.Algebra.Pfaffian
public import IntegrableSystems.Examples.BKPCube

/-!
# A finite Pfaffian realization of the BKP cube

The six-index condensation identity supplies eight actual Pfaffians satisfying
the library's BKP equation. This is a local algebraic solution family, not a
global tau function or a new cube-consistency theorem.
-/

@[expose] public section

namespace IntegrableSystems.BKP.PfaffianSolution

open IntegrableSystems.Pfaffian

variable {K : Type*}

section Ring

variable [CommRing K]

/-- The pivot, six bordered minors and ambient Pfaffian occupy the eight cube sites. -/
def cubeField (A : Matrix (Fin 6) (Fin 6) K) : Configuration (Cube.Vertex 3) K :=
  fun v ↦ match v 0, v 1, v 2 with
    | false, false, false => minor A ![0, 1]
    | true, false, false => minor A ![0, 1, 2, 3]
    | false, true, false => minor A ![0, 1, 2, 4]
    | false, false, true => minor A ![0, 1, 2, 5]
    | true, true, false => minor A ![0, 1, 3, 4]
    | true, false, true => minor A ![0, 1, 3, 5]
    | false, true, true => minor A ![0, 1, 4, 5]
    | true, true, true => pfaffian A

/-- Pfaffian condensation is precisely the eight-vertex BKP polynomial. -/
theorem cube_polynomial (A : Matrix (Fin 6) (Fin 6) K) :
    cubeField A ![false, false, false] * cubeField A ![true, true, true] -
      cubeField A ![true, false, false] * cubeField A ![false, true, true] +
      cubeField A ![false, true, false] * cubeField A ![true, false, true] -
      cubeField A ![false, false, true] * cubeField A ![true, true, false] = 0 := by
  simp only [cubeField, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have h₀ : minor A ![0, 1] = A 0 1 := by rw [minor, pfaffian_two]; rfl
  rw [h₀]
  linear_combination condensation_six A

end Ring

section Field

variable [Field K]

/-- The Pfaffian assignment solves the existing indexed BKP equation. -/
theorem cube_equation (A : Matrix (Fin 6) (Fin 6) K) (p : Fin 3 → Unit) :
    BKP.cubeEquation p (cubeField A) := cube_polynomial A

/-- An explicit block-diagonal alternating matrix realizing the seven prescribed fields.

The pivot block has entry `x = f(000)`. The tail's six upper entries are the
six adjacent cube fields divided by `x`. Realization is asserted only when `x ≠ 0`.
This construction is a finite consequence of condensation, not a global tau formula.
-/
def realizingMatrix (f : Configuration (Cube.Vertex 3) K) : Matrix (Fin 6) (Fin 6) K :=
  let x := f ![false, false, false]
  ![![0, x, 0, 0, 0, 0],
    ![-x, 0, 0, 0, 0, 0],
    ![0, 0, 0, f ![true, false, false] / x,
      f ![false, true, false] / x, f ![false, false, true] / x],
    ![0, 0, -(f ![true, false, false] / x), 0,
      f ![true, true, false] / x, f ![true, false, true] / x],
    ![0, 0, -(f ![false, true, false] / x), -(f ![true, true, false] / x),
      0, f ![false, true, true] / x],
    ![0, 0, -(f ![false, false, true] / x), -(f ![true, false, true] / x),
      -(f ![false, true, true] / x), 0]]

/-- The diagonal is zero even in characteristic two. -/
theorem realizingMatrix_diag (f : Configuration (Cube.Vertex 3) K) (i : Fin 6) :
    realizingMatrix f i i = 0 := by
  fin_cases i <;> simp [realizingMatrix]

theorem realizingMatrix_skew (f : Configuration (Cube.Vertex 3) K) (i j : Fin 6) :
    realizingMatrix f i j = -realizingMatrix f j i := by
  fin_cases i <;> fin_cases j <;> simp [realizingMatrix]

/-- The Pfaffian pivot is exactly the cube's base value. -/
theorem realizingMatrix_pivot (f : Configuration (Cube.Vertex 3) K) :
    realizingMatrix f 0 1 = f ![false, false, false] := rfl

/-- The seven prescribed Pfaffians recover their actual indexed cube values. -/
theorem realizingMatrix_prescribed (f : Configuration (Cube.Vertex 3) K)
    (hx : f ![false, false, false] ≠ 0) (v : Cube.Vertex 3)
    (hv : v ≠ ![true, true, true]) : cubeField (realizingMatrix f) v = f v := by
  obtain ⟨b₀, b₁, b₂, rfl⟩ : ∃ b₀ b₁ b₂, v = ![b₀, b₁, b₂] :=
    ⟨v 0, v 1, v 2, by ext i; fin_cases i <;> rfl⟩
  cases b₀ <;> cases b₁ <;> cases b₂
  all_goals simp_all [cubeField, minor, pfaffian_four, pfaffian_two,
    Plucker.pfaffian, Matrix.submatrix, realizingMatrix, mul_div_cancel₀]

/-- Every BKP cube with nonzero base is recovered by the explicit alternating matrix.

The top field is identified using the existing BKP completion theorem, after
condensation and the seven prescribed minor evaluations determine its equation.
-/
theorem cubeField_realizingMatrix (p : Fin 3 → Unit)
    (f : Configuration (Cube.Vertex 3) K) (hx : f ![false, false, false] ≠ 0)
    (hf : BKP.cubeEquation p f) : cubeField (realizingMatrix f) = f := by
  have h₀ := realizingMatrix_prescribed f hx ![false, false, false] (by decide)
  have h₁ := realizingMatrix_prescribed f hx ![true, false, false] (by decide)
  have h₂ := realizingMatrix_prescribed f hx ![false, true, false] (by decide)
  have h₃ := realizingMatrix_prescribed f hx ![false, false, true] (by decide)
  have h₁₂ := realizingMatrix_prescribed f hx ![true, true, false] (by decide)
  have h₁₃ := realizingMatrix_prescribed f hx ![true, false, true] (by decide)
  have h₂₃ := realizingMatrix_prescribed f hx ![false, true, true] (by decide)
  have hg := cube_polynomial (realizingMatrix f)
  rw [h₀, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃] at hg
  have htop : cubeField (realizingMatrix f) ![true, true, true] =
      f ![true, true, true] :=
    ((BKP.equation_iff _ _ _ _ _ _ _ _ hx).mp hg).trans
      ((BKP.equation_iff _ _ _ _ _ _ _ _ hx).mp hf).symm
  funext v
  by_cases hv : v = ![true, true, true]
  · simpa only [hv] using htop
  · exact realizingMatrix_prescribed f hx v hv

/-- On the nonzero-base chart, BKP is exactly the image of alternating six-by-six
matrices under the specified Pfaffian assignment. No other vertex must be nonzero.
-/
theorem cube_equation_iff_pfaffian_realization (p : Fin 3 → Unit)
    (f : Configuration (Cube.Vertex 3) K) (hx : f ![false, false, false] ≠ 0) :
    BKP.cubeEquation p f ↔
      ∃ A : Matrix (Fin 6) (Fin 6) K,
        (∀ i, A i i = 0) ∧ (∀ i j, A i j = -A j i) ∧
          A 0 1 ≠ 0 ∧ cubeField A = f := by
  constructor
  · intro hf
    exact ⟨realizingMatrix f, realizingMatrix_diag f, realizingMatrix_skew f,
      hx, cubeField_realizingMatrix p f hx hf⟩
  · rintro ⟨A, _, _, _, hA⟩
    rw [← hA]
    exact cube_equation A p

end Field

end IntegrableSystems.BKP.PfaffianSolution
