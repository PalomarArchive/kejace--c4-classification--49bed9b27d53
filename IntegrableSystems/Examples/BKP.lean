module

public import IntegrableSystems.Cube.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination

/-!
# The bilinear cube equation (discrete BKP)

Bobenko–Suris, §6.16.2, equation (6.141), Theorem 6.45.
This is a three-dimensional equation tested on a four-dimensional cube.
It is not an essentially four-dimensional system.
-/

@[expose] public section

namespace IntegrableSystems.BKP

variable {K : Type*} [Field K]

/-- Solve `x*x₁₂₃ - x₁*x₂₃ + x₂*x₁₃ - x₃*x₁₂ = 0` for the last vertex. -/
def update (x x₁ x₂ x₃ x₁₂ x₁₃ x₂₃ : K) : K :=
  (x₁ * x₂₃ - x₂ * x₁₃ + x₃ * x₁₂) / x

/-- The update is equivalent to the polynomial face equation when the base is nonzero. -/
theorem equation_iff (x x₁ x₂ x₃ x₁₂ x₁₃ x₂₃ y : K) (h : x ≠ 0) :
    x * y - x₁ * x₂₃ + x₂ * x₁₃ - x₃ * x₁₂ = 0 ↔
      y = update x x₁ x₂ x₃ x₁₂ x₁₃ x₂₃ := by
  rw [update, eq_div_iff_mul_eq h]
  constructor <;> intro hy <;> linear_combination hy

/-- The eleven independent initial vertex values for a 4D consistency test. -/
abbrev Data (K : Type*) := Cube.InitialData 3 K

namespace Data

variable (d : Data K)

abbrev x : K := d ⟨![false, false, false, false], by decide⟩
abbrev x₁ : K := d ⟨![true, false, false, false], by decide⟩
abbrev x₂ : K := d ⟨![false, true, false, false], by decide⟩
abbrev x₃ : K := d ⟨![false, false, true, false], by decide⟩
abbrev x₄ : K := d ⟨![false, false, false, true], by decide⟩
abbrev x₁₂ : K := d ⟨![true, true, false, false], by decide⟩
abbrev x₁₃ : K := d ⟨![true, false, true, false], by decide⟩
abbrev x₁₄ : K := d ⟨![true, false, false, true], by decide⟩
abbrev x₂₃ : K := d ⟨![false, true, true, false], by decide⟩
abbrev x₂₄ : K := d ⟨![false, true, false, true], by decide⟩
abbrev x₃₄ : K := d ⟨![false, false, true, true], by decide⟩

/-- Supply the eleven independent values as coordinates of the indexed initial field. -/
def ofValues (x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ : K) : Data K := fun v ↦
  if v.val 0 then
    if v.val 1 then x₁₂
    else if v.val 2 then x₁₃
    else if v.val 3 then x₁₄ else x₁
  else
    if v.val 1 then
      if v.val 2 then x₂₃ else if v.val 3 then x₂₄ else x₂
    else
      if v.val 2 then if v.val 3 then x₃₄ else x₃
      else if v.val 3 then x₄ else x

omit [Field K] in
/-- Agreement on the eleven named coordinates determines the whole initial field. -/
@[ext]
theorem ext {d e : Data K} (h0 : d.x = e.x) (h1 : d.x₁ = e.x₁)
    (h2 : d.x₂ = e.x₂) (h3 : d.x₃ = e.x₃) (h4 : d.x₄ = e.x₄)
    (h12 : d.x₁₂ = e.x₁₂) (h13 : d.x₁₃ = e.x₁₃) (h14 : d.x₁₄ = e.x₁₄)
    (h23 : d.x₂₃ = e.x₂₃) (h24 : d.x₂₄ = e.x₂₄) (h34 : d.x₃₄ = e.x₃₄) :
    d = e := by
  funext ⟨v, hv⟩
  obtain ⟨b₀, b₁, b₂, b₃, rfl⟩ : ∃ b₀ b₁ b₂ b₃, v = ![b₀, b₁, b₂, b₃] :=
    ⟨v 0, v 1, v 2, v 3, by ext i; fin_cases i <;> rfl⟩
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;>
    simp_all [x, x₁, x₂, x₃, x₄, x₁₂, x₁₃, x₁₄, x₂₃, x₂₄, x₃₄]
  all_goals exact False.elim (absurd hv (by decide))

omit [Field K] in
/-- Reading and then supplying the eleven coordinates preserves the indexed initial field. -/
@[simp]
theorem ofValues_coordinates (d : Data K) :
    ofValues d.x d.x₁ d.x₂ d.x₃ d.x₄ d.x₁₂ d.x₁₃ d.x₁₄ d.x₂₃ d.x₂₄ d.x₃₄ = d := by
  apply ext <;> rfl

def x₁₂₃ : K := update d.x d.x₁ d.x₂ d.x₃ d.x₁₂ d.x₁₃ d.x₂₃
def x₁₂₄ : K := update d.x d.x₁ d.x₂ d.x₄ d.x₁₂ d.x₁₄ d.x₂₄
def x₁₃₄ : K := update d.x d.x₁ d.x₃ d.x₄ d.x₁₃ d.x₁₄ d.x₃₄
def x₂₃₄ : K := update d.x d.x₂ d.x₃ d.x₄ d.x₂₃ d.x₂₄ d.x₃₄

def top₁ : K := update d.x₁ d.x₁₂ d.x₁₃ d.x₁₄ d.x₁₂₃ d.x₁₂₄ d.x₁₃₄
def top₂ : K := update d.x₂ d.x₁₂ d.x₂₃ d.x₂₄ d.x₁₂₃ d.x₁₂₄ d.x₂₃₄
def top₃ : K := update d.x₃ d.x₁₃ d.x₂₃ d.x₃₄ d.x₁₂₃ d.x₁₃₄ d.x₂₃₄
def top₄ : K := update d.x₄ d.x₁₄ d.x₂₄ d.x₃₄ d.x₁₂₄ d.x₁₃₄ d.x₂₃₄

/-- The common top value; the last product is `x₁₄*x₂₃`. -/
def commonTop : K := (d.x₁₂ * d.x₃₄ - d.x₁₃ * d.x₂₄ + d.x₁₄ * d.x₂₃) / d.x

end Data

/-- All four evaluations agree on the domain where their denominators are nonzero. -/
theorem consistent (d : Data K) (h0 : d.x ≠ 0) (h1 : d.x₁ ≠ 0)
    (h2 : d.x₂ ≠ 0) (h3 : d.x₃ ≠ 0) (h4 : d.x₄ ≠ 0) :
    d.top₁ = d.commonTop ∧ d.top₂ = d.commonTop ∧
      d.top₃ = d.commonTop ∧ d.top₄ = d.commonTop := by
  dsimp [Data.top₁, Data.top₂, Data.top₃, Data.top₄, Data.commonTop,
    Data.x₁₂₃, Data.x₁₂₄, Data.x₁₃₄, Data.x₂₃₄, update]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals field_simp
  all_goals ring

/-- All five denominators in the consistency calculation equal one in this example. -/
def sample : Data ℚ := Data.ofValues 1 1 1 1 1 1 2 3 4 5 6

/-- A checkable discrepancy with equation (6.142) as printed in the supplied scan. -/
theorem printed_formula_fails :
    sample.x * sample.top₁ - sample.x₁₂ * sample.x₃₄ + sample.x₁₃ * sample.x₂₄ -
      sample.x₂₃ * sample.x₃₄ ≠ 0 := by
  norm_num [sample, Data.ofValues, Data.top₁, Data.x₁₂₃, Data.x₁₂₄, Data.x₁₃₄, update]

/-- Solve the variant with all four polynomial terms positive. -/
def allPlusUpdate (x x₁ x₂ x₃ x₁₂ x₁₃ x₂₃ : K) : K :=
  -(x₁ * x₂₃ + x₂ * x₁₃ + x₃ * x₁₂) / x

def allPlusTop₁ (d : Data K) : K :=
  allPlusUpdate d.x₁ d.x₁₂ d.x₁₃ d.x₁₄
    (allPlusUpdate d.x d.x₁ d.x₂ d.x₃ d.x₁₂ d.x₁₃ d.x₂₃)
    (allPlusUpdate d.x d.x₁ d.x₂ d.x₄ d.x₁₂ d.x₁₄ d.x₂₄)
    (allPlusUpdate d.x d.x₁ d.x₃ d.x₄ d.x₁₃ d.x₁₄ d.x₃₄)

def allPlusTop₂ (d : Data K) : K :=
  allPlusUpdate d.x₂ d.x₁₂ d.x₂₃ d.x₂₄
    (allPlusUpdate d.x d.x₁ d.x₂ d.x₃ d.x₁₂ d.x₁₃ d.x₂₃)
    (allPlusUpdate d.x d.x₁ d.x₂ d.x₄ d.x₁₂ d.x₁₄ d.x₂₄)
    (allPlusUpdate d.x d.x₂ d.x₃ d.x₄ d.x₂₃ d.x₂₄ d.x₃₄)

/-- Exact nonsingular counterexample to the all-plus variant, as discussed on p. 278.

The two computations give 50 and 86. Every denominator used is one.
-/
theorem allPlus_inconsistent_sample : allPlusTop₁ sample ≠ allPlusTop₂ sample := by
  norm_num [sample, Data.ofValues, allPlusTop₁, allPlusTop₂, allPlusUpdate]

end IntegrableSystems.BKP
