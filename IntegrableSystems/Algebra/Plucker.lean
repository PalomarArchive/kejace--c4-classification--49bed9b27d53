module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

/-!
# Rank-two Plücker relations

The four-index relations underlying dKP and the general heavenly hierarchy.
This file separates polynomial relations, decomposability, and a nonzero pivot.
It makes no differential compatibility or discrete cube-completion claim.
-/

@[expose] public section

namespace IntegrableSystems.Plucker

variable {ι K : Type*}

section Ring

variable [CommRing K]

/-- The four-by-four Pfaffian expression in ordered indices. -/
def pfaffian (ω : ι → ι → K) (i j k l : ι) : K :=
  ω i j * ω k l - ω i k * ω j l + ω i l * ω j k

/-- All four-index Plücker relations, including repeated indices. -/
def Relations (ω : ι → ι → K) : Prop := ∀ i j k l, pfaffian ω i j k l = 0

/-- The coefficient matrix of a decomposable alternating two-form. -/
def wedge (r s : ι → K) (i j : ι) : K := r i * s j - r j * s i

theorem wedge_relations (r s : ι → K) : Relations (wedge r s) := by
  unfold Relations pfaffian wedge
  intros
  ring

@[simp]
theorem wedge_self (r s : ι → K) (i : ι) : wedge r s i i = 0 := sub_self _

theorem wedge_skew (r s : ι → K) (i j : ι) : wedge r s i j = -wedge r s j i := by
  simp [wedge, neg_sub]

end Ring

section Field

variable [Field K]

/-- A nonzero pivot determines every coefficient by a Plücker relation. -/
theorem pivot_formula {ω : ι → ι → K} (h : Relations ω) {a b : ι}
    (hab : ω a b ≠ 0) (i j : ι) :
    ω i j = (ω a i * ω b j - ω a j * ω b i) / ω a b := by
  have hp := h a b i j
  unfold pfaffian at hp
  rw [eq_div_iff hab]
  linear_combination hp

/-- Constructive decomposition on a specified nonzero-pivot chart. -/
theorem eq_wedge_of_relations {ω : ι → ι → K} (h : Relations ω) {a b : ι}
    (hab : ω a b ≠ 0) :
    ω = wedge (ω a) (fun i ↦ ω b i / ω a b) := by
  funext i j
  rw [pivot_formula h hab i j]
  simp only [wedge, sub_div, mul_div_assoc]

/-- Including the zero stratum, the Plücker relations characterize decomposability. -/
theorem relations_iff_decomposable (ω : ι → ι → K) :
    Relations ω ↔ ∃ r s : ι → K, ω = wedge r s := by
  classical
  constructor
  · intro h
    by_cases hz : ∀ i j, ω i j = 0
    · exact ⟨0, 0, funext fun i ↦ funext fun j ↦ by simpa [wedge] using hz i j⟩
    · push Not at hz
      obtain ⟨a, b, hab⟩ := hz
      exact ⟨ω a, (fun i ↦ ω b i / ω a b), eq_wedge_of_relations h hab⟩
  · rintro ⟨r, s, rfl⟩
    exact wedge_relations r s

/-- A decomposable coefficient matrix factors through a two-dimensional space. -/
theorem wedge_eq_mul (r s : ι → K) :
    wedge r s = Matrix.of (fun i ↦ ![r i, -s i]) *
      Matrix.of (![s, r] : Matrix (Fin 2) ι K) := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_two, wedge, sub_eq_add_neg, mul_comm]

/-- The two-dimensional factorization gives the expected rank upper bound. -/
theorem rank_wedge_le_two [Fintype ι] (r s : ι → K) :
    Matrix.rank (wedge r s) ≤ 2 := by
  rw [wedge_eq_mul]
  exact (Matrix.rank_mul_le_left _ _).trans (by simpa using
    (Matrix.rank_le_card_width (Matrix.of fun i ↦ ![r i, -s i])))

/-- The pivot minor is the square of the alternating coefficient. -/
theorem pivot_minor_det (r s : ι → K) (a b : ι) :
    Matrix.det (Matrix.submatrix (wedge r s) ![a, b] ![a, b]) =
      (wedge r s a b) ^ 2 := by
  simp [Matrix.det_fin_two, Matrix.submatrix, wedge]
  ring

/-- A nonzero decomposable alternating matrix has rank exactly two. -/
theorem rank_wedge_eq_two [Fintype ι] (r s : ι → K) {a b : ι}
    (hab : wedge r s a b ≠ 0) : Matrix.rank (wedge r s) = 2 := by
  have hd : Matrix.det (Matrix.submatrix (wedge r s) ![a, b] ![a, b]) ≠ 0 := by
    rw [pivot_minor_det]
    exact pow_ne_zero 2 hab
  have hm := Matrix.rank_of_det_ne_zero hd
  have hl := Matrix.rank_submatrix_le (wedge r s) ![a, b] ![a, b]
  have h2 : 2 ≤ Matrix.rank (wedge r s) := by
    simpa only [hm, Fintype.card_fin] using hl
  exact le_antisymm (rank_wedge_le_two r s) h2

/-- Plücker relations plus a nonzero pivot imply rank two, over any field. -/
theorem rank_eq_two [Fintype ι] {ω : ι → ι → K} (h : Relations ω) {a b : ι}
    (hab : ω a b ≠ 0) : Matrix.rank ω = 2 := by
  obtain ⟨r, s, rfl⟩ := (relations_iff_decomposable ω).mp h
  exact rank_wedge_eq_two r s hab

end Field

end IntegrableSystems.Plucker
