module

public import IntegrableSystems.Classification.CubeTypeO2ResidualPivot
public import IntegrableSystems.Classification.CubeTypeO2W2Mob

/-!
# Literal alternating D1 family (40.1) and exact symbolic identities (§§27, 39.4, 40)

Notes: `docs/conjectures/o2-rds-astra.md` §§27, 28.1, 39.4, and 40; exact symbolic reference
`scripts/cas/o2-rds-astra/verify_d1_global_family.py`.

This module defines the literal parameterized alternating D1 cube rule (40.1):
```
R = ∑_{i,j=0}^2 M_{ij} E_i(L) E_j(U) + N₀₁ F₀(L) F₁(U) + N₁₀ F₁(L) F₀(U),
L = (X₁, X₂, X₃, κ⁻¹ (X₇ - c)),   U = (κ X₀ + c, X₄, X₅, X₆),   κ ≠ 0,
```
with arbitrary `3 × 3` matrix `M`, coupling constants `N₀₁, N₁₀`, and linear exit parameters
`κ, c`, and proves all exact polynomial identities needed for §40:

* `polyMA_d1Rule`: `d1Rule M N01 N10 κ c` is multiaffine (`PolyMA`).
* `rename_gen_two_d1Rule`: ordered direction reversal `Symmetry.gen 2` (`1 ↔ 3, 4 ↔ 6`)
  exchanges `N₀₁` and `N₁₀`: `rename (Symmetry.gen 2) (d1Rule M N01 N10 κ c) = d1Rule M N10 N01 κ c`.
* `upper_pencil_zero`, `upper_pivot_zero`, `upper_const_zero`: the entire first and second
  upper pencils vanish identically on the 8-parameter singular family of §40.
* `lower134_root`, `lower134_pivot`, `lower234_root`, `lower234_pivot`: exact lower roots
  `Y(a), Y(b)` and pivots `-(Y(x) - s) m(r, tⱼ) / κ` for cubes `134` and `234`.
* `twoPlusTwo_lower123_root`, `twoPlusTwo_lower123_pivot`, `twoPlusTwo_lower123_pderiv`:
  exact root `Y(r)`, pivot, and all 7 partial derivatives (40.3) at `(x, p, p, r, q, t, t, Y(r))`.
* `twoPlusTwo_lower134_root`, `twoPlusTwo_lower134_pivot`, `twoPlusTwo_lower134_pderiv`:
  exact root `Y(p)`, pivot, and all 7 partial derivatives (40.3) at `(x, p, r, r, t, t, s, Y(p))`.
* `uncoupled_ternary_restriction`: when `N₀₁ = N₁₀ = 0`, restriction to `X₅ = X₆ = t` factors
  as `(Y(x) - q) · Q_t(L)`.
* `exists_twoPlusTwo_generic_point`: in characteristic zero, `M ≠ 0` and `κ ≠ 0` supply a
  point `(x, p, r, q, t, s) ∈ K⁶` where `m(p, t) ≠ 0`, `m(r, t) ≠ 0`, `p ≠ r`,
  `κ x + c ≠ q`, and `κ x + c ≠ s`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ResidualD1

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2ResidualPivot
open IntegrableSystems.CubeType.O2ConjS2

noncomputable section

/-! ## Section 1: Four-tuple forms `E, F`, biquadratic `m`, and literal rule (40.1) -/

section Forms

variable {A : Type*} [CommRing A]

/-- First alternating four-point form `E₀(z) = z₀ - z₁ + z₂ - z₃`. -/
def E0 (z0 z1 z2 z3 : A) : A := z0 - z1 + z2 - z3

/-- Second alternating four-point form `E₁(z) = z₀ z₂ - z₁ z₃`. -/
def E1 (z0 z1 z2 z3 : A) : A := z0 * z2 - z1 * z3

/-- Third alternating four-point form `E₂(z) = z₀ z₁ z₂ - z₀ z₁ z₃ + z₀ z₂ z₃ - z₁ z₂ z₃`. -/
def E2 (z0 z1 z2 z3 : A) : A := z0 * z1 * z2 - z0 * z1 * z3 + z0 * z2 * z3 - z1 * z2 * z3

/-- Vector `(E₀, E₁, E₂)` indexed by `Fin 3`. -/
def Evec : Fin 3 → A → A → A → A → A
  | 0 => E0
  | 1 => E1
  | 2 => E2

/-- First double-diagonal form `F₀(z) = (z₀ - z₁)(z₂ - z₃)`. -/
def F0 (z0 z1 z2 z3 : A) : A := (z0 - z1) * (z2 - z3)

/-- Second double-diagonal form `F₁(z) = (z₀ - z₃)(z₁ - z₂)`. -/
def F1 (z0 z1 z2 z3 : A) : A := (z0 - z3) * (z1 - z2)

/-- The biquadratic `m(p, q) = (1, p, p²) M (1, q, q²)ᵀ` in any `K`-algebra `A`. -/
def mEval {K : Type*} [CommRing K] [Algebra K A] (M : Fin 3 → Fin 3 → K) (p q : A) : A :=
  ∑ i : Fin 3, ∑ j : Fin 3, algebraMap K A (M i j) * p ^ i.val * q ^ j.val

@[simp]
theorem map_Evec {B F : Type*} [CommRing B] [FunLike F A B] [RingHomClass F A B]
    (f : F) (i : Fin 3) (z0 z1 z2 z3 : A) :
    f (Evec i z0 z1 z2 z3) = Evec i (f z0) (f z1) (f z2) (f z3) := by
  fin_cases i <;> simp [Evec, E0, E1, E2]

@[simp]
theorem map_F0 {B F : Type*} [CommRing B] [FunLike F A B] [RingHomClass F A B]
    (f : F) (z0 z1 z2 z3 : A) :
    f (F0 z0 z1 z2 z3) = F0 (f z0) (f z1) (f z2) (f z3) := by
  simp [F0]

@[simp]
theorem map_F1 {B F : Type*} [CommRing B] [FunLike F A B] [RingHomClass F A B]
    (f : F) (z0 z1 z2 z3 : A) :
    f (F1 z0 z1 z2 z3) = F1 (f z0) (f z1) (f z2) (f z3) := by
  simp [F1]

end Forms

variable {K : Type*} [Field K]

/-- The literal parameterized alternating D1 cube rule (40.1) in `MvPolynomial (Fin 8) K`:
`L = (X₁, X₂, X₃, κ⁻¹ (X₇ - c))`, `U = (κ X₀ + c, X₄, X₅, X₆)`. -/
def d1Rule (M : Fin 3 → Fin 3 → K) (N01 N10 κ c : K) : MvPolynomial (Fin 8) K :=
  (∑ i : Fin 3, ∑ j : Fin 3,
    C (M i j) * Evec i (X 1) (X 2) (X 3) (C κ⁻¹ * (X 7 - C c)) *
      Evec j (C κ * X 0 + C c) (X 4) (X 5) (X 6)) +
  C N01 * F0 (X 1) (X 2) (X 3) (C κ⁻¹ * (X 7 - C c)) *
    F1 (C κ * X 0 + C c) (X 4) (X 5) (X 6) +
  C N10 * F1 (X 1) (X 2) (X 3) (C κ⁻¹ * (X 7 - C c)) *
    F0 (C κ * X 0 + C c) (X 4) (X 5) (X 6)

/-- Evaluation of `d1Rule` under any `K`-algebra map `aeval w`. -/
theorem aeval_d1Rule {A : Type*} [CommRing A] [Algebra K A]
    (M : Fin 3 → Fin 3 → K) (N01 N10 κ c : K) (w : Fin 8 → A) :
    aeval w (d1Rule M N01 N10 κ c) =
      (∑ i : Fin 3, ∑ j : Fin 3,
        algebraMap K A (M i j) *
          Evec i (w 1) (w 2) (w 3) (algebraMap K A κ⁻¹ * (w 7 - algebraMap K A c)) *
          Evec j (algebraMap K A κ * w 0 + algebraMap K A c) (w 4) (w 5) (w 6)) +
      algebraMap K A N01 *
        F0 (w 1) (w 2) (w 3) (algebraMap K A κ⁻¹ * (w 7 - algebraMap K A c)) *
        F1 (algebraMap K A κ * w 0 + algebraMap K A c) (w 4) (w 5) (w 6) +
      algebraMap K A N10 *
        F1 (w 1) (w 2) (w 3) (algebraMap K A κ⁻¹ * (w 7 - algebraMap K A c)) *
        F0 (algebraMap K A κ * w 0 + algebraMap K A c) (w 4) (w 5) (w 6) := by
  unfold d1Rule
  simp only [map_add, map_sum, map_mul, map_sub, aeval_C, aeval_X, map_Evec, map_F0, map_F1]

/-! ## Section 2: Multiaffinity and ordered direction reversal -/

private theorem notMem_vars_mul' {σ : Type*} [DecidableEq σ] {k : σ}
    {p q : MvPolynomial σ K} (hp : k ∉ p.vars) (hq : k ∉ q.vars) : k ∉ (p * q).vars :=
  fun hm => (Finset.mem_union.mp (vars_mul p q hm)).elim hp hq

private theorem aff_add' {σ : Type*} [DecidableEq σ] {k : σ}
    {p q : MvPolynomial σ K} (hp : Aff k p) (hq : Aff k q) : Aff k (p + q) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hp
  obtain ⟨c, d, hc, hd, rfl⟩ := hq
  exact ⟨a + c, b + d, notMem_vars_add ha hc, notMem_vars_add hb hd, by ring⟩

private theorem aff_mul_right_of_notMem {σ : Type*} [DecidableEq σ] {k : σ}
    {p q : MvPolynomial σ K} (hp : Aff k p) (hq : k ∉ q.vars) : Aff k (p * q) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hp
  exact ⟨a * q, b * q, notMem_vars_mul' ha hq, notMem_vars_mul' hb hq, by ring⟩

private theorem aff_mul_left_of_notMem {σ : Type*} [DecidableEq σ] {k : σ}
    {p q : MvPolynomial σ K} (hp : k ∉ p.vars) (hq : Aff k q) : Aff k (p * q) := by
  rw [mul_comm]; exact aff_mul_right_of_notMem hq hp

private theorem aff_sum' {σ ι : Type*} [DecidableEq σ] {k : σ} (s : Finset ι)
    {f : ι → MvPolynomial σ K} (hf : ∀ i ∈ s, Aff k (f i)) : Aff k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact aff_of_notMem (by simp)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact aff_add' (hf a (mem_insert_self a s))
      (ih fun i hi => hf i (mem_insert_of_mem hi))

private theorem aff_four_poly {k : Fin 8} {a b c d : MvPolynomial (Fin 8) K}
    (ha : Aff k a) (hb : Aff k b) (hc : Aff k c) (hd : Aff k d)
    (h1 : k ∉ a.vars ∨ k ∉ b.vars) (h2 : k ∉ a.vars ∨ k ∉ c.vars)
    (h3 : k ∉ a.vars ∨ k ∉ d.vars) (h4 : k ∉ b.vars ∨ k ∉ c.vars)
    (h5 : k ∉ b.vars ∨ k ∉ d.vars) (h6 : k ∉ c.vars ∨ k ∉ d.vars) :
    (∀ i : Fin 3, Aff k (Evec i a b c d)) ∧ Aff k (F0 a b c d) ∧ Aff k (F1 a b c d) := by
  have amul : ∀ {x y : MvPolynomial (Fin 8) K}, Aff k x → Aff k y →
      (k ∉ x.vars ∨ k ∉ y.vars) → Aff k (x * y) := by
    intro x y hx hy hxy
    rcases hxy with h | h
    · exact aff_mul_left_of_notMem h hy
    · exact aff_mul_right_of_notMem hx h
  have amul3 : ∀ {x y z : MvPolynomial (Fin 8) K}, Aff k x → Aff k y → Aff k z →
      (k ∉ x.vars ∨ k ∉ y.vars) → (k ∉ x.vars ∨ k ∉ z.vars) → (k ∉ y.vars ∨ k ∉ z.vars) →
      Aff k (x * y * z) := by
    intro x y z hx hy hz hxy hxz hyz
    rcases hxz with h | h
    · rcases hyz with hy' | hz'
      · exact aff_mul_left_of_notMem (notMem_vars_mul' h hy') hz
      · exact aff_mul_right_of_notMem (amul hx hy hxy) hz'
    · exact aff_mul_right_of_notMem (amul hx hy hxy) h
  refine ⟨fun i => ?_, ?_, ?_⟩
  · fin_cases i
    · exact aff_sub (aff_add' (aff_sub ha hb) hc) hd
    · exact aff_sub (amul ha hc h2) (amul hb hd h5)
    · exact aff_sub (aff_add' (aff_sub (amul3 ha hb hc h1 h2 h4) (amul3 ha hb hd h1 h3 h5))
        (amul3 ha hc hd h2 h3 h6)) (amul3 hb hc hd h4 h5 h6)
  · -- `F0 a b c d = a*c - a*d - b*c + b*d`
    have hF0 : F0 a b c d = a * c - a * d - b * c + b * d := by unfold F0; ring
    rw [hF0]
    exact aff_add' (aff_sub (aff_sub (amul ha hc h2) (amul ha hd h3)) (amul hb hc h4)) (amul hb hd h5)
  · -- `F1 a b c d = a*b - a*c - d*b + d*c`
    have hF1 : F1 a b c d = a * b - a * c - b * d + c * d := by unfold F1; ring
    rw [hF1]
    exact aff_add' (aff_sub (aff_sub (amul ha hb h1) (amul ha hc h2)) (amul hb hd h5)) (amul hc hd h6)

private theorem notMem_vars_four {k : Fin 8} {a b c d : MvPolynomial (Fin 8) K}
    (ha : k ∉ a.vars) (hb : k ∉ b.vars) (hc : k ∉ c.vars) (hd : k ∉ d.vars) :
    (∀ i : Fin 3, k ∉ (Evec i a b c d).vars) ∧
      k ∉ (F0 a b c d).vars ∧ k ∉ (F1 a b c d).vars := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · fin_cases i
    · exact notMem_vars_sub (notMem_vars_add (notMem_vars_sub ha hb) hc) hd
    · exact notMem_vars_sub (notMem_vars_mul' ha hc) (notMem_vars_mul' hb hd)
    · exact notMem_vars_sub (notMem_vars_add (notMem_vars_sub
        (notMem_vars_mul' (notMem_vars_mul' ha hb) hc)
        (notMem_vars_mul' (notMem_vars_mul' ha hb) hd))
        (notMem_vars_mul' (notMem_vars_mul' ha hc) hd))
        (notMem_vars_mul' (notMem_vars_mul' hb hc) hd)
  · exact notMem_vars_mul' (notMem_vars_sub ha hb) (notMem_vars_sub hc hd)
  · exact notMem_vars_mul' (notMem_vars_sub ha hd) (notMem_vars_sub hb hc)

/-- The literal alternating D1 rule (40.1) is multiaffine (`PolyMA`). -/
theorem polyMA_d1Rule (M : Fin 3 → Fin 3 → K) (N01 N10 κ c : K) :
    PolyMA (d1Rule M N01 N10 κ c) := by
  intro k
  apply Aff.degreeOf_le
  set l3 : MvPolynomial (Fin 8) K := C κ⁻¹ * (X 7 - C c)
  set u0 : MvPolynomial (Fin 8) K := C κ * X 0 + C c
  have hXfree : ∀ {i j : Fin 8}, i ≠ j → i ∉ (X j : MvPolynomial (Fin 8) K).vars := fun h => by
    rw [vars_X]; simp [h]
  have hl3_free : ∀ i : Fin 8, i ≠ 7 → i ∉ l3.vars := fun i hi =>
    notMem_vars_mul' (by simp) (notMem_vars_sub (hXfree hi) (by simp))
  have hu0_free : ∀ i : Fin 8, i ≠ 0 → i ∉ u0.vars := fun i hi =>
    notMem_vars_add (notMem_vars_mul' (by simp) (hXfree hi)) (by simp)
  have hXaff : ∀ i j : Fin 8, Aff i (X j : MvPolynomial (Fin 8) K) := fun i j => by
    by_cases h : i = j
    · subst h; exact ⟨1, 0, by simp, by simp, by ring⟩
    · exact aff_of_notMem (hXfree h)
  have hl3_aff : ∀ i : Fin 8, Aff i l3 := fun i => by
    by_cases h : i = 7
    · subst h
      exact ⟨C κ⁻¹, -(C κ⁻¹ * C c), by simp,
        by rw [vars_neg]; exact notMem_vars_mul' (by simp) (by simp), by simp [l3]; ring⟩
    · exact aff_of_notMem (hl3_free i h)
  have hu0_aff : ∀ i : Fin 8, Aff i u0 := fun i => by
    by_cases h : i = 0
    · subst h; exact ⟨C κ, C c, by simp, by simp, by simp [u0]; ring⟩
    · exact aff_of_notMem (hu0_free i h)
  have hL : (∀ i : Fin 3, Aff k (Evec i (X 1) (X 2) (X 3) l3)) ∧
      Aff k (F0 (X 1) (X 2) (X 3) l3) ∧ Aff k (F1 (X 1) (X 2) (X 3) l3) := by
    refine aff_four_poly (hXaff k 1) (hXaff k 2) (hXaff k 3) (hl3_aff k) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals fin_cases k <;> simp [hl3_free]
  have hU : (∀ j : Fin 3, Aff k (Evec j u0 (X 4) (X 5) (X 6))) ∧
      Aff k (F0 u0 (X 4) (X 5) (X 6)) ∧ Aff k (F1 u0 (X 4) (X 5) (X 6)) := by
    refine aff_four_poly (hu0_aff k) (hXaff k 4) (hXaff k 5) (hXaff k 6) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals fin_cases k <;> simp [hu0_free]
  have hdisj : (k ∉ (X 1 : MvPolynomial (Fin 8) K).vars ∧ k ∉ (X 2 : MvPolynomial (Fin 8) K).vars ∧
      k ∉ (X 3 : MvPolynomial (Fin 8) K).vars ∧ k ∉ l3.vars) ∨
      (k ∉ u0.vars ∧ k ∉ (X 4 : MvPolynomial (Fin 8) K).vars ∧
        k ∉ (X 5 : MvPolynomial (Fin 8) K).vars ∧ k ∉ (X 6 : MvPolynomial (Fin 8) K).vars) := by
    fin_cases k
    · left; exact ⟨hXfree (by decide), hXfree (by decide), hXfree (by decide), hl3_free 0 (by decide)⟩
    · right; exact ⟨hu0_free 1 (by decide), hXfree (by decide), hXfree (by decide), hXfree (by decide)⟩
    · right; exact ⟨hu0_free 2 (by decide), hXfree (by decide), hXfree (by decide), hXfree (by decide)⟩
    · right; exact ⟨hu0_free 3 (by decide), hXfree (by decide), hXfree (by decide), hXfree (by decide)⟩
    · left; exact ⟨hXfree (by decide), hXfree (by decide), hXfree (by decide), hl3_free 4 (by decide)⟩
    · left; exact ⟨hXfree (by decide), hXfree (by decide), hXfree (by decide), hl3_free 5 (by decide)⟩
    · left; exact ⟨hXfree (by decide), hXfree (by decide), hXfree (by decide), hl3_free 6 (by decide)⟩
    · right; exact ⟨hu0_free 7 (by decide), hXfree (by decide), hXfree (by decide), hXfree (by decide)⟩
  unfold d1Rule
  rcases hdisj with ⟨h1, h2, h3, h7⟩ | ⟨h0, h4, h5, h6⟩
  · have hLf := notMem_vars_four h1 h2 h3 h7
    refine aff_add' (aff_add' (aff_sum' Finset.univ fun i _ => aff_sum' Finset.univ fun j _ => ?_) ?_) ?_
    · exact aff_mul_left_of_notMem (notMem_vars_mul' (by simp) (hLf.1 i)) (hU.1 j)
    · exact aff_mul_left_of_notMem (notMem_vars_mul' (by simp) hLf.2.1) hU.2.2
    · exact aff_mul_left_of_notMem (notMem_vars_mul' (by simp) hLf.2.2) hU.2.1
  · have hUf := notMem_vars_four h0 h4 h5 h6
    refine aff_add' (aff_add' (aff_sum' Finset.univ fun i _ => aff_sum' Finset.univ fun j _ => ?_) ?_) ?_
    · exact aff_mul_right_of_notMem (aff_mul_left_of_notMem (by simp) (hL.1 i)) (hUf.1 j)
    · exact aff_mul_right_of_notMem (aff_mul_left_of_notMem (by simp) hL.2.1) hUf.2.2
    · exact aff_mul_right_of_notMem (aff_mul_left_of_notMem (by simp) hL.2.2) hUf.2.1

/-- Ordered direction reversal `Symmetry.gen 2` (`1 ↔ 3, 4 ↔ 6`) exchanges `N₀₁` and `N₁₀`
in `d1Rule M N01 N10 κ c`. -/
theorem rename_gen_two_d1Rule (M : Fin 3 → Fin 3 → K) (N01 N10 κ c : K) :
    rename (Symmetry.gen 2) (d1Rule M N01 N10 κ c) = d1Rule M N10 N01 κ c := by
  have hE_swap02 : ∀ (i : Fin 3) (a b d e : MvPolynomial (Fin 8) K),
      Evec i d b a e = Evec i a b d e := fun i a b d e => by
    fin_cases i <;> simp only [Evec, E0, E1, E2] <;> ring
  have hE_swap13 : ∀ (i : Fin 3) (a b d e : MvPolynomial (Fin 8) K),
      Evec i a e d b = Evec i a b d e := fun i a b d e => by
    fin_cases i <;> simp only [Evec, E0, E1, E2] <;> ring
  have hF0_02 : ∀ (a b d e : MvPolynomial (Fin 8) K), F0 d b a e = -F1 a b d e := fun a b d e => by
    simp only [F0, F1]; ring
  have hF1_02 : ∀ (a b d e : MvPolynomial (Fin 8) K), F1 d b a e = -F0 a b d e := fun a b d e => by
    simp only [F0, F1]; ring
  have hF0_13 : ∀ (a b d e : MvPolynomial (Fin 8) K), F0 a e d b = -F1 a b d e := fun a b d e => by
    simp only [F0, F1]; ring
  have hF1_13 : ∀ (a b d e : MvPolynomial (Fin 8) K), F1 a e d b = -F0 a b d e := fun a b d e => by
    simp only [F0, F1]; ring
  unfold d1Rule
  simp only [map_add, map_sum, map_mul, map_sub, rename_C, rename_X, map_Evec, map_F0, map_F1]
  have g0 : Symmetry.gen 2 (0 : Fin 8) = 0 := rfl
  have g1 : Symmetry.gen 2 (1 : Fin 8) = 3 := rfl
  have g2 : Symmetry.gen 2 (2 : Fin 8) = 2 := rfl
  have g3 : Symmetry.gen 2 (3 : Fin 8) = 1 := rfl
  have g4 : Symmetry.gen 2 (4 : Fin 8) = 6 := rfl
  have g5 : Symmetry.gen 2 (5 : Fin 8) = 5 := rfl
  have g6 : Symmetry.gen 2 (6 : Fin 8) = 4 := rfl
  have g7 : Symmetry.gen 2 (7 : Fin 8) = 7 := rfl
  rw [g0, g1, g2, g3, g4, g5, g6, g7]
  simp only [Fin.sum_univ_three, Evec, E0, E1, E2, F0, F1]
  ring

/-! ## Section 3: Zero upper pencils and exact lower roots/pivots (§40) -/

/-- **Zero upper pencils (§40)**: at `(base, q, raw, raw, P, P, κ * base + c, y)` in any
`K`-algebra `A`, `d1Rule M N01 N10 κ c` vanishes identically in `y`. -/
theorem upper_pencil_zero {A : Type*} [CommRing A] [Algebra K A]
    (M : Fin 3 → Fin 3 → K) (N01 N10 κ c : K) (base q raw P y : A) :
    aeval ![base, q, raw, raw, P, P, algebraMap K A κ * base + algebraMap K A c, y]
      (d1Rule M N01 N10 κ c) = 0 := by
  rw [aeval_d1Rule]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.sum_univ_three,
    Evec, E0, E1, E2, F0, F1]
  ring

/-- The endpoint-free pivot `pivot7Free (d1Rule ...)` vanishes on the upper pencil family. -/
theorem upper_pivot_zero {A : Type*} [CommRing A] [Algebra K A]
    (M : Fin 3 → Fin 3 → K) (N01 N10 κ c : K) (base q raw P : A) :
    aeval ![base, q, raw, raw, P, P, algebraMap K A κ * base + algebraMap K A c]
      (pivot7Free (d1Rule M N01 N10 κ c)) = 0 := by
  set f : Fin 7 → A := ![base, q, raw, raw, P, P, algebraMap K A κ * base + algebraMap K A c]
  have h1 := upper_pencil_zero M N01 N10 κ c base q raw P (1 : A)
  have h0 := upper_pencil_zero M N01 N10 κ c base q raw P (0 : A)
  have hsnoc : ∀ y : A, Fin.snoc f y =
      ![base, q, raw, raw, P, P, algebraMap K A κ * base + algebraMap K A c, y] := fun y => by
    funext i; fin_cases i <;> rfl
  have hR := eq_X7_mul_pivot7Free_add_const7Free (polyMA_d1Rule M N01 N10 κ c)
  have hev : ∀ y : A, y * aeval f (pivot7Free (d1Rule M N01 N10 κ c)) +
      aeval f (const7Free (d1Rule M N01 N10 κ c)) = 0 := fun y => by
    have hcomp : Fin.snoc f y ∘ Fin.castSucc = f := by funext i; exact Fin.snoc_castSucc _ _ _
    have hy := upper_pencil_zero M N01 N10 κ c base q raw P y
    rw [← hsnoc y] at hy
    conv_lhs at hy => rw [hR]
    rw [map_add, map_mul, aeval_X, aeval_rename, aeval_rename, hcomp] at hy
    have h7 : (Fin.snoc f y : Fin 8 → A) 7 = y := by simp [Fin.snoc]
    rwa [h7] at hy
  linear_combination hev 1 - hev 0

/-- The endpoint-free constant part `const7Free (d1Rule ...)` vanishes on the upper pencil family. -/
theorem upper_const_zero {A : Type*} [CommRing A] [Algebra K A]
    (M : Fin 3 → Fin 3 → K) (N01 N10 κ c : K) (base q raw P : A) :
    aeval ![base, q, raw, raw, P, P, algebraMap K A κ * base + algebraMap K A c]
      (const7Free (d1Rule M N01 N10 κ c)) = 0 := by
  set f : Fin 7 → A := ![base, q, raw, raw, P, P, algebraMap K A κ * base + algebraMap K A c]
  have hsnoc : Fin.snoc f (0 : A) =
      ![base, q, raw, raw, P, P, algebraMap K A κ * base + algebraMap K A c, 0] := by
    funext i; fin_cases i <;> rfl
  have hR := eq_X7_mul_pivot7Free_add_const7Free (polyMA_d1Rule M N01 N10 κ c)
  have h0 := upper_pencil_zero M N01 N10 κ c base q raw P (0 : A)
  rw [← hsnoc] at h0
  conv_lhs at h0 => rw [hR]
  have hcomp : Fin.snoc f (0 : A) ∘ Fin.castSucc = f := by funext i; exact Fin.snoc_castSucc _ _ _
  rw [map_add, map_mul, aeval_X, aeval_rename, aeval_rename, hcomp] at h0
  have h7 : (Fin.snoc f (0 : A) : Fin 8 → A) 7 = 0 := by simp [Fin.snoc]
  rwa [h7, zero_mul, zero_add] at h0

/-- Exact evaluation of `pderiv k (d1Rule M N01 N10 κ c)` at `w : Fin 8 → A` via finite
difference (since `d1Rule` is multiaffine in every coordinate `k`). -/
theorem aeval_pderiv_d1Rule {A : Type*} [CommRing A] [Algebra K A]
    (M : Fin 3 → Fin 3 → K) (N01 N10 κ c : K) (k : Fin 8) (w : Fin 8 → A) :
    aeval w (pderiv k (d1Rule M N01 N10 κ c)) =
      aeval (update w k 1) (d1Rule M N01 N10 κ c) -
        aeval (update w k 0) (d1Rule M N01 N10 κ c) := by
  obtain ⟨he, hk⟩ := (aff_of_degreeOf_le (polyMA_d1Rule M N01 N10 κ c k)).eq
  have hzs : k ∉ (zs k (d1Rule M N01 N10 κ c)).vars := notMem_vars_zs_self k _
  have hupd : ∀ (p : MvPolynomial (Fin 8) K), k ∉ p.vars → ∀ t : A,
      aeval (update w k t) p = aeval w p := fun p hp t => by
    have := hom_congr_vars (f₁ := (aeval (update w k t) : MvPolynomial (Fin 8) K →ₐ[K] A).toRingHom)
      (f₂ := (aeval w : MvPolynomial (Fin 8) K →ₐ[K] A).toRingHom) (p₁ := p) (p₂ := p)
      (RingHom.ext fun r => by simp)
      (fun i hi _ => by simp [update_of_ne (ne_of_mem_of_not_mem hi hp)]) rfl
    simpa using this
  have h1 : aeval (update w k 1) (d1Rule M N01 N10 κ c) =
      aeval w (pderiv k (d1Rule M N01 N10 κ c)) + aeval w (zs k (d1Rule M N01 N10 κ c)) := by
    conv_lhs => rw [he]
    rw [map_add, map_mul, aeval_X, update_self, one_mul, hupd _ hk 1, hupd _ hzs 1]
  have h0 : aeval (update w k 0) (d1Rule M N01 N10 κ c) =
      aeval w (zs k (d1Rule M N01 N10 κ c)) := by
    conv_lhs => rw [he]
    rw [map_add, map_mul, aeval_X, update_self, zero_mul, zero_add, hupd _ hzs 0]
  rw [h1, h0]; ring

/-- Exact lower root for cubes `134` / `234` on the 8-parameter family:
at `(x, a, r, r, t₁, t₁, s, κ a + c)`, `d1Rule` vanishes identically. -/
theorem lower134_root {A : Type*} [CommRing A] [Algebra K A]
    (M : Fin 3 → Fin 3 → K) (N01 N10 κ c : K) (hκ : κ ≠ 0) (x a r t₁ s : A) :
    aeval ![x, a, r, r, t₁, t₁, s, algebraMap K A κ * a + algebraMap K A c]
      (d1Rule M N01 N10 κ c) = 0 := by
  have hinv : algebraMap K A κ⁻¹ * (algebraMap K A κ * a + algebraMap K A c - algebraMap K A c) = a := by
    rw [add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hκ, map_one, one_mul]
  rw [aeval_d1Rule]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hinv,
    Fin.sum_univ_three, Evec, E0, E1, E2, F0, F1]
  ring

/-- Exact lower pivot for cubes `134` / `234` on the 8-parameter family:
`∂₇ R(x, a, r, r, t₁, t₁, s, *) = -κ⁻¹ (κ x + c - s) m(r, t₁)`. -/
theorem lower134_pivot {A : Type*} [CommRing A] [Algebra K A]
    (M : Fin 3 → Fin 3 → K) (N01 N10 κ c : K) (x a r t₁ s : A) :
    aeval ![x, a, r, r, t₁, t₁, s] (pivot7Free (d1Rule M N01 N10 κ c)) =
      -algebraMap K A κ⁻¹ * (algebraMap K A κ * x + algebraMap K A c - s) * mEval M r t₁ := by
  rw [aeval_pivotFree (aff_of_degreeOf_le (polyMA_d1Rule M N01 N10 κ c 7)) _ (0 : A),
    aeval_pderiv_d1Rule]
  have hu1 : update (Fin.snoc ![x, a, r, r, t₁, t₁, s] (0 : A)) (Fin.last 7) 1 =
      ![x, a, r, r, t₁, t₁, s, 1] := by ext i; fin_cases i <;> rfl
  have hu0 : update (Fin.snoc ![x, a, r, r, t₁, t₁, s] (0 : A)) (Fin.last 7) 0 =
      ![x, a, r, r, t₁, t₁, s, 0] := by ext i; fin_cases i <;> rfl
  rw [show Fin.last (7 % 8) = Fin.last 7 from rfl, hu1, hu0, aeval_d1Rule, aeval_d1Rule]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mEval, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Evec, E0, E1, E2, F0, F1]
  ring

/-! ## Section 4: Two-plus-two specialization — roots, pivots, and all 7 derivatives (40.3) -/

/-- Exact lower root for `123` / `124` at the two-plus-two point `(x, p, p, r, q, t, t, κ r + c)`. -/
theorem twoPlusTwo_lower123_root {A : Type*} [CommRing A] [Algebra K A]
    (M : Fin 3 → Fin 3 → K) (N01 N10 κ c : K) (hκ : κ ≠ 0) (x p r q t : A) :
    aeval ![x, p, p, r, q, t, t, algebraMap K A κ * r + algebraMap K A c]
      (d1Rule M N01 N10 κ c) = 0 := by
  have hinv : algebraMap K A κ⁻¹ * (algebraMap K A κ * r + algebraMap K A c - algebraMap K A c) = r := by
    rw [add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hκ, map_one, one_mul]
  rw [aeval_d1Rule]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hinv,
    Fin.sum_univ_three, Evec, E0, E1, E2, F0, F1]
  ring

/-- Exact lower pivot for `123` / `124` at `(x, p, p, r, q, t, t)`:
`-κ⁻¹ (κ x + c - q) m(p, t)`. -/
theorem twoPlusTwo_lower123_pivot {A : Type*} [CommRing A] [Algebra K A]
    (M : Fin 3 → Fin 3 → K) (N01 N10 κ c : K) (x p r q t : A) :
    aeval ![x, p, p, r, q, t, t] (pivot7Free (d1Rule M N01 N10 κ c)) =
      -algebraMap K A κ⁻¹ * (algebraMap K A κ * x + algebraMap K A c - q) * mEval M p t := by
  rw [aeval_pivotFree (aff_of_degreeOf_le (polyMA_d1Rule M N01 N10 κ c 7)) _ (0 : A),
    aeval_pderiv_d1Rule]
  have hu1 : update (Fin.snoc ![x, p, p, r, q, t, t] (0 : A)) (Fin.last 7) 1 =
      ![x, p, p, r, q, t, t, 1] := by ext i; fin_cases i <;> rfl
  have hu0 : update (Fin.snoc ![x, p, p, r, q, t, t] (0 : A)) (Fin.last 7) 0 =
      ![x, p, p, r, q, t, t, 0] := by ext i; fin_cases i <;> rfl
  rw [show Fin.last (7 % 8) = Fin.last 7 from rfl, hu1, hu0, aeval_d1Rule, aeval_d1Rule]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mEval, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Evec, E0, E1, E2, F0, F1]
  ring

/-- **Exact partial derivatives of `d1Rule` at the two-plus-two `123` point (40.3)**:
gives all 7 derivatives `∂_k R(x, p, p, r, q, t, t, κ r + c)` for `k = 0..6`. -/
theorem twoPlusTwo_lower123_pderiv {A : Type*} [CommRing A] [Algebra K A]
    (M : Fin 3 → Fin 3 → K) (N01 N10 κ c : K) (hκ : κ ≠ 0) (x p r q t : A) (k : Fin 7) :
    aeval ![x, p, p, r, q, t, t, algebraMap K A κ * r + algebraMap K A c]
      (pderiv k.castSucc (d1Rule M N01 N10 κ c)) =
      (algebraMap K A κ * x + algebraMap K A c - q) *
        (![0, mEval M r t, -mEval M r t, mEval M p t, 0,
          algebraMap K A N10 * (p - r) ^ 2, -algebraMap K A N10 * (p - r) ^ 2] k) := by
  have hinv : algebraMap K A κ⁻¹ * (algebraMap K A κ * r) = r := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hκ, map_one, one_mul]
  fin_cases k <;> (
    rw [aeval_pderiv_d1Rule, aeval_d1Rule, aeval_d1Rule]
    simp [mEval, Fin.sum_univ_three, Evec, E0, E1, E2, F0, F1, hinv]
    try ring)

/-- **Exact partial derivatives of `d1Rule` at the two-plus-two `134` point (40.3)**:
gives all 7 derivatives `∂_k R(x, p, r, r, t, t, s, κ p + c)` for `k = 0..6`. -/
theorem twoPlusTwo_lower134_pderiv {A : Type*} [CommRing A] [Algebra K A]
    (M : Fin 3 → Fin 3 → K) (N01 N10 κ c : K) (hκ : κ ≠ 0) (x p r t s : A) (k : Fin 7) :
    aeval ![x, p, r, r, t, t, s, algebraMap K A κ * p + algebraMap K A c]
      (pderiv k.castSucc (d1Rule M N01 N10 κ c)) =
      (algebraMap K A κ * x + algebraMap K A c - s) *
        (![0, mEval M r t, -mEval M p t, mEval M p t,
          -algebraMap K A N01 * (p - r) ^ 2, algebraMap K A N01 * (p - r) ^ 2, 0] k) := by
  have hinv : algebraMap K A κ⁻¹ * (algebraMap K A κ * p) = p := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hκ, map_one, one_mul]
  fin_cases k <;> (
    rw [aeval_pderiv_d1Rule, aeval_d1Rule, aeval_d1Rule]
    simp [mEval, Fin.sum_univ_three, Evec, E0, E1, E2, F0, F1, hinv]
    try ring)

/-- Exact cleared solve derivative `B * ∂_k A - A * ∂_k B` for any multiaffine `R` at a root
`(w, y)` where `y * A(w) + B(w) = 0`: equals `A(w) * (-∂_k R(w, y))`. -/
theorem cleared_solve_pderiv_at_root {A : Type*} [CommRing A] [Algebra K A]
    {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (w : Fin 7 → A) (y : A)
    (hroot : y * aeval w (pivot7Free R) + aeval w (const7Free R) = 0) (k : Fin 7) :
    aeval w (const7Free R) * aeval w (pderiv k (pivot7Free R)) -
      aeval w (pivot7Free R) * aeval w (pderiv k (const7Free R)) =
      -aeval w (pivot7Free R) * aeval (Fin.snoc w y) (pderiv k.castSucc R) := by
  have hpdR : pderiv k.castSucc R =
      X 7 * rename Fin.castSucc (pderiv k (pivot7Free R)) +
        rename Fin.castSucc (pderiv k (const7Free R)) := by
    conv_lhs => rw [eq_X7_mul_pivot7Free_add_const7Free hR]
    have h7ne : (7 : Fin 8) ≠ k.castSucc := (Fin.castSucc_lt_last k).ne'
    rw [map_add, pderiv_mul, pderiv_X_of_ne h7ne, zero_mul, zero_add,
      pderiv_rename (Fin.castSucc_injective 7), pderiv_rename (Fin.castSucc_injective 7)]
  have hcomp : Fin.snoc w y ∘ Fin.castSucc = w := by funext i; exact Fin.snoc_castSucc _ _ _
  have h7 : (Fin.snoc w y : Fin 8 → A) 7 = y := by simp [Fin.snoc]
  have hev : aeval (Fin.snoc w y) (pderiv k.castSucc R) =
      y * aeval w (pderiv k (pivot7Free R)) + aeval w (pderiv k (const7Free R)) := by
    rw [hpdR, map_add, map_mul, aeval_X, aeval_rename, aeval_rename, hcomp, h7]
  rw [hev]
  linear_combination aeval w (pderiv k (pivot7Free R)) * hroot

/-! ## Section 5: Uncoupled ternary restriction and nonvanishing generic point -/

/-- When `N₀₁ = N₁₀ = 0`, restricting `d1Rule` to `X₅ = X₆ = t` factors as `(κ x + c - q) · Q_t(L)`. -/
theorem uncoupled_ternary_restriction {A : Type*} [CommRing A] [Algebra K A]
    (M : Fin 3 → Fin 3 → K) (κ c : K) (hκ : κ ≠ 0) (x a b r q t z : A) :
    aeval ![x, a, b, r, q, t, t, algebraMap K A κ * z + algebraMap K A c]
      (d1Rule M 0 0 κ c) =
      (algebraMap K A κ * x + algebraMap K A c - q) *
        ∑ i : Fin 3, ∑ j : Fin 3, algebraMap K A (M i j) * Evec i a b r z * t ^ j.val := by
  have hinv : algebraMap K A κ⁻¹ * (algebraMap K A κ * z + algebraMap K A c - algebraMap K A c) = z := by
    rw [add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hκ, map_one, one_mul]
  rw [aeval_d1Rule]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hinv,
    map_zero, zero_mul, add_zero, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    Evec, E0, E1, E2]
  ring

/-- In characteristic zero, if `M ≠ 0` and `κ ≠ 0`, there exist `x, p, r, q, t, s ∈ K` such that
`m(p, t) ≠ 0`, `m(r, t) ≠ 0`, `p ≠ r`, `κ x + c ≠ q`, and `κ x + c ≠ s`. -/
theorem exists_twoPlusTwo_generic_point [CharZero K] {M : Fin 3 → Fin 3 → K} (hM : M ≠ 0)
    {κ c : K} (_hκ : κ ≠ 0) :
    ∃ x p r q t s : K,
      mEval M p t ≠ 0 ∧ mEval M r t ≠ 0 ∧ p ≠ r ∧ κ * x + c ≠ q ∧ κ * x + c ≠ s := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  -- First show `mPoly M := ∑ i j, C (M i j) * X 0 ^ i * X 1 ^ j ≠ 0` in `MvPolynomial (Fin 2) K`
  have hmPoly : (∑ i : Fin 3, ∑ j : Fin 3,
      C (M i j) * (X 0 : MvPolynomial (Fin 2) K) ^ i.val * (X 1) ^ j.val) ≠ 0 := by
    intro h0
    apply hM
    funext i j
    let d : Fin 2 →₀ ℕ := Finsupp.single 0 i.val + Finsupp.single 1 j.val
    have hc := congrArg (fun p : MvPolynomial (Fin 2) K => p.coeff d) h0
    simp only [coeff_sum] at hc
    have hz : (0 : MvPolynomial (Fin 2) K).coeff d = 0 := by simp
    rw [hz] at hc
    have hterm : ∀ i' j' : Fin 3,
        (C (M i' j') * (X 0 : MvPolynomial (Fin 2) K) ^ i'.val * (X 1) ^ j'.val).coeff d =
          if i' = i ∧ j' = j then M i' j' else 0 := fun i' j' => by
      have heq : C (M i' j') * (X 0 : MvPolynomial (Fin 2) K) ^ i'.val * (X 1) ^ j'.val =
          monomial (Finsupp.single 0 i'.val + Finsupp.single 1 j'.val) (M i' j') := by
        rw [C_mul_X_pow_eq_monomial, ← one_mul ((X 1 : MvPolynomial (Fin 2) K) ^ j'.val),
          ← C_1, C_mul_X_pow_eq_monomial, monomial_mul_monomial, mul_one]
      rw [heq, coeff_monomial]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; apply h2
        have h10 := congrArg (· (0 : Fin 2)) h1
        have h11 := congrArg (· (1 : Fin 2)) h1
        simp only [d, Finsupp.add_apply, Finsupp.single_apply] at h10 h11
        exact ⟨Fin.ext (by simpa using h10), Fin.ext (by simpa using h11)⟩
      · exfalso; apply h1; rcases h2 with ⟨rfl, rfl⟩; rfl
      · rfl
    simp only [hterm] at hc
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three] at hc <;> exact hc
  -- Lift `m(p, t)` and `m(r, t)` to `MvPolynomial (Fin 3) K` (variables `p=0, r=1, t=2`)
  have hmp : (rename (![0, 2] : Fin 2 → Fin 3)
      (∑ i : Fin 3, ∑ j : Fin 3, C (M i j) * (X 0 : MvPolynomial (Fin 2) K) ^ i.val * (X 1) ^ j.val)) ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective _ (by decide))).mpr hmPoly
  have hmr : (rename (![1, 2] : Fin 2 → Fin 3)
      (∑ i : Fin 3, ∑ j : Fin 3, C (M i j) * (X 0 : MvPolynomial (Fin 2) K) ^ i.val * (X 1) ^ j.val)) ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective _ (by decide))).mpr hmPoly
  have hpr : (X 0 - X 1 : MvPolynomial (Fin 3) K) ≠ 0 := fun h0 => by
    have := congrArg (MvPolynomial.eval ![1, 0, 0]) h0; simp at this
  obtain ⟨v, hv⟩ := exists_eval_ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero hmp hmr) hpr)
  rw [map_mul, map_mul, map_sub, eval_X, eval_X, eval_rename, eval_rename] at hv
  have hmp_v : mEval M (v 0) (v 2) ≠ 0 := by
    have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul hv)
    simpa [mEval, map_sum, map_mul, map_pow, eval_C, eval_X] using h1
  have hmr_v : mEval M (v 1) (v 2) ≠ 0 := by
    have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul hv)
    simpa [mEval, map_sum, map_mul, map_pow, eval_C, eval_X] using h1
  have hpr_v : v 0 ≠ v 1 := sub_ne_zero.mp (right_ne_zero_of_mul hv)
  refine ⟨0, v 0, v 1, c + 1, v 2, c + 1, hmp_v, hmr_v, hpr_v, ?_, ?_⟩ <;>
    simp [mul_zero, zero_add]

end

end IntegrableSystems.CubeType.O2ResidualD1
