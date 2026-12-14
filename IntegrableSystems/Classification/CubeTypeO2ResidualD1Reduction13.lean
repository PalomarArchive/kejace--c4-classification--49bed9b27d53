module

public import IntegrableSystems.Classification.CubeTypeO2ResidualD1Zero
public import IntegrableSystems.Classification.CubeTypeO2Residual

/-!
# Global 13-coefficient alternating D1 normal form and unconditional exclusion (§§27–28.1)

Notes: `docs/conjectures/o2-rds-astra.md` §§27 and 28.1.

This module proves two completely unconditional results (no unproved hypotheses, no CAS):

1. **Proposition 27.1 (Normal-form algebra, §§27.1–27.3):**
   * `polyMA3_eq_zero_of_diag_val_grad`: a multiaffine 3-variable polynomial over a
     characteristic-zero field (with arbitrary parameter ring) whose value and all three first
     partial derivatives vanish on the diagonal `(t, t, t)` is identically zero.
   * `exists_J_basis_of_diag_alternating`: a multiaffine 4-variable polynomial whose diagonal
     value vanishes and whose diagonal gradient is proportional to `(1, -1, 1, -1)` is uniquely
     a linear combination of `E₀, E₁, E₂, F₀, F₁`.
   * `exists_d1Family13_of_alternating_jet`: any multiaffine 8-vertex rule `R` with nonzero level
     polynomial satisfying the diagonal-jet identities `AlternatingD1AlignedJet (alignEquiv κ c R)`
     of §§27.2–27.3 has the exact 13-coefficient global form `d1Family13 M N κ c` with `M ≠ 0`.

2. **Proposition 28.1 + Global Exclusion (`d1Family13_false`):**
   * `d1Family13_N11_eq_zero`: proves `N 1 1 = 0` directly from `GoodRule (d1Family13 M N κ c)`
     (`κ ≠ 0`, `M ≠ 0`) using the 5-parameter specialization `(x, a, a, a, r, q, q, b, q, b, b)`
     and `O2ConjSInfra.crossPoly_eq_zero_of_genericAgree hR hGA 0 3`, without invoking
     Lemma 94.3 or §100.
   * `d1Family13_N00_eq_zero`: follows by `Symmetry.gen 2` (`1 ↔ 3, 4 ↔ 6`).
   * `d1Family13_false`: `[CharZero K]`, `κ ≠ 0`, `M ≠ 0`, `GoodRule (d1Family13 M N κ c)` → `False`
     (invoking `O2ResidualD1Zero.d1_global_false`).
   * `alternating_d1_jet_false`: `[CharZero K]`, `κ ≠ 0`, `GoodRule R`, `levelPoly R ≠ 0`,
     `AlternatingD1AlignedJet (alignEquiv κ c R)` → `False`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ResidualD1Reduction

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2Residual
open IntegrableSystems.CubeType.O2ResidualPivot
open IntegrableSystems.CubeType.O2ResidualD1
open IntegrableSystems.CubeType.O2ResidualD1Zero
open IntegrableSystems.CubeType.O2ConjS
open IntegrableSystems.CubeType.O2ConjS2
open IntegrableSystems.CubeType.O2ConjSInfra

noncomputable section

variable {K : Type*} [Field K]

/-! ## Section 1: The 13-coefficient family (27.1) and its symmetries -/

/-- Vector `(F₀, F₁)` indexed by `Fin 2`. -/
def Fvec {A : Type*} [CommRing A] : Fin 2 → A → A → A → A → A
  | 0 => F0
  | 1 => F1

@[simp]
theorem map_Fvec {A B F : Type*} [CommRing A] [CommRing B] [FunLike F A B] [RingHomClass F A B]
    (f : F) (a : Fin 2) (z0 z1 z2 z3 : A) :
    f (Fvec a z0 z1 z2 z3) = Fvec a (f z0) (f z1) (f z2) (f z3) := by
  fin_cases a <;> simp [Fvec, F0, F1]

/-- The 13-coefficient global alternating D1 family (27.1):
`R = ∑ i j, M i j * E_i(L) * E_j(U) + ∑ a b, N a b * F_a(L) * F_b(U)`
with `L = (X 1, X 2, X 3, κ⁻¹ (X 7 - c))` and `U = (κ X 0 + c, X 4, X 5, X 6)`. -/
def d1Family13 (M : Fin 3 → Fin 3 → K) (N : Fin 2 → Fin 2 → K) (κ c : K) :
    MvPolynomial (Fin 8) K :=
  (∑ i : Fin 3, ∑ j : Fin 3,
      C (M i j) * Evec i (X 1) (X 2) (X 3) (C κ⁻¹ * (X 7 - C c)) *
        Evec j (C κ * X 0 + C c) (X 4) (X 5) (X 6)) +
    ∑ a : Fin 2, ∑ b : Fin 2,
      C (N a b) * Fvec a (X 1) (X 2) (X 3) (C κ⁻¹ * (X 7 - C c)) *
        Fvec b (C κ * X 0 + C c) (X 4) (X 5) (X 6)

/-- Closed-form evaluation of `d1Family13` over any `K`-algebra `A`. -/
theorem aeval_d1Family13 {A : Type*} [CommRing A] [Algebra K A]
    (M : Fin 3 → Fin 3 → K) (N : Fin 2 → Fin 2 → K) (κ c : K) (w : Fin 8 → A) :
    aeval w (d1Family13 M N κ c) =
      (∑ i : Fin 3, ∑ j : Fin 3,
          algebraMap K A (M i j) *
            Evec i (w 1) (w 2) (w 3) (algebraMap K A κ⁻¹ * (w 7 - algebraMap K A c)) *
            Evec j (algebraMap K A κ * w 0 + algebraMap K A c) (w 4) (w 5) (w 6)) +
        ∑ a : Fin 2, ∑ b : Fin 2,
          algebraMap K A (N a b) *
            Fvec a (w 1) (w 2) (w 3) (algebraMap K A κ⁻¹ * (w 7 - algebraMap K A c)) *
            Fvec b (algebraMap K A κ * w 0 + algebraMap K A c) (w 4) (w 5) (w 6) := by
  simp only [d1Family13, map_add, map_sub, map_mul, map_sum, aeval_C, aeval_X, map_Evec, map_Fvec]

/-- When `N 0 0 = 0` and `N 1 1 = 0`, `d1Family13 M N κ c` coincides with `d1Rule M (N 0 1) (N 1 0) κ c`. -/
theorem d1Family13_eq_d1Rule_of_diag_zero (M : Fin 3 → Fin 3 → K) (N : Fin 2 → Fin 2 → K)
    (κ c : K) (h00 : N 0 0 = 0) (h11 : N 1 1 = 0) :
    d1Family13 M N κ c = d1Rule M (N 0 1) (N 1 0) κ c := by
  simp only [d1Family13, d1Rule, Fin.sum_univ_two, Fvec, h00, h11, map_zero, zero_mul, zero_add,
    add_zero]
  ring

/-- `d1Family13 M N κ c` is multiaffine (`PolyMA`). -/
theorem polyMA_d1Family13 (M : Fin 3 → Fin 3 → K) (N : Fin 2 → Fin 2 → K) (κ c : K) :
    PolyMA (d1Family13 M N κ c) := by
  intro k
  have h1 : ∀ a b : Fin 2,
      ((C (N a b) * Fvec a (X 1) (X 2) (X 3) (C κ⁻¹ * (X 7 - C c)) *
        Fvec b (C κ * X 0 + C c) (X 4) (X 5) (X 6)) : MvPolynomial (Fin 8) K).degreeOf k ≤ 1 := fun a b => by
    have hL : (Fvec a (X 1) (X 2) (X 3) (C κ⁻¹ * (X 7 - C c)) : MvPolynomial (Fin 8) K).degreeOf k ≤
        if k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 7 then 1 else 0 := by
      have h7 : (C κ⁻¹ * (X 7 - C c) : MvPolynomial (Fin 8) K).degreeOf k ≤ if k = 7 then 1 else 0 := by
        refine le_trans (degreeOf_mul_le _ _ _) ?_
        rw [degreeOf_C, zero_add]
        refine le_trans (degreeOf_sub_le _ _ _) ?_
        rw [degreeOf_C, max_eq_left (Nat.zero_le _)]
        by_cases hk : k = 7
        · subst hk; simp
        · simp [hk, degreeOf_X_of_ne hk]
      fin_cases a <;> simp only [Fvec, F0, F1]
      · refine le_trans (degreeOf_mul_le _ _ _) ?_
        have h12 : ((X 1 : MvPolynomial (Fin 8) K) - X 2).degreeOf k ≤ if k = 1 ∨ k = 2 then 1 else 0 := by
          refine le_trans (degreeOf_sub_le _ _ _) (max_le ?_ ?_)
          · by_cases hk : k = 1 <;> simp [hk, degreeOf_X]
          · by_cases hk : k = 2 <;> simp [hk, degreeOf_X]
        have h37 : ((X 3 : MvPolynomial (Fin 8) K) - C κ⁻¹ * (X 7 - C c)).degreeOf k ≤
            if k = 3 ∨ k = 7 then 1 else 0 := by
          refine le_trans (degreeOf_sub_le _ _ _) (max_le ?_ ?_)
          · by_cases hk : k = 3 <;> simp [hk, degreeOf_X]
          · refine le_trans h7 ?_; split_ifs <;> omega
        fin_cases k <;> simp at h12 h37 ⊢ <;> omega
      · refine le_trans (degreeOf_mul_le _ _ _) ?_
        have h17 : ((X 1 : MvPolynomial (Fin 8) K) - C κ⁻¹ * (X 7 - C c)).degreeOf k ≤
            if k = 1 ∨ k = 7 then 1 else 0 := by
          refine le_trans (degreeOf_sub_le _ _ _) (max_le ?_ ?_)
          · by_cases hk : k = 1 <;> simp [hk, degreeOf_X]
          · refine le_trans h7 ?_; split_ifs <;> omega
        have h23 : ((X 2 : MvPolynomial (Fin 8) K) - X 3).degreeOf k ≤ if k = 2 ∨ k = 3 then 1 else 0 := by
          refine le_trans (degreeOf_sub_le _ _ _) (max_le ?_ ?_)
          · by_cases hk : k = 2 <;> simp [hk, degreeOf_X]
          · by_cases hk : k = 3 <;> simp [hk, degreeOf_X]
        fin_cases k <;> simp at h17 h23 ⊢ <;> omega
    have hU : (Fvec b (C κ * X 0 + C c) (X 4) (X 5) (X 6) : MvPolynomial (Fin 8) K).degreeOf k ≤
        if k = 0 ∨ k = 4 ∨ k = 5 ∨ k = 6 then 1 else 0 := by
      have h0 : (C κ * X 0 + C c : MvPolynomial (Fin 8) K).degreeOf k ≤ if k = 0 then 1 else 0 := by
        refine le_trans (degreeOf_add_le _ _ _) ?_
        rw [degreeOf_C, max_eq_left (Nat.zero_le _)]
        refine le_trans (degreeOf_mul_le _ _ _) ?_
        rw [degreeOf_C, zero_add]
        by_cases hk : k = 0
        · subst hk; simp
        · simp [hk, degreeOf_X_of_ne hk]
      fin_cases b <;> simp only [Fvec, F0, F1]
      · refine le_trans (degreeOf_mul_le _ _ _) ?_
        have h04 : ((C κ * X 0 + C c : MvPolynomial (Fin 8) K) - X 4).degreeOf k ≤
            if k = 0 ∨ k = 4 then 1 else 0 := by
          refine le_trans (degreeOf_sub_le _ _ _) (max_le ?_ ?_)
          · refine le_trans h0 ?_; split_ifs <;> omega
          · by_cases hk : k = 4 <;> simp [hk, degreeOf_X]
        have h56 : ((X 5 : MvPolynomial (Fin 8) K) - X 6).degreeOf k ≤ if k = 5 ∨ k = 6 then 1 else 0 := by
          refine le_trans (degreeOf_sub_le _ _ _) (max_le ?_ ?_)
          · by_cases hk : k = 5 <;> simp [hk, degreeOf_X]
          · by_cases hk : k = 6 <;> simp [hk, degreeOf_X]
        fin_cases k <;> simp at h04 h56 ⊢ <;> omega
      · refine le_trans (degreeOf_mul_le _ _ _) ?_
        have h06 : ((C κ * X 0 + C c : MvPolynomial (Fin 8) K) - X 6).degreeOf k ≤
            if k = 0 ∨ k = 6 then 1 else 0 := by
          refine le_trans (degreeOf_sub_le _ _ _) (max_le ?_ ?_)
          · refine le_trans h0 ?_; split_ifs <;> omega
          · by_cases hk : k = 6 <;> simp [hk, degreeOf_X]
        have h45 : ((X 4 : MvPolynomial (Fin 8) K) - X 5).degreeOf k ≤ if k = 4 ∨ k = 5 then 1 else 0 := by
          refine le_trans (degreeOf_sub_le _ _ _) (max_le ?_ ?_)
          · by_cases hk : k = 4 <;> simp [hk, degreeOf_X]
          · by_cases hk : k = 5 <;> simp [hk, degreeOf_X]
        fin_cases k <;> simp at h06 h45 ⊢ <;> omega
    refine le_trans (degreeOf_mul_le _ _ _) ?_
    refine le_trans (add_le_add (degreeOf_mul_le _ _ _) hU) ?_
    rw [degreeOf_C, zero_add]
    fin_cases k <;> simp at hL hU ⊢ <;> omega
  have hE : ((∑ i : Fin 3, ∑ j : Fin 3,
      C (M i j) * Evec i (X 1) (X 2) (X 3) (C κ⁻¹ * (X 7 - C c)) *
        Evec j (C κ * X 0 + C c) (X 4) (X 5) (X 6)) : MvPolynomial (Fin 8) K).degreeOf k ≤ 1 := by
    have := polyMA_d1Rule M 0 0 κ c k
    simpa [d1Rule] using this
  have hF : ((∑ a : Fin 2, ∑ b : Fin 2,
      C (N a b) * Fvec a (X 1) (X 2) (X 3) (C κ⁻¹ * (X 7 - C c)) *
        Fvec b (C κ * X 0 + C c) (X 4) (X 5) (X 6)) : MvPolynomial (Fin 8) K).degreeOf k ≤ 1 := by
    simp only [Fin.sum_univ_two]
    exact le_trans (degreeOf_add_le _ _ _) (max_le
      (le_trans (degreeOf_add_le _ _ _) (max_le (h1 0 0) (h1 0 1)))
      (le_trans (degreeOf_add_le _ _ _) (max_le (h1 1 0) (h1 1 1))))
  exact le_trans (degreeOf_add_le _ _ _) (max_le hE hF)

/-- Ordered direction reversal `Symmetry.gen 2` (`1 ↔ 3, 4 ↔ 6`) swaps `N 0 0 ↔ N 1 1` and
`N 0 1 ↔ N 1 0` on `d1Family13`. -/
theorem rename_gen_two_d1Family13 (M : Fin 3 → Fin 3 → K) (N : Fin 2 → Fin 2 → K) (κ c : K) :
    rename (Symmetry.gen 2) (d1Family13 M N κ c) =
      d1Family13 M (fun a b => N (1 - a) (1 - b)) κ c := by
  have h0 : Symmetry.gen 2 0 = 0 := by decide
  have h1 : Symmetry.gen 2 1 = 3 := by decide
  have h2 : Symmetry.gen 2 2 = 2 := by decide
  have h3 : Symmetry.gen 2 3 = 1 := by decide
  have h4 : Symmetry.gen 2 4 = 6 := by decide
  have h5 : Symmetry.gen 2 5 = 5 := by decide
  have h6 : Symmetry.gen 2 6 = 4 := by decide
  have h7 : Symmetry.gen 2 7 = 7 := by decide
  simp only [d1Family13, Fin.sum_univ_three, Fin.sum_univ_two, Evec, E0, E1, E2, Fvec, F0, F1,
    map_add, map_sub, map_mul, rename_C, rename_X, h0, h1, h2, h3, h4, h5, h6, h7]
  have h10 : (1 : Fin 2) - 0 = 1 := by decide
  have h11 : (1 : Fin 2) - 1 = 0 := by decide
  rw [h10, h11]
  ring

/-! ## Section 2: Unconditional exclusion of `N 1 1 ≠ 0`, `N 0 0 ≠ 0`, and `d1Family13` (§28.1) -/

/-- The 5-parameter test configuration `(x, a, a, a, r, q, q, b, q, b, b)` in `K¹¹` for
eliminating `N 1 1` directly from `crossPoly 0 3 = 0`. -/
def n11Pt (x a r q b : K) : Fin 11 → K :=
  ![x, a, a, a, r, q, q, b, q, b, b]

/-- On `(x, a, a, a, q, q, q, κ z + c)`, `d1Family13 M N κ c` equals `(a - z)(κ x + c - q) m(a, q)`. -/
theorem eval_d1Family13_level (M : Fin 3 → Fin 3 → K) (N : Fin 2 → Fin 2 → K)
    {κ c : K} (hκ : κ ≠ 0) (x a q z : K) :
    eval ![x, a, a, a, q, q, q, κ * z + c] (d1Family13 M N κ c) =
      (a - z) * (κ * x + c - q) * mEval M a q := by
  have hinv : κ⁻¹ * (κ * z + c - c) = z := by
    rw [add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ hκ, one_mul]
  rw [← aeval_eq_eval, aeval_d1Family13]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, hinv, mEval, Fin.sum_univ_three, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
    Fin.val_two, Evec, E0, E1, E2, Fvec, F0, F1]
  ring

/-- On `M3` (`x₁ = x₂ = a, x₅ = x₆ = b`), `d1Family13 M N κ c` at `(x, a, a, r, q, b, b, κ z + c)`
equals `(r - z)(κ x + c - q) m(a, b) + N 1 1 (a - z)(a - r)(κ x + c - b)(q - b)`. -/
theorem eval_d1Family13_M3 (M : Fin 3 → Fin 3 → K) (N : Fin 2 → Fin 2 → K)
    {κ c : K} (hκ : κ ≠ 0) (x a r q b z : K) :
    eval ![x, a, a, r, q, b, b, κ * z + c] (d1Family13 M N κ c) =
      (r - z) * (κ * x + c - q) * mEval M a b +
        N 1 1 * (a - z) * (a - r) * (κ * x + c - b) * (q - b) := by
  have hinv : κ⁻¹ * (κ * z + c - c) = z := by
    rw [add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ hκ, one_mul]
  rw [← aeval_eq_eval, aeval_d1Family13]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, hinv, mEval, Fin.sum_univ_three, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
    Fin.val_two, Evec, E0, E1, E2, Fvec, F0, F1]
  ring

/-- On `up₁` at `w = κ b + c`: `d1Family13 M N κ c` at `(a, q, q, b, κ a + c, κ z + c, κ z + c, κ b + c)`
equals `N 1 1 * κ² * (q - b)² * (a - z)²`. -/
theorem eval_d1Family13_up1_at_Yb (M : Fin 3 → Fin 3 → K) (N : Fin 2 → Fin 2 → K)
    {κ c : K} (hκ : κ ≠ 0) (a q b z : K) :
    eval ![a, q, q, b, κ * a + c, κ * z + c, κ * z + c, κ * b + c] (d1Family13 M N κ c) =
      N 1 1 * κ ^ 2 * (q - b) ^ 2 * (a - z) ^ 2 := by
  have hinv : κ⁻¹ * (κ * b + c - c) = b := by
    rw [add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ hκ, one_mul]
  rw [← aeval_eq_eval, aeval_d1Family13]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, hinv, Fin.sum_univ_three, Fin.sum_univ_two, Evec, E0, E1, E2, Fvec, F0, F1]
  ring

/-- Existence of a generic 5-tuple `(u, a, r, q, b) ∈ K⁵` for the `N 1 1 = 0` specialization. -/
private theorem exists_n11_generic_point [CharZero K] {M : Fin 3 → Fin 3 → K} {n11 κ c : K}
    (hκ : κ ≠ 0) (hM : M ≠ 0) (hn11 : n11 ≠ 0) :
    ∃ u a r q b : K,
      u ≠ q ∧ u ≠ b ∧ q ≠ b ∧ a ≠ r ∧ mEval M a q ≠ 0 ∧ mEval M a b ≠ 0 ∧
      let den := (u - q) * mEval M a b + n11 * (a - r) * (u - b) * (q - b)
      let num := r * (u - q) * mEval M a b + a * n11 * (a - r) * (u - b) * (q - b)
      let z := num / den
      den ≠ 0 ∧ r - z ≠ 0 ∧ a - z ≠ 0 ∧ mEval M b (κ * z + c) ≠ 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  let denP : MvPolynomial (Fin 5) K :=
    (X 0 - X 3) * mPoly M 1 4 + C n11 * (X 1 - X 2) * (X 0 - X 4) * (X 3 - X 4)
  let numP : MvPolynomial (Fin 5) K :=
    X 2 * (X 0 - X 3) * mPoly M 1 4 + C n11 * X 1 * (X 1 - X 2) * (X 0 - X 4) * (X 3 - X 4)
  let yzNum : MvPolynomial (Fin 5) K := C κ * numP + C c * denP
  let mUp4P : MvPolynomial (Fin 5) K :=
    ∑ i : Fin 3, ∑ j : Fin 3,
      C (M i j) * (X 4) ^ i.val * yzNum ^ j.val * denP ^ (2 - j.val)
  have hden_mUp4_ne : denP ≠ 0 ∧ mUp4P ≠ 0 := by
    have hm_ab : mPoly M (0 : Fin 3) 1 ≠ 0 := mPoly_ne_zero hM (by decide)
    have hm_br : (∑ i : Fin 3, ∑ j : Fin 3,
        C (M i j) * (X 1 : MvPolynomial (Fin 3) K) ^ i.val * (C κ * X 2 + C c) ^ j.val) ≠ 0 := by
      let φ : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 3) K :=
        aeval (![X 0, X 1, C κ * X 2 + C c] : Fin 3 → MvPolynomial (Fin 3) K)
      let ψ : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 3) K :=
        aeval (![X 0, X 1, C κ⁻¹ * (X 2 - C c)] : Fin 3 → MvPolynomial (Fin 3) K)
      have hψφ : ψ.comp φ = AlgHom.id K (MvPolynomial (Fin 3) K) := by
        apply MvPolynomial.algHom_ext
        intro i
        match i with
        | 0 => simp only [AlgHom.comp_apply, AlgHom.id_apply, φ, ψ, aeval_X, Matrix.cons_val]
        | 1 => simp only [AlgHom.comp_apply, AlgHom.id_apply, φ, ψ, aeval_X, Matrix.cons_val]
        | 2 =>
          simp only [AlgHom.comp_apply, AlgHom.id_apply, φ, ψ, aeval_X, Matrix.cons_val,
            map_add, map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hκ, map_one, one_mul, sub_add_cancel]
      have hφ_eq : φ (mPoly M 1 2) =
          ∑ i : Fin 3, ∑ j : Fin 3,
            C (M i j) * (X 1 : MvPolynomial (Fin 3) K) ^ i.val * (C κ * X 2 + C c) ^ j.val := by
        simp [φ, mPoly, map_sum, map_mul, map_pow]
      rw [← hφ_eq]
      intro h0
      have h1 := AlgHom.congr_fun hψφ (mPoly M 1 2)
      rw [AlgHom.comp_apply, h0, map_zero, AlgHom.id_apply] at h1
      exact mPoly_ne_zero hM (u := (1 : Fin 3)) (v := 2) (by decide) h1.symm
    obtain ⟨v, hv⟩ := exists_eval_ne_zero_iff.mpr (mul_ne_zero hm_ab hm_br)
    rw [map_mul] at hv
    have hm1 : mEval M (v 0) (v 1) ≠ 0 := by
      simpa [mPoly, mEval, map_sum, map_mul, map_pow] using left_ne_zero_of_mul hv
    have hm2 : mEval M (v 1) (κ * v 2 + c) ≠ 0 := by
      simpa [mEval, map_sum, map_mul, map_pow] using right_ne_zero_of_mul hv
    let pt5 : Fin 5 → K := ![v 1 + 1, v 0, v 2, v 1, v 1]
    have hden_ev : eval pt5 denP = mEval M (v 0) (v 1) := by
      simp only [denP, pt5, mPoly, mEval, map_add, map_sub, map_mul, map_sum, map_pow, eval_C,
        eval_X, Algebra.algebraMap_self, RingHom.id_apply, Matrix.cons_val]
      ring
    have hnum_ev : eval pt5 numP = v 2 * mEval M (v 0) (v 1) := by
      simp only [numP, pt5, mPoly, mEval, map_add, map_sub, map_mul, map_sum, map_pow, eval_C,
        eval_X, Algebra.algebraMap_self, RingHom.id_apply, Matrix.cons_val]
      ring
    have hyz_ev : eval pt5 yzNum = (κ * v 2 + c) * mEval M (v 0) (v 1) := by
      simp only [yzNum, map_add, map_mul, eval_C, hnum_ev, hden_ev]; ring
    have hmUp4_ev : eval pt5 mUp4P = mEval M (v 0) (v 1) ^ 2 * mEval M (v 1) (κ * v 2 + c) := by
      have h1 : eval pt5 mUp4P = ∑ i : Fin 3, ∑ j : Fin 3,
          M i j * (pt5 4) ^ i.val * (eval pt5 yzNum) ^ j.val * (eval pt5 denP) ^ (2 - j.val) := by
        simp only [mUp4P, map_sum, map_mul, map_pow, eval_C, eval_X]
      have hpt4 : pt5 4 = v 1 := rfl
      rw [h1, hpt4, hyz_ev, hden_ev]
      have hhom : ∀ x y t : K,
          ∑ i : Fin 3, ∑ j : Fin 3, M i j * x ^ i.val * (y * t) ^ j.val * t ^ (2 - j.val) =
            t ^ 2 * mEval M x y := fun x y t => by
        simp only [mEval, Algebra.algebraMap_self, RingHom.id_apply, Fin.sum_univ_three,
          Fin.val_zero, Fin.val_one, Fin.val_two]
        ring
      exact hhom (v 1) (κ * v 2 + c) (mEval M (v 0) (v 1))
    exact ⟨fun h0 => hm1 (by rw [← hden_ev, h0, map_zero]),
      fun h0 => mul_ne_zero (pow_ne_zero 2 hm1) hm2 (by rw [← hmUp4_ev, h0, map_zero])⟩
  have hdiff_ne : ∀ (i j : Fin 5), i ≠ j → (X i - X j : MvPolynomial (Fin 5) K) ≠ 0 := fun i j hij h0 => by
    have hev := congrArg (MvPolynomial.eval (fun k : Fin 5 => if k = i then (1 : K) else 0)) h0
    simp [hij.symm] at hev
  have hprod_ne :
      (X 0 - X 3 : MvPolynomial (Fin 5) K) * (X 0 - X 4) * (X 3 - X 4) * (X 1 - X 2) *
        mPoly M 1 3 * mPoly M 1 4 * denP * mUp4P ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (hdiff_ne 0 3 (by decide)) (hdiff_ne 0 4 (by decide))) (hdiff_ne 3 4 (by decide)))
      (hdiff_ne 1 2 (by decide))) (mPoly_ne_zero hM (by decide))) (mPoly_ne_zero hM (by decide)))
      hden_mUp4_ne.1) hden_mUp4_ne.2
  obtain ⟨v, hv⟩ := exists_eval_ne_zero_iff.mpr hprod_ne
  simp only [map_mul, map_sub, eval_X] at hv
  set u := v 0; set a := v 1; set r := v 2; set q := v 3; set b := v 4
  have huq : u ≠ q := sub_ne_zero.mp (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
    (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hv)))))))
  have hub : u ≠ b := sub_ne_zero.mp (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
    (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hv)))))))
  have hqb : q ≠ b := sub_ne_zero.mp (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
    (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hv))))))
  have har : a ≠ r := sub_ne_zero.mp (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
    (left_ne_zero_of_mul (left_ne_zero_of_mul hv)))))
  have hmaq : mEval M a q ≠ 0 := by
    have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hv)))
    simpa [mPoly, mEval, map_sum, map_mul, map_pow] using h1
  have hmab : mEval M a b ≠ 0 := by
    have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hv))
    simpa [mPoly, mEval, map_sum, map_mul, map_pow] using h1
  have hden_ne : eval v denP ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hv)
  have hmUp4_ne : eval v mUp4P ≠ 0 := right_ne_zero_of_mul hv
  have hm_ev14 : eval v (mPoly M 1 4) = mEval M a b := by
    simp only [mPoly, mEval, map_sum, map_mul, map_pow, eval_C, eval_X,
      Algebra.algebraMap_self, RingHom.id_apply, a, b]
  have hden_eq : eval v denP = (u - q) * mEval M a b + n11 * (a - r) * (u - b) * (q - b) := by
    simp only [denP, map_add, map_sub, map_mul, eval_C, eval_X, hm_ev14, u, a, r, q, b]
  have hnum_eq : eval v numP = r * (u - q) * mEval M a b + a * n11 * (a - r) * (u - b) * (q - b) := by
    simp only [numP, map_add, map_sub, map_mul, eval_C, eval_X, hm_ev14, u, a, r, q, b]; ring
  let z : K := eval v numP / eval v denP
  have hzr : r - z ≠ 0 := by
    intro h0
    have hz_eq : z = r := (sub_eq_zero.mp h0).symm
    have h1 : eval v numP = r * eval v denP := by rw [← hz_eq]; exact (div_mul_cancel₀ _ hden_ne).symm
    rw [hnum_eq, hden_eq] at h1
    have h2 : n11 * (a - r) ^ 2 * (u - b) * (q - b) = 0 := by linear_combination h1
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hn11 (pow_ne_zero 2 (sub_ne_zero.mpr har)))
      (sub_ne_zero.mpr hub)) (sub_ne_zero.mpr hqb) h2
  have hza : a - z ≠ 0 := by
    intro h0
    have hz_eq : z = a := (sub_eq_zero.mp h0).symm
    have h1 : eval v numP = a * eval v denP := by rw [← hz_eq]; exact (div_mul_cancel₀ _ hden_ne).symm
    rw [hnum_eq, hden_eq] at h1
    have h2 : (r - a) * (u - q) * mEval M a b = 0 := by linear_combination h1
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr har.symm) (sub_ne_zero.mpr huq)) hmab h2
  have hm_up4 : mEval M b (κ * z + c) ≠ 0 := by
    have hrel : eval v mUp4P = eval v denP ^ 2 * mEval M b (κ * z + c) := by
      have hyz : eval v yzNum = (κ * z + c) * eval v denP := by
        simp only [yzNum, map_add, map_mul, eval_C, z]; field_simp [hden_ne]
      simp only [mUp4P, mEval, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
        Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 from rfl, pow_zero, pow_one,
        map_add, map_mul, map_pow, map_one, eval_C, eval_X, Algebra.algebraMap_self, RingHom.id_apply, hyz, b]
      ring
    intro h0; rw [h0, mul_zero] at hrel; exact hmUp4_ne hrel
  refine ⟨u, a, r, q, b, huq, hub, hqb, har, hmaq, hmab, ?_, ?_, ?_, ?_⟩
  · simpa [← hden_eq] using hden_ne
  · simpa [← hnum_eq, ← hden_eq, z] using hzr
  · simpa [← hnum_eq, ← hden_eq, z] using hza
  · simpa [← hnum_eq, ← hden_eq, z] using hm_up4

/-- **Proposition 28.1 (`N 1 1 = 0`, proved directly from `crossPoly 0 3 = 0`)**:
over `[CharZero K]`, if `κ ≠ 0`, `M ≠ 0`, and `GoodRule (d1Family13 M N κ c)`, then `N 1 1 = 0`. -/
theorem d1Family13_N11_eq_zero [CharZero K] {M : Fin 3 → Fin 3 → K} {N : Fin 2 → Fin 2 → K}
    {κ c : K} (hκ : κ ≠ 0) (hM : M ≠ 0) (hGood : GoodRule (d1Family13 M N κ c)) :
    N 1 1 = 0 := by
  by_contra hN11
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  set R := d1Family13 M N κ c
  obtain ⟨hR, _, _, hGA⟩ := hGood
  obtain ⟨u, a, r, q, b, huq, hub, hqb, har, hmaq, hmab, hden_ne, hzr, hza, hm_up4⟩ :=
    exists_n11_generic_point (c := c) hκ hM hN11
  set den : K := (u - q) * mEval M a b + N 1 1 * (a - r) * (u - b) * (q - b)
  set num : K := r * (u - q) * mEval M a b + a * N 1 1 * (a - r) * (u - b) * (q - b)
  set z : K := num / den
  let x : K := κ⁻¹ * (u - c)
  have hux : κ * x + c = u := by
    simp only [x]; rw [← mul_assoc, mul_inv_cancel₀ hκ, one_mul, sub_add_cancel]
  -- Evaluate `crossPoly 0 3 = 0` at `w := n11Pt x a r q b`
  let w : Fin 11 → K := n11Pt x a r q b
  -- Compute lower face 0 (`123`) slope and solve
  have htk : ∀ t : K, t = κ * (κ⁻¹ * (t - c)) + c := fun t => by
    rw [← mul_assoc, mul_inv_cancel₀ hκ, one_mul, sub_add_cancel]
  have hf0 : ∀ t : K, evalP R (update ((initialOfCoords w).lowerFace 0) 7 t) =
      (a - κ⁻¹ * (t - c)) * (u - q) * mEval M a q := fun t => by
    have hu : update ((initialOfCoords w).lowerFace 0) 7 t =
        ![x, a, a, a, q, q, q, κ * (κ⁻¹ * (t - c)) + c] := by
      ext i; fin_cases i
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact htk t
    rw [evalP, hu, eval_d1Family13_level M N hκ, hux]
  have hreg0 : slope (evalP R) ((initialOfCoords w).lowerFace 0) ≠ 0 := by
    rw [slope, hf0 1, hf0 0]
    have hs : (a - κ⁻¹ * (1 - c)) * (u - q) * mEval M a q -
        (a - κ⁻¹ * (0 - c)) * (u - q) * mEval M a q = -κ⁻¹ * (u - q) * mEval M a q := by ring
    rw [hs]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hκ)) (sub_ne_zero.mpr huq)) hmaq
  have hsol0 : solve (evalP R) ((initialOfCoords w).lowerFace 0) = κ * a + c := by
    have hroot : evalP R (update ((initialOfCoords w).lowerFace 0) 7 (κ * a + c)) = 0 := by
      rw [hf0]; have hinv : κ⁻¹ * (κ * a + c - c) = a := by
        rw [add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ hκ, one_mul]
      rw [hinv, sub_self, zero_mul, zero_mul]
    have hlin := multiAffine_evalP hR ((initialOfCoords w).lowerFace 0) 7 (κ * a + c)
    rw [hroot] at hlin
    rw [solve, div_eq_iff hreg0]
    unfold slope; linear_combination hlin
  -- Compute lower faces 1, 2, 3 (`124, 134, 234`) slopes and solves
  have hf123 : ∀ ℓ : Fin 4, ℓ ≠ 0 → ∀ t : K,
      evalP R (update ((initialOfCoords w).lowerFace ℓ) 7 t) =
        (r - κ⁻¹ * (t - c)) * (u - q) * mEval M a b +
          N 1 1 * (a - κ⁻¹ * (t - c)) * (a - r) * (u - b) * (q - b) := fun ℓ hℓ t => by
    have hu : update ((initialOfCoords w).lowerFace ℓ) 7 t =
        ![x, a, a, r, q, b, b, κ * (κ⁻¹ * (t - c)) + c] := by
      fin_cases ℓ
      · exact absurd rfl hℓ
      · ext i; fin_cases i <;> first | rfl | exact htk t
      · ext i; fin_cases i <;> first | rfl | exact htk t
      · ext i; fin_cases i <;> first | rfl | exact htk t
    rw [evalP, hu, eval_d1Family13_M3 M N hκ, hux]
  have hreg123 : ∀ ℓ : Fin 4, ℓ ≠ 0 → slope (evalP R) ((initialOfCoords w).lowerFace ℓ) ≠ 0 := by
    intro ℓ hℓ
    rw [slope, hf123 ℓ hℓ 1, hf123 ℓ hℓ 0]
    have hs : ((r - κ⁻¹ * (1 - c)) * (u - q) * mEval M a b +
          N 1 1 * (a - κ⁻¹ * (1 - c)) * (a - r) * (u - b) * (q - b)) -
        ((r - κ⁻¹ * (0 - c)) * (u - q) * mEval M a b +
          N 1 1 * (a - κ⁻¹ * (0 - c)) * (a - r) * (u - b) * (q - b)) =
        -κ⁻¹ * den := by simp only [den]; ring
    rw [hs]
    exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hκ)) hden_ne
  have hreg : ∀ ℓ : Fin 4, slope (evalP R) ((initialOfCoords w).lowerFace ℓ) ≠ 0 := fun ℓ => by
    by_cases h0 : ℓ = 0
    · subst h0; exact hreg0
    · exact hreg123 ℓ h0
  have hsol123 : ∀ ℓ : Fin 4, ℓ ≠ 0 →
      solve (evalP R) ((initialOfCoords w).lowerFace ℓ) = κ * z + c := fun ℓ hℓ => by
    have hroot : evalP R (update ((initialOfCoords w).lowerFace ℓ) 7 (κ * z + c)) = 0 := by
      rw [hf123 ℓ hℓ]
      have hinv : κ⁻¹ * (κ * z + c - c) = z := by
        rw [add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ hκ, one_mul]
      rw [hinv]
      have hlin : (r - z) * (u - q) * mEval M a b + N 1 1 * (a - z) * (a - r) * (u - b) * (q - b) =
          num - z * den := by simp only [num, den]; ring
      rw [hlin, div_mul_cancel₀ _ hden_ne, sub_self]
    have hlin := multiAffine_evalP hR ((initialOfCoords w).lowerFace ℓ) 7 (κ * z + c)
    rw [hroot] at hlin
    rw [solve, div_eq_iff (hreg123 ℓ hℓ)]
    unfold slope; linear_combination hlin
  -- Evaluate `crossPoly 0 3 = 0` at `w`
  have hcr := congrArg (MvPolynomial.eval w) (O2ConjSInfra.crossPoly_eq_zero_of_genericAgree hR hGA 0 3)
  rw [crossPoly, map_sub, map_mul, map_mul, map_zero, sub_eq_zero,
    eval_upperB (multiAffine_evalP hR) w 0 (fun j => hreg _),
    eval_upperA (multiAffine_evalP hR) w 0 (fun j => hreg _),
    eval_upperB (multiAffine_evalP hR) w 3 (fun j => hreg _),
    eval_upperA (multiAffine_evalP hR) w 3 (fun j => hreg _)] at hcr
  have hd0 : (∏ j, slope (evalP R) ((initialOfCoords w).lowerFace (upperLow 0 j))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => hreg _
  have hd3 : (∏ j, slope (evalP R) ((initialOfCoords w).lowerFace (upperLow 3 j))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => hreg _
  have hcr' : evalP R (update ((initialOfCoords w).upperFace (evalP R) 0) 7 0) *
      slope (evalP R) ((initialOfCoords w).upperFace (evalP R) 3) =
      slope (evalP R) ((initialOfCoords w).upperFace (evalP R) 0) *
      evalP R (update ((initialOfCoords w).upperFace (evalP R) 3) 7 0) := by
    have hmul : (∏ j, slope (evalP R) ((initialOfCoords w).lowerFace (upperLow 0 j))) *
        (∏ j, slope (evalP R) ((initialOfCoords w).lowerFace (upperLow 3 j))) *
        (evalP R (update ((initialOfCoords w).upperFace (evalP R) 0) 7 0) *
          slope (evalP R) ((initialOfCoords w).upperFace (evalP R) 3) -
          slope (evalP R) ((initialOfCoords w).upperFace (evalP R) 0) *
          evalP R (update ((initialOfCoords w).upperFace (evalP R) 3) 7 0)) = 0 := by
      linear_combination hcr
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hd0 hd3))
  -- Compute `up₄` (`upperFace 3`) slope and root at `κ b + c`
  have hup4_ev : ∀ t : K, evalP R (update ((initialOfCoords w).upperFace (evalP R) 3) 7 t) =
      (b - κ⁻¹ * (t - c)) * (κ * r + c - (κ * z + c)) * mEval M b (κ * z + c) := fun t => by
    have hu : update ((initialOfCoords w).upperFace (evalP R) 3) 7 t =
        ![r, b, b, b, κ * z + c, κ * z + c, κ * z + c, κ * (κ⁻¹ * (t - c)) + c] := by
      ext i; fin_cases i
      · simp [Initial.upperFace, Initial.faceUpper₄, face, initialOfCoords, w, n11Pt]
      · simp [Initial.upperFace, Initial.faceUpper₄, face, initialOfCoords, w, n11Pt]
      · simp [Initial.upperFace, Initial.faceUpper₄, face, initialOfCoords, w, n11Pt]
      · simp [Initial.upperFace, Initial.faceUpper₄, face, initialOfCoords, w, n11Pt]
      · exact hsol123 1 (by decide)
      · exact hsol123 2 (by decide)
      · exact hsol123 3 (by decide)
      · exact htk t
    rw [evalP, hu, eval_d1Family13_level M N hκ]
  have hup4_slope : slope (evalP R) ((initialOfCoords w).upperFace (evalP R) 3) ≠ 0 := by
    rw [slope, hup4_ev 1, hup4_ev 0]
    have hs : (b - κ⁻¹ * (1 - c)) * (κ * r + c - (κ * z + c)) * mEval M b (κ * z + c) -
        (b - κ⁻¹ * (0 - c)) * (κ * r + c - (κ * z + c)) * mEval M b (κ * z + c) =
        -(r - z) * mEval M b (κ * z + c) := by
      have hk : κ⁻¹ * κ = 1 := inv_mul_cancel₀ hκ
      linear_combination -(r - z) * mEval M b (κ * z + c) * hk
    rw [hs]
    exact mul_ne_zero (neg_ne_zero.mpr hzr) hm_up4
  have hup4_root : evalP R (update ((initialOfCoords w).upperFace (evalP R) 3) 7 (κ * b + c)) = 0 := by
    rw [hup4_ev]
    have hinv : κ⁻¹ * (κ * b + c - c) = b := by
      rw [add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ hκ, one_mul]
    rw [hinv, sub_self, zero_mul, zero_mul]
  -- Evaluate `up₁` (`upperFace 0`) at `κ b + c`
  have hup1_val : evalP R (update ((initialOfCoords w).upperFace (evalP R) 0) 7 (κ * b + c)) =
      N 1 1 * κ ^ 2 * (q - b) ^ 2 * (a - z) ^ 2 := by
    have hu : update ((initialOfCoords w).upperFace (evalP R) 0) 7 (κ * b + c) =
        ![a, q, q, b, κ * a + c, κ * z + c, κ * z + c, κ * b + c] := by
      ext i; fin_cases i
      · simp [Initial.upperFace, Initial.faceUpper₁, face, initialOfCoords, w, n11Pt]
      · simp [Initial.upperFace, Initial.faceUpper₁, face, initialOfCoords, w, n11Pt]
      · simp [Initial.upperFace, Initial.faceUpper₁, face, initialOfCoords, w, n11Pt]
      · simp [Initial.upperFace, Initial.faceUpper₁, face, initialOfCoords, w, n11Pt]
      · exact hsol0
      · exact hsol123 1 (by decide)
      · exact hsol123 2 (by decide)
      · simp
    rw [evalP, hu, eval_d1Family13_up1_at_Yb M N hκ]
  -- Combine `hcr'`, `hup4_root`, `hup4_slope`, and `hup1_val` to get a contradiction
  have hlin1 := multiAffine_evalP hR ((initialOfCoords w).upperFace (evalP R) 0) 7 (κ * b + c)
  have hlin4 := multiAffine_evalP hR ((initialOfCoords w).upperFace (evalP R) 3) 7 (κ * b + c)
  rw [hup4_root] at hlin4
  have hmul0 : evalP R (update ((initialOfCoords w).upperFace (evalP R) 0) 7 (κ * b + c)) *
      slope (evalP R) ((initialOfCoords w).upperFace (evalP R) 3) = 0 := by
    unfold slope at hcr' ⊢
    linear_combination (evalP R (update ((initialOfCoords w).upperFace (evalP R) 3) 7 1) -
        evalP R (update ((initialOfCoords w).upperFace (evalP R) 3) 7 0)) * hlin1 -
      (evalP R (update ((initialOfCoords w).upperFace (evalP R) 0) 7 1) -
        evalP R (update ((initialOfCoords w).upperFace (evalP R) 0) 7 0)) * hlin4 + hcr'
  have hup1_zero := (mul_eq_zero.mp hmul0).resolve_right hup4_slope
  rw [hup1_val] at hup1_zero
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hN11 (pow_ne_zero 2 hκ))
    (pow_ne_zero 2 (sub_ne_zero.mpr hqb))) (pow_ne_zero 2 hza) hup1_zero

/-- **Proposition 28.1 (`N 0 0 = 0`)**: follows from `d1Family13_N11_eq_zero` via `Symmetry.gen 2`. -/
theorem d1Family13_N00_eq_zero [CharZero K] {M : Fin 3 → Fin 3 → K} {N : Fin 2 → Fin 2 → K}
    {κ c : K} (hκ : κ ≠ 0) (hM : M ≠ 0) (hGood : GoodRule (d1Family13 M N κ c)) :
    N 0 0 = 0 := by
  have hGood' : GoodRule (d1Family13 M (fun a b => N (1 - a) (1 - b)) κ c) := by
    rw [← rename_gen_two_d1Family13]
    exact (goodRule_rename_gen_two_iff (d1Family13 M N κ c)).mpr hGood
  simpa using d1Family13_N11_eq_zero hκ hM hGood'

/-- **Complete unconditional exclusion of the 13-coefficient alternating D1 family (27.1)**:
no irreducible, full-support, GA member `d1Family13 M N κ c` with `κ ≠ 0` and `M ≠ 0` exists
over a characteristic-zero field `K`. -/
theorem d1Family13_false [CharZero K] {M : Fin 3 → Fin 3 → K} {N : Fin 2 → Fin 2 → K}
    {κ c : K} (hκ : κ ≠ 0) (hM : M ≠ 0) (hGood : GoodRule (d1Family13 M N κ c)) : False := by
  have h00 : N 0 0 = 0 := d1Family13_N00_eq_zero hκ hM hGood
  have h11 : N 1 1 = 0 := d1Family13_N11_eq_zero hκ hM hGood
  rw [d1Family13_eq_d1Rule_of_diag_zero M N κ c h00 h11] at hGood
  exact d1_global_false hκ hM hGood

/-! ## Section 3: Elementary diagonal lemmas and Proposition 27.1 (§§27.1–27.3) -/

private theorem coeff_add' {σ A : Type*} [CommRing A] (P Q : MvPolynomial σ A) (d : σ →₀ ℕ) :
    (P + Q).coeff d = P.coeff d + Q.coeff d := rfl

private theorem coeff_sub' {σ A : Type*} [CommRing A] (P Q : MvPolynomial σ A) (d : σ →₀ ℕ) :
    (P - Q).coeff d = P.coeff d - Q.coeff d := rfl

private theorem coeff_eq_zero_of_degreeOf_lt' {σ A : Type*} [CommRing A]
    {P : MvPolynomial σ A} {i : σ} {d : σ →₀ ℕ} (h : P.degreeOf i < d i) :
    P.coeff d = 0 := by
  by_contra hne
  exact not_le_of_gt h (le_degreeOf_of_mem_support i (mem_support_iff.mpr hne))

private theorem degreeOf_pderiv_le' {σ A : Type*} [CommRing A] [DecidableEq σ]
    (i j : σ) (P : MvPolynomial σ A) :
    (pderiv i P).degreeOf j ≤ P.degreeOf j := by
  rw [degreeOf_le_iff]
  intro d hd
  have hne : P.coeff (d + Finsupp.single i 1) ≠ 0 := by
    intro h0
    apply mem_support_iff.mp hd
    rw [coeff_pderiv, h0, zero_mul]
  have hle := le_degreeOf_of_mem_support j (mem_support_iff.mpr hne)
  exact le_trans (by simp [Finsupp.add_apply]) hle

private theorem C_mul_X_eq_monomial {σ A : Type*} [CommRing A] (a : A) (i : σ) :
    (C a * X i : MvPolynomial σ A) = monomial (Finsupp.single i 1) a := by
  rw [show (X i : MvPolynomial σ A) = (X i) ^ 1 from (pow_one _).symm, C_mul_X_pow_eq_monomial]

private theorem monomial_mul_X {σ A : Type*} [CommRing A] (m : σ →₀ ℕ) (a : A) (i : σ) :
    (monomial m a * X i : MvPolynomial σ A) = monomial (m + Finsupp.single i 1) a := by
  rw [X, monomial_mul_monomial, mul_one]

/-- **Three-variable diagonal lemma (§27.1)**: a multiaffine 3-variable polynomial `P` over a
`K`-algebra `A` (`[CharZero K]`) whose value and all three first partial derivatives vanish on
the diagonal `(X 0, X 0, X 0)` is identically zero. -/
theorem polyMA3_eq_zero_of_diag_val_grad [CharZero K] {A : Type*} [CommRing A] [Algebra K A]
    {P : MvPolynomial (Fin 3) A} (hMA : ∀ i : Fin 3, P.degreeOf i ≤ 1)
    (hval : aeval (![X 0, X 0, X 0] : Fin 3 → MvPolynomial (Fin 1) A) P = 0)
    (hgrad : ∀ i : Fin 3, aeval (![X 0, X 0, X 0] : Fin 3 → MvPolynomial (Fin 1) A) (pderiv i P) = 0) :
    P = 0 := by
  let e : Fin 3 → (Fin 3 →₀ ℕ) := fun i => Finsupp.single i 1
  let c0 := P.coeff 0
  let c1 := P.coeff (e 0); let c2 := P.coeff (e 1); let c3 := P.coeff (e 2)
  let c12 := P.coeff (e 0 + e 1); let c13 := P.coeff (e 0 + e 2); let c23 := P.coeff (e 1 + e 2)
  let c123 := P.coeff (e 0 + e 1 + e 2)
  have hexp : P = C c0 + C c1 * X 0 + C c2 * X 1 + C c3 * X 2 +
      C c12 * X 0 * X 1 + C c13 * X 0 * X 2 + C c23 * X 1 * X 2 +
      C c123 * X 0 * X 1 * X 2 := by
    have hrhs : C c0 + C c1 * X 0 + C c2 * X 1 + C c3 * X 2 +
        C c12 * X 0 * X 1 + C c13 * X 0 * X 2 + C c23 * X 1 * X 2 +
        C c123 * X 0 * X 1 * X 2 =
        monomial 0 c0 + monomial (e 0) c1 + monomial (e 1) c2 + monomial (e 2) c3 +
        monomial (e 0 + e 1) c12 + monomial (e 0 + e 2) c13 + monomial (e 1 + e 2) c23 +
        monomial (e 0 + e 1 + e 2) c123 := by
      simp only [e, C_mul_X_eq_monomial, monomial_mul_X]
      rw [C_apply]
    rw [hrhs]
    ext d
    simp only [coeff_add', coeff_monomial]
    by_cases hle : ∀ i : Fin 3, d i ≤ 1
    · have hd0 : d 0 = 0 ∨ d 0 = 1 := by have := hle 0; omega
      have hd1 : d 1 = 0 ∨ d 1 = 1 := by have := hle 1; omega
      have hd2 : d 2 = 0 ∨ d 2 = 1 := by have := hle 2; omega
      rcases hd0 with h0 | h0 <;> rcases hd1 with h1 | h1 <;> rcases hd2 with h2 | h2
      · have hd : d = 0 := by ext i; fin_cases i <;> simp [h0, h1, h2]
        subst hd; simp [c0, e, Finsupp.ext_iff, Fin.forall_fin_succ]
      · have hd : d = e 2 := by ext i; fin_cases i <;> simp [e, h0, h1, h2]
        subst hd; simp [c3, e, Finsupp.ext_iff, Fin.forall_fin_succ]
      · have hd : d = e 1 := by ext i; fin_cases i <;> simp [e, h0, h1, h2]
        subst hd; simp [c2, e, Finsupp.ext_iff, Fin.forall_fin_succ]
      · have hd : d = e 1 + e 2 := by ext i; fin_cases i <;> simp [e, h0, h1, h2]
        subst hd; simp [c23, e, Finsupp.ext_iff, Fin.forall_fin_succ]
      · have hd : d = e 0 := by ext i; fin_cases i <;> simp [e, h0, h1, h2]
        subst hd; simp [c1, e, Finsupp.ext_iff, Fin.forall_fin_succ]
      · have hd : d = e 0 + e 2 := by ext i; fin_cases i <;> simp [e, h0, h1, h2]
        subst hd; simp [c13, e, Finsupp.ext_iff, Fin.forall_fin_succ]
      · have hd : d = e 0 + e 1 := by ext i; fin_cases i <;> simp [e, h0, h1, h2]
        subst hd; simp [c12, e, Finsupp.ext_iff, Fin.forall_fin_succ]
      · have hd : d = e 0 + e 1 + e 2 := by ext i; fin_cases i <;> simp [e, h0, h1, h2]
        subst hd; simp [c123, e, Finsupp.ext_iff, Fin.forall_fin_succ]
    · push Not at hle
      obtain ⟨i, hi⟩ := hle
      rw [coeff_eq_zero_of_degreeOf_lt' (lt_of_le_of_lt (hMA i) hi)]
      have hne : ∀ m : Fin 3 →₀ ℕ, m i ≤ 1 → m ≠ d := fun m hm hmd => by
        subst hmd; omega
      have h0 : (0 : Fin 3 →₀ ℕ) ≠ d := hne 0 (by simp)
      have h1 : e 0 ≠ d := hne (e 0) (by fin_cases i <;> simp [e])
      have h2 : e 1 ≠ d := hne (e 1) (by fin_cases i <;> simp [e])
      have h3 : e 2 ≠ d := hne (e 2) (by fin_cases i <;> simp [e])
      have h12 : e 0 + e 1 ≠ d := hne (e 0 + e 1) (by fin_cases i <;> simp [e])
      have h13 : e 0 + e 2 ≠ d := hne (e 0 + e 2) (by fin_cases i <;> simp [e])
      have h23 : e 1 + e 2 ≠ d := hne (e 1 + e 2) (by fin_cases i <;> simp [e])
      have h123 : e 0 + e 1 + e 2 ≠ d := hne (e 0 + e 1 + e 2) (by fin_cases i <;> simp [e])
      simp [h0, h1, h2, h3, h12, h13, h23, h123]
  -- Helper: extract coefficient of `(X 0)^n` in `C a0 + C a1 * X 0 + C a2 * X 0^2 + C a3 * X 0^3 = 0`
  have hpoly1 : ∀ a0 a1 a2 a3 : A,
      (C a0 + C a1 * X 0 + C a2 * (X 0 : MvPolynomial (Fin 1) A) ^ 2 + C a3 * (X 0) ^ 3 = 0) →
      a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := fun a0 a1 a2 a3 h => by
    have hmon : C a0 + C a1 * X 0 + C a2 * (X 0 : MvPolynomial (Fin 1) A) ^ 2 + C a3 * (X 0) ^ 3 =
        monomial 0 a0 + monomial (Finsupp.single 0 1) a1 + monomial (Finsupp.single 0 2) a2 +
        monomial (Finsupp.single 0 3) a3 := by
      rw [C_mul_X_eq_monomial, C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial, C_apply]
    rw [hmon] at h
    have hcoeff : ∀ k : ℕ, (monomial 0 a0 + monomial (Finsupp.single (0 : Fin 1) 1) a1 +
        monomial (Finsupp.single 0 2) a2 + monomial (Finsupp.single 0 3) a3).coeff (Finsupp.single 0 k) = 0 :=
      fun k => by rw [h]; simp
    have hk0 := hcoeff 0; have hk1 := hcoeff 1; have hk2 := hcoeff 2; have hk3 := hcoeff 3
    simp only [coeff_add', coeff_monomial, Finsupp.ext_iff, Fin.forall_fin_succ] at hk0 hk1 hk2 hk3
    exact ⟨by simpa using hk0, by simpa using hk1, by simpa using hk2, by simpa using hk3⟩
  -- Apply `hval`
  have hv_eq : C c0 + C (c1 + c2 + c3) * X 0 + C (c12 + c13 + c23) * (X 0 : MvPolynomial (Fin 1) A) ^ 2 +
      C c123 * (X 0) ^ 3 = 0 := by
    rw [← hval, hexp]
    simp only [map_add, map_mul, aeval_C, aeval_X, Matrix.cons_val, MvPolynomial.algebraMap_eq]
    ring
  obtain ⟨hc0, _, _, hc123⟩ := hpoly1 _ _ _ _ hv_eq
  -- Apply `hgrad 0, 1, 2`
  have hg0 : C c1 + C (c12 + c13) * X 0 + C c123 * (X 0 : MvPolynomial (Fin 1) A) ^ 2 + C 0 * (X 0) ^ 3 = 0 := by
    rw [← hgrad 0, hexp]
    simp [pderiv_mul, pderiv_C, pderiv_X, MvPolynomial.algebraMap_eq]
    ring
  have hg1 : C c2 + C (c12 + c23) * X 0 + C c123 * (X 0 : MvPolynomial (Fin 1) A) ^ 2 + C 0 * (X 0) ^ 3 = 0 := by
    rw [← hgrad 1, hexp]
    simp [pderiv_mul, pderiv_C, pderiv_X, MvPolynomial.algebraMap_eq]
    ring
  have hg2 : C c3 + C (c13 + c23) * X 0 + C c123 * (X 0 : MvPolynomial (Fin 1) A) ^ 2 + C 0 * (X 0) ^ 3 = 0 := by
    rw [← hgrad 2, hexp]
    simp [pderiv_mul, pderiv_C, pderiv_X, MvPolynomial.algebraMap_eq]
    ring
  obtain ⟨hc1, h12_13, _, _⟩ := hpoly1 _ _ _ _ hg0
  obtain ⟨hc2, h12_23, _, _⟩ := hpoly1 _ _ _ _ hg1
  obtain ⟨hc3, h13_23, _, _⟩ := hpoly1 _ _ _ _ hg2
  -- Cancel `2` using `algebraMap K A 2⁻¹`
  have hcancel2 : ∀ a : A, 2 * a = 0 → a = 0 := fun a ha => by
    have h2 : algebraMap K A (2 : K)⁻¹ * (2 * a) = a := by
      rw [← mul_assoc, show (2 : A) = algebraMap K A 2 from (map_ofNat (algebraMap K A) 2).symm,
        ← map_mul, inv_mul_cancel₀ (two_ne_zero (α := K)), map_one, one_mul]
    rw [← h2, ha, mul_zero]
  have hc12 : c12 = 0 := hcancel2 c12 (by linear_combination h12_13 + h12_23 - h13_23)
  have hc13 : c13 = 0 := hcancel2 c13 (by linear_combination h12_13 - h12_23 + h13_23)
  have hc23 : c23 = 0 := hcancel2 c23 (by linear_combination -h12_13 + h12_23 + h13_23)
  rw [hexp, hc0, hc1, hc2, hc3, hc12, hc13, hc23, hc123]
  simp

/-- **Four-variable `J`-space basis theorem (§27.1)**: a multiaffine 4-variable polynomial `Q`
over any commutative ring `A` whose diagonal value vanishes and whose diagonal gradient is
proportional to `(1, -1, 1, -1)` is uniquely an `A`-linear combination of `E₀, E₁, E₂, F₀, F₁`. -/
theorem existsUnique_J_basis_of_diag_alternating {A : Type*} [CommRing A]
    {Q : MvPolynomial (Fin 4) A} (hMA : ∀ i : Fin 4, Q.degreeOf i ≤ 1)
    (hval : aeval (![X 0, X 0, X 0, X 0] : Fin 4 → MvPolynomial (Fin 1) A) Q = 0)
    (hg0 : aeval (![X 0, X 0, X 0, X 0] : Fin 4 → MvPolynomial (Fin 1) A) (pderiv 0 Q + pderiv 3 Q) = 0)
    (hg1 : aeval (![X 0, X 0, X 0, X 0] : Fin 4 → MvPolynomial (Fin 1) A) (pderiv 1 Q - pderiv 3 Q) = 0)
    (hg2 : aeval (![X 0, X 0, X 0, X 0] : Fin 4 → MvPolynomial (Fin 1) A) (pderiv 2 Q + pderiv 3 Q) = 0) :
    ∃! c : (Fin 3 → A) × (Fin 2 → A),
      Q = (∑ i : Fin 3, C (c.1 i) * Evec i (X 0) (X 1) (X 2) (X 3)) +
          ∑ a : Fin 2, C (c.2 a) * Fvec a (X 0) (X 1) (X 2) (X 3) := by
  let e : Fin 4 → (Fin 4 →₀ ℕ) := fun i => Finsupp.single i 1
  -- Extract all 16 squarefree coefficients of `Q`
  let c0 := Q.coeff 0
  let c1 := Q.coeff (e 0); let c2 := Q.coeff (e 1); let c3 := Q.coeff (e 2); let c4 := Q.coeff (e 3)
  let c12 := Q.coeff (e 0 + e 1); let c13 := Q.coeff (e 0 + e 2); let c14 := Q.coeff (e 0 + e 3)
  let c23 := Q.coeff (e 1 + e 2); let c24 := Q.coeff (e 1 + e 3); let c34 := Q.coeff (e 2 + e 3)
  let c123 := Q.coeff (e 0 + e 1 + e 2); let c124 := Q.coeff (e 0 + e 1 + e 3)
  let c134 := Q.coeff (e 0 + e 2 + e 3); let c234 := Q.coeff (e 1 + e 2 + e 3)
  let c1234 := Q.coeff (e 0 + e 1 + e 2 + e 3)
  have hexp : Q =
      C c0 + (C c1 * X 0 + C c2 * X 1 + C c3 * X 2 + C c4 * X 3) +
      (C c12 * X 0 * X 1 + C c13 * X 0 * X 2 + C c14 * X 0 * X 3 +
       C c23 * X 1 * X 2 + C c24 * X 1 * X 3 + C c34 * X 2 * X 3) +
      (C c123 * X 0 * X 1 * X 2 + C c124 * X 0 * X 1 * X 3 +
       C c134 * X 0 * X 2 * X 3 + C c234 * X 1 * X 2 * X 3) +
      C c1234 * X 0 * X 1 * X 2 * X 3 := by
    have hrhs : C c0 + (C c1 * X 0 + C c2 * X 1 + C c3 * X 2 + C c4 * X 3) +
        (C c12 * X 0 * X 1 + C c13 * X 0 * X 2 + C c14 * X 0 * X 3 +
         C c23 * X 1 * X 2 + C c24 * X 1 * X 3 + C c34 * X 2 * X 3) +
        (C c123 * X 0 * X 1 * X 2 + C c124 * X 0 * X 1 * X 3 +
         C c134 * X 0 * X 2 * X 3 + C c234 * X 1 * X 2 * X 3) +
        C c1234 * X 0 * X 1 * X 2 * X 3 =
        monomial 0 c0 + (monomial (e 0) c1 + monomial (e 1) c2 + monomial (e 2) c3 + monomial (e 3) c4) +
        (monomial (e 0 + e 1) c12 + monomial (e 0 + e 2) c13 + monomial (e 0 + e 3) c14 +
         monomial (e 1 + e 2) c23 + monomial (e 1 + e 3) c24 + monomial (e 2 + e 3) c34) +
        (monomial (e 0 + e 1 + e 2) c123 + monomial (e 0 + e 1 + e 3) c124 +
         monomial (e 0 + e 2 + e 3) c134 + monomial (e 1 + e 2 + e 3) c234) +
        monomial (e 0 + e 1 + e 2 + e 3) c1234 := by
      simp only [e, C_mul_X_eq_monomial, monomial_mul_X]
      rw [C_apply]
    rw [hrhs]
    have hsum : Q = ∑ s : Finset (Fin 4), monomial (∑ i ∈ s, e i) (Q.coeff (∑ i ∈ s, e i)) := by
      ext d
      rw [coeff_sum]
      simp only [coeff_monomial]
      by_cases hle : ∀ i : Fin 4, d i ≤ 1
      · let s0 : Finset (Fin 4) := Finset.univ.filter fun i => d i = 1
        have hs0 : ∑ i ∈ s0, e i = d := by
          ext i
          simp only [Finsupp.finsetSum_apply, e, Finsupp.single_apply, Finset.sum_ite_eq',
            Finset.mem_filter, Finset.mem_univ, true_and, s0]
          have := hle i; split_ifs <;> omega
        have heq_iff : ∀ s : Finset (Fin 4), (∑ i ∈ s, e i) = d ↔ s = s0 := fun s => by
          constructor
          · intro hs; ext i
            have hi := DFunLike.congr_fun hs i
            simp only [Finsupp.finsetSum_apply, e, Finsupp.single_apply, Finset.sum_ite_eq'] at hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, s0]
            split_ifs at hi with hmem
            · exact ⟨fun _ => hi.symm, fun _ => hmem⟩
            · exact ⟨fun h => absurd h hmem, fun h => by omega⟩
          · rintro rfl; exact hs0
        simp only [heq_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hs0]
      · push Not at hle
        obtain ⟨i, hi⟩ := hle
        rw [coeff_eq_zero_of_degreeOf_lt' (lt_of_le_of_lt (hMA i) hi)]
        symm
        apply Finset.sum_eq_zero
        intro s _
        have hne : (∑ j ∈ s, e j) ≠ d := fun heq => by
          have hci := DFunLike.congr_fun heq i
          simp only [Finsupp.finsetSum_apply, e, Finsupp.single_apply, Finset.sum_ite_eq'] at hci
          split_ifs at hci <;> omega
        simp [hne]
    rw [hsum]
    have huniv : (Finset.univ : Finset (Finset (Fin 4))) =
        {∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
         {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 1, 2, 3}} := by decide
    have h16 : ∀ f : Finset (Fin 4) → MvPolynomial (Fin 4) A,
        ∑ s : Finset (Fin 4), f s =
          f ∅ + (f {0} + f {1} + f {2} + f {3}) +
          (f {0, 1} + f {0, 2} + f {0, 3} + f {1, 2} + f {1, 3} + f {2, 3}) +
          (f {0, 1, 2} + f {0, 1, 3} + f {0, 2, 3} + f {1, 2, 3}) + f {0, 1, 2, 3} := fun f => by
      rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      abel
    rw [h16]
    have h01 : ∑ i ∈ ({0, 1} : Finset (Fin 4)), e i = e 0 + e 1 := by
      rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    have h02 : ∑ i ∈ ({0, 2} : Finset (Fin 4)), e i = e 0 + e 2 := by
      rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    have h03 : ∑ i ∈ ({0, 3} : Finset (Fin 4)), e i = e 0 + e 3 := by
      rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    have h12 : ∑ i ∈ ({1, 2} : Finset (Fin 4)), e i = e 1 + e 2 := by
      rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    have h13 : ∑ i ∈ ({1, 3} : Finset (Fin 4)), e i = e 1 + e 3 := by
      rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    have h23 : ∑ i ∈ ({2, 3} : Finset (Fin 4)), e i = e 2 + e 3 := by
      rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    have h012 : ∑ i ∈ ({0, 1, 2} : Finset (Fin 4)), e i = e 0 + e 1 + e 2 := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]
    have h013 : ∑ i ∈ ({0, 1, 3} : Finset (Fin 4)), e i = e 0 + e 1 + e 3 := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]
    have h023 : ∑ i ∈ ({0, 2, 3} : Finset (Fin 4)), e i = e 0 + e 2 + e 3 := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]
    have h123 : ∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), e i = e 1 + e 2 + e 3 := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]
    have h0123 : ∑ i ∈ ({0, 1, 2, 3} : Finset (Fin 4)), e i = e 0 + e 1 + e 2 + e 3 := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton, add_assoc, add_assoc]
    simp only [Finset.sum_empty, Finset.sum_singleton, h01, h02, h03, h12, h13, h23,
      h012, h013, h023, h123, h0123,
      c0, c1, c2, c3, c4, c12, c13, c14, c23, c24, c34, c123, c124, c134, c234, c1234]
  -- Helper: extract coefficients of a degree ≤ 4 polynomial in `X 0 : MvPolynomial (Fin 1) A`
  have hpoly4 : ∀ a0 a1 a2 a3 a4 : A,
      (C a0 + C a1 * X 0 + C a2 * (X 0 : MvPolynomial (Fin 1) A) ^ 2 +
        C a3 * (X 0) ^ 3 + C a4 * (X 0) ^ 4 = 0) →
      a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 := fun a0 a1 a2 a3 a4 h => by
    have hmon : C a0 + C a1 * X 0 + C a2 * (X 0 : MvPolynomial (Fin 1) A) ^ 2 +
        C a3 * (X 0) ^ 3 + C a4 * (X 0) ^ 4 =
        monomial 0 a0 + monomial (Finsupp.single 0 1) a1 + monomial (Finsupp.single 0 2) a2 +
        monomial (Finsupp.single 0 3) a3 + monomial (Finsupp.single 0 4) a4 := by
      rw [C_mul_X_eq_monomial, C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial,
        C_mul_X_pow_eq_monomial, C_apply]
    rw [hmon] at h
    have hcoeff : ∀ k : ℕ, (monomial 0 a0 + monomial (Finsupp.single (0 : Fin 1) 1) a1 +
        monomial (Finsupp.single 0 2) a2 + monomial (Finsupp.single 0 3) a3 +
        monomial (Finsupp.single 0 4) a4).coeff (Finsupp.single 0 k) = 0 := fun k => by rw [h]; simp
    have hk0 := hcoeff 0; have hk1 := hcoeff 1; have hk2 := hcoeff 2
    have hk3 := hcoeff 3; have hk4 := hcoeff 4
    simp only [coeff_add', coeff_monomial, Finsupp.ext_iff, Fin.forall_fin_succ] at hk0 hk1 hk2 hk3 hk4
    exact ⟨by simpa using hk0, by simpa using hk1, by simpa using hk2, by simpa using hk3, by simpa using hk4⟩
  have hv_eq : C c0 + C (c1 + c2 + c3 + c4) * X 0 +
      C (c12 + c13 + c14 + c23 + c24 + c34) * (X 0 : MvPolynomial (Fin 1) A) ^ 2 +
      C (c123 + c124 + c134 + c234) * (X 0) ^ 3 + C c1234 * (X 0) ^ 4 = 0 := by
    rw [← hval, hexp]
    simp only [map_add, map_mul, aeval_C, aeval_X, Matrix.cons_val, MvPolynomial.algebraMap_eq]
    ring
  obtain ⟨hc0, _, hdeg2, hdeg3, hc1234⟩ := hpoly4 _ _ _ _ _ hv_eq
  have h0_eq : C (c1 + c4) + C (c12 + c13 + c14 + c14 + c24 + c34) * X 0 +
      C (c123 + c124 + c134 + c124 + c134 + c234) * (X 0 : MvPolynomial (Fin 1) A) ^ 2 +
      C (c1234 + c1234) * (X 0) ^ 3 + C 0 * (X 0) ^ 4 = 0 := by
    rw [← hg0, hexp]
    simp [pderiv_mul, pderiv_C, pderiv_X, MvPolynomial.algebraMap_eq]
    ring
  have h1_eq : C (c2 - c4) + C (c12 + c23 + c24 - (c14 + c24 + c34)) * X 0 +
      C (c123 + c124 + c234 - (c124 + c134 + c234)) * (X 0 : MvPolynomial (Fin 1) A) ^ 2 +
      C (c1234 - c1234) * (X 0) ^ 3 + C 0 * (X 0) ^ 4 = 0 := by
    rw [← hg1, hexp]
    simp [pderiv_mul, pderiv_C, pderiv_X, MvPolynomial.algebraMap_eq]
    ring
  have h2_eq : C (c3 + c4) + C (c13 + c23 + c34 + c14 + c24 + c34) * X 0 +
      C (c123 + c134 + c234 + c124 + c134 + c234) * (X 0 : MvPolynomial (Fin 1) A) ^ 2 +
      C (c1234 + c1234) * (X 0) ^ 3 + C 0 * (X 0) ^ 4 = 0 := by
    rw [← hg2, hexp]
    simp [pderiv_mul, pderiv_C, pderiv_X, MvPolynomial.algebraMap_eq]
    ring
  obtain ⟨h0_1, h0_2, h0_3, _, _⟩ := hpoly4 _ _ _ _ _ h0_eq
  obtain ⟨h1_1, h1_2, h1_3, _, _⟩ := hpoly4 _ _ _ _ _ h1_eq
  obtain ⟨h2_1, h2_2, h2_3, _, _⟩ := hpoly4 _ _ _ _ _ h2_eq
  -- Read off the unique coordinates `(e0, e1, e2)` and `(f0, f1)`
  refine ⟨(![c1, c12 + c13 + c14, c123], ![-c14, c12]), ?_, ?_⟩
  · simp only [Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val, Evec, E0, E1, E2, Fvec, F0, F1]
    rw [hexp]
    have hc2_eq : c2 = -c1 := by linear_combination h1_1 + h0_1
    have hc3_eq : c3 = c1 := by linear_combination h2_1 - h0_1
    have hc4_eq : c4 = -c1 := by linear_combination h0_1
    have hc23_eq : c23 = c14 := by linear_combination hdeg2 - h0_2
    have hc34_eq : c34 = c12 := by linear_combination -h1_2 + hc23_eq
    have hc24_eq : c24 = -(c12 + c13 + c14) - c14 - c12 := by
      linear_combination hdeg2 - hc23_eq - hc34_eq
    have hc134_eq : c134 = c123 := by linear_combination -h1_3
    have hc124_eq : c124 = -c123 := by linear_combination h0_3 - hdeg3 - hc134_eq
    have hc234_eq : c234 = -c123 := by linear_combination h2_3 - hdeg3 - hc134_eq
    rw [hc0, hc2_eq, hc3_eq, hc4_eq, hc23_eq, hc34_eq, hc24_eq, hc124_eq, hc134_eq, hc234_eq, hc1234]
    simp only [map_add, map_sub, map_neg, map_zero]
    ring
  · rintro ⟨ce, cf⟩ hQ
    have hmon_Q : (∑ i : Fin 3, C (ce i) * Evec i (X 0) (X 1) (X 2) (X 3)) +
        ∑ a : Fin 2, C (cf a) * Fvec a (X 0) (X 1) (X 2) (X 3) =
        monomial (e 0) (ce 0) + monomial (e 1) (-ce 0) + monomial (e 2) (ce 0) + monomial (e 3) (-ce 0) +
        monomial (e 0 + e 1) (cf 1) + monomial (e 0 + e 2) (ce 1 + cf 0 - cf 1) +
        monomial (e 0 + e 3) (-cf 0) + monomial (e 1 + e 2) (-cf 0) +
        monomial (e 1 + e 3) (-ce 1 + cf 0 - cf 1) + monomial (e 2 + e 3) (cf 1) +
        monomial (e 0 + e 1 + e 2) (ce 2) + monomial (e 0 + e 1 + e 3) (-ce 2) +
        monomial (e 0 + e 2 + e 3) (ce 2) + monomial (e 1 + e 2 + e 3) (-ce 2) := by
      simp only [e, Fin.sum_univ_three, Fin.sum_univ_two, Evec, E0, E1, E2, Fvec, F0, F1,
        ← C_mul_X_eq_monomial, ← monomial_mul_X, map_add, map_sub, map_neg]
      ring
    have hcoeff : ∀ d : Fin 4 →₀ ℕ, Q.coeff d =
        (monomial (e 0) (ce 0) + monomial (e 1) (-ce 0) + monomial (e 2) (ce 0) + monomial (e 3) (-ce 0) +
         monomial (e 0 + e 1) (cf 1) + monomial (e 0 + e 2) (ce 1 + cf 0 - cf 1) +
         monomial (e 0 + e 3) (-cf 0) + monomial (e 1 + e 2) (-cf 0) +
         monomial (e 1 + e 3) (-ce 1 + cf 0 - cf 1) + monomial (e 2 + e 3) (cf 1) +
         monomial (e 0 + e 1 + e 2) (ce 2) + monomial (e 0 + e 1 + e 3) (-ce 2) +
         monomial (e 0 + e 2 + e 3) (ce 2) + monomial (e 1 + e 2 + e 3) (-ce 2)).coeff d := fun d => by
      rw [hQ, hmon_Q]
    have h_c1 : c1 = ce 0 := by
      have h := hcoeff (e 0); simp only [coeff_add', coeff_monomial] at h
      simpa [c1, e, Finsupp.ext_iff, Fin.forall_fin_succ] using h
    have h_c12 : c12 = cf 1 := by
      have h := hcoeff (e 0 + e 1); simp only [coeff_add', coeff_monomial] at h
      simpa [c12, e, Finsupp.ext_iff, Fin.forall_fin_succ] using h
    have h_c13 : c13 = ce 1 + cf 0 - cf 1 := by
      have h := hcoeff (e 0 + e 2); simp only [coeff_add', coeff_monomial] at h
      simpa [c13, e, Finsupp.ext_iff, Fin.forall_fin_succ] using h
    have h_c14 : c14 = -cf 0 := by
      have h := hcoeff (e 0 + e 3); simp only [coeff_add', coeff_monomial] at h
      simpa [c14, e, Finsupp.ext_iff, Fin.forall_fin_succ] using h
    have h_c123 : c123 = ce 2 := by
      have h := hcoeff (e 0 + e 1 + e 2); simp only [coeff_add', coeff_monomial] at h
      simpa [c123, e, Finsupp.ext_iff, Fin.forall_fin_succ] using h
    ext i
    · match i with
      | 0 => exact h_c1.symm
      | 1 => change ce 1 = c12 + c13 + c14; rw [h_c12, h_c13, h_c14]; ring
      | 2 => exact h_c123.symm
    · match i with
      | 0 => change cf 0 = -c14; rw [h_c14]; ring
      | 1 => exact h_c12.symm

/-! ## Section 4: Aligned coordinates and Proposition 27.1 (`exists_d1Family13_of_alternating_jet`) -/

/-- Aligned-coordinate algebra automorphism `alignEquiv κ c : MvPolynomial (Fin 8) K ≃ₐ[K] MvPolynomial (Fin 8) K`
mapping `d1Family13 M N κ c` into `(L, U) = ((X 0, X 1, X 2, X 3), (X 4, X 5, X 6, X 7))`. -/
def alignEquiv {κ : K} (hκ : κ ≠ 0) (c : K) :
    MvPolynomial (Fin 8) K ≃ₐ[K] MvPolynomial (Fin 8) K :=
  AlgEquiv.ofAlgHom
    (aeval ![C κ⁻¹ * (X 4 - C c), X 0, X 1, X 2, X 5, X 6, X 7, C κ * X 3 + C c])
    (aeval ![X 1, X 2, X 3, C κ⁻¹ * (X 7 - C c), C κ * X 0 + C c, X 4, X 5, X 6])
    (by
      apply MvPolynomial.algHom_ext; intro i
      match i with
      | 0 => simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, Matrix.cons_val]
      | 1 => simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, Matrix.cons_val]
      | 2 => simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, Matrix.cons_val]
      | 3 =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, Matrix.cons_val, map_add, map_sub,
          map_mul, aeval_C, MvPolynomial.algebraMap_eq]
        rw [add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hκ, map_one, one_mul]
      | 4 =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, Matrix.cons_val, map_add, map_sub,
          map_mul, aeval_C, MvPolynomial.algebraMap_eq]
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hκ, map_one, one_mul, sub_add_cancel]
      | 5 => simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, Matrix.cons_val]
      | 6 => simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, Matrix.cons_val]
      | 7 => simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, Matrix.cons_val])
    (by
      apply MvPolynomial.algHom_ext; intro i
      match i with
      | 0 =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, Matrix.cons_val, map_add, map_sub,
          map_mul, aeval_C, MvPolynomial.algebraMap_eq]
        rw [add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hκ, map_one, one_mul]
      | 1 => simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, Matrix.cons_val]
      | 2 => simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, Matrix.cons_val]
      | 3 => simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, Matrix.cons_val]
      | 4 => simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, Matrix.cons_val]
      | 5 => simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, Matrix.cons_val]
      | 6 => simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, Matrix.cons_val]
      | 7 =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, Matrix.cons_val, map_add, map_sub,
          map_mul, aeval_C, MvPolynomial.algebraMap_eq]
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hκ, map_one, one_mul, sub_add_cancel])

/-- `alignEquiv` preserves multiaffinity (`PolyMA`). -/
theorem polyMA_alignEquiv {κ c : K} (hκ : κ ≠ 0) {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) :
    PolyMA (alignEquiv hκ c R) := by
  intro k
  -- Every image of a generator `X j` has degree `≤ 1` in `k` and uses a unique variable `σ j`
  let σ : Fin 8 → Fin 8 := ![4, 0, 1, 2, 5, 6, 7, 3]
  have hgen : ∀ j : Fin 8, (alignEquiv hκ c (X j)).degreeOf k ≤ if k = σ j then 1 else 0 := fun j => by
    fin_cases j <;> simp only [alignEquiv, AlgEquiv.ofAlgHom_apply, aeval_X, Matrix.cons_val, σ]
    · refine le_trans (degreeOf_mul_le _ _ _) ?_; rw [degreeOf_C, zero_add]
      refine le_trans (degreeOf_sub_le _ _ _) ?_; rw [degreeOf_C, max_eq_left (Nat.zero_le _)]
      by_cases hk : k = 4 <;> simp [hk, degreeOf_X]
    · by_cases hk : k = 0 <;> simp [hk, degreeOf_X]
    · by_cases hk : k = 1 <;> simp [hk, degreeOf_X]
    · by_cases hk : k = 2 <;> simp [hk, degreeOf_X]
    · by_cases hk : k = 5 <;> simp [hk, degreeOf_X]
    · by_cases hk : k = 6 <;> simp [hk, degreeOf_X]
    · by_cases hk : k = 7 <;> simp [hk, degreeOf_X]
    · refine le_trans (degreeOf_add_le _ _ _) ?_; rw [degreeOf_C, max_eq_left (Nat.zero_le _)]
      refine le_trans (degreeOf_mul_le _ _ _) ?_; rw [degreeOf_C, zero_add]
      by_cases hk : k = 3 <;> simp [hk, degreeOf_X]
  -- Bound `degreeOf k` term by term on `R.support`
  rw [R.as_sum, map_sum]
  refine le_trans (degreeOf_sum_le _ _ _) (Finset.sup_le fun d hd => ?_)
  rw [monomial_eq, map_mul, map_finsuppProd]
  have hC0 : (alignEquiv hκ c (C (R.coeff d))).degreeOf k = 0 := by
    simp [alignEquiv, MvPolynomial.algebraMap_eq]
  refine le_trans (degreeOf_mul_le _ _ _) ?_
  rw [hC0, zero_add]
  refine le_trans (degreeOf_prod_le _ _ _) ?_
  have hsum_le : ∑ j ∈ d.support, (alignEquiv hκ c (X j ^ d j)).degreeOf k ≤
      ∑ j ∈ d.support, d j * (if k = σ j then 1 else 0) :=
    Finset.sum_le_sum fun j _ => by
      rw [map_pow]
      exact le_trans (degreeOf_pow_le _ _ _) (Nat.mul_le_mul_left _ (hgen j))
  refine le_trans hsum_le ?_
  have hmem : ∀ j : Fin 8, d j ≤ 1 := fun j => le_trans (le_degreeOf_of_mem_support j hd) (hR j)
  have hfin : ∑ j ∈ d.support, d j * (if k = σ j then 1 else 0) ≤
      ∑ j : Fin 8, if k = σ j then 1 else 0 := by
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
    have := hmem j; split_ifs <;> omega
  refine le_trans hfin ?_
  fin_cases k <;> decide

/-- Swap `L` and `U` blocks in `MvPolynomial (Fin 8) K`: `(0,1,2,3) ↔ (4,5,6,7)`. -/
def swapLU : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 8) K :=
  rename (![4, 5, 6, 7, 0, 1, 2, 3] : Fin 8 → Fin 8)

/-- The exact polynomial diagonal-jet identities of §§27.2–27.3 on an aligned rule `S = alignEquiv hκ c R`
(for one block `L`, applied to both `S` and `swapLU S` for `L` and `U`). -/
structure AlternatingBlockJet (S : MvPolynomial (Fin 8) K) : Prop where
  diag_val : aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 2, X 2] : Fin 8 → MvPolynomial (Fin 3) K) S = 0
  diag_U_grad : ∀ j : Fin 3,
    aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 2, X 2] : Fin 8 → MvPolynomial (Fin 3) K)
      (pderiv (⟨j.val + 5, by omega⟩ : Fin 8) S) = 0
  diag_L03 : aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 2, X 2] : Fin 8 → MvPolynomial (Fin 3) K)
      (pderiv 0 S + pderiv 3 S) = 0
  diag_L13 : aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 2, X 2] : Fin 8 → MvPolynomial (Fin 3) K)
      (pderiv 1 S - pderiv 3 S) = 0
  diag_L23 : aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 2, X 2] : Fin 8 → MvPolynomial (Fin 3) K)
      (pderiv 2 S + pderiv 3 S) = 0
  diag_L03_U : ∀ j : Fin 3,
    aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 2, X 2] : Fin 8 → MvPolynomial (Fin 3) K)
      (pderiv (⟨j.val + 5, by omega⟩ : Fin 8) (pderiv 0 S + pderiv 3 S)) = 0
  diag_L13_U : ∀ j : Fin 3,
    aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 2, X 2] : Fin 8 → MvPolynomial (Fin 3) K)
      (pderiv (⟨j.val + 5, by omega⟩ : Fin 8) (pderiv 1 S - pderiv 3 S)) = 0
  diag_L23_U : ∀ j : Fin 3,
    aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 2, X 2] : Fin 8 → MvPolynomial (Fin 3) K)
      (pderiv (⟨j.val + 5, by omega⟩ : Fin 8) (pderiv 2 S + pderiv 3 S)) = 0
  mixed_03 : aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 2, X 2] : Fin 8 → MvPolynomial (Fin 3) K)
      (pderiv 0 (pderiv 3 S)) = 0
  mixed_23 : aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 2, X 2] : Fin 8 → MvPolynomial (Fin 3) K)
      (pderiv 2 (pderiv 3 S)) = 0

/-- Full two-sided alternating jet data of §§27.2–27.3 for `R` in aligned coordinates `(L, U)`. -/
def AlternatingD1AlignedJet (S : MvPolynomial (Fin 8) K) : Prop :=
  AlternatingBlockJet S ∧ AlternatingBlockJet (swapLU S)

/-- Helper: splitting `MvPolynomial (Fin 8) K` into `MvPolynomial (Fin 4) (MvPolynomial (Fin 4) K)`
with outer variables `L = (0,1,2,3)` and inner coefficient variables `U = (4,5,6,7)`. -/
private def splitLU : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 4) (MvPolynomial (Fin 4) K) :=
  aeval ![X 0, X 1, X 2, X 3, C (X 0), C (X 1), C (X 2), C (X 3)]

/-- Helper: recombining `MvPolynomial (Fin 4) (MvPolynomial (Fin 4) K)` back into `MvPolynomial (Fin 8) K`. -/
private def joinLU : MvPolynomial (Fin 4) (MvPolynomial (Fin 4) K) →+* MvPolynomial (Fin 8) K :=
  MvPolynomial.eval₂Hom (rename (![4, 5, 6, 7] : Fin 4 → Fin 8)).toRingHom ![X 0, X 1, X 2, X 3]

private theorem joinLU_splitLU (P : MvPolynomial (Fin 8) K) : joinLU (splitLU P) = P := by
  have hcomp : joinLU.comp splitLU.toRingHom = RingHom.id (MvPolynomial (Fin 8) K) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [joinLU, splitLU, MvPolynomial.algebraMap_eq]
    · intro i; fin_cases i <;> simp [joinLU, splitLU]
  exact RingHom.congr_fun hcomp P

/-- Helper: a polynomial `Q : MvPolynomial (Fin 8) K` multiaffine in `5, 6, 7` whose value and
`5, 6, 7`-derivatives vanish on `![X 0, X 0, X 0, X 0, X 1, X 2, X 2, X 2]` vanishes on the entire
`L`-diagonal `![X 0, X 0, X 0, X 0, X 1, X 2, X 3, X 4]`. -/
private theorem diagL_eq_zero_of_partial_diag [CharZero K] {Q : MvPolynomial (Fin 8) K}
    (hMA5 : Q.degreeOf 5 ≤ 1) (hMA6 : Q.degreeOf 6 ≤ 1) (hMA7 : Q.degreeOf 7 ≤ 1)
    (hv : aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 2, X 2] : Fin 8 → MvPolynomial (Fin 3) K) Q = 0)
    (hg : ∀ j : Fin 3,
      aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 2, X 2] : Fin 8 → MvPolynomial (Fin 3) K)
        (pderiv (⟨j.val + 5, by omega⟩ : Fin 8) Q) = 0) :
    aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 3, X 4] : Fin 8 → MvPolynomial (Fin 5) K) Q = 0 := by
  -- View `Q(p, p, p, p; u, U1, U2, U3)` as `P : MvPolynomial (Fin 3) (MvPolynomial (Fin 2) K)`
  let A := MvPolynomial (Fin 2) K
  let Φ : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 3) A :=
    aeval ![C (X 0), C (X 0), C (X 0), C (X 0), C (X 1), X 0, X 1, X 2]
  set P : MvPolynomial (Fin 3) A := Φ Q
  have hMA : ∀ i : Fin 3, P.degreeOf i ≤ 1 := by
    intro i
    let target : Fin 8 := ⟨i.val + 5, by omega⟩
    have hgen : ∀ j : Fin 8, (Φ (X j)).degreeOf i ≤ if j = target then 1 else 0
      | 0 => by simp only [Φ, aeval_X, Matrix.cons_val, degreeOf_C]; exact Nat.zero_le _
      | 1 => by simp only [Φ, aeval_X, Matrix.cons_val, degreeOf_C]; exact Nat.zero_le _
      | 2 => by simp only [Φ, aeval_X, Matrix.cons_val, degreeOf_C]; exact Nat.zero_le _
      | 3 => by simp only [Φ, aeval_X, Matrix.cons_val, degreeOf_C]; exact Nat.zero_le _
      | 4 => by simp only [Φ, aeval_X, Matrix.cons_val, degreeOf_C]; exact Nat.zero_le _
      | 5 => by simp only [Φ, aeval_X, Matrix.cons_val]; fin_cases i <;> simp [target, degreeOf_X]
      | 6 => by simp only [Φ, aeval_X, Matrix.cons_val]; fin_cases i <;> simp [target, degreeOf_X]
      | 7 => by simp only [Φ, aeval_X, Matrix.cons_val]; fin_cases i <;> simp [target, degreeOf_X]
    rw [show P = Φ Q from rfl, Q.as_sum, map_sum]
    refine le_trans (degreeOf_sum_le _ _ _) (Finset.sup_le fun d hd => ?_)
    rw [monomial_eq, map_mul, map_finsuppProd]
    have hC0 : (Φ (C (Q.coeff d))).degreeOf i = 0 := by
      simp [Φ, MvPolynomial.algebraMap_eq]
    refine le_trans (degreeOf_mul_le _ _ _) ?_
    rw [hC0, zero_add]
    refine le_trans (degreeOf_prod_le _ _ _) ?_
    have hsum_le : ∑ j ∈ d.support, (Φ (X j ^ d j) : MvPolynomial (Fin 3) A).degreeOf i ≤
        ∑ j ∈ d.support, d j * (if j = target then 1 else 0) :=
      Finset.sum_le_sum fun j _ => by
        rw [map_pow]
        exact le_trans (degreeOf_pow_le _ _ _) (Nat.mul_le_mul_left _ (hgen j))
    refine le_trans hsum_le ?_
    have hdt : d target ≤ 1 := by
      have hle := le_degreeOf_of_mem_support target hd
      fin_cases i
      · exact le_trans hle hMA5
      · exact le_trans hle hMA6
      · exact le_trans hle hMA7
    have hfin : ∑ j ∈ d.support, d j * (if j = target then 1 else 0) ≤
        ∑ j : Fin 8, d j * (if j = target then 1 else 0) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    refine le_trans hfin ?_
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact hdt
  -- Connect `aeval ![X 0, X 0, X 0] P` in `MvPolynomial (Fin 1) A` to `aeval ![X 0, X 0, X 0, X 0, X 1, X 2, X 2, X 2] Q`
  let ι3 : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 1) A :=
    aeval ![C (X 0), C (X 1), X 0]
  have hcomm_val : aeval (![X 0, X 0, X 0] : Fin 3 → MvPolynomial (Fin 1) A) P =
      ι3 (aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 2, X 2] : Fin 8 → MvPolynomial (Fin 3) K) Q) := by
    have hcomp : ((aeval (![X 0, X 0, X 0] : Fin 3 → MvPolynomial (Fin 1) A)).restrictScalars K).comp Φ =
        ι3.comp (aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 2, X 2] : Fin 8 → MvPolynomial (Fin 3) K)) := by
      apply MvPolynomial.algHom_ext; intro j; fin_cases j <;> simp [Φ, ι3, MvPolynomial.algebraMap_eq]
    exact AlgHom.congr_fun hcomp Q
  have hP_val : aeval (![X 0, X 0, X 0] : Fin 3 → MvPolynomial (Fin 1) A) P = 0 := by
    rw [hcomm_val, hv, map_zero]
  have hP_grad : ∀ i : Fin 3,
      aeval (![X 0, X 0, X 0] : Fin 3 → MvPolynomial (Fin 1) A) (pderiv i P) = 0 := by
    intro i
    -- `pderiv i (Φ Q) = Φ (pderiv (i + 5) Q)` by induction on `Q`
    have hpd_comm : ∀ F : MvPolynomial (Fin 8) K,
        pderiv i (Φ F) = Φ (pderiv (⟨i.val + 5, by omega⟩ : Fin 8) F) := by
      intro F
      induction F using MvPolynomial.induction_on with
      | C r => simp [Φ]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p j hp =>
        simp only [map_mul, pderiv_mul, hp]
        have hXj : pderiv i (Φ (X j)) = Φ (pderiv (⟨i.val + 5, by omega⟩ : Fin 8) (X j)) := by
          fin_cases i <;> fin_cases j <;> simp [Φ, pderiv_X]
        rw [hXj, map_add, map_mul, map_mul]
    rw [show P = Φ Q from rfl, hpd_comm Q]
    have hcomp : ((aeval (![X 0, X 0, X 0] : Fin 3 → MvPolynomial (Fin 1) A)).restrictScalars K).comp Φ =
        ι3.comp (aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 2, X 2] : Fin 8 → MvPolynomial (Fin 3) K)) := by
      apply MvPolynomial.algHom_ext; intro j; fin_cases j <;> simp [Φ, ι3, MvPolynomial.algebraMap_eq]
    rw [show aeval (![X 0, X 0, X 0] : Fin 3 → MvPolynomial (Fin 1) A) (Φ (pderiv (⟨i.val + 5, by omega⟩ : Fin 8) Q)) =
        (((aeval (![X 0, X 0, X 0] : Fin 3 → MvPolynomial (Fin 1) A)).restrictScalars K).comp Φ)
          (pderiv (⟨i.val + 5, by omega⟩ : Fin 8) Q) from rfl, hcomp, AlgHom.comp_apply, hg i, map_zero]
  have hP0 : P = 0 := polyMA3_eq_zero_of_diag_val_grad (K := K) hMA hP_val hP_grad
  -- Recombine `P = 0` into `MvPolynomial (Fin 5) K`
  let recomb : MvPolynomial (Fin 3) A →+* MvPolynomial (Fin 5) K :=
    MvPolynomial.eval₂Hom (rename (![0, 1] : Fin 2 → Fin 5)).toRingHom ![X 2, X 3, X 4]
  have hrec : recomb.comp Φ.toRingHom =
      (aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 3, X 4] : Fin 8 → MvPolynomial (Fin 5) K)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [recomb, Φ, MvPolynomial.algebraMap_eq]
    · intro j
      match j with
      | 0 => simp [recomb, Φ]; rw [rename_X]; rfl
      | 1 => simp [recomb, Φ]; rw [rename_X]; rfl
      | 2 => simp [recomb, Φ]; rw [rename_X]; rfl
      | 3 => simp [recomb, Φ]; rw [rename_X]; rfl
      | 4 => simp [recomb, Φ]; rw [rename_X]; rfl
      | 5 => simp [recomb, Φ]
      | 6 => simp [recomb, Φ]
      | 7 => simp [recomb, Φ]
  have := RingHom.congr_fun hrec Q
  simpa [RingHom.comp_apply, show Φ Q = P from rfl, hP0] using this.symm

/-- Helper: from `AlternatingBlockJet S` and `PolyMA S`, `splitLU S` lies in the 5-dimensional
`J_L`-space over `MvPolynomial (Fin 4) K` (`U`-variables). -/
private theorem exists_JL_expansion_of_blockJet [CharZero K] {S : MvPolynomial (Fin 8) K}
    (hMA : PolyMA S) (hJet : AlternatingBlockJet S) :
    ∃ (eU : Fin 3 → MvPolynomial (Fin 4) K) (fU : Fin 2 → MvPolynomial (Fin 4) K),
      S = (∑ i : Fin 3, rename (![4, 5, 6, 7] : Fin 4 → Fin 8) (eU i) * Evec i (X 0) (X 1) (X 2) (X 3)) +
          ∑ a : Fin 2, rename (![4, 5, 6, 7] : Fin 4 → Fin 8) (fU a) * Fvec a (X 0) (X 1) (X 2) (X 3) := by
  let A := MvPolynomial (Fin 4) K
  set Q : MvPolynomial (Fin 4) A := splitLU S
  have hQ_MA : ∀ i : Fin 4, Q.degreeOf i ≤ 1 := by
    intro i
    have hgen : ∀ j : Fin 8, (splitLU (X j) : MvPolynomial (Fin 4) A).degreeOf i ≤
        if j = i.castAdd 4 then 1 else 0
      | 0 => by simp only [splitLU, aeval_X, Matrix.cons_val]; fin_cases i <;> simp [degreeOf_X]
      | 1 => by simp only [splitLU, aeval_X, Matrix.cons_val]; fin_cases i <;> simp [degreeOf_X]
      | 2 => by simp only [splitLU, aeval_X, Matrix.cons_val]; fin_cases i <;> simp [degreeOf_X]
      | 3 => by simp only [splitLU, aeval_X, Matrix.cons_val]; fin_cases i <;> simp [degreeOf_X]
      | 4 => by simp only [splitLU, aeval_X, Matrix.cons_val, degreeOf_C]; exact Nat.zero_le _
      | 5 => by simp only [splitLU, aeval_X, Matrix.cons_val, degreeOf_C]; exact Nat.zero_le _
      | 6 => by simp only [splitLU, aeval_X, Matrix.cons_val, degreeOf_C]; exact Nat.zero_le _
      | 7 => by simp only [splitLU, aeval_X, Matrix.cons_val, degreeOf_C]; exact Nat.zero_le _
    rw [show Q = splitLU S from rfl, S.as_sum, map_sum]
    refine le_trans (degreeOf_sum_le _ _ _) (Finset.sup_le fun d hd => ?_)
    rw [monomial_eq, map_mul, map_finsuppProd]
    have hC0 : (splitLU (C (S.coeff d)) : MvPolynomial (Fin 4) A).degreeOf i = 0 := by
      simp [splitLU, MvPolynomial.algebraMap_eq]
    refine le_trans (degreeOf_mul_le _ _ _) ?_
    rw [hC0, zero_add]
    refine le_trans (degreeOf_prod_le _ _ _) ?_
    have hsum_le : ∑ j ∈ d.support, (splitLU (X j ^ d j) : MvPolynomial (Fin 4) A).degreeOf i ≤
        ∑ j ∈ d.support, d j * (if j = i.castAdd 4 then 1 else 0) :=
      Finset.sum_le_sum fun j _ => by
        rw [map_pow]
        exact le_trans (degreeOf_pow_le _ _ _) (Nat.mul_le_mul_left _ (hgen j))
    refine le_trans hsum_le ?_
    have hdi : d (i.castAdd 4) ≤ 1 := le_trans (le_degreeOf_of_mem_support (i.castAdd 4) hd) (hMA _)
    have hfin : ∑ j ∈ d.support, d j * (if j = i.castAdd 4 then 1 else 0) ≤
        ∑ j : Fin 8, d j * (if j = i.castAdd 4 then 1 else 0) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    refine le_trans hfin ?_
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact hdi
  -- Helper: `pderiv i (splitLU F) = splitLU (pderiv (i.castAdd 4) F)`
  have hpd_split : ∀ (i : Fin 4) (F : MvPolynomial (Fin 8) K),
      pderiv i (splitLU F) = splitLU (pderiv (i.castAdd 4) F) := fun i F => by
    induction F using MvPolynomial.induction_on with
    | C r => simp [splitLU, MvPolynomial.algebraMap_eq]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp =>
      simp only [map_mul, pderiv_mul, hp]
      have hXj : pderiv i (splitLU (X j : MvPolynomial (Fin 8) K)) =
          splitLU (pderiv (i.castAdd 4) (X j : MvPolynomial (Fin 8) K)) := by
        fin_cases i <;> fin_cases j <;> simp [splitLU, pderiv_X]
      rw [hXj, map_add, map_mul, map_mul]
  -- Helper: `aeval ![X 0, X 0, X 0, X 0] (splitLU F) = 0` iff `aeval ![X 0, X 0, X 0, X 0, X 1, X 2, X 3, X 4] F = 0`
  let ι5 : MvPolynomial (Fin 5) K →ₐ[K] MvPolynomial (Fin 1) A :=
    aeval ![X 0, C (X 0), C (X 1), C (X 2), C (X 3)]
  have hdiag_split : ∀ F : MvPolynomial (Fin 8) K,
      aeval (![X 0, X 0, X 0, X 0] : Fin 4 → MvPolynomial (Fin 1) A) (splitLU F) =
        ι5 (aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 3, X 4] : Fin 8 → MvPolynomial (Fin 5) K) F) := fun F => by
    have hcomp : ((aeval (![X 0, X 0, X 0, X 0] : Fin 4 → MvPolynomial (Fin 1) A)).restrictScalars K).comp splitLU =
        ι5.comp (aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 3, X 4] : Fin 8 → MvPolynomial (Fin 5) K)) := by
      apply MvPolynomial.algHom_ext; intro j; fin_cases j <;> simp [splitLU, ι5, MvPolynomial.algebraMap_eq]
    exact AlgHom.congr_fun hcomp F
  have hMA_pd : ∀ (i j : Fin 8), (pderiv i S).degreeOf j ≤ 1 := fun i j =>
    le_trans (degreeOf_pderiv_le' i j S) (hMA j)
  have hval_Q : aeval (![X 0, X 0, X 0, X 0] : Fin 4 → MvPolynomial (Fin 1) A) Q = 0 := by
    rw [show Q = splitLU S from rfl, hdiag_split S,
      diagL_eq_zero_of_partial_diag (hMA 5) (hMA 6) (hMA 7) hJet.diag_val hJet.diag_U_grad, map_zero]
  have hg0_Q : aeval (![X 0, X 0, X 0, X 0] : Fin 4 → MvPolynomial (Fin 1) A) (pderiv 0 Q + pderiv 3 Q) = 0 := by
    rw [show Q = splitLU S from rfl, hpd_split 0 S, hpd_split 3 S, ← map_add, hdiag_split]
    have hMA_sum : ∀ j : Fin 8, (pderiv 0 S + pderiv 3 S).degreeOf j ≤ 1 := fun j =>
      le_trans (degreeOf_add_le _ _ _) (max_le (hMA_pd 0 j) (hMA_pd 3 j))
    change ι5 (aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 3, X 4] : Fin 8 → MvPolynomial (Fin 5) K)
      (pderiv 0 S + pderiv 3 S)) = 0
    rw [diagL_eq_zero_of_partial_diag (hMA_sum 5) (hMA_sum 6) (hMA_sum 7) hJet.diag_L03 hJet.diag_L03_U, map_zero]
  have hg1_Q : aeval (![X 0, X 0, X 0, X 0] : Fin 4 → MvPolynomial (Fin 1) A) (pderiv 1 Q - pderiv 3 Q) = 0 := by
    rw [show Q = splitLU S from rfl, hpd_split 1 S, hpd_split 3 S, ← map_sub, hdiag_split]
    have hMA_sub : ∀ j : Fin 8, (pderiv 1 S - pderiv 3 S).degreeOf j ≤ 1 := fun j =>
      le_trans (degreeOf_sub_le _ _ _) (max_le (hMA_pd 1 j) (hMA_pd 3 j))
    change ι5 (aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 3, X 4] : Fin 8 → MvPolynomial (Fin 5) K)
      (pderiv 1 S - pderiv 3 S)) = 0
    rw [diagL_eq_zero_of_partial_diag (hMA_sub 5) (hMA_sub 6) (hMA_sub 7) hJet.diag_L13 hJet.diag_L13_U, map_zero]
  have hg2_Q : aeval (![X 0, X 0, X 0, X 0] : Fin 4 → MvPolynomial (Fin 1) A) (pderiv 2 Q + pderiv 3 Q) = 0 := by
    rw [show Q = splitLU S from rfl, hpd_split 2 S, hpd_split 3 S, ← map_add, hdiag_split]
    have hMA_sum : ∀ j : Fin 8, (pderiv 2 S + pderiv 3 S).degreeOf j ≤ 1 := fun j =>
      le_trans (degreeOf_add_le _ _ _) (max_le (hMA_pd 2 j) (hMA_pd 3 j))
    change ι5 (aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 3, X 4] : Fin 8 → MvPolynomial (Fin 5) K)
      (pderiv 2 S + pderiv 3 S)) = 0
    rw [diagL_eq_zero_of_partial_diag (hMA_sum 5) (hMA_sum 6) (hMA_sum 7) hJet.diag_L23 hJet.diag_L23_U, map_zero]
  obtain ⟨⟨eU, fU⟩, hQ_eq, _⟩ := existsUnique_J_basis_of_diag_alternating hQ_MA hval_Q hg0_Q hg1_Q hg2_Q
  refine ⟨eU, fU, ?_⟩
  have hj := congrArg joinLU hQ_eq
  rw [show Q = splitLU S from rfl, joinLU_splitLU] at hj
  rw [hj]
  simp only [joinLU, map_add, map_sum, map_mul, map_Evec, map_Fvec, eval₂Hom_C, eval₂Hom_X',
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Matrix.cons_val]

/-- Helper (§27.3): for any `5 × 5` block-decomposed polynomial `S`, the two mixed second-derivative
vanishing conditions `mixed_03` and `mixed_23` kill the `F_L × E_U` block `P_FE`. -/
private theorem kill_mixed_FE {S : MvPolynomial (Fin 8) K}
    {M : Fin 3 → Fin 3 → K} {P_EF : Fin 3 → Fin 2 → K}
    {P_FE : Fin 2 → Fin 3 → K} {N : Fin 2 → Fin 2 → K}
    (hS : S =
      (∑ i : Fin 3, ∑ j : Fin 3, C (M i j) * (Evec i (X 0) (X 1) (X 2) (X 3) * Evec j (X 4) (X 5) (X 6) (X 7))) +
      (∑ i : Fin 3, ∑ b : Fin 2, C (P_EF i b) * (Evec i (X 0) (X 1) (X 2) (X 3) * Fvec b (X 4) (X 5) (X 6) (X 7))) +
      (∑ a : Fin 2, ∑ j : Fin 3, C (P_FE a j) * (Fvec a (X 0) (X 1) (X 2) (X 3) * Evec j (X 4) (X 5) (X 6) (X 7))) +
      (∑ a : Fin 2, ∑ b : Fin 2, C (N a b) * (Fvec a (X 0) (X 1) (X 2) (X 3) * Fvec b (X 4) (X 5) (X 6) (X 7))))
    (h03 : aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 2, X 2] : Fin 8 → MvPolynomial (Fin 3) K)
      (pderiv 0 (pderiv 3 S)) = 0)
    (h23 : aeval (![X 0, X 0, X 0, X 0, X 1, X 2, X 2, X 2] : Fin 8 → MvPolynomial (Fin 3) K)
      (pderiv 2 (pderiv 3 S)) = 0) :
    (P_FE 0 0 = 0 ∧ P_FE 0 1 = 0 ∧ P_FE 0 2 = 0) ∧
    (P_FE 1 0 = 0 ∧ P_FE 1 1 = 0 ∧ P_FE 1 2 = 0) := by
  have hpoly3_kill : ∀ (c0 c1 c2 : K),
      ((X 1 - X 2 : MvPolynomial (Fin 3) K) * (C c0 + C c1 * X 2 + C c2 * (X 2) ^ 2) = 0) →
      c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := fun c0 c1 c2 h => by
    have hne : (X 1 - X 2 : MvPolynomial (Fin 3) K) ≠ 0 := fun h0 => by
      have := congrArg (MvPolynomial.eval ![0, 1, 0]) h0; simp at this
    have hq0 : C c0 + C c1 * X 2 + C c2 * (X 2 : MvPolynomial (Fin 3) K) ^ 2 = 0 :=
      (mul_eq_zero.mp h).resolve_left hne
    have hmon : C c0 + C c1 * X 2 + C c2 * (X 2 : MvPolynomial (Fin 3) K) ^ 2 =
        monomial 0 c0 + monomial (Finsupp.single 2 1) c1 + monomial (Finsupp.single 2 2) c2 := by
      rw [C_mul_X_eq_monomial, C_mul_X_pow_eq_monomial, C_apply]
    rw [hmon] at hq0
    have hcf : ∀ k : ℕ, (monomial 0 c0 + monomial (Finsupp.single (2 : Fin 3) 1) c1 +
        monomial (Finsupp.single 2 2) c2).coeff (Finsupp.single 2 k) = 0 := fun k => by rw [hq0]; simp
    have h0 := hcf 0; have h1 := hcf 1; have h2 := hcf 2
    simp only [coeff_add', coeff_monomial, Finsupp.ext_iff, Fin.forall_fin_succ] at h0 h1 h2
    exact ⟨by simpa using h0, by simpa using h1, by simpa using h2⟩
  let evDiag : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 3) K :=
    aeval ![X 0, X 0, X 0, X 0, X 1, X 2, X 2, X 2]
  have hpd_U : ∀ (k : Fin 8), k.val < 4 → ∀ (G : MvPolynomial (Fin 8) K),
      (∀ i ∈ G.vars, 4 ≤ i.val) → pderiv k G = 0 := fun k hk G hG =>
    pderiv_eq_zero_of_notMem_vars fun hm => by have := hG k hm; omega
  have hpd03_prod : ∀ (L G : MvPolynomial (Fin 8) K), (∀ i ∈ G.vars, 4 ≤ i.val) →
      pderiv 0 (pderiv 3 (L * G)) = pderiv 0 (pderiv 3 L) * G := fun L G hG => by
    rw [pderiv_mul, hpd_U 3 (by decide) G hG, mul_zero, add_zero,
      pderiv_mul, hpd_U 0 (by decide) G hG, mul_zero, add_zero]
  have hpd23_prod : ∀ (L G : MvPolynomial (Fin 8) K), (∀ i ∈ G.vars, 4 ≤ i.val) →
      pderiv 2 (pderiv 3 (L * G)) = pderiv 2 (pderiv 3 L) * G := fun L G hG => by
    rw [pderiv_mul, hpd_U 3 (by decide) G hG, mul_zero, add_zero,
      pderiv_mul, hpd_U 2 (by decide) G hG, mul_zero, add_zero]
  have hU_vars_E : ∀ j : Fin 3, ∀ i ∈ (Evec j (X 4) (X 5) (X 6) (X 7) : MvPolynomial (Fin 8) K).vars, 4 ≤ i.val := by
    intro j i hi
    have : (Evec j (X 4) (X 5) (X 6) (X 7) : MvPolynomial (Fin 8) K) =
        rename (![4, 5, 6, 7] : Fin 4 → Fin 8) (Evec j (X 0) (X 1) (X 2) (X 3)) := by
      simp [map_Evec]
    rw [this] at hi
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hi)
    fin_cases a <;> decide
  have hU_vars_F : ∀ b : Fin 2, ∀ i ∈ (Fvec b (X 4) (X 5) (X 6) (X 7) : MvPolynomial (Fin 8) K).vars, 4 ≤ i.val := by
    intro b i hi
    have : (Fvec b (X 4) (X 5) (X 6) (X 7) : MvPolynomial (Fin 8) K) =
        rename (![4, 5, 6, 7] : Fin 4 → Fin 8) (Fvec b (X 0) (X 1) (X 2) (X 3)) := by
      simp [map_Fvec]
    rw [this] at hi
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hi)
    fin_cases a <;> decide
  have h03_E : ∀ i : Fin 3, evDiag (pderiv 0 (pderiv 3 (Evec i (X 0) (X 1) (X 2) (X 3)))) = 0 := by
    intro i; fin_cases i <;> simp [evDiag, Evec, E0, E1, E2, pderiv_mul, pderiv_X] <;> ring
  have h23_E : ∀ i : Fin 3, evDiag (pderiv 2 (pderiv 3 (Evec i (X 0) (X 1) (X 2) (X 3)))) = 0 := by
    intro i; fin_cases i <;> simp [evDiag, Evec, E0, E1, E2, pderiv_mul, pderiv_X] <;> ring
  have h03_F0 : evDiag (pderiv 0 (pderiv 3 (Fvec 0 (X 0) (X 1) (X 2) (X 3)))) = -1 := by
    simp [evDiag, Fvec, F0, pderiv_mul, pderiv_X]
  have h03_F1 : evDiag (pderiv 0 (pderiv 3 (Fvec 1 (X 0) (X 1) (X 2) (X 3)))) = 0 := by
    simp [evDiag, Fvec, F1, pderiv_mul, pderiv_X]
  have h23_F0 : evDiag (pderiv 2 (pderiv 3 (Fvec 0 (X 0) (X 1) (X 2) (X 3)))) = 0 := by
    simp [evDiag, Fvec, F0, pderiv_mul, pderiv_X]
  have h23_F1 : evDiag (pderiv 2 (pderiv 3 (Fvec 1 (X 0) (X 1) (X 2) (X 3)))) = 1 := by
    simp [evDiag, Fvec, F1, pderiv_mul, pderiv_X]
  have hev_FU : ∀ b : Fin 2, evDiag (Fvec b (X 4) (X 5) (X 6) (X 7)) = 0 := by
    intro b; fin_cases b <;> simp [evDiag, Fvec, F0, F1]
  have hev_EU : ∀ j : Fin 3, evDiag (Evec j (X 4) (X 5) (X 6) (X 7)) = (X 1 - X 2) * (X 2) ^ j.val := by
    intro j; fin_cases j <;> simp [evDiag, Evec, E0, E1, E2] <;> ring
  have hevC : ∀ r : K, evDiag (C r) = C r := fun r => by simp [evDiag, MvPolynomial.algebraMap_eq]
  constructor
  · rw [hS] at h03
    change evDiag (pderiv 0 (pderiv 3 _)) = 0 at h03
    simp only [map_add, pderiv_C_mul, hpd03_prod _ _ (hU_vars_E _),
      hpd03_prod _ _ (hU_vars_F _), map_mul, h03_E, hev_FU, hevC, mul_zero, zero_mul,
      zero_add, add_zero, Fin.sum_univ_two, h03_F0, h03_F1, hev_EU,
      Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one] at h03
    apply hpoly3_kill
    linear_combination -h03
  · rw [hS] at h23
    change evDiag (pderiv 2 (pderiv 3 _)) = 0 at h23
    simp only [map_add, pderiv_C_mul, hpd23_prod _ _ (hU_vars_E _),
      hpd23_prod _ _ (hU_vars_F _), map_mul, h23_E, hev_FU, hevC, mul_zero, zero_mul,
      zero_add, add_zero, Fin.sum_univ_two, h23_F0, h23_F1, hev_EU,
      Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one] at h23
    apply hpoly3_kill
    linear_combination h23

/-- Helper: from `J_L` and `J_U` expansions of `S`, extract the constant `5 × 5` block
coefficient matrices `M, P_EF, P_FE, N`. -/
private theorem exists_5x5_of_JL_JU {S : MvPolynomial (Fin 8) K}
    {eU : Fin 3 → MvPolynomial (Fin 4) K} {fU : Fin 2 → MvPolynomial (Fin 4) K}
    {eL : Fin 3 → MvPolynomial (Fin 4) K} {fL : Fin 2 → MvPolynomial (Fin 4) K}
    (hS_L : S = (∑ i : Fin 3, rename (![4, 5, 6, 7] : Fin 4 → Fin 8) (eU i) * Evec i (X 0) (X 1) (X 2) (X 3)) +
      ∑ a : Fin 2, rename (![4, 5, 6, 7] : Fin 4 → Fin 8) (fU a) * Fvec a (X 0) (X 1) (X 2) (X 3))
    (hS_U : S = (∑ j : Fin 3, rename (![0, 1, 2, 3] : Fin 4 → Fin 8) (eL j) * Evec j (X 4) (X 5) (X 6) (X 7)) +
      ∑ b : Fin 2, rename (![0, 1, 2, 3] : Fin 4 → Fin 8) (fL b) * Fvec b (X 4) (X 5) (X 6) (X 7)) :
    ∃ (M : Fin 3 → Fin 3 → K) (P_EF : Fin 3 → Fin 2 → K)
      (P_FE : Fin 2 → Fin 3 → K) (N : Fin 2 → Fin 2 → K),
      S =
        (∑ i : Fin 3, ∑ j : Fin 3, C (M i j) * (Evec i (X 0) (X 1) (X 2) (X 3) * Evec j (X 4) (X 5) (X 6) (X 7))) +
        (∑ i : Fin 3, ∑ b : Fin 2, C (P_EF i b) * (Evec i (X 0) (X 1) (X 2) (X 3) * Fvec b (X 4) (X 5) (X 6) (X 7))) +
        (∑ a : Fin 2, ∑ j : Fin 3, C (P_FE a j) * (Fvec a (X 0) (X 1) (X 2) (X 3) * Evec j (X 4) (X 5) (X 6) (X 7))) +
        (∑ a : Fin 2, ∑ b : Fin 2, C (N a b) * (Fvec a (X 0) (X 1) (X 2) (X 3) * Fvec b (X 4) (X 5) (X 6) (X 7))) := by
  have hren_U : ∀ P : MvPolynomial (Fin 4) K,
      splitLU (rename (![4, 5, 6, 7] : Fin 4 → Fin 8) P) = C P := fun P => by
    have hcomp : splitLU.toRingHom.comp (rename (![4, 5, 6, 7] : Fin 4 → Fin 8)).toRingHom =
        (MvPolynomial.C : MvPolynomial (Fin 4) K →+* MvPolynomial (Fin 4) (MvPolynomial (Fin 4) K)) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [splitLU, MvPolynomial.algebraMap_eq]
      · intro i; fin_cases i <;> simp [splitLU]
    exact RingHom.congr_fun hcomp P
  have hren_L : ∀ P : MvPolynomial (Fin 4) K,
      splitLU (rename (![0, 1, 2, 3] : Fin 4 → Fin 8) P) = MvPolynomial.map C P := fun P => by
    have hcomp : splitLU.toRingHom.comp (rename (![0, 1, 2, 3] : Fin 4 → Fin 8)).toRingHom =
        MvPolynomial.map (C : K →+* MvPolynomial (Fin 4) K) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [splitLU, MvPolynomial.algebraMap_eq]
      · intro i; fin_cases i <;> simp [splitLU]
    exact RingHom.congr_fun hcomp P
  have hsplit_L : splitLU S =
      (∑ i : Fin 3, C (eU i) * Evec i (X 0) (X 1) (X 2) (X 3)) +
      ∑ a : Fin 2, C (fU a) * Fvec a (X 0) (X 1) (X 2) (X 3) := by
    conv_lhs => rw [hS_L]
    simp only [map_add, map_sum, map_mul, map_Evec, map_Fvec, hren_U]
    simp [splitLU]
  have hsplit_U : splitLU S =
      (∑ j : Fin 3, MvPolynomial.map C (eL j) * C (Evec j (X 0) (X 1) (X 2) (X 3))) +
      ∑ b : Fin 2, MvPolynomial.map C (fL b) * C (Fvec b (X 0) (X 1) (X 2) (X 3)) := by
    conv_lhs => rw [hS_U]
    simp only [map_add, map_sum, map_mul, map_Evec, map_Fvec, hren_L]
    simp [splitLU]
  have hcoeff_U : ∀ d : Fin 4 →₀ ℕ, (splitLU S).coeff d =
      (∑ j : Fin 3, C ((eL j).coeff d) * Evec j (X 0) (X 1) (X 2) (X 3)) +
      ∑ b : Fin 2, C ((fL b).coeff d) * Fvec b (X 0) (X 1) (X 2) (X 3) := fun d => by
    rw [hsplit_U]
    simp only [coeff_add', coeff_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_
    · rw [mul_comm, coeff_C_mul, coeff_map, mul_comm]
    · rw [mul_comm, coeff_C_mul, coeff_map, mul_comm]
  let ev : Fin 4 → (Fin 4 →₀ ℕ) := fun i => Finsupp.single i 1
  have hmon_L : splitLU S =
      monomial (ev 0) (eU 0) + monomial (ev 1) (-eU 0) + monomial (ev 2) (eU 0) + monomial (ev 3) (-eU 0) +
      monomial (ev 0 + ev 1) (fU 1) + monomial (ev 0 + ev 2) (eU 1 + fU 0 - fU 1) +
      monomial (ev 0 + ev 3) (-fU 0) + monomial (ev 1 + ev 2) (-fU 0) +
      monomial (ev 1 + ev 3) (-eU 1 + fU 0 - fU 1) + monomial (ev 2 + ev 3) (fU 1) +
      monomial (ev 0 + ev 1 + ev 2) (eU 2) + monomial (ev 0 + ev 1 + ev 3) (-eU 2) +
      monomial (ev 0 + ev 2 + ev 3) (eU 2) + monomial (ev 1 + ev 2 + ev 3) (-eU 2) := by
    rw [hsplit_L]
    simp only [ev, Fin.sum_univ_three, Fin.sum_univ_two, Evec, E0, E1, E2, Fvec, F0, F1,
      ← C_mul_X_eq_monomial, ← monomial_mul_X, map_add, map_sub, map_neg]
    ring
  have h_eU0 : eU 0 = (splitLU S).coeff (ev 0) := by
    rw [hmon_L]; simp only [coeff_add', coeff_monomial]
    simp [ev, Finsupp.ext_iff, Fin.forall_fin_succ]
  have h_fU1 : fU 1 = (splitLU S).coeff (ev 0 + ev 1) := by
    rw [hmon_L]; simp only [coeff_add', coeff_monomial]
    simp [ev, Finsupp.ext_iff, Fin.forall_fin_succ]
  have h_fU0 : fU 0 = -(splitLU S).coeff (ev 0 + ev 3) := by
    rw [hmon_L]; simp only [coeff_add', coeff_monomial]
    simp [ev, Finsupp.ext_iff, Fin.forall_fin_succ]
  have h_eU1 : eU 1 = (splitLU S).coeff (ev 0 + ev 1) + (splitLU S).coeff (ev 0 + ev 2) +
      (splitLU S).coeff (ev 0 + ev 3) := by
    rw [hmon_L]; simp only [coeff_add', coeff_monomial]
    simp [ev, Finsupp.ext_iff, Fin.forall_fin_succ]
  have h_eU2 : eU 2 = (splitLU S).coeff (ev 0 + ev 1 + ev 2) := by
    rw [hmon_L]; simp only [coeff_add', coeff_monomial]
    simp [ev, Finsupp.ext_iff, Fin.forall_fin_succ]
  let projE : Fin 3 → MvPolynomial (Fin 4) K → K
    | 0, P => P.coeff (ev 0)
    | 1, P => P.coeff (ev 0 + ev 1) + P.coeff (ev 0 + ev 2) + P.coeff (ev 0 + ev 3)
    | 2, P => P.coeff (ev 0 + ev 1 + ev 2)
  let projF : Fin 2 → MvPolynomial (Fin 4) K → K
    | 0, P => -P.coeff (ev 0 + ev 3)
    | 1, P => P.coeff (ev 0 + ev 1)
  let M : Fin 3 → Fin 3 → K := fun i j => projE i (eL j)
  let P_EF : Fin 3 → Fin 2 → K := fun i b => projE i (fL b)
  let P_FE : Fin 2 → Fin 3 → K := fun a j => projF a (eL j)
  let N : Fin 2 → Fin 2 → K := fun a b => projF a (fL b)
  have heU_eq : ∀ i : Fin 3, eU i =
      (∑ j : Fin 3, C (M i j) * Evec j (X 0) (X 1) (X 2) (X 3)) +
      ∑ b : Fin 2, C (P_EF i b) * Fvec b (X 0) (X 1) (X 2) (X 3)
    | 0 => by rw [h_eU0, hcoeff_U]
    | 1 => by
        rw [h_eU1, hcoeff_U, hcoeff_U, hcoeff_U]
        simp only [M, P_EF, projE, Fin.sum_univ_three, Fin.sum_univ_two, map_add]
        ring
    | 2 => by rw [h_eU2, hcoeff_U]
  have hfU_eq : ∀ a : Fin 2, fU a =
      (∑ j : Fin 3, C (P_FE a j) * Evec j (X 0) (X 1) (X 2) (X 3)) +
      ∑ b : Fin 2, C (N a b) * Fvec b (X 0) (X 1) (X 2) (X 3)
    | 0 => by
        rw [h_fU0, hcoeff_U]
        simp only [P_FE, N, projF, Fin.sum_univ_three, Fin.sum_univ_two, map_neg]
        ring
    | 1 => by rw [h_fU1, hcoeff_U]
  refine ⟨M, P_EF, P_FE, N, ?_⟩
  rw [hS_L]
  simp only [heU_eq, hfU_eq, map_add, map_mul, map_Evec, map_Fvec, rename_C, rename_X,
    Matrix.cons_val, Fin.sum_univ_three, Fin.sum_univ_two]
  ring

/-- **Proposition 27.1 (Normal-form algebra theorem, §§27.1–27.3)**:
if `PolyMA R`, `κ ≠ 0`, `levelPoly R ≠ 0`, and `AlternatingD1AlignedJet (alignEquiv hκ c R)`,
then there exist `M : Fin 3 → Fin 3 → K` (`M ≠ 0`) and `N : Fin 2 → Fin 2 → K` such that
`R = d1Family13 M N κ c`. -/
theorem exists_d1Family13_of_alternating_jet [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) {κ c : K} (hκ : κ ≠ 0) (hL0 : levelPoly R ≠ 0)
    (hJet : AlternatingD1AlignedJet (alignEquiv hκ c R)) :
    ∃ (M : Fin 3 → Fin 3 → K) (N : Fin 2 → Fin 2 → K),
      M ≠ 0 ∧ R = d1Family13 M N κ c := by
  set S := alignEquiv hκ c R
  have hMA : PolyMA S := polyMA_alignEquiv hκ hR
  have hMA_sw : PolyMA (swapLU S) := fun k => by
    have h := degreeOf_rename_of_injective (p := S) (f := (![4, 5, 6, 7, 0, 1, 2, 3] : Fin 8 → Fin 8))
      (by decide) (match k with | 0 => 4 | 1 => 5 | 2 => 6 | 3 => 7 | 4 => 0 | 5 => 1 | 6 => 2 | 7 => 3)
    fin_cases k <;> simpa [swapLU] using h.symm ▸ hMA _
  -- Step 1: Expand `S` in `J_L` with coefficients in `U`, and `swapLU S` in `J_U` with coefficients in `L`
  obtain ⟨eU, fU, hS_L⟩ := exists_JL_expansion_of_blockJet hMA hJet.1
  obtain ⟨eL, fL, hS_U'⟩ := exists_JL_expansion_of_blockJet hMA_sw hJet.2
  have hS_U : S = (∑ j : Fin 3, rename (![0, 1, 2, 3] : Fin 4 → Fin 8) (eL j) * Evec j (X 4) (X 5) (X 6) (X 7)) +
      ∑ b : Fin 2, rename (![0, 1, 2, 3] : Fin 4 → Fin 8) (fL b) * Fvec b (X 4) (X 5) (X 6) (X 7) := by
    have hinv : swapLU (swapLU S) = S := by
      simp only [swapLU, rename_rename]
      have hid : (![4, 5, 6, 7, 0, 1, 2, 3] : Fin 8 → Fin 8) ∘ ![4, 5, 6, 7, 0, 1, 2, 3] = id := by
        funext i; fin_cases i <;> rfl
      rw [hid, rename_id]; rfl
    rw [← hinv, hS_U']
    simp only [swapLU, map_add, map_sum, map_mul, map_Evec, map_Fvec, rename_X, rename_rename,
      Matrix.cons_val]
    have hcomp : (![4, 5, 6, 7, 0, 1, 2, 3] : Fin 8 → Fin 8) ∘ ![4, 5, 6, 7] = ![0, 1, 2, 3] := by
      funext i; fin_cases i <;> rfl
    rw [hcomp]
  -- Step 2: Read off the `5 × 5` constant coefficient matrices
  obtain ⟨M, P_EF, P_FE, N, hS_5x5⟩ := exists_5x5_of_JL_JU hS_L hS_U
  -- Step 3: Kill `P_FE` using `hJet.1` and `P_EF` using `hJet.2`
  obtain ⟨hP_FE_0, hP_FE_1⟩ := kill_mixed_FE hS_5x5 hJet.1.mixed_03 hJet.1.mixed_23
  have hswap_5x5 : swapLU S =
      (∑ j : Fin 3, ∑ i : Fin 3, C (M i j) * (Evec j (X 0) (X 1) (X 2) (X 3) * Evec i (X 4) (X 5) (X 6) (X 7))) +
      (∑ j : Fin 3, ∑ a : Fin 2, C (P_FE a j) * (Evec j (X 0) (X 1) (X 2) (X 3) * Fvec a (X 4) (X 5) (X 6) (X 7))) +
      (∑ b : Fin 2, ∑ i : Fin 3, C (P_EF i b) * (Fvec b (X 0) (X 1) (X 2) (X 3) * Evec i (X 4) (X 5) (X 6) (X 7))) +
      (∑ b : Fin 2, ∑ a : Fin 2, C (N a b) * (Fvec b (X 0) (X 1) (X 2) (X 3) * Fvec a (X 4) (X 5) (X 6) (X 7))) := by
    rw [hS_5x5]
    simp only [swapLU, map_add, map_mul, map_Evec, map_Fvec, rename_C, rename_X,
      Matrix.cons_val, Fin.sum_univ_three, Fin.sum_univ_two]
    ring
  obtain ⟨hP_EF_0, hP_EF_1⟩ := kill_mixed_FE (M := fun j i => M i j)
    (P_EF := fun j a => P_FE a j) (P_FE := fun b i => P_EF i b) (N := fun b a => N a b)
    hswap_5x5 hJet.2.mixed_03 hJet.2.mixed_23
  -- Pull back to `R = (alignEquiv hκ c).symm S = d1Family13 M N κ c`
  have hR_eq : R = d1Family13 M N κ c := by
    have hS13 : S =
        (∑ i : Fin 3, ∑ j : Fin 3, C (M i j) * Evec i (X 0) (X 1) (X 2) (X 3) * Evec j (X 4) (X 5) (X 6) (X 7)) +
        (∑ a : Fin 2, ∑ b : Fin 2, C (N a b) * Fvec a (X 0) (X 1) (X 2) (X 3) * Fvec b (X 4) (X 5) (X 6) (X 7)) := by
      rw [hS_5x5]
      simp only [Fin.sum_univ_three, Fin.sum_univ_two, hP_FE_0.1, hP_FE_0.2.1, hP_FE_0.2.2,
        hP_FE_1.1, hP_FE_1.2.1, hP_FE_1.2.2, hP_EF_0.1, hP_EF_0.2.1, hP_EF_0.2.2,
        hP_EF_1.1, hP_EF_1.2.1, hP_EF_1.2.2, map_zero, zero_mul, add_zero, mul_assoc]
    have hback := congrArg (alignEquiv hκ c).symm hS13
    rw [show S = alignEquiv hκ c R from rfl, AlgEquiv.symm_apply_apply] at hback
    rw [hback]
    simp only [d1Family13, alignEquiv, AlgEquiv.ofAlgHom_symm_apply, map_add, map_sum, map_mul,
      map_Evec, map_Fvec, aeval_C, aeval_X, Matrix.cons_val, MvPolynomial.algebraMap_eq]
  have hM_ne : M ≠ 0 := by
    intro hM0
    apply hL0
    have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
    by_contra hne
    obtain ⟨v, hv⟩ := exists_eval_ne_zero_iff.mpr hne
    have hev : eval v (levelPoly R) =
        eval ![v 0, v 1, v 1, v 1, v 2, v 2, v 2, v 3] R := by
      rw [levelPoly, eval_rename]
      congr 1; congr 1; funext i; fin_cases i <;> rfl
    rw [hev, hR_eq, hM0] at hv
    have h0 := eval_d1Family13_level (0 : Fin 3 → Fin 3 → K) N (c := c) hκ (v 0) (v 1) (v 2) (κ⁻¹ * (v 3 - c))
    have hk : κ * (κ⁻¹ * (v 3 - c)) + c = v 3 := by
      rw [← mul_assoc, mul_inv_cancel₀ hκ, one_mul, sub_add_cancel]
    rw [hk] at h0
    apply hv
    rw [h0]; simp [mEval]
  exact ⟨M, N, hM_ne, hR_eq⟩

/-- **Complete unconditional exclusion of any alternating-jet binary D1 rule (§§27–28.1 + §40)**:
if `R` is a `GoodRule` with `levelPoly R ≠ 0` satisfying `AlternatingD1AlignedJet (alignEquiv hκ c R)`
for some `κ ≠ 0, c : K`, then `False`. -/
theorem alternating_d1_jet_false [CharZero K] {R : MvPolynomial (Fin 8) K}
    {κ c : K} (hκ : κ ≠ 0) (hGood : GoodRule R) (hL0 : levelPoly R ≠ 0)
    (hJet : AlternatingD1AlignedJet (alignEquiv hκ c R)) : False := by
  obtain ⟨M, N, hM, hR_eq⟩ := exists_d1Family13_of_alternating_jet hGood.1 hκ hL0 hJet
  rw [hR_eq] at hGood
  exact d1Family13_false hκ hM hGood

end

end IntegrableSystems.CubeType.O2ResidualD1Reduction
