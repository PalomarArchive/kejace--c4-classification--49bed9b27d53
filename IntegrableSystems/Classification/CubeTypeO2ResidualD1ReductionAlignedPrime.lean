module

public import IntegrableSystems.Classification.CubeTypeO2ResidualD1ReductionAlignedFinal
public import IntegrableSystems.Classification.CubeTypeO2ResidualD1ReductionExit

/-!
# Unconditional Binary D1 Level-2 Vanishing (`D1BinaryLevel2VanishHyp`) and Full Binary D1 Exclusion

This module **unconditionally discharges** `D1BinaryLevel2VanishHyp K` (paper §21.1 / Theorem 99.5)
by pure elementary linear algebra — **without Theorem 99.5, without minimal-prime decomposition,
and without any CAS certificate**:

1. **Unconditional dominance of upper cube `0` whenever `G 5 ≠ 0`**:
   in `upperJetMatrix G 0`, the `7 × 7` submatrix on columns `![0, 4, 5, 6, 7, 8, 9]` is
   block-triangular with diagonal `(1, 1, 1, 1, G 5, G 5, G 5)`, hence has determinant `(G 5)^3 ≠ 0`.
2. **Pure linear-algebra contradiction (`not_all_pivot_rows_prop_of_G5_ne_zero`)**:
   when `G 3 + G 4 + G 5 = 0`, `G 5 ≠ 0`, `α 0 ≠ 0`, and `α 0 + κ * (α 4 + α 5 + α 6) = 0`,
   the four linear pivot pullbacks `p_k = A₁ ∘ V_k` (`k : Fin 4`) CANNOT all be proportional to `p_0`:
   - Comparing singleton differences `s_0 - s_1 = (α₀ + G₀ α₆)(e₁ - e₂)`,
     `s_1 - s_2 = (α₀ + G₁ α₅)(e₂ - e₃)`, `s_2 - s_3 = (α₀ + G₂ α₄)(e₃ - e₄)` forces at least two of
     `α₀ + G₀ α₆, α₀ + G₁ α₅, α₀ + G₂ α₄` to vanish, and forces all four `p_k` to be EQUAL (`c_k = 1`).
   - Comparing `p_0 = p_1 = p_2 = p_3` on pair coordinates `(e₂₃, e₂₄, e₃₄)` yields
     `α₆ G₃ = α₄ G₅` and `α₆ G₄ = α₅ G₅`, hence
     `0 = α₆ (G₃ + G₄ + G₅) = (α₄ + α₅ + α₆) G₅`, forcing `α₄ + α₅ + α₆ = 0`, contradicting
     `α₀ + κ (α₄ + α₅ + α₆) = 0` (`α₀ ≠ 0`).
3. **Direction-reversal (`Symmetry.gen 2`) symmetry**:
   applying `G 5 = 0` to `R` and to `rename (Symmetry.gen 2) R` gives `G 5 = 0` and `G 3 = 0`,
   and `G 3 + G 4 + G 5 = 0` then gives `G 4 = 0`.
4. **Complete unconditional closure of the binary D1 branch**:
   - `d1BinaryLevel2VanishHyp_unconditional : D1BinaryLevel2VanishHyp K`
   - `d1BinaryAffineToAlternatingJet_unconditional : D1BinaryAffineToAlternatingJet K`
   - `d1_binary_shape_false_unconditional`: unconditionally contradicts the binary D1 shape!
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ResidualD1ReductionAlignedPrime

open Function Finset MvPolynomial Matrix
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.CornerReversal
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2Residual
open IntegrableSystems.CubeType.O2ResidualFactors
open IntegrableSystems.CubeType.O2ResidualPivot
open IntegrableSystems.CubeType.O2ResidualWeightedCube
open IntegrableSystems.CubeType.O2ResidualD1Reduction
open IntegrableSystems.CubeType.O2ResidualD1ReductionAligned
open IntegrableSystems.CubeType.O2ResidualD1ReductionAlignedFinal
open IntegrableSystems.CubeType.O2ConjS
open IntegrableSystems.CubeType.O2ConjS2
open IntegrableSystems.CubeType.O2ConjSInfra

noncomputable section

/-! ## Section 1: Unconditional dominance of upper cube `0` for `G 5 ≠ 0` -/

/-- Columns `![0, 4, 5, 6, 7, 8, 9]` of `upperJetMatrix G 0` have determinant `(G 5) ^ 3`. -/
theorem upperJetMatrix0_submatrix_det {L : Type*} [Field L] (G : Fin 6 → L) :
    (upperJetMatrix G 0 (![0, 4, 5, 6, 7, 8, 9] : Fin 7 → Fin 10)).det =
      (G 5) ^ 3 := by
  let M : Matrix (Fin 7) (Fin 7) L :=
    upperJetMatrix G 0 (![0, 4, 5, 6, 7, 8, 9] : Fin 7 → Fin 10)
  have hupper : M.transpose.BlockTriangular id := by
    intro i j hij
    have hlt : j.val < i.val := hij
    fin_cases i <;> fin_cases j <;> first | (dsimp at hlt; omega) | simp [M, upperJetMatrix, upperJetMap, lowerOutJet]
  rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hupper]
  rw [Fin.prod_univ_seven]
  have hd : ∀ i : Fin 7, M.transpose i i = if i.val < 4 then 1 else G 5 := fun i => by
    fin_cases i <;> simp [M, upperJetMatrix, upperJetMap, lowerOutJet]
  simp only [hd]; norm_num; ring

/-! ## Section 2: Pure linear-algebra contradiction for `G 5 ≠ 0` and `G 3 + G 4 + G 5 = 0` -/

/-- Helper: exact evaluation of the `k`-th upper linear pivot row `p_k = A₁ ∘ V_k` on `e_j : Fin 10 → L`. -/
def pivotRow {L : Type*} [Field L] (G : Fin 6 → L) (α : Fin 7 → L) (u : Fin 4) (j : Fin 10) : L :=
  ∑ r : Fin 7, α r * upperJetMap G u (Pi.single j 1) r

/-- **Pure linear-algebra contradiction (replaces Theorem 99.5 + §21.1)**:
if `G 3 + G 4 + G 5 = 0`, `G 5 ≠ 0`, `α 0 ≠ 0`, and `α 0 + κ * (α 4 + α 5 + α 6) = 0`,
then the 4 pivot rows `pivotRow G α u` (`u : Fin 4`) CANNOT all be proportional to `pivotRow G α 0`! -/
theorem not_all_pivotRow_prop_of_G5_ne_zero {L : Type*} [Field L]
    {G : Fin 6 → L} {α : Fin 7 → L} {κ : L}
    (hsum2 : G 3 + G 4 + G 5 = 0) (hG5 : G 5 ≠ 0)
    (hα0 : α 0 ≠ 0) (hαsum : α 0 + κ * (α 4 + α 5 + α 6) = 0)
    (hprop : ∀ u : Fin 4, ∃ c : L, ∀ j : Fin 10, pivotRow G α u j = c * pivotRow G α 0 j) :
    False := by
  choose c hc using hprop
  -- Explicit coordinate formulas for `pivotRow G α u j`
  have hp0 : ∀ j : Fin 10, pivotRow G α 0 j =
      match j with
      | 0 => α 0 + G 0 * (α 4 + α 5 + α 6)
      | 1 => G 1 * (α 4 + α 5)
      | 2 => G 2 * α 4 + G 1 * α 6
      | 3 => G 2 * (α 5 + α 6)
      | 4 => α 1 + (α 4 + α 5) * G 3
      | 5 => α 2 + α 4 * G 4 + α 6 * G 3
      | 6 => α 3 + (α 5 + α 6) * G 4
      | 7 => α 4 * G 5
      | 8 => α 5 * G 5
      | 9 => α 6 * G 5 := fun j => by
    fin_cases j <;> simp [pivotRow, Fin.sum_univ_seven, upperJetMatrix, upperJetMap, lowerOutJet] <;> ring
  have hp1 : ∀ j : Fin 10, pivotRow G α 1 j =
      match j with
      | 0 => G 0 * (α 4 + α 5)
      | 1 => α 0 + G 1 * (α 4 + α 5) + G 0 * α 6
      | 2 => G 2 * α 4 + G 1 * α 6
      | 3 => G 2 * (α 5 + α 6)
      | 4 => α 1 + (α 4 + α 5) * G 3
      | 5 => α 4 * G 4
      | 6 => α 5 * G 4
      | 7 => α 2 + α 4 * G 5 + α 6 * G 3
      | 8 => α 3 + α 5 * G 5 + α 6 * G 4
      | 9 => α 6 * G 5 := fun j => by
    fin_cases j <;> simp [pivotRow, Fin.sum_univ_seven, upperJetMatrix, upperJetMap, lowerOutJet] <;> ring
  have hp2 : ∀ j : Fin 10, pivotRow G α 2 j =
      match j with
      | 0 => G 0 * (α 4 + α 5)
      | 1 => G 1 * α 4 + G 0 * α 6
      | 2 => α 0 + G 2 * α 4 + G 1 * (α 5 + α 6)
      | 3 => G 2 * (α 5 + α 6)
      | 4 => α 4 * G 3
      | 5 => α 1 + α 4 * G 4 + α 5 * G 3
      | 6 => α 5 * G 4
      | 7 => α 2 + α 4 * G 5 + α 6 * G 3
      | 8 => α 6 * G 4
      | 9 => α 3 + (α 5 + α 6) * G 5 := fun j => by
    fin_cases j <;> simp [pivotRow, Fin.sum_univ_seven, upperJetMatrix, upperJetMap, lowerOutJet] <;> ring
  have hp3 : ∀ j : Fin 10, pivotRow G α 3 j =
      match j with
      | 0 => G 0 * (α 4 + α 5)
      | 1 => G 1 * α 4 + G 0 * α 6
      | 2 => G 1 * (α 5 + α 6)
      | 3 => α 0 + G 2 * (α 4 + α 5 + α 6)
      | 4 => α 4 * G 3
      | 5 => α 5 * G 3
      | 6 => α 1 + (α 4 + α 5) * G 4
      | 7 => α 6 * G 3
      | 8 => α 2 + α 4 * G 5 + α 6 * G 4
      | 9 => α 3 + (α 5 + α 6) * G 5 := fun j => by
    fin_cases j <;> simp [pivotRow, Fin.sum_univ_seven, upperJetMatrix, upperJetMap, lowerOutJet] <;> ring
  -- Helper: if `c 1 = 1`, `c 2 = 1`, `c 3 = 1`, we get `α 6 * (G 3 + G 4 + G 5) = (α 4 + α 5 + α 6) * G 5`, contradiction!
  have hcontra_all1 : c 1 = 1 → c 2 = 1 → c 3 = 1 → False := by
    intro hc1 hc2 hc3
    have h2_8 := hc 2 8; rw [hc2, one_mul, hp2 8, hp0 8] at h2_8
    have h3_7 := hc 3 7; rw [hc3, one_mul, hp3 7, hp0 7] at h3_7
    have hkill : (α 4 + α 5 + α 6) * G 5 = 0 := by
      linear_combination α 6 * hsum2 - h3_7 - h2_8
    have hα456 : α 4 + α 5 + α 6 = 0 := (mul_eq_zero.mp hkill).resolve_right hG5
    rw [hα456, mul_zero, add_zero] at hαsum
    exact hα0 hαsum
  -- Helper: `c 1 = 1` + `α 6 ≠ 0` forces `c 2 = 1` and `c 3 = 1`? Almost:
  -- `c 1 = 1` gives `α 2 + α 6 * G 3 = 0` and `α 3 + α 6 * G 4 = 0`.
  -- Then if `α 4 ≠ 0`, `hp2 7` gives `α 4 * G 5 = c 2 * (α 4 * G 5) ⇒ c 2 = 1`,
  -- and then `hp2 9` gives `α 3 + α 5 * G 5 = 0`, so `hp3 9` gives `α 6 * G 5 = c 3 * (α 6 * G 5) ⇒ c 3 = 1`!
  have h1_to_3 : c 1 = 1 → c 2 = 1 → α 6 ≠ 0 → False := by
    intro hc1 hc2 hα6
    have h2_9 := hc 2 9; rw [hc2, one_mul, hp2 9, hp0 9] at h2_9
    have h3_9 := hc 3 9; rw [hp3 9, hp0 9] at h3_9
    have hc3 : c 3 = 1 := by
      have hmul : (c 3 - 1) * (α 6 * G 5) = 0 := by linear_combination -h3_9 + h2_9
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (mul_ne_zero hα6 hG5))
    exact hcontra_all1 hc1 hc2 hc3
  have h1_and_α46 : c 1 = 1 → α 4 ≠ 0 → α 6 ≠ 0 → False := by
    intro hc1 hα4 hα6
    have h1_7 := hc 1 7; rw [hc1, one_mul, hp1 7, hp0 7] at h1_7
    have h2_7 := hc 2 7; rw [hp2 7, hp0 7] at h2_7
    have hc2 : c 2 = 1 := by
      have hmul : (c 2 - 1) * (α 4 * G 5) = 0 := by linear_combination -h2_7 + h1_7
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (mul_ne_zero hα4 hG5))
    exact h1_to_3 hc1 hc2 hα6
  -- Singleton differences:
  -- `s 0 - s 1 = (α 0 + G 0 * α 6) • (e₀ - e₁)`
  -- `s 1 - s 2 = (α 0 + G 1 * α 5) • (e₁ - e₂)`
  -- `s 2 - s 3 = (α 0 + G 2 * α 4) • (e₂ - e₃)`
  have hs01 : ∀ j : Fin 4, pivotRow G α 0 (j.castLE (by decide)) - pivotRow G α 1 (j.castLE (by decide)) =
      match j with | 0 => α 0 + G 0 * α 6 | 1 => -(α 0 + G 0 * α 6) | 2 => 0 | 3 => 0 := by
    intro j; fin_cases j <;> simp [hp0, hp1] <;> ring
  have hs12 : ∀ j : Fin 4, pivotRow G α 1 (j.castLE (by decide)) - pivotRow G α 2 (j.castLE (by decide)) =
      match j with | 0 => 0 | 1 => α 0 + G 1 * α 5 | 2 => -(α 0 + G 1 * α 5) | 3 => 0 := by
    intro j; fin_cases j <;> simp [hp1, hp2] <;> ring
  have hs23 : ∀ j : Fin 4, pivotRow G α 2 (j.castLE (by decide)) - pivotRow G α 3 (j.castLE (by decide)) =
      match j with | 0 => 0 | 1 => 0 | 2 => α 0 + G 2 * α 4 | 3 => -(α 0 + G 2 * α 4) := by
    intro j; fin_cases j <;> simp [hp2, hp3] <;> ring
  -- Express singleton differences via `c 1, c 2, c 3`!
  have hd01 : ∀ j : Fin 4, (1 - c 1) * pivotRow G α 0 (j.castLE (by decide)) =
      match j with | 0 => α 0 + G 0 * α 6 | 1 => -(α 0 + G 0 * α 6) | 2 => 0 | 3 => 0 := fun j => by
    rw [← hs01 j, hc 1 (j.castLE (by decide))]; ring
  have hd12 : ∀ j : Fin 4, (c 1 - c 2) * pivotRow G α 0 (j.castLE (by decide)) =
      match j with | 0 => 0 | 1 => α 0 + G 1 * α 5 | 2 => -(α 0 + G 1 * α 5) | 3 => 0 := fun j => by
    rw [← hs12 j, hc 1 (j.castLE (by decide)), hc 2 (j.castLE (by decide))]; ring
  have hd23 : ∀ j : Fin 4, (c 2 - c 3) * pivotRow G α 0 (j.castLE (by decide)) =
      match j with | 0 => 0 | 1 => 0 | 2 => α 0 + G 2 * α 4 | 3 => -(α 0 + G 2 * α 4) := fun j => by
    rw [← hs23 j, hc 2 (j.castLE (by decide)), hc 3 (j.castLE (by decide))]; ring
  -- Case split on whether `c 1 = 1`!
  by_cases hc1 : c 1 = 1
  · -- `c 1 = 1` ⇒ `α 0 + G 0 * α 6 = 0` ⇒ `α 6 ≠ 0`!
    have hA : α 0 + G 0 * α 6 = 0 := by have h := hd01 0; rw [hc1, sub_self, zero_mul] at h; exact h.symm
    have hα6 : α 6 ≠ 0 := fun hz => hα0 (by rw [hz, mul_zero, add_zero] at hA; exact hA)
    by_cases hc2 : c 2 = 1
    · exact h1_to_3 hc1 hc2 hα6
    · -- `c 1 - c 2 ≠ 0`! Then `hd12 3` gives `pivotRow G α 0 3 = 0`, and `hd23 3` gives `α 0 + G 2 * α 4 = 0` ⇒ `α 4 ≠ 0`!
      have hc12 : c 1 - c 2 ≠ 0 := by rw [hc1]; exact sub_ne_zero.mpr (Ne.symm hc2)
      have hp0_3 : pivotRow G α 0 3 = 0 := (mul_eq_zero.mp (hd12 3)).resolve_left hc12
      have hC : α 0 + G 2 * α 4 = 0 := by
        have h := hd23 3; change (c 2 - c 3) * pivotRow G α 0 3 = -(α 0 + G 2 * α 4) at h
        rw [hp0_3, mul_zero] at h; exact neg_eq_zero.mp h.symm
      have hα4 : α 4 ≠ 0 := fun hz => hα0 (by rw [hz, mul_zero, add_zero] at hC; exact hC)
      exact h1_and_α46 hc1 hα4 hα6
  · -- `c 1 ≠ 1` ⇒ `1 - c 1 ≠ 0`!
    have h1c1 : 1 - c 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hc1)
    have hp0_2 : pivotRow G α 0 2 = 0 := (mul_eq_zero.mp (hd01 2)).resolve_left h1c1
    have hp0_3 : pivotRow G α 0 3 = 0 := (mul_eq_zero.mp (hd01 3)).resolve_left h1c1
    -- From `hp0_2 = 0` and `hp0_3 = 0`, `hd12 2` gives `α 0 + G 1 * α 5 = 0` (`α 5 ≠ 0`) and `hd23 3` gives `α 0 + G 2 * α 4 = 0` (`G 2 ≠ 0`)!
    have hB : α 0 + G 1 * α 5 = 0 := by
      have h := hd12 2; change (c 1 - c 2) * pivotRow G α 0 2 = -(α 0 + G 1 * α 5) at h
      rw [hp0_2, mul_zero] at h; exact neg_eq_zero.mp h.symm
    have hC : α 0 + G 2 * α 4 = 0 := by
      have h := hd23 3; change (c 2 - c 3) * pivotRow G α 0 3 = -(α 0 + G 2 * α 4) at h
      rw [hp0_3, mul_zero] at h; exact neg_eq_zero.mp h.symm
    have hα5 : α 5 ≠ 0 := fun hz => hα0 (by rw [hz, mul_zero, add_zero] at hB; exact hB)
    have hG2 : G 2 ≠ 0 := fun hz => hα0 (by rw [hz, zero_mul, add_zero] at hC; exact hC)
    -- `hp0_3 = G 2 * (α 5 + α 6) = 0` ⇒ `α 6 = -α 5 ≠ 0`!
    rw [hp0 3] at hp0_3
    have hα56 : α 5 + α 6 = 0 := (mul_eq_zero.mp hp0_3).resolve_left hG2
    have hα6 : α 6 ≠ 0 := fun hz => hα5 (by rw [hz, add_zero] at hα56; exact hα56)
    -- Now `hc 1 9` gives `α 6 * G 5 = c 1 * (α 6 * G 5)` ⇒ `c 1 = 1`, contradicting `hc1`!
    have h1_9 := hc 1 9; rw [hp1 9, hp0 9] at h1_9
    have hmul : (c 1 - 1) * (α 6 * G 5) = 0 := by linear_combination -h1_9
    exact hc1 (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (mul_ne_zero hα6 hG5)))

/-! ## Section 3: Unconditional `D1BinaryLevel2VanishHyp`, `D1BinaryAffineToAlternatingJet`, and Binary D1 Exclusion -/

variable {K : Type*} [Field K]

/-- **Unconditional `G 5 = 0` for any affine-binary D1 `GoodRule R`**:
combining `upperJetMatrix0_submatrix_det`, `not_all_pivotRow_prop_of_G5_ne_zero`, and
`false_of_goodRule_levelJet_submersive_nonprop` (from `CubeTypeO2ResidualD1ReductionCubeJet`)! -/
theorem binary_d1_G5_eq_zero [CharZero K]
    {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    {κ c : K} (hκ : κ ≠ 0) (hL : levelPoly R ≠ 0)
    (hdvdR : (X 3 - C κ * X 1 - C c) ∣ levelPoly R)
    (hdvdL : (X 2 - C κ * X 0 - C c) ∣ levelPoly R) :
    let L := LevelField K
    let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
    let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
    let y : L := algebraMap K L κ * p + algebraMap K L c
    let a : L := aeval (lowerLevel7 x p q) (pivot7Free R)
    let G : Fin 6 → L := fun k =>
      -(aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
        y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R))) / a
    G 5 = 0 := by
  intro L emb x p q y a G
  by_contra hG5
  set κL : L := algebraMap K L κ
  set μ := upperLevel7 p q y
  set α : Fin 7 → L := fun r => aeval μ (pderiv r (pivot7Free R))
  obtain ⟨ha_ne, hsol, hgrad, hupA, hα0, _, hGsum2, _, hαsum⟩ :=
    affine_binary_generic_levelDatum hGood.1 hκ hL hdvdR hdvdL
  have hdet0 : (upperJetMatrix G 0 (![0, 4, 5, 6, 7, 8, 9] : Fin 7 → Fin 10)).det ≠ 0 := by
    rw [upperJetMatrix0_submatrix_det]; exact pow_ne_zero 3 hG5
  have he_inj : Function.Injective (![0, 4, 5, 6, 7, 8, 9] : Fin 7 → Fin 10) := by
    intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | simp at hab
  have hnonprop : ∃ k : Fin 4, ¬ (∃ c : L, ∀ j : Fin 10, pivotRow G α k j = c * pivotRow G α 0 j) := by
    by_contra hall
    push Not at hall
    exact not_all_pivotRow_prop_of_G5_ne_zero hGsum2 hG5 hα0 hαsum hall
  obtain ⟨k, hk⟩ := hnonprop
  have hne_cross : ∃ j1 j2 : Fin 10,
      pivotRow G α 0 j1 * pivotRow G α k j2 ≠ pivotRow G α 0 j2 * pivotRow G α k j1 := by
    by_contra hzero; push Not at hzero
    have hp0_ne : ∃ j0 : Fin 10, pivotRow G α 0 j0 ≠ 0 := by
      by_contra hall0; push Not at hall0
      let M : Matrix (Fin 7) (Fin 7) L :=
        upperJetMatrix G 0 (![0, 4, 5, 6, 7, 8, 9] : Fin 7 → Fin 10)
      have hvec : M.transpose *ᵥ α = 0 := by
        ext j
        have h0 := hall0 (![0, 4, 5, 6, 7, 8, 9] j)
        dsimp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, upperJetMatrix, Pi.zero_apply]
        dsimp only [pivotRow] at h0
        rw [← h0]
        exact Finset.sum_congr rfl fun r _ => mul_comm _ _
      have hdetT : M.transpose.det ≠ 0 := by rw [Matrix.det_transpose]; exact hdet0
      have hα_zero : α = 0 := by
        have h1 := congrArg (M.transpose⁻¹ *ᵥ ·) hvec
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetT),
          Matrix.one_mulVec, Matrix.mulVec_zero] at h1
        exact h1
      exact hα0 (congrFun hα_zero 0)
    obtain ⟨j0, hj0⟩ := hp0_ne
    apply hk
    refine ⟨pivotRow G α k j0 / pivotRow G α 0 j0, fun j => ?_⟩
    have h := hzero j0 j
    rw [div_mul_eq_mul_div, eq_div_iff hj0]
    linear_combination h
  obtain ⟨j1, j2, hcross_ne⟩ := hne_cross
  exact false_of_goodRule_levelJet_submersive_nonprop hGood ha_ne hsol hgrad hupA
    0 k (![0, 4, 5, 6, 7, 8, 9] : Fin 7 → Fin 10) he_inj hdet0 (Pi.single j1 1) (Pi.single j2 1) hcross_ne

/-- **Unconditional discharge of `D1BinaryLevel2VanishHyp K` (replaces Theorem 99.5 + §21.1!)**:
for every affine-binary D1 `GoodRule R`, `G 3 = 0 ∧ G 4 = 0 ∧ G 5 = 0`! -/
theorem d1BinaryLevel2VanishHyp_unconditional [CharZero K] :
    D1BinaryLevel2VanishHyp K := by
  intro R κ c hκ hGood _hsp hL _hnR _hnRev hdvdR hdvdL
  have hG5 := binary_d1_G5_eq_zero hGood hκ hL hdvdR hdvdL
  -- Apply `binary_d1_G5_eq_zero` to `rename (Symmetry.gen 2) R` to get `G 3 = 0`!
  have hGood' : GoodRule (rename (Symmetry.gen 2) R) := (goodRule_rename_gen_two_iff R).mpr hGood
  have hL_eq : levelPoly (rename (Symmetry.gen 2) R) = levelPoly R := by
    unfold levelPoly
    rw [rename_rename]
    have hcomp : levelMap ∘ (Symmetry.gen 2 : Fin 8 → Fin 8) = levelMap := by
      funext i; fin_cases i <;> rfl
    rw [hcomp]
  have hL' : levelPoly (rename (Symmetry.gen 2) R) ≠ 0 := by rw [hL_eq]; exact hL
  have hdvdR' : (X 3 - C κ * X 1 - C c) ∣ levelPoly (rename (Symmetry.gen 2) R) := by rw [hL_eq]; exact hdvdR
  have hdvdL' : (X 2 - C κ * X 0 - C c) ∣ levelPoly (rename (Symmetry.gen 2) R) := by rw [hL_eq]; exact hdvdL
  have hG5' := binary_d1_G5_eq_zero hGood' hκ hL' hdvdR' hdvdL'
  -- Relate `G' 5` of `rename (Symmetry.gen 2) R` to `G 3` of `R` via `levelJet_rename_gen_two`!
  let L := LevelField K
  let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
  set x : L := emb (X 0); set p : L := emb (X 1); set q : L := emb (X 2)
  set y : L := algebraMap K L κ * p + algebraMap K L c
  set a : L := aeval (lowerLevel7 x p q) (pivot7Free R)
  set G : Fin 6 → L := fun k =>
    -(aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
      y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R))) / a
  obtain ⟨ha_ne, hsol, hgrad, hupA, hα0, _, hGsum2, _, _⟩ :=
    affine_binary_generic_levelDatum hGood.1 hκ hL hdvdR hdvdL
  obtain ⟨ha_ne', _, hgrad', _, _⟩ :=
    levelJet_rename_gen2 hGood.1 ha_ne hsol hgrad hupA hα0
  have hG3 : G 3 = 0 := by
    have hg5' := hgrad' 5
    dsimp only [revG] at hg5'
    have hG5'_val : -(aeval (lowerLevel7 x p q) (pderiv (5 : Fin 6).succ (const7Free (rename (Symmetry.gen 2) R))) +
        y * aeval (lowerLevel7 x p q) (pderiv (5 : Fin 6).succ (pivot7Free (rename (Symmetry.gen 2) R)))) /
        aeval (lowerLevel7 x p q) (pivot7Free (rename (Symmetry.gen 2) R)) = 0 := hG5'
    rw [hg5', neg_neg, mul_div_cancel_left₀ _ ha_ne'] at hG5'_val
    exact hG5'_val
  have hG4 : G 4 = 0 := by
    change G 3 + G 4 + G 5 = 0 at hGsum2
    change G 5 = 0 at hG5
    linear_combination hGsum2 - hG3 - hG5
  exact ⟨hG3, hG4, hG5⟩

/-- **UNCONDITIONAL `D1BinaryAffineToAlternatingJet K`** (zero Theorem 99.5, zero CAS!):
every affine-binary D1 `GoodRule R` with nonregular level data in both orientations satisfies
`AlternatingD1AlignedJet (alignEquiv hκ c R)`. -/
theorem d1BinaryAffineToAlternatingJet_unconditional [CharZero K] :
    D1BinaryAffineToAlternatingJet K :=
  d1BinaryAffineToAlternatingJet_of_level2_vanish d1BinaryLevel2VanishHyp_unconditional

/-- **UNCONDITIONAL FULL BINARY D1 SHAPE EXCLUSION**:
contradicts the exact binary D1 alternative returned by `O2ResidualFactors.doubly_singular_shapes_of_frame`
with ZERO unproved hypotheses! -/
theorem d1_binary_shape_false_unconditional [CharZero K] [IsAlgClosed K]
    {R : MvPolynomial (Fin 8) K} {S₀ c₀ : MvPolynomial (Fin 3) K} {ς₂ : MvPolynomial (Fin 2) K}
    (hGood : GoodRule R) (hsp : SplitLevel R)
    (hnR : ¬ LevelDatumReg R) (hnRev : ¬ LevelDatumReg (revPoly R))
    (hfac : levelPoly R = rename embLeft S₀ * rename embMid ς₂ * rename embRight c₀)
    (hS₀ : Irreducible S₀) (hS₀_d0 : S₀.degreeOf 0 = 1)
    (hc₀ : Irreducible c₀) (hc₀_d0 : c₀.degreeOf 0 = 1) (hc₀_d1 : c₀.degreeOf 1 = 0)
    (hc₀_d2 : c₀.degreeOf 2 = 1) (hς₂_ne : ς₂ ≠ 0) (hassoc : Associated S₀ c₀) : False :=
  d1_binary_shape_false_of_jet_bridge (d1BinaryAffineToAlternatingJet_unconditional (K := K))
    hGood hsp hnR hnRev hfac hS₀ hS₀_d0 hc₀ hc₀_d0 hc₀_d1 hc₀_d2 hς₂_ne hassoc

end

end IntegrableSystems.CubeType.O2ResidualD1ReductionAlignedPrime
