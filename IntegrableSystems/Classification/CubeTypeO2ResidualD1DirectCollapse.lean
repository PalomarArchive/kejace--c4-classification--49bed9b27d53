/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.CubeTypeO2ResidualD1DirectBridge

/-!
# Direct Collapse of the Nonbinary D1 Second-Jet Certificates

Replaces the legacy `CubeTypeO2ResidualD1DirectCert*` certificate modules (18 modules / 11,098
lines in the `CubeTypeO2MainProof` closure) with a single direct, human-readable proof of all four
finite certificates for `d1NonbinaryExitExcluded_of_direct_certs`:

1. **Reversal involution symmetry** (`upperJetMap_rev`): swapping `(0,1,2,3) ↔ (3,2,1,0)` halves
   both coverage (`G 2 = 1` vs `G 0 = 1`) and the linear/quadratic kernels (Row B vs Row C).
2. **Normalized dominance (`dominanceCert`)**: five explicit `7 × 7` block-triangular minors.
3. **Seven-point first-jet coverage (`coverageCert`)**: singleton-block reduction followed by
   direct elementary elimination for `G 0 = 1` and `G 1 = 1` (and reversal for `G 2 = 1`).
4. **Pivot-cancellation & polarization**: at every point of `D1DirectSevenPointRow`, the four
   pivot pullbacks coincide (Rows A, B, C) or vanish on `u ∈ {0, 3}` and coincide on `u ∈ {1, 2}`
   (real row `P0`). Cancelling the nonzero common linear factor and polarizing reduces the degree-3
   cross identities to exact bilinear equalities `B(V_u e_a, V_u e_b) = B(V_k e_a, V_k e_b)`, from
   which all 7 linear and 21 quadratic coefficients vanish in a 1-entry-per-step triangular cascade
   with coefficients in `{1, 2, t}`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ResidualD1Direct

open O2ResidualD1DirectBridge O2ResidualD1Reduction

noncomputable section

/-! ## Section 1: Reversal Involution Symmetry -/

section Reversal

variable {K : Type*}

private def rev4 : Fin 4 → Fin 4 := ![3, 2, 1, 0]
private def rev6 (G : Fin 6 → K) : Fin 6 → K := ![G 2, G 1, G 0, G 5, G 4, G 3]
private def rev7Idx : Fin 7 → Fin 7 := ![0, 3, 2, 1, 6, 5, 4]
private def rev7 (w : Fin 7 → K) : Fin 7 → K := fun i => w (rev7Idx i)
private def rev10Idx : Fin 10 → Fin 10 := ![3, 2, 1, 0, 9, 8, 6, 7, 5, 4]
private def rev10 (z : Fin 10 → K) : Fin 10 → K := fun j => z (rev10Idx j)

private lemma rev6_invol (G : Fin 6 → K) : rev6 (rev6 G) = G := by funext i; fin_cases i <;> rfl
private lemma rev7Idx_invol (i : Fin 7) : rev7Idx (rev7Idx i) = i := by fin_cases i <;> rfl
private lemma rev7_invol (w : Fin 7 → K) : rev7 (rev7 w) = w := by funext i; simp [rev7, rev7Idx_invol]
private lemma rev10Idx_invol (j : Fin 10) : rev10Idx (rev10Idx j) = j := by fin_cases j <;> rfl
private lemma rev10_invol (z : Fin 10 → K) : rev10 (rev10 z) = z := by funext j; simp [rev10, rev10Idx_invol]

end Reversal

section FieldOnly

variable {K : Type*} [Field K]

private lemma upperJetMap_rev (G : Fin 6 → K) (u : Fin 4) (z : Fin 10 → K) :
    upperJetMap (rev6 G) u (rev10 z) = rev7 (upperJetMap G (rev4 u) z) := by
  funext i
  fin_cases u <;> fin_cases i <;>
    simp [rev4, rev6, rev7, rev7Idx, rev10, rev10Idx, upperJetMap, lowerOutJet] <;> ring

private lemma sum_rev7 (f g : Fin 7 → K) :
    (∑ i : Fin 7, rev7 f i * rev7 g i) = ∑ i : Fin 7, f i * g i :=
  (⟨rev7Idx, rev7Idx, rev7Idx_invol, rev7Idx_invol⟩ : Fin 7 ≃ Fin 7).sum_comp fun i => f i * g i

private lemma double_sum_rev7 (Q : Fin 7 → Fin 7 → K) (w : Fin 7 → K) :
    (∑ i : Fin 7, ∑ j : Fin 7, rev7 w i * rev7 w j * Q (rev7Idx i) (rev7Idx j)) =
      ∑ i : Fin 7, ∑ j : Fin 7, w i * w j * Q i j := by
  let e : Fin 7 ≃ Fin 7 := ⟨rev7Idx, rev7Idx, rev7Idx_invol, rev7Idx_invol⟩
  calc (∑ i : Fin 7, ∑ j : Fin 7, w (e i) * w (e j) * Q (e i) (e j))
      = ∑ i : Fin 7, ∑ j : Fin 7, w (e i) * w j * Q (e i) j :=
        Finset.sum_congr rfl fun i _ => e.sum_comp fun j => w (e i) * w j * Q (e i) j
    _ = ∑ i : Fin 7, ∑ j : Fin 7, w i * w j * Q i j :=
        e.sum_comp fun i => ∑ j : Fin 7, w i * w j * Q i j

private lemma sevenPointRow_rev {G : Fin 6 → K} {α : Fin 7 → K}
    (h : D1DirectSevenPointRow G α) : D1DirectSevenPointRow (rev6 G) (rev7 α) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩
  · left; exact ⟨by funext i; fin_cases i <;> rfl, by funext i; fin_cases i <;> rfl⟩
  · right; left
    refine ⟨-t, by linear_combination ht, ?_, ?_⟩
    · funext i; fin_cases i <;> simp [rev6]
    · funext i; fin_cases i <;> simp [rev7, rev7Idx]
  · right; right; right
    exact ⟨t, ht, by funext i; fin_cases i <;> rfl, by funext i; fin_cases i <;> rfl⟩
  · right; right; left
    exact ⟨t, ht, by funext i; fin_cases i <;> rfl, by funext i; fin_cases i <;> rfl⟩

/-! ## Section 2: Normalized Dominance Certificate -/

private theorem det_block_upper7 (M : Matrix (Fin 7) (Fin 7) K)
    (h0 : ∀ j : Fin 7, M 0 j = if j = 0 then 1 else 0)
    (h1 : ∀ j : Fin 7, M 1 j = if j = 1 then 1 else 0)
    (h2 : ∀ j : Fin 7, M 2 j = if j = 2 then 1 else 0)
    (h3 : ∀ j : Fin 7, M 3 j = if j = 3 then 1 else 0) :
    M.det =
      M 4 4 * (M 5 5 * M 6 6 - M 5 6 * M 6 5) -
      M 4 5 * (M 5 4 * M 6 6 - M 5 6 * M 6 4) +
      M 4 6 * (M 5 4 * M 6 5 - M 5 5 * M 6 4) := by
  let B : Matrix (Fin 3) (Fin 3) K :=
    Matrix.of fun i j => M ⟨i.val + 4, by omega⟩ ⟨j.val + 4, by omega⟩
  have hblock : M = Matrix.reindex (finSumFinEquiv (m := 4) (n := 3)) (finSumFinEquiv (m := 4) (n := 3))
      (Matrix.fromBlocks (1 : Matrix (Fin 4) (Fin 4) K) 0
        (Matrix.of fun i j => M ⟨i.val + 4, by omega⟩ ⟨j.val, by omega⟩) B) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, h0, h1, h2, h3, Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv,
        Fin.addCases, Matrix.fromBlocks]
  conv_lhs => rw [hblock]
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul,
    Matrix.det_fin_three]
  simp only [B, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  change M 4 4 * M 5 5 * M 6 6 - M 4 4 * M 5 6 * M 6 5 - M 4 5 * M 5 4 * M 6 6 +
      M 4 5 * M 5 6 * M 6 4 + M 4 6 * M 5 4 * M 6 5 - M 4 6 * M 5 5 * M 6 4 = _
  ring

private lemma det_pair_left (G : Fin 6 → K) :
    (upperJetMatrix G 3 ![3, 6, 8, 9, 4, 5, 7]).det = (G 3) ^ 3 := by
  rw [det_block_upper7]
  · simp [upperJetMatrix, upperJetMap, lowerOutJet, Pi.single_apply]; ring
  all_goals intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]

private lemma det_pair_right (G : Fin 6 → K) :
    (upperJetMatrix G 0 ![0, 4, 5, 6, 7, 8, 9]).det = (G 5) ^ 3 := by
  rw [det_block_upper7]
  · simp [upperJetMatrix, upperJetMap, lowerOutJet, Pi.single_apply]; ring
  all_goals intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]

private lemma det_middle_singleton0 (G : Fin 6 → K) :
    (upperJetMatrix G 2 ![2, 5, 7, 9, 0, 6, 8]).det = G 0 * (G 4) ^ 2 := by
  rw [det_block_upper7]
  · simp [upperJetMatrix, upperJetMap, lowerOutJet, Pi.single_apply, -mul_eq_mul_left_iff]; ring
  all_goals intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]

private lemma det_middle_singleton1 (G : Fin 6 → K) :
    (upperJetMatrix G 1 ![1, 4, 7, 8, 5, 6, 2]).det = G 1 * (G 4) ^ 2 := by
  rw [det_block_upper7]
  · simp [upperJetMatrix, upperJetMap, lowerOutJet, Pi.single_apply, -mul_eq_mul_left_iff]; ring
  all_goals intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]

private lemma det_middle_singleton2 (G : Fin 6 → K) :
    (upperJetMatrix G 1 ![1, 4, 7, 8, 5, 6, 3]).det = G 2 * (G 4) ^ 2 := by
  rw [det_block_upper7]
  · simp [upperJetMatrix, upperJetMap, lowerOutJet, Pi.single_apply, -mul_eq_mul_left_iff]; ring
  all_goals intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]

/-- Normalized dominance certificate: any `G` with unit block sums admits a submersive upper map. -/
theorem dominanceCert : D1DirectDominanceCert K := by
  intro G hs he
  have hs' : G 0 + G 1 + G 2 ≠ 0 := by rw [hs]; exact one_ne_zero
  have he' : G 3 + G 4 + G 5 ≠ 0 := by rw [he]; exact one_ne_zero
  by_cases h3 : G 3 = 0
  · by_cases h5 : G 5 = 0
    · have h4 : G 4 ≠ 0 := by simpa [h3, h5] using he'
      by_cases h0 : G 0 = 0
      · by_cases h1 : G 1 = 0
        · have h2 : G 2 ≠ 0 := by simpa [h0, h1] using hs'
          refine ⟨1, ⟨![1, 4, 7, 8, 5, 6, 3], by decide⟩, ?_⟩
          dsimp only [Function.Embedding.coeFn_mk]
          rw [det_middle_singleton2]; exact mul_ne_zero h2 (pow_ne_zero 2 h4)
        · refine ⟨1, ⟨![1, 4, 7, 8, 5, 6, 2], by decide⟩, ?_⟩
          dsimp only [Function.Embedding.coeFn_mk]
          rw [det_middle_singleton1]; exact mul_ne_zero h1 (pow_ne_zero 2 h4)
      · refine ⟨2, ⟨![2, 5, 7, 9, 0, 6, 8], by decide⟩, ?_⟩
        dsimp only [Function.Embedding.coeFn_mk]
        rw [det_middle_singleton0]; exact mul_ne_zero h0 (pow_ne_zero 2 h4)
    · refine ⟨0, ⟨![0, 4, 5, 6, 7, 8, 9], by decide⟩, ?_⟩
      dsimp only [Function.Embedding.coeFn_mk]
      rw [det_pair_right]; exact pow_ne_zero 3 h5
  · refine ⟨3, ⟨![3, 6, 8, 9, 4, 5, 7], by decide⟩, ?_⟩
    dsimp only [Function.Embedding.coeFn_mk]
    rw [det_pair_left]; exact pow_ne_zero 3 h3

/-! ## Section 3: Seven-Point First-Jet Coverage Helpers -/

private def RankOneRows {m n : ℕ} (M : Fin m → Fin n → K) : Prop :=
  ∀ r s i j, M r i * M s j - M r j * M s i = 0

private def upperPivotRows (G : Fin 6 → K) (α : Fin 7 → K) : Fin 4 → Fin 10 → K :=
  fun u j => ∑ i : Fin 7, α i * upperJetMap G u (Pi.single j 1) i

private def singletonRows (a b c A B C : K) : Fin 4 → Fin 4 → K :=
  ![![1 + a * (A + B + C), b * (A + B), c * A + b * C, c * (B + C)],
    ![a * (A + B), 1 + b * (A + B) + a * C, c * A + b * C, c * (B + C)],
    ![a * (A + B), b * A + a * C, 1 + c * A + b * (B + C), c * (B + C)],
    ![a * (A + B), b * A + a * C, b * (B + C), 1 + c * (A + B + C)]]

private lemma diff_diff_cross {m n : ℕ} {M : Fin m → Fin n → K}
    (h : RankOneRows M) (r s u v : Fin m) (i j : Fin n) :
    (M r i - M s i) * (M u j - M v j) - (M r j - M s j) * (M u i - M v i) = 0 := by
  linear_combination h r u i j - h r v i j - h s u i j + h s v i j

private lemma row_diff_cross {m n : ℕ} {M : Fin m → Fin n → K}
    (h : RankOneRows M) (r s u : Fin m) (i j : Fin n) :
    M r i * (M s j - M u j) - M r j * (M s i - M u i) = 0 := by
  linear_combination h r s i j - h r u i j

private lemma normalized_tail_products {a b c A B C : K}
    (hg : a + b + c = 1) (hα : A + B + C = -1)
    (h : RankOneRows (singletonRows a b c A B C)) :
    1 + a * C = 0 ∧ 1 + b * B = 0 ∧ 1 + c * A = 0 := by
  have huv : (1 + a * C) * (1 + b * B) = 0 := by
    have hh := diff_diff_cross h 0 1 1 2 0 1; norm_num [singletonRows, -mul_eq_zero] at hh; linear_combination hh
  have huw : (1 + a * C) * (1 + c * A) = 0 := by
    have hh := diff_diff_cross h 0 1 2 3 0 2; norm_num [singletonRows, -mul_eq_zero] at hh; linear_combination hh
  have hvw : (1 + b * B) * (1 + c * A) = 0 := by
    have hh := diff_diff_cross h 1 2 2 3 1 2; norm_num [singletonRows, -mul_eq_zero] at hh; linear_combination hh
  have hur : b * (B + C) * (1 + a * C) = 0 := by
    have hh := row_diff_cross h 3 0 1 2 0; norm_num [singletonRows, -mul_eq_zero] at hh; linear_combination hh
  have hvl : (1 + a * (A + B + C)) * (1 + b * B) = 0 := by
    have hh := row_diff_cross h 0 1 2 0 1; norm_num [singletonRows, -mul_eq_zero] at hh; linear_combination hh
  have hvr : (1 + c * (A + B + C)) * (1 + b * B) = 0 := by
    have hh := row_diff_cross h 3 1 2 3 1; norm_num [singletonRows, -mul_eq_zero] at hh; linear_combination hh
  have hwl : b * (A + B) * (1 + c * A) = 0 := by
    have hh := row_diff_cross h 0 2 3 1 2; norm_num [singletonRows, -mul_eq_zero] at hh; linear_combination hh
  refine ⟨?_, ?_, ?_⟩
  · by_contra hu
    have hv := (mul_eq_zero.mp huv).resolve_left hu
    have hw := (mul_eq_zero.mp huw).resolve_left hu
    have hb : b ≠ 0 := by intro hb; simp [hb] at hv
    have hBC : B + C = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hur).resolve_right hu)).resolve_left hb
    have hA : A = -1 := by linear_combination hα - hBC
    have hc : c = 1 := by rw [hA] at hw; linear_combination -hw
    have ha : a = -b := by linear_combination hg - hc
    have hC : C = -B := by linear_combination hBC
    exact hu (by rw [ha, hC]; linear_combination hv)
  · by_contra hv
    have hu := (mul_eq_zero.mp huv).resolve_right hv
    have hw := (mul_eq_zero.mp hvw).resolve_left hv
    have hl := (mul_eq_zero.mp hvl).resolve_right hv
    have hr := (mul_eq_zero.mp hvr).resolve_right hv
    rw [hα] at hl hr
    have ha : a = 1 := by linear_combination -hl
    have hc : c = 1 := by linear_combination -hr
    have hb : b = -1 := by linear_combination hg - ha - hc
    have hC : C = -1 := by rw [ha] at hu; linear_combination hu
    have hA : A = -1 := by rw [hc] at hw; linear_combination hw
    have hB : B = 1 := by linear_combination hα - hA - hC
    exact hv (by rw [hb, hB]; norm_num)
  · by_contra hw
    have hu := (mul_eq_zero.mp huw).resolve_right hw
    have hv := (mul_eq_zero.mp hvw).resolve_right hw
    have hb : b ≠ 0 := by intro hb; simp [hb] at hv
    have hAB : A + B = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hwl).resolve_right hw)).resolve_left hb
    have hC : C = -1 := by linear_combination hα - hAB
    have ha : a = 1 := by rw [hC] at hu; linear_combination -hu
    have hc : c = -b := by linear_combination hg - ha
    have hA : A = -B := by linear_combination hAB
    exact hw (by rw [hc, hA]; linear_combination hv)

private lemma singletonRows_eq_upperPivotRows (G : Fin 6 → K) (α : Fin 7 → K) (hα₀ : α 0 = 1) :
    singletonRows (G 0) (G 1) (G 2) (α 4) (α 5) (α 6) =
      fun u j : Fin 4 => upperPivotRows G α u (Fin.castLE (by decide) j) := by
  funext u j
  fin_cases u <;> fin_cases j <;>
    norm_num [singletonRows, upperPivotRows, upperJetMap, lowerOutJet, Pi.single_apply,
      Fin.sum_univ_succ, hα₀] <;> ring

private lemma rankOneRows_scale_alpha (G : Fin 6 → K) (α : Fin 7 → K) (t : K)
    (hr : RankOneRows (upperPivotRows G α)) :
    RankOneRows (upperPivotRows G (fun i => t * α i)) := by
  have h : ∀ u j, upperPivotRows G (fun i => t * α i) u j = t * upperPivotRows G α u j := fun u j => by
    simp only [upperPivotRows, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  intro u k i j; simp only [h]; linear_combination t ^ 2 * hr u k i j

private lemma rankOneRows_rev (G : Fin 6 → K) (α : Fin 7 → K)
    (hr : RankOneRows (upperPivotRows G α)) :
    RankOneRows (upperPivotRows (rev6 G) (rev7 α)) := by
  have h : ∀ u j, upperPivotRows (rev6 G) (rev7 α) u j =
      upperPivotRows G α (rev4 u) (rev10Idx j) := by
    intro u j
    have hpi : Pi.single j (1 : K) = rev10 (Pi.single (rev10Idx j) 1) := by
      funext k
      simp only [rev10, Pi.single_apply]
      by_cases hk : k = j
      · subst hk; simp
      · have hne : rev10Idx k ≠ rev10Idx j := fun heq => hk (by
          have := congrArg rev10Idx heq; simpa [rev10Idx_invol] using this)
        simp [hk, hne]
    simp only [upperPivotRows]; rw [hpi, upperJetMap_rev, sum_rev7]
  intro u k i j; simp only [h]; exact hr (rev4 u) (rev4 k) (rev10Idx i) (rev10Idx j)

/-! ## Section 4: Pivot-Cancellation, Polarization & Bilinear Expansion Helpers -/

private def linEval (L : Fin 7 → K) (w : Fin 7 → K) : K := ∑ i : Fin 7, L i * w i
private def quadEval (Q : Fin 7 → Fin 7 → K) (w : Fin 7 → K) : K :=
  ∑ i : Fin 7, ∑ j : Fin 7, w i * w j * Q i j
private def bilinEval (Q : Fin 7 → Fin 7 → K) (w₁ w₂ : Fin 7 → K) : K :=
  ∑ i : Fin 7, ∑ j : Fin 7, w₁ i * w₂ j * Q i j

/-- Canonicalized 21-term symmetric zero-diagonal bilinear form. -/
private def bilinSymm (Q : Fin 7 → Fin 7 → K) (w₁ w₂ : Fin 7 → K) : K :=
  (w₁ 0 * w₂ 1 + w₁ 1 * w₂ 0) * Q 0 1 + (w₁ 0 * w₂ 2 + w₁ 2 * w₂ 0) * Q 0 2 +
  (w₁ 0 * w₂ 3 + w₁ 3 * w₂ 0) * Q 0 3 + (w₁ 0 * w₂ 4 + w₁ 4 * w₂ 0) * Q 0 4 +
  (w₁ 0 * w₂ 5 + w₁ 5 * w₂ 0) * Q 0 5 + (w₁ 0 * w₂ 6 + w₁ 6 * w₂ 0) * Q 0 6 +
  (w₁ 1 * w₂ 2 + w₁ 2 * w₂ 1) * Q 1 2 + (w₁ 1 * w₂ 3 + w₁ 3 * w₂ 1) * Q 1 3 +
  (w₁ 1 * w₂ 4 + w₁ 4 * w₂ 1) * Q 1 4 + (w₁ 1 * w₂ 5 + w₁ 5 * w₂ 1) * Q 1 5 +
  (w₁ 1 * w₂ 6 + w₁ 6 * w₂ 1) * Q 1 6 + (w₁ 2 * w₂ 3 + w₁ 3 * w₂ 2) * Q 2 3 +
  (w₁ 2 * w₂ 4 + w₁ 4 * w₂ 2) * Q 2 4 + (w₁ 2 * w₂ 5 + w₁ 5 * w₂ 2) * Q 2 5 +
  (w₁ 2 * w₂ 6 + w₁ 6 * w₂ 2) * Q 2 6 + (w₁ 3 * w₂ 4 + w₁ 4 * w₂ 3) * Q 3 4 +
  (w₁ 3 * w₂ 5 + w₁ 5 * w₂ 3) * Q 3 5 + (w₁ 3 * w₂ 6 + w₁ 6 * w₂ 3) * Q 3 6 +
  (w₁ 4 * w₂ 5 + w₁ 5 * w₂ 4) * Q 4 5 + (w₁ 4 * w₂ 6 + w₁ 6 * w₂ 4) * Q 4 6 +
  (w₁ 5 * w₂ 6 + w₁ 6 * w₂ 5) * Q 5 6

private lemma upperJetMap_neg (G : Fin 6 → K) (u : Fin 4) (v : Fin 10 → K) :
    upperJetMap G u (-v) = -upperJetMap G u v := by simpa using upperJetMap_smul G u (-1 : K) v

private lemma upperJetMap_sub (G : Fin 6 → K) (u : Fin 4) (v w : Fin 10 → K) :
    upperJetMap G u (v - w) = upperJetMap G u v - upperJetMap G u w := by
  rw [sub_eq_add_neg, upperJetMap_add, upperJetMap_neg, ← sub_eq_add_neg]

private lemma linEval_add (L : Fin 7 → K) (w₁ w₂ : Fin 7 → K) :
    linEval L (w₁ + w₂) = linEval L w₁ + linEval L w₂ := by
  simp only [linEval, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma linEval_sub (L : Fin 7 → K) (w₁ w₂ : Fin 7 → K) :
    linEval L (w₁ - w₂) = linEval L w₁ - linEval L w₂ := by
  simp only [linEval, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma quadEval_parallelogram (Q : Fin 7 → Fin 7 → K) (w₁ w₂ : Fin 7 → K) :
    quadEval Q (w₁ + w₂) + quadEval Q (w₁ - w₂) = 2 * quadEval Q w₁ + 2 * quadEval Q w₂ := by
  simp only [quadEval, Pi.add_apply, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma quadEval_polarize (Q : Fin 7 → Fin 7 → K) (hsymm : ∀ i j, Q i j = Q j i)
    (w₁ w₂ : Fin 7 → K) :
    quadEval Q (w₁ + w₂) - quadEval Q w₁ - quadEval Q w₂ = 2 * bilinEval Q w₁ w₂ := by
  have hcross : ∑ i : Fin 7, ∑ j : Fin 7, w₂ i * w₁ j * Q i j = bilinEval Q w₁ w₂ := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsymm j i]; ring
  have hexp : quadEval Q (w₁ + w₂) - quadEval Q w₁ - quadEval Q w₂ =
      bilinEval Q w₁ w₂ + ∑ i : Fin 7, ∑ j : Fin 7, w₂ i * w₁ j * Q i j := by
    simp only [quadEval, bilinEval, Pi.add_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hexp, hcross]; ring

private lemma bilinEval_eq_bilinSymm (Q : Fin 7 → Fin 7 → K)
    (hdiag : ∀ i, Q i i = 0) (hsymm : ∀ i j, Q i j = Q j i) (w₁ w₂ : Fin 7 → K) :
    bilinEval Q w₁ w₂ = bilinSymm Q w₁ w₂ := by
  norm_num [bilinEval, bilinSymm, Fin.sum_univ_succ]
  simp only [hdiag,
    hsymm 1 0, hsymm 2 0, hsymm 3 0, hsymm 4 0, hsymm 5 0, hsymm 6 0,
    hsymm 2 1, hsymm 3 1, hsymm 4 1, hsymm 5 1, hsymm 6 1,
    hsymm 3 2, hsymm 4 2, hsymm 5 2, hsymm 6 2,
    hsymm 4 3, hsymm 5 3, hsymm 6 3,
    hsymm 5 4, hsymm 6 4, hsymm 6 5]
  ring

private lemma additive_eq_zero_of_mul_eq_zero (F P : (Fin 10 → K) → K)
    (hF : ∀ v w, F (v + w) = F v + F w) (hP : ∀ v w, P (v + w) = P v + P w)
    {v₀ : Fin 10 → K} (hv₀ : P v₀ ≠ 0) (hmul : ∀ v, F v * P v = 0) :
    ∀ v, F v = 0 := by
  have h0 : F v₀ = 0 := (mul_eq_zero.mp (hmul v₀)).resolve_right hv₀
  intro v
  by_cases hp : P v = 0
  · have hp' : P (v + v₀) ≠ 0 := by rw [hP, hp, zero_add]; exact hv₀
    have h1 : F (v + v₀) = 0 := (mul_eq_zero.mp (hmul (v + v₀))).resolve_right hp'
    rw [hF, h0, add_zero] at h1; exact h1
  · exact (mul_eq_zero.mp (hmul v)).resolve_right hp

private lemma lin_eq_zero_of_cross (G : Fin 6 → K) (α L : Fin 7 → K) (u u₀ : Fin 4)
    {v₀ : Fin 10 → K} (hv₀ : linEval α (upperJetMap G u₀ v₀) ≠ 0)
    (hmul : ∀ v, linEval L (upperJetMap G u v) * linEval α (upperJetMap G u₀ v) = 0) :
    ∀ a : Fin 10, linEval L (upperJetMap G u (Pi.single a 1)) = 0 := fun a =>
  additive_eq_zero_of_mul_eq_zero
    (fun v => linEval L (upperJetMap G u v)) (fun v => linEval α (upperJetMap G u₀ v))
    (fun v w => by rw [upperJetMap_add, linEval_add])
    (fun v w => by rw [upperJetMap_add, linEval_add]) hv₀ hmul (Pi.single a 1)

private lemma lin_diff_of_cross (G : Fin 6 → K) (α L : Fin 7 → K) (u k u₀ : Fin 4)
    {v₀ : Fin 10 → K} (hv₀ : linEval α (upperJetMap G u₀ v₀) ≠ 0)
    (hmul : ∀ v, (linEval L (upperJetMap G u v) - linEval L (upperJetMap G k v)) *
      linEval α (upperJetMap G u₀ v) = 0) :
    ∀ a : Fin 10, linEval L (upperJetMap G u (Pi.single a 1)) -
      linEval L (upperJetMap G k (Pi.single a 1)) = 0 := fun a =>
  additive_eq_zero_of_mul_eq_zero
    (fun v => linEval L (upperJetMap G u v) - linEval L (upperJetMap G k v))
    (fun v => linEval α (upperJetMap G u₀ v))
    (fun v w => by rw [upperJetMap_add, upperJetMap_add, linEval_add, linEval_add]; ring)
    (fun v w => by rw [upperJetMap_add, linEval_add]) hv₀ hmul (Pi.single a 1)

private lemma quad_all_zero (Q : Fin 7 → Fin 7 → K)
    (hdiag : ∀ i, Q i i = 0) (hsymm : ∀ i j, Q i j = Q j i)
    (h01 : Q 0 1 = 0) (h02 : Q 0 2 = 0) (h03 : Q 0 3 = 0) (h04 : Q 0 4 = 0) (h05 : Q 0 5 = 0) (h06 : Q 0 6 = 0)
    (h12 : Q 1 2 = 0) (h13 : Q 1 3 = 0) (h14 : Q 1 4 = 0) (h15 : Q 1 5 = 0) (h16 : Q 1 6 = 0)
    (h23 : Q 2 3 = 0) (h24 : Q 2 4 = 0) (h25 : Q 2 5 = 0) (h26 : Q 2 6 = 0)
    (h34 : Q 3 4 = 0) (h35 : Q 3 5 = 0) (h36 : Q 3 6 = 0)
    (h45 : Q 4 5 = 0) (h46 : Q 4 6 = 0) (h56 : Q 5 6 = 0) :
    ∀ i j : Fin 7, Q i j = 0 := by
  intro i j; fin_cases i <;> fin_cases j <;> first | exact hdiag _ | assumption | rwa [hsymm]

/-! ### Exact pivot pullback identities for `P0`, `Row A`, and `Row C` -/

private lemma pivot_P0 (v : Fin 10 → K) :
    linEval (![1, 0, 1, 0, -1, 1, -1] : Fin 7 → K) (upperJetMap ![1, -1, 1, 0, 1, 0] 0 v) = 0 ∧
    linEval (![1, 0, 1, 0, -1, 1, -1] : Fin 7 → K) (upperJetMap ![1, -1, 1, 0, 1, 0] 3 v) = 0 ∧
    linEval (![1, 0, 1, 0, -1, 1, -1] : Fin 7 → K) (upperJetMap ![1, -1, 1, 0, 1, 0] 1 v) =
      linEval (![1, 0, 1, 0, -1, 1, -1] : Fin 7 → K) (upperJetMap ![1, -1, 1, 0, 1, 0] 2 v) := by
  refine ⟨?_, ?_, ?_⟩ <;> (simp [linEval, upperJetMap, lowerOutJet, Fin.sum_univ_succ]; ring)

private lemma pivot_P0_ne :
    linEval (![1, 0, 1, 0, -1, 1, -1] : Fin 7 → K)
      (upperJetMap ![1, -1, 1, 0, 1, 0] 1 (Pi.single 5 1)) ≠ 0 := by
  norm_num [linEval, upperJetMap, lowerOutJet, Pi.single_apply, Fin.sum_univ_succ]

private lemma pivot_RowA {t : K} (ht : t ^ 2 = -1) (u : Fin 4) (v : Fin 10 → K) :
    linEval (![1, -t, 1, t, t, -1, -t] : Fin 7 → K) (upperJetMap ![-t, 1, t, -t, 1, t] u v) =
      linEval (![1, -t, 1, t, t, -1, -t] : Fin 7 → K) (upperJetMap ![-t, 1, t, -t, 1, t] 0 v) := by
  fin_cases u <;> (simp [linEval, upperJetMap, lowerOutJet, Fin.sum_univ_succ]; try (ring_nf; try simp [ht]; ring))

private lemma pivot_RowA_ne {t : K} (ht : t ^ 2 = -1) :
    linEval (![1, -t, 1, t, t, -1, -t] : Fin 7 → K)
      (upperJetMap ![-t, 1, t, -t, 1, t] 0 (Pi.single 4 1)) ≠ 0 := by
  have hval : linEval (![1, -t, 1, t, t, -1, -t] : Fin 7 → K)
      (upperJetMap ![-t, 1, t, -t, 1, t] 0 (Pi.single 4 1)) = 1 := by
    simp [linEval, upperJetMap, lowerOutJet, Fin.sum_univ_succ]; linear_combination -ht
  rw [hval]; exact one_ne_zero

private lemma pivot_RowC {t : K} (ht : t ^ 2 = -1) (u : Fin 4) (v : Fin 10 → K) :
    linEval (![1, 1, t, -t, -t, t, -1] : Fin 7 → K) (upperJetMap ![1, t, -t, t, -t, 1] u v) =
      linEval (![1, 1, t, -t, -t, t, -1] : Fin 7 → K) (upperJetMap ![1, t, -t, t, -t, 1] 0 v) := by
  fin_cases u <;> (simp [linEval, upperJetMap, lowerOutJet, Fin.sum_univ_succ]; try (ring_nf; try simp [ht]; ring))

private lemma pivot_RowC_ne :
    linEval (![1, 1, t, -t, -t, t, -1] : Fin 7 → K)
      (upperJetMap ![1, t, -t, t, -t, 1] 0 (Pi.single 4 1)) ≠ 0 := by
  have hval : linEval (![1, 1, t, -t, -t, t, -1] : Fin 7 → K)
      (upperJetMap ![1, t, -t, t, -t, 1] 0 (Pi.single 4 1)) = 1 := by
    simp [linEval, upperJetMap, lowerOutJet, Fin.sum_univ_succ]
  rw [hval]; exact one_ne_zero

end FieldOnly

section CharZeroParts

variable {K : Type*} [Field K] [CharZero K]

/-! ## Section 5: Seven-Point First-Jet Coverage Certificate -/

/-- Direct elimination for the `G 0 = 1` branch of normalized coverage. -/
private lemma coverage_first (G : Fin 6 → K) (α : Fin 7 → K)
    (hs : G 0 + G 1 + G 2 = 1) (he : G 3 + G 4 + G 5 = 1)
    (ha : α 0 = 1) (hb : α 1 + α 2 + α 3 = 1)
    (h0 : 1 + G 0 * α 6 = 0) (h1 : 1 + G 1 * α 5 = 0) (h2 : 1 + G 2 * α 4 = 0)
    (hfirst : G 0 = 1) (hr : RankOneRows (upperPivotRows G α)) :
    D1DirectSevenPointRow G α := by
  set t := G 1; set v1 := G 3; set v2 := G 4; set p1 := α 1; set p2 := α 2
  have ht : t ≠ 0 := by intro h; simp [t, h] at h1
  have hg2 : G 2 = -t := by linear_combination hs - hfirst
  have hG : G = ![1, t, -t, v1, v2, -v1 - v2 + 1] := by
    funext i; fin_cases i <;> dsimp <;> first | exact hfirst | rfl | exact hg2 | linear_combination he
  have hA : (fun i => t * α i) = ![t, p1 * t, p2 * t, -p1 * t - p2 * t + t, 1, -1, -t] := by
    funext i; fin_cases i <;> dsimp
    · rw [ha]; ring
    · ring
    · ring
    · linear_combination t * hb
    · rw [hg2] at h2; linear_combination -h2
    · linear_combination h1
    · rw [hfirst] at h0; linear_combination t * h0
  have hr' := rankOneRows_scale_alpha G α t hr
  rw [hG, hA] at hr'
  by_cases ht1 : t + 1 = 0
  · -- Real row (`t = -1`)
    have ht_eq : t = -1 := by linear_combination ht1
    rw [ht_eq] at hr'
    have m13_46 : p1 ^ 2 + v1 * v2 = 0 := by have hh := hr' 1 3 4 6; norm_num [upperPivotRows, upperJetMap, lowerOutJet, Pi.single_apply, Fin.sum_univ_succ, -mul_eq_zero] at hh; linear_combination hh
    have m01_45 : p1 * (p2 - v1) = 0 := by have hh := hr' 0 1 4 5; norm_num [upperPivotRows, upperJetMap, lowerOutJet, Pi.single_apply, Fin.sum_univ_succ, -mul_eq_zero] at hh; linear_combination -hh
    have m01_46 : p1 * (p1 + p2 + v2 - 1) = 0 := by have hh := hr' 0 1 4 6; norm_num [upperPivotRows, upperJetMap, lowerOutJet, Pi.single_apply, Fin.sum_univ_succ, -mul_eq_zero] at hh; linear_combination hh
    have m12_46 : v2 * (p1 + v1) = 0 := by have hh := hr' 1 2 4 6; norm_num [upperPivotRows, upperJetMap, lowerOutJet, Pi.single_apply, Fin.sum_univ_succ, -mul_eq_zero] at hh; linear_combination hh
    have m23_45 : v1 * (p1 - v2) = 0 := by have hh := hr' 2 3 4 5; norm_num [upperPivotRows, upperJetMap, lowerOutJet, Pi.single_apply, Fin.sum_univ_succ, -mul_eq_zero] at hh; linear_combination hh
    have m03_57 : v1 * (p2 - 1) = 0 := by have hh := hr' 0 3 5 7; norm_num [upperPivotRows, upperJetMap, lowerOutJet, Pi.single_apply, Fin.sum_univ_succ, -mul_eq_zero] at hh; linear_combination -hh
    have hp1 : p1 = 0 := by
      by_contra hp1_ne
      have hp2_eq : p2 = v1 := sub_eq_zero.mp ((mul_eq_zero.mp m01_45).resolve_left hp1_ne)
      have hsum : p1 + p2 + v2 - 1 = 0 := (mul_eq_zero.mp m01_46).resolve_left hp1_ne
      have hv12_ne : v1 * v2 ≠ 0 := by intro hz; rw [hz, add_zero] at m13_46; exact hp1_ne (eq_zero_of_pow_eq_zero m13_46)
      have hv1_ne : v1 ≠ 0 := left_ne_zero_of_mul hv12_ne
      have hv2_ne : v2 ≠ 0 := right_ne_zero_of_mul hv12_ne
      have hv1_eq : v1 = -p1 := by linear_combination (mul_eq_zero.mp m12_46).resolve_left hv2_ne
      have hv2_eq : v2 = p1 := by linear_combination -((mul_eq_zero.mp m23_45).resolve_left hv1_ne)
      have hp1_one : p1 = 1 := by linear_combination hsum - hp2_eq - hv1_eq - hv2_eq
      have hp2_one : p2 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp m03_57).resolve_left hv1_ne)
      have : (2 : K) = 0 := by linear_combination -hp2_one + hp2_eq + hv1_eq - hp1_one
      norm_num at this
    have hv1 : v1 = 0 := by
      by_contra hv1_ne
      have hv2_zero : v2 = 0 := (mul_eq_zero.mp (by simpa [hp1] using m13_46)).resolve_left hv1_ne
      have hp2_one : p2 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp m03_57).resolve_left hv1_ne)
      have m03_45 : v1 * (p1 + p2 - v1 - v2) = 0 := by have hh := hr' 0 3 4 5; norm_num [upperPivotRows, upperJetMap, lowerOutJet, Pi.single_apply, Fin.sum_univ_succ, -mul_eq_zero] at hh; linear_combination hh
      have hv1_one : v1 = 1 := by have := (mul_eq_zero.mp m03_45).resolve_left hv1_ne; linear_combination -this + hp1 + hp2_one - hv2_zero
      have m23_47 : v1 * (p2 + v1 + v2 - 1) = 0 := by have hh := hr' 2 3 4 7; norm_num [upperPivotRows, upperJetMap, lowerOutJet, Pi.single_apply, Fin.sum_univ_succ, -mul_eq_zero] at hh; linear_combination hh
      rw [hp2_one, hv1_one, hv2_zero] at m23_47; norm_num at m23_47
    have m01_56 : v2 * (v2 - 1) = 0 := by have hh := hr' 0 1 5 6; norm_num [upperPivotRows, upperJetMap, lowerOutJet, Pi.single_apply, Fin.sum_univ_succ, hp1, hv1, -mul_eq_zero] at hh; linear_combination -hh
    have m02_78 : (p2 - 1) * (v2 - 1) = 0 := by have hh := hr' 0 2 7 8; norm_num [upperPivotRows, upperJetMap, lowerOutJet, Pi.single_apply, Fin.sum_univ_succ, hp1, hv1, -mul_eq_zero] at hh; linear_combination hh
    have m01_58 : (v2 - p2) * (p2 + 2 * v2 - 2) - v2 * (v2 - 1) = 0 := by have hh := hr' 0 1 5 8; norm_num [upperPivotRows, upperJetMap, lowerOutJet, Pi.single_apply, Fin.sum_univ_succ, hp1, hv1, -mul_eq_zero] at hh; linear_combination hh
    have hv2_ne : v2 ≠ 0 := by
      intro hv2_z
      have hp2_one : p2 = 1 := by rw [hv2_z] at m02_78; linear_combination -m02_78
      rw [hv2_z, hp2_one] at m01_58; norm_num at m01_58
    have hv2 : v2 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp m01_56).resolve_left hv2_ne)
    have hp2 : p2 = 1 := by have hh := hr' 2 3 6 8; norm_num [upperPivotRows, upperJetMap, lowerOutJet, Pi.single_apply, Fin.sum_univ_succ, hp1, hv1, hv2, -mul_eq_zero] at hh; linear_combination hh
    left
    refine ⟨by rw [hG, ht_eq, hv1, hv2]; norm_num, ?_⟩
    rw [ht_eq] at hA; funext i; have hi := congrFun hA i
    fin_cases i <;> norm_num [hp1, hp2] at hi ⊢ <;> first | linear_combination hi | linear_combination -hi
  · -- Row C (`t^2 = -1`)
    have hfac : t * (t + 1) ≠ 0 := mul_ne_zero ht ht1
    have hv1 : v1 = p1 * t := by
      have hh := hr' 0 2 2 4; norm_num [upperPivotRows, upperJetMap, lowerOutJet, Pi.single_apply, Fin.sum_univ_succ, -mul_eq_zero] at hh
      exact (sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hh : t * (t + 1) * (p1 * t - v1) = 0)).resolve_left hfac)).symm
    have hv2 : v2 = -v1 := by
      have hh := hr' 1 3 2 5; norm_num [upperPivotRows, upperJetMap, lowerOutJet, Pi.single_apply, Fin.sum_univ_succ, -mul_eq_zero] at hh
      linear_combination (mul_eq_zero.mp (by linear_combination hh : t * (t + 1) * (v1 + v2) = 0)).resolve_left hfac
    have hp2 : p2 = v1 := by
      have hh := hr' 0 1 2 5; norm_num [upperPivotRows, upperJetMap, lowerOutJet, Pi.single_apply, Fin.sum_univ_succ, -mul_eq_zero] at hh
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hh : t * (t * (t + 1)) * (p2 - v1) = 0)).resolve_left (mul_ne_zero ht hfac))
    have hp1 : p1 = 1 := by
      have hh := hr' 0 1 2 6; norm_num [upperPivotRows, upperJetMap, lowerOutJet, Pi.single_apply, Fin.sum_univ_succ, -mul_eq_zero] at hh
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -hh - t ^ 2 * (t + 1) * (hp2 + hv2) : t * (t * (t + 1)) * (p1 - 1) = 0)).resolve_left (mul_ne_zero ht hfac))
    have ht2 : t ^ 2 = -1 := by
      have hh := hr' 2 3 2 7; norm_num [upperPivotRows, upperJetMap, lowerOutJet, Pi.single_apply, Fin.sum_univ_succ, -mul_eq_zero] at hh
      linear_combination (mul_eq_zero.mp (by linear_combination hh - t * (t + 1) * (t * hp2 + t * hv1 + t ^ 2 * hp1 - hv2) : t * (t + 1) * (t ^ 2 + 1) = 0)).resolve_left hfac
    have hv1' : v1 = t := by rw [hv1, hp1, one_mul]
    have hv2' : v2 = -t := by rw [hv2, hv1']
    have hp2' : p2 = t := by rw [hp2, hv1']
    right; right; right
    refine ⟨t, ht2, ?_, ?_⟩
    · rw [hG, hv1', hv2']; funext i; fin_cases i <;> simp
    · have heq : (fun i => t * α i) = fun i => t * (![1, 1, t, -t, -t, t, -1] : Fin 7 → K) i := by
        rw [hA]; funext i; fin_cases i <;> norm_num [hp1, hp2'] <;> ring_nf <;> simp [ht2]
      funext i; exact mul_left_cancel₀ ht (congrFun heq i)

/-- Direct elimination for the `G 1 = 1` branch of normalized coverage. -/
private lemma coverage_middle (G : Fin 6 → K) (α : Fin 7 → K)
    (hs : G 0 + G 1 + G 2 = 1) (he : G 3 + G 4 + G 5 = 1)
    (ha : α 0 = 1) (hb : α 1 + α 2 + α 3 = 1)
    (h0 : 1 + G 0 * α 6 = 0) (h1 : 1 + G 1 * α 5 = 0) (h2 : 1 + G 2 * α 4 = 0)
    (hmid : G 1 = 1) (hr : RankOneRows (upperPivotRows G α)) :
    D1DirectSevenPointRow G α := by
  set t := G 2; set v1 := G 3; set v2 := G 4; set p1 := α 1; set p2 := α 2
  have ht : t ≠ 0 := by intro h; simp [t, h] at h2
  have hg0 : G 0 = -t := by linear_combination hs - hmid
  have hG : G = ![-t, 1, t, v1, v2, -v1 - v2 + 1] := by
    funext i; fin_cases i <;> dsimp <;> first | exact hg0 | exact hmid | rfl | linear_combination he
  have hA : (fun i => t * α i) = ![t, p1 * t, p2 * t, -p1 * t - p2 * t + t, -1, -t, 1] := by
    funext i; fin_cases i <;> dsimp
    · rw [ha]; ring
    · ring
    · ring
    · linear_combination t * hb
    · linear_combination h2
    · rw [hmid] at h1; linear_combination t * h1
    · rw [hg0] at h0; linear_combination -h0
  have hr' := rankOneRows_scale_alpha G α t hr
  rw [hG, hA] at hr'
  have h54 : (t + 1) * (v2 - 1) = 0 := by have hh := hr' 0 3 1 7; norm_num [upperPivotRows, upperJetMap, lowerOutJet, Pi.single_apply, Fin.sum_univ_succ, -mul_eq_zero] at hh; linear_combination hh
  have h58 : (t - 1) * (v2 - 1) = 0 := by have hh := hr' 0 3 2 7; norm_num [upperPivotRows, upperJetMap, lowerOutJet, Pi.single_apply, Fin.sum_univ_succ, -mul_eq_zero] at hh; linear_combination hh
  have hv2 : v2 = 1 := by linear_combination (h54 - h58) / 2
  have h94 : (t + 1) * (1 - p1 * t) = 0 := by have hh := hr' 1 3 1 6; norm_num [upperPivotRows, upperJetMap, lowerOutJet, Pi.single_apply, Fin.sum_univ_succ, hv2, -mul_eq_zero] at hh; linear_combination hh
  have h115 : (t - 1) * (1 - p1 * t) = 0 := by have hh := hr' 2 3 2 5; norm_num [upperPivotRows, upperJetMap, lowerOutJet, Pi.single_apply, Fin.sum_univ_succ, hv2, -mul_eq_zero] at hh; linear_combination -hh
  have hp1t : p1 * t = 1 := by linear_combination -(h94 - h115) / 2
  have h26 : (t + 1) * (v1 - p1) = 0 := by have hh := hr' 0 2 1 4; norm_num [upperPivotRows, upperJetMap, lowerOutJet, Pi.single_apply, Fin.sum_univ_succ, -mul_eq_zero] at hh; exact (mul_eq_zero.mp (by linear_combination -hh : t * ((t + 1) * (v1 - p1)) = 0)).resolve_left ht
  have h74 : (t - 1) * (v1 - p1) = 0 := by have hh := hr' 1 2 2 5; norm_num [upperPivotRows, upperJetMap, lowerOutJet, Pi.single_apply, Fin.sum_univ_succ, -mul_eq_zero] at hh; exact (mul_eq_zero.mp (by linear_combination hh : t * ((t - 1) * (v1 - p1)) = 0)).resolve_left ht
  have hv1p1 : v1 = p1 := by linear_combination (h26 - h74) / 2
  have h29 : (t + 1) * (1 - p2) = 0 := by have hh := hr' 0 2 1 9; norm_num [upperPivotRows, upperJetMap, lowerOutJet, Pi.single_apply, Fin.sum_univ_succ, hv2, hv1p1, -mul_eq_zero] at hh; exact (mul_eq_zero.mp (by linear_combination -hh : t * ((t + 1) * (1 - p2)) = 0)).resolve_left ht
  have h75 : (t - 1) * (1 - p2) = 0 := by have hh := hr' 1 2 2 8; norm_num [upperPivotRows, upperJetMap, lowerOutJet, Pi.single_apply, Fin.sum_univ_succ, hv2, hv1p1, -mul_eq_zero] at hh; exact (mul_eq_zero.mp (by linear_combination hh : t * ((t - 1) * (1 - p2)) = 0)).resolve_left ht
  have hp2 : p2 = 1 := by linear_combination -(h29 - h75) / 2
  have h95 : (t + 1) * (p1 + t) = 0 := by have hh := hr' 1 3 1 7; norm_num [upperPivotRows, upperJetMap, lowerOutJet, Pi.single_apply, Fin.sum_univ_succ, hv2, hv1p1, hp2, -mul_eq_zero] at hh; linear_combination hh
  have h116 : (t - 1) * (p1 + t) = 0 := by have hh := hr' 2 3 2 8; norm_num [upperPivotRows, upperJetMap, lowerOutJet, Pi.single_apply, Fin.sum_univ_succ, hv2, hv1p1, hp2, -mul_eq_zero] at hh; linear_combination -hh
  have hp1 : p1 = -t := by linear_combination (h95 - h116) / 2
  have hv1 : v1 = -t := hv1p1.trans hp1
  have ht2 : t ^ 2 = -1 := by linear_combination t * hp1 - hp1t
  right; left
  refine ⟨t, ht2, ?_, ?_⟩
  · rw [hG, hv1, hv2]; funext i; fin_cases i <;> simp
  · have heq : (fun i => t * α i) = fun i => t * (![1, -t, 1, t, t, -1, -t] : Fin 7 → K) i := by
      rw [hA]; funext i; fin_cases i <;> norm_num [hp1, hp2] <;> ring_nf <;> simp [ht2]
    funext i; exact mul_left_cancel₀ ht (congrFun heq i)

/-- Seven-point first-jet coverage certificate. -/
theorem coverageCert : D1DirectCoverageCert K := by
  intro G α hs he ha hb hc hmin
  have hr : RankOneRows (upperPivotRows G α) :=
    fun u k i j => sub_eq_zero.mpr (hmin u k (Pi.single i 1) (Pi.single j 1))
  have hsingle : RankOneRows (singletonRows (G 0) (G 1) (G 2) (α 4) (α 5) (α 6)) := by
    rw [singletonRows_eq_upperPivotRows G α ha]
    exact fun u k i j => hr u k (Fin.castLE (by decide) i) (Fin.castLE (by decide) j)
  obtain ⟨h0, h1, h2⟩ := normalized_tail_products hs hc hsingle
  have hp : (G 0 - 1) * (G 1 - 1) * (G 2 - 1) = 0 := by
    linear_combination G 0 * G 1 * G 2 * hc - G 0 * G 1 * h2 - G 0 * G 2 * h1 - G 1 * G 2 * h0 + hs
  rcases mul_eq_zero.mp hp with h01 | hlast
  · rcases mul_eq_zero.mp h01 with hfirst | hmid
    · exact coverage_first G α hs he ha hb h0 h1 h2 (sub_eq_zero.mp hfirst) hr
    · exact coverage_middle G α hs he ha hb h0 h1 h2 (sub_eq_zero.mp hmid) hr
  · have hrow_rev := coverage_first (rev6 G) (rev7 α)
      (by simp [rev6]; linear_combination hs) (by simp [rev6]; linear_combination he)
      (by simp [rev7, rev7Idx, ha]) (by simp [rev7, rev7Idx]; linear_combination hb)
      (by simp [rev6, rev7, rev7Idx]; exact h2) (by simp [rev6, rev7, rev7Idx]; exact h1)
      (by simp [rev6, rev7, rev7Idx]; exact h0) (by simp [rev6]; exact sub_eq_zero.mp hlast)
      (rankOneRows_rev G α hr)
    simpa [rev6_invol, rev7_invol] using sevenPointRow_rev hrow_rev

/-! ## Section 6: Quadratic Cancellation & Linear/Quadratic Kernel Certificates -/

private lemma quad_eq_zero_of_mul_eq_zero (D P : (Fin 10 → K) → K)
    (hD : ∀ v w, D (v + w) + D (v - w) = 2 * D v + 2 * D w)
    (hPadd : ∀ v w, P (v + w) = P v + P w) (hPsub : ∀ v w, P (v - w) = P v - P w)
    {v₀ : Fin 10 → K} (hv₀ : P v₀ ≠ 0) (hmul : ∀ v, D v * P v = 0) :
    ∀ v, D v = 0 := by
  have h0 : D v₀ = 0 := (mul_eq_zero.mp (hmul v₀)).resolve_right hv₀
  intro v
  by_cases hp : P v = 0
  · have hp1 : P (v + v₀) ≠ 0 := by rw [hPadd, hp, zero_add]; exact hv₀
    have hp2 : P (v - v₀) ≠ 0 := by rw [hPsub, hp, zero_sub]; exact neg_ne_zero.mpr hv₀
    have h1 : D (v + v₀) = 0 := (mul_eq_zero.mp (hmul (v + v₀))).resolve_right hp1
    have h2 : D (v - v₀) = 0 := (mul_eq_zero.mp (hmul (v - v₀))).resolve_right hp2
    have hpar := hD v v₀; rw [h1, h2, h0] at hpar; linear_combination -hpar / 2
  · exact (mul_eq_zero.mp (hmul v)).resolve_right hp

private lemma bilin_eq_zero_of_cross (G : Fin 6 → K) (α : Fin 7 → K) (Q : Fin 7 → Fin 7 → K)
    (hdiag : ∀ i, Q i i = 0) (hsymm : ∀ i j, Q i j = Q j i) (u u₀ : Fin 4)
    {v₀ : Fin 10 → K} (hv₀ : linEval α (upperJetMap G u₀ v₀) ≠ 0)
    (hmul : ∀ v, quadEval Q (upperJetMap G u v) * linEval α (upperJetMap G u₀ v) = 0) :
    ∀ a b : Fin 10, bilinSymm Q (upperJetMap G u (Pi.single a 1)) (upperJetMap G u (Pi.single b 1)) = 0 := by
  have hQ : ∀ v, quadEval Q (upperJetMap G u v) = 0 :=
    quad_eq_zero_of_mul_eq_zero
      (fun v => quadEval Q (upperJetMap G u v)) (fun v => linEval α (upperJetMap G u₀ v))
      (fun v w => by rw [upperJetMap_add, upperJetMap_sub, quadEval_parallelogram])
      (fun v w => by rw [upperJetMap_add, linEval_add])
      (fun v w => by rw [upperJetMap_sub, linEval_sub]) hv₀ hmul
  intro a b
  have hp := quadEval_polarize Q hsymm (upperJetMap G u (Pi.single a 1)) (upperJetMap G u (Pi.single b 1))
  rw [← upperJetMap_add, hQ, hQ, hQ, bilinEval_eq_bilinSymm Q hdiag hsymm] at hp
  linear_combination -hp / 2

private lemma bilin_diff_of_cross (G : Fin 6 → K) (α : Fin 7 → K) (Q : Fin 7 → Fin 7 → K)
    (hdiag : ∀ i, Q i i = 0) (hsymm : ∀ i j, Q i j = Q j i) (u k u₀ : Fin 4)
    {v₀ : Fin 10 → K} (hv₀ : linEval α (upperJetMap G u₀ v₀) ≠ 0)
    (hmul : ∀ v, (quadEval Q (upperJetMap G u v) - quadEval Q (upperJetMap G k v)) *
      linEval α (upperJetMap G u₀ v) = 0) :
    ∀ a b : Fin 10,
      bilinSymm Q (upperJetMap G u (Pi.single a 1)) (upperJetMap G u (Pi.single b 1)) -
        bilinSymm Q (upperJetMap G k (Pi.single a 1)) (upperJetMap G k (Pi.single b 1)) = 0 := by
  have hQ : ∀ v, quadEval Q (upperJetMap G u v) - quadEval Q (upperJetMap G k v) = 0 :=
    quad_eq_zero_of_mul_eq_zero
      (fun v => quadEval Q (upperJetMap G u v) - quadEval Q (upperJetMap G k v))
      (fun v => linEval α (upperJetMap G u₀ v))
      (fun v w => by
        rw [upperJetMap_add, upperJetMap_sub, upperJetMap_add, upperJetMap_sub]
        have h1 := quadEval_parallelogram Q (upperJetMap G u v) (upperJetMap G u w)
        have h2 := quadEval_parallelogram Q (upperJetMap G k v) (upperJetMap G k w)
        linear_combination h1 - h2)
      (fun v w => by rw [upperJetMap_add, linEval_add])
      (fun v w => by rw [upperJetMap_sub, linEval_sub]) hv₀ hmul
  intro a b
  have hp1 := quadEval_polarize Q hsymm (upperJetMap G u (Pi.single a 1)) (upperJetMap G u (Pi.single b 1))
  have hp2 := quadEval_polarize Q hsymm (upperJetMap G k (Pi.single a 1)) (upperJetMap G k (Pi.single b 1))
  rw [← upperJetMap_add, bilinEval_eq_bilinSymm Q hdiag hsymm] at hp1 hp2
  have h1 := hQ (Pi.single a 1 + Pi.single b 1)
  have h2 := hQ (Pi.single a 1)
  have h3 := hQ (Pi.single b 1)
  linear_combination (h1 - h2 - h3 - hp1 + hp2) / 2

/-! ### Linear kernel certificates -/

omit [CharZero K] in
private lemma linear_kernel_P0 (L : Fin 7 → K) (h0 : L 0 = 0)
    (hcross : ∀ (u k : Fin 4) (v : Fin 10 → K),
      linEval L (upperJetMap ![1, -1, 1, 0, 1, 0] u v) *
        linEval ![1, 0, 1, 0, -1, 1, -1] (upperJetMap ![1, -1, 1, 0, 1, 0] k v) =
      linEval L (upperJetMap ![1, -1, 1, 0, 1, 0] k v) *
        linEval ![1, 0, 1, 0, -1, 1, -1] (upperJetMap ![1, -1, 1, 0, 1, 0] u v)) :
    ∀ i : Fin 7, L i = 0 := by
  let G : Fin 6 → K := ![1, -1, 1, 0, 1, 0]
  let α : Fin 7 → K := ![1, 0, 1, 0, -1, 1, -1]
  have hV0 := lin_eq_zero_of_cross G α L 0 1 pivot_P0_ne fun v => by
    have h := hcross 0 1 v; rw [(pivot_P0 v).1, mul_zero] at h; exact h
  have hV3 := lin_eq_zero_of_cross G α L 3 1 pivot_P0_ne fun v => by
    have h := hcross 3 1 v; rw [(pivot_P0 v).2.1, mul_zero] at h; exact h
  have hV12 := lin_diff_of_cross G α L 1 2 1 pivot_P0_ne fun v => by
    have h := hcross 1 2 v; rw [← (pivot_P0 v).2.2] at h; linear_combination h
  have h5 : L 5 = 0 := by have h := hV12 1; simp [G, linEval, upperJetMap, lowerOutJet, Fin.sum_univ_succ, h0] at h; exact h
  have h4 : L 4 = 0 := by have h := hV3 0; simp [G, linEval, upperJetMap, lowerOutJet, Fin.sum_univ_succ, h0, h5] at h; exact h
  have h6 : L 6 = 0 := by have h := hV0 0; simp [G, linEval, upperJetMap, lowerOutJet, Fin.sum_univ_succ, h0, h4, h5] at h; exact h
  have h1 : L 1 = 0 := by have h := hV0 4; simp [G, linEval, upperJetMap, lowerOutJet, Fin.sum_univ_succ] at h; exact h
  have h2 : L 2 = 0 := by have h := hV0 5; simp [G, linEval, upperJetMap, lowerOutJet, Fin.sum_univ_succ, h4] at h; exact h
  have h3 : L 3 = 0 := by have h := hV0 6; simp [G, linEval, upperJetMap, lowerOutJet, Fin.sum_univ_succ, h5, h6] at h; exact h
  intro i; fin_cases i <;> assumption

private lemma linear_kernel_RowA {t : K} (ht : t ^ 2 = -1) (L : Fin 7 → K) (h0 : L 0 = 0)
    (hcross : ∀ (u k : Fin 4) (v : Fin 10 → K),
      linEval L (upperJetMap ![-t, 1, t, -t, 1, t] u v) *
        linEval ![1, -t, 1, t, t, -1, -t] (upperJetMap ![-t, 1, t, -t, 1, t] k v) =
      linEval L (upperJetMap ![-t, 1, t, -t, 1, t] k v) *
        linEval ![1, -t, 1, t, t, -1, -t] (upperJetMap ![-t, 1, t, -t, 1, t] u v)) :
    ∀ i : Fin 7, L i = 0 := by
  let G : Fin 6 → K := ![-t, 1, t, -t, 1, t]
  let α : Fin 7 → K := ![1, -t, 1, t, t, -1, -t]
  have ht_ne : t ≠ 0 := by intro hz; rw [hz] at ht; norm_num at ht
  have heq : ∀ u k a, linEval L (upperJetMap G u (Pi.single a 1)) - linEval L (upperJetMap G k (Pi.single a 1)) = 0 :=
    fun u k => lin_diff_of_cross G α L u k 0 (pivot_RowA_ne ht) fun v => by
      have h := hcross u k v; rw [pivot_RowA ht u v, pivot_RowA ht k v] at h; linear_combination h
  have h6 : L 6 = 0 := by have h := heq 0 1 0; simp [G, linEval, upperJetMap, lowerOutJet, Fin.sum_univ_succ, h0, ht_ne] at h; exact h
  have h5 : L 5 = 0 := by have h := heq 0 2 1; simp [G, linEval, upperJetMap, lowerOutJet, Fin.sum_univ_succ, h0, h6] at h; exact h
  have h4 : L 4 = 0 := by have h := heq 0 3 2; simp [G, linEval, upperJetMap, lowerOutJet, Fin.sum_univ_succ, h0, h5, h6, ht_ne] at h; exact h
  have h1 : L 1 = 0 := by have h := heq 0 2 4; simp [G, linEval, upperJetMap, lowerOutJet, Fin.sum_univ_succ, h4, h5] at h; exact h
  have h2 : L 2 = 0 := by have h := heq 0 1 5; simp [G, linEval, upperJetMap, lowerOutJet, Fin.sum_univ_succ, h4, h5, h6] at h; exact h
  have h3 : L 3 = 0 := by have h := heq 0 1 6; simp [G, linEval, upperJetMap, lowerOutJet, Fin.sum_univ_succ, h4, h5, h6] at h; exact h
  intro i; fin_cases i <;> assumption

private lemma linear_kernel_RowC {t : K} (ht : t ^ 2 = -1) (L : Fin 7 → K) (h0 : L 0 = 0)
    (hcross : ∀ (u k : Fin 4) (v : Fin 10 → K),
      linEval L (upperJetMap ![1, t, -t, t, -t, 1] u v) *
        linEval ![1, 1, t, -t, -t, t, -1] (upperJetMap ![1, t, -t, t, -t, 1] k v) =
      linEval L (upperJetMap ![1, t, -t, t, -t, 1] k v) *
        linEval ![1, 1, t, -t, -t, t, -1] (upperJetMap ![1, t, -t, t, -t, 1] u v)) :
    ∀ i : Fin 7, L i = 0 := by
  let G : Fin 6 → K := ![1, t, -t, t, -t, 1]
  let α : Fin 7 → K := ![1, 1, t, -t, -t, t, -1]
  have ht_ne : t ≠ 0 := by intro hz; rw [hz] at ht; norm_num at ht
  have heq : ∀ u k a, linEval L (upperJetMap G u (Pi.single a 1)) - linEval L (upperJetMap G k (Pi.single a 1)) = 0 :=
    fun u k => lin_diff_of_cross G α L u k 0 pivot_RowC_ne fun v => by
      have h := hcross u k v; rw [pivot_RowC ht u v, pivot_RowC ht k v] at h; linear_combination h
  have h6 : L 6 = 0 := by have h := heq 0 1 0; simp [G, linEval, upperJetMap, lowerOutJet, Fin.sum_univ_succ, h0] at h; exact h
  have h5 : L 5 = 0 := by have h := heq 0 2 1; simp [G, linEval, upperJetMap, lowerOutJet, Fin.sum_univ_succ, h0, h6, ht_ne] at h; exact h
  have h4 : L 4 = 0 := by have h := heq 0 3 2; simp [G, linEval, upperJetMap, lowerOutJet, Fin.sum_univ_succ, h0, h5, h6, ht_ne] at h; exact h
  have h1 : L 1 = 0 := by have h := heq 0 2 4; simp [G, linEval, upperJetMap, lowerOutJet, Fin.sum_univ_succ, h4, h5] at h; exact h
  have h2 : L 2 = 0 := by have h := heq 0 1 5; simp [G, linEval, upperJetMap, lowerOutJet, Fin.sum_univ_succ, h4, h5, h6] at h; exact h
  have h3 : L 3 = 0 := by have h := heq 0 1 6; simp [G, linEval, upperJetMap, lowerOutJet, Fin.sum_univ_succ, h4, h5, h6] at h; exact h
  intro i; fin_cases i <;> assumption

/-- Seven-point linear kernel certificate. -/
theorem linearKernelCert : D1DirectLinearKernelCert K := by
  intro G α hrow L h0 hcross
  rcases hrow with ⟨rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩
  · exact linear_kernel_P0 L h0 hcross
  · exact linear_kernel_RowA ht L h0 hcross
  · have hG : (![1, t, -t, t, -t, 1] : Fin 6 → K) = rev6 ![-t, t, 1, 1, -t, t] := by funext i; fin_cases i <;> rfl
    have hα : (![1, 1, t, -t, -t, t, -1] : Fin 7 → K) = rev7 ![1, -t, t, 1, -1, t, -t] := by funext i; fin_cases i <;> rfl
    have hrev := linear_kernel_RowC ht (rev7 L) (by simp [rev7, rev7Idx, h0]) (fun u k v => by
      have hc := hcross (rev4 u) (rev4 k) (rev10 v)
      rw [hG, hα]; simp only [linEval]
      rw [← rev10_invol v, upperJetMap_rev, upperJetMap_rev, sum_rev7, sum_rev7, sum_rev7, sum_rev7]
      exact hc)
    intro i; simpa [rev7, rev7Idx_invol] using hrev (rev7Idx i)
  · exact linear_kernel_RowC ht L h0 hcross

/-! ### Quadratic kernel certificates -/

private lemma quad_kernel_P0 (Q : Fin 7 → Fin 7 → K)
    (hdiag : ∀ i, Q i i = 0) (hsymm : ∀ i j, Q i j = Q j i)
    (hcross : ∀ (u k : Fin 4) (v : Fin 10 → K),
      quadEval Q (upperJetMap ![1, -1, 1, 0, 1, 0] u v) *
        linEval ![1, 0, 1, 0, -1, 1, -1] (upperJetMap ![1, -1, 1, 0, 1, 0] k v) =
      quadEval Q (upperJetMap ![1, -1, 1, 0, 1, 0] k v) *
        linEval ![1, 0, 1, 0, -1, 1, -1] (upperJetMap ![1, -1, 1, 0, 1, 0] u v)) :
    ∀ i j : Fin 7, Q i j = 0 := by
  let G : Fin 6 → K := ![1, -1, 1, 0, 1, 0]
  let α : Fin 7 → K := ![1, 0, 1, 0, -1, 1, -1]
  have hB0 := bilin_eq_zero_of_cross G α Q hdiag hsymm 0 1 pivot_P0_ne fun v => by
    have h := hcross 0 1 v; rw [(pivot_P0 v).1, mul_zero] at h; exact h
  have hB3 := bilin_eq_zero_of_cross G α Q hdiag hsymm 3 1 pivot_P0_ne fun v => by
    have h := hcross 3 1 v; rw [(pivot_P0 v).2.1, mul_zero] at h; exact h
  have hB12 := bilin_diff_of_cross G α Q hdiag hsymm 1 2 1 pivot_P0_ne fun v => by
    have h := hcross 1 2 v; rw [← (pivot_P0 v).2.2] at h; linear_combination h
  have h05 : Q 0 5 = 0 := by have h := hB12 1 6; simp [G, bilinSymm, upperJetMap, lowerOutJet] at h; exact h
  have h14 : Q 1 4 = 0 := by have h := hB12 4 5; simp [G, bilinSymm, upperJetMap, lowerOutJet] at h; exact h
  have h15 : Q 1 5 = 0 := by have h := hB12 4 6; simp [G, bilinSymm, upperJetMap, lowerOutJet] at h; exact h
  have h12 : Q 1 2 = 0 := by have h := hB12 4 7; simp [G, bilinSymm, upperJetMap, lowerOutJet] at h; exact h
  have h35 : Q 3 5 = 0 := by have h := hB12 6 8; simp [G, bilinSymm, upperJetMap, lowerOutJet] at h; exact h
  have h23 : Q 2 3 = 0 := by have h := hB12 7 8; simp [G, bilinSymm, upperJetMap, lowerOutJet] at h; exact h
  have h34 : Q 3 4 = 0 := by have h := hB12 0 8; simp [G, bilinSymm, upperJetMap, lowerOutJet, h35] at h; exact h
  have h16 : Q 1 6 = 0 := by have h := hB0 3 4; simp [G, bilinSymm, upperJetMap, lowerOutJet, h15] at h; exact h
  have h36 : Q 3 6 = 0 := by have h := hB12 3 8; simp [G, bilinSymm, upperJetMap, lowerOutJet, h35] at h; exact h
  have h13 : Q 1 3 = 0 := by have h := hB12 4 8; simp [G, bilinSymm, upperJetMap, lowerOutJet, h16] at h; exact h
  have h01 : Q 0 1 = 0 := by have h := hB0 0 4; simp [G, bilinSymm, upperJetMap, lowerOutJet, h14, h15, h16] at h; exact h
  have h03 : Q 0 3 = 0 := by have h := hB3 3 9; simp [G, bilinSymm, upperJetMap, lowerOutJet, h34, h35, h36] at h; exact h
  have h45 : Q 4 5 = 0 := by have h := hB3 0 0; simp [G, bilinSymm, upperJetMap, lowerOutJet] at h; exact h
  have h04 : Q 0 4 = 0 := by have h := hB12 0 1; simp [G, bilinSymm, upperJetMap, lowerOutJet, h05, h45] at h; exact h
  have h56 : Q 5 6 = 0 := by have h := hB3 2 2; simp [G, bilinSymm, upperJetMap, lowerOutJet] at h; exact h
  have h46 : Q 4 6 = 0 := by have h := hB3 1 2; simp [G, bilinSymm, upperJetMap, lowerOutJet, h45, h56] at h; exact h
  have h06 : Q 0 6 = 0 := by have h := hB12 1 3; simp [G, bilinSymm, upperJetMap, lowerOutJet, h05, h56] at h; exact h
  have h24 : Q 2 4 = 0 := by have h := hB0 5 5; simp [G, bilinSymm, upperJetMap, lowerOutJet] at h; exact h
  have h26 : Q 2 6 = 0 := by have h := hB3 1 8; simp [G, bilinSymm, upperJetMap, lowerOutJet, h24, h46] at h; exact h
  have h25 : Q 2 5 = 0 := by have h := hB3 0 8; simp [G, bilinSymm, upperJetMap, lowerOutJet, h24, h46, h56] at h; exact h
  have h02 : Q 0 2 = 0 := by have h := hB12 1 7; simp [G, bilinSymm, upperJetMap, lowerOutJet, h25] at h; exact h
  exact quad_all_zero Q hdiag hsymm
    h01 h02 h03 h04 h05 h06 h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56

private lemma quad_kernel_RowA {t : K} (ht : t ^ 2 = -1) (Q : Fin 7 → Fin 7 → K)
    (hdiag : ∀ i, Q i i = 0) (hsymm : ∀ i j, Q i j = Q j i)
    (hcross : ∀ (u k : Fin 4) (v : Fin 10 → K),
      quadEval Q (upperJetMap ![-t, 1, t, -t, 1, t] u v) *
        linEval ![1, -t, 1, t, t, -1, -t] (upperJetMap ![-t, 1, t, -t, 1, t] k v) =
      quadEval Q (upperJetMap ![-t, 1, t, -t, 1, t] k v) *
        linEval ![1, -t, 1, t, t, -1, -t] (upperJetMap ![-t, 1, t, -t, 1, t] u v)) :
    ∀ i j : Fin 7, Q i j = 0 := by
  let G : Fin 6 → K := ![-t, 1, t, -t, 1, t]
  let α : Fin 7 → K := ![1, -t, 1, t, t, -1, -t]
  have ht_ne : t ≠ 0 := by intro hz; rw [hz] at ht; norm_num at ht
  have hB : ∀ u k a b,
      bilinSymm Q (upperJetMap G u (Pi.single a 1)) (upperJetMap G u (Pi.single b 1)) -
        bilinSymm Q (upperJetMap G k (Pi.single a 1)) (upperJetMap G k (Pi.single b 1)) = 0 :=
    fun u k => bilin_diff_of_cross G α Q hdiag hsymm u k 0 (pivot_RowA_ne ht) fun v => by
      have h := hcross u k v; rw [pivot_RowA ht u v, pivot_RowA ht k v] at h; linear_combination h
  have h05 : Q 0 5 = 0 := by have h := hB 1 2 1 6; simp [G, bilinSymm, upperJetMap, lowerOutJet] at h; linear_combination h
  have h15 : Q 1 5 = 0 := by have h := hB 1 2 4 6; simp [G, bilinSymm, upperJetMap, lowerOutJet] at h; linear_combination h
  have h35 : Q 3 5 = 0 := by have h := hB 1 2 6 8; simp [G, bilinSymm, upperJetMap, lowerOutJet] at h; linear_combination h
  have h06 : Q 0 6 = 0 := by have h := hB 0 1 0 9; simp [G, bilinSymm, upperJetMap, lowerOutJet, ht_ne] at h; exact h
  have h56 : Q 5 6 = 0 := by have h := hB 0 1 0 3; simp [G, bilinSymm, upperJetMap, lowerOutJet, h05, h06] at h; exact (mul_eq_zero.mp (by linear_combination -h : Q 5 6 * t ^ 2 = 0)).resolve_right (pow_ne_zero 2 ht_ne)
  have h46 : Q 4 6 = 0 := by have h := hB 1 3 2 5; simp [G, bilinSymm, upperJetMap, lowerOutJet, h56] at h; linear_combination h
  have h04 : Q 0 4 = 0 := by have h := hB 2 3 1 2; simp [G, bilinSymm, upperJetMap, lowerOutJet, h06, h46] at h; linear_combination h
  have h24 : Q 2 4 = 0 := by have h := hB 1 3 5 7; simp [G, bilinSymm, upperJetMap, lowerOutJet, h46, h56] at h; linear_combination h
  have h26 : Q 2 6 = 0 := by have h := hB 0 1 2 5; simp [G, bilinSymm, upperJetMap, lowerOutJet, h24, h46] at h; linear_combination h
  have h45 : Q 4 5 = 0 := by have h := hB 0 2 4 8; simp [G, bilinSymm, upperJetMap, lowerOutJet, h15, h46, ht_ne] at h; exact h
  have h14 : Q 1 4 = 0 := by have h := hB 1 3 4 5; simp [G, bilinSymm, upperJetMap, lowerOutJet, h45] at h; linear_combination h
  have h25 : Q 2 5 = 0 := by have h := hB 0 1 1 5; simp [G, bilinSymm, upperJetMap, lowerOutJet, h04, h24, h56] at h; linear_combination h
  have h16 : Q 1 6 = 0 := by have h := hB 2 3 5 8; simp [G, bilinSymm, upperJetMap, lowerOutJet, h25, h45, h46] at h; linear_combination h
  have h34 : Q 3 4 = 0 := by have h := hB 1 2 5 8; simp [G, bilinSymm, upperJetMap, lowerOutJet, h16, h45, h56] at h; linear_combination h
  have h36 : Q 3 6 = 0 := by have h := hB 0 1 2 6; simp [G, bilinSymm, upperJetMap, lowerOutJet, h34, h46] at h; linear_combination h
  have h02 : Q 0 2 = 0 := by have h := hB 1 2 1 7; simp [G, bilinSymm, upperJetMap, lowerOutJet, h04, h06, h25, h45, h56] at h; linear_combination h
  have h03 : Q 0 3 = 0 := by have h := hB 2 3 2 9; simp [G, bilinSymm, upperJetMap, lowerOutJet, h05, h06, h34, h45, h46] at h; linear_combination h
  have h12 : Q 1 2 = 0 := by have h := hB 1 2 4 7; simp [G, bilinSymm, upperJetMap, lowerOutJet, h14, h16, h25, h45, h56] at h; linear_combination h
  have h13 : Q 1 3 = 0 := by have h := hB 2 3 5 9; simp [G, bilinSymm, upperJetMap, lowerOutJet, h15, h16, h34, h45, h46] at h; linear_combination h
  have h23 : Q 2 3 = 0 := by have h := hB 1 2 7 8; simp [G, bilinSymm, upperJetMap, lowerOutJet, h25, h34, h36, h45, h56] at h; linear_combination h
  have h01 : Q 0 1 = 0 := by have h := hB 0 1 0 4; simp [G, bilinSymm, upperJetMap, lowerOutJet, h04, h05, h16, h46, h56] at h; linear_combination h
  exact quad_all_zero Q hdiag hsymm
    h01 h02 h03 h04 h05 h06 h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56

private lemma quad_kernel_RowC {t : K} (ht : t ^ 2 = -1) (Q : Fin 7 → Fin 7 → K)
    (hdiag : ∀ i, Q i i = 0) (hsymm : ∀ i j, Q i j = Q j i)
    (hcross : ∀ (u k : Fin 4) (v : Fin 10 → K),
      quadEval Q (upperJetMap ![1, t, -t, t, -t, 1] u v) *
        linEval ![1, 1, t, -t, -t, t, -1] (upperJetMap ![1, t, -t, t, -t, 1] k v) =
      quadEval Q (upperJetMap ![1, t, -t, t, -t, 1] k v) *
        linEval ![1, 1, t, -t, -t, t, -1] (upperJetMap ![1, t, -t, t, -t, 1] u v)) :
    ∀ i j : Fin 7, Q i j = 0 := by
  let G : Fin 6 → K := ![1, t, -t, t, -t, 1]
  let α : Fin 7 → K := ![1, 1, t, -t, -t, t, -1]
  have ht_ne : t ≠ 0 := by intro hz; rw [hz] at ht; norm_num at ht
  have hB : ∀ u k a b,
      bilinSymm Q (upperJetMap G u (Pi.single a 1)) (upperJetMap G u (Pi.single b 1)) -
        bilinSymm Q (upperJetMap G k (Pi.single a 1)) (upperJetMap G k (Pi.single b 1)) = 0 :=
    fun u k => bilin_diff_of_cross G α Q hdiag hsymm u k 0 pivot_RowC_ne fun v => by
      have h := hcross u k v; rw [pivot_RowC ht u v, pivot_RowC ht k v] at h; linear_combination h
  have h06 : Q 0 6 = 0 := by have h := hB 0 1 0 9; simp [G, bilinSymm, upperJetMap, lowerOutJet] at h; linear_combination h
  have h26 : Q 2 6 = 0 := by have h := hB 0 1 5 9; simp [G, bilinSymm, upperJetMap, lowerOutJet] at h; linear_combination h
  have h36 : Q 3 6 = 0 := by have h := hB 0 1 6 9; simp [G, bilinSymm, upperJetMap, lowerOutJet] at h; linear_combination h
  have h04 : Q 0 4 = 0 := by have h := hB 2 3 2 4; simp [G, bilinSymm, upperJetMap, lowerOutJet, ht_ne] at h; exact h
  have h05 : Q 0 5 = 0 := by have h := hB 1 2 2 6; simp [G, bilinSymm, upperJetMap, lowerOutJet, ht_ne] at h; exact h
  have h56 : Q 5 6 = 0 := by have h := hB 1 2 1 3; simp [G, bilinSymm, upperJetMap, lowerOutJet, h05, h06] at h; exact (mul_eq_zero.mp (by linear_combination -h : Q 5 6 * t ^ 2 = 0)).resolve_right (pow_ne_zero 2 ht_ne)
  have h46 : Q 4 6 = 0 := by have h := hB 1 3 2 5; simp [G, bilinSymm, upperJetMap, lowerOutJet, h56, ht_ne] at h; exact h
  have h24 : Q 2 4 = 0 := by have h := hB 0 3 5 7; simp [G, bilinSymm, upperJetMap, lowerOutJet, h46, h56] at h; linear_combination h
  have h35 : Q 3 5 = 0 := by have h := hB 0 2 6 8; simp [G, bilinSymm, upperJetMap, lowerOutJet, h56] at h; linear_combination h
  have h45 : Q 4 5 = 0 := by have h := hB 0 2 7 8; simp [G, bilinSymm, upperJetMap, lowerOutJet, h26, h46] at h; linear_combination h
  have h25 : Q 2 5 = 0 := by have h := hB 1 3 0 7; simp [G, bilinSymm, upperJetMap, lowerOutJet, h24, h45] at h; linear_combination h
  have h34 : Q 3 4 = 0 := by have h := hB 1 2 0 8; simp [G, bilinSymm, upperJetMap, lowerOutJet, h35, h45] at h; linear_combination h
  have h14 : Q 1 4 = 0 := by have h := hB 0 3 4 7; simp [G, bilinSymm, upperJetMap, lowerOutJet, h45, h46] at h; linear_combination h
  have h15 : Q 1 5 = 0 := by have h := hB 1 2 0 4; simp [G, bilinSymm, upperJetMap, lowerOutJet, h14, h45] at h; linear_combination h
  have h16 : Q 1 6 = 0 := by have h := hB 2 3 1 5; simp [G, bilinSymm, upperJetMap, lowerOutJet, h14, h46] at h; linear_combination h
  have h23 : Q 2 3 = 0 := by have h := hB 2 3 7 9; simp [G, bilinSymm, upperJetMap, lowerOutJet, h25, h26, h34, h45, h46] at h; linear_combination h
  have h01 : Q 0 1 = 0 := by have h := hB 0 1 0 4; simp [G, bilinSymm, upperJetMap, lowerOutJet, h04, h05, h16, h46, h56] at h; linear_combination h
  have h02 : Q 0 2 = 0 := by have h := hB 1 2 1 7; simp [G, bilinSymm, upperJetMap, lowerOutJet, h04, h06, h25, h45, h56] at h; linear_combination h
  have h12 : Q 1 2 = 0 := by have h := hB 0 1 4 5; simp [G, bilinSymm, upperJetMap, lowerOutJet, h16, h24, h25, h46, h56] at h; linear_combination h
  have h03 : Q 0 3 = 0 := by have h := hB 2 3 2 9; simp [G, bilinSymm, upperJetMap, lowerOutJet, h05, h06, h34, h45, h46] at h; linear_combination h
  have h13 : Q 1 3 = 0 := by have h := hB 0 1 4 6; simp [G, bilinSymm, upperJetMap, lowerOutJet, h16, h34, h35, h46, h56] at h; linear_combination h
  exact quad_all_zero Q hdiag hsymm
    h01 h02 h03 h04 h05 h06 h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56

/-- Seven-point multiaffine quadratic kernel certificate. -/
theorem quadKernelCert : D1DirectQuadKernelCert K := by
  intro G α hrow Q hdiag hsymm hcross
  rcases hrow with ⟨rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩
  · exact quad_kernel_P0 Q hdiag hsymm hcross
  · exact quad_kernel_RowA ht Q hdiag hsymm hcross
  · have hG : (![1, t, -t, t, -t, 1] : Fin 6 → K) = rev6 ![-t, t, 1, 1, -t, t] := by funext i; fin_cases i <;> rfl
    have hα : (![1, 1, t, -t, -t, t, -1] : Fin 7 → K) = rev7 ![1, -t, t, 1, -1, t, -t] := by funext i; fin_cases i <;> rfl
    let Qrev : Fin 7 → Fin 7 → K := fun i j => Q (rev7Idx i) (rev7Idx j)
    have hrev := quad_kernel_RowC ht Qrev (fun i => hdiag _) (fun i j => hsymm _ _) (fun u k v => by
      have hc := hcross (rev4 u) (rev4 k) (rev10 v)
      rw [hG, hα]; simp only [quadEval, linEval, Qrev]
      rw [← rev10_invol v, upperJetMap_rev, upperJetMap_rev, double_sum_rev7, double_sum_rev7,
        sum_rev7, sum_rev7]
      exact hc)
    intro i j; simpa [Qrev, rev7Idx_invol] using hrev (rev7Idx i) (rev7Idx j)
  · exact quad_kernel_RowC ht Q hdiag hsymm hcross

/-! ## Section 7: Direct Nonbinary D1 Exclusion -/

/-- The actual nonbinary D1 branch is impossible; no finite-certificate input remains. -/
theorem nonbinaryExitExcluded : D1NonbinaryExitExcluded K :=
  d1NonbinaryExitExcluded_of_direct_certs dominanceCert coverageCert linearKernelCert quadKernelCert

end CharZeroParts

end
end IntegrableSystems.CubeType.O2ResidualD1Direct
