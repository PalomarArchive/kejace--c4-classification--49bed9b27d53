module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18SecondG04Proof
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Cor47

/-!
# S1.8, O2F-86c: `SecondPairConstG06` and full `SecondPairConst` via 4-cube reversal (lane L46)

Proves `secondPairConstG06 : SecondPairConstG06` (pattern `{1,2,3,6}`, `l = (0, 0, c, −c)`,
`μ = (0, 0, m, −m)`) by reducing it directly to `secondPairConstG04` (`{1,2,3,4}`, proved in
`CubeTypeO2ConjS1S18SecondG04Proof`) via the 4-cube reversal involution
`τ = (1↔4, 2↔3)` on `Fin 11` and `σ = (1↔3, 4↔6)` on `Fin 8`.

Under `σ`:
* `bRule ![0, 0, c, -c] 0 κ ↦ bRule ![0, 0, 0, -c] 0 (T κ)`,
* `aForm ![0, 0, m, -m] 0 J ↦ aForm ![0, 0, 0, -m] 0 (T J)`,
* `c0Z κt ↦ c0Z (T κt)`,

all with the exact same linear involution
`T M = ![![M 0 0 + M 0 1 + M 1 0 + M 1 1, -M 0 1 - M 1 1], ![-M 1 0 - M 1 1, M 1 1]]`.
When `κ` is not `TypeL` (`κ 0 0 + κ 0 1 ≠ 0 ∨ κ 1 0 + κ 1 1 ≠ 0`), we show
`upperAV2 (tab P) (tab Q) 0 ≠ 0`, which upgrades `PairCons P Q` (pairs `(0, j)`) to all pairs
`(i, j)`, hence via `τ` to `PairCons (rename σ P) (rename σ Q)`. Applying `secondPairConstG04`
closes `SecondPairConstG06` and assembles `secondPairConst : SecondPairConst`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2Thm5Segre O2PairTable O2Thm12Pair
open SymmetricOctic (lowerVecVal)

noncomputable section

variable {K : Type*} [Field K]

/-! ## The 4-cube reversal involution `τ` and 3-cube involution `σ` -/

section Reversal

/-- 3-cube vertex involution `σ = (1↔3, 4↔6)` fixing `0, 2, 5, 7`. -/
def rev3 : Equiv.Perm (Fin 8) where
  toFun := ![0, 3, 2, 1, 6, 5, 4, 7]
  invFun := ![0, 3, 2, 1, 6, 5, 4, 7]
  left_inv := by decide
  right_inv := by decide

/-- 4-cube initial-datum involution `τ` induced by direction reversal `(1↔4, 2↔3)`. -/
def rev11 : Equiv.Perm (Fin 11) where
  toFun := ![0, 4, 3, 2, 1, 10, 9, 7, 8, 6, 5]
  invFun := ![0, 4, 3, 2, 1, 10, 9, 7, 8, 6, 5]
  left_inv := by decide
  right_inv := by decide

/-- Face index reversal `0 ↔ 3, 1 ↔ 2` on `Fin 4`. -/
def rev4 : Equiv.Perm (Fin 4) where
  toFun := ![3, 2, 1, 0]
  invFun := ![3, 2, 1, 0]
  left_inv := by decide
  right_inv := by decide

private theorem boolVec_comp_rev3 (S : Finset (Fin 8)) :
    (fun i ↦ boolVec (K := K) S (rev3 i)) = boolVec (S.map rev3.toEmbedding) := by
  funext i
  have hsym : rev3.symm i = rev3 i := rfl
  by_cases h : rev3 i ∈ S
  · have h' : i ∈ S.map rev3.toEmbedding := by
      rw [Finset.mem_map]; exact ⟨rev3 i, h, rev3.left_inv i⟩
    simp [boolVec, h, h', hsym]
  · have h' : i ∉ S.map rev3.toEmbedding := by
      rw [Finset.mem_map]; rintro ⟨x, hx, hxi⟩
      have : rev3 i = x := by rw [← hxi]; exact rev3.left_inv x
      exact h (this ▸ hx)
    simp [boolVec, h, h', hsym]

private theorem tab_rename_rev3 (P : MvPolynomial (Fin 8) K) (S : Finset (Fin 8)) :
    tab (rename (rev3 : Fin 8 → Fin 8) P) S = tab P (S.map rev3.toEmbedding) := by
  rw [tab, tab, eval_rename, show (boolVec (K := K) S ∘ (rev3 : Fin 8 → Fin 8)) =
    boolVec (S.map rev3.toEmbedding) from boolVec_comp_rev3 S]

private theorem homogV_rev3 (V : Finset (Fin 8) → K) (n d : Fin 8 → MvPolynomial (Fin 11) K) :
    homogV (fun S ↦ V (S.map rev3.toEmbedding)) (fun j ↦ n (rev3 j)) (fun j ↦ d (rev3 j)) =
      homogV V n d := by
  unfold homogV
  refine Finset.sum_equiv (Equiv.finsetCongr rev3) (fun _ ↦ by simp) fun S _ ↦ ?_
  have hS : (Equiv.finsetCongr rev3) S = S.map rev3.toEmbedding := rfl
  rw [hS]
  congr 1
  have h1 : (∏ j ∈ S, n (rev3 j)) = ∏ j ∈ S.map rev3.toEmbedding, n j := by
    rw [Finset.prod_map]; rfl
  have h2 : (∏ j ∈ Sᶜ, (d (rev3 j) - n (rev3 j))) =
      ∏ j ∈ (S.map rev3.toEmbedding)ᶜ, (d j - n j) := by
    refine Finset.prod_equiv rev3 (fun x ↦ ?_) (fun x _ ↦ rfl)
    simp only [Finset.mem_compl, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro hx ⟨y, hy, hyx⟩; exact hx (by rw [← rev3.injective hyx]; exact hy)
    · intro hx h; exact hx ⟨x, h, rfl⟩
  rw [h1, h2]

private theorem rename_homogV (σ : Fin 11 → Fin 11) (V : Finset (Fin 8) → K)
    (n d : Fin 8 → MvPolynomial (Fin 11) K) :
    rename σ (homogV V n d) = homogV V (fun j ↦ rename σ (n j)) (fun j ↦ rename σ (d j)) := by
  simp only [homogV, map_sum, map_mul, rename_C, map_prod, map_sub]

private theorem rename_rev11_lowerVecV (c : MvPolynomial (Fin 11) K) (ℓ : Fin 4) (j : Fin 8) :
    rename (rev11 : Fin 11 → Fin 11) (lowerVecV c (rev4 ℓ) (rev3 j)) =
      lowerVecV (rename (rev11 : Fin 11 → Fin 11) c) ℓ j := by
  fin_cases ℓ <;> fin_cases j <;> simp [lowerVecV, rev11, rev4, rev3]

private theorem rename_rev11_lowerBV (P : MvPolynomial (Fin 8) K) (ℓ : Fin 4) :
    rename (rev11 : Fin 11 → Fin 11) (lowerBV (tab P) (rev4 ℓ)) =
      lowerBV (tab (rename (rev3 : Fin 8 → Fin 8) P)) ℓ := by
  rw [lowerBV, rename_homogV, lowerBV]
  rw [← homogV_rev3 (tab P)]
  have htab : (fun S ↦ tab P (S.map rev3.toEmbedding)) = tab (rename (rev3 : Fin 8 → Fin 8) P) :=
    funext fun S ↦ (tab_rename_rev3 P S).symm
  rw [htab]
  congr 1
  · funext j; simpa using rename_rev11_lowerVecV (0 : MvPolynomial (Fin 11) K) ℓ j
  · funext j; simpa using rename_rev11_lowerVecV (1 : MvPolynomial (Fin 11) K) ℓ j

private theorem rename_rev11_lowerAV (P : MvPolynomial (Fin 8) K) (ℓ : Fin 4) :
    rename (rev11 : Fin 11 → Fin 11) (lowerAV (tab P) (rev4 ℓ)) =
      lowerAV (tab (rename (rev3 : Fin 8 → Fin 8) P)) ℓ := by
  simp only [lowerAV, map_sub]
  rw [rename_rev11_lowerBV]
  congr 1
  rw [rename_homogV, ← homogV_rev3 (tab P)]
  have htab : (fun S ↦ tab P (S.map rev3.toEmbedding)) = tab (rename (rev3 : Fin 8 → Fin 8) P) :=
    funext fun S ↦ (tab_rename_rev3 P S).symm
  rw [htab]
  congr 1
  · funext j; simpa using rename_rev11_lowerVecV (1 : MvPolynomial (Fin 11) K) ℓ j
  · funext j; simpa using rename_rev11_lowerVecV (1 : MvPolynomial (Fin 11) K) ℓ j

private theorem rename_rev11_upperNV (P : MvPolynomial (Fin 8) K) (c : MvPolynomial (Fin 11) K)
    (i : Fin 4) (j : Fin 8) :
    rename (rev11 : Fin 11 → Fin 11) (upperNV (tab P) c (rev4 i) (rev3 j)) =
      upperNV (tab (rename (rev3 : Fin 8 → Fin 8) P)) (rename (rev11 : Fin 11 → Fin 11) c) i j := by
  have hB0 := rename_rev11_lowerBV P 0
  have hB1 := rename_rev11_lowerBV P 1
  have hB2 := rename_rev11_lowerBV P 2
  have hB3 := rename_rev11_lowerBV P 3
  simp only [rev11, rev4, rev3, Equiv.coe_fn_mk, Matrix.cons_val] at hB0 hB1 hB2 hB3
  fin_cases i <;> fin_cases j <;>
    simp [upperNV, rev11, rev4, rev3, hB0, hB1, hB2, hB3]

private theorem rename_rev11_upperDV (P : MvPolynomial (Fin 8) K) (c : MvPolynomial (Fin 11) K)
    (i : Fin 4) (j : Fin 8) :
    rename (rev11 : Fin 11 → Fin 11) (upperDV (tab P) c (rev4 i) (rev3 j)) =
      upperDV (tab (rename (rev3 : Fin 8 → Fin 8) P)) (rename (rev11 : Fin 11 → Fin 11) c) i j := by
  have hA0 := rename_rev11_lowerAV P 0
  have hA1 := rename_rev11_lowerAV P 1
  have hA2 := rename_rev11_lowerAV P 2
  have hA3 := rename_rev11_lowerAV P 3
  simp only [rev11, rev4, rev3, Equiv.coe_fn_mk, Matrix.cons_val] at hA0 hA1 hA2 hA3
  fin_cases i <;> fin_cases j <;>
    simp [upperDV, rev11, rev4, rev3, hA0, hA1, hA2, hA3]

private theorem rename_rev11_upperBV2 (P Q : MvPolynomial (Fin 8) K) (i : Fin 4) :
    rename (rev11 : Fin 11 → Fin 11) (upperBV2 (tab P) (tab Q) (rev4 i)) =
      upperBV2 (tab (rename (rev3 : Fin 8 → Fin 8) P)) (tab (rename (rev3 : Fin 8 → Fin 8) Q)) i := by
  rw [upperBV2, rename_homogV, upperBV2, ← homogV_rev3 (tab Q)]
  have htab : (fun S ↦ tab Q (S.map rev3.toEmbedding)) = tab (rename (rev3 : Fin 8 → Fin 8) Q) :=
    funext fun S ↦ (tab_rename_rev3 Q S).symm
  rw [htab]
  congr 1
  · funext j; simpa using rename_rev11_upperNV P 0 i j
  · funext j; simpa using rename_rev11_upperDV P 1 i j

private theorem rename_rev11_upperAV2 (P Q : MvPolynomial (Fin 8) K) (i : Fin 4) :
    rename (rev11 : Fin 11 → Fin 11) (upperAV2 (tab P) (tab Q) (rev4 i)) =
      upperAV2 (tab (rename (rev3 : Fin 8 → Fin 8) P)) (tab (rename (rev3 : Fin 8 → Fin 8) Q)) i := by
  rw [upperAV2, rename_homogV, upperAV2, ← homogV_rev3 (tab Q)]
  have htab : (fun S ↦ tab Q (S.map rev3.toEmbedding)) = tab (rename (rev3 : Fin 8 → Fin 8) Q) :=
    funext fun S ↦ (tab_rename_rev3 Q S).symm
  rw [htab]
  congr 1
  · funext j; simpa using rename_rev11_upperNV P 1 i j
  · funext j; simpa using rename_rev11_upperDV P 0 i j

theorem rename_rev11_crossPolyV2 (P Q : MvPolynomial (Fin 8) K) (i j : Fin 4) :
    rename (rev11 : Fin 11 → Fin 11) (crossPolyV2 (tab P) (tab Q) (rev4 i) (rev4 j)) =
      crossPolyV2 (tab (rename (rev3 : Fin 8 → Fin 8) P))
        (tab (rename (rev3 : Fin 8 → Fin 8) Q)) i j := by
  simp only [crossPolyV2, map_sub, map_mul, rename_rev11_upperBV2, rename_rev11_upperAV2]

/-- If `PairCons P Q` holds and `upperAV2 (tab P) (tab Q) 0 ≠ 0`, then `PairCons` also holds for
the reversed pair `(rename rev3 P, rename rev3 Q)`. -/
theorem pairCons_rev3 {P Q : MvPolynomial (Fin 8) K} (h : PairCons P Q)
    (hA0 : upperAV2 (tab P) (tab Q) 0 ≠ 0) :
    PairCons (rename (rev3 : Fin 8 → Fin 8) P) (rename (rev3 : Fin 8 → Fin 8) Q) := by
  intro j
  rw [← rename_rev11_crossPolyV2]
  have hall : crossPolyV2 (tab P) (tab Q) (rev4 0) (rev4 j) = 0 := by
    have hi := h (rev4 0)
    have hj := h (rev4 j)
    have hmul : upperAV2 (tab P) (tab Q) 0 *
        crossPolyV2 (tab P) (tab Q) (rev4 0) (rev4 j) = 0 := by
      simp only [crossPolyV2] at hi hj ⊢
      linear_combination upperAV2 (tab P) (tab Q) (rev4 0) * hj -
        upperAV2 (tab P) (tab Q) (rev4 j) * hi
    exact (mul_eq_zero.mp hmul).resolve_left hA0
  rw [hall, map_zero]

end Reversal

/-! ## Action of `rev3` on `bRule`, `aForm`, `c0Z`, and `TypeL` -/

section Action

/-- The linear involution on `2 × 2` coefficient matrices induced by `rev3`. -/
def revMat (M : Fin 2 → Fin 2 → K) : Fin 2 → Fin 2 → K :=
  ![![M 0 0 + M 0 1 + M 1 0 + M 1 1, -M 0 1 - M 1 1],
    ![-M 1 0 - M 1 1, M 1 1]]

theorem revMat_revMat (M : Fin 2 → Fin 2 → K) : revMat (revMat M) = M := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [revMat] <;> ring

theorem revMat_eq_zero_iff (M : Fin 2 → Fin 2 → K) : revMat M = 0 ↔ M = 0 := by
  constructor
  · intro h; rw [← revMat_revMat M, h]; funext i j; fin_cases i <;> fin_cases j <;> simp [revMat]
  · rintro rfl; funext i j; fin_cases i <;> fin_cases j <;> simp [revMat]

theorem rename_rev3_bRule_g06 (c : K) (κ : Fin 2 → Fin 2 → K) :
    rename (rev3 : Fin 8 → Fin 8) (bRule ![0, 0, c, -c] ![0, 0, 0] κ) =
      bRule ![0, 0, 0, -c] ![0, 0, 0] (revMat κ) := by
  simp only [bRule, rev3, revMat, map_add, map_sub, map_mul, map_neg, rename_C, rename_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Equiv.coe_fn_mk,
    map_zero, zero_mul, mul_zero, sub_zero, zero_sub, add_zero, zero_add]
  ring

theorem rename_rev3_aForm_g06 (m : K) (J : Fin 2 → Fin 2 → K) :
    rename (rev3 : Fin 8 → Fin 8) (aForm ![0, 0, m, -m] 0 J) =
      aForm ![0, 0, 0, -m] 0 (revMat J) := by
  simp only [aForm, lamF, bil, linD, rev3, revMat, map_add, map_sub, map_mul, map_neg, rename_C,
    rename_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Equiv.coe_fn_mk,
    map_zero, zero_mul, mul_zero, sub_zero, zero_sub, add_zero, zero_add, add_neg_cancel]
  ring

theorem rename_rev3_c0Z (κt : Fin 2 → Fin 2 → K) :
    rename (rev3 : Fin 8 → Fin 8) (c0Z κt) = c0Z (revMat κt) := by
  simp only [c0Z, rev3, revMat, map_add, map_sub, map_mul, map_neg, rename_C, rename_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Equiv.coe_fn_mk]
  ring

theorem typeL_g06_of_revMat {c : K} {κ : Fin 2 → Fin 2 → K}
    (h : TypeL ![0, 0, 0, -c] ![0, 0, 0] (revMat κ)) :
    TypeL ![0, 0, c, -c] ![0, 0, 0] κ := by
  obtain ⟨u, hu_deg, hu_eq⟩ := h
  refine ⟨rename (rev3 : Fin 8 → Fin 8) u, totalDegree_rename_le _ u |>.trans hu_deg, ?_⟩
  have h' := congrArg (rename (rev3 : Fin 8 → Fin 8)) hu_eq
  have hrev : rename (rev3 : Fin 8 → Fin 8) (bRule ![0, 0, 0, -c] ![0, 0, 0] (revMat κ)) =
      bRule ![0, 0, c, -c] ![0, 0, 0] κ := by
    rw [← rename_rev3_bRule_g06, rename_rename]
    have hid : ((rev3 : Fin 8 → Fin 8) ∘ (rev3 : Fin 8 → Fin 8)) = id :=
      funext fun i ↦ rev3.left_inv i
    rw [hid, rename_id_apply]
  rw [hrev, map_mul] at h'
  rw [h']
  congr 1
  simp only [lamF, rev3, map_add, map_sub, map_mul, map_neg, rename_C, rename_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Equiv.coe_fn_mk,
    map_zero, zero_mul, mul_zero, sub_zero, zero_sub, add_zero, zero_add]
  ring

private theorem lowA_g06 (c : K) (κ : Fin 2 → Fin 2 → K) (z : Fin 11 → K) (ℓ : Fin 4) :
    lowA (evalP (bRule ![0, 0, c, -c] ![0, 0, 0] κ)) z ℓ =
      c * (lowerVecVal z 0 ℓ 4 - lowerVecVal z 0 ℓ 5) := by
  fin_cases ℓ <;> simp [lowA, evalP, bRule, lowerVecVal] <;> ring

private theorem lowB_g06 (c : K) (κ : Fin 2 → Fin 2 → K) (z : Fin 11 → K) (ℓ : Fin 4) :
    lowB (evalP (bRule ![0, 0, c, -c] ![0, 0, 0] κ)) z ℓ =
      (κ 0 0 * (lowerVecVal z 0 ℓ 1 - lowerVecVal z 0 ℓ 3) +
       κ 1 0 * (lowerVecVal z 0 ℓ 2 - lowerVecVal z 0 ℓ 3)) *
        (lowerVecVal z 0 ℓ 4 - lowerVecVal z 0 ℓ 6) +
      (κ 0 1 * (lowerVecVal z 0 ℓ 1 - lowerVecVal z 0 ℓ 3) +
       κ 1 1 * (lowerVecVal z 0 ℓ 2 - lowerVecVal z 0 ℓ 3)) *
        (lowerVecVal z 0 ℓ 5 - lowerVecVal z 0 ℓ 6) := by
  fin_cases ℓ <;> simp [lowB, evalP, bRule, lowerVecVal] <;> ring

/-- Nonvanishing of `upperAV2 (tab P) (tab Q) 0` for `G06` whenever `c ≠ 0`, `m ≠ 0`, and
`κ 0 0 + κ 0 1 ≠ 0 ∨ κ 1 0 + κ 1 1 ≠ 0`. -/
theorem upperAV2_g06_ne_zero [CharZero K] {c m : K} (hc : c ≠ 0) (hm : m ≠ 0)
    {κ J κt : Fin 2 → Fin 2 → K} (hκ : κ 0 0 + κ 0 1 ≠ 0 ∨ κ 1 0 + κ 1 1 ≠ 0) :
    upperAV2 (tab (bRule ![0, 0, c, -c] ![0, 0, 0] κ))
      (tab (X 7 * aForm ![0, 0, m, -m] 0 J + c0Z κt)) 0 ≠ 0 := by
  set P := bRule ![0, 0, c, -c] ![0, 0, 0] κ
  set Q := X 7 * aForm ![0, 0, m, -m] 0 J + c0Z κt
  have hPma : MultiAffine (evalP P) := multiAffine_bRule ![0, 0, c, -c] ![0, 0, 0] κ
  have hQma : MultiAffine (evalP Q) := by
    intro f i y
    fin_cases i <;> simp [Q, evalP, aForm, lamF, bil, linD, c0Z, Function.update] <;> ring
  have heval : ∀ (z : Fin 11 → K),
      (∀ k : Fin 3, lowA (evalP P) z (upLow 0 k) ≠ 0) →
      eval z (upperAV2 (tab P) (tab Q) 0) =
        dProd (evalP P) z 0 * eval (upVec (evalP P) z 0 0) (aForm ![0, 0, m, -m] 0 J) := by
    intro z hz
    have e1 : tab P = fun S ↦ evalP P (boolVec S) := rfl
    have e2 : tab Q = fun S ↦ evalP Q (boolVec S) := rfl
    rw [e1, e2, c47_eval_upperAV2, upperAG2_eq hPma hQma z 0 hz]
    congr 1
    simp only [Q, evalP, map_add, map_mul, eval_X, upVec, Matrix.cons_val, c0Z, aForm, lamF, bil,
      linD, map_sub, map_neg, eval_C]
    ring
  have hlow_ne : ∀ (a1 a2 a3 t : K) (k : Fin 3),
      lowA (evalP P) ![0, a1, a2, a3, 0, 1, 0, -1, t, t, t] (upLow 0 k) ≠ 0 := by
    intro a1 a2 a3 t k
    fin_cases k <;> simp [P, lowA_g06, upLow, lowerVecVal] <;> exact hc
  intro h0
  have hquad : ∀ u1 u2 u3 t : K,
      eval ![0, u1, u2, u3, 0, 1, 0, -1, t, t, t] (upperAV2 (tab P) (tab Q) 0) +
      eval ![0, -u1, -u2, -u3, 0, 1, 0, -1, t, t, t] (upperAV2 (tab P) (tab Q) 0) = 0 := by
    intro u1 u2 u3 t; rw [h0, map_zero, map_zero, add_zero]
  by_cases h1 : κ 0 0 + κ 0 1 ≠ 0
  · have ht0 := hquad 1 0 0 0
    have htm := hquad 1 0 0 (-1)
    simp only [neg_zero] at ht0 htm
    rw [heval _ (hlow_ne 1 0 0 0), heval _ (hlow_ne (-1) 0 0 0)] at ht0
    rw [heval _ (hlow_ne 1 0 0 (-1)), heval _ (hlow_ne (-1) 0 0 (-1))] at htm
    simp only [P, dProd, upVec, sTop, lowA_g06, lowB_g06, aForm, lamF, bil, linD,
      lowerVecVal, upLow, map_add, map_sub, map_mul, map_neg, eval_C, eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, mul_zero, sub_zero, zero_sub, add_zero, zero_add] at ht0 htm
    have h2c : c * (1 - -1) ≠ 0 := by
      have : c * (1 - -1) = 2 * c := by ring
      rw [this]; exact mul_ne_zero two_ne_zero hc
    have h1c : c * (1 - 0) ≠ 0 := by simpa using hc
    have h3c : c * (0 - -1) ≠ 0 := by simpa using hc
    have h1cm : c * (1 - -1) ≠ 0 := h2c
    have e0 : 2 * m * c * (κ 0 0 + κ 0 1) * (-κ 0 1) = 0 := by
      field_simp [hc, h2c, h1c, h3c] at ht0
      linear_combination ht0
    have em : 4 * m * c * (κ 0 0 + κ 0 1) * κ 0 0 = 0 := by
      field_simp [hc, h2c, h1c, h3c] at htm
      linear_combination htm
    have hk01 : κ 0 1 = 0 := by
      have hne : 2 * m * c * (κ 0 0 + κ 0 1) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hm) hc) h1
      exact neg_eq_zero.mp ((mul_eq_zero.mp e0).resolve_left hne)
    have hk00 : κ 0 0 = 0 := by
      have hne : 4 * m * c * (κ 0 0 + κ 0 1) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hm) hc) h1
      exact (mul_eq_zero.mp em).resolve_left hne
    exact h1 (by rw [hk00, hk01, add_zero])
  · push Not at h1
    have h2 : κ 1 0 + κ 1 1 ≠ 0 := hκ.resolve_left (not_not.mpr h1)
    have ht0 := hquad 0 0 1 0
    have ht1 := hquad 0 0 1 1
    have ht2 := hquad 0 0 1 2
    simp only [neg_zero] at ht0 ht1 ht2
    rw [heval _ (hlow_ne 0 0 1 0), heval _ (hlow_ne 0 0 (-1) 0)] at ht0
    rw [heval _ (hlow_ne 0 0 1 1), heval _ (hlow_ne 0 0 (-1) 1)] at ht1
    rw [heval _ (hlow_ne 0 0 1 2), heval _ (hlow_ne 0 0 (-1) 2)] at ht2
    simp only [P, dProd, upVec, sTop, lowA_g06, lowB_g06, aForm, lamF, bil, linD,
      lowerVecVal, upLow, map_add, map_sub, map_mul, map_neg, eval_C, eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, mul_zero, sub_zero, zero_sub, add_zero, zero_add] at ht0 ht1 ht2
    have h2c : c * (1 - -1) ≠ 0 := by
      have : c * (1 - -1) = 2 * c := by ring
      rw [this]; exact mul_ne_zero two_ne_zero hc
    have h1c : c * (1 - 0) ≠ 0 := by simpa using hc
    have h3c : c * (0 - -1) ≠ 0 := by simpa using hc
    field_simp [hc, h2c, h1c, h3c] at ht0 ht1 ht2
    have hdiff : 8 * m * c * (κ 1 0 + κ 1 1) ^ 2 = 0 := by
      have h01 : κ 0 1 = -κ 0 0 := by linear_combination h1
      simp only [h01] at ht0 ht1 ht2
      linear_combination -ht0 + 2 * ht1 - ht2
    have hne : 8 * m * c * (κ 1 0 + κ 1 1) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hm) hc) (pow_ne_zero 2 h2)
    exact hne hdiff

end Action

/-! ## `SecondPairConstG06` and full `SecondPairConst` (O2F-86c) -/

/-- **O2F-86c, `g′ ≡ 0`, pattern `{1,2,3,6}` (Proposition 86.4)**, via 4-cube reversal to
`secondPairConstG04`. -/
theorem secondPairConstG06 [CharZero K] : SecondPairConstG06 (K := K) := by
  intro l μ κ J κt h1c h2 ha hb hf hP
  obtain ⟨hm0, hm1⟩ := h1c ⟨ha, hb⟩
  obtain ⟨h2a, -, h2c, h2d, -⟩ := h2
  have hl3 : l 3 = -l 2 := by linear_combination hf
  have hm3 : μ 3 = -μ 2 := by linear_combination h2c.mp hf
  have hc : l 2 ≠ 0 := fun h0 ↦ h2d.elim (· h0) (fun h' ↦ h' (by rw [hl3, h0, neg_zero]))
  have hm2 : μ 2 ≠ 0 := fun h0 ↦ hc (h2a.mpr h0)
  have hl : l = ![0, 0, l 2, -l 2] := by funext i; fin_cases i <;> simp [ha, hb, hl3]
  have hμ : μ = ![0, 0, μ 2, -μ 2] := by funext i; fin_cases i <;> simp [hm0, hm1, hm3]
  rw [hl, hμ] at hP
  rw [hl]
  by_cases hκ : κ 0 0 + κ 0 1 = 0 ∧ κ 1 0 + κ 1 1 = 0
  · right
    have h4 : TypeL ![0, 0, 0, -l 2] ![0, 0, 0] (revMat κ) :=
      typeL_g4 (neg_ne_zero.mpr hc) (by simp [revMat]; linear_combination hκ.1 + hκ.2)
        (by simp [revMat]; linear_combination -hκ.2)
    exact typeL_g06_of_revMat h4
  · have hκ' : κ 0 0 + κ 0 1 ≠ 0 ∨ κ 1 0 + κ 1 1 ≠ 0 := by
      by_contra h0; push Not at h0; exact hκ h0
    have hA0 := upperAV2_g06_ne_zero hc hm2 (J := J) (κt := κt) hκ'
    have hPrev := pairCons_rev3 hP hA0
    have hP4 : rename (rev3 : Fin 8 → Fin 8) (bRule ![0, 0, l 2, -l 2] ![0, 0, 0] κ) =
        bRule ![0, 0, 0, -l 2] ![0, 0, 0] (revMat κ) := rename_rev3_bRule_g06 (l 2) κ
    have hQ4 : rename (rev3 : Fin 8 → Fin 8)
        (X 7 * aForm ![0, 0, μ 2, -μ 2] 0 J + c0Z κt) =
        X 7 * aForm ![0, 0, 0, -μ 2] 0 (revMat J) + c0Z (revMat κt) := by
      rw [map_add, map_mul, rename_X, rename_rev3_aForm_g06, rename_rev3_c0Z]
      rfl
    rw [hP4, hQ4] at hPrev
    have h1c' : Pat1c ![0, 0, 0, -l 2] ![0, 0, 0, -μ 2] := fun _ ↦ ⟨rfl, rfl⟩
    have h2' : Pat2 ![0, 0, 0, -l 2] ![0, 0, 0, -μ 2] := by
      refine ⟨by simp, by simp [neg_ne_zero.mpr hc, neg_ne_zero.mpr hm2],
        by simp [neg_ne_zero.mpr hc, neg_ne_zero.mpr hm2], Or.inr (neg_ne_zero.mpr hc),
        Or.inr (neg_ne_zero.mpr hm2)⟩
    rcases secondPairConstG04 ![0, 0, 0, -l 2] ![0, 0, 0, -μ 2] (revMat κ) (revMat J) (revMat κt)
      h1c' h2' rfl rfl rfl hPrev with ht | hL4
    · exact Or.inl ((revMat_eq_zero_iff κt).mp ht)
    · exact Or.inr (typeL_g06_of_revMat hL4)

/-- **O2F-86c (closed)**: full `SecondPairConst` for all 20 constant-exit `Z_up` patterns. -/
theorem secondPairConst [CharZero K] : SecondPairConst (K := K) :=
  secondPairConst_of' secondPairConstG04 secondPairConstG06

end

end IntegrableSystems.CubeType.O2ConjS1
