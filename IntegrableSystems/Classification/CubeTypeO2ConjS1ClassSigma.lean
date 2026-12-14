module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1ClassAllPairs
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S16Sigma

/-!
# `σ₂` direction-reversal symmetry for `Thm55Excl` class representatives (`ClassSigma`)

The 4-cube direction reversal `tauRev = ![0, 4, 3, 2, 1, 10, 9, 7, 8, 6, 5]` (swapping
directions `1 ↔ 4` and `2 ↔ 3`) induces `σ₂ = Symmetry.gen 2` (`1 ↔ 3`, `4 ↔ 6`) on every
lower cube (`c ↦ 3 - c`) and every upper cube (`i ↦ 3 - i`). Consequently:

* `pairConsAll_sigma2_bRule`: `∀ i j, crossPolyV2 (tab (bRule l e κ)) (tab (bRule l' e' κ')) i j = 0`
  implies the same after `rename σ₂`.
* `rename_sigma2_bRule`: explicit formula for `rename σ₂ (bRule l e κ)` as a `bRule`.
* `classRep_16x1236_of_34x1234`: derives `ClassRep ![0, 1, 1, -1] ![0, 0, 1, -1]` from
  `ClassRep ![1, -1, 0, 1] ![0, 0, 0, 1]`.
* `classRep_16x16_of_34x34`: derives `ClassRep ![0, 1, 1, -1] ![0, 1, 1, -1]` from
  `ClassRep ![1, -1, 0, 1] ![1, -1, 0, 1]`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2PairTable O2PairTower O2Thm12Pair
open SymmetricOctic (lowerVecVal)

noncomputable section

variable {K : Type*} [Field K]

local notation "σ₂" => Symmetry.gen 2

/-- 4-cube direction reversal `(1 ↔ 4, 2 ↔ 3)` on `Fin 11`. -/
private def tauRev : Fin 11 → Fin 11 := ![0, 4, 3, 2, 1, 10, 9, 7, 8, 6, 5]

/-- Face reversal `i ↦ 3 - i` on `Fin 4`. -/
private def faceRev : Fin 4 → Fin 4 := ![3, 2, 1, 0]

private theorem sigma2_sq (v : Fin 8) : σ₂ (σ₂ v) = v := by
  fin_cases v <;> decide

private theorem tauRev_sq (k : Fin 11) : tauRev (tauRev k) = k := by
  fin_cases k <;> decide

private theorem eval_rename_sigma2_lowerVecVal (P : MvPolynomial (Fin 8) K) (z : Fin 11 → K)
    (c : K) (ℓ : Fin 4) :
    evalP (rename σ₂ P) (lowerVecVal z c ℓ) = evalP P (lowerVecVal (z ∘ tauRev) c (faceRev ℓ)) := by
  simp only [evalP, eval_rename]
  refine congrArg (fun f ↦ eval f P) (funext fun v ↦ ?_)
  fin_cases ℓ <;> fin_cases v <;> rfl

private theorem lowB_rename_sigma2 (P : MvPolynomial (Fin 8) K) (z : Fin 11 → K) (ℓ : Fin 4) :
    lowB (evalP (rename σ₂ P)) z ℓ = lowB (evalP P) (z ∘ tauRev) (faceRev ℓ) :=
  eval_rename_sigma2_lowerVecVal P z 0 ℓ

private theorem lowA_rename_sigma2 (P : MvPolynomial (Fin 8) K) (z : Fin 11 → K) (ℓ : Fin 4) :
    lowA (evalP (rename σ₂ P)) z ℓ = lowA (evalP P) (z ∘ tauRev) (faceRev ℓ) := by
  simp only [lowA, eval_rename_sigma2_lowerVecVal]

private theorem sTop_rename_sigma2 (P : MvPolynomial (Fin 8) K) (z : Fin 11 → K) (ℓ : Fin 4) :
    sTop (evalP (rename σ₂ P)) z ℓ = sTop (evalP P) (z ∘ tauRev) (faceRev ℓ) := by
  simp only [sTop, lowB_rename_sigma2, lowA_rename_sigma2]

private theorem dProd_rename_sigma2 (P : MvPolynomial (Fin 8) K) (z : Fin 11 → K) (i : Fin 4) :
    dProd (evalP (rename σ₂ P)) z i = dProd (evalP P) (z ∘ tauRev) (faceRev i) := by
  fin_cases i <;> simp [dProd, upLow, faceRev, lowA_rename_sigma2] <;> ring

private theorem eval_rename_sigma2_upVec (Plo Pup : MvPolynomial (Fin 8) K) (z : Fin 11 → K)
    (i : Fin 4) (c : K) :
    evalP (rename σ₂ Pup) (upVec (evalP (rename σ₂ Plo)) z i c) =
      evalP Pup (upVec (evalP Plo) (z ∘ tauRev) (faceRev i) c) := by
  simp only [evalP, eval_rename]
  refine congrArg (fun f ↦ eval f Pup) (funext fun v ↦ ?_)
  fin_cases i <;> fin_cases v <;>
    simp [upVec, upLow, faceRev, tauRev, sTop_rename_sigma2,
      show σ₂ 0 = 0 from rfl, show σ₂ 1 = 3 from rfl, show σ₂ 2 = 2 from rfl,
      show σ₂ 3 = 1 from rfl, show σ₂ 4 = 6 from rfl, show σ₂ 5 = 5 from rfl,
      show σ₂ 6 = 4 from rfl, show σ₂ 7 = 7 from rfl]

private theorem multiAffine_rename_sigma2 {P : MvPolynomial (Fin 8) K}
    (hP : MultiAffine (evalP P)) : MultiAffine (evalP (rename σ₂ P)) := by
  intro f i y
  simp only [evalP, eval_rename]
  have hupd : ∀ (a : K), Function.update f i a ∘ σ₂ = Function.update (f ∘ σ₂) (σ₂ i) a := fun a ↦ by
    funext v; simp only [Function.comp_apply]
    by_cases h : σ₂ v = i
    · have hv : v = σ₂ i := by rw [← h, sigma2_sq]
      rw [h, hv, Function.update_self, Function.update_self]
    · have hv : v ≠ σ₂ i := fun e ↦ h (by rw [e, sigma2_sq])
      rw [Function.update_of_ne h, Function.update_of_ne hv]; rfl
  rw [hupd y, hupd 0, hupd 1]
  exact hP (f ∘ σ₂) (σ₂ i) y

/-- **`σ₂` preserves `PairConsAll` for `bRule` pairs** (characteristic zero). -/
theorem pairConsAll_sigma2_bRule [CharZero K] {l l' : Fin 4 → K} (hl : l ≠ 0)
    {e e' : Fin 3 → K} {κ κ' : Fin 2 → Fin 2 → K}
    (h : ∀ i j, crossPolyV2 (tab (bRule l e κ)) (tab (bRule l' e' κ')) i j = 0) (i j : Fin 4) :
    crossPolyV2 (tab (rename σ₂ (bRule l e κ))) (tab (rename σ₂ (bRule l' e' κ'))) i j = 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  set Plo := bRule l e κ
  set Pup := bRule l' e' κ'
  have hQl : MultiAffine (evalP Plo) := multiAffine_bRule l e κ
  have hQu : MultiAffine (evalP Pup) := multiAffine_bRule l' e' κ'
  have hQl' : MultiAffine (evalP (rename σ₂ Plo)) := multiAffine_rename_sigma2 hQl
  have hQu' : MultiAffine (evalP (rename σ₂ Pup)) := multiAffine_rename_sigma2 hQu
  let lowP : Fin 4 → MvPolynomial (Fin 11) K := fun c ↦
    C (l 0) * (X (tauRev (lowerVecVal (fun k : Fin 11 ↦ k) 0 (faceRev c) 1)) -
      X (tauRev (lowerVecVal (fun k : Fin 11 ↦ k) 0 (faceRev c) 3))) +
    C (l 1) * (X (tauRev (lowerVecVal (fun k : Fin 11 ↦ k) 0 (faceRev c) 2)) -
      X (tauRev (lowerVecVal (fun k : Fin 11 ↦ k) 0 (faceRev c) 3))) +
    C (l 2) * (X (tauRev (lowerVecVal (fun k : Fin 11 ↦ k) 0 (faceRev c) 4)) -
      X (tauRev (lowerVecVal (fun k : Fin 11 ↦ k) 0 (faceRev c) 6))) +
    C (l 3) * (X (tauRev (lowerVecVal (fun k : Fin 11 ↦ k) 0 (faceRev c) 5)) -
      X (tauRev (lowerVecVal (fun k : Fin 11 ↦ k) 0 (faceRev c) 6)))
  have hev_low : ∀ (z : Fin 11 → K) (c : Fin 4),
      eval z (lowP c) = lowA (evalP (rename σ₂ Plo)) z c := fun z c ↦ by
    rw [lowA_rename_sigma2, lowA_bRule]
    fin_cases c <;> simp [lowP, lowerVecVal, faceRev, tauRev]
  have hlow_ne : ∀ c : Fin 4, lowP c ≠ 0 := by
    intro c h0
    apply hl
    have hev0 : ∀ z : Fin 11 → K, lowA (evalP Plo) z (faceRev c) = 0 := fun z ↦ by
      have hz := congrArg (eval (z ∘ tauRev)) h0
      rw [map_zero, hev_low, lowA_rename_sigma2] at hz
      have hcomp : (z ∘ tauRev) ∘ tauRev = z := funext fun k ↦ by simp [tauRev_sq]
      rwa [hcomp] at hz
    funext idx
    have hpt : ∀ (k : Fin 11), lowA (evalP Plo) (Pi.single k 1) (faceRev c) = 0 := fun k ↦ hev0 _
    fin_cases c <;> fin_cases idx
    all_goals first
      | (have := hpt 1; simp [Plo, lowA_bRule, lowerVecVal, faceRev, Pi.single_apply] at this; exact this)
      | (have := hpt 2; simp [Plo, lowA_bRule, lowerVecVal, faceRev, Pi.single_apply] at this; exact this)
      | (have := hpt 3; simp [Plo, lowA_bRule, lowerVecVal, faceRev, Pi.single_apply] at this; exact this)
      | (have := hpt 5; simp [Plo, lowA_bRule, lowerVecVal, faceRev, Pi.single_apply] at this; exact this)
      | (have := hpt 6; simp [Plo, lowA_bRule, lowerVecVal, faceRev, Pi.single_apply] at this; exact this)
      | (have := hpt 7; simp [Plo, lowA_bRule, lowerVecVal, faceRev, Pi.single_apply] at this; exact this)
      | (have := hpt 8; simp [Plo, lowA_bRule, lowerVecVal, faceRev, Pi.single_apply] at this; exact this)
      | (have := hpt 9; simp [Plo, lowA_bRule, lowerVecVal, faceRev, Pi.single_apply] at this; exact this)
  set G : MvPolynomial (Fin 11) K := lowP 0 * lowP 1 * lowP 2 * lowP 3
  have hG : G ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (hlow_ne 0) (hlow_ne 1)) (hlow_ne 2)) (hlow_ne 3)
  have hprod : G * crossPolyV2 (tab (rename σ₂ Plo)) (tab (rename σ₂ Pup)) i j = 0 := by
    apply MvPolynomial.funext; intro z
    rw [map_mul, map_zero]
    by_cases hGz : eval z G = 0
    · rw [hGz, zero_mul]
    · have hne : ∀ c : Fin 4, lowA (evalP (rename σ₂ Plo)) z c ≠ 0 := fun c ↦ by
        rw [← hev_low z c]
        match c with
        | 0 => exact fun h0 ↦ hGz (by simp [G, map_mul, h0])
        | 1 => exact fun h0 ↦ hGz (by simp [G, map_mul, h0])
        | 2 => exact fun h0 ↦ hGz (by simp [G, map_mul, h0])
        | 3 => exact fun h0 ↦ hGz (by simp [G, map_mul, h0])
      have hne' : ∀ c : Fin 4, lowA (evalP Plo) (z ∘ tauRev) c ≠ 0 := fun c ↦ by
        have := hne (faceRev c)
        rw [lowA_rename_sigma2] at this
        have hfr : faceRev (faceRev c) = c := by fin_cases c <;> rfl
        rwa [hfr] at this
      have hev1 := eval_crossPolyV2_tab hQl' hQu' z i j (fun k ↦ hne _) (fun k ↦ hne _)
      have hev2 := eval_crossPolyV2_tab hQl hQu (z ∘ tauRev) (faceRev i) (faceRev j)
        (fun k ↦ hne' _) (fun k ↦ hne' _)
      have hzero : eval (z ∘ tauRev) (crossPolyV2 (tab Plo) (tab Pup) (faceRev i) (faceRev j)) = 0 := by
        rw [h (faceRev i) (faceRev j), map_zero]
      rw [show (fun S ↦ evalP (rename σ₂ Plo) (boolVec S)) = tab (rename σ₂ Plo) from rfl,
        show (fun S ↦ evalP (rename σ₂ Pup) (boolVec S)) = tab (rename σ₂ Pup) from rfl] at hev1
      rw [show (fun S ↦ evalP Plo (boolVec S)) = tab Plo from rfl,
        show (fun S ↦ evalP Pup (boolVec S)) = tab Pup from rfl] at hev2
      rw [hev1, dProd_rename_sigma2, dProd_rename_sigma2, eval_rename_sigma2_upVec,
        eval_rename_sigma2_upVec, eval_rename_sigma2_upVec, eval_rename_sigma2_upVec,
        ← hev2, hzero, mul_zero]
  exact (mul_eq_zero.mp hprod).resolve_left hG

/-- Explicit formula for `rename σ₂ (bRule l e κ)`. -/
theorem rename_sigma2_bRule [CharZero K] (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) :
    rename σ₂ (bRule l e κ) =
      bRule ![-l 0 - l 1, l 1, -l 2 - l 3, l 3] e
        ![![e 1 * l 2 + e 1 * l 3 + e 2 * l 0 + e 2 * l 1 + κ 0 0 + κ 0 1 + κ 1 0 + κ 1 1,
            -e 1 * l 3 - κ 0 1 - κ 1 1],
          ![-e 2 * l 1 - κ 1 0 - κ 1 1, κ 1 1]] := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  apply MvPolynomial.funext; intro x
  rw [eval_rename]
  simp only [bRule, map_add, map_sub, map_mul, eval_X, eval_C, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    show σ₂ 0 = 0 from rfl, show σ₂ 1 = 3 from rfl, show σ₂ 2 = 2 from rfl,
    show σ₂ 3 = 1 from rfl, show σ₂ 4 = 6 from rfl, show σ₂ 5 = 5 from rfl,
    show σ₂ 6 = 4 from rfl, show σ₂ 7 = 7 from rfl]
  ring

/-- Negating `bRule` negates `l` and `κ` while preserving `e`. -/
theorem neg_bRule [CharZero K] (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) :
    C (-1 : K) * bRule l e κ = bRule (fun i ↦ -l i) e (fun i j ↦ -κ i j) := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  apply MvPolynomial.funext; intro x
  simp only [bRule, map_add, map_sub, map_mul, eval_X, eval_C]
  ring

private theorem pairCons_neg_neg {Plo Pup : MvPolynomial (Fin 8) K}
    (h : PairCons Plo Pup) : PairCons (C (-1 : K) * Plo) (C (-1 : K) * Pup) := by
  intro j
  have h1 : tab (C (-1 : K) * Plo) = fun S ↦ (-1 : K) * tab Plo S := by
    funext S; simp [tab]
  have h2 : tab (C (-1 : K) * Pup) = fun S ↦ (-1 : K) * tab Pup S := by
    funext S; simp [tab]
  rw [h1, h2, O2ConjSInfra.crossPolyV2_smul, h j, mul_zero]

private theorem rename_sigma2_lamLin [CharZero K] (l : Fin 4 → K) :
    rename σ₂ (lamLin l) = lamLin ![-l 0 - l 1, l 1, -l 2 - l 3, l 3] := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  apply MvPolynomial.funext; intro x
  rw [eval_rename]
  simp only [lamLin, map_add, map_sub, map_mul, eval_X, eval_C, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    show σ₂ 1 = 3 from rfl, show σ₂ 2 = 2 from rfl, show σ₂ 3 = 1 from rfl,
    show σ₂ 4 = 6 from rfl, show σ₂ 5 = 5 from rfl, show σ₂ 6 = 4 from rfl]
  ring

/-- Derive `ClassRep` for `(16, 1236)` directly from `(34, 1234)` via `σ₂` direction reversal. -/
theorem classRep_16x1236_of_34x1234 [CharZero K]
    (h34 : ClassRep (K := K) ![1, -1, 0, 1] ![0, 0, 0, 1]) :
    ClassRep (K := K) ![0, 1, 1, -1] ![0, 0, 1, -1] := by
  intro e e' κ κ' h
  rcases class16x1236_allPairs_or_L h with hAll | hL
  swap
  · exact Or.inr hL
  have hl0 : (![0, 1, 1, -1] : Fin 4 → K) ≠ 0 := fun h0 ↦ by simpa using congrFun h0 1
  have hSig : PairCons (rename σ₂ (bRule ![0, 1, 1, -1] e κ)) (rename σ₂ (bRule ![0, 0, 1, -1] e' κ')) :=
    fun j ↦ pairConsAll_sigma2_bRule hl0 hAll 0 j
  have hNeg := pairCons_neg_neg hSig
  have hL1 : (fun i ↦ -((![-(0 : K) - 1, 1, -1 - (-1), -1] : Fin 4 → K) i)) = ![1, -1, 0, 1] := by
    funext i; fin_cases i <;> simp
  have hL2 : (fun i ↦ -((![-(0 : K) - 0, 0, -1 - (-1), -1] : Fin 4 → K) i)) = ![0, 0, 0, 1] := by
    funext i; fin_cases i <;> simp
  have hrew1 : C (-1 : K) * rename σ₂ (bRule ![0, 1, 1, -1] e κ) =
      bRule ![1, -1, 0, 1] e
        (fun i j ↦ -((![![e 1 * 1 + e 1 * (-1) + e 2 * 0 + e 2 * 1 + κ 0 0 + κ 0 1 + κ 1 0 + κ 1 1,
            -e 1 * (-1) - κ 0 1 - κ 1 1], ![-e 2 * 1 - κ 1 0 - κ 1 1, κ 1 1]] : Fin 2 → Fin 2 → K) i j)) := by
    rw [rename_sigma2_bRule, neg_bRule]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hL1]
  have hrew2 : C (-1 : K) * rename σ₂ (bRule ![0, 0, 1, -1] e' κ') =
      bRule ![0, 0, 0, 1] e'
        (fun i j ↦ -((![![e' 1 * 1 + e' 1 * (-1) + e' 2 * 0 + e' 2 * 0 + κ' 0 0 + κ' 0 1 + κ' 1 0 + κ' 1 1,
            -e' 1 * (-1) - κ' 0 1 - κ' 1 1], ![-e' 2 * 0 - κ' 1 0 - κ' 1 1, κ' 1 1]] : Fin 2 → Fin 2 → K) i j)) := by
    rw [rename_sigma2_bRule, neg_bRule]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hL2]
  rw [hrew1, hrew2] at hNeg
  rcases h34 _ _ _ _ hNeg with ⟨he', hk'⟩ | ⟨ℓ, _, hℓ⟩
  · left
    refine ⟨he', funext fun i ↦ funext fun j ↦ ?_⟩
    have h00 := congrFun (congrFun hk' 0) 0
    have h01 := congrFun (congrFun hk' 0) 1
    have h10 := congrFun (congrFun hk' 1) 0
    have h11 := congrFun (congrFun hk' 1) 1
    have he1 : e' 1 = 0 := congrFun he' 1
    have he2 : e' 2 = 0 := congrFun he' 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply, he1, he2,
      zero_mul, mul_zero, add_zero, zero_add, neg_zero] at h00 h01 h10 h11
    have c11 : κ' 1 1 = 0 := by linear_combination -h11
    have c01 : κ' 0 1 = 0 := by linear_combination h01 - c11
    have c10 : κ' 1 0 = 0 := by linear_combination h10 - c11
    have c00 : κ' 0 0 = 0 := by linear_combination -h00 - c01 - c10 - c11
    fin_cases i <;> fin_cases j <;> simp [c00, c01, c10, c11]
  · right
    have hback : bRule ![0, 1, 1, -1] e κ = lamLin ![0, 1, 1, -1] * rename σ₂ ℓ := by
      have h1 := congrArg (fun P ↦ C (-1 : K) * rename σ₂ P) (hrew1.trans hℓ)
      have hinv : C (-1 : K) * rename σ₂ (C (-1 : K) * rename σ₂ (bRule ![0, 1, 1, -1] e κ)) =
          bRule ![0, 1, 1, -1] e κ := by
        rw [map_mul, rename_C, rename_rename]
        have hsq : σ₂ ∘ σ₂ = id := funext sigma2_sq
        rw [hsq, rename_id, ← mul_assoc, ← C_mul]
        norm_num
      rw [hinv, map_mul, rename_sigma2_lamLin] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
      have hlam : lamLin ![-1 - (-1 : K), -1, -0 - 1, 1] = C (-1 : K) * lamLin ![0, 1, 1, -1] := by
        have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
        apply MvPolynomial.funext; intro x
        simp only [lamLin, map_add, map_sub, map_mul, eval_X, eval_C,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      rw [hlam] at h1
      have h11 : (C (-1 : K) : MvPolynomial (Fin 8) K) * C (-1 : K) = 1 := by rw [← C_mul]; norm_num
      rw [h1]; linear_combination (lamLin ![0, 1, 1, -1] * rename σ₂ ℓ) * h11
    exact ⟨_, deg_of_bRule_eq hl0 hback, hback⟩

/-- Derive `ClassRep` for `(16, 16)` directly from `(34, 34)` via `σ₂` direction reversal. -/
theorem classRep_16x16_of_34x34 [CharZero K]
    (h34 : ClassRep (K := K) ![1, -1, 0, 1] ![1, -1, 0, 1]) :
    ClassRep (K := K) ![0, 1, 1, -1] ![0, 1, 1, -1] := by
  intro e e' κ κ' h
  have hAll := class16x16_allPairs h
  have hl0 : (![0, 1, 1, -1] : Fin 4 → K) ≠ 0 := fun h0 ↦ by simpa using congrFun h0 1
  have hSig : PairCons (rename σ₂ (bRule ![0, 1, 1, -1] e κ)) (rename σ₂ (bRule ![0, 1, 1, -1] e' κ')) :=
    fun j ↦ pairConsAll_sigma2_bRule hl0 hAll 0 j
  have hNeg := pairCons_neg_neg hSig
  have hL1 : (fun i ↦ -((![-(0 : K) - 1, 1, -1 - (-1), -1] : Fin 4 → K) i)) = ![1, -1, 0, 1] := by
    funext i; fin_cases i <;> simp
  have hrew : ∀ (ee : Fin 3 → K) (kk : Fin 2 → Fin 2 → K),
      C (-1 : K) * rename σ₂ (bRule ![0, 1, 1, -1] ee kk) =
      bRule ![1, -1, 0, 1] ee
        (fun i j ↦ -((![![ee 1 * 1 + ee 1 * (-1) + ee 2 * 0 + ee 2 * 1 + kk 0 0 + kk 0 1 + kk 1 0 + kk 1 1,
            -ee 1 * (-1) - kk 0 1 - kk 1 1], ![-ee 2 * 1 - kk 1 0 - kk 1 1, kk 1 1]] : Fin 2 → Fin 2 → K) i j)) := by
    intro ee kk; rw [rename_sigma2_bRule, neg_bRule]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hL1]
  rw [hrew e κ, hrew e' κ'] at hNeg
  rcases h34 _ _ _ _ hNeg with ⟨he', hk'⟩ | ⟨ℓ, _, hℓ⟩
  · left
    refine ⟨he', funext fun i ↦ funext fun j ↦ ?_⟩
    have h00 := congrFun (congrFun hk' 0) 0
    have h01 := congrFun (congrFun hk' 0) 1
    have h10 := congrFun (congrFun hk' 1) 0
    have h11 := congrFun (congrFun hk' 1) 1
    have he1 : e' 1 = 0 := congrFun he' 1
    have he2 : e' 2 = 0 := congrFun he' 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply, he1, he2,
      zero_mul, mul_zero, add_zero, zero_add, neg_zero] at h00 h01 h10 h11
    have c11 : κ' 1 1 = 0 := by linear_combination -h11
    have c01 : κ' 0 1 = 0 := by linear_combination h01 - c11
    have c10 : κ' 1 0 = 0 := by linear_combination h10 - c11
    have c00 : κ' 0 0 = 0 := by linear_combination -h00 - c01 - c10 - c11
    fin_cases i <;> fin_cases j <;> simp [c00, c01, c10, c11]
  · right
    have hback : bRule ![0, 1, 1, -1] e κ = lamLin ![0, 1, 1, -1] * rename σ₂ ℓ := by
      have h1 := congrArg (fun P ↦ C (-1 : K) * rename σ₂ P) ((hrew e κ).trans hℓ)
      have hinv : C (-1 : K) * rename σ₂ (C (-1 : K) * rename σ₂ (bRule ![0, 1, 1, -1] e κ)) =
          bRule ![0, 1, 1, -1] e κ := by
        rw [map_mul, rename_C, rename_rename]
        have hsq : σ₂ ∘ σ₂ = id := funext sigma2_sq
        rw [hsq, rename_id, ← mul_assoc, ← C_mul]
        norm_num
      rw [hinv, map_mul, rename_sigma2_lamLin] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
      have hlam : lamLin ![-1 - (-1 : K), -1, -0 - 1, 1] = C (-1 : K) * lamLin ![0, 1, 1, -1] := by
        have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
        apply MvPolynomial.funext; intro x
        simp only [lamLin, map_add, map_sub, map_mul, eval_X, eval_C,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      rw [hlam] at h1
      have h11 : (C (-1 : K) : MvPolynomial (Fin 8) K) * C (-1 : K) = 1 := by rw [← C_mul]; norm_num
      rw [h1]; linear_combination (lamLin ![0, 1, 1, -1] * rename σ₂ ℓ) * h11
    exact ⟨_, deg_of_bRule_eq hl0 hback, hback⟩

end

end IntegrableSystems.CubeType.O2ConjS1
