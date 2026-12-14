/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotPrivateRootPair

/-!
# Factoring affine fibres at constant projective input roots

The polynomial factor extraction in the reviewed computation (star) of
§10.5. Infinity is represented by a constant homogeneous linear factor.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotInputRoots

open Function Finset MvPolynomial O2Direct OneSlotProjectiveFibres OneSlotPrivateRootPair

noncomputable section

variable {K : Type*} [Field K] {σ : Type*} [DecidableEq σ]

/-- The input linear factor vanishing at the specified projective point. -/
def inputLine (t : σ) : Option K → MvPolynomial σ K
  | none => 1
  | some a => X t - C a

/-- The coefficient left after removing a projective input root from an affine polynomial. -/
def remainder (t : σ) (R : MvPolynomial σ K) : Option K → MvPolynomial σ K
  | none => evalVarZero t R
  | some _ => pderiv t R

/-- The scalar Wronskian of the two normalized input linear forms. -/
def inputWronskian : Option K → Option K → K
  | none, none => 0
  | none, some _ => 1
  | some _, none => -1
  | some a, some b => b - a

theorem inputLine_ne_zero (t : σ) (e : Option K) : inputLine (K := K) t e ≠ 0 := by
  cases e with
  | none => exact one_ne_zero
  | some e =>
    intro hz
    have h := congrArg (pderiv t) hz
    simpa [inputLine] using h

theorem inputLine_free {j k : σ} (hjk : j ≠ k) (e : Option K) : j ∉ (inputLine (K := K) k e).vars := by
  cases e with
  | none => simp [inputLine]
  | some e =>
    intro h
    have hh := vars_sub_subset (X k : MvPolynomial σ K) h
    have he : j = k := by simpa using hh
    exact hjk he

theorem inputLine_second (t : σ) (e : Option K) : pderiv t (pderiv t (inputLine (K := K) t e)) = 0 := by
  cases e <;> simp [inputLine]

theorem inputWronskian_ne_zero {e f : Option K} (hef : e ≠ f) : inputWronskian e f ≠ 0 := by
  cases e <;> cases f <;> simp_all [inputWronskian, sub_ne_zero, ne_comm]

theorem input_wronskian (t : σ) (e f : Option K) :
    inputLine t e * pderiv t (inputLine t f) - inputLine t f * pderiv t (inputLine t e) =
      (C (inputWronskian e f) : MvPolynomial σ K) := by
  cases e <;> cases f <;> simp [inputLine, inputWronskian] <;> ring

/-- An affine polynomial with a projective input root has the corresponding linear factor. -/
theorem factor_at_root {R : MvPolynomial σ K} {t : σ} (hd : R.degreeOf t ≤ 1)
    {e : Option K} (he : RootAt R t e) : R = inputLine t e * remainder t R e := by
  cases e with
  | none =>
    change pderiv t R = 0 at he
    simpa only [inputLine, remainder, he, zero_mul, zero_add, one_mul] using
      eq_pderiv_mul_X_add_of_deg_le_one hd
  | some e =>
    change aeval (Function.update X t (C e)) R = 0 at he
    rw [OneSlotProjectiveFibres.eval_update_affine hd] at he
    dsimp only [inputLine, remainder]
    conv_lhs => rw [eq_pderiv_mul_X_add_of_deg_le_one hd]
    linear_combination he

theorem remainder_free {R : MvPolynomial σ K} {t : σ} (hd : R.degreeOf t ≤ 1) (e : Option K) :
    t ∉ (remainder t R e).vars := by
  cases e
  · exact notMem_vars_evalVarZero t R
  · exact notMem_vars_pderiv_of_deg_le_one hd

theorem remainder_free_other {R : MvPolynomial σ K} {j : σ} (hj : j ∉ R.vars) (k : σ) (e : Option K) :
    j ∉ (remainder k R e).vars := by
  cases e
  · exact fun h ↦ hj (vars_evalVarZero_subset k R h)
  · exact fun h ↦ hj (vars_pderiv_subset k R h)

theorem remainder_degree_le (R : MvPolynomial σ K) (j k : σ) (e : Option K) :
    (remainder j R e).degreeOf k ≤ R.degreeOf k := by
  cases e
  · exact evalVarZero_degree_le j k R
  · exact degreeOf_pderiv_le_self j k R

/-- Removing a nonzero factor free of the root coordinate preserves the projective root. -/
theorem root_of_mul_free {A B : MvPolynomial σ K} (hA : A ≠ 0) {t : σ} (ht : t ∉ A.vars)
    {e : Option K} (h : RootAt (A * B) t e) : RootAt B t e := by
  cases e with
  | none =>
    change pderiv t (A * B) = 0 at h
    rw [pderiv_mul, pderiv_eq_zero_of_notMem_vars ht, zero_mul, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left hA
  | some e =>
    change aeval (Function.update X t (C e)) (A * B) = 0 at h
    rw [map_mul, OneSlotProjectiveFibres.eval_update_of_free ht] at h
    exact (mul_eq_zero.mp h).resolve_left hA

/-- Two distinct input coordinates with supplied projective roots factor off simultaneously. -/
theorem two_root_factors {R : MvPolynomial σ K} (hR : R ≠ 0) {j k : σ} (hjk : j ≠ k)
    (hj : R.degreeOf j ≤ 1) (hk : R.degreeOf k ≤ 1)
    {e f : Option K} (he : RootAt R j e) (hf : RootAt R k f) :
    ∃ H : MvPolynomial σ K, H ≠ 0 ∧ j ∉ H.vars ∧ k ∉ H.vars ∧
      R = inputLine j e * inputLine k f * H := by
  have h1 := factor_at_root hj he
  have h2 : RootAt (remainder j R e) k f := by
    rw [h1] at hf
    exact root_of_mul_free (inputLine_ne_zero j e) (inputLine_free hjk.symm e) hf
  have h3 := factor_at_root ((remainder_degree_le R j k e).trans hk) h2
  refine ⟨remainder k (remainder j R e) f, ?_,
    remainder_free_other (remainder_free hj e) k f,
    remainder_free ((remainder_degree_le R j k e).trans hk) f, ?_⟩
  · intro hz
    apply hR
    calc
      R = inputLine j e * remainder j R e := h1
      _ = inputLine j e * (inputLine k f * remainder k (remainder j R e) f)  := by conv_lhs => rw [h3]
      _ = 0 := by rw [hz, mul_zero, mul_zero]
  · calc
      R = inputLine j e * remainder j R e := h1
      _ = _ := by
        conv_lhs => rw [h3]
        ring

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotInputRoots
