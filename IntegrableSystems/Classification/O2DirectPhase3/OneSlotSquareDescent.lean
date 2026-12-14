/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotFactors
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Descending the square identities to one-coordinate factors

Algebra for the reviewed relations (S), dossier §10.3. Integral closure
descends a rational square to a polynomial square; specialization at a
nonvanishing point then separates one-coordinate factors.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotSquareDescent

open Function Finset MvPolynomial O2Direct

noncomputable section

variable {K : Type*} [Field K] {σ : Type*}

/-- A polynomial which is a square in the rational function field is already a polynomial square. -/
theorem isSquare_of_toRat_isSquare {P : MvPolynomial σ K}
    (h : IsSquare (toRat P)) : IsSquare P := by
  classical
  obtain ⟨r, hr⟩ := h
  have hi : IsIntegral (MvPolynomial σ K) (r ^ 2) := by
    rw [pow_two, ← hr]
    exact isIntegral_algebraMap
  obtain ⟨Q, hQ⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (by decide : 0 < 2) hi
  refine ⟨Q, toRat_injective ?_⟩
  simpa only [map_mul, hQ] using hr

/-- A nonzero polynomial over an infinite field has a nonvanishing point. -/
theorem exists_nonzero_eval [Infinite K] {P : MvPolynomial σ K} (hP : P ≠ 0) :
    ∃ x : σ → K, eval x P ≠ 0 := by
  by_contra h
  push Not at h
  apply hP
  exact MvPolynomial.funext (fun x ↦ by simpa using h x)

/-- Retain one coordinate and specialize all the others to field constants. -/
def retain [DecidableEq σ] (j : σ) (x : σ → K) :
    MvPolynomial σ K →ₐ[K] MvPolynomial (Fin 1) K :=
  aeval (fun i ↦ if i = j then X 0 else C (x i))

/-- A factor omitting the retained coordinate specializes to its scalar value. -/
theorem retain_free [DecidableEq σ] (j : σ) (x : σ → K)
    {P : MvPolynomial σ K} (hP : j ∉ P.vars) : retain j x P = C (eval x P) := by
  calc
    _ = aeval (fun i ↦ C (x i)) P := by
      apply aeval_congr_vars
      intro i hi
      simp only [ite_eq_right_iff]
      intro he
      exact (hP (he ▸ hi)).elim
    _ = C (eval x P) := by
      clear hP
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp => simp only [map_mul, aeval_X, eval_X, hp]

/-- A polynomial in the retained coordinate survives unchanged. -/
theorem retain_single [DecidableEq σ] (j : σ) (x : σ → K)
    (p : MvPolynomial (Fin 1) K) : retain j x (rename (fun _ ↦ j) p) = p := by
  simp only [retain, aeval_rename, Function.comp_def, ite_true]
  have hf : (fun _ : Fin 1 ↦ (X 0 : MvPolynomial (Fin 1) K)) = X := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    simp [hi]
  rw [hf, aeval_X_left_apply]

/-- A square separated into one-coordinate and omitted-coordinate factors has a square first factor. -/
theorem isSquare_single_factor [DecidableEq σ] [Infinite K] [IsAlgClosed K]
    (j : σ) {p : MvPolynomial (Fin 1) K} {G : MvPolynomial σ K}
    (hG : G ≠ 0) (hfree : j ∉ G.vars)
    (h : IsSquare (rename (fun _ ↦ j) p * G)) : IsSquare p := by
  obtain ⟨x, hx⟩ := exists_nonzero_eval hG
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_eq_mul_self (eval x G)
  have ha0 : a ≠ 0 := by intro hz; simp [hz] at ha; exact hx ha
  obtain ⟨H, hH⟩ := h
  have he := congrArg (retain j x) hH
  rw [map_mul, retain_single, retain_free j x hfree, map_mul, ha] at he
  refine ⟨C a⁻¹ * retain j x H, ?_⟩
  have hc : (C a : MvPolynomial (Fin 1) K) ≠ 0 := C_ne_zero.mpr ha0
  have hinv : (C a * C a⁻¹ : MvPolynomial (Fin 1) K) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ ha0, map_one]
  apply mul_right_cancel₀ (mul_ne_zero hc hc)
  rw [map_mul] at he
  calc
    p * (C a * C a) = retain j x H * retain j x H := he
    _ = (C a⁻¹ * retain j x H) * (C a⁻¹ * retain j x H) * (C a * C a) := by
      linear_combination -(retain j x H * retain j x H * (C a * C a⁻¹ + 1)) * hinv

/-- A cleared square ratio yields a square product in the rational function field. -/
theorem isSquare_product_of_ratio {F : Type*} [Field F] {A B U V : F}
    (hV : V ≠ 0) (h : U ^ 2 * B = V ^ 2 * A) : IsSquare (A * B) := by
  refine ⟨U * B / V, ?_⟩
  apply (mul_right_cancel₀ (pow_ne_zero 2 hV))
  field_simp
  linear_combination -B * h

/-- Every factor of a square product in distinct coordinates is a one-variable square. -/
theorem isSquare_factor_of_product [DecidableEq σ] [Infinite K] [IsAlgClosed K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → σ) (hv : Injective v)
    {p : ι → MvPolynomial (Fin 1) K} (hp : ∀ i, p i ≠ 0)
    (h : IsSquare (∏ i, rename (fun _ : Fin 1 ↦ v i) (p i))) (i : ι) : IsSquare (p i) := by
  let F := fun k ↦ rename (fun _ : Fin 1 ↦ v k) (p k)
  let G := ∏ k ∈ univ.erase i, F k
  have hFn (k : ι) : F k ≠ 0 := by
    intro hz
    exact hp k (rename_injective _ (fun _ _ _ ↦ Subsingleton.elim _ _) (by simpa using hz))
  have hG : G ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun k _ ↦ hFn k)
  have hfree : v i ∉ G.vars := by
    intro hm
    obtain ⟨k, hk, hki⟩ := mem_biUnion.mp (vars_prod F hm)
    obtain ⟨_, _, he⟩ := mem_image.mp (vars_rename (fun _ : Fin 1 ↦ v k) (p k) hki)
    exact (mem_erase.mp hk).1 (hv he)
  apply isSquare_single_factor (v i) hG hfree
  simpa only [F, G, mul_prod_erase univ F (mem_univ i)] using h

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotSquareDescent
