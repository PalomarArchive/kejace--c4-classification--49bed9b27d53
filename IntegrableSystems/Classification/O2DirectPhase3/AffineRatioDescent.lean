/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.IndependentFieldIntersection
public import IntegrableSystems.Classification.O2DirectPhase3.NoE3Pull

/-!
# Removing one input from an affine rational value

For two polynomials affine in one input, a zero evaluated Wronskian
makes their quotient a ratio of coefficients. All other evaluated inputs
may lie in an arbitrary intermediate field. The surviving denominator
is explicit, and the proof does not assume a nonzero affine slope.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.AffineRatioDescent

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.O2Direct

noncomputable section

variable {K L σ : Type*} [Field K] [Field L] [Algebra K L]

/-- Polynomial evaluation stays in an intermediate field if its active
inputs do. Inputs outside the support impose no condition. -/
theorem aeval_mem_of_vars (F : IntermediateField K L) (g : σ → L)
    (p : MvPolynomial σ K) (hg : ∀ i ∈ p.vars, g i ∈ F) : aeval g p ∈ F := by
  classical
  rw [aeval_def, eval₂_eq]
  refine F.sum_mem fun d hd ↦ F.mul_mem (F.algebraMap_mem _) ?_
  exact F.prod_mem fun i hi ↦ F.toSubalgebra.pow_mem (hg i ((mem_vars_iff_mem_support i).mpr
    ⟨d, hd, hi⟩)) (d i)

/-- A zero affine Wronskian removes its input from the evaluated quotient. -/
theorem ratio_mem_of_wronskian_zero [DecidableEq σ]
    (F : IntermediateField K L) (g : σ → L) (j : σ)
    (A B : MvPolynomial σ K) (hA : A.degreeOf j ≤ 1) (hB : B.degreeOf j ≤ 1)
    (hg : ∀ i, i ≠ j → g i ∈ F) (ha : aeval g A ≠ 0)
    (hw : aeval g (A * pderiv j B - B * pderiv j A) = 0) :
    -aeval g B / aeval g A ∈ F := by
  have ha0 : aeval g (evalVarZero j A) ∈ F :=
    aeval_mem_of_vars F g _ (fun i hi ↦ hg i (fun he ↦
      notMem_vars_evalVarZero j A (he ▸ hi)))
  have hb0 : aeval g (evalVarZero j B) ∈ F :=
    aeval_mem_of_vars F g _ (fun i hi ↦ hg i (fun he ↦
      notMem_vars_evalVarZero j B (he ▸ hi)))
  have ha1 : aeval g (pderiv j A) ∈ F :=
    aeval_mem_of_vars F g _ (fun i hi ↦ hg i (fun he ↦
      notMem_vars_pderiv_of_deg_le_one hA (he ▸ hi)))
  have hb1 : aeval g (pderiv j B) ∈ F :=
    aeval_mem_of_vars F g _ (fun i hi ↦ hg i (fun he ↦
      notMem_vars_pderiv_of_deg_le_one hB (he ▸ hi)))
  simp only [map_sub, map_mul] at hw
  by_cases h1 : aeval g (pderiv j A) = 0
  · have hb1z : aeval g (pderiv j B) = 0 := by
      rw [h1, mul_zero, sub_zero] at hw
      exact (mul_eq_zero.mp hw).resolve_left ha
    have hea := congrArg (aeval g) (eq_pderiv_mul_X_add_of_deg_le_one hA)
    have heb := congrArg (aeval g) (eq_pderiv_mul_X_add_of_deg_le_one hB)
    simp only [map_add, map_mul, aeval_X, h1, hb1z, zero_mul, zero_add] at hea heb
    rw [hea, heb]
    exact F.div_mem (F.neg_mem hb0) ha0
  · have he : -aeval g B / aeval g A =
        -aeval g (pderiv j B) / aeval g (pderiv j A) := by
      apply (div_eq_div_iff ha h1).mpr
      linear_combination hw
    rw [he]
    exact F.div_mem (F.neg_mem hb1) ha1

/-- The cube split determinant is exactly the Wronskian needed above. -/
theorem cube_root_mem_of_splitDet_zero (F : IntermediateField K L) (g : Fin 8 → L)
    {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (j : Fin 8)
    (hg : ∀ i, i ≠ j → g i ∈ F) (ha : aeval g (pderiv 7 P) ≠ 0)
    (hw : aeval g (splitDet P j) = 0) :
    -aeval g (evalVarZero 7 P) / aeval g (pderiv 7 P) ∈ F := by
  apply ratio_mem_of_wronskian_zero F g j (pderiv 7 P) (evalVarZero 7 P)
    ((degreeOf_pderiv_le_self 7 j P).trans (hMA j)) ?_ hg ha hw
  apply degreeOf_le_iff.mpr
  intro m hm
  rw [mem_support_iff, coeff_evalVarZero] at hm
  split_ifs at hm with hm7
  · exact (le_degreeOf_of_mem_support j (mem_support_iff.mpr hm)).trans (hMA j)
  · exact (hm rfl).elim

end

end IntegrableSystems.CubeType.O2DirectPhase3.AffineRatioDescent
