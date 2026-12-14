/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.TwoTermDeterminants
public import IntegrableSystems.Classification.O2DirectPhase3.BranchBDiagBase

/-!
# Fixed-graph split determinant and paired-diagonal restriction

For the supported fixed form `P = a * mobGraph g 3 7 + mobGraph g 0 4 * G`,
the fourth split determinant factors as `gammaHat g G * alphaTilde g a`.
The factors have complementary five-variable supports and are nonzero when
that split determinant is nonzero. The identities are algebraic over any field.

The paired restriction `X2 = X1`, `X6 = X5` commutes with the fourth and seventh
partial derivatives. Thus its vanishing on P implies vanishing on D4 directly.
For an invertible graph, the two explicit factors also vanish separately on this
paired diagonal, by polynomial elimination and cancellation of nonzero graphs.
These are parts of Lemmas 1 and 5 of the independently reviewed round
`o2-fixed-graph-reflection-20261201`, draft 1. No GenericAgree implication or
face-type conclusion is asserted in this module.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FixedGraphDeterminants

open Function Finset MvPolynomial O2Direct O2DirectPhase2
open MobiusGraphFactor TwoTermDeterminants
open O2MainConditional O2Thm5Statement O2ListLevelTwist ParityPencil

noncomputable section
variable {K : Type*} [Field K]

/-- Clear the output-graph substitution in the second normal-form coefficient. -/
def gammaHat (g : K × K × K × K) (G : MvPolynomial (Fin 8) K) :
    MvPolynomial (Fin 8) K :=
  graphDen g 3 * evalVarZero 7 G + graphNum g 3 * pderiv 7 G

/-- Clear the input-graph substitution in the first normal-form coefficient. -/
def alphaTilde (g : K × K × K × K) (a : MvPolynomial (Fin 8) K) :
    MvPolynomial (Fin 8) K :=
  graphDen g 0 * evalVarZero 4 a + graphNum g 0 * pderiv 4 a

/-- The direct derivative factorization, before using affine coefficient forms. -/
theorem splitDet_four_raw {P a G : MvPolynomial (Fin 8) K}
    {g : K × K × K × K} (hMA : PolyMA P) (ha7 : pderiv 7 a = 0)
    (hG4 : pderiv 4 G = 0) (hG74 : pderiv 4 (pderiv 7 G) = 0)
    (he : P = a * mobGraph g 3 7 + mobGraph g 0 4 * G) :
    splitDet P 4 =
      (graphDen g 3 * G - mobGraph g 3 7 * pderiv 7 G) *
        (graphDen g 0 * a - mobGraph g 0 4 * pderiv 4 a) := by
  rw [splitDet_eq_pderiv_mul hMA (by decide), he]
  simp [mobGraph, graphDen, ha7, hG4, hG74]
  ring

/-- An affine output slice equals its denominator-cleared graph restriction. -/
theorem gammaHat_eq {G : MvPolynomial (Fin 8) K} (g : K × K × K × K)
    (hG7 : G.degreeOf 7 ≤ 1) :
    gammaHat g G = graphDen g 3 * G - mobGraph g 3 7 * pderiv 7 G := by
  dsimp [gammaHat, graphDen, graphNum, mobGraph]
  linear_combination -(C g.2.2.1 * X 3 + C g.2.2.2) *
    eq_pderiv_mul_X_add_of_deg_le_one hG7

/-- An affine input slice equals its denominator-cleared graph restriction. -/
theorem alphaTilde_eq {a : MvPolynomial (Fin 8) K} (g : K × K × K × K)
    (ha4 : a.degreeOf 4 ≤ 1) :
    alphaTilde g a = graphDen g 0 * a - mobGraph g 0 4 * pderiv 4 a := by
  dsimp [alphaTilde, graphDen, graphNum, mobGraph]
  linear_combination -(C g.2.2.1 * X 0 + C g.2.2.2) *
    eq_pderiv_mul_X_add_of_deg_le_one ha4

/-- D4 factors into the two supported, denominator-cleared graph coefficients. -/
theorem splitDet_four {P a G : MvPolynomial (Fin 8) K}
    {g : K × K × K × K} (hMA : PolyMA P) (ha : PolyMA a) (hG : PolyMA G)
    (has : a.vars ⊆ {0, 1, 2, 4, 5, 6}) (hGs : G.vars ⊆ {1, 2, 3, 5, 6, 7})
    (he : P = a * mobGraph g 3 7 + mobGraph g 0 4 * G) :
    splitDet P 4 = gammaHat g G * alphaTilde g a := by
  rw [gammaHat_eq g (hG 7), alphaTilde_eq g (ha 4)]
  exact splitDet_four_raw hMA
    (pderiv_eq_zero_of_notMem_vars fun hv ↦
      (by decide : (7 : Fin 8) ∉ ({0, 1, 2, 4, 5, 6} : Finset (Fin 8))) (has hv))
    (pderiv_eq_zero_of_notMem_vars fun hv ↦
      (by decide : (4 : Fin 8) ∉ ({1, 2, 3, 5, 6, 7} : Finset (Fin 8))) (hGs hv))
    (pderiv_eq_zero_of_notMem_vars fun hv ↦
      (by decide : (4 : Fin 8) ∉ ({1, 2, 3, 5, 6, 7} : Finset (Fin 8)))
        (hGs (vars_pderiv_subset 7 G hv))) he

private theorem vars_cleared_slice (g : K × K × K × K) (i j : Fin 8)
    {F : MvPolynomial (Fin 8) K} {s : Finset (Fin 8)}
    (hF : F.vars ⊆ insert j s) (hdeg : F.degreeOf j ≤ 1) (hi : i ∈ s) :
    (graphDen g i * evalVarZero j F + graphNum g i * pderiv j F).vars ⊆ s := by
  have h0 : (evalVarZero j F).vars ⊆ s := fun k hk ↦
    (mem_insert.mp (hF (vars_evalVarZero_subset j F hk))).resolve_left
      (fun he ↦ notMem_vars_evalVarZero j F (he ▸ hk))
  have hd : (pderiv j F).vars ⊆ s := fun k hk ↦
    (mem_insert.mp (hF (vars_pderiv_subset j F hk))).resolve_left
      (fun he ↦ notMem_vars_pderiv_of_deg_le_one hdeg (he ▸ hk))
  have hlin (a b : K) : (C a * X i + C b : MvPolynomial (Fin 8) K).vars ⊆ s :=
    ((vars_add_subset _ _).trans (union_subset
      ((vars_mul _ _).trans (by simp)) (by simp)) :
      (C a * X i + C b : MvPolynomial (Fin 8) K).vars ⊆ {i}).trans
      (singleton_subset_iff.mpr hi)
  exact (vars_add_subset _ _).trans (union_subset
    ((vars_mul _ _).trans (union_subset (hlin _ _) h0))
    ((vars_mul _ _).trans (union_subset (hlin _ _) hd)))

/-- The output factor omits the substituted slot 7 and the absent slots 0,4. -/
theorem vars_gammaHat {G : MvPolynomial (Fin 8) K} (g : K × K × K × K)
    (hG7 : G.degreeOf 7 ≤ 1) (hGs : G.vars ⊆ {1, 2, 3, 5, 6, 7}) :
    (gammaHat g G).vars ⊆ {1, 2, 3, 5, 6} :=
  vars_cleared_slice g 3 7 (hGs.trans (by decide)) hG7 (by decide)

/-- The input factor omits the substituted slot 4 and the absent slots 3,7. -/
theorem vars_alphaTilde {a : MvPolynomial (Fin 8) K} (g : K × K × K × K)
    (ha4 : a.degreeOf 4 ≤ 1) (has : a.vars ⊆ {0, 1, 2, 4, 5, 6}) :
    (alphaTilde g a).vars ⊆ {0, 1, 2, 5, 6} :=
  vars_cleared_slice g 0 4 (has.trans (by decide)) ha4 (by decide)

/-- The cleared input coefficient is an actual polynomial divisor of D4. -/
theorem alphaTilde_dvd_splitDet_four {P a G : MvPolynomial (Fin 8) K}
    {g : K × K × K × K} (hMA : PolyMA P) (ha : PolyMA a) (hG : PolyMA G)
    (has : a.vars ⊆ {0, 1, 2, 4, 5, 6}) (hGs : G.vars ⊆ {1, 2, 3, 5, 6, 7})
    (he : P = a * mobGraph g 3 7 + mobGraph g 0 4 * G) :
    alphaTilde g a ∣ splitDet P 4 := by
  rw [splitDet_four hMA ha hG has hGs he]
  exact dvd_mul_left _ _

/-- Nonvanishing of D4 protects both explicit factors. -/
theorem factors_ne_zero {P a G : MvPolynomial (Fin 8) K}
    {g : K × K × K × K} (hMA : PolyMA P) (ha : PolyMA a) (hG : PolyMA G)
    (has : a.vars ⊆ {0, 1, 2, 4, 5, 6}) (hGs : G.vars ⊆ {1, 2, 3, 5, 6, 7})
    (he : P = a * mobGraph g 3 7 + mobGraph g 0 4 * G) (hD4 : splitDet P 4 ≠ 0) :
    gammaHat g G ≠ 0 ∧ alphaTilde g a ≠ 0 := by
  simpa only [splitDet_four hMA ha hG has hGs he, mul_ne_zero_iff] using hD4

/-- The simultaneous restrictions `X2 = X1` and `X6 = X5`. -/
def diagMap : Fin 8 → Fin 8 := ![0, 1, 1, 3, 4, 5, 5, 7]

private theorem diag_pderiv (j : Fin 8) (hj : j = 4 ∨ j = 7)
    (F : MvPolynomial (Fin 8) K) :
    rename diagMap (pderiv j F) = pderiv j (rename diagMap F) := by
  simp only [rename_eq_aeval]
  refine aeval_pderiv_comm (by rcases hj with rfl | rfl <;> rfl) ?_ F
  rcases hj with rfl | rfl <;> intro w hw <;> fin_cases w <;>
    simp_all [diagMap, pderiv_X]

/-- Eliminate the second coefficient by differentiating in the input-output slot 4. -/
theorem alphaTilde_mul_graph {P a G : MvPolynomial (Fin 8) K}
    {g : K × K × K × K} (ha4 : a.degreeOf 4 ≤ 1) (hG4 : pderiv 4 G = 0)
    (he : P = a * mobGraph g 3 7 + mobGraph g 0 4 * G) :
    alphaTilde g a * mobGraph g 3 7 =
      graphDen g 0 * P - mobGraph g 0 4 * pderiv 4 P := by
  rw [alphaTilde_eq g ha4, he]
  simp [mobGraph, graphDen, hG4]
  ring

/-- Eliminate the first coefficient by differentiating in the top slot 7. -/
theorem graph_mul_gammaHat {P a G : MvPolynomial (Fin 8) K}
    {g : K × K × K × K} (hG7 : G.degreeOf 7 ≤ 1) (ha7 : pderiv 7 a = 0)
    (he : P = a * mobGraph g 3 7 + mobGraph g 0 4 * G) :
    mobGraph g 0 4 * gammaHat g G =
      graphDen g 3 * P - mobGraph g 3 7 * pderiv 7 P := by
  rw [gammaHat_eq g hG7, he]
  simp [mobGraph, graphDen, ha7]
  ring

/-- Paired-diagonal vanishing of any multiaffine P forces the same vanishing of D4. -/
theorem diag_splitDet_four_eq_zero {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hdiag : rename diagMap P = 0) : rename diagMap (splitDet P 4) = 0 := by
  simp only [splitDet_eq_pderiv_mul hMA (by decide : (4 : Fin 8) ≠ 7),
    map_sub, map_mul, diag_pderiv 7 (Or.inr rfl) P, hdiag, map_zero, zero_mul, sub_self]

/-- The cleared input coefficient vanishes on the paired diagonal. -/
theorem diag_alphaTilde_eq_zero {P a G : MvPolynomial (Fin 8) K}
    {g : K × K × K × K} (hg : gdet g ≠ 0)
    (ha4 : a.degreeOf 4 ≤ 1) (hG4 : pderiv 4 G = 0)
    (he : P = a * mobGraph g 3 7 + mobGraph g 0 4 * G)
    (hdiag : rename diagMap P = 0) : rename diagMap (alphaTilde g a) = 0 := by
  have hz := congrArg (rename diagMap) (alphaTilde_mul_graph ha4 hG4 he)
  have hL : rename diagMap (mobGraph g 3 7) = mobGraph g 3 7 := by
    simp [mobGraph, diagMap]
  simp only [map_sub, map_mul, hL, diag_pderiv 4 (Or.inl rfl) P,
    hdiag, map_zero, mul_zero, sub_self] at hz
  exact (mul_eq_zero.mp hz).resolve_right (irreducible_mobGraph hg (by decide)).ne_zero

/-- The cleared output coefficient vanishes on the paired diagonal. -/
theorem diag_gammaHat_eq_zero {P a G : MvPolynomial (Fin 8) K}
    {g : K × K × K × K} (hg : gdet g ≠ 0)
    (hG7 : G.degreeOf 7 ≤ 1) (ha7 : pderiv 7 a = 0)
    (he : P = a * mobGraph g 3 7 + mobGraph g 0 4 * G)
    (hdiag : rename diagMap P = 0) : rename diagMap (gammaHat g G) = 0 := by
  have hz := congrArg (rename diagMap) (graph_mul_gammaHat hG7 ha7 he)
  have hH : rename diagMap (mobGraph g 0 4) = mobGraph g 0 4 := by
    simp [mobGraph, diagMap]
  simp only [map_sub, map_mul, hH, diag_pderiv 7 (Or.inr rfl) P,
    hdiag, map_zero, mul_zero, sub_self] at hz
  exact (mul_eq_zero.mp hz).resolve_left (irreducible_mobGraph hg (by decide)).ne_zero

end
end IntegrableSystems.CubeType.O2DirectPhase3.FixedGraphDeterminants
