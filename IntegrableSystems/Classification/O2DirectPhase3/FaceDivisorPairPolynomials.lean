/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorPairField
public import IntegrableSystems.Classification.O2DirectPhase3.PartialPolynomialDegree
public import IntegrableSystems.Classification.O2DirectPhase3.SplitDetMobius

/-!
# Bounded polynomial representatives in the temporary coefficient field

The original multi-affine lower cube gives separately affine numerator
and denominator in the two private coordinates. This is an explicit
substitution, before specializing its coefficients back to the base field.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor.Context

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase3.FaceLemmaAux

noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (C : FaceDivisor.Context K L)

/-- Lower cube `1`, with the two retained coordinates indeterminate. -/
def lowerOnePairCoordPoly : Fin 8 → MvPolynomial (Fin 2) C.pairCoefficientField :=
  ![MvPolynomial.C ⟨C.pairCoefficientCoordinates 1, C.mem_pairCoefficientField_coord 1⟩,
    MvPolynomial.C ⟨C.pairCoefficientCoordinates 2, C.mem_pairCoefficientField_coord 2⟩,
    MvPolynomial.C ⟨C.pairCoefficientCoordinates 3, C.mem_pairCoefficientField_coord 3⟩,
    X 0,
    MvPolynomial.C ⟨C.pairCoefficientCoordinates 4, C.mem_pairCoefficientField_coord 4⟩,
    MvPolynomial.C ⟨C.pairCoefficientCoordinates 0, C.mem_pairCoefficientField_coord 0⟩,
    X 1, 0]

/-- Substitution into the temporary coefficient field and two private variables. -/
def lowerOnePairPoly (G : MvPolynomial (Fin 8) K) :
    MvPolynomial (Fin 2) C.pairCoefficientField :=
  eval₂ (MvPolynomial.C.comp (algebraMap K C.pairCoefficientField)) C.lowerOnePairCoordPoly G

/-- The polynomial substitution evaluates to the actual lower-cube expression. -/
theorem aeval_lowerOnePairPoly {G : MvPolynomial (Fin 8) K} (hG7 : (7 : Fin 8) ∉ G.vars) :
    aeval C.lowerOnePair (C.lowerOnePairPoly G) = C.ψ (rename (faceMap 1) G) := by
  have hL : aeval C.lowerOnePair (C.lowerOnePairPoly G) =
      aeval (fun k ↦ aeval C.lowerOnePair (C.lowerOnePairCoordPoly k)) G := by
    rw [lowerOnePairPoly, ← AlgHom.coe_toRingHom, MvPolynomial.hom_eval₂, aeval_def]
    congr 1
    ext c
    simp
  have hR : C.ψ (rename (faceMap 1) G) = aeval (fun k ↦ C.ψ (X (faceMap 1 k))) G := by
    change (C.ψ.comp (rename (faceMap 1))) G = aeval (fun k ↦ C.ψ (X (faceMap 1 k))) G
    congr 1
    exact MvPolynomial.algHom_ext fun k ↦ by simp
  rw [hL, hR]
  refine aeval_congr_vars fun k hk ↦ ?_
  have hk7 : k ≠ 7 := fun e ↦ hG7 (e ▸ hk)
  fin_cases k <;>
    first
    | exact (hk7 rfl).elim
    | simp [lowerOnePairCoordPoly, pairCoefficientCoordinates, faceCoordinates, lowerOnePair, faceMap]

/-- Partial substitution cannot increase either retained variable's degree. -/
theorem degreeOf_lowerOnePairPoly_le (G : MvPolynomial (Fin 8) K) (i : Fin 2) :
    (C.lowerOnePairPoly G).degreeOf i ≤ G.degreeOf (![3, 6] i) := by
  apply PartialPolynomialDegree.degreeOf_eval₂_le
  intro k
  fin_cases i <;> fin_cases k <;> simp [lowerOnePairCoordPoly, degreeOf_X]

/-- The actual lower root has a separately affine pair over the temporary field. -/
theorem root_one_exists_affine_pair [Infinite K]
    {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (ha : C.aL P 1 ≠ 0) :
    ∃ a b : MvPolynomial (Fin 2) C.pairCoefficientField,
      b ≠ 0 ∧ aeval C.lowerOnePair b ≠ 0 ∧
      (∀ i, a.degreeOf i ≤ 1) ∧ (∀ i, b.degreeOf i ≤ 1) ∧
      C.root P 1 = aeval C.lowerOnePair a / aeval C.lowerOnePair b := by
  let a := -C.lowerOnePairPoly (evalVarZero 7 P)
  let b := C.lowerOnePairPoly (pderiv 7 P)
  have hbe : aeval C.lowerOnePair b = C.aL P 1 := by
    dsimp only [b]
    rw [C.aeval_lowerOnePairPoly (notMem_vars_pderiv_of_deg_le_one (hMA 7)),
      aL, lowerA_eq_rename hMA]
  have hae : aeval C.lowerOnePair a = -C.bL P 1 := by
    dsimp only [a]
    rw [map_neg, C.aeval_lowerOnePairPoly (notMem_vars_evalVarZero 7 P),
      bL, lowerB_eq_rename hMA]
  have hb : aeval C.lowerOnePair b ≠ 0 := by rwa [hbe]
  refine ⟨a, b, fun hzero ↦ hb (by rw [hzero, map_zero]), hb, ?_, ?_, ?_⟩
  · intro i
    dsimp only [a]
    rw [degreeOf_neg]
    exact (C.degreeOf_lowerOnePairPoly_le _ i).trans
      ((SplitDetMobius.degreeOf_evalVarZero_le 7 (![3, 6] i) P).trans (hMA _))
  · intro i
    exact (C.degreeOf_lowerOnePairPoly_le _ i).trans
      ((degreeOf_pderiv_le_self 7 (![3, 6] i) P).trans (hMA _))
  · rw [hae, hbe]
    rfl

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor.Context
