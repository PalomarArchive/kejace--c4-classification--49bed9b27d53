/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorPairPolynomials

/-! # Separately affine representatives in the upper common coordinates

Retain upper slots three and six as variables and treat the other inputs
as coefficients. This is a generic partial-substitution calculation.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.UpperPairPolynomials

open MvPolynomial
open IntegrableSystems.CubeType.O2Direct

noncomputable section

variable {K F L : Type*} [Field K] [Field F] [Field L]
  [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L]

/-- Five coefficient inputs and the retained common pair. -/
def point (c : Fin 5 → F) (z : Fin 2 → L) : Fin 8 → L :=
  ![algebraMap F L (c 0), algebraMap F L (c 1), algebraMap F L (c 2),
    z 0, algebraMap F L (c 3), algebraMap F L (c 4), z 1, 0]

/-- The same tuple before evaluating the two retained variables. -/
def coordinates (c : Fin 5 → F) : Fin 8 → MvPolynomial (Fin 2) F :=
  ![C (c 0), C (c 1), C (c 2), X 0, C (c 3), C (c 4), X 1, 0]

/-- Partial evaluation with slots three and six left indeterminate. -/
def substitute (c : Fin 5 → F) (G : MvPolynomial (Fin 8) K) :
    MvPolynomial (Fin 2) F :=
  eval₂ (C.comp (algebraMap K F)) (coordinates c) G

/-- Partial evaluation agrees with evaluation of the literal upper tuple. -/
theorem aeval_substitute (c : Fin 5 → F) (z : Fin 2 → L)
    (G : MvPolynomial (Fin 8) K) :
    aeval z (substitute c G) = aeval (point c z) G := by
  have he : aeval z (substitute c G) =
      aeval (fun k ↦ aeval z (coordinates c k)) G := by
    rw [substitute, ← AlgHom.coe_toRingHom, MvPolynomial.hom_eval₂, aeval_def]
    congr 1
    ext a
    simpa using (IsScalarTower.algebraMap_apply K F L a).symm
  rw [he]
  apply aeval_congr_vars
  intro k _
  fin_cases k <;> simp [coordinates, point]

/-- Neither retained input has its degree increased by this substitution. -/
theorem degreeOf_substitute_le (c : Fin 5 → F) (G : MvPolynomial (Fin 8) K)
    (i : Fin 2) : (substitute c G).degreeOf i ≤ G.degreeOf (![3, 6] i) := by
  apply PartialPolynomialDegree.degreeOf_eval₂_le
  intro k
  fin_cases i <;> fin_cases k <;> simp [coordinates, degreeOf_X]

/-- A surviving cube slope yields a separately affine quotient in the
two retained inputs over the coefficient field. -/
theorem exists_affine_pair (c : Fin 5 → F) (z : Fin 2 → L)
    {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (ha : aeval (point c z) (pderiv 7 P) ≠ 0) :
    ∃ a b : MvPolynomial (Fin 2) F,
      b ≠ 0 ∧ aeval z b ≠ 0 ∧
      (∀ i, a.degreeOf i ≤ 1) ∧ (∀ i, b.degreeOf i ≤ 1) ∧
      -aeval (point c z) (evalVarZero 7 P) / aeval (point c z) (pderiv 7 P) =
        aeval z a / aeval z b := by
  let a := -substitute c (evalVarZero 7 P)
  let b := substitute c (pderiv 7 P)
  have hb : aeval z b ≠ 0 := by rwa [aeval_substitute]
  refine ⟨a, b, fun hzero ↦ hb (by rw [hzero, map_zero]), hb, ?_, ?_, ?_⟩
  · intro i
    dsimp only [a]
    rw [degreeOf_neg]
    exact (degreeOf_substitute_le c _ i).trans
      ((SplitDetMobius.degreeOf_evalVarZero_le 7 (![3, 6] i) P).trans (hMA _))
  · intro i
    exact (degreeOf_substitute_le c _ i).trans
      ((degreeOf_pderiv_le_self 7 (![3, 6] i) P).trans (hMA _))
  · simp only [a, b, map_neg, aeval_substitute]

end

end IntegrableSystems.CubeType.O2DirectPhase3.UpperPairPolynomials
