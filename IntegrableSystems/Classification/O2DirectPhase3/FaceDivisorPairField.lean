/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorPrivateField

/-!
# A two-variable presentation with a larger temporary coefficient field

Adjoin `x14` to the face coefficient field before applying constant descent.
The actual lower root then lies in a field of rational functions in only
`x4,x24`. These two variables remain algebraically independent over the
larger coefficient field. No derivative-kernel calculation is needed to
remove `x14` from the final base-field expression.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor.Context

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2DirectPhase3.DiagTypeAux
open IntegrableSystems.CubeType.O2DirectPhase3.DerivationAdjoin

noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (C : FaceDivisor.Context K L)

/-- The face coordinates together with the temporary coefficient `x14`. -/
def pairCoefficientCoordinates : Fin 5 → L := Fin.cons (C.ψ (X 7)) C.faceCoordinates

/-- The coefficient field used only during the two-variable descent. -/
def pairCoefficientField : IntermediateField K L :=
  IntermediateField.adjoin K (Set.range C.pairCoefficientCoordinates)

/-- The two variables retained after constant descent. -/
def lowerOnePair : Fin 2 → L := ![C.ψ (X 4), C.ψ (X 9)]

/-- The two corresponding free partial derivatives. -/
def lowerOnePairDeriv : Fin 2 → Derivation K L L := fun i ↦ C.D (![4, 9] i)

theorem mem_pairCoefficientField_coord (j : Fin 5) :
    C.pairCoefficientCoordinates j ∈ C.pairCoefficientField :=
  IntermediateField.subset_adjoin K (Set.range C.pairCoefficientCoordinates) ⟨j, rfl⟩

/-- The original face coefficient field is contained in the temporary one. -/
theorem faceField_le_pairCoefficientField : C.faceField ≤ C.pairCoefficientField := by
  apply IntermediateField.adjoin.mono
  rintro _ ⟨j, rfl⟩
  exact ⟨j.succ, by simp [pairCoefficientCoordinates]⟩

/-- The two free derivatives kill all five temporary coefficients. -/
theorem lowerOnePairDeriv_coefficients (hs : C.h.vars ⊆ {0, 1, 2, 5})
    (i : Fin 2) (j : Fin 5) :
    C.lowerOnePairDeriv i (C.pairCoefficientCoordinates j) = 0 := by
  have hf : ∀ w : Fin 11, w ∉ ({0, 1, 2, 5} : Finset _) → w ∉ C.h.vars :=
    fun _ hw hm ↦ hw (hs hm)
  fin_cases i <;> fin_cases j <;>
    simp [lowerOnePairDeriv, pairCoefficientCoordinates, faceCoordinates,
      C.D_X (hf 4 (by decide)), C.D_X (hf 9 (by decide))]

/-- The pair Jacobian is the identity. -/
theorem lowerOnePairDeriv_pair (hs : C.h.vars ⊆ {0, 1, 2, 5}) (i j : Fin 2) :
    C.lowerOnePairDeriv i (C.lowerOnePair j) = if j = i then 1 else 0 := by
  have hf : ∀ w : Fin 11, w ∉ ({0, 1, 2, 5} : Finset _) → w ∉ C.h.vars :=
    fun _ hw hm ↦ hw (hs hm)
  fin_cases i <;> fin_cases j <;>
    simp [lowerOnePairDeriv, lowerOnePair,
      C.D_X (hf 4 (by decide)), C.D_X (hf 9 (by decide))]

/-- The retained private coordinates are independent even over the enlarged field. -/
theorem lowerOnePair_algebraicIndependent [CharZero L]
    (hs : C.h.vars ⊆ {0, 1, 2, 5}) :
    AlgebraicIndependent C.pairCoefficientField C.lowerOnePair := by
  refine algebraicIndependent_adjoin_of_tri C.lowerOnePairDeriv
    (Set.range C.pairCoefficientCoordinates) ?_ C.lowerOnePair [0, 1]
    (by decide) (fun i ↦ by fin_cases i <;> decide) ?_
  · rintro i _ ⟨j, rfl⟩
    exact C.lowerOnePairDeriv_coefficients hs i j
  · simp only [triOK_cons, triOK_nil, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨?_, ?_, ?_, ?_, trivial⟩
    · simp [C.lowerOnePairDeriv_pair hs]
    · rintro j rfl; simp [C.lowerOnePairDeriv_pair hs]
    · simp [C.lowerOnePairDeriv_pair hs]
    · intro j hj; cases hj

/-- Regrouping the seven inputs places the root in the two-variable field.
No independence or nonzero lower-slope premise is required for membership. -/
theorem root_one_mem_adjoin_lowerOnePair [Infinite K]
    {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) :
    C.root P 1 ∈ IntermediateField.adjoin C.pairCoefficientField
      (Set.range C.lowerOnePair) := by
  let E := IntermediateField.adjoin C.pairCoefficientField (Set.range C.lowerOnePair)
  have hcoeff : ∀ x : L, x ∈ C.pairCoefficientField → x ∈ E := by
    intro x hx
    exact E.algebraMap_mem ⟨x, hx⟩
  have hincl : (IntermediateField.adjoin C.faceField (Set.range C.lowerOnePrivate) : Set L)
      ⊆ E := by
    dsimp only [E]
    rw [IntermediateField.adjoin_subset_adjoin_iff]
    constructor
    · rintro _ ⟨x, rfl⟩
      exact hcoeff x (C.faceField_le_pairCoefficientField x.property)
    · rintro _ ⟨j, rfl⟩
      fin_cases j
      · exact IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩
      · exact hcoeff _ (C.mem_pairCoefficientField_coord 0)
      · exact IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩
  exact hincl (C.root_one_mem_adjoin_lowerOnePrivate hMA)

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor.Context
