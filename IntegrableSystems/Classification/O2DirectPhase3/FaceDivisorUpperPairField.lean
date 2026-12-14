/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorUpperDescent
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-! # An independent upper pair over its temporary coefficient field

The six-entry upper chart already checked for regularity also makes the
common pair independent over the four remaining coefficient inputs.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor.Context

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.O2Direct

noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (C : Context K L)

/-- Upper cube four's remaining coefficients before the private graph value. -/
def upperPairCoefficientCoordinates (P : MvPolynomial (Fin 8) K) : Fin 4 → L :=
  ![C.ψ (X 4), C.ψ (X 7), C.ψ (X 9), C.root P 2]

/-- The coefficient field used to prove the common pair's degree bounds. -/
def upperPairCoefficientField (P : MvPolynomial (Fin 8) K) : IntermediateField K L :=
  IntermediateField.adjoin K (Set.range (C.upperPairCoefficientCoordinates P))

/-- Each defining coefficient belongs to the temporary field. -/
theorem mem_upperPairCoefficientField_coord (P : MvPolynomial (Fin 8) K) (j : Fin 4) :
    C.upperPairCoefficientCoordinates P j ∈ C.upperPairCoefficientField P :=
  IntermediateField.subset_adjoin K _ ⟨j, rfl⟩

private def upperPairIndex : Fin 2 ⊕ Fin 4 → Fin 8 := Sum.elim ![3, 6] ![0, 1, 2, 5]

/-- The actual common pair is independent over the coefficient field,
using the previously checked six-entry upper Jacobian. -/
theorem upperCommonPair_algebraicIndependent [Infinite K] [CharZero L]
    {P : MvPolynomial (Fin 8) K} (hP : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (hs : C.h.vars ⊆ {0, 1, 2, 5})
    (h5 : (5 : Fin 11) ∈ C.h.vars) :
    AlgebraicIndependent (C.upperPairCoefficientField P) (C.upperCommonPair P) := by
  have hi : AlgebraicIndependent K (C.upN P 3 ∘ upperPairIndex) := by
    rw [algebraicIndependent_iff]
    intro q hq
    by_contra hne
    have hne' : rename upperPairIndex q ≠ 0 := by
      intro hz
      exact hne ((rename_injective (R := K) upperPairIndex (by decide : Injective upperPairIndex))
        (by simpa only [map_zero] using hz))
    have hout (j : Fin 8) (hj : ∀ k, upperPairIndex k ≠ j) :
        j ∉ (rename upperPairIndex q).vars := by
      intro hm
      obtain ⟨i, _, he⟩ := mem_image.mp (vars_rename _ _ hm)
      exact hj i he
    exact C.upper_six_ne hP hMA hvars hs h5 (Or.inr rfl) hne'
      (hout 4 (by decide)) (hout 7 (by decide)) (by rwa [aeval_rename])
  have he : C.upN P 3 ∘ upperPairIndex = Sum.elim (C.upperCommonPair P)
      (C.upperPairCoefficientCoordinates P) := by
    funext i
    rcases i with i | i
    all_goals fin_cases i <;> rfl
  rw [he] at hi
  exact IntermediateField.algebraicIndependent_adjoin_iff.mpr
    (AlgebraicIndependent.sumElim_iff.mp hi).2

/-- The paired private graph places y124 in this coefficient field. -/
theorem lowerOne_mem_upperPairCoefficientField {P : MvPolynomial (Fin 8) K}
    {a b : MvPolynomial (Fin 2) K}
    (hr : C.root P 1 = aeval C.lowerOnePair a / aeval C.lowerOnePair b) :
    C.root P 1 ∈ C.upperPairCoefficientField P := by
  have hp : ∀ i, C.lowerOnePair i ∈ C.upperPairCoefficientField P := by
    intro i
    fin_cases i
    · exact C.mem_upperPairCoefficientField_coord P 0
    · exact C.mem_upperPairCoefficientField_coord P 2
  rw [hr]
  exact (C.upperPairCoefficientField P).div_mem
    (AffineRatioDescent.aeval_mem_of_vars _ _ a (fun i _ ↦ hp i))
    (AffineRatioDescent.aeval_mem_of_vars _ _ b (fun i _ ↦ hp i))

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor.Context
