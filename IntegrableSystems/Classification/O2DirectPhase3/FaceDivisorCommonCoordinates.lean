/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorComparisonField
public import IntegrableSystems.Classification.O2DirectPhase3.RationalCopySeparationEval

/-!
# Separating the actual upper-cube private coordinates

The eight-coordinate comparison Jacobian supplies joint independence of
the two private triples over their common pair. Thus equal copies of a
rational expression with common-coordinate coefficients have value in
K(x34,y234). Constructing that expression from the actual cube polynomial,
including removal of its fifth slot, remains an explicit further step.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase3.DiagTypeAux

noncomputable section

namespace Context

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Private triple of the third upper cube, after the fourth-slot graph substitution. -/
def upperThreePrivate (C : Context K L) : Fin 3 → L :=
  ![C.ψ (X 3), C.ψ (X 6), C.ψ (X 8)]

/-- Private triple of the fourth upper cube, after the fourth-slot graph substitution. -/
def upperFourPrivate (C : Context K L) : Fin 3 → L :=
  ![C.ψ (X 4), C.ψ (X 7), C.ψ (X 9)]

/-- The two coordinates left by the desired upper comparison. -/
def upperCommonPair (C : Context K L) (P : MvPolynomial (Fin 8) K) : Fin 2 → L :=
  ![C.ψ (X 10), C.root P 3]

end Context

variable {K : Type*} [Field K] [CharZero K]

private def comparisonIndex : (Fin 3 ⊕ Fin 3) ⊕ Fin 2 → Fin 8 :=
  Sum.elim (Sum.elim ![1, 3, 5] ![0, 2, 4]) ![6, 7]

/-- The two actual private triples and common pair are jointly independent. -/
theorem upper_private_common_independent
    (H : MvPolynomial (Fin 11) K) [(Ideal.span {H}).IsPrime]
    (h5 : (5 : Fin 11) ∈ H.vars)
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
    (hMA : PolyMA P) (hvars : P.vars = univ) :
    AlgebraicIndependent K (Sum.elim
      (Sum.elim (ofPrime H).upperFourPrivate (ofPrime H).upperThreePrivate)
      ((ofPrime H).upperCommonPair P)) := by
  have hi := (comparisonCoordinates_algebraicIndependent H h5 hirr hMA hvars).comp
    comparisonIndex (by decide)
  convert hi using 1
  funext i
  rcases i with (i | i) | i
  all_goals fin_cases i <;> rfl

/-- The comparison conclusion on the actual divisor, with the common
rational-expression representation retained as an explicit premise. -/
theorem common_output_mem_of_copies
    (H : MvPolynomial (Fin 11) K) [(Ideal.span {H}).IsPrime]
    (h5 : (5 : Fin 11) ∈ H.vars)
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
    (hMA : PolyMA P) (hvars : P.vars = univ)
    (p q : MvPolynomial (Fin 3)
      (Algebra.adjoin K (Set.range ((ofPrime H).upperCommonPair P)))) (hq : q ≠ 0)
    (he : aeval (ofPrime H).upperFourPrivate p / aeval (ofPrime H).upperFourPrivate q =
      aeval (ofPrime H).upperThreePrivate p / aeval (ofPrime H).upperThreePrivate q) :
    aeval (ofPrime H).upperFourPrivate p / aeval (ofPrime H).upperFourPrivate q ∈
      IntermediateField.adjoin K (Set.range ((ofPrime H).upperCommonPair P)) :=
  RationalCopySeparation.common_value_mem_adjoin _ _ _
    (upper_private_common_independent H h5 hirr hMA hvars) p q hq he

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
