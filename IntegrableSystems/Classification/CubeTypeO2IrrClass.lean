module

public import IntegrableSystems.Classification.CubeTypeO2GuardPoleSquareCore

/-! Declared irreducible class, without whole-list sufficiency. -/

@[expose] public section
namespace IntegrableSystems.CubeType.O2Thm5Statement
open MvPolynomial O2SepIrr
noncomputable section
variable {K : Type*} [Field K]

/-- **The irreducible declared class**: declared equivalent to a valid representative. -/
def IrrClass (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ a : IrrRep K, a.Valid ∧ U0DeclEquiv (evalP R) (evalP (irrPoly a))

theorem irrClass_of_irrList {R : MvPolynomial (Fin 8) K} (h : IrrList R) : IrrClass R := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨a, ha, Relation.EqvGen.refl _⟩

end
end IntegrableSystems.CubeType.O2Thm5Statement
