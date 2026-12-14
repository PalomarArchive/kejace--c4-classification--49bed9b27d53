module

public import IntegrableSystems.Classification.O2Direct.IrrClassHelpers

/-! Reversal transport without the rank classification assemblies. -/

@[expose] public section
namespace IntegrableSystems.CubeType.O2DirectPhase2
open Function Finset MvPolynomial O2Direct O2Thm5Statement
noncomputable section
variable {K : Type*} [Field K]

theorem polyMA_rename_gen_two {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) :
    PolyMA (rename (Symmetry.gen 2) P) := fun v ↦ by
  obtain ⟨w, rfl⟩ := (Symmetry.gen 2).surjective v
  exact (affIn_rename (Symmetry.gen 2).injective (affIn_of_polyMA hMA w)).degreeOf_le_one

theorem irreducible_rename_gen_two {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) :
    Irreducible (rename (Symmetry.gen 2) P) :=
  (MulEquiv.irreducible_iff (renameEquiv K (Symmetry.gen 2)).toMulEquiv).mpr hirr

theorem vars_rename_gen_two {P : MvPolynomial (Fin 8) K} (hvars : P.vars = Finset.univ) :
    (rename (Symmetry.gen 2) P).vars = Finset.univ := by
  refine Finset.eq_univ_iff_forall.mpr fun v ↦ ?_
  obtain ⟨w, rfl⟩ := (Symmetry.gen 2).surjective v
  rw [mem_vars_iff_degreeOf_ne_zero, degreeOf_rename_of_injective (Symmetry.gen 2).injective]
  exact mem_vars_iff_degreeOf_ne_zero.mp (by rw [hvars]; exact mem_univ w)

theorem u0DeclEquiv_rename_gen_two {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) :
    U0DeclEquiv (evalP P) (evalP (rename (Symmetry.gen 2) P)) := by
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP hMA, multiAffine_evalP (polyMA_rename_gen_two hMA),
    Or.inr (Or.inr (Or.inl ?_))⟩
  exact (evalP_rename_gen_two P).symm

theorem genericAgree_rename_gen_two [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) :
    GenericAgree (evalP (rename (Symmetry.gen 2) P)) ↔ GenericAgree (evalP P) :=
  (genericAgree_iff_of_u0DeclEquiv (u0DeclEquiv_rename_gen_two hMA)).symm

theorem irrClass_iff_rename_gen_two {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) :
    IrrClass (rename (Symmetry.gen 2) P) ↔ IrrClass P := by
  have heq := u0DeclEquiv_rename_gen_two hMA
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, Relation.EqvGen.trans _ _ _ heq h⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ heq) h⟩

end
end IntegrableSystems.CubeType.O2DirectPhase2
