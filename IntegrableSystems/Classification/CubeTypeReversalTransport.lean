module

public import IntegrableSystems.Classification.CubeTypeSparsePolynomial
public import IntegrableSystems.Classification.CubeTypeN2Symmetry

/-!
# Polynomial transport by the proved cube order reversal

The particular permutation `Symmetry.gen 2` preserves generic agreement,
irreducibility and full variable support for arbitrary polynomials over a field.
No direction-permutation symmetry is assumed. These transport lemmas do not
classify any new family by themselves and have no characteristic or infinitude
assumption.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.ReversalTransport

open CubicFamilies MvPolynomial

/-- The exact permutation used by the external coordinate-family transport. -/
theorem reversal_values : (fun i : Fin 8 ↦ Symmetry.gen 2 i) =
    ![0, 3, 2, 1, 6, 5, 4, 7] := by
  funext i
  fin_cases i <;> rfl

/-- Renaming the polynomial precomposes its evaluation with the reversal. -/
theorem evalP_rename {K : Type*} [Field K] (P : MvPolynomial (Fin 8) K) :
    evalP (rename (Symmetry.gen 2) P) = fun f ↦ evalP P (f ∘ Symmetry.gen 2) := by
  funext f
  rw [evalP, MvPolynomial.eval_rename]
  rfl

/-- Generic agreement is invariant under this specific order reversal. -/
theorem genericAgree_rename_iff {K : Type*} [Field K] (P : MvPolynomial (Fin 8) K) :
    GenericAgree (evalP (rename (Symmetry.gen 2) P)) ↔ GenericAgree (evalP P) := by
  rw [evalP_rename]
  exact genericAgree_comp_gen_two_iff (evalP P)

/-- The polynomial ring equivalence preserves irreducibility. -/
theorem irreducible_rename_iff {K : Type*} [Field K] (P : MvPolynomial (Fin 8) K) :
    Irreducible (rename (Symmetry.gen 2) P) ↔ Irreducible P :=
  MulEquiv.irreducible_iff (renameEquiv K (Symmetry.gen 2)).toMulEquiv

/-- Reversal preserves the occurrence of all eight variables. -/
theorem vars_rename_eq_univ {K : Type*} [Field K] (P : MvPolynomial (Fin 8) K)
    (hfull : P.vars = Finset.univ) :
    (rename (Symmetry.gen 2) P).vars = Finset.univ := by
  ext v
  have hd (j : Fin 8) : (rename (Symmetry.gen 2) P).degreeOf
      (Symmetry.gen 2 j) = P.degreeOf j :=
    degreeOf_rename_of_injective (Symmetry.gen 2).injective j
  have hm : v ∈ (rename (Symmetry.gen 2) P).vars ↔ Symmetry.gen 2 v ∈ P.vars := by
    rw [mem_vars_iff_degreeOf_ne_zero, mem_vars_iff_degreeOf_ne_zero,
      ← hd (Symmetry.gen 2 v), show Symmetry.gen 2 (Symmetry.gen 2 v) = v from
        Symmetry.genFun_genFun 2 v]
  simp only [hm, hfull, Finset.mem_univ]

end IntegrableSystems.CubeType.ReversalTransport
