module

public import IntegrableSystems.Classification.CubeTypeO2GuardPoleSquareCore
public import IntegrableSystems.Classification.CubeTypeO2SepAssembly

@[expose] public section

namespace IntegrableSystems.CubeType.O2GuardPoleSquare

open Function Finset MvPolynomial
open MixedContentCover MixedContentGuard MixedSectorInvariant MixedTwistedOrbit MixedTwistedPole
  MixedSquareGuard O2MainConditional O2GuardQuotient O2GuardPoleEdge O2SepAssembly O2SepIrr

noncomputable section

variable {K : Type*} [Field K]

/-- **O2M-Q** (`K` algebraically closed of characteristic `0`): for a GA multi-affine source `P`
outside irreducible full support and any target `P'`, declared equivalence is `GuardRel P P'`. -/
theorem u0DeclEquiv_iff_guardRel [IsAlgClosed K] [CharZero K] {P P' : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hG : GenericAgree (evalP P)) (hred : ¬ (Irreducible P ∧ P.vars = Finset.univ)) :
    U0DeclEquiv (evalP P) (evalP P') ↔ GuardRel P P' := by
  have : Infinite K := IsAlgClosed.instInfinite
  have hg := (genericAgree_iff_guardedNF hP hred).mp hG
  by_cases hV : VtxSrc P
  · exact u0DeclEquiv_iff_guardRel_of_vtxSrc hP hG hV
  · exact u0DeclEquiv_iff_guardRel_of_poleRich hP hG hV (nonVertexPoleRich P hP hg hV)

/-- **O2M-Q, separation inside the guarded sector** (`K` algebraically closed of characteristic
`0`): two guarded sources are declared equivalent iff `GuardRel`. -/
theorem separationInputs_guard' [IsAlgClosed K] [CharZero K] :
    SeparationInputs (GuardList (K := K)) U0DeclEquiv GuardRel :=
  separationInputs_guard nonVertexPoleRich

/-- **`SeparationInputs` for the whole O2 list `O2List IrrList`**, unconditionally. -/
theorem separationInputs_o2List' [IsAlgClosed K] [CharZero K] :
    SeparationInputs (O2List (IrrList (K := K))) U0DeclEquiv O2Rel :=
  separationInputs_o2List nonVertexPoleRich

/-- **O2-decl for `O2List IrrList`** (`K` algebraically closed of characteristic `0`): coverage,
sufficiency, and separation with the explicit relation `O2Rel`. The only hypotheses are the four
completeness inputs of the irreducible full-support sector (Conjecture L). -/
theorem o2_main_decl_irrList' [IsAlgClosed K] [CharZero K]
    (thm5 : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → RegJet R → IrrList R)
    (thm12 : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → LevelReg R → IrrList R)
    (conjS : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → TypeAlpha R → IrrList R)
    (residual : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → ¬ RegJet R → ¬ LevelReg R → ¬ TypeAlpha R → IrrList R) :
    (∀ P : MvPolynomial (Fin 8) K, PolyMA P →
      (GenericAgree (evalP P) ↔
        ∃ R, O2List (IrrList (K := K)) R ∧ U0DeclEquiv (evalP P) (evalP R))) ∧
    (∀ R, O2List (IrrList (K := K)) R → GenericAgree (evalP R)) ∧
    SeparationInputs (O2List (IrrList (K := K))) U0DeclEquiv O2Rel :=
  o2_main_decl_irrList thm5 thm12 conjS residual nonVertexPoleRich

end

end IntegrableSystems.CubeType.O2GuardPoleSquare
