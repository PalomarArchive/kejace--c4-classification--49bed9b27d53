module

public import IntegrableSystems.Classification.CubeTypeO2ConjSNecessity
public import IntegrableSystems.Classification.CubeTypeO2Thm12Input

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS

open MvPolynomial O2MainConditional O2Thm5Statement O2SepIrr O2IrrFullList O2SepLevelTwist
open O2ConjS1

noncomputable section

variable {K : Type*} [Field K]

/-- **O2-decl modulo `residual`** (`K` algebraically closed of characteristic zero). -/
theorem o2_main_decl_of_residual [IsAlgClosed K] [CharZero K]
    (residual : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → ¬ RegJet R → ¬ LevelReg R → ¬ TypeAlpha R → IrrClass R) :
    (∀ P : MvPolynomial (Fin 8) K, PolyMA P →
      (GenericAgree (evalP P) ↔
        ∃ R, O2List (IrrList (K := K)) R ∧ U0DeclEquiv (evalP P) (evalP R))) ∧
    (∀ R, O2List (IrrList (K := K)) R → GenericAgree (evalP R)) ∧
    SeparationInputs (O2List (IrrList (K := K))) U0DeclEquiv O2SepAssembly.O2Rel :=
  O2Thm12Input.o2_main_decl_of_conjS_residual conjS residual

end

end IntegrableSystems.CubeType.O2ConjS
