module

public import IntegrableSystems.Classification.CubeTypeO2Thm12Necessity
public import IntegrableSystems.Classification.CubeTypeO2Thm5Statement
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernAB

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm12Input

open MvPolynomial JetCert TropicalCross O2MainConditional O2Thm5Segre O2Thm5Statement
open MixedContentGuard MixedSectorInvariant O2GuardQuotient O2SepAssembly O2SepIrr O2IrrFullList
  O2SepLevelTwist O2GuardPoleSquare

variable {K : Type*} [Field K] [CharZero K]

/-- **O2-decl modulo `conjS` and `residual`** (`K` algebraically closed of characteristic `0`):
`o2_main_decl_irrClass` with `thm5` and `thm12` discharged. -/
theorem o2_main_decl_of_conjS_residual [IsAlgClosed K]
    (conjS : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → TypeAlpha R → IrrClass R)
    (residual : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → ¬ RegJet R → ¬ LevelReg R → ¬ TypeAlpha R → IrrClass R) :
    (∀ P : MvPolynomial (Fin 8) K, PolyMA P →
      (GenericAgree (evalP P) ↔
        ∃ R, O2List (IrrList (K := K)) R ∧ U0DeclEquiv (evalP P) (evalP R))) ∧
    (∀ R, O2List (IrrList (K := K)) R → GenericAgree (evalP R)) ∧
    SeparationInputs (O2List (IrrList (K := K))) U0DeclEquiv O2Rel :=
  o2_main_decl_irrClass O2Thm5KernAB.thm5_input thm12_input conjS residual

end IntegrableSystems.CubeType.O2Thm12Input
