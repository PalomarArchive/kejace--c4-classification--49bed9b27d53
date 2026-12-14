module

public import IntegrableSystems.Classification.CubeTypeO2Thm12PairB
public import IntegrableSystems.Classification.CubeTypeO2Thm12PairC
public import IntegrableSystems.Classification.CubeTypeO2Thm12PairD
public import IntegrableSystems.Classification.CubeTypeO2Thm12PairE
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernAB

/-!
# O2: the `thm12` input, and O2 modulo `conjS` and `residual`

`thm12_input` assembles the cases (b)–(e) of Theorem 10 for pairs (`thm12PairB` … `thm12PairE`) with
`thm12_input_of_BCDE`. `o2_main_decl_of_conjS_residual` then feeds `thm5_input` and `thm12_input`
into `o2_main_decl_irrClass`: O2-decl holds for `O2List IrrList` under the two remaining
completeness inputs `conjS` and `residual`, which stay hypotheses.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm12Input

open MvPolynomial JetCert TropicalCross O2MainConditional O2Thm5Segre O2Thm5Statement
open MixedContentGuard MixedSectorInvariant O2GuardQuotient O2SepAssembly O2SepIrr O2IrrFullList
  O2SepLevelTwist O2GuardPoleSquare

variable {K : Type*} [Field K] [CharZero K]

/-- **The `thm12` input of `o2_main_decl_irrClass`**: every irreducible multi-affine GA rule of
full support with `LevelReg` is declared equivalent to a list member. -/
theorem thm12_input [IsAlgClosed K] :
    ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → LevelReg R → IrrClass R :=
  O2Thm12PairKernels.thm12_input_of_BCDE O2Thm12PairB.thm12PairB O2Thm12PairC.thm12PairC
    O2Thm12PairD.thm12PairD O2Thm12PairE.thm12PairE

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
