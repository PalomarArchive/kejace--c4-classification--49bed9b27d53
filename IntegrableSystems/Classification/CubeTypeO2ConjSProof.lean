module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Thm55Direct
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Cor47Direct
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S16LE
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S16Prop632
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S16Prop633
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S17Prop643
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18SecondMProof
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Thm40Proof
public import IntegrableSystems.Classification.CubeTypeO2ConjS2Direct
public import IntegrableSystems.Classification.CubeTypeO2Thm12Input

/-!
# Proof of Conjecture S (`ConjS1`, `ConjS2`, and `conjS`)

Assembles the full proof of Conjecture S for irreducible full-support multiaffine
generically agreeing cube rules of type `(α)`:

* `s1_6 : S1_6` (Theorem 63.4) from `thm55Excl`, `thm57U`, `prop63_2Sing`, `prop63_3Sing`.
* `s1_7 : S1_7` (Theorem 64.5) from `thm55Excl`.
* `s1NoB : S1NoB` from `s1_6`, `s1_7`, `s1_8`.
* `conjS1 : ConjS1` (order-one non-existence) from `s1NoA` and `s1NoB` (over characteristic zero).
* `conjS` (over algebraically closed fields of characteristic zero) from `conjS1` and
  `conjS2_direct` (via `W2Blowup + W2RootRigid`, superseding the legacy 44-module Case `Σ` proof).
* `o2_main_decl_of_residual`: O2-decl reduced solely to the `residual` branch.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS

open MvPolynomial O2MainConditional O2Thm5Statement O2SepIrr O2IrrFullList O2SepLevelTwist
open O2ConjS1

noncomputable section

variable {K : Type*} [Field K]

/-- **Theorem 63.4 (`S1_6`)** (characteristic zero). -/
theorem s1_6 [CharZero K] : S1_6 (K := K) :=
  s1_6_of_sing thm55Excl_direct thm57U_direct prop63_2Sing prop63_3Sing

/-- **Theorem 64.5 (`S1_7`)** (characteristic zero). -/
theorem s1_7 [CharZero K] : S1_7 (K := K) :=
  s1_7_of_thm55 thm55Excl_direct

/-- **Sub-case (B) excluded (`S1NoB`)** (characteristic zero). -/
theorem s1NoB [CharZero K] : S1NoB (K := K) :=
  s1NoB_of s1_6 s1_7 s1_8

/-- **Conjecture S1 (`ConjS1`)**: no irreducible full-support GA rule of type `(α)` has order
exactly one along `Λ̃` (characteristic zero). -/
theorem conjS1 [CharZero K] : ConjS1 (K := K) :=
  haveI : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  conjS1_of s1NoA s1NoB

/-- **Conjecture S (`conjS`)**: every irreducible full-support multiaffine GA cube rule of type
`(α)` over an algebraically closed field of characteristic zero lies in `IrrClass`. -/
theorem conjS [CharZero K] [IsAlgClosed K] :
    ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → TypeAlpha R → IrrClass R :=
  conjS_of conjS1 conjS2_direct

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
