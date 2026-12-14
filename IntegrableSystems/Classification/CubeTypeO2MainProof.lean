module

public import IntegrableSystems.Classification.CubeTypeO2ConjSProof
public import IntegrableSystems.Classification.CubeTypeO2ResidualRDs
public import IntegrableSystems.JetHierarchy

/-!
# Unconditional O2 Classification of Multiaffine Cube-Type Equations

Combines the unconditional proofs of all four irreducible classification inputs over every
algebraically closed field `K` of characteristic zero:
* `thm5` (`O2Thm5Input`: regular diagonal roots with full-support first jet)
* `thm12` (`O2Thm12Input`: level-regular rules)
* `conjS` (`O2ConjS.conjS`: type-`(α)` rules are Möbius twists `sBKP^γ`)
* `residual` (`O2ResidualRDs.residual_unconditional`: non-regular, non-type-`(α)` rules)

to establish the complete, unconditional O2-decl classification theorem `o2_main_decl`:
1. **Coverage & sufficiency**: a multiaffine 8-variable polynomial `P` satisfies `GenericAgree`
   iff it is `U0DeclEquiv` to a member `R` of `O2List (IrrList (K := K))`.
2. **Soundness**: every member of `O2List (IrrList (K := K))` satisfies `GenericAgree`.
3. **Separation**: `SeparationInputs (O2List (IrrList (K := K))) U0DeclEquiv O2SepAssembly.O2Rel`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2MainProof

open MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2Thm5Statement
open IntegrableSystems.CubeType.O2SepIrr
open IntegrableSystems.CubeType.O2IrrFullList
open IntegrableSystems.CubeType.O2SepLevelTwist
open IntegrableSystems.CubeType.O2ConjS
open IntegrableSystems.CubeType.O2ResidualRDs

noncomputable section

variable {K : Type*} [Field K]

/-- **Conjecture L (`o2_irrClass_unconditional`)**: every irreducible full-support multiaffine
generically agreeing cube rule over an algebraically closed field of characteristic zero lies
in `IrrClass`. -/
theorem o2_irrClass_unconditional [IsAlgClosed K] [CharZero K] :
    ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → IrrClass R := by
  intro R hPM hIrr hvars hGA
  by_cases hReg : RegJet R
  · exact IntegrableSystems.JetHierarchy.thm5_input R hPM hIrr hvars hGA hReg
  by_cases hLev : LevelReg R
  · exact IntegrableSystems.JetHierarchy.thm12_input R hPM hIrr hvars hGA hLev
  by_cases hAlpha : TypeAlpha R
  · exact conjS R hPM hIrr hvars hGA hAlpha
  exact residual_unconditional R hPM hIrr hvars hGA hReg hLev hAlpha

/-- **Unconditional O2-decl Classification Theorem (`o2_main_decl`)**:
Over any algebraically closed field `K` of characteristic zero, the multiaffine generically
agreeing 3D cube equations are classified up to `U0DeclEquiv` by `O2List (IrrList (K := K))`,
with full soundness and separation. -/
theorem o2_main_decl [IsAlgClosed K] [CharZero K] :
    (∀ P : MvPolynomial (Fin 8) K, PolyMA P →
      (GenericAgree (evalP P) ↔
        ∃ R, O2List (IrrList (K := K)) R ∧ U0DeclEquiv (evalP P) (evalP R))) ∧
    (∀ R, O2List (IrrList (K := K)) R → GenericAgree (evalP R)) ∧
    SeparationInputs (O2List (IrrList (K := K))) U0DeclEquiv O2SepAssembly.O2Rel :=
  o2_main_decl_of_residual residual_unconditional

end

end IntegrableSystems.CubeType.O2MainProof
