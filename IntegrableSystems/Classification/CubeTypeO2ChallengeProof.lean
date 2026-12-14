module

public import IntegrableSystems.Classification.CubeTypeO2IrrClass
import IntegrableSystems.Classification.CubeTypeO2LevelReg
import IntegrableSystems.Classification.CubeTypeO2ConjSNecessity
import IntegrableSystems.Classification.CubeTypeO2Thm12Necessity
import IntegrableSystems.Classification.CubeTypeO2ResidualRDs

/-! Necessity-only entry for the registry challenge. -/

@[expose] public section
namespace IntegrableSystems.CubeType.O2ChallengeProof
open MvPolynomial O2MainConditional O2Thm5Statement
noncomputable section
variable {K : Type*} [Field K]

/-- Unconditional necessity, using the level theorem for all regular rules. -/
theorem o2_irrClass_unconditional [IsAlgClosed K] [CharZero K] :
    ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → IrrClass R := by
  intro R hPM hIrr hvars hGA
  by_cases hLev : LevelReg R
  · exact O2Thm12Input.thm12_input R hPM hIrr hvars hGA hLev
  have hReg : ¬ RegJet R := fun hr ↦ hLev (levelReg_of_regJet hPM hr)
  by_cases hAlpha : TypeAlpha R
  · exact O2ConjS.conjS R hPM hIrr hvars hGA hAlpha
  exact O2ResidualRDs.residual_unconditional R hPM hIrr hvars hGA hReg hLev hAlpha
end
end IntegrableSystems.CubeType.O2ChallengeProof
