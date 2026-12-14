module

public import IntegrableSystems.Classification.CubeTypeO2ResidualRDsBridge
public import IntegrableSystems.Classification.CubeTypeO2ResidualD1ReductionAlignedPrime
public import IntegrableSystems.Classification.CubeTypeO2ResidualD2MovingAssembly

/-!
# Unconditional Proof of `O2Residual.RDs` and `residual`

Combines the unconditional branch exclusions:
* `O2ResidualD1Direct.nonbinaryExitExcluded` (nonbinary D1)
* `O2ResidualD1ReductionAlignedPrime.d1BinaryAffineToAlternatingJet_unconditional` (binary D1)
* `O2ResidualD2Moving.d2_moving_excluded` (nonconstant-exit D2, Theorem 18.3, and its
  vertex-complement Corollary 18.4)
* `O2ResidualWeightedComplete.false_of_goodRule_constantExit` (constant-exit D2 `(0, 0)`)
* `O2ResidualRReg.rreg_unconditional` (regular split level data)
* `O2ResidualR84.r84` (non-split level regularity)

through `O2ResidualRDsBridge` to prove `O2Residual.RDs` and the exact `residual` input
of `O2ConjS.o2_main_decl_of_residual` unconditionally over every algebraically closed
field of characteristic zero.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ResidualRDs

open MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2Thm5Statement
open IntegrableSystems.CubeType.O2Residual
open IntegrableSystems.CubeType.O2ResidualRDsBridge
open IntegrableSystems.CubeType.O2ResidualD1ReductionAlignedPrime
open IntegrableSystems.CubeType.O2ResidualD2Moving

noncomputable section

variable {K : Type*} [Field K]

/-- **Unconditional `O2Residual.RDs`**: no irreducible full-support multiaffine generically
agreeing cube rule over an algebraically closed characteristic-zero field has a doubly
singular non-type-`(α)` split level polynomial. -/
theorem rds_unconditional [CharZero K] [IsAlgClosed K] : O2Residual.RDs (K := K) :=
  rds_of_branches d1BinaryAffineToAlternatingJet_unconditional d2_moving_excluded

/-- **Unconditional `residual`**: every irreducible full-support multiaffine generically
agreeing cube rule over an algebraically closed characteristic-zero field that is not
jet-regular, level-regular, or type `(α)` lies in `IrrClass`. -/
theorem residual_unconditional [CharZero K] [IsAlgClosed K] :
    ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → ¬ RegJet R → ¬ LevelReg R → ¬ TypeAlpha R → IrrClass R :=
  residual_of_branches d1BinaryAffineToAlternatingJet_unconditional d2_moving_excluded

end

end IntegrableSystems.CubeType.O2ResidualRDs
