module

public import IntegrableSystems.Classification.CubeTypeO2ResidualWeightedBetaAssembly
public import IntegrableSystems.Classification.CubeTypeO2ResidualWeightedZeroGrad

/-!
# Unconditional Constant-Exit Doubly Singular D2 Exclusion

Combines:
* `O2ResidualWeightedBetaAssembly.hasConstantExitZeroGrad_of_goodRule_constantExit` (excludes all
  mixed, pure-singleton, and pure-pair lower gradients), and
* `O2ResidualWeightedZeroGrad.false_of_goodRule_constantExit_zeroGrad` (universal Hessian rigidity
  across all eight generic charts and all seven parameter families, bypassing singular-fibre
  flatness),

to unconditionally exclude every `GoodRule R` over a characteristic-zero field with a constant exit
`y₀`, nonzero lower level pivot (`HasLowerPivotNonzero R`), and doubly singular upper pivot
(`HasDoublySingularUpperPivot R y₀`).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ResidualWeightedComplete

open MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2ResidualWeightedNormal
open IntegrableSystems.CubeType.O2ResidualWeightedBetaAssembly
open IntegrableSystems.CubeType.O2ResidualWeightedZeroGrad
open IntegrableSystems.CubeType.O2ConjS2

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- **Unconditional constant-exit doubly singular exclusion**:
no `GoodRule R` over a characteristic-zero field has a constant exit `y₀ : K` with nonzero lower
level pivot and doubly singular upper pivot. -/
theorem false_of_goodRule_constantExit
    {R : MvPolynomial (Fin 8) K} (hR : GoodRule R)
    {y₀ : K} (hLP : HasLowerPivotNonzero R)
    (hUp : HasDoublySingularUpperPivot R y₀)
    (hCE : rename levelMap (evalAtExit R y₀) = 0) : False :=
  false_of_goodRule_constantExit_zeroGrad hR hLP hUp
    (hasConstantExitZeroGrad_of_goodRule_constantExit hR hLP hUp hCE)

end
end IntegrableSystems.CubeType.O2ResidualWeightedComplete
