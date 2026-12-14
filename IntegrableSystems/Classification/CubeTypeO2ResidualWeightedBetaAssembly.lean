module

public import IntegrableSystems.Classification.CubeTypeO2ResidualWeightedBetaPair

/-!
# Unconditional constant-exit reduction to zero lower gradient (beta branch assembly)

Notes: `docs/conjectures/o2-rds-astra.md` §§31–34 and §42.

Combines:
* `O2ResidualWeightedBetaSingleton.zeroGrad_or_purePair_of_constantExit` (which excludes all mixed
  and pure-singleton lower gradients), and
* `O2ResidualWeightedBetaPair.false_of_pure_pair_lowerGrad` (which excludes all pure-pair lower
  gradients),

to prove unconditionally that every irreducible multiaffine generically agreeing cube rule `R` with
`7 ∈ R.vars` (in particular, every `O2ConjS2.GoodRule R`), constant lower exit `y₀`, nonzero lower
level pivot (`HasLowerPivotNonzero R`), and doubly singular upper pivot
(`HasDoublySingularUpperPivot R y₀`) MUST have vanishing lower gradient
(`HasConstantExitZeroGrad R y₀`).

This reduces the entire constant-exit doubly singular beta branch directly to primary's
`O2ResidualWeightedZeroGrad.false_of_goodRule_constantExit_zeroGrad`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ResidualWeightedBetaAssembly

open MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2ResidualWeightedNormal
open IntegrableSystems.CubeType.O2ResidualWeightedBetaLead
open IntegrableSystems.CubeType.O2ResidualWeightedBetaSingleton
open IntegrableSystems.CubeType.O2ResidualWeightedBetaPair
open IntegrableSystems.CubeType.O2ConjSInfra

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- **Unconditional constant-exit zero-gradient reduction (raw rule hypotheses)**:
every irreducible multiaffine generically agreeing cube rule with `7 ∈ R.vars`, constant exit `y₀`,
nonzero lower pivot, and doubly singular upper pivot satisfies `HasConstantExitZeroGrad R y₀`. -/
theorem hasConstantExitZeroGrad_of_constantExit {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (hIrr : Irreducible R) (h7 : (7 : Fin 8) ∈ R.vars)
    (hGA : GenericAgree (evalP R)) {y₀ : K} (hLP : HasLowerPivotNonzero R)
    (hUp : HasDoublySingularUpperPivot R y₀)
    (hCE : rename levelMap (evalAtExit R y₀) = 0) :
    HasConstantExitZeroGrad R y₀ := by
  rcases zeroGrad_or_purePair_of_constantExit hR hIrr h7 hGA hLP hUp hCE with hZG | hpair
  · exact hZG
  · exact absurd (false_of_pure_pair_lowerGrad hR hIrr h7 hGA hLP hCE hpair) False.elim

/-- **Unconditional constant-exit zero-gradient reduction (`O2ConjS2.GoodRule`)**:
direct handoff to `O2ResidualWeightedZeroGrad.false_of_goodRule_constantExit_zeroGrad`. -/
theorem hasConstantExitZeroGrad_of_goodRule_constantExit {R : MvPolynomial (Fin 8) K}
    (hR : O2ConjS2.GoodRule R) {y₀ : K} (hLP : HasLowerPivotNonzero R)
    (hUp : HasDoublySingularUpperPivot R y₀)
    (hCE : rename levelMap (evalAtExit R y₀) = 0) :
    HasConstantExitZeroGrad R y₀ :=
  hasConstantExitZeroGrad_of_constantExit hR.1 hR.2.1 (hR.2.2.1 ▸ Finset.mem_univ 7) hR.2.2.2
    hLP hUp hCE

end
end IntegrableSystems.CubeType.O2ResidualWeightedBetaAssembly
