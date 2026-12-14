module

public import IntegrableSystems.Classification.CubeTypeO2ResidualRRegFace
public import IntegrableSystems.Classification.CubeTypeO2ResidualRRegVertex

/-!
# Theorem 94.1: Exclusion of Regular Level Data (`O2Residual.RReg`)

Paper: `docs/conjectures/o2-jet-tower.md` §§84, 90–94 (Proposition 84.3, Theorems 91.5, 92.4,
93.4, 94.1).

This module assembles the proof of `O2Residual.RReg (K := K)` over an algebraically closed
characteristic-zero field `K`, modulo the two explicitly named finite CAS-certified vertex
propositions `Prop931` and `Prop933` from `CubeTypeO2ResidualRRegVertex.lean`
(`scripts/cas/o2-jet-theory/results/split-vertex-exact.txt`):
* `splitDatum_of_levelDatumReg` extracts a `SplitDatum R` from `LevelDatumReg R`;
* `prop843` classifies the first-order pattern into face `(F)`, edge `(E)`, or vertex `(V)`;
* `not_face` (Theorem 91.5) excludes `IsFaceP`, `IsFaceQ`, `IsFaceR`;
* `not_edge` (Theorem 92.4) excludes `IsEdge4`, `IsEdge5`, `IsEdge6`;
* `not_vertex` (Theorem 93.4) excludes `IsVertex` given `Prop931` and `Prop933`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ResidualRReg

open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2Residual

/-- **Theorem 94.1 (`O2Residual.RReg`)**: over an algebraically closed field of characteristic zero,
an irreducible full-support split multiaffine rule `R` with `GenericAgree (evalP R)` admits no
regular level datum (`¬ LevelDatumReg R`), modulo the two finite CAS-certified vertex propositions
`Prop931` and `Prop933`. -/
theorem rreg {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (h931 : Prop931 (K := K)) (h933 : Prop933 (K := K)) :
    O2Residual.RReg (K := K) := by
  intro R hR hIrr hvars hGA hsp hreg
  let D : SplitDatum R := splitDatum_of_levelDatumReg hR hsp hreg
  rcases prop843 hR hGA hsp D with hfp | hfq | hfr | he4 | he5 | he6 | hv
  · exact not_face hR hIrr hvars hGA hsp D (Or.inl hfp)
  · exact not_face hR hIrr hvars hGA hsp D (Or.inr (Or.inl hfq))
  · exact not_face hR hIrr hvars hGA hsp D (Or.inr (Or.inr hfr))
  · exact not_edge hR hIrr hvars hGA hsp D (Or.inl he4)
  · exact not_edge hR hIrr hvars hGA hsp D (Or.inr (Or.inl he5))
  · exact not_edge hR hIrr hvars hGA hsp D (Or.inr (Or.inr he6))
  · exact not_vertex hR hIrr hvars hGA hsp D hv h931 h933

end IntegrableSystems.CubeType.O2ResidualRReg
