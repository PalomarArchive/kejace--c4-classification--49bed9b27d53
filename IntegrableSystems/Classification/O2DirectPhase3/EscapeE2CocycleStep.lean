/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.EscapeE2Lemma63O1
public import IntegrableSystems.Classification.O2DirectPhase3.EscapeE2Lemma63O3

/-!
# O2 Direct-Proof Phase 3 — `E2CocycleStep` modulo the orbit-2 separation (lane P4)

Six of the seven parts of `E2CocycleStep K` are kernel-checked (`e2Orbit1Cocycle`,
`e2Orbit3Cocycle`, `edge1Extend24`, `edge1Extend35`, `edge1SlopeProp`, `edge1SlopeT0`).  The
orbit-2 part is reduced to the exact Prop `E2Orbit2Sep K` (separated transport for the
partition `(0,2,1,4) | (3,6,5,7)`, `docs/conjectures/o2-direct-phase3.md` §6.5).

Dependency discipline: ZERO import of `CubeTypeO2MainProof*`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob*`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2

variable {K : Type*} [Field K]

/-- **`E2CocycleStep K` from the orbit-2 separation alone.** -/
theorem e2CocycleStep_of_orbit2Sep [IsAlgClosed K] [CharZero K] (h2 : E2Orbit2Sep K) :
    E2CocycleStep K :=
  e2CocycleStep_of_parts e2Orbit1Cocycle (e2Orbit2Cocycle_of_sep h2) e2Orbit3Cocycle
    edge1Extend24 edge1Extend35 edge1SlopeProp edge1SlopeT0

/-- **`EscapeE2 P → O2TriRankLE2 P`**, conditional on `E2Orbit2Sep K` only. -/
theorem o2TriRankLE2_of_escapeE2_of_orbit2Sep [IsAlgClosed K] [CharZero K] (h2 : E2Orbit2Sep K)
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hE : EscapeE2 P) : O2TriRankLE2 P :=
  o2TriRankLE2_of_escapeE2 (e2CocycleStep_of_orbit2Sep h2) hirr hMA hvars hGA hE

end IntegrableSystems.CubeType.O2DirectPhase3
