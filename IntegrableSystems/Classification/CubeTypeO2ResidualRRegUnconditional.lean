module

public import IntegrableSystems.Classification.CubeTypeO2ResidualRReg
public import IntegrableSystems.Classification.CubeTypeO2ResidualRRegVertexCert931
public import IntegrableSystems.Classification.CubeTypeO2ResidualRRegVertexCert933

/-!
# Unconditional Theorem 94.1 (`O2Residual.RReg`)

Paper: `docs/conjectures/o2-jet-tower.md` §§84, 90–94 (Proposition 84.3, Theorems 91.5, 92.4,
93.4, 94.1).

This module discharges the two remaining upper-vertex hypotheses `Prop931` and `Prop933` via the
purely algebraic proofs in `CubeTypeO2ResidualRRegVertexCert931` and
`CubeTypeO2ResidualRRegVertexCert933`, assembling the **unconditional** theorem
`rreg_unconditional : O2Residual.RReg (K := K)` over any algebraically closed characteristic-zero
field `K`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ResidualRReg

open IntegrableSystems.CubeType.O2Residual

/-- **Unconditional Theorem 94.1 (`O2Residual.RReg`)**: over an algebraically closed field of
characteristic zero, an irreducible full-support split multiaffine rule `R` with
`GenericAgree (evalP R)` admits no regular level datum (`¬ LevelDatumReg R`). -/
theorem rreg_unconditional {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] :
    O2Residual.RReg (K := K) :=
  rreg prop931 prop933

end IntegrableSystems.CubeType.O2ResidualRReg
