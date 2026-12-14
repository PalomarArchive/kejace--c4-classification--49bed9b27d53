module

public import IntegrableSystems.Classification.CubeTypeO2ResidualD2MovingSetup
public import IntegrableSystems.Classification.CubeTypeO2ResidualD2FirstOrder
public import IntegrableSystems.Classification.CubeTypeO2ResidualD2Cases
public import IntegrableSystems.Classification.CubeTypeO2ResidualD2Complement

/-!
# Unconditional Nonconstant-Exit D2 Exclusion (Theorem 18.3 and Corollary 18.4)

Assembles the unconditional exclusion of every nonconstant-exit doubly singular D2 shape
(**Theorem 18.3**, `d2_moving_excluded : D2MovingExcluded K`) and its vertex-complement
consequence excluding constant-exit degree-1/2 D2 shapes (**Corollary 18.4**,
`d2_constPosD1_excluded`) over every algebraically closed characteristic-zero field `K`:

1. `CubeTypeO2ResidualD2MovingSetup.unpack_d2_moving` unpacks the level factorization and
   repeated-factor structure.
2. `CubeTypeO2ResidualD2FirstOrder.d2_moving_firstOrder_table_of_factorization` (Theorem 9.3)
   classifies the generic lower-level gradient into the six exact branches (right mixed,
   left mixed, pure level-2, middle edge, outer edge `e₄`, outer edge `e₆`) with the
   required blindness and `(H3)`/`(H1)` cleared identities.
3. `CubeTypeO2ResidualD2Cases.false_of_d2_firstOrder_cases` discharges all six branches
   unconditionally using `D2MovingMixed`, `D2MovingPureSimple`, `D2MovingPureRepeated`
   (with `D2Lemma151Cert`), `D2MovingEdge`, `D2OuterEdge`, and `D2Realization`.
4. `CubeTypeO2ResidualD2Complement.d2_constPosD1_false_of_movingExcluded` transports the
   exclusion by vertex complementation (`revPoly`) to constant-exit D2 shapes with `1 ≤ deg(p)`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ResidualD2Moving

open MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Residual
open IntegrableSystems.CubeType.O2ResidualFrame
open IntegrableSystems.CubeType.O2ResidualWeightedCube
open IntegrableSystems.CubeType.O2ResidualD2Complement
open IntegrableSystems.CubeType.O2ConjS2

noncomputable section

variable {K : Type*} [Field K]

/-- **Theorem 18.3 (`docs/conjectures/o2-rds-astra.md` §18.3, unconditional)**:
No irreducible full-support multiaffine generically agreeing cube rule `R` over an
algebraically closed characteristic-zero field `K` has a nonconstant-exit doubly singular
D2 shape `IsD2MovingShape R`. -/
theorem d2_moving_excluded [CharZero K] [IsAlgClosed K] : D2MovingExcluded K := by
  intro R hGood hMov
  obtain ⟨S₀, c₀, c₀₂, ς_rem, hfac, hS₀, hS₀_d0, hS₀_d2, hc₀, hc₂, hc_eq,
      hdc0, hdc0_le, hdc1, hrem_ne, hrep⟩ := unpack_d2_moving hMov
  have hcases :=
    d2_moving_firstOrder_table_of_factorization hGood hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne
  exact false_of_d2_firstOrder_cases hGood hfac hS₀ hS₀_d0 hS₀_d2 hc₀ hc₂ hc_eq
    hdc0 hdc0_le hdc1 hrem_ne hrep hcases

/-- **Corollary 18.4 (`docs/conjectures/o2-rds-astra.md` §18.4, unconditional)**:
No irreducible full-support multiaffine generically agreeing cube rule `R` over an
algebraically closed characteristic-zero field `K` has a constant-exit D2 shape with
`1 ≤ deg(p)` (shapes `(1, 0)` and `(2, 0)`). -/
theorem d2_constPosD1_excluded [CharZero K] [IsAlgClosed K]
    {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R) (hConst : IsD2ConstPosD1Shape R) :
    False :=
  d2_constPosD1_false_of_movingExcluded d2_moving_excluded hGood hConst

end

end IntegrableSystems.CubeType.O2ResidualD2Moving
