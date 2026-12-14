module

public import IntegrableSystems.Classification.O2Direct.ParityRank2Pivot1Part1
public import IntegrableSystems.Classification.O2Direct.ParityRank2Pivot1Part2
public import IntegrableSystems.Classification.O2Direct.ParityRank2Pivot1Part3
public import IntegrableSystems.Classification.O2Direct.ParityRank2Pivot1Part4
public import IntegrableSystems.Classification.O2Direct.ParityRank2Pivot1Part5

/-!
# O2-PAR2 Case 1 (Steps 4–5): Complete Classification of `IsPivotRank1`

Direct, purely algebraic, zero-Singular proof of `irrClass_of_isPivotRank1`:
every irreducible, full-support, multi-affine GA parity-rank-2 rule `P` with
`d.IsLowerRank4`, `d.revData.IsLowerRank4`, `d.IsPivotRank1`, and `d.revData.IsPivotRank1`
over `[IsAlgClosed K] [CharZero K]` lies in `IrrClass P` (specifically affine or
complementary binomial, up to common Möbius pullback).

## Proof architecture
1. **Transport of `IsLowerRank4`** under `gl2Change` and `cubePullConst` (via row/column
   scaling of `lowerJac`).
2. **Step 4 (`oddTuple` PDE)**: when `d.Psi = X₇ + G` (or `d.Psi = X₇ * G`), differentiating
   `oddCubeFun d 4 ∘ oddCubeFun d 5` wrt `X 10` and `oddCubeFun d 6 ∘ oddCubeFun d 7` wrt `X 5`
   and eliminating `∂₅ w₄ / ∂₅ w₃` and `∂₁₀ w₂ / ∂₁₀ w₁` via `aeval_oddTuple_injective_of_isLowerRank4`
   yields `step4_c` and `step4_a` in `RatF (Fin 8) K`. Differentiating `step4_c` wrt `X 3` kills
   `Add_e × Mul_o` (and `Mul_e × Add_o` via `d.revData`) and forces `m` to be affine in
   `Add_e × Add_o` and monomial `κ t^{±1}` in `Mul_e × Mul_o`.
3. **Step 5A (`Add × Add`)**: `∂₀(up 4 - up 5) = 0` gives `(∂₄ + ∂₅ + ∂₆)(P_e / Q_e) = κ`,
   so `Q_e` is linear with `q₄ + q₅ + q₆ = 0`; `step4_c` and `step4_a` force `q₆ = q₄ = 0`,
   hence `Q_e` constant and `F, G, h₀` all linear ⇒ `totalDegree ≤ 1` ⇒ `irrClass_of_totalDegree_le_one`.
4. **Step 5B (`Mul × Mul`)**: `∂₀ log(up 4 / up 5) = 0` makes `P_e, Q_e` homogeneous;
   `step4_c` and `step4_a` depend only on `R = P_e * Q_e` and force `R(x,x,c)` and `R(a,y,y)` to
   be monomials; evaluating `step4_c` at `(2, 1, 3, 5)` kills all 5 non-monomial cases, leaving
   disjoint monomials `P_e, Q_e` ⇒ `G, h₀` monomials ⇒ `irrClass_of_complementary_binomial`.

Zero dependency on `CubeTypeO2MainProof`, `CubeTypeO2ConjS*`, `CubeTypeO2Residual*`, or
`CubeTypeO2CommonMob`.
-/
