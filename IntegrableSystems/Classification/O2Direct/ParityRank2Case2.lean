module

public import IntegrableSystems.Classification.O2Direct.ParityRank2Case2Part1
public import IntegrableSystems.Classification.O2Direct.ParityRank2Case2Part2
public import IntegrableSystems.Classification.O2Direct.ParityRank2Case2Part3
public import IntegrableSystems.Classification.O2Direct.ParityRank2Case2Part4
public import IntegrableSystems.Classification.O2Direct.ParityRank2Case2Part5

/-!
# O2-PAR2 Case 2 (`s₀ = 2` ⇒ `False`)

Direct, zero-Singular, zero-ODE proof of Theorem 4.2:
no irreducible, full-support, multi-affine GA parity-rank-2 rule with `IsLowerRank4 d` and
`IsLowerRank4 d.revData` can have pivot rank `2` (`IsPivotRank2 d`).

## Proof architecture
1. From `IsPivotRank2 d` (`det Ω^{(0)} = 0` and some `2 × 2` minor nonzero), extract a unique
   nonzero right-kernel vector `v = (v₀, v₁, v₂)` of `d.omega0` (with at least 2 nonzero entries,
   since every column of `d.omega0` is nonzero) and left-kernel scalars `α, β` expressing row `r₃`
   in terms of rows `(r₁, r₂)`.
2. From `exists_pivot_space_of_lowerRank4`, show `dim {u ∈ span U : ∀ ℓ, omega0At d ℓ *ᵥ π_ℓ(u) = 0} ≤ 1`,
   producing `w, V₀, V₁ ∈ span U` (all free of `X₀, X₇` and satisfying the upper-cube equation)
   with `w ≠ 0` in the common kernel and `omega0At d ℓ *ᵥ π_ℓ(V_i) = e_i` on rows `(r₁, r₂)`,
   forcing `α, β ∈ K` to be constants.
3. Dispatch on the support of `v`:
   - Support `{4, 6}` (`v₁ = 0`): forces `w = 0`, immediate contradiction.
   - Support `{4, 5, 6}`: `v = (f(X₄), f(X₅), f(X₆))`, `N^{-1}` has rows `g_i(y) - g_i(x)` and
     `g_i(z) - g_i(x)`, and `D(N(0,0)/N(1,0)) = 0` forces `g₁ = c g₀ + d` via `∂₅ ∂₆ |_{X₆=X₅}`,
     contradicting `det(N^{-1}) ≠ 0`.
   - Support `{4, 5}` (and symmetrically `{5, 6}`): `v = (f(X₄), f(X₅), 0)` with `f''' = 0`,
     `Q^{-1}` gives `p₁ = c p₀ + d` and `f(t) p₀'(t) = κ ≠ 0`, ruling out simple roots of `f`;
     normalizing `f = 1` via `cubePullConst` forces `Φ = (h₀(X₀) - X₆)/(X₄ - X₅)` and
     `Ψ = m((h₇(X₇) - X₁)/(X₂ - X₃))`, killed universally by specializing `x₃ = x₄` on `solCoord`!

Zero dependency on `CubeTypeO2MainProof`, `CubeTypeO2ConjS*`, `CubeTypeO2Residual*`, or
`CubeTypeO2CommonMob`.
-/
