/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.EscapeE2

/-!
# O2 Direct-Proof Phase 3 — the `E2CocycleStep`: statements of the parts (lane P4)

`E2CocycleStep K` (`EscapeE2.lean`) is split into the exact steps of the paper proof in
`docs/conjectures/o2-direct-phase3.md` §5 (lane P4).  This module only *states* the parts and
proves the assembly; each part is a named `Prop`.

Notation.  For univariate `U V : Polynomial K`, `PairSlope U V i j P` says that on `P = 0`
the slope of the slot pair `(i, j)` is `∂_i P / ∂_j P = U(X_j) / V(X_i)`.

The parts:

* `E2Orbit1Cocycle`, `E2Orbit3Cocycle` (PGL₂ cocycle on the 4-cube, orbits 1 and 3): the bilinear
  representation gives rank `≤ 2` across its own face partition, or the slope of the bilinear
  pencil is free of the base edge, i.e. the two slope pairs are *pure* pair slopes.
* `E2Orbit2Cocycle` (orbit 2): the bilinear representation always gives `Face12RankLE2`.
* `Edge1Extend24`, `Edge1Extend35`: two pure pair slopes on direction-1 edges extend to all four
  direction-1 edges (first-order 4-cube argument).
* `Edge1SlopeProp`: pure slopes on the pairs `(0,1)`, `(2,4)` force `U = c₀ · V`.
* `Edge1SlopeT0`: all four pure pair slopes `c₀ V(X_j) / V(X_i)` force `ZeroFirstOrderType`.

`e2CocycleStep_of_parts` assembles them, using the kernel-checked `(T0)` theorem
`irrClass_of_zeroFirstOrderType` and `o2TriRankLE2_of_irrClass`.

Dependency discipline: ZERO import of `CubeTypeO2MainProof*`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob*`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2

noncomputable section

variable {K : Type*} [Field K]

/-- **Pure pair slope.** On `P = 0`, `∂_i P / ∂_j P = U(X_j) / V(X_i)`:
`P ∣ ∂_i P · V(X_i) - ∂_j P · U(X_j)`. -/
def PairSlope (U V : Polynomial K) (i j : Fin 8) (P : MvPolynomial (Fin 8) K) : Prop :=
  P ∣ pderiv i P * liftPoly8 i V - pderiv j P * liftPoly8 j U

/-- Two slot pairs carry the same pure pair slope `U(X_j) / V(X_i)`, with `U, V ≠ 0`. -/
def E2PairSlopes (i j i' j' : Fin 8) (P : MvPolynomial (Fin 8) K) : Prop :=
  ∃ U V : Polynomial K, U ≠ 0 ∧ V ≠ 0 ∧ PairSlope U V i j P ∧ PairSlope U V i' j' P

/-- All four direction-1 edges `(0,1)`, `(2,4)`, `(3,5)`, `(6,7)` carry the pure pair slope
`U(X_j) / V(X_i)`. -/
def Edge1Slopes (U V : Polynomial K) (P : MvPolynomial (Fin 8) K) : Prop :=
  PairSlope U V 0 1 P ∧ PairSlope U V 2 4 P ∧ PairSlope U V 3 5 P ∧ PairSlope U V 6 7 P

/-! ## The named parts -/

/-- **Orbit 1 cocycle step.** For the partition `{0,1,2,4} | {3,5,6,7}` with slope pair
`(2,4)`: face rank `≤ 2`, or the slope pairs `(2,4)`, `(6,7)` are pure. -/
def E2Orbit1Cocycle (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] : Prop :=
  ∀ {P : MvPolynomial (Fin 8) K}, Irreducible P → PolyMA P → P.vars = Finset.univ →
    GenericAgree (evalP P) → BilinData face12LoMap face12HiMap P →
    Face12RankLE2 P ∨ E2PairSlopes 2 4 6 7 P

/-- **Orbit 2 cocycle step.** For the partition `{0,2,1,4} | {3,6,5,7}` with slope pair
`(1,4)`: face rank `≤ 2`. -/
def E2Orbit2Cocycle (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] : Prop :=
  ∀ {P : MvPolynomial (Fin 8) K}, Irreducible P → PolyMA P → P.vars = Finset.univ →
    GenericAgree (evalP P) → BilinData e2Lo2 e2Hi2 P → Face12RankLE2 P

/-- **Orbit 3 cocycle step.** For the partition `{0,1,3,5} | {2,4,6,7}` with slope pair
`(3,5)`: face rank `≤ 2`, or the slope pairs `(3,5)`, `(6,7)` are pure. -/
def E2Orbit3Cocycle (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] : Prop :=
  ∀ {P : MvPolynomial (Fin 8) K}, Irreducible P → PolyMA P → P.vars = Finset.univ →
    GenericAgree (evalP P) → BilinData face13LoMap face13HiMap P →
    Face13RankLE2 P ∨ E2PairSlopes 3 5 6 7 P

/-- **Extension from `(2,4)`, `(6,7)`** to all four direction-1 edges. -/
def Edge1Extend24 (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] : Prop :=
  ∀ {P : MvPolynomial (Fin 8) K}, Irreducible P → PolyMA P → P.vars = Finset.univ →
    GenericAgree (evalP P) → ∀ {U V : Polynomial K}, U ≠ 0 → V ≠ 0 →
    PairSlope U V 2 4 P → PairSlope U V 6 7 P → Edge1Slopes U V P

/-- **Extension from `(3,5)`, `(6,7)`** to all four direction-1 edges. -/
def Edge1Extend35 (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] : Prop :=
  ∀ {P : MvPolynomial (Fin 8) K}, Irreducible P → PolyMA P → P.vars = Finset.univ →
    GenericAgree (evalP P) → ∀ {U V : Polynomial K}, U ≠ 0 → V ≠ 0 →
    PairSlope U V 3 5 P → PairSlope U V 6 7 P → Edge1Slopes U V P

/-- **Proportionality `(J)`.** Pure slopes on `(0,1)` and `(2,4)` force `U = c₀ · V`. -/
def Edge1SlopeProp (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] : Prop :=
  ∀ {P : MvPolynomial (Fin 8) K}, Irreducible P → PolyMA P → P.vars = Finset.univ →
    GenericAgree (evalP P) → ∀ {U V : Polynomial K}, U ≠ 0 → V ≠ 0 →
    PairSlope U V 0 1 P → PairSlope U V 2 4 P →
    ∃ c0 : K, c0 ≠ 0 ∧ U = Polynomial.C c0 * V

/-- **Weighted gradient is constant.** All four pure pair slopes `c₀ V(X_j) / V(X_i)` force
uniform first-order type. -/
def Edge1SlopeT0 (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] : Prop :=
  ∀ {P : MvPolynomial (Fin 8) K}, Irreducible P → PolyMA P → P.vars = Finset.univ →
    GenericAgree (evalP P) → ∀ {V : Polynomial K} {c0 : K}, V ≠ 0 → c0 ≠ 0 →
    Edge1Slopes (Polynomial.C c0 * V) V P → ZeroFirstOrderType P

/-! ## Assembly -/

/-- `E2PairSlopes`, through the extension, proportionality and `(T0)` parts, gives
`O2TriRankLE2`. -/
theorem o2TriRankLE2_of_edge1Slopes [IsAlgClosed K] [CharZero K]
    (hJ : Edge1SlopeProp K) (hT0 : Edge1SlopeT0 K)
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) {U V : Polynomial K} (hU : U ≠ 0) (hV : V ≠ 0)
    (h : Edge1Slopes U V P) : O2TriRankLE2 P := by
  have : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨c0, hc0, rfl⟩ := hJ hirr hMA hvars hGA hU hV h.1 h.2.1
  exact o2TriRankLE2_of_irrClass hMA
    (irrClass_of_zeroFirstOrderType hirr hMA hvars hGA (hT0 hirr hMA hvars hGA hV hc0 h))

/-- **`E2CocycleStep` from its parts.** -/
theorem e2CocycleStep_of_parts [IsAlgClosed K] [CharZero K]
    (h1 : E2Orbit1Cocycle K) (h2 : E2Orbit2Cocycle K) (h3 : E2Orbit3Cocycle K)
    (hE24 : Edge1Extend24 K) (hE35 : Edge1Extend35 K)
    (hJ : Edge1SlopeProp K) (hT0 : Edge1SlopeT0 K) : E2CocycleStep K := by
  intro P hirr hMA hvars hGA hB
  rcases hB with hB | hB | hB
  · rcases h1 hirr hMA hvars hGA hB with hF | ⟨U, V, hU, hV, h24, h67⟩
    · exact Or.inl (Or.inl hF)
    · exact Or.inr (o2TriRankLE2_of_edge1Slopes hJ hT0 hirr hMA hvars hGA hU hV
        (hE24 hirr hMA hvars hGA hU hV h24 h67))
  · exact Or.inl (Or.inl (h2 hirr hMA hvars hGA hB))
  · rcases h3 hirr hMA hvars hGA hB with hF | ⟨U, V, hU, hV, h35, h67⟩
    · exact Or.inl (Or.inr (Or.inr hF))
    · exact Or.inr (o2TriRankLE2_of_edge1Slopes hJ hT0 hirr hMA hvars hGA hU hV
        (hE35 hirr hMA hvars hGA hU hV h35 h67))

end

end IntegrableSystems.CubeType.O2DirectPhase3
