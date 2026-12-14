/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.TwoTermCoordinates
public import IntegrableSystems.Classification.O2DirectPhase3.MobiusGraphFactor
public import IntegrableSystems.Classification.O2DirectPhase2.Edge2PairStep12

/-!
# The actual two-term four-path identity

The all-cube generic-point kernel justifies every graph and coefficient
denominator. The two lower and two upper equations give a coefficient
cross identity with literal global vertex labels. Outside `E2_23_26`,
the eight-coordinate independence theorem lifts it to a polynomial
identity in independent variables. This checks Step 2 and the initial
identity of Step 3 of private-graph Theorem B; multiplicative separation
and the final `E2_12_24` witness remain separate obligations.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.TwoTermPaths

open Function Finset MvPolynomial O2Direct O2DirectPhase2
open MobiusGraphFactor FaceLemmaAux
open O2MainConditional O2Thm5Statement O2ListLevelTwist ParityPencil

noncomputable section

variable {K : Type*} [Field K] [Infinite K]

/-- A nonzero polynomial missing a slot cannot vanish on any actual cube of an irreducible full-support rule. -/
theorem aeval_cube_ne_of_missing {P Q : MvPolynomial (Fin 8) K}
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) (c : Fin 8) (hQ : Q ≠ 0)
    {i : Fin 8} (hi : i ∉ Q.vars) : aeval (cubeRestrict P c) Q ≠ 0 := by
  intro hz
  exact hi ((vars_subset_of_dvd hQ
    (dvd_of_aeval_cubeRestrict_zero_any hP hMA hvars hGA c hz))
      (hvars.symm ▸ mem_univ i))

/-- Evaluate a Mobius graph on two elements of the actual solution field. -/
def graphValue (m : K × K × K × K) (x y : RatF (Fin 11) K) : RatF (Fin 11) K :=
  (algebraMap K _ m.2.2.1 * x + algebraMap K _ m.2.2.2) * y -
    (algebraMap K _ m.1 * x + algebraMap K _ m.2.1)

omit [Infinite K] in
/-- Polynomial graph evaluation agrees with the two-value formula. -/
theorem aeval_graphValue (x : Fin 8 → RatF (Fin 11) K)
    (m : K × K × K × K) (i j : Fin 8) :
    aeval x (mobGraph m i j) = graphValue m (x i) (x j) := by
  simp [mobGraph, graphValue]

/-- An invertible graph on two slots stays nonzero on any actual cube when a third slot is available. -/
theorem aeval_graph_ne {P : MvPolynomial (Fin 8) K}
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) (c : Fin 8)
    {m : K × K × K × K} (hm : gdet m ≠ 0)
    {i j k : Fin 8} (hij : i ≠ j) (hk : k ∉ ({i, j} : Finset (Fin 8))) :
    aeval (cubeRestrict P c) (mobGraph m i j) ≠ 0 := by
  exact aeval_cube_ne_of_missing hP hMA hvars hGA c
    (irreducible_mobGraph hm hij).ne_zero
    (fun h ↦ hk ((vars_mobGraph hm hij) ▸ h))

/-- The ratio of two graph values at a pair of global solution vertices. -/
def graphRatio (P : MvPolynomial (Fin 8) K) (φ ψ : K × K × K × K)
    (i j : Fin 16) : RatF (Fin 11) K :=
  graphValue φ (solCoord P i) (solCoord P j) /
    graphValue ψ (solCoord P i) (solCoord P j)

/-- The coefficient ratio at an actual cube. -/
def coeffRatio (P q r : MvPolynomial (Fin 8) K) (c : Fin 8) : RatF (Fin 11) K :=
  -aeval (cubeRestrict P c) r / aeval (cubeRestrict P c) q

/-- A two-term actual cube equation gives the graph-ratio identity, with all denominators justified. -/
theorem cube_equation {P q r : MvPolynomial (Fin 8) K}
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) {φ ψ : K × K × K × K}
    (hψ : gdet ψ ≠ 0) (hq : q ≠ 0) (hq0 : (0 : Fin 8) ∉ q.vars)
    (he : P = mobGraph φ 0 4 * q * mobGraph φ 3 7 +
      mobGraph ψ 0 4 * r * mobGraph ψ 3 7) (c : Fin 8) :
    graphRatio P φ ψ (cubeVertex c 0) (cubeVertex c 4) *
      graphRatio P φ ψ (cubeVertex c 3) (cubeVertex c 7) = coeffRatio P q r c := by
  have h := congrArg (aeval (cubeRestrict P c)) he
  simp only [aeval_cubeRestrict_eq_zero hMA hGA c, map_add, map_mul, aeval_graphValue] at h
  have hn (i j : Fin 8) (hij : i ≠ j) (hk : (2 : Fin 8) ∉ ({i, j} : Finset (Fin 8))) :
      graphValue ψ (cubeRestrict P c i) (cubeRestrict P c j) ≠ 0 := by
    simpa only [aeval_graphValue] using aeval_graph_ne hP hMA hvars hGA c hψ hij hk
  change graphValue φ (cubeRestrict P c 0) (cubeRestrict P c 4) /
      graphValue ψ (cubeRestrict P c 0) (cubeRestrict P c 4) *
      (graphValue φ (cubeRestrict P c 3) (cubeRestrict P c 7) /
        graphValue ψ (cubeRestrict P c 3) (cubeRestrict P c 7)) =
      -aeval (cubeRestrict P c) r / aeval (cubeRestrict P c) q
  field_simp [hn 0 4 (by decide) (by decide), hn 3 7 (by decide) (by decide),
    aeval_cube_ne_of_missing hP hMA hvars hGA c hq hq0]
  linear_combination -h

/-- The literal cubes 0,1,6,7 give the four-path coefficient product identity. -/
theorem coeff_cross {P q r : MvPolynomial (Fin 8) K}
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) {φ ψ : K × K × K × K}
    (hψ : gdet ψ ≠ 0) (hq : q ≠ 0) (hq0 : (0 : Fin 8) ∉ q.vars)
    (he : P = mobGraph φ 0 4 * q * mobGraph φ 3 7 +
      mobGraph ψ 0 4 * r * mobGraph ψ 3 7) :
    coeffRatio P q r 0 * coeffRatio P q r 7 =
      coeffRatio P q r 1 * coeffRatio P q r 6 := by
  have hh (c : Fin 8) := (cube_equation hP hMA hvars hGA hψ hq hq0 he c).symm
  rw [hh 0, hh 7, hh 1, hh 6]
  change graphRatio P φ ψ 0 5 * graphRatio P φ ψ 3 11 *
      (graphRatio P φ ψ 4 12 * graphRatio P φ ψ 10 15) =
    graphRatio P φ ψ 0 5 * graphRatio P φ ψ 4 12 *
      (graphRatio P φ ψ 3 11 * graphRatio P φ ψ 10 15)
  ring

/-- The four copies of the middle coefficient slots in the independent eight-coordinate space. -/
def coeffMap : Fin 4 → Fin 8 → Fin 8 :=
  ![![0, 0, 1, 0, 0, 2, 3, 0], ![0, 0, 1, 0, 0, 4, 5, 0],
    ![0, 2, 3, 0, 0, 6, 7, 0], ![0, 4, 5, 0, 0, 6, 7, 0]]

/-- The two lower and two upper cubes used in the two-term path comparison. -/
def pathCube : Fin 4 → Fin 8 := ![0, 1, 6, 7]

omit [Infinite K] in
/-- Each coefficient copy evaluates to its original actual cube placement. -/
theorem aeval_coeffMap (P Q : MvPolynomial (Fin 8) K)
    (hs : Q.vars ⊆ {1, 2, 5, 6}) (c : Fin 4) :
    aeval (TwoTermCoordinates.coords P) (rename (coeffMap c) Q) =
      aeval (cubeRestrict P (pathCube c)) Q := by
  rw [aeval_rename]
  apply aeval_congr_vars
  intro i hi
  rcases (show i = 1 ∨ i = 2 ∨ i = 5 ∨ i = 6 by simpa using hs hi) with
    rfl | rfl | rfl | rfl <;> fin_cases c <;> rfl

/-- The cleared polynomial cross of the four coefficient copies. -/
def functionalCross (q r : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  rename (coeffMap 0) r * rename (coeffMap 3) r *
      rename (coeffMap 1) q * rename (coeffMap 2) q -
    rename (coeffMap 1) r * rename (coeffMap 2) r *
      rename (coeffMap 0) q * rename (coeffMap 3) q

omit [Infinite K] in
/-- Outside the first E2 escape, the actual path identity lifts to a polynomial identity in eight independent variables. -/
theorem functionalCross_eq_zero [CharZero K] {P q r : MvPolynomial (Fin 8) K}
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) {φ ψ : K × K × K × K}
    (hψ : gdet ψ ≠ 0) (hq : q ≠ 0)
    (hqs : q.vars ⊆ {1, 2, 5, 6}) (hrs : r.vars ⊆ {1, 2, 5, 6})
    (he : P = mobGraph φ 0 4 * q * mobGraph φ 3 7 +
      mobGraph ψ 0 4 * r * mobGraph ψ 3 7) (hE : ¬ EscapeE2_23_26 P) :
    functionalCross q r = 0 := by
  have hq0 : (0 : Fin 8) ∉ q.vars := fun hm ↦
    (by decide : (0 : Fin 8) ∉ ({1, 2, 5, 6} : Finset (Fin 8))) (hqs hm)
  have hc := coeff_cross hP hMA hvars hGA hψ hq hq0 he
  dsimp only [coeffRatio] at hc
  field_simp [aeval_cube_ne_of_missing hP hMA hvars hGA 0 hq hq0,
    aeval_cube_ne_of_missing hP hMA hvars hGA 1 hq hq0,
    aeval_cube_ne_of_missing hP hMA hvars hGA 6 hq hq0,
    aeval_cube_ne_of_missing hP hMA hvars hGA 7 hq hq0] at hc
  apply TwoTermCoordinates.aeval_coords_injective P hP hMA hvars
    ((genericAgree_iff (multiAffine_evalP hMA)).mp hGA).1 hE
  simp only [functionalCross, map_sub, map_mul, map_zero,
    aeval_coeffMap P q hqs, aeval_coeffMap P r hrs]
  change aeval (cubeRestrict P 0) r * aeval (cubeRestrict P 7) r *
      aeval (cubeRestrict P 1) q * aeval (cubeRestrict P 6) q -
    aeval (cubeRestrict P 1) r * aeval (cubeRestrict P 6) r *
      aeval (cubeRestrict P 0) q * aeval (cubeRestrict P 7) q = 0
  linear_combination hc

end
end IntegrableSystems.CubeType.O2DirectPhase3.TwoTermPaths
