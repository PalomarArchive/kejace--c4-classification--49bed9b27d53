/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.MiddleTwoTermCoordinates
public import IntegrableSystems.Classification.O2DirectPhase3.TwoTermPaths

/-!
# The literal C two-cycle four-path identity

The lower124/134 and upper2/3 equations give the coefficient cross.
Generic agreement is used only on the original ordered cube tuples.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.MiddleTwoTermPaths
noncomputable section
open Function Finset MvPolynomial O2Direct O2DirectPhase2
open MobiusGraphFactor FaceLemmaAux TwoTermPaths
open O2MainConditional O2Thm5Statement O2ListLevelTwist ParityPencil
variable {K : Type*} [Field K] [Infinite K]

/-- An actual cube equation gives the graph-ratio identity with all denominators justified. -/
theorem cube_equation {P q r : MvPolynomial (Fin 8) K}
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) {φ ψ : K × K × K × K}
    (hψ : gdet ψ ≠ 0) (hq : q ≠ 0) (hq0 : (0 : Fin 8) ∉ q.vars)
    (he : P = mobGraph φ 0 5 * q * mobGraph φ 2 7 +
      mobGraph ψ 0 5 * r * mobGraph ψ 2 7) (c : Fin 8) :
    graphRatio P φ ψ (cubeVertex c 0) (cubeVertex c 5) *
      graphRatio P φ ψ (cubeVertex c 2) (cubeVertex c 7) = coeffRatio P q r c := by
  have h := congrArg (aeval (cubeRestrict P c)) he
  simp only [aeval_cubeRestrict_eq_zero hMA hGA c, map_add, map_mul, aeval_graphValue] at h
  have hn (i j : Fin 8) (hij : i ≠ j) (hk : (1 : Fin 8) ∉ ({i, j} : Finset (Fin 8))) :
      graphValue ψ (cubeRestrict P c i) (cubeRestrict P c j) ≠ 0 := by
    simpa only [aeval_graphValue] using aeval_graph_ne hP hMA hvars hGA c hψ hij hk
  change graphValue φ (cubeRestrict P c 0) (cubeRestrict P c 5) /
      graphValue ψ (cubeRestrict P c 0) (cubeRestrict P c 5) *
      (graphValue φ (cubeRestrict P c 2) (cubeRestrict P c 7) /
        graphValue ψ (cubeRestrict P c 2) (cubeRestrict P c 7)) =
      -aeval (cubeRestrict P c) r / aeval (cubeRestrict P c) q
  field_simp [hn 0 5 (by decide) (by decide), hn 2 7 (by decide) (by decide),
    aeval_cube_ne_of_missing hP hMA hvars hGA c hq hq0]
  linear_combination -h

/-- The literal cubes1,2,5,6 give the four-path coefficient product identity. -/
theorem coeff_cross {P q r : MvPolynomial (Fin 8) K}
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars=univ)
    (hGA : GenericAgree (evalP P)) {φ ψ : K × K × K × K}
    (hψ : gdet ψ ≠ 0) (hq : q ≠ 0) (hq0 : (0 : Fin 8) ∉ q.vars)
    (he : P=mobGraph φ 0 5*q*mobGraph φ 2 7+mobGraph ψ 0 5*r*mobGraph ψ 2 7) :
    coeffRatio P q r 1*coeffRatio P q r 6=coeffRatio P q r 2*coeffRatio P q r 5 := by
  have hh (c : Fin 8) := (cube_equation hP hMA hvars hGA hψ hq hq0 he c).symm
  rw [hh 1,hh 6,hh 2,hh 5]
  change graphRatio P φ ψ 0 7*graphRatio P φ ψ 2 12*
      (graphRatio P φ ψ 3 13*graphRatio P φ ψ 8 15)=
    graphRatio P φ ψ 0 7*graphRatio P φ ψ 3 13*
      (graphRatio P φ ψ 2 12*graphRatio P φ ψ 8 15)
  ring

/-- The four copies of the middle coefficient slots in the independent eight-coordinate space. -/
def coeffMap : Fin 4 → Fin 8 → Fin 8 :=
  ![![0,0,0,1,2,0,3,0], ![0,0,0,1,4,0,5,0],
    ![0,2,0,3,6,0,7,0], ![0,4,0,5,6,0,7,0]]

/-- The two lower and two upper cubes used in the two-term path comparison. -/
def pathCube : Fin 4 → Fin 8 := ![1,2,5,6]

omit [Infinite K] in
/-- Each coefficient copy evaluates to its original actual cube placement. -/
theorem aeval_coeffMap (P Q : MvPolynomial (Fin 8) K)
    (hs : Q.vars ⊆ {1,3,4,6}) (c : Fin 4) :
    aeval (MiddleTwoTermCoordinates.coords P) (rename (coeffMap c) Q) =
      aeval (cubeRestrict P (pathCube c)) Q := by
  rw [aeval_rename]
  apply aeval_congr_vars
  intro i hi
  rcases (show i = 1 ∨ i = 3 ∨ i = 4 ∨ i = 6 by simpa using hs hi) with
    rfl | rfl | rfl | rfl <;> fin_cases c <;> rfl

/-- The cleared polynomial cross of the four coefficient copies. -/
def functionalCross (q r : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  rename (coeffMap 0) r * rename (coeffMap 3) r *
      rename (coeffMap 1) q * rename (coeffMap 2) q -
    rename (coeffMap 1) r * rename (coeffMap 2) r *
      rename (coeffMap 0) q * rename (coeffMap 3) q

omit [Infinite K] in
/-- Outside the first E2 escape, the path identity lifts to a polynomial identity
in eight independent variables. -/
theorem functionalCross_eq_zero [CharZero K] {P q r : MvPolynomial (Fin 8) K}
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) {φ ψ : K × K × K × K}
    (hψ : gdet ψ ≠ 0) (hq : q ≠ 0)
    (hqs : q.vars ⊆ {1,3,4,6}) (hrs : r.vars ⊆ {1,3,4,6})
    (he : P = mobGraph φ 0 5 * q * mobGraph φ 2 7 +
      mobGraph ψ 0 5 * r * mobGraph ψ 2 7) (hE : ¬ EscapeE2_23_26 P) :
    functionalCross q r = 0 := by
  have hq0 : (0 : Fin 8) ∉ q.vars := fun hm ↦
    (by decide : (0 : Fin 8) ∉ ({1,3,4,6} : Finset (Fin 8))) (hqs hm)
  have hc := coeff_cross hP hMA hvars hGA hψ hq hq0 he
  dsimp only [coeffRatio] at hc
  field_simp [aeval_cube_ne_of_missing hP hMA hvars hGA 1 hq hq0,
    aeval_cube_ne_of_missing hP hMA hvars hGA 2 hq hq0,
    aeval_cube_ne_of_missing hP hMA hvars hGA 5 hq hq0,
    aeval_cube_ne_of_missing hP hMA hvars hGA 6 hq hq0] at hc
  apply MiddleTwoTermCoordinates.aeval_coords_injective P hP hMA hvars
    ((genericAgree_iff (multiAffine_evalP hMA)).mp hGA).1 hE
  simp only [functionalCross, map_sub, map_mul, map_zero,
    aeval_coeffMap P q hqs, aeval_coeffMap P r hrs]
  change aeval (cubeRestrict P 1) r*aeval (cubeRestrict P 6) r*
      aeval (cubeRestrict P 2) q*aeval (cubeRestrict P 5) q-
    aeval (cubeRestrict P 2) r*aeval (cubeRestrict P 5) r*
      aeval (cubeRestrict P 1) q*aeval (cubeRestrict P 6) q=0
  linear_combination hc

end
end IntegrableSystems.CubeType.O2DirectPhase3.MiddleTwoTermPaths
