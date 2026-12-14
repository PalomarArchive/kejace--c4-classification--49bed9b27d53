/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.EscapeE2CocycleBase

/-!
# O2 Direct-Proof Phase 3 — proportionality `(J)` of two pure pair slopes (lane P4)

Proves `edge1SlopeProp : Edge1SlopeProp K`: pure pair slopes `U(X_j) / V(X_i)` on the
direction-1 slot pairs `(0,1)` and `(2,4)` force `U = c₀ · V`.

Proof.  On the generic 4-cube solution, apply the vector field
`δ = V(x)V(x₁)V(x₂) ∂_x − U(x₁)V(x₁)V(x₂) ∂_{x₁} − U(x₂)V(x₁)V(x₂) ∂_{x₂} + U(x₂)U(x₁₂)V(x₁) ∂_{x₁₂}`
to the eight cube equations.  The slope relations make `δ` kill `x₁₂₃, x₁₂₄, x₁₃₄, x₂₃₄, T`;
the cube `T₁` (slots `0, 1` at `x₁, x₁₂`) then gives `U(x₂)V(x₁) = U(x₁)V(x₂)`, and
specialising `x₁ ↦ a` with `V(a) ≠ 0` gives `U = (U(a)/V(a)) · V`.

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

/-- The vector field `∑ u, a u ∂_u` on `RatF (Fin 11) K`. -/
private def vfJ (a : Fin 11 → RatF (Fin 11) K) (f : RatF (Fin 11) K) : RatF (Fin 11) K :=
  ∑ u : Fin 11, a u * pderivFrac u f

private lemma vfJ_toRat_X (a : Fin 11 → RatF (Fin 11) K) (w : Fin 11) :
    vfJ a (toRat (X w)) = a w := by
  simp only [vfJ, pderivFrac_toRat, pderiv_X]
  rw [Finset.sum_eq_single w]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ w) h

private lemma vfJ_cube_sum [Infinite K]
    {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (hGA : GenericAgree (evalP P))
    (a : Fin 11 → RatF (Fin 11) K) (c : Fin 8) :
    ∑ s : Fin 8, gradP P c s * vfJ a (cubeRestrict P c s) = 0 := by
  simp only [vfJ, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  have h := congrArg (pderivFrac u) (aeval_cubeRestrict_eq_zero hMA hGA c)
  rw [pderivFrac_zero, pderivFrac_aeval] at h
  calc ∑ s : Fin 8, gradP P c s * (a u * pderivFrac u (cubeRestrict P c s))
      = a u * ∑ s : Fin 8, gradP P c s * pderivFrac u (cubeRestrict P c s) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
    _ = 0 := by rw [show (∑ s : Fin 8, gradP P c s * pderivFrac u (cubeRestrict P c s)) = 0 from h,
        mul_zero]

private lemma aeval_liftPoly8_J {A : Type*} [CommRing A] [Algebra K A] (g : Fin 8 → A) (s : Fin 8)
    (f : Polynomial K) : aeval g (liftPoly8 s f) = Polynomial.aeval (g s) f := by
  rw [liftPoly8, ← Polynomial.aeval_algHom_apply, aeval_X]

private lemma pairSlope_cube [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hGA : GenericAgree (evalP P)) {U V : Polynomial K} {i j : Fin 8} (h : PairSlope U V i j P)
    (c : Fin 8) :
    gradP P c i * Polynomial.aeval (cubeRestrict P c i) V =
      gradP P c j * Polynomial.aeval (cubeRestrict P c j) U := by
  obtain ⟨q, hq⟩ := h
  have h0 := congrArg (aeval (cubeRestrict P c)) hq
  rw [map_mul, aeval_cubeRestrict_eq_zero hMA hGA c, zero_mul, map_sub, map_mul, map_mul,
    aeval_liftPoly8_J, aeval_liftPoly8_J] at h0
  exact sub_eq_zero.mp h0

private lemma aeval_toRat_X_eq (U : Polynomial K) (w : Fin 11) :
    Polynomial.aeval (toRat (X w : MvPolynomial (Fin 11) K)) U =
      toRat (Polynomial.aeval (X w : MvPolynomial (Fin 11) K) U) :=
  Polynomial.aeval_algebraMap_apply _ _ _

private lemma aeval_X_ne_zero_J {U : Polynomial K} (hU : U ≠ 0) (w : Fin 11) :
    Polynomial.aeval (X w : MvPolynomial (Fin 11) K) U ≠ 0 := by
  intro h
  apply hU
  have h1 := congrArg (aeval (fun _ : Fin 11 ↦ (Polynomial.X : Polynomial K))) h
  rwa [← Polynomial.aeval_algHom_apply, aeval_X, Polynomial.aeval_X_left_apply, map_zero] at h1

private lemma aeval_toRat_X_ne_zero {U : Polynomial K} (hU : U ≠ 0) (w : Fin 11) :
    Polynomial.aeval (toRat (X w : MvPolynomial (Fin 11) K)) U ≠ 0 := by
  rw [aeval_toRat_X_eq]; exact toRat_ne_zero_iff.mpr (aeval_X_ne_zero_J hU w)

private lemma aeval_C_J (U : Polynomial K) (a : K) :
    Polynomial.aeval (Polynomial.C a) U = Polynomial.C (U.eval a) := by
  rw [← Polynomial.algebraMap_eq, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval]

/-- From `U(x₂)V(x₁) = U(x₁)V(x₂)` in two independent variables: `U = c₀ · V`. -/
private lemma prop_of_cross [Infinite K] {U V : Polynomial K} (hU : U ≠ 0) (hV : V ≠ 0)
    (h : Polynomial.aeval (X 2 : MvPolynomial (Fin 11) K) U *
        Polynomial.aeval (X 1 : MvPolynomial (Fin 11) K) V =
      Polynomial.aeval (X 1 : MvPolynomial (Fin 11) K) U *
        Polynomial.aeval (X 2 : MvPolynomial (Fin 11) K) V) :
    ∃ c0 : K, c0 ≠ 0 ∧ U = Polynomial.C c0 * V := by
  classical
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset V.roots.toFinset
  have hVa : V.eval a ≠ 0 := by
    intro h0; exact ha (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hV).mpr h0))
  let g : Fin 11 → Polynomial K := Function.update (fun _ ↦ Polynomial.X) 1 (Polynomial.C a)
  have h1 := congrArg (aeval g) h
  simp only [map_mul, ← Polynomial.aeval_algHom_apply, aeval_X] at h1
  have hg1 : g 1 = Polynomial.C a := by simp [g]
  have hg2 : g 2 = Polynomial.X := by simp [g]
  rw [hg1, hg2, Polynomial.aeval_X_left_apply, Polynomial.aeval_X_left_apply, aeval_C_J,
    aeval_C_J] at h1
  -- `h1 : U * C (V a) = C (U a) * V`
  have hUa : U.eval a ≠ 0 := by
    intro h0
    rw [h0, Polynomial.C_0, zero_mul] at h1
    exact hU ((mul_eq_zero.mp h1).resolve_right (Polynomial.C_ne_zero.mpr hVa))
  refine ⟨U.eval a / V.eval a, div_ne_zero hUa hVa, ?_⟩
  apply mul_right_cancel₀ (Polynomial.C_ne_zero.mpr hVa)
  rw [h1, mul_assoc, mul_comm V, ← mul_assoc, ← Polynomial.C_mul, div_mul_cancel₀ _ hVa]

/-- **Proportionality `(J)`.** Pure slopes on `(0,1)` and `(2,4)` force `U = c₀ · V`. -/
theorem edge1SlopeProp [IsAlgClosed K] [CharZero K] : Edge1SlopeProp K := by
  intro P hirr hMA hvars hGA U V hU hV h01 h24
  have : Infinite K := IsAlgClosed.instInfinite
  -- values of `U`, `V` at the free coordinates
  set U0 := Polynomial.aeval (toRat (X 0 : MvPolynomial (Fin 11) K)) U
  set U1 := Polynomial.aeval (toRat (X 1 : MvPolynomial (Fin 11) K)) U
  set U2 := Polynomial.aeval (toRat (X 2 : MvPolynomial (Fin 11) K)) U
  set U5 := Polynomial.aeval (toRat (X 5 : MvPolynomial (Fin 11) K)) U
  set V0 := Polynomial.aeval (toRat (X 0 : MvPolynomial (Fin 11) K)) V
  set V1 := Polynomial.aeval (toRat (X 1 : MvPolynomial (Fin 11) K)) V
  set V2 := Polynomial.aeval (toRat (X 2 : MvPolynomial (Fin 11) K)) V
  set V5 := Polynomial.aeval (toRat (X 5 : MvPolynomial (Fin 11) K)) V
  let a : Fin 11 → RatF (Fin 11) K :=
    ![V0 * V1 * V2, -(U1 * V1 * V2), -(U2 * V1 * V2), 0, 0, U2 * U5 * V1, 0, 0, 0, 0, 0]
  have hg := gradP_ne_zero hirr hMA hvars hGA
  -- δ on the free coordinates
  have d0 : vfJ a (toRat (X 0)) = V0 * V1 * V2 := vfJ_toRat_X a 0
  have d1 : vfJ a (toRat (X 1)) = -(U1 * V1 * V2) := vfJ_toRat_X a 1
  have d2 : vfJ a (toRat (X 2)) = -(U2 * V1 * V2) := vfJ_toRat_X a 2
  have d3 : vfJ a (toRat (X 3)) = 0 := vfJ_toRat_X a 3
  have d4 : vfJ a (toRat (X 4)) = 0 := vfJ_toRat_X a 4
  have d5 : vfJ a (toRat (X 5)) = U2 * U5 * V1 := vfJ_toRat_X a 5
  have d6 : vfJ a (toRat (X 6)) = 0 := vfJ_toRat_X a 6
  have d7 : vfJ a (toRat (X 7)) = 0 := vfJ_toRat_X a 7
  have d8 : vfJ a (toRat (X 8)) = 0 := vfJ_toRat_X a 8
  have d9 : vfJ a (toRat (X 9)) = 0 := vfJ_toRat_X a 9
  have d10 : vfJ a (toRat (X 10)) = 0 := vfJ_toRat_X a 10
  -- cube c0 [0,1,2,3,5,6,8,11]
  have d11 : vfJ a (solCoord P 11) = 0 := by
    have hs := vfJ_cube_sum hMA hGA a 0
    rw [Fin.sum_univ_eight] at hs
    change gradP P 0 0 * vfJ a (toRat (X 0)) + gradP P 0 1 * vfJ a (toRat (X 1)) +
      gradP P 0 2 * vfJ a (toRat (X 2)) + gradP P 0 3 * vfJ a (toRat (X 3)) +
      gradP P 0 4 * vfJ a (toRat (X 5)) + gradP P 0 5 * vfJ a (toRat (X 6)) +
      gradP P 0 6 * vfJ a (toRat (X 8)) + gradP P 0 7 * vfJ a (solCoord P 11) = 0 at hs
    rw [d0, d1, d2, d3, d5, d6, d8] at hs
    have e01 : gradP P 0 0 * V0 = gradP P 0 1 * U1 := pairSlope_cube hMA hGA h01 0
    have e24 : gradP P 0 2 * V2 = gradP P 0 4 * U5 := pairSlope_cube hMA hGA h24 0
    have : gradP P 0 7 * vfJ a (solCoord P 11) = 0 := by
      linear_combination hs - V1 * V2 * e01 + U2 * V1 * e24
    exact (mul_eq_zero.mp this).resolve_left (hg 0 7)
  -- cube c1 [0,1,2,4,5,7,9,12]
  have d12 : vfJ a (solCoord P 12) = 0 := by
    have hs := vfJ_cube_sum hMA hGA a 1
    rw [Fin.sum_univ_eight] at hs
    change gradP P 1 0 * vfJ a (toRat (X 0)) + gradP P 1 1 * vfJ a (toRat (X 1)) +
      gradP P 1 2 * vfJ a (toRat (X 2)) + gradP P 1 3 * vfJ a (toRat (X 4)) +
      gradP P 1 4 * vfJ a (toRat (X 5)) + gradP P 1 5 * vfJ a (toRat (X 7)) +
      gradP P 1 6 * vfJ a (toRat (X 9)) + gradP P 1 7 * vfJ a (solCoord P 12) = 0 at hs
    rw [d0, d1, d2, d4, d5, d7, d9] at hs
    have e01 : gradP P 1 0 * V0 = gradP P 1 1 * U1 := pairSlope_cube hMA hGA h01 1
    have e24 : gradP P 1 2 * V2 = gradP P 1 4 * U5 := pairSlope_cube hMA hGA h24 1
    have : gradP P 1 7 * vfJ a (solCoord P 12) = 0 := by
      linear_combination hs - V1 * V2 * e01 + U2 * V1 * e24
    exact (mul_eq_zero.mp this).resolve_left (hg 1 7)
  -- cube c2 [0,1,3,4,6,7,10,13]
  have d13 : vfJ a (solCoord P 13) = 0 := by
    have hs := vfJ_cube_sum hMA hGA a 2
    rw [Fin.sum_univ_eight] at hs
    change gradP P 2 0 * vfJ a (toRat (X 0)) + gradP P 2 1 * vfJ a (toRat (X 1)) +
      gradP P 2 2 * vfJ a (toRat (X 3)) + gradP P 2 3 * vfJ a (toRat (X 4)) +
      gradP P 2 4 * vfJ a (toRat (X 6)) + gradP P 2 5 * vfJ a (toRat (X 7)) +
      gradP P 2 6 * vfJ a (toRat (X 10)) + gradP P 2 7 * vfJ a (solCoord P 13) = 0 at hs
    rw [d0, d1, d3, d4, d6, d7, d10] at hs
    have e01 : gradP P 2 0 * V0 = gradP P 2 1 * U1 := pairSlope_cube hMA hGA h01 2
    have : gradP P 2 7 * vfJ a (solCoord P 13) = 0 := by
      linear_combination hs - V1 * V2 * e01
    exact (mul_eq_zero.mp this).resolve_left (hg 2 7)
  -- cube c3 [0,2,3,4,8,9,10,14]
  have d14 : vfJ a (solCoord P 14) = 0 := by
    have hs := vfJ_cube_sum hMA hGA a 3
    rw [Fin.sum_univ_eight] at hs
    change gradP P 3 0 * vfJ a (toRat (X 0)) + gradP P 3 1 * vfJ a (toRat (X 2)) +
      gradP P 3 2 * vfJ a (toRat (X 3)) + gradP P 3 3 * vfJ a (toRat (X 4)) +
      gradP P 3 4 * vfJ a (toRat (X 8)) + gradP P 3 5 * vfJ a (toRat (X 9)) +
      gradP P 3 6 * vfJ a (toRat (X 10)) + gradP P 3 7 * vfJ a (solCoord P 14) = 0 at hs
    rw [d0, d2, d3, d4, d8, d9, d10] at hs
    have e01 : gradP P 3 0 * V0 = gradP P 3 1 * U2 := pairSlope_cube hMA hGA h01 3
    have : gradP P 3 7 * vfJ a (solCoord P 14) = 0 := by
      linear_combination hs - V1 * V2 * e01
    exact (mul_eq_zero.mp this).resolve_left (hg 3 7)
  -- cube c7 [4,7,9,10,12,13,14,15]
  have d15 : vfJ a (solCoord P 15) = 0 := by
    have hs := vfJ_cube_sum hMA hGA a 7
    rw [Fin.sum_univ_eight] at hs
    change gradP P 7 0 * vfJ a (toRat (X 4)) + gradP P 7 1 * vfJ a (toRat (X 7)) +
      gradP P 7 2 * vfJ a (toRat (X 9)) + gradP P 7 3 * vfJ a (toRat (X 10)) +
      gradP P 7 4 * vfJ a (solCoord P 12) + gradP P 7 5 * vfJ a (solCoord P 13) +
      gradP P 7 6 * vfJ a (solCoord P 14) + gradP P 7 7 * vfJ a (solCoord P 15) = 0 at hs
    rw [d4, d7, d9, d10, d12, d13, d14] at hs
    have : gradP P 7 7 * vfJ a (solCoord P 15) = 0 := by linear_combination hs
    exact (mul_eq_zero.mp this).resolve_left (hg 7 7)
  -- cube c4 [1,5,6,7,11,12,13,15]
  have hcross : U5 * V1 * (U2 * V1 - U1 * V2) = 0 := by
    have hs := vfJ_cube_sum hMA hGA a 4
    rw [Fin.sum_univ_eight] at hs
    change gradP P 4 0 * vfJ a (toRat (X 1)) + gradP P 4 1 * vfJ a (toRat (X 5)) +
      gradP P 4 2 * vfJ a (toRat (X 6)) + gradP P 4 3 * vfJ a (toRat (X 7)) +
      gradP P 4 4 * vfJ a (solCoord P 11) + gradP P 4 5 * vfJ a (solCoord P 12) +
      gradP P 4 6 * vfJ a (solCoord P 13) + gradP P 4 7 * vfJ a (solCoord P 15) = 0 at hs
    rw [d1, d5, d6, d7, d11, d12, d13, d15] at hs
    have e01 : gradP P 4 0 * V1 = gradP P 4 1 * U5 := pairSlope_cube hMA hGA h01 4
    have : gradP P 4 1 * (U5 * V1 * (U2 * V1 - U1 * V2)) = 0 := by
      linear_combination V1 * hs + U1 * V1 * V2 * e01
    exact (mul_eq_zero.mp this).resolve_left (hg 4 1)
  have hU5 : U5 ≠ 0 := aeval_toRat_X_ne_zero hU 5
  have hV1 : V1 ≠ 0 := aeval_toRat_X_ne_zero hV 1
  have hrat : U2 * V1 = U1 * V2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hcross).resolve_left (mul_ne_zero hU5 hV1))
  simp only [U1, U2, V1, V2, aeval_toRat_X_eq, ← toRat_mul] at hrat
  exact prop_of_cross hU hV (toRat_injective hrat)

end

end IntegrableSystems.CubeType.O2DirectPhase3
