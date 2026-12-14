/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.EscapeE2CocycleBase

/-!
# O2 Direct-Proof Phase 3 — extension of pure pair slopes along direction-1 edges (lane P4)

Proves the two first-order 4-cube parts of `E2CocycleStep`:

* `edge1Extend24 : Edge1Extend24 K` — pure pair slopes `U(X_j)/V(X_i)` on the slot pairs `(2,4)`
  and `(6,7)` extend to all four direction-1 edges `(0,1)`, `(2,4)`, `(3,5)`, `(6,7)`;
* `edge1Extend35 : Edge1Extend35 K` — the same from `(3,5)` and `(6,7)`.

Method.  On the generic 4-cube solution `solCoord P`, apply the vector field
`δ = V(x_a) ∂_a - U(x_b) ∂_b` (for initial coordinates `a, b`) to the eight cube equations.
The pair slopes make `δ` vanish on some solved vertices; the slope `(6,7)` on two upper cubes
kills the top-vertex terms, leaving the missing pair slope on one cube, which the all-cube
divisibility `dvd_of_aeval_cubeRestrict_zero_any` lifts to `P`.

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

/-! ## Helpers -/

private lemma aeval_liftPoly8_ps (y : Fin 8 → RatF (Fin 11) K) (s : Fin 8) (f : Polynomial K) :
    aeval y (liftPoly8 s f) = Polynomial.aeval (y s) f := by
  rw [liftPoly8, ← Polynomial.aeval_algHom_apply, aeval_X]

private lemma liftPoly8_eq_rename_ps (s : Fin 8) (f : Polynomial K) :
    liftPoly8 s f = rename (fun _ : Unit ↦ s) (Polynomial.aeval (X () : MvPolynomial Unit K) f) := by
  rw [liftPoly8, ← Polynomial.aeval_algHom_apply, rename_X]

private lemma liftPoly8_ne_zero_ps {s : Fin 8} {f : Polynomial K} (hf : f ≠ 0) :
    liftPoly8 s f ≠ 0 := by
  intro h
  have h1 := congrArg (aeval (fun _ : Fin 8 ↦ (Polynomial.X : Polynomial K))) h
  rw [liftPoly8, ← Polynomial.aeval_algHom_apply, aeval_X, Polynomial.aeval_X_left_apply,
    map_zero] at h1
  exact hf h1

private lemma notMem_vars_liftPoly8_ps {s v : Fin 8} (hv : v ≠ s) (f : Polynomial K) :
    v ∉ (liftPoly8 s f).vars := by
  classical
  intro hmem
  rw [liftPoly8_eq_rename_ps] at hmem
  obtain ⟨u, -, hu⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
  exact hv hu.symm

/-- A pure pair slope evaluated on cube `c`. -/
private lemma pairSlope_cube_ps [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (hGA : GenericAgree (evalP P)) {U V : Polynomial K} {i j : Fin 8}
    (h : PairSlope U V i j P) (c : Fin 8) :
    gradP P c i * Polynomial.aeval (cubeRestrict P c i) V =
      gradP P c j * Polynomial.aeval (cubeRestrict P c j) U := by
  obtain ⟨Q, hQ⟩ := h
  have h0 := congrArg (aeval (cubeRestrict P c)) hQ
  rw [map_mul, aeval_cubeRestrict_eq_zero hMA hGA c, zero_mul, map_sub, map_mul, map_mul,
    aeval_liftPoly8_ps, aeval_liftPoly8_ps] at h0
  exact sub_eq_zero.mp h0

/-- A pair slope on one cube lifts to `P`. -/
private lemma pairSlope_of_cube_ps [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) {U V : Polynomial K} {i j : Fin 8} (c : Fin 8)
    (h : gradP P c i * Polynomial.aeval (cubeRestrict P c i) V =
      gradP P c j * Polynomial.aeval (cubeRestrict P c j) U) :
    PairSlope U V i j P := by
  refine dvd_of_aeval_cubeRestrict_zero_any hirr hMA hvars hGA c ?_
  rw [map_sub, map_mul, map_mul, aeval_liftPoly8_ps, aeval_liftPoly8_ps]
  exact sub_eq_zero.mpr h

/-- `V(x_14) ≠ 0` for `V ≠ 0`. -/
private lemma aeval_solCoord14_ne_zero_ps [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) {V : Polynomial K} (hV : V ≠ 0) :
    Polynomial.aeval (solCoord P 14) V ≠ 0 := by
  have h := aeval_cubeRestrict_ne_zero_of_notMem hirr hMA hvars hGA 3
    (liftPoly8_ne_zero_ps (s := 7) hV) (notMem_vars_liftPoly8_ps (v := 0) (by decide) V)
  rw [aeval_liftPoly8_ps] at h
  exact h

/-- The vector field `a ∂_{u1} - b ∂_{u2}`. -/
private def vf (a b : RatF (Fin 11) K) (u1 u2 : Fin 11) (f : RatF (Fin 11) K) : RatF (Fin 11) K :=
  a * pderivFrac u1 f - b * pderivFrac u2 f

private lemma vf_cube_sum [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (hGA : GenericAgree (evalP P))
    (a b : RatF (Fin 11) K) (u1 u2 : Fin 11) (c : Fin 8) :
    ∑ s : Fin 8, gradP P c s * vf a b u1 u2 (cubeRestrict P c s) = 0 := by
  have hu : ∀ u : Fin 11, ∑ s : Fin 8, gradP P c s * pderivFrac u (cubeRestrict P c s) = 0 := by
    intro u
    have h := congrArg (pderivFrac u) (aeval_cubeRestrict_eq_zero hMA hGA c)
    rw [pderivFrac_zero, pderivFrac_aeval] at h
    exact h
  have hexp : ∑ s : Fin 8, gradP P c s * vf a b u1 u2 (cubeRestrict P c s) =
      a * (∑ s : Fin 8, gradP P c s * pderivFrac u1 (cubeRestrict P c s)) -
      b * (∑ s : Fin 8, gradP P c s * pderivFrac u2 (cubeRestrict P c s)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    unfold vf; ring
  rw [hexp, hu, hu, mul_zero, mul_zero, sub_zero]

private lemma vf_init {P : MvPolynomial (Fin 8) K} (a b : RatF (Fin 11) K) (u1 u2 : Fin 11)
    (v : Fin 16) (hv : v.val < 11) :
    vf a b u1 u2 (solCoord P v) =
      (if v.val = u1.val then a else 0) - (if v.val = u2.val then b else 0) := by
  have hs : solCoord P v = toRat (X ⟨v.val, hv⟩ : MvPolynomial (Fin 11) K) := by
    fin_cases v <;> first | rfl | (dsimp only at hv; omega)
  have hd : ∀ u : Fin 11, pderivFrac u (solCoord P v) = if v.val = u.val then 1 else 0 := by
    intro u
    rw [hs, pderivFrac_toRat, pderiv_X]
    by_cases h : v.val = u.val
    · have heq : (⟨v.val, hv⟩ : Fin 11) = u := Fin.ext h
      rw [heq, Pi.single_eq_same, toRat_one, ite_eq_left h]
    · have hne : (⟨v.val, hv⟩ : Fin 11) ≠ u := fun h' ↦ h (congrArg Fin.val h')
      rw [Pi.single_eq_of_ne hne, toRat_zero, ite_eq_right h]
  unfold vf
  rw [hd, hd]
  split_ifs <;> ring

private lemma vf_lower_zero {P : MvPolynomial (Fin 8) K} (hreg : regPoly (evalP P) ≠ 0)
    (a b : RatF (Fin 11) K) (u1 u2 : Fin 11) (ℓ : Fin 4)
    (h1 : ∀ s : Fin 8, s ≠ 7 → faceMap ℓ s ≠ u1) (h2 : ∀ s : Fin 8, s ≠ 7 → faceMap ℓ s ≠ u2) :
    vf a b u1 u2 (solCoord P ⟨11 + ℓ.val, by omega⟩) = 0 := by
  unfold vf
  rw [pderivFrac_solCoord_lower_eq_zero hreg u1 ℓ h1, pderivFrac_solCoord_lower_eq_zero hreg u2 ℓ h2]
  ring

/-! ## The eight cube expansions -/

section Expand

variable (P : MvPolynomial (Fin 8) K) (F : RatF (Fin 11) K → RatF (Fin 11) K)

private lemma sum_c0 : ∑ s : Fin 8, gradP P 0 s * F (cubeRestrict P 0 s) =
    gradP P 0 0 * F (solCoord P 0) + gradP P 0 1 * F (solCoord P 1) +
    gradP P 0 2 * F (solCoord P 2) + gradP P 0 3 * F (solCoord P 3) +
    gradP P 0 4 * F (solCoord P 5) + gradP P 0 5 * F (solCoord P 6) +
    gradP P 0 6 * F (solCoord P 8) + gradP P 0 7 * F (solCoord P 11) := by
  rw [Fin.sum_univ_eight]; rfl

private lemma sum_c1 : ∑ s : Fin 8, gradP P 1 s * F (cubeRestrict P 1 s) =
    gradP P 1 0 * F (solCoord P 0) + gradP P 1 1 * F (solCoord P 1) +
    gradP P 1 2 * F (solCoord P 2) + gradP P 1 3 * F (solCoord P 4) +
    gradP P 1 4 * F (solCoord P 5) + gradP P 1 5 * F (solCoord P 7) +
    gradP P 1 6 * F (solCoord P 9) + gradP P 1 7 * F (solCoord P 12) := by
  rw [Fin.sum_univ_eight]; rfl

private lemma sum_c2 : ∑ s : Fin 8, gradP P 2 s * F (cubeRestrict P 2 s) =
    gradP P 2 0 * F (solCoord P 0) + gradP P 2 1 * F (solCoord P 1) +
    gradP P 2 2 * F (solCoord P 3) + gradP P 2 3 * F (solCoord P 4) +
    gradP P 2 4 * F (solCoord P 6) + gradP P 2 5 * F (solCoord P 7) +
    gradP P 2 6 * F (solCoord P 10) + gradP P 2 7 * F (solCoord P 13) := by
  rw [Fin.sum_univ_eight]; rfl

private lemma sum_c5 : ∑ s : Fin 8, gradP P 5 s * F (cubeRestrict P 5 s) =
    gradP P 5 0 * F (solCoord P 2) + gradP P 5 1 * F (solCoord P 5) +
    gradP P 5 2 * F (solCoord P 8) + gradP P 5 3 * F (solCoord P 9) +
    gradP P 5 4 * F (solCoord P 11) + gradP P 5 5 * F (solCoord P 12) +
    gradP P 5 6 * F (solCoord P 14) + gradP P 5 7 * F (solCoord P 15) := by
  rw [Fin.sum_univ_eight]; rfl

private lemma sum_c6 : ∑ s : Fin 8, gradP P 6 s * F (cubeRestrict P 6 s) =
    gradP P 6 0 * F (solCoord P 3) + gradP P 6 1 * F (solCoord P 6) +
    gradP P 6 2 * F (solCoord P 8) + gradP P 6 3 * F (solCoord P 10) +
    gradP P 6 4 * F (solCoord P 11) + gradP P 6 5 * F (solCoord P 13) +
    gradP P 6 6 * F (solCoord P 14) + gradP P 6 7 * F (solCoord P 15) := by
  rw [Fin.sum_univ_eight]; rfl

private lemma sum_c7 : ∑ s : Fin 8, gradP P 7 s * F (cubeRestrict P 7 s) =
    gradP P 7 0 * F (solCoord P 4) + gradP P 7 1 * F (solCoord P 7) +
    gradP P 7 2 * F (solCoord P 9) + gradP P 7 3 * F (solCoord P 10) +
    gradP P 7 4 * F (solCoord P 12) + gradP P 7 5 * F (solCoord P 13) +
    gradP P 7 6 * F (solCoord P 14) + gradP P 7 7 * F (solCoord P 15) := by
  rw [Fin.sum_univ_eight]; rfl

end Expand

/-! ## `Edge1Extend24` -/

theorem edge1Extend24 [IsAlgClosed K] [CharZero K] : Edge1Extend24 K := by
  intro P hirr hMA hvars hGA U V hU hV h24 h67
  have : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  have hg := gradP_ne_zero hirr hMA hvars hGA
  have hV14 := aeval_solCoord14_ne_zero_ps hirr hMA hvars hGA hV
  have s24 := pairSlope_cube_ps hMA hGA h24
  have s67 := pairSlope_cube_ps hMA hGA h67
  set V14 := Polynomial.aeval (solCoord P 14) V
  set U15 := Polynomial.aeval (solCoord P 15) U
  have s67_5 : gradP P 5 6 * V14 = gradP P 5 7 * U15 := s67 5
  have s67_6 : gradP P 6 6 * V14 = gradP P 6 7 * U15 := s67 6
  have s67_7 : gradP P 7 6 * V14 = gradP P 7 7 * U15 := s67 7
  refine ⟨?_, h24, ?_, h67⟩
  · -- (0,1) on cube 5, with `δ = V(x2) ∂_2 - U(x12) ∂_5`
    set a := Polynomial.aeval (solCoord P 2) V
    set b := Polynomial.aeval (solCoord P 5) U
    have hc0 := vf_cube_sum hMA hGA a b 2 5 0
    have hc1 := vf_cube_sum hMA hGA a b 2 5 1
    have hc5 := vf_cube_sum hMA hGA a b 2 5 5
    have hc6 := vf_cube_sum hMA hGA a b 2 5 6
    rw [sum_c0] at hc0; rw [sum_c1] at hc1; rw [sum_c5] at hc5; rw [sum_c6] at hc6
    simp only [vf_init (P := P) a b 2 5 0 (by decide), vf_init (P := P) a b 2 5 1 (by decide),
      vf_init (P := P) a b 2 5 2 (by decide), vf_init (P := P) a b 2 5 3 (by decide),
      vf_init (P := P) a b 2 5 4 (by decide), vf_init (P := P) a b 2 5 5 (by decide),
      vf_init (P := P) a b 2 5 6 (by decide), vf_init (P := P) a b 2 5 7 (by decide),
      vf_init (P := P) a b 2 5 8 (by decide), vf_init (P := P) a b 2 5 9 (by decide),
      vf_init (P := P) a b 2 5 10 (by decide)] at hc0 hc1 hc5 hc6
    norm_num at hc0 hc1 hc5 hc6
    have h13 : vf a b 2 5 (solCoord P 13) = 0 :=
      vf_lower_zero hreg a b 2 5 2 (by decide) (by decide)
    have e0 : gradP P 0 2 * a = gradP P 0 4 * b := s24 0
    have e1 : gradP P 1 2 * a = gradP P 1 4 * b := s24 1
    have h11 : vf a b 2 5 (solCoord P 11) = 0 := by
      have : gradP P 0 7 * vf a b 2 5 (solCoord P 11) = 0 := by linear_combination hc0 - e0
      exact (mul_eq_zero.mp this).resolve_left (hg 0 7)
    have h12 : vf a b 2 5 (solCoord P 12) = 0 := by
      have : gradP P 1 7 * vf a b 2 5 (solCoord P 12) = 0 := by linear_combination hc1 - e1
      exact (mul_eq_zero.mp this).resolve_left (hg 1 7)
    rw [h11, h13] at hc6
    rw [h11, h12] at hc5
    set d14 := vf a b 2 5 (solCoord P 14)
    set d15 := vf a b 2 5 (solCoord P 15)
    have hW : U15 * d14 + V14 * d15 = 0 := by
      have : gradP P 6 7 * (U15 * d14 + V14 * d15) = 0 := by
        linear_combination V14 * hc6 - d14 * s67_6
      exact (mul_eq_zero.mp this).resolve_left (hg 6 7)
    apply pairSlope_of_cube_ps hirr hMA hvars hGA 5
    change gradP P 5 0 * a = gradP P 5 1 * b
    have : V14 * (gradP P 5 0 * a - gradP P 5 1 * b) = 0 := by
      linear_combination V14 * hc5 - d14 * s67_5 - gradP P 5 7 * hW
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hV14)
  · -- (3,5) on cube 0, with `δ = V(x3) ∂_3 - U(x13) ∂_6`
    set a := Polynomial.aeval (solCoord P 3) V
    set b := Polynomial.aeval (solCoord P 6) U
    have hc0 := vf_cube_sum hMA hGA a b 3 6 0
    have hc2 := vf_cube_sum hMA hGA a b 3 6 2
    have hc5 := vf_cube_sum hMA hGA a b 3 6 5
    have hc7 := vf_cube_sum hMA hGA a b 3 6 7
    rw [sum_c0] at hc0; rw [sum_c2] at hc2; rw [sum_c5] at hc5; rw [sum_c7] at hc7
    simp only [vf_init (P := P) a b 3 6 0 (by decide), vf_init (P := P) a b 3 6 1 (by decide),
      vf_init (P := P) a b 3 6 2 (by decide), vf_init (P := P) a b 3 6 3 (by decide),
      vf_init (P := P) a b 3 6 4 (by decide), vf_init (P := P) a b 3 6 5 (by decide),
      vf_init (P := P) a b 3 6 6 (by decide), vf_init (P := P) a b 3 6 7 (by decide),
      vf_init (P := P) a b 3 6 8 (by decide), vf_init (P := P) a b 3 6 9 (by decide),
      vf_init (P := P) a b 3 6 10 (by decide)] at hc0 hc2 hc5 hc7
    norm_num at hc0 hc2 hc5 hc7
    have h12 : vf a b 3 6 (solCoord P 12) = 0 :=
      vf_lower_zero hreg a b 3 6 1 (by decide) (by decide)
    have e2 : gradP P 2 2 * a = gradP P 2 4 * b := s24 2
    have h13 : vf a b 3 6 (solCoord P 13) = 0 := by
      have : gradP P 2 7 * vf a b 3 6 (solCoord P 13) = 0 := by linear_combination hc2 - e2
      exact (mul_eq_zero.mp this).resolve_left (hg 2 7)
    rw [h12, h13] at hc7
    rw [h12] at hc5
    set d14 := vf a b 3 6 (solCoord P 14)
    set d15 := vf a b 3 6 (solCoord P 15)
    have hW : U15 * d14 + V14 * d15 = 0 := by
      have : gradP P 7 7 * (U15 * d14 + V14 * d15) = 0 := by
        linear_combination V14 * hc7 - d14 * s67_7
      exact (mul_eq_zero.mp this).resolve_left (hg 7 7)
    have h11 : vf a b 3 6 (solCoord P 11) = 0 := by
      have : V14 * gradP P 5 4 * vf a b 3 6 (solCoord P 11) = 0 := by
        linear_combination V14 * hc5 - d14 * s67_5 - gradP P 5 7 * hW
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hV14 (hg 5 4))
    rw [h11] at hc0
    apply pairSlope_of_cube_ps hirr hMA hvars hGA 0
    change gradP P 0 3 * a = gradP P 0 5 * b
    linear_combination hc0

/-! ## `Edge1Extend35` -/

theorem edge1Extend35 [IsAlgClosed K] [CharZero K] : Edge1Extend35 K := by
  intro P hirr hMA hvars hGA U V hU hV h35 h67
  have : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  have hg := gradP_ne_zero hirr hMA hvars hGA
  have hV14 := aeval_solCoord14_ne_zero_ps hirr hMA hvars hGA hV
  have s35 := pairSlope_cube_ps hMA hGA h35
  have s67 := pairSlope_cube_ps hMA hGA h67
  set V14 := Polynomial.aeval (solCoord P 14) V
  set U15 := Polynomial.aeval (solCoord P 15) U
  have s67_5 : gradP P 5 6 * V14 = gradP P 5 7 * U15 := s67 5
  have s67_6 : gradP P 6 6 * V14 = gradP P 6 7 * U15 := s67 6
  have s67_7 : gradP P 7 6 * V14 = gradP P 7 7 * U15 := s67 7
  set a := Polynomial.aeval (solCoord P 3) V
  set b := Polynomial.aeval (solCoord P 6) U
  have hc0 := vf_cube_sum hMA hGA a b 3 6 0
  have hc2 := vf_cube_sum hMA hGA a b 3 6 2
  have hc5 := vf_cube_sum hMA hGA a b 3 6 5
  have hc6 := vf_cube_sum hMA hGA a b 3 6 6
  have hc7 := vf_cube_sum hMA hGA a b 3 6 7
  rw [sum_c0] at hc0; rw [sum_c2] at hc2; rw [sum_c5] at hc5; rw [sum_c6] at hc6
  rw [sum_c7] at hc7
  simp only [vf_init (P := P) a b 3 6 0 (by decide), vf_init (P := P) a b 3 6 1 (by decide),
    vf_init (P := P) a b 3 6 2 (by decide), vf_init (P := P) a b 3 6 3 (by decide),
    vf_init (P := P) a b 3 6 4 (by decide), vf_init (P := P) a b 3 6 5 (by decide),
    vf_init (P := P) a b 3 6 6 (by decide), vf_init (P := P) a b 3 6 7 (by decide),
    vf_init (P := P) a b 3 6 8 (by decide), vf_init (P := P) a b 3 6 9 (by decide),
    vf_init (P := P) a b 3 6 10 (by decide)] at hc0 hc2 hc5 hc6 hc7
  norm_num at hc0 hc2 hc5 hc6 hc7
  have h12 : vf a b 3 6 (solCoord P 12) = 0 :=
    vf_lower_zero hreg a b 3 6 1 (by decide) (by decide)
  have e0 : gradP P 0 3 * a = gradP P 0 5 * b := s35 0
  have h11 : vf a b 3 6 (solCoord P 11) = 0 := by
    have : gradP P 0 7 * vf a b 3 6 (solCoord P 11) = 0 := by linear_combination hc0 - e0
    exact (mul_eq_zero.mp this).resolve_left (hg 0 7)
  rw [h11, h12] at hc5
  rw [h11] at hc6
  set d14 := vf a b 3 6 (solCoord P 14)
  set d15 := vf a b 3 6 (solCoord P 15)
  have hW : U15 * d14 + V14 * d15 = 0 := by
    have : gradP P 5 7 * (U15 * d14 + V14 * d15) = 0 := by
      linear_combination V14 * hc5 - d14 * s67_5
    exact (mul_eq_zero.mp this).resolve_left (hg 5 7)
  rw [h12] at hc7
  have h13 : vf a b 3 6 (solCoord P 13) = 0 := by
    have : V14 * gradP P 7 5 * vf a b 3 6 (solCoord P 13) = 0 := by
      linear_combination V14 * hc7 - d14 * s67_7 - gradP P 7 7 * hW
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hV14 (hg 7 5))
  rw [h13] at hc2 hc6
  refine ⟨?_, ?_, h35, h67⟩
  · apply pairSlope_of_cube_ps hirr hMA hvars hGA 6
    change gradP P 6 0 * a = gradP P 6 1 * b
    have : V14 * (gradP P 6 0 * a - gradP P 6 1 * b) = 0 := by
      linear_combination V14 * hc6 - d14 * s67_6 - gradP P 6 7 * hW
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hV14)
  · apply pairSlope_of_cube_ps hirr hMA hvars hGA 2
    change gradP P 2 2 * a = gradP P 2 4 * b
    linear_combination hc2

end

end IntegrableSystems.CubeType.O2DirectPhase3
