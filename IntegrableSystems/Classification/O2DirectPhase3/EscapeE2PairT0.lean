/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.EscapeE2CocycleBase

/-!
# O2 Direct-Proof Phase 3 — four pure pair slopes force uniform first-order type (lane P4)

Proves `edge1SlopeT0 : Edge1SlopeT0 K`: if the four direction-1 edges `(0,1)`, `(2,4)`, `(3,5)`,
`(6,7)` all carry the pure pair slope `c₀ V(X_j) / V(X_i)`, then `P` has uniform first-order type
(`ZeroFirstOrderType P`).

Method (first-order 4-cube argument).  Put `w_v = V(x_v)` and `q_{c,s} = ∂_s P|_c · w_{v(c,s)}`
(weighted gradient); the hypotheses say `q_{c,i} = c₀ q_{c,i'}` on the four slot pairs.  Put
`r_j(c) = q_{c,j} / q_{c,7}` for `j = 1, 4, 5`.

1. Weighted cube equation: for every vector field `δ` on `K(x)`, with `u_v = δ(x_v) / w_v`,
   `Σ_pairs r_i(c) (c₀ u_{v_i} + u_{v_{i'}}) = 0`.
2. Explicit fields give `r_j(c₄) = r_j(c₃)` and three relations `(R2)`, `(R3)`, `(R4)`.
3. Flow invariance: every field preserving the four initial direction-1 pairs kills `r_j(c)` for
   the cubes `c ∈ {c₀, c₁, c₂, c₇}` (commutation of the polynomial fields
   `V(X_i)∂_i - c₀ V(X_{i'})∂_{i'}` with `V(X_s)∂_s`).
4. A case analysis shows that `r_1, r_4, r_5` are constants; this is `ZeroFirstOrderType`.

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

/-! ## §1. Hypotheses and notation -/

/-- The hypotheses of `Edge1SlopeT0`, bundled. -/
private structure T0Hyp (P : MvPolynomial (Fin 8) K) (V : Polynomial K) (c0 : K) : Prop where
  irr : Irreducible P
  MA : PolyMA P
  vars : P.vars = Finset.univ
  GA : GenericAgree (evalP P)
  V0 : V ≠ 0
  c00 : c0 ≠ 0
  s01 : PairSlope (Polynomial.C c0 * V) V 0 1 P
  s24 : PairSlope (Polynomial.C c0 * V) V 2 4 P
  s35 : PairSlope (Polynomial.C c0 * V) V 3 5 P
  s67 : PairSlope (Polynomial.C c0 * V) V 6 7 P

/-- The constant `c₀` in `K(x)`. -/
private def cc (c0 : K) : RatF (Fin 11) K := algebraMap K (RatF (Fin 11) K) c0

/-- Weight `w_v = V(x_v)`. -/
private def wt (P : MvPolynomial (Fin 8) K) (V : Polynomial K) (v : Fin 16) : RatF (Fin 11) K :=
  Polynomial.aeval (solCoord P v) V

/-- Weighted gradient `q_{c,s}`. -/
private def qq (P : MvPolynomial (Fin 8) K) (V : Polynomial K) (c s : Fin 8) : RatF (Fin 11) K :=
  gradP P c s * wt P V (cubeVertex c s)

/-- Polynomial avatar `∂_s P · V(X_s)` of the weighted gradient. -/
private def pp (P : MvPolynomial (Fin 8) K) (V : Polynomial K) (s : Fin 8) :
    MvPolynomial (Fin 8) K :=
  pderiv s P * liftPoly8 s V

/-- Ratio `r_j(c) = q_{c,j} / q_{c,7}`. -/
private def rr (P : MvPolynomial (Fin 8) K) (V : Polynomial K) (j c : Fin 8) : RatF (Fin 11) K :=
  qq P V c j / qq P V c 7

/-- The vector field `Σ_u a_u ∂_u`. -/
private def vf (a : Fin 11 → RatF (Fin 11) K) (f : RatF (Fin 11) K) : RatF (Fin 11) K :=
  ∑ u, a u * pderivFrac u f

/-- Initial coordinate as a vertex. -/
private def iv (u : Fin 11) : Fin 16 := ⟨u.val, by omega⟩

/-- Weighted field coefficients `b_u w_u`. -/
private def fa (P : MvPolynomial (Fin 8) K) (V : Polynomial K) (b : Fin 11 → RatF (Fin 11) K) :
    Fin 11 → RatF (Fin 11) K :=
  fun u ↦ b u * wt P V (iv u)

/-- `u_v = δ(x_v) / w_v`. -/
private def UU (P : MvPolynomial (Fin 8) K) (V : Polynomial K) (a : Fin 11 → RatF (Fin 11) K)
    (v : Fin 16) : RatF (Fin 11) K :=
  vf a (solCoord P v) / wt P V v

/-! ## §2. Basic lemmas -/

private lemma aeval_liftPoly8_t0 {A : Type*} [CommRing A] [Algebra K A] (y : Fin 8 → A) (s : Fin 8)
    (f : Polynomial K) : aeval y (liftPoly8 s f) = Polynomial.aeval (y s) f := by
  rw [liftPoly8, ← Polynomial.aeval_algHom_apply, aeval_X]

private lemma liftPoly8_eq_rename_t0 (s : Fin 8) (f : Polynomial K) :
    liftPoly8 s f = rename (fun _ : Unit ↦ s) (Polynomial.aeval (X () : MvPolynomial Unit K) f) := by
  rw [liftPoly8, ← Polynomial.aeval_algHom_apply, rename_X]

private lemma liftPoly8_ne_zero_t0 {s : Fin 8} {f : Polynomial K} (hf : f ≠ 0) :
    liftPoly8 s f ≠ 0 := by
  intro h
  have h1 := congrArg (aeval (fun _ : Fin 8 ↦ (Polynomial.X : Polynomial K))) h
  rw [liftPoly8, ← Polynomial.aeval_algHom_apply, aeval_X, Polynomial.aeval_X_left_apply,
    map_zero] at h1
  exact hf h1

private lemma notMem_vars_liftPoly8_t0 {s v : Fin 8} (hv : v ≠ s) (f : Polynomial K) :
    v ∉ (liftPoly8 s f).vars := by
  classical
  intro hmem
  rw [liftPoly8_eq_rename_t0] at hmem
  obtain ⟨u, -, hu⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
  exact hv hu.symm

private lemma cc_ne_zero {c0 : K} (h : c0 ≠ 0) : cc c0 ≠ 0 :=
  (map_ne_zero _).mpr h

private lemma aeval_pp (P : MvPolynomial (Fin 8) K) (V : Polynomial K) (c s : Fin 8) :
    aeval (cubeRestrict P c) (pp P V s) = qq P V c s := by
  rw [pp, map_mul, aeval_liftPoly8_t0]; rfl

private lemma wt_cube_ne [Infinite K] {P : MvPolynomial (Fin 8) K} {V : Polynomial K} {c0 : K}
    (H : T0Hyp P V c0) (c s : Fin 8) : wt P V (cubeVertex c s) ≠ 0 := by
  have h := aeval_cubeRestrict_ne_zero_of_notMem H.irr H.MA H.vars H.GA c
    (liftPoly8_ne_zero_t0 (s := s) H.V0)
    (notMem_vars_liftPoly8_t0 (v := if s = 0 then 1 else 0) (by split_ifs with h <;> simp [h]; omega) V)
  rw [aeval_liftPoly8_t0] at h
  exact h

private lemma exists_cubeVertex (v : Fin 16) : ∃ c s : Fin 8, cubeVertex c s = v := by
  revert v; decide

private lemma wt_ne [Infinite K] {P : MvPolynomial (Fin 8) K} {V : Polynomial K} {c0 : K}
    (H : T0Hyp P V c0) (v : Fin 16) : wt P V v ≠ 0 := by
  obtain ⟨c, s, rfl⟩ := exists_cubeVertex v
  exact wt_cube_ne H c s

private lemma qq_ne [Infinite K] {P : MvPolynomial (Fin 8) K} {V : Polynomial K} {c0 : K}
    (H : T0Hyp P V c0) (c s : Fin 8) : qq P V c s ≠ 0 :=
  mul_ne_zero (gradP_ne_zero H.irr H.MA H.vars H.GA c s) (wt_cube_ne H c s)

/-- A pure pair slope `c₀ V(X_j)/V(X_i)` on cube `c`: `q_{c,i} = c₀ q_{c,j}`. -/
private lemma qq_pair [Infinite K] {P : MvPolynomial (Fin 8) K} {V : Polynomial K} {c0 : K}
    (hMA : PolyMA P) (hGA : GenericAgree (evalP P)) {i j : Fin 8}
    (h : PairSlope (Polynomial.C c0 * V) V i j P) (c : Fin 8) :
    qq P V c i = cc c0 * qq P V c j := by
  obtain ⟨Q, hQ⟩ := h
  have h0 := congrArg (aeval (cubeRestrict P c)) hQ
  rw [map_mul, aeval_cubeRestrict_eq_zero hMA hGA c, zero_mul, map_sub, map_mul, map_mul,
    aeval_liftPoly8_t0, aeval_liftPoly8_t0, map_mul, Polynomial.aeval_C] at h0
  unfold qq cc wt
  change gradP P c i * Polynomial.aeval (cubeRestrict P c i) V =
    _ * (gradP P c j * Polynomial.aeval (cubeRestrict P c j) V)
  simp only [gradP]
  linear_combination h0

private lemma qq01 [Infinite K] {P : MvPolynomial (Fin 8) K} {V : Polynomial K} {c0 : K}
    (H : T0Hyp P V c0) (c : Fin 8) : qq P V c 0 = cc c0 * qq P V c 1 := qq_pair H.MA H.GA H.s01 c
private lemma qq24 [Infinite K] {P : MvPolynomial (Fin 8) K} {V : Polynomial K} {c0 : K}
    (H : T0Hyp P V c0) (c : Fin 8) : qq P V c 2 = cc c0 * qq P V c 4 := qq_pair H.MA H.GA H.s24 c
private lemma qq35 [Infinite K] {P : MvPolynomial (Fin 8) K} {V : Polynomial K} {c0 : K}
    (H : T0Hyp P V c0) (c : Fin 8) : qq P V c 3 = cc c0 * qq P V c 5 := qq_pair H.MA H.GA H.s35 c
private lemma qq67 [Infinite K] {P : MvPolynomial (Fin 8) K} {V : Polynomial K} {c0 : K}
    (H : T0Hyp P V c0) (c : Fin 8) : qq P V c 6 = cc c0 * qq P V c 7 := qq_pair H.MA H.GA H.s67 c

/-- **Genericity transfer.** A constant linear relation between two weighted gradients on one cube
holds on every cube. -/
private lemma qq_transfer [Infinite K] {P : MvPolynomial (Fin 8) K} {V : Polynomial K} {c0 : K}
    (H : T0Hyp P V c0) {j j' : Fin 8} {k : K} {c : Fin 8}
    (h : qq P V c j = algebraMap K (RatF (Fin 11) K) k * qq P V c j') (c' : Fin 8) :
    qq P V c' j = algebraMap K (RatF (Fin 11) K) k * qq P V c' j' := by
  have hz : aeval (cubeRestrict P c) (pp P V j - C k * pp P V j') = 0 := by
    rw [map_sub, map_mul, aeval_C, aeval_pp, aeval_pp, h, sub_self]
  obtain ⟨Q, hQ⟩ := dvd_of_aeval_cubeRestrict_zero_any H.irr H.MA H.vars H.GA c hz
  have h0 := congrArg (aeval (cubeRestrict P c')) hQ
  rw [map_mul, aeval_cubeRestrict_eq_zero H.MA H.GA c', zero_mul, map_sub, map_mul, aeval_C,
    aeval_pp, aeval_pp] at h0
  exact sub_eq_zero.mp h0

private lemma rr_mul [Infinite K] {P : MvPolynomial (Fin 8) K} {V : Polynomial K} {c0 : K}
    (H : T0Hyp P V c0) (j c : Fin 8) : rr P V j c * qq P V c 7 = qq P V c j := by
  unfold rr; field_simp [qq_ne H c 7]

/-- Transfer of `r_j(c) = k`. -/
private lemma rr_transfer [Infinite K] {P : MvPolynomial (Fin 8) K} {V : Polynomial K} {c0 : K}
    (H : T0Hyp P V c0) {j : Fin 8} {k : K} {c : Fin 8}
    (h : rr P V j c = algebraMap K (RatF (Fin 11) K) k) (c' : Fin 8) :
    rr P V j c' = algebraMap K (RatF (Fin 11) K) k := by
  have h1 : qq P V c j = algebraMap K (RatF (Fin 11) K) k * qq P V c 7 := by
    rw [← rr_mul H j c, h]
  have h2 := qq_transfer H h1 c'
  unfold rr; rw [h2]; field_simp [qq_ne H c' 7]

/-- Transfer of `r_j(c) = k r_{j'}(c)`. -/
private lemma rr_transfer2 [Infinite K] {P : MvPolynomial (Fin 8) K} {V : Polynomial K} {c0 : K}
    (H : T0Hyp P V c0) {j j' : Fin 8} {k : K} {c : Fin 8}
    (h : rr P V j c = algebraMap K (RatF (Fin 11) K) k * rr P V j' c) (c' : Fin 8) :
    rr P V j c' = algebraMap K (RatF (Fin 11) K) k * rr P V j' c' := by
  have h1 : qq P V c j = algebraMap K (RatF (Fin 11) K) k * qq P V c j' := by
    rw [← rr_mul H j c, ← rr_mul H j' c, h]; ring
  have h2 := qq_transfer H h1 c'
  unfold rr; rw [h2]; ring

/-! ## §3. Vector fields and the weighted cube equation -/

private lemma vf_add (a : Fin 11 → RatF (Fin 11) K) (f g : RatF (Fin 11) K) :
    vf a (f + g) = vf a f + vf a g := by
  simp only [vf, pderivFrac_add, mul_add, Finset.sum_add_distrib]

private lemma vf_sub (a : Fin 11 → RatF (Fin 11) K) (f g : RatF (Fin 11) K) :
    vf a (f - g) = vf a f - vf a g := by
  simp only [vf, pderivFrac_sub, mul_sub, Finset.sum_sub_distrib]

private lemma vf_mul (a : Fin 11 → RatF (Fin 11) K) (f g : RatF (Fin 11) K) :
    vf a (f * g) = vf a f * g + f * vf a g := by
  simp only [vf, pderivFrac_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ ↦ by ring

private lemma vf_div (a : Fin 11 → RatF (Fin 11) K) (f g : RatF (Fin 11) K) :
    vf a (f / g) = (vf a f * g - f * vf a g) / g ^ 2 := by
  simp only [vf, pderivFrac_div, Finset.sum_mul, Finset.mul_sum, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun u _ ↦ by ring

private lemma vf_const (a : Fin 11 → RatF (Fin 11) K) (k : K) :
    vf a (algebraMap K (RatF (Fin 11) K) k) = 0 := by
  simp [vf, pderivFrac_C]

private lemma vf_aeval (a : Fin 11 → RatF (Fin 11) K) (g : Fin 8 → RatF (Fin 11) K)
    (F : MvPolynomial (Fin 8) K) :
    vf a (aeval g F) = ∑ t : Fin 8, aeval g (pderiv t F) * vf a (g t) := by
  simp only [vf, pderivFrac_aeval, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring

private lemma vf_cube_sum [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (hGA : GenericAgree (evalP P)) (a : Fin 11 → RatF (Fin 11) K) (c : Fin 8) :
    ∑ s : Fin 8, gradP P c s * vf a (cubeRestrict P c s) = 0 := by
  have h := congrArg (vf a) (aeval_cubeRestrict_eq_zero hMA hGA c)
  rw [vf_aeval] at h
  have h0 : vf a 0 = 0 := by simp [vf, pderivFrac_zero]
  rw [h0] at h
  exact h

/-- **Weighted cube equation `(E_c)`**, divided by `q_{c,7}`. -/
private lemma ec [Infinite K] {P : MvPolynomial (Fin 8) K} {V : Polynomial K} {c0 : K}
    (H : T0Hyp P V c0) (a : Fin 11 → RatF (Fin 11) K) (c : Fin 8) :
    rr P V 1 c * (cc c0 * UU P V a (cubeVertex c 0) + UU P V a (cubeVertex c 1)) +
      rr P V 4 c * (cc c0 * UU P V a (cubeVertex c 2) + UU P V a (cubeVertex c 4)) +
      rr P V 5 c * (cc c0 * UU P V a (cubeVertex c 3) + UU P V a (cubeVertex c 5)) +
      (cc c0 * UU P V a (cubeVertex c 6) + UU P V a (cubeVertex c 7)) = 0 := by
  have hs := vf_cube_sum H.MA H.GA a c
  rw [Fin.sum_univ_eight] at hs
  have hq : ∀ s, gradP P c s * vf a (cubeRestrict P c s) =
      qq P V c s * UU P V a (cubeVertex c s) := fun s ↦ by
    unfold qq UU; field_simp [wt_cube_ne H c s]; rfl
  simp only [hq] at hs
  rw [qq01 H, qq24 H, qq35 H, qq67 H] at hs
  have h7 := qq_ne H c 7
  unfold rr
  field_simp
  linear_combination hs

/-- `u_v = b_v` at the initial coordinates for the field `Σ b_u w_u ∂_u`. -/
private lemma UU_init [Infinite K] {P : MvPolynomial (Fin 8) K} {V : Polynomial K} {c0 : K}
    (H : T0Hyp P V c0) (b : Fin 11 → RatF (Fin 11) K) (u : Fin 11) :
    UU P V (fa P V b) (iv u) = b u := by
  have hs : solCoord P (iv u) = toRat (X u) := solCoord_init P u
  unfold UU vf
  rw [hs]
  simp only [pderivFrac_X, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, fa]
  field_simp [wt_ne H (iv u)]

/-! ## §4. The six cube equations used, with initial values substituted -/

section CubeEqs

variable [Infinite K] {P : MvPolynomial (Fin 8) K} {V : Polynomial K} {c0 : K}

private lemma ec0 (H : T0Hyp P V c0) (b : Fin 11 → RatF (Fin 11) K) :
    rr P V 1 0 * (cc c0 * b 0 + b 1) + rr P V 4 0 * (cc c0 * b 2 + b 5) +
      rr P V 5 0 * (cc c0 * b 3 + b 6) + (cc c0 * b 8 + UU P V (fa P V b) 11) = 0 := by
  rw [← UU_init H b 0, ← UU_init H b 1, ← UU_init H b 2, ← UU_init H b 5, ← UU_init H b 3,
    ← UU_init H b 6, ← UU_init H b 8]
  exact ec H (fa P V b) 0

private lemma ec1 (H : T0Hyp P V c0) (b : Fin 11 → RatF (Fin 11) K) :
    rr P V 1 1 * (cc c0 * b 0 + b 1) + rr P V 4 1 * (cc c0 * b 2 + b 5) +
      rr P V 5 1 * (cc c0 * b 4 + b 7) + (cc c0 * b 9 + UU P V (fa P V b) 12) = 0 := by
  rw [← UU_init H b 0, ← UU_init H b 1, ← UU_init H b 2, ← UU_init H b 5, ← UU_init H b 4,
    ← UU_init H b 7, ← UU_init H b 9]
  exact ec H (fa P V b) 1

private lemma ec2 (H : T0Hyp P V c0) (b : Fin 11 → RatF (Fin 11) K) :
    rr P V 1 2 * (cc c0 * b 0 + b 1) + rr P V 4 2 * (cc c0 * b 3 + b 6) +
      rr P V 5 2 * (cc c0 * b 4 + b 7) + (cc c0 * b 10 + UU P V (fa P V b) 13) = 0 := by
  rw [← UU_init H b 0, ← UU_init H b 1, ← UU_init H b 3, ← UU_init H b 6, ← UU_init H b 4,
    ← UU_init H b 7, ← UU_init H b 10]
  exact ec H (fa P V b) 2

private lemma ec3 (H : T0Hyp P V c0) (b : Fin 11 → RatF (Fin 11) K) :
    rr P V 1 3 * (cc c0 * b 0 + b 2) + rr P V 4 3 * (cc c0 * b 3 + b 8) +
      rr P V 5 3 * (cc c0 * b 4 + b 9) + (cc c0 * b 10 + UU P V (fa P V b) 14) = 0 := by
  rw [← UU_init H b 0, ← UU_init H b 2, ← UU_init H b 3, ← UU_init H b 8, ← UU_init H b 4,
    ← UU_init H b 9, ← UU_init H b 10]
  exact ec H (fa P V b) 3

private lemma ec4 (H : T0Hyp P V c0) (b : Fin 11 → RatF (Fin 11) K) :
    rr P V 1 4 * (cc c0 * b 1 + b 5) + rr P V 4 4 * (cc c0 * b 6 + UU P V (fa P V b) 11) +
      rr P V 5 4 * (cc c0 * b 7 + UU P V (fa P V b) 12) +
      (cc c0 * UU P V (fa P V b) 13 + UU P V (fa P V b) 15) = 0 := by
  rw [← UU_init H b 1, ← UU_init H b 5, ← UU_init H b 6, ← UU_init H b 7]
  exact ec H (fa P V b) 4

private lemma ec7 (H : T0Hyp P V c0) (b : Fin 11 → RatF (Fin 11) K) :
    rr P V 1 7 * (cc c0 * b 4 + b 7) + rr P V 4 7 * (cc c0 * b 9 + UU P V (fa P V b) 12) +
      rr P V 5 7 * (cc c0 * b 10 + UU P V (fa P V b) 13) +
      (cc c0 * UU P V (fa P V b) 14 + UU P V (fa P V b) 15) = 0 := by
  rw [← UU_init H b 4, ← UU_init H b 7, ← UU_init H b 9, ← UU_init H b 10]
  exact ec H (fa P V b) 7

/-- **Master relation.** Eliminating the solved vertices `11, …, 15` from the cube equations of
`c₀, c₁, c₂, c₃, c₄, c₇` (the combination `E₄ - E₇ + c₀E₃ - r₄(c₄)E₀ - (r₅(c₄) - r₄(c₇))E₁
- (c₀ - r₅(c₇))E₂`). -/
private lemma master (H : T0Hyp P V c0) (b : Fin 11 → RatF (Fin 11) K) :
    rr P V 1 4 * (cc c0 * b 1 + b 5) + rr P V 4 4 * (cc c0 * b 6) + rr P V 5 4 * (cc c0 * b 7) -
      (rr P V 1 7 * (cc c0 * b 4 + b 7) + rr P V 4 7 * (cc c0 * b 9) +
        rr P V 5 7 * (cc c0 * b 10)) +
      cc c0 * (rr P V 1 3 * (cc c0 * b 0 + b 2) + rr P V 4 3 * (cc c0 * b 3 + b 8) +
        rr P V 5 3 * (cc c0 * b 4 + b 9) + cc c0 * b 10) -
      rr P V 4 4 * (rr P V 1 0 * (cc c0 * b 0 + b 1) + rr P V 4 0 * (cc c0 * b 2 + b 5) +
        rr P V 5 0 * (cc c0 * b 3 + b 6) + cc c0 * b 8) -
      (rr P V 5 4 - rr P V 4 7) * (rr P V 1 1 * (cc c0 * b 0 + b 1) +
        rr P V 4 1 * (cc c0 * b 2 + b 5) + rr P V 5 1 * (cc c0 * b 4 + b 7) + cc c0 * b 9) -
      (cc c0 - rr P V 5 7) * (rr P V 1 2 * (cc c0 * b 0 + b 1) +
        rr P V 4 2 * (cc c0 * b 3 + b 6) + rr P V 5 2 * (cc c0 * b 4 + b 7) + cc c0 * b 10) =
      0 := by
  linear_combination ec4 H b - ec7 H b + cc c0 * ec3 H b - rr P V 4 4 * ec0 H b -
    (rr P V 5 4 - rr P V 4 7) * ec1 H b - (cc c0 - rr P V 5 7) * ec2 H b

/-! ## §5. Step 1: `r_j(c₄) = r_j(c₃)` -/

private lemma step1_1 (H : T0Hyp P V c0) : rr P V 1 4 = rr P V 1 3 := by
  have h := master H ![0, 0, 1, 0, 0, -cc c0, 0, 0, 0, 0, 0]
  simp only [Matrix.cons_val] at h
  have h2 : cc c0 * (rr P V 1 4 - rr P V 1 3) = 0 := by linear_combination -h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (cc_ne_zero H.c00))

private lemma step1_4 (H : T0Hyp P V c0) : rr P V 4 4 = rr P V 4 3 := by
  have h := master H ![0, 0, 0, 1, 0, 0, -cc c0, 0, 0, 0, 0]
  simp only [Matrix.cons_val] at h
  have h2 : cc c0 ^ 2 * (rr P V 4 4 - rr P V 4 3) = 0 := by linear_combination -h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 (cc_ne_zero H.c00)))

private lemma step1_5 (H : T0Hyp P V c0) : rr P V 5 4 = rr P V 5 3 := by
  have h := master H ![0, 0, 0, 0, 1, 0, 0, -cc c0, 0, 0, 0]
  simp only [Matrix.cons_val] at h
  have h2 : cc c0 ^ 2 * (rr P V 5 4 - rr P V 5 3) = 0 := by linear_combination -h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 (cc_ne_zero H.c00)))

/-! ## §6. Step 2: the relations `(R2)`, `(R3)`, `(R4)` -/

private lemma relR3 (H : T0Hyp P V c0) :
    rr P V 4 3 * (cc c0 - rr P V 5 0) = rr P V 4 2 * (cc c0 - rr P V 5 7) := by
  have h := master H ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]
  simp only [Matrix.cons_val] at h
  rw [step1_4 H] at h
  linear_combination h

private lemma relR4 (H : T0Hyp P V c0) :
    rr P V 5 3 * (cc c0 - rr P V 5 1) - cc c0 * rr P V 5 2 - rr P V 1 7 +
      rr P V 4 7 * rr P V 5 1 + rr P V 5 7 * rr P V 5 2 = 0 := by
  have h := master H ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]
  simp only [Matrix.cons_val] at h
  rw [step1_5 H] at h
  linear_combination h

private lemma relR2 (H : T0Hyp P V c0) :
    rr P V 1 3 - rr P V 4 3 * rr P V 4 0 - rr P V 5 3 * rr P V 4 1 +
      rr P V 4 7 * rr P V 4 1 = 0 := by
  have h := master H ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]
  simp only [Matrix.cons_val] at h
  rw [step1_1 H, step1_4 H, step1_5 H] at h
  linear_combination h

end CubeEqs

/-! ## §7. Polynomial lemma `(L)`: commutation of the pair fields -/

/-- The polynomial pair field `V(X_i)∂_i - c₀ V(X_{i'})∂_{i'}`. -/
private def Dop (V : Polynomial K) (c0 : K) (i i' : Fin 8) (F : MvPolynomial (Fin 8) K) :
    MvPolynomial (Fin 8) K :=
  liftPoly8 i V * pderiv i F - C c0 * liftPoly8 i' V * pderiv i' F

private lemma pderiv_liftPoly8_t0 (j s : Fin 8) (f : Polynomial K) :
    pderiv j (liftPoly8 s f) = if j = s then liftPoly8 s (Polynomial.derivative f) else 0 := by
  rw [liftPoly8, Derivation.map_aeval, pderiv_X, smul_eq_mul]
  by_cases h : j = s
  · subst h; simp [liftPoly8]
  · simp [h, Ne.symm h]

private lemma pderiv_comm_t0 (i j : Fin 8) (p : MvPolynomial (Fin 8) K) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n h =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, pderiv_X, h, Pi.single_apply]
    split_ifs <;> simp only [pderiv_one, map_zero, mul_zero, add_zero, mul_one] <;> ring

private lemma Dop_comm (V : Polynomial K) (c0 : K) {i i' : Fin 8} (hii : i ≠ i') (s : Fin 8)
    (F : MvPolynomial (Fin 8) K) :
    Dop V c0 i i' (pderiv s F * liftPoly8 s V) = pderiv s (Dop V c0 i i' F) * liftPoly8 s V := by
  unfold Dop
  simp only [map_sub, Derivation.leibniz, smul_eq_mul, pderiv_C, mul_zero, add_zero,
    pderiv_liftPoly8_t0]
  rw [pderiv_comm_t0 i s F, pderiv_comm_t0 i' s F]
  by_cases hsi : s = i
  · subst hsi
    simp [hii, Ne.symm hii]
    ring
  · by_cases hsi' : s = i'
    · subst hsi'
      simp [hsi, Ne.symm hsi]
      ring
    · simp [hsi, hsi', Ne.symm hsi, Ne.symm hsi']
      ring

/-- **Lemma `(L)`.** If `V(X_i)∂_i P - c₀ V(X_{i'})∂_{i'} P = μ P`, then the pair field maps the
avatar `p_s` to `μ p_s` modulo `P`. -/
private lemma Dop_pp {P : MvPolynomial (Fin 8) K} {V : Polynomial K} {c0 : K} {i i' : Fin 8}
    (hii : i ≠ i') (h : PairSlope (Polynomial.C c0 * V) V i i' P) :
    ∃ μ : MvPolynomial (Fin 8) K, ∀ s : Fin 8,
      Dop V c0 i i' (pp P V s) = μ * pp P V s + liftPoly8 s V * pderiv s μ * P := by
  obtain ⟨Q, hQ⟩ := h
  have hD : Dop V c0 i i' P = P * Q := by
    rw [← hQ, Dop, liftPoly8, liftPoly8, liftPoly8, map_mul, Polynomial.aeval_C,
      MvPolynomial.algebraMap_eq]
    ring
  refine ⟨Q, fun s ↦ ?_⟩
  rw [pp, Dop_comm V c0 hii, hD, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

/-! ## §8. Flow invariance -/

section Flow

variable [Infinite K] {P : MvPolynomial (Fin 8) K} {V : Polynomial K} {c0 : K}

private lemma vf_cube_vertex (H : T0Hyp P V c0) (a : Fin 11 → RatF (Fin 11) K) (c t : Fin 8) :
    vf a (cubeRestrict P c t) =
      UU P V a (cubeVertex c t) * aeval (cubeRestrict P c) (liftPoly8 t V) := by
  rw [aeval_liftPoly8_t0]
  unfold UU
  change _ = _ / wt P V (cubeVertex c t) * wt P V (cubeVertex c t)
  field_simp [wt_cube_ne H c t]
  rfl

/-- On a cube whose four slot pairs are preserved by the field, every weighted gradient is an
eigenvector of the field with one common eigenvalue. -/
private lemma flow_cube (H : T0Hyp P V c0) (a : Fin 11 → RatF (Fin 11) K) (c : Fin 8)
    (h1 : UU P V a (cubeVertex c 1) = -cc c0 * UU P V a (cubeVertex c 0))
    (h4 : UU P V a (cubeVertex c 4) = -cc c0 * UU P V a (cubeVertex c 2))
    (h5 : UU P V a (cubeVertex c 5) = -cc c0 * UU P V a (cubeVertex c 3))
    (h7 : UU P V a (cubeVertex c 7) = -cc c0 * UU P V a (cubeVertex c 6)) :
    ∃ Λ : RatF (Fin 11) K, ∀ s, vf a (qq P V c s) = Λ * qq P V c s := by
  obtain ⟨μ1, hμ1⟩ := Dop_pp (by decide) H.s01
  obtain ⟨μ2, hμ2⟩ := Dop_pp (by decide) H.s24
  obtain ⟨μ3, hμ3⟩ := Dop_pp (by decide) H.s35
  obtain ⟨μ4, hμ4⟩ := Dop_pp (by decide) H.s67
  have key : ∀ F : MvPolynomial (Fin 8) K, vf a (aeval (cubeRestrict P c) F) =
      UU P V a (cubeVertex c 0) * aeval (cubeRestrict P c) (Dop V c0 0 1 F) +
      UU P V a (cubeVertex c 2) * aeval (cubeRestrict P c) (Dop V c0 2 4 F) +
      UU P V a (cubeVertex c 3) * aeval (cubeRestrict P c) (Dop V c0 3 5 F) +
      UU P V a (cubeVertex c 6) * aeval (cubeRestrict P c) (Dop V c0 6 7 F) := fun F ↦ by
    rw [vf_aeval, Fin.sum_univ_eight]
    simp only [vf_cube_vertex H a c, Dop, map_sub, map_mul, aeval_C, h1, h4, h5, h7]
    unfold cc
    ring
  refine ⟨UU P V a (cubeVertex c 0) * aeval (cubeRestrict P c) μ1 +
    UU P V a (cubeVertex c 2) * aeval (cubeRestrict P c) μ2 +
    UU P V a (cubeVertex c 3) * aeval (cubeRestrict P c) μ3 +
    UU P V a (cubeVertex c 6) * aeval (cubeRestrict P c) μ4, fun s ↦ ?_⟩
  rw [← aeval_pp, key, hμ1, hμ2, hμ3, hμ4]
  simp only [map_add, map_mul, aeval_cubeRestrict_eq_zero H.MA H.GA c, mul_zero, add_zero]
  ring

private lemma vf_rr_of_flow {a : Fin 11 → RatF (Fin 11) K} {c : Fin 8}
    (h : ∃ Λ : RatF (Fin 11) K, ∀ s, vf a (qq P V c s) = Λ * qq P V c s) (j : Fin 8) :
    vf a (rr P V j c) = 0 := by
  obtain ⟨Λ, hΛ⟩ := h
  rw [rr, vf_div, hΛ j, hΛ 7]
  ring

/-- Fields preserving the four initial direction-1 pairs. -/
private def PPres (c0 : K) (b : Fin 11 → RatF (Fin 11) K) : Prop :=
  b 1 = -cc c0 * b 0 ∧ b 5 = -cc c0 * b 2 ∧ b 6 = -cc c0 * b 3 ∧ b 7 = -cc c0 * b 4

/-- Invariance under all pair-preserving fields. -/
private def IsInv (P : MvPolynomial (Fin 8) K) (V : Polynomial K) (c0 : K)
    (f : RatF (Fin 11) K) : Prop :=
  ∀ b, PPres c0 b → vf (fa P V b) f = 0

private lemma u11_of_pres (H : T0Hyp P V c0) {b : Fin 11 → RatF (Fin 11) K} (hb : PPres c0 b) :
    UU P V (fa P V b) 11 = -cc c0 * b 8 := by
  obtain ⟨h1, h5, h6, h7⟩ := hb
  have := ec0 H b
  rw [h1, h5, h6] at this
  linear_combination this

private lemma u12_of_pres (H : T0Hyp P V c0) {b : Fin 11 → RatF (Fin 11) K} (hb : PPres c0 b) :
    UU P V (fa P V b) 12 = -cc c0 * b 9 := by
  obtain ⟨h1, h5, h6, h7⟩ := hb
  have := ec1 H b
  rw [h1, h5, h7] at this
  linear_combination this

private lemma u13_of_pres (H : T0Hyp P V c0) {b : Fin 11 → RatF (Fin 11) K} (hb : PPres c0 b) :
    UU P V (fa P V b) 13 = -cc c0 * b 10 := by
  obtain ⟨h1, h5, h6, h7⟩ := hb
  have := ec2 H b
  rw [h1, h6, h7] at this
  linear_combination this

private lemma u15_of_pres (H : T0Hyp P V c0) {b : Fin 11 → RatF (Fin 11) K} (hb : PPres c0 b) :
    UU P V (fa P V b) 15 = -cc c0 * UU P V (fa P V b) 14 := by
  have h12 := u12_of_pres H hb
  have h13 := u13_of_pres H hb
  obtain ⟨h1, h5, h6, h7⟩ := hb
  have := ec7 H b
  rw [h7, h12, h13] at this
  linear_combination this

private lemma inv_rr0 (H : T0Hyp P V c0) (j : Fin 8) : IsInv P V c0 (rr P V j 0) := by
  intro b hb
  refine vf_rr_of_flow (flow_cube H _ 0 ?_ ?_ ?_ ?_) j
  · change UU P V _ (iv 1) = _ * UU P V _ (iv 0); rw [UU_init H, UU_init H]; exact hb.1
  · change UU P V _ (iv 5) = _ * UU P V _ (iv 2); rw [UU_init H, UU_init H]; exact hb.2.1
  · change UU P V _ (iv 6) = _ * UU P V _ (iv 3); rw [UU_init H, UU_init H]; exact hb.2.2.1
  · change UU P V _ 11 = _ * UU P V _ (iv 8); rw [UU_init H]; exact u11_of_pres H hb

private lemma inv_rr1 (H : T0Hyp P V c0) (j : Fin 8) : IsInv P V c0 (rr P V j 1) := by
  intro b hb
  refine vf_rr_of_flow (flow_cube H _ 1 ?_ ?_ ?_ ?_) j
  · change UU P V _ (iv 1) = _ * UU P V _ (iv 0); rw [UU_init H, UU_init H]; exact hb.1
  · change UU P V _ (iv 5) = _ * UU P V _ (iv 2); rw [UU_init H, UU_init H]; exact hb.2.1
  · change UU P V _ (iv 7) = _ * UU P V _ (iv 4); rw [UU_init H, UU_init H]; exact hb.2.2.2
  · change UU P V _ 12 = _ * UU P V _ (iv 9); rw [UU_init H]; exact u12_of_pres H hb

private lemma inv_rr2 (H : T0Hyp P V c0) (j : Fin 8) : IsInv P V c0 (rr P V j 2) := by
  intro b hb
  refine vf_rr_of_flow (flow_cube H _ 2 ?_ ?_ ?_ ?_) j
  · change UU P V _ (iv 1) = _ * UU P V _ (iv 0); rw [UU_init H, UU_init H]; exact hb.1
  · change UU P V _ (iv 6) = _ * UU P V _ (iv 3); rw [UU_init H, UU_init H]; exact hb.2.2.1
  · change UU P V _ (iv 7) = _ * UU P V _ (iv 4); rw [UU_init H, UU_init H]; exact hb.2.2.2
  · change UU P V _ 13 = _ * UU P V _ (iv 10); rw [UU_init H]; exact u13_of_pres H hb

private lemma inv_rr7 (H : T0Hyp P V c0) (j : Fin 8) : IsInv P V c0 (rr P V j 7) := by
  intro b hb
  refine vf_rr_of_flow (flow_cube H _ 7 ?_ ?_ ?_ ?_) j
  · change UU P V _ (iv 7) = _ * UU P V _ (iv 4); rw [UU_init H, UU_init H]; exact hb.2.2.2
  · change UU P V _ 12 = _ * UU P V _ (iv 9); rw [UU_init H]; exact u12_of_pres H hb
  · change UU P V _ 13 = _ * UU P V _ (iv 10); rw [UU_init H]; exact u13_of_pres H hb
  · exact u15_of_pres H hb

private lemma inv_const (k : K) : IsInv P V c0 (algebraMap K (RatF (Fin 11) K) k) :=
  fun _ _ ↦ vf_const _ k

private lemma inv_cc : IsInv P V c0 (cc c0) := inv_const c0

private lemma inv_sub {f g : RatF (Fin 11) K} (hf : IsInv P V c0 f) (hg : IsInv P V c0 g) :
    IsInv P V c0 (f - g) := fun b hb ↦ by rw [vf_sub, hf b hb, hg b hb, sub_zero]

private lemma inv_add {f g : RatF (Fin 11) K} (hf : IsInv P V c0 f) (hg : IsInv P V c0 g) :
    IsInv P V c0 (f + g) := fun b hb ↦ by rw [vf_add, hf b hb, hg b hb, add_zero]

private lemma inv_mul {f g : RatF (Fin 11) K} (hf : IsInv P V c0 f) (hg : IsInv P V c0 g) :
    IsInv P V c0 (f * g) := fun b hb ↦ by rw [vf_mul, hf b hb, hg b hb]; ring

private lemma inv_div {f g : RatF (Fin 11) K} (hf : IsInv P V c0 f) (hg : IsInv P V c0 g) :
    IsInv P V c0 (f / g) := fun b hb ↦ by rw [vf_div, hf b hb, hg b hb]; ring

end Flow

/-! ## §9. Constancy -/

section Const

variable [Infinite K] {P : MvPolynomial (Fin 8) K} {V : Polynomial K} {c0 : K}

private lemma vf_fa_pair (u0 u1 : Fin 11) (x f : RatF (Fin 11) K) :
    vf (fa P V (Pi.single u0 1 + Pi.single u1 x)) f =
      wt P V (iv u0) * pderivFrac u0 f + x * (wt P V (iv u1) * pderivFrac u1 f) := by
  simp only [vf, fa, Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- An invariant function with vanishing partials in `x₁, x₁₂, x₁₃, x₁₄` is constant. -/
private lemma const_of_inv [CharZero K] (H : T0Hyp P V c0) {f : RatF (Fin 11) K}
    (hf : IsInv P V c0 f) (h1 : pderivFrac 1 f = 0) (h5 : pderivFrac 5 f = 0)
    (h6 : pderivFrac 6 f = 0) (h7 : pderivFrac 7 f = 0) :
    ∃ k : K, f = algebraMap K (RatF (Fin 11) K) k := by
  have hv : ∀ (u0 u1 : Fin 11) (x : RatF (Fin 11) K),
      PPres c0 (Pi.single u0 1 + Pi.single u1 x) →
        wt P V (iv u0) * pderivFrac u0 f + x * (wt P V (iv u1) * pderivFrac u1 f) = 0 :=
    fun u0 u1 x hb ↦ by rw [← vf_fa_pair]; exact hf _ hb
  have hw : ∀ u, wt P V (iv u) ≠ 0 := fun u ↦ wt_ne H _
  have d0 : pderivFrac 0 f = 0 := by
    have h := hv 0 1 (-cc c0) (by simp [PPres, Pi.single_apply])
    rw [h1] at h; simpa [hw] using h
  have d2 : pderivFrac 2 f = 0 := by
    have h := hv 2 5 (-cc c0) (by simp [PPres, Pi.single_apply])
    rw [h5] at h; simpa [hw] using h
  have d3 : pderivFrac 3 f = 0 := by
    have h := hv 3 6 (-cc c0) (by simp [PPres, Pi.single_apply])
    rw [h6] at h; simpa [hw] using h
  have d4 : pderivFrac 4 f = 0 := by
    have h := hv 4 7 (-cc c0) (by simp [PPres, Pi.single_apply])
    rw [h7] at h; simpa [hw] using h
  have d8 : pderivFrac 8 f = 0 := by
    have h := hv 8 8 0 (by simp [PPres, Pi.single_apply]); simpa [hw] using h
  have d9 : pderivFrac 9 f = 0 := by
    have h := hv 9 9 0 (by simp [PPres, Pi.single_apply]); simpa [hw] using h
  have d10 : pderivFrac 10 f = 0 := by
    have h := hv 10 10 0 (by simp [PPres, Pi.single_apply]); simpa [hw] using h
  apply exists_eq_algebraMap_of_pderivFrac_eq_zero
  intro u
  fin_cases u
  exacts [d0, h1, d2, d3, d4, h5, h6, h7, d8, d9, d10]

private lemma pd_cube3 {u : Fin 11} (hreg : regPoly (evalP P) ≠ 0)
    (hu : u = 1 ∨ u = 5 ∨ u = 6 ∨ u = 7) (t : Fin 8) :
    pderivFrac u (cubeRestrict P 3 t) = 0 := by
  have hX : ∀ v : Fin 11, v ≠ 1 → v ≠ 5 → v ≠ 6 → v ≠ 7 →
      pderivFrac u (toRat (X v : MvPolynomial (Fin 11) K)) = 0 := by
    intro v h1 h5 h6 h7
    rw [pderivFrac_X, if_neg]
    rcases hu with rfl | rfl | rfl | rfl <;> assumption
  have h14 : pderivFrac u (solCoord P ⟨11 + (3 : Fin 4).val, by omega⟩) = 0 :=
    pderivFrac_solCoord_lower_eq_zero hreg u 3
      (by rcases hu with rfl | rfl | rfl | rfl <;> decide)
  fin_cases t
  · exact hX 0 (by decide) (by decide) (by decide) (by decide)
  · exact hX 2 (by decide) (by decide) (by decide) (by decide)
  · exact hX 3 (by decide) (by decide) (by decide) (by decide)
  · exact hX 4 (by decide) (by decide) (by decide) (by decide)
  · exact hX 8 (by decide) (by decide) (by decide) (by decide)
  · exact hX 9 (by decide) (by decide) (by decide) (by decide)
  · exact hX 10 (by decide) (by decide) (by decide) (by decide)
  · exact h14

private lemma pd_rr3 (H : T0Hyp P V c0) {u : Fin 11} (hu : u = 1 ∨ u = 5 ∨ u = 6 ∨ u = 7)
    (j : Fin 8) : pderivFrac u (rr P V j 3) = 0 := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP H.MA)).mp H.GA
  rw [rr, ← aeval_pp, ← aeval_pp, pderivFrac_div, pderivFrac_aeval, pderivFrac_aeval]
  simp [pd_cube3 hreg hu]

/-- An invariant expression equal to `r_j(c₃)` makes `r_j` a constant on all cubes. -/
private lemma const_rr [CharZero K] (H : T0Hyp P V c0) (j : Fin 8) (hinv : IsInv P V c0 (rr P V j 3)) :
    ∃ k : K, ∀ c, rr P V j c = algebraMap K (RatF (Fin 11) K) k := by
  obtain ⟨k, hk⟩ := const_of_inv H hinv (pd_rr3 H (by decide) j) (pd_rr3 H (by decide) j)
    (pd_rr3 H (by decide) j) (pd_rr3 H (by decide) j)
  exact ⟨k, rr_transfer H hk⟩

/-! ## §10. Case analysis -/

private lemma consts [CharZero K] (H : T0Hyp P V c0) :
    ∃ k1 k4 k5 : K, ∀ c, rr P V 1 c = algebraMap K (RatF (Fin 11) K) k1 ∧
      rr P V 4 c = algebraMap K (RatF (Fin 11) K) k4 ∧
      rr P V 5 c = algebraMap K (RatF (Fin 11) K) k5 := by
  have R3 := relR3 H
  have R4 := relR4 H
  have R2 := relR2 H
  have hC : cc c0 = algebraMap K (RatF (Fin 11) K) c0 := rfl
  by_cases hI : rr P V 5 0 = cc c0
  · -- Case II: `r₅ ≡ c₀`.
    have h5all : ∀ c, rr P V 5 c = cc c0 := rr_transfer H hI
    have h17 : rr P V 1 7 = algebraMap K (RatF (Fin 11) K) c0 * rr P V 4 7 := by
      rw [h5all, h5all, h5all, h5all] at R4
      rw [← hC]; linear_combination -R4
    have h1all : ∀ c, rr P V 1 c = algebraMap K (RatF (Fin 11) K) c0 * rr P V 4 c :=
      rr_transfer2 H h17
    rw [h1all, h5all] at R2
    rw [← hC] at R2
    by_cases hIIa : rr P V 4 0 = cc c0
    · have h4all : ∀ c, rr P V 4 c = cc c0 := rr_transfer H hIIa
      refine ⟨c0 * c0, c0, c0, fun c ↦ ⟨?_, h4all c, h5all c⟩⟩
      rw [h1all, h4all, map_mul]; rfl
    · have hd : cc c0 - rr P V 4 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hIIa)
      have e : rr P V 4 3 = rr P V 4 1 * (cc c0 - rr P V 4 7) / (cc c0 - rr P V 4 0) := by
        field_simp; linear_combination R2
      have hinv : IsInv P V c0 (rr P V 4 3) := by
        rw [e]; exact inv_div (inv_mul (inv_rr1 H 4) (inv_sub inv_cc (inv_rr7 H 4)))
          (inv_sub inv_cc (inv_rr0 H 4))
      obtain ⟨k4, h4all⟩ := const_rr H 4 hinv
      refine ⟨c0 * k4, k4, c0, fun c ↦ ⟨?_, h4all c, h5all c⟩⟩
      rw [h1all, h4all, map_mul]
  · -- Case I: `r₅ ≠ c₀` on every cube.
    have hne : ∀ c, rr P V 5 c ≠ cc c0 := fun c h ↦ hI (rr_transfer H h 0)
    have e4 : rr P V 4 3 = rr P V 4 2 * (cc c0 - rr P V 5 7) / (cc c0 - rr P V 5 0) := by
      have hd : cc c0 - rr P V 5 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm (hne 0))
      field_simp; linear_combination R3
    have hinv4 : IsInv P V c0 (rr P V 4 3) := by
      rw [e4]; exact inv_div (inv_mul (inv_rr2 H 4) (inv_sub inv_cc (inv_rr7 H 5)))
        (inv_sub inv_cc (inv_rr0 H 5))
    obtain ⟨k4, h4all⟩ := const_rr H 4 hinv4
    have e5 : rr P V 5 3 = (cc c0 * rr P V 5 2 + rr P V 1 7 - rr P V 4 7 * rr P V 5 1 -
        rr P V 5 7 * rr P V 5 2) / (cc c0 - rr P V 5 1) := by
      have hd : cc c0 - rr P V 5 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (hne 1))
      field_simp; linear_combination R4
    have hinv5 : IsInv P V c0 (rr P V 5 3) := by
      rw [e5]
      exact inv_div (inv_sub (inv_sub (inv_add (inv_mul inv_cc (inv_rr2 H 5)) (inv_rr7 H 1))
        (inv_mul (inv_rr7 H 4) (inv_rr1 H 5))) (inv_mul (inv_rr7 H 5) (inv_rr2 H 5)))
        (inv_sub inv_cc (inv_rr1 H 5))
    obtain ⟨k5, h5all⟩ := const_rr H 5 hinv5
    have h13 : rr P V 1 3 = algebraMap K (RatF (Fin 11) K) (k4 * k5) := by
      simp only [h4all, h5all] at R2
      rw [map_mul]; linear_combination R2
    exact ⟨k4 * k5, k4, k5, fun c ↦ ⟨rr_transfer H h13 c, h4all c, h5all c⟩⟩

/-! ## §11. Packaging -/

private lemma zeroFirstOrderType_of_consts (H : T0Hyp P V c0) {k1 k4 k5 : K}
    (h : ∀ c, rr P V 1 c = algebraMap K (RatF (Fin 11) K) k1 ∧
      rr P V 4 c = algebraMap K (RatF (Fin 11) K) k4 ∧
      rr P V 5 c = algebraMap K (RatF (Fin 11) K) k5) :
    ZeroFirstOrderType P := by
  refine ⟨fun c ↦ qq P V c 7, fun v ↦ (wt P V v)⁻¹,
    fun _ ↦ ![c0 * k1, k1, c0 * k4, c0 * k5, k4, k5, c0, 1], fun c s ↦ ?_⟩
  have hq : qq P V c s =
      algebraMap K (RatF (Fin 11) K) (![c0 * k1, k1, c0 * k4, c0 * k5, k4, k5, c0, 1] s) *
        qq P V c 7 := by
    obtain ⟨e1, e4, e5⟩ := h c
    have q1 := rr_mul H 1 c
    have q4 := rr_mul H 4 c
    have q5 := rr_mul H 5 c
    rw [e1] at q1; rw [e4] at q4; rw [e5] at q5
    fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
      map_mul, map_one]
    · rw [qq01 H, ← q1, cc]; ring
    · rw [← q1]
    · rw [qq24 H, ← q4, cc]; ring
    · rw [qq35 H, ← q5, cc]; ring
    · rw [← q4]
    · rw [← q5]
    · rw [qq67 H]; rfl
    · ring
  have hw := wt_cube_ne H c s
  have hg : gradP P c s = qq P V c s / wt P V (cubeVertex c s) := by
    unfold qq; field_simp
  rw [hg, hq]
  field_simp

end Const

/-! ## §12. Main theorem -/

/-- **`Edge1SlopeT0`.** Four pure pair slopes `c₀ V(X_j) / V(X_i)` on the direction-1 edges force
uniform first-order type. -/
theorem edge1SlopeT0 [IsAlgClosed K] [CharZero K] : Edge1SlopeT0 K := by
  intro P hirr hMA hvars hGA V c0 hV hc0 h
  have : Infinite K := IsAlgClosed.instInfinite
  have H : T0Hyp P V c0 := ⟨hirr, hMA, hvars, hGA, hV, hc0, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  obtain ⟨k1, k4, k5, hk⟩ := consts H
  exact zeroFirstOrderType_of_consts H hk

end
