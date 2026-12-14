/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.EscapeE2Cocycle1

/-!
# O2 Direct-Proof Phase 3 — orbit 1: the cocycle Lemma 6.3 (lane P4)

`docs/conjectures/o2-direct-phase3.md` §6.3 (orbit 1) and §6.8 steps 1–2, matrix-free.

Write `v = (N₀, D₀)(x, x₁, x₂, x₁₂)` and `M₀ = M(e; e₃)`, `M₁ = M(e; e₄)`, `M₃ = M(e₃; e₃₄)`,
`M₄ = M(e₄; e₃₄)` (the matrix `M` of the bilinear representation at the `mid` slots of the cubes
`123, 124, T₃(124), T₄(123)`).  The four cube relations `(φ_lo)ᵀ M φ_hi = 0` chain into

  `z ⊥ A₁ v` and `z ⊥ A₂ v`, `A₁ = M₃ᵀ J M₀ᵀ`, `A₂ = M₄ᵀ J M₁ᵀ`, `z = (N₀, D₀)(e₃₄; x₂₃₄, T)`,

so the quadratic form `det[A₁ v, A₂ v] = α n² + β n d + γ d²` vanishes.  Its coefficients are free
of `x₁₂` while `n / d` is not, so `α = β = γ = 0`.  Then `det M₀ · det M₁ · B° = C₀₀ · H` with
`H = J M₁ᵀ adj(M₀ᵀ) J⁻¹` free of `x₃₄` (exact ring identities, `D_id`), which is Lemma 6.3.

Proved: `e2Orbit1Lemma63 : E2Orbit1Lemma63 K`, hence `e2Orbit1Wronsk`, `e2Orbit1Dichotomy`,
`e2Orbit1Cocycle` (kernel-checked).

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

/-! ## §1. Ring identities -/

section Alg

variable {R : Type*} [CommRing R] (M0 M1 M3 M4 : Fin 2 → Fin 2 → R)

private def qα : R :=
  M0 0 0*M1 0 0*M3 1 0*M4 1 1 - M0 0 0*M1 0 0*M4 1 0*M3 1 1 + M0 0 0*M4 0 0*M1 0 1*M3 1 1 -
  M0 0 0*M1 0 1*M4 0 1*M3 1 0 - M1 0 0*M3 0 0*M0 0 1*M4 1 1 + M1 0 0*M0 0 1*M3 0 1*M4 1 0 +
  M3 0 0*M0 0 1*M1 0 1*M4 0 1 - M4 0 0*M0 0 1*M1 0 1*M3 0 1

private def qβ : R :=
  M0 0 0*M4 0 0*M1 1 1*M3 1 1 - M0 0 0*M4 0 1*M3 1 0*M1 1 1 + M0 0 0*M1 1 0*M3 1 0*M4 1 1 -
  M0 0 0*M1 1 0*M4 1 0*M3 1 1 - M1 0 0*M3 0 0*M0 1 1*M4 1 1 + M1 0 0*M3 0 1*M4 1 0*M0 1 1 +
  M1 0 0*M0 1 0*M3 1 0*M4 1 1 - M1 0 0*M0 1 0*M4 1 0*M3 1 1 + M3 0 0*M0 0 1*M4 0 1*M1 1 1 -
  M3 0 0*M0 0 1*M1 1 0*M4 1 1 + M3 0 0*M1 0 1*M4 0 1*M0 1 1 - M4 0 0*M0 0 1*M3 0 1*M1 1 1 -
  M4 0 0*M1 0 1*M3 0 1*M0 1 1 + M4 0 0*M1 0 1*M0 1 0*M3 1 1 + M0 0 1*M3 0 1*M1 1 0*M4 1 0 -
  M1 0 1*M4 0 1*M0 1 0*M3 1 0

private def qγ : R :=
  M3 0 0*M4 0 1*M0 1 1*M1 1 1 - M3 0 0*M1 1 0*M0 1 1*M4 1 1 - M4 0 0*M3 0 1*M0 1 1*M1 1 1 +
  M4 0 0*M0 1 0*M1 1 1*M3 1 1 + M3 0 1*M1 1 0*M4 1 0*M0 1 1 - M4 0 1*M0 1 0*M3 1 0*M1 1 1 +
  M0 1 0*M1 1 0*M3 1 0*M4 1 1 - M0 1 0*M1 1 0*M4 1 0*M3 1 1

private def qC : R :=
  M0 0 0*M4 0 0*M1 1 1*M3 1 1 - M0 0 0*M4 0 1*M3 1 0*M1 1 1 + M0 0 0*M1 1 0*M3 1 0*M4 1 1 -
  M0 0 0*M1 1 0*M4 1 0*M3 1 1 + M3 0 0*M0 0 1*M4 0 1*M1 1 1 - M3 0 0*M0 0 1*M1 1 0*M4 1 1 -
  M4 0 0*M0 0 1*M3 0 1*M1 1 1 + M0 0 1*M3 0 1*M1 1 0*M4 1 0

/-- `H = J M₁ᵀ adj(M₀ᵀ) J⁻¹`. -/
private def qH : Fin 2 → Fin 2 → R :=
  ![![M0 0 0 * M1 1 1 - M1 0 1 * M0 1 0, M0 0 1 * M1 1 1 - M1 0 1 * M0 1 1],
    ![-(M0 0 0 * M1 1 0) + M1 0 0 * M0 1 0, M1 0 0 * M0 1 1 - M0 0 1 * M1 1 0]]

/-- `B° = adj(M₄)ᵀ M₃ᵀ`. -/
private def qB : Fin 2 → Fin 2 → R :=
  ![![M4 1 1 * M3 0 0 - M4 1 0 * M3 0 1, M4 1 1 * M3 1 0 - M4 1 0 * M3 1 1],
    ![M4 0 0 * M3 0 1 - M4 0 1 * M3 0 0, M4 0 0 * M3 1 1 - M4 0 1 * M3 1 0]]

private def qdet (M : Fin 2 → Fin 2 → R) : R := M 0 0 * M 1 1 - M 0 1 * M 1 0

/-- The quadratic form `det[A₁ v, A₂ v]`. -/
private lemma quad_id (n d : R) :
    (M3 0 0 * (M0 0 1 * n + M0 1 1 * d) - M3 1 0 * (M0 0 0 * n + M0 1 0 * d)) *
        (M4 0 1 * (M1 0 1 * n + M1 1 1 * d) - M4 1 1 * (M1 0 0 * n + M1 1 0 * d)) -
      (M3 0 1 * (M0 0 1 * n + M0 1 1 * d) - M3 1 1 * (M0 0 0 * n + M0 1 0 * d)) *
        (M4 0 0 * (M1 0 1 * n + M1 1 1 * d) - M4 1 0 * (M1 0 0 * n + M1 1 0 * d)) =
    qα M0 M1 M3 M4 * n ^ 2 + qβ M0 M1 M3 M4 * n * d + qγ M0 M1 M3 M4 * d ^ 2 := by
  unfold qα qβ qγ; ring

/-- `det M₀ · det M₁ · B° - C₀₀ · H` is a combination of `α, β, γ`. -/
private lemma D_id (i j : Fin 2) (hα : qα M0 M1 M3 M4 = 0) (hβ : qβ M0 M1 M3 M4 = 0)
    (hγ : qγ M0 M1 M3 M4 = 0) :
    qdet M0 * qdet M1 * qB M3 M4 i j = qC M0 M1 M3 M4 * qH M0 M1 i j := by
  fin_cases i <;> fin_cases j <;>
    simp only [qB, qH, qdet, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Fin.zero_eta, Fin.mk_one] <;> unfold qα qβ qγ qC at *
  · linear_combination (M0 1 0 * M1 1 1) * hα - (M0 0 0 * M1 1 1) * hβ + (M0 0 0 * M1 0 1) * hγ
  · linear_combination (M0 1 1 * M1 1 1) * hα - (M0 0 1 * M1 1 1) * hβ + (M0 0 1 * M1 0 1) * hγ
  · linear_combination -(M0 1 0 * M1 1 0) * hα + (M0 0 0 * M1 1 0) * hβ - (M0 0 0 * M1 0 0) * hγ
  · linear_combination -(M1 1 0 * M0 1 1) * hα + (M0 0 1 * M1 1 0) * hβ - (M1 0 0 * M0 0 1) * hγ

private lemma qH_det : qH M0 M1 0 0 * qH M0 M1 1 1 - qH M0 M1 0 1 * qH M0 M1 1 0 =
    qdet M0 * qdet M1 := by
  simp only [qH, qdet, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring

end Alg

/-- Perpendicular vectors in the plane. -/
private lemma perp2 {F : Type*} [Field F] {w1 w2 y1 y2 : F} (hw : w1 ≠ 0 ∨ w2 ≠ 0)
    (h : w1 * y1 + w2 * y2 = 0) : ∃ s, y1 = s * w2 ∧ y2 = -(s * w1) := by
  rcases hw with hw | hw
  · refine ⟨-y2 / w1, ?_, ?_⟩
    · have : y1 = -(w2 * y2) / w1 := by rw [eq_div_iff hw]; linear_combination h
      rw [this]; ring
    · field_simp
  · refine ⟨y1 / w2, ?_, ?_⟩
    · field_simp
    · have : y2 = -(w1 * y1) / w2 := by rw [eq_div_iff hw]; linear_combination h
      rw [this]; ring

/-! ## §2. Evaluations on the cubes -/

/-- Evaluation of a four-variable polynomial on the slots `f` of cube `c`. -/
private def evc (P : MvPolynomial (Fin 8) K) (c : Fin 8) (f : Fin 4 → Fin 8)
    (Q : MvPolynomial (Fin 4) K) : RatF (Fin 11) K :=
  aeval (cubeRestrict P c ∘ f) Q

/-- The matrix `M` at the `mid` slots of cube `c`. -/
private def evM (P : MvPolynomial (Fin 8) K) (aM bM cM dM : MvPolynomial (Fin 4) K) (c : Fin 8) :
    Fin 2 → Fin 2 → RatF (Fin 11) K :=
  fun i j ↦ evc P c (bilinMid face12LoMap face12HiMap) (matM aM bM cM dM i j)

private lemma evc_ne_zero [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (c : Fin 8) {f : Fin 4 → Fin 8} (hf : Injective f)
    {s : Fin 8} (hs : ∀ i, f i ≠ s) {Q : MvPolynomial (Fin 4) K} (hQ : Q ≠ 0) : evc P c f Q ≠ 0 := by
  intro h0
  have h1 : aeval (cubeRestrict P c) (rename f Q) = 0 := by rw [aeval_rename]; exact h0
  obtain ⟨g, hg⟩ := dvd_of_aeval_cubeRestrict_zero_any hirr hMA hvars hGA c h1
  have hR : rename f Q ≠ 0 := fun h ↦ hQ (rename_injective f hf (h.trans (map_zero _).symm))
  have hP0 : P ≠ 0 := hirr.ne_zero
  have hg0 : g ≠ 0 := fun h ↦ hR (by rw [hg, h, mul_zero])
  have hd := congrArg (degreeOf s) hg
  rw [degreeOf_mul_eq_add hP0 hg0] at hd
  have hP : P.degreeOf s ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp (hvars ▸ Finset.mem_univ _)
  have hR0 : (rename f Q).degreeOf s = 0 := by
    by_contra h
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (vars_rename f Q (mem_vars_iff_degreeOf_ne_zero.mpr h))
    exact hs i hi
  omega

/-- The cube relation `(φ_lo)ᵀ M φ_hi = 0` on cube `c`. -/
private lemma cube_rel [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hGA : GenericAgree (evalP P)) {N0 D0 K0 aM bM cM dM : MvPolynomial (Fin 4) K}
    (hB : BilinWit face12LoMap face12HiMap P N0 D0 K0 aM bM cM dM) (c : Fin 8) :
    evM P aM bM cM dM c 0 0 * evc P c face12LoMap N0 * evc P c face12HiMap N0 +
      evM P aM bM cM dM c 0 1 * evc P c face12LoMap N0 * evc P c face12HiMap D0 +
      evM P aM bM cM dM c 1 0 * evc P c face12LoMap D0 * evc P c face12HiMap N0 +
      evM P aM bM cM dM c 1 1 * evc P c face12LoMap D0 * evc P c face12HiMap D0 = 0 := by
  have h := congrArg (aeval (cubeRestrict P c)) hB.rep
  simp only [map_add, map_mul, aeval_rename, aeval_cubeRestrict_eq_zero hMA hGA c, mul_zero] at h
  simp only [evM, evc, matM, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  linear_combination -h

private lemma pd_aeval_zero {u : Fin 11} {g : Fin 4 → RatF (Fin 11) K}
    (hg : ∀ t, pderivFrac u (g t) = 0) (Q : MvPolynomial (Fin 4) K) :
    pderivFrac u (aeval g Q) = 0 := by
  rw [pderivFrac_aeval]
  exact Finset.sum_eq_zero fun t _ ↦ by rw [hg t, mul_zero]

private lemma pd_X {P : MvPolynomial (Fin 8) K} (u : Fin 11) {v : Fin 16} (w : Fin 11)
    (hv : solCoord P v = toRat (X w)) (hw : w ≠ u) : pderivFrac u (solCoord P v) = 0 := by
  rw [hv, pderivFrac_X, if_neg hw]

/-! ## §3. Abstract steps -/

section Abs

variable {F : Type*} [Field F] (M0 M1 M3 M4 : Fin 2 → Fin 2 → F)

/-- Steps 1–2: the four cube relations force the quadratic form to vanish. -/
private lemma chain_quad {n d y01 y02 y11 y12 z1 z2 : F}
    (hdet0 : qdet M0 ≠ 0) (hdet1 : qdet M1 ≠ 0) (hd : d ≠ 0) (hy02 : y02 ≠ 0) (hy12 : y12 ≠ 0)
    (hz2 : z2 ≠ 0)
    (R0 : M0 0 0 * n * y01 + M0 0 1 * n * y02 + M0 1 0 * d * y01 + M0 1 1 * d * y02 = 0)
    (R1 : M1 0 0 * n * y11 + M1 0 1 * n * y12 + M1 1 0 * d * y11 + M1 1 1 * d * y12 = 0)
    (R6 : M3 0 0 * y01 * z1 + M3 0 1 * y01 * z2 + M3 1 0 * y02 * z1 + M3 1 1 * y02 * z2 = 0)
    (R7 : M4 0 0 * y11 * z1 + M4 0 1 * y11 * z2 + M4 1 0 * y12 * z1 + M4 1 1 * y12 * z2 = 0) :
    qα M0 M1 M3 M4 * n ^ 2 + qβ M0 M1 M3 M4 * n * d + qγ M0 M1 M3 M4 * d ^ 2 = 0 := by
  have hw0 : M0 0 0 * n + M0 1 0 * d ≠ 0 ∨ M0 0 1 * n + M0 1 1 * d ≠ 0 := by
    by_contra hc
    push_neg at hc
    apply mul_ne_zero hdet0 hd
    simp only [qdet]
    linear_combination M0 0 0 * hc.2 - M0 0 1 * hc.1
  have hw1 : M1 0 0 * n + M1 1 0 * d ≠ 0 ∨ M1 0 1 * n + M1 1 1 * d ≠ 0 := by
    by_contra hc
    push_neg at hc
    apply mul_ne_zero hdet1 hd
    simp only [qdet]
    linear_combination M1 0 0 * hc.2 - M1 0 1 * hc.1
  obtain ⟨s0, hs0a, hs0b⟩ := perp2 (y1 := y01) (y2 := y02) hw0 (by linear_combination R0)
  obtain ⟨s1, hs1a, hs1b⟩ := perp2 (y1 := y11) (y2 := y12) hw1 (by linear_combination R1)
  have hs0 : s0 ≠ 0 := by rintro rfl; apply hy02; rw [hs0b]; ring
  have hs1 : s1 ≠ 0 := by rintro rfl; apply hy12; rw [hs1b]; ring
  have T1 : (M3 0 0 * (M0 0 1 * n + M0 1 1 * d) - M3 1 0 * (M0 0 0 * n + M0 1 0 * d)) * z1 +
      (M3 0 1 * (M0 0 1 * n + M0 1 1 * d) - M3 1 1 * (M0 0 0 * n + M0 1 0 * d)) * z2 = 0 := by
    have : s0 * ((M3 0 0 * (M0 0 1 * n + M0 1 1 * d) - M3 1 0 * (M0 0 0 * n + M0 1 0 * d)) * z1 +
      (M3 0 1 * (M0 0 1 * n + M0 1 1 * d) - M3 1 1 * (M0 0 0 * n + M0 1 0 * d)) * z2) = 0 := by
      rw [hs0a, hs0b] at R6; linear_combination R6
    exact (mul_eq_zero.mp this).resolve_left hs0
  have T2 : (M4 0 0 * (M1 0 1 * n + M1 1 1 * d) - M4 1 0 * (M1 0 0 * n + M1 1 0 * d)) * z1 +
      (M4 0 1 * (M1 0 1 * n + M1 1 1 * d) - M4 1 1 * (M1 0 0 * n + M1 1 0 * d)) * z2 = 0 := by
    have : s1 * ((M4 0 0 * (M1 0 1 * n + M1 1 1 * d) - M4 1 0 * (M1 0 0 * n + M1 1 0 * d)) * z1 +
      (M4 0 1 * (M1 0 1 * n + M1 1 1 * d) - M4 1 1 * (M1 0 0 * n + M1 1 0 * d)) * z2) = 0 := by
      rw [hs1a, hs1b] at R7; linear_combination R7
    exact (mul_eq_zero.mp this).resolve_left hs1
  rw [← quad_id]
  have : z2 * ((M3 0 0 * (M0 0 1 * n + M0 1 1 * d) - M3 1 0 * (M0 0 0 * n + M0 1 0 * d)) *
      (M4 0 1 * (M1 0 1 * n + M1 1 1 * d) - M4 1 1 * (M1 0 0 * n + M1 1 0 * d)) -
    (M3 0 1 * (M0 0 1 * n + M0 1 1 * d) - M3 1 1 * (M0 0 0 * n + M0 1 0 * d)) *
      (M4 0 0 * (M1 0 1 * n + M1 1 1 * d) - M4 1 0 * (M1 0 0 * n + M1 1 0 * d))) = 0 := by
    linear_combination -(M4 0 0 * (M1 0 1 * n + M1 1 1 * d) - M4 1 0 * (M1 0 0 * n + M1 1 0 * d)) * T1 +
      (M3 0 0 * (M0 0 1 * n + M0 1 1 * d) - M3 1 0 * (M0 0 0 * n + M0 1 0 * d)) * T2
  exact (mul_eq_zero.mp this).resolve_left hz2

/-- Step 4: `B° ∥ H`. -/
private lemma final_ratio (hdet0 : qdet M0 ≠ 0) (hdet1 : qdet M1 ≠ 0)
    (hα : qα M0 M1 M3 M4 = 0) (hβ : qβ M0 M1 M3 M4 = 0) (hγ : qγ M0 M1 M3 M4 = 0) (i j k l : Fin 2) :
    qB M3 M4 i j * qH M0 M1 k l = qB M3 M4 k l * qH M0 M1 i j := by
  apply mul_left_cancel₀ (mul_ne_zero hdet0 hdet1)
  linear_combination (qH M0 M1 k l) * D_id M0 M1 M3 M4 i j hα hβ hγ -
    (qH M0 M1 i j) * D_id M0 M1 M3 M4 k l hα hβ hγ

private lemma qH_ne (hdet0 : qdet M0 ≠ 0) (hdet1 : qdet M1 ≠ 0) : ∃ a b, qH M0 M1 a b ≠ 0 := by
  by_contra hc
  push_neg at hc
  apply mul_ne_zero hdet0 hdet1
  rw [← qH_det, hc 0 0, hc 0 1]; ring

end Abs

section Der

variable {u : Fin 11} (M0 M1 M3 M4 : Fin 2 → Fin 2 → RatF (Fin 11) K)

private lemma pd_q (h0 : ∀ i j, pderivFrac u (M0 i j) = 0) (h1 : ∀ i j, pderivFrac u (M1 i j) = 0)
    (h3 : ∀ i j, pderivFrac u (M3 i j) = 0) (h4 : ∀ i j, pderivFrac u (M4 i j) = 0) :
    pderivFrac u (qα M0 M1 M3 M4) = 0 ∧ pderivFrac u (qβ M0 M1 M3 M4) = 0 ∧
      pderivFrac u (qγ M0 M1 M3 M4) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [qα, pderivFrac_add, pderivFrac_sub, pderivFrac_mul, h0, h1, h3, h4]; ring
  · simp only [qβ, pderivFrac_add, pderivFrac_sub, pderivFrac_mul, h0, h1, h3, h4]; ring
  · simp only [qγ, pderivFrac_add, pderivFrac_sub, pderivFrac_mul, h0, h1, h3, h4]; ring

private lemma pd_qH (h0 : ∀ i j, pderivFrac u (M0 i j) = 0) (h1 : ∀ i j, pderivFrac u (M1 i j) = 0)
    (i j : Fin 2) : pderivFrac u (qH M0 M1 i j) = 0 := by
  fin_cases i <;> fin_cases j <;>
    simp only [qH, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.zero_eta,
      Fin.mk_one, pderivFrac_add, pderivFrac_sub, pderivFrac_mul, pderivFrac_neg, h0, h1] <;>
    ring

/-- Step 3: a quadratic relation with coefficients free of `x_u`, in `r = n / d` which moves with
`x_u`, has zero coefficients. -/
private lemma coeffs_zero [CharZero K] {α β γ n d : RatF (Fin 11) K}
    (hpα : pderivFrac u α = 0) (hpβ : pderivFrac u β = 0) (hpγ : pderivFrac u γ = 0)
    (hd : d ≠ 0) (hr : pderivFrac u (n / d) ≠ 0) (hQ : α * n ^ 2 + β * n * d + γ * d ^ 2 = 0) :
    α = 0 ∧ β = 0 ∧ γ = 0 := by
  set r := n / d
  have hQr : α * r ^ 2 + β * r + γ = 0 := by
    simp only [r]; field_simp; linear_combination hQ
  have hd1 : (2 * α * r + β) * pderivFrac u r = 0 := by
    have := congrArg (pderivFrac u) hQr
    simp only [pderivFrac_add, pderivFrac_mul, pow_two, hpα, hpβ, hpγ, pderivFrac_zero] at this
    linear_combination this
  have hlin : 2 * α * r + β = 0 := (mul_eq_zero.mp hd1).resolve_right hr
  have h2 : pderivFrac u (2 : RatF (Fin 11) K) = 0 := by
    rw [show (2 : RatF (Fin 11) K) = algebraMap K (RatF (Fin 11) K) 2 from (map_ofNat _ 2).symm,
      pderivFrac_C]
  have hd2 : (2 * α) * pderivFrac u r = 0 := by
    have := congrArg (pderivFrac u) hlin
    simp only [pderivFrac_add, pderivFrac_mul, hpα, hpβ, pderivFrac_zero, h2] at this
    linear_combination this
  have hα : α = 0 := by
    have := (mul_eq_zero.mp hd2).resolve_right hr
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  have hβ : β = 0 := by rw [hα] at hlin; simpa using hlin
  have hγ : γ = 0 := by rw [hα, hβ] at hQr; simpa using hQr
  exact ⟨hα, hβ, hγ⟩

end Der

/-! ## §4. The concrete cubes (orbit 1) -/

section Concrete

variable (P : MvPolynomial (Fin 8) K) (aM bM cM dM : MvPolynomial (Fin 4) K)

private lemma s01 : cubeRestrict P 1 ∘ face12LoMap = cubeRestrict P 0 ∘ face12LoMap := by
  funext i
  show solCoord P (cubeVertex 1 (face12LoMap i)) = solCoord P (cubeVertex 0 (face12LoMap i))
  congr 1; revert i; decide
private lemma s06 : cubeRestrict P 6 ∘ face12LoMap = cubeRestrict P 0 ∘ face12HiMap := by
  funext i
  show solCoord P (cubeVertex 6 (face12LoMap i)) = solCoord P (cubeVertex 0 (face12HiMap i))
  congr 1; revert i; decide
private lemma s17 : cubeRestrict P 7 ∘ face12LoMap = cubeRestrict P 1 ∘ face12HiMap := by
  funext i
  show solCoord P (cubeVertex 7 (face12LoMap i)) = solCoord P (cubeVertex 1 (face12HiMap i))
  congr 1; revert i; decide
private lemma s76 : cubeRestrict P 6 ∘ face12HiMap = cubeRestrict P 7 ∘ face12HiMap := by
  funext i
  show solCoord P (cubeVertex 6 (face12HiMap i)) = solCoord P (cubeVertex 7 (face12HiMap i))
  congr 1; revert i; decide
private lemma spq : o1Pt P ∘ cocWq = cubeRestrict P 6 ∘ bilinMid face12LoMap face12HiMap := by
  funext i
  show solCoord P (cubeVertex 2 ((o1Emb ∘ cocWq) i)) = solCoord P (cubeVertex 6 (bilinMid face12LoMap face12HiMap i))
  congr 1; revert i; decide
private lemma spp : o1Pt P ∘ cocWp = cubeRestrict P 7 ∘ bilinMid face12LoMap face12HiMap := by
  funext i
  show solCoord P (cubeVertex 2 ((o1Emb ∘ cocWp) i)) = solCoord P (cubeVertex 7 (bilinMid face12LoMap face12HiMap i))
  congr 1; revert i; decide

private lemma hent0 (u : Fin 11) (h0 : u ≠ 0) (h1 : u ≠ 1) (h3 : u ≠ 3) (h6 : u ≠ 6) (i j : Fin 2) :
    pderivFrac u (evM P aM bM cM dM 0 i j) = 0 := by
  apply pd_aeval_zero; intro t; fin_cases t
  · exact pd_X (P := P) (v := 0) u 0 rfl (Ne.symm h0)
  · exact pd_X (P := P) (v := 1) u 1 rfl (Ne.symm h1)
  · exact pd_X (P := P) (v := 3) u 3 rfl (Ne.symm h3)
  · exact pd_X (P := P) (v := 6) u 6 rfl (Ne.symm h6)

private lemma hent1 (u : Fin 11) (h0 : u ≠ 0) (h1 : u ≠ 1) (h4 : u ≠ 4) (h7 : u ≠ 7) (i j : Fin 2) :
    pderivFrac u (evM P aM bM cM dM 1 i j) = 0 := by
  apply pd_aeval_zero; intro t; fin_cases t
  · exact pd_X (P := P) (v := 0) u 0 rfl (Ne.symm h0)
  · exact pd_X (P := P) (v := 1) u 1 rfl (Ne.symm h1)
  · exact pd_X (P := P) (v := 4) u 4 rfl (Ne.symm h4)
  · exact pd_X (P := P) (v := 7) u 7 rfl (Ne.symm h7)

private lemma hent6 (hreg : regPoly (evalP P) ≠ 0) (i j : Fin 2) :
    pderivFrac 5 (evM P aM bM cM dM 6 i j) = 0 := by
  have h13 : pderivFrac 5 (solCoord P ⟨11 + (2 : Fin 4).val, by omega⟩) = 0 :=
    pderivFrac_solCoord_lower_eq_zero hreg 5 2 (by decide)
  apply pd_aeval_zero; intro t; fin_cases t
  · exact pd_X (P := P) (v := 3) 5 3 rfl (by decide)
  · exact pd_X (P := P) (v := 6) 5 6 rfl (by decide)
  · exact pd_X (P := P) (v := 10) 5 10 rfl (by decide)
  · exact h13

private lemma hent7 (hreg : regPoly (evalP P) ≠ 0) (i j : Fin 2) :
    pderivFrac 5 (evM P aM bM cM dM 7 i j) = 0 := by
  have h13 : pderivFrac 5 (solCoord P ⟨11 + (2 : Fin 4).val, by omega⟩) = 0 :=
    pderivFrac_solCoord_lower_eq_zero hreg 5 2 (by decide)
  apply pd_aeval_zero; intro t; fin_cases t
  · exact pd_X (P := P) (v := 4) 5 4 rfl (by decide)
  · exact pd_X (P := P) (v := 7) 5 7 rfl (by decide)
  · exact pd_X (P := P) (v := 10) 5 10 rfl (by decide)
  · exact h13

private lemma hlo0 (Q : MvPolynomial (Fin 4) K) :
    pderivFrac 5 (aeval (cubeRestrict P 0 ∘ face12LoMap) Q) =
      aeval (cubeRestrict P 0 ∘ face12LoMap) (pderiv 3 Q) := by
  rw [pderivFrac_aeval, Fin.sum_univ_four]
  have e0 : pderivFrac 5 ((cubeRestrict P 0 ∘ face12LoMap) 0) = 0 :=
    pd_X (P := P) (v := 0) 5 0 rfl (by decide)
  have e1 : pderivFrac 5 ((cubeRestrict P 0 ∘ face12LoMap) 1) = 0 :=
    pd_X (P := P) (v := 1) 5 1 rfl (by decide)
  have e2 : pderivFrac 5 ((cubeRestrict P 0 ∘ face12LoMap) 2) = 0 :=
    pd_X (P := P) (v := 2) 5 2 rfl (by decide)
  have e3 : pderivFrac 5 ((cubeRestrict P 0 ∘ face12LoMap) 3) = 1 := by
    show pderivFrac 5 (toRat (X 5)) = 1; rw [pderivFrac_X, if_pos rfl]
  rw [e0, e1, e2, e3]; ring

private lemma hBe (i j : Fin 2) :
    aeval (o1Pt P) (cocB aM bM cM dM i j) =
      qB (evM P aM bM cM dM 6) (evM P aM bM cM dM 7) i j := by
  fin_cases i <;> fin_cases j <;>
    simp only [cocB, qB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Fin.zero_eta, Fin.mk_one, map_sub, map_mul, aeval_rename, spq, spp, evM, evc, matM]

end Concrete

/-! ## §5. Lemma 6.3 for orbit 1 -/

/-- **Lemma 6.3, orbit 1** (kernel-checked). -/
theorem e2Orbit1Lemma63 [IsAlgClosed K] [CharZero K] : E2Orbit1Lemma63 K := by
  intro P N0 D0 K0 aM bM cM dM hirr hMA hvars hGA hB
  have : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  have hlo : Injective face12LoMap := by decide
  have hhi : Injective face12HiMap := by decide
  have hmid : Injective (bilinMid face12LoMap face12HiMap) := by decide
  have hmidS : ∀ i, bilinMid face12LoMap face12HiMap i ≠ 2 := by decide
  have hloS : ∀ i, face12LoMap i ≠ 3 := by decide
  have hhiS : ∀ i, face12HiMap i ≠ 0 := by decide
  have R0 := cube_rel hMA hGA hB 0
  have R1 := cube_rel hMA hGA hB 1
  have R6 := cube_rel hMA hGA hB 6
  have R7 := cube_rel hMA hGA hB 7
  simp only [evc, s01] at R1
  simp only [evc, s06, s76] at R6
  simp only [evc, s17] at R7
  simp only [evc] at R0
  have hdetc : ∀ c : Fin 8, qdet (evM P aM bM cM dM c) ≠ 0 := by
    intro c
    have := evc_ne_zero hirr hMA hvars hGA c hmid hmidS hB.hdet
    simpa [qdet, evM, evc, matM, map_sub, map_mul] using this
  have hD0 : D0 ≠ 0 := fun h ↦ hB.hW2 (by rw [h]; simp)
  have hd := evc_ne_zero hirr hMA hvars hGA 0 hlo hloS hD0
  have hy02 := evc_ne_zero hirr hMA hvars hGA 0 hhi hhiS hD0
  have hy12 := evc_ne_zero hirr hMA hvars hGA 1 hhi hhiS hD0
  have hz2 := evc_ne_zero hirr hMA hvars hGA 7 hhi hhiS hD0
  simp only [evc] at hd hy02 hy12 hz2
  have hQ := chain_quad _ _ _ _ (hdetc 0) (hdetc 1) hd hy02 hy12 hz2 R0 R1 R6 R7
  obtain ⟨hpα, hpβ, hpγ⟩ := pd_q (u := 5) _ _ _ _
    (hent0 P aM bM cM dM 5 (by decide) (by decide) (by decide) (by decide))
    (hent1 P aM bM cM dM 5 (by decide) (by decide) (by decide) (by decide))
    (hent6 P aM bM cM dM hreg) (hent7 P aM bM cM dM hreg)
  have hW3 := evc_ne_zero hirr hMA hvars hGA 0 hlo hloS hB.hW3
  have hr : pderivFrac 5 (aeval (cubeRestrict P 0 ∘ face12LoMap) N0 /
      aeval (cubeRestrict P 0 ∘ face12LoMap) D0) ≠ 0 := by
    rw [pderivFrac_div, hlo0, hlo0]
    refine div_ne_zero ?_ (pow_ne_zero 2 hd)
    simpa [evc, e2W3, map_sub, map_mul] using hW3
  obtain ⟨hα, hβ, hγ⟩ := coeffs_zero hpα hpβ hpγ hd hr hQ
  refine ⟨qH (evM P aM bM cM dM 0) (evM P aM bM cM dM 1),
    pd_qH _ _ (hent0 P aM bM cM dM 10 (by decide) (by decide) (by decide) (by decide))
      (hent1 P aM bM cM dM 10 (by decide) (by decide) (by decide) (by decide)),
    qH_ne _ _ (hdetc 0) (hdetc 1), fun i j k l ↦ ?_⟩
  rw [hBe, hBe]
  exact final_ratio _ _ _ _ (hdetc 0) (hdetc 1) hα hβ hγ i j k l

/-- **Orbit 1 cocycle part** (kernel-checked): face rank `≤ 2` across `{0,1,2,4} | {3,5,6,7}`, or
the pairs `(2,4)`, `(6,7)` carry a common pure pair slope. -/
theorem e2Orbit1Cocycle [IsAlgClosed K] [CharZero K] : E2Orbit1Cocycle K :=
  e2Orbit1Cocycle_of_dichotomy (e2Orbit1Dichotomy_of_wronsk (e2Orbit1Wronsk_of_lemma63 e2Orbit1Lemma63))

end

end IntegrableSystems.CubeType.O2DirectPhase3
