/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.EscapeE2Cocycle1

/-!
# O2 Direct-Proof Phase 3 — orbit 2: the cocycle Lemma 6.3 (lane P7)

`docs/conjectures/o2-direct-phase3.md` §6.3 (orbit 2) and §6.5, matrix-free, exactly as for orbit 1
(`EscapeE2Lemma63O1`).  Partition `lo = (0,2,1,4)`, `hi = (3,6,5,7)`, `mid = (0,2,3,6)`.  With
`v = (N₀, D₀)(x, x₂, x₁, x₁₂)`, `M₀ = M(f; f₃)`, `M₁ = M(f; f₄)`, `M₃ = M(f₃; f₃₄)`, `M₄ = M(f₄; f₃₄)`
(`f = (x, x₂)`, `f₃ = (x₃, x₂₃)`, `f₄ = (x₄, x₂₄)`, `f₃₄ = (x₃₄, x₂₃₄)`; cubes `123, 124, T₃(124), T₄(123)`),
the four cube relations give `det[A₁ v, A₂ v] = 0` with coefficients free of `x₁₂`, hence
`B°(f₃, f₄; f₃₄) ∥ H = J M₁ᵀ adj(M₀ᵀ) J⁻¹` (`o2Lemma63`).

The generic point of the six-variable setting is now `(x₃, x₂₃, x₄, x₂₄, x₃₄, x₂₃₄)`, the slots
`(2, 4, 3, 5, 6, 7)` of cube `234` (`o2Pt`).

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
def o2qH : Fin 2 → Fin 2 → R :=
  ![![M0 0 0 * M1 1 1 - M1 0 1 * M0 1 0, M0 0 1 * M1 1 1 - M1 0 1 * M0 1 1],
    ![-(M0 0 0 * M1 1 0) + M1 0 0 * M0 1 0, M1 0 0 * M0 1 1 - M0 0 1 * M1 1 0]]

/-- `B° = adj(M₄)ᵀ M₃ᵀ`. -/
def o2qB : Fin 2 → Fin 2 → R :=
  ![![M4 1 1 * M3 0 0 - M4 1 0 * M3 0 1, M4 1 1 * M3 1 0 - M4 1 0 * M3 1 1],
    ![M4 0 0 * M3 0 1 - M4 0 1 * M3 0 0, M4 0 0 * M3 1 1 - M4 0 1 * M3 1 0]]

def o2qdet (M : Fin 2 → Fin 2 → R) : R := M 0 0 * M 1 1 - M 0 1 * M 1 0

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
    o2qdet M0 * o2qdet M1 * o2qB M3 M4 i j = qC M0 M1 M3 M4 * o2qH M0 M1 i j := by
  fin_cases i <;> fin_cases j <;>
    simp only [o2qB, o2qH, o2qdet, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Fin.zero_eta, Fin.mk_one] <;> unfold qα qβ qγ qC at *
  · linear_combination (M0 1 0 * M1 1 1) * hα - (M0 0 0 * M1 1 1) * hβ + (M0 0 0 * M1 0 1) * hγ
  · linear_combination (M0 1 1 * M1 1 1) * hα - (M0 0 1 * M1 1 1) * hβ + (M0 0 1 * M1 0 1) * hγ
  · linear_combination -(M0 1 0 * M1 1 0) * hα + (M0 0 0 * M1 1 0) * hβ - (M0 0 0 * M1 0 0) * hγ
  · linear_combination -(M1 1 0 * M0 1 1) * hα + (M0 0 1 * M1 1 0) * hβ - (M1 0 0 * M0 0 1) * hγ

private lemma qH_det : o2qH M0 M1 0 0 * o2qH M0 M1 1 1 - o2qH M0 M1 0 1 * o2qH M0 M1 1 0 =
    o2qdet M0 * o2qdet M1 := by
  simp only [o2qH, o2qdet, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring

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
def o2evc (P : MvPolynomial (Fin 8) K) (c : Fin 8) (f : Fin 4 → Fin 8)
    (Q : MvPolynomial (Fin 4) K) : RatF (Fin 11) K :=
  aeval (cubeRestrict P c ∘ f) Q

/-- The matrix `M` at the `mid` slots of cube `c`. -/
def o2evM (P : MvPolynomial (Fin 8) K) (aM bM cM dM : MvPolynomial (Fin 4) K) (c : Fin 8) :
    Fin 2 → Fin 2 → RatF (Fin 11) K :=
  fun i j ↦ o2evc P c (bilinMid e2Lo2 e2Hi2) (matM aM bM cM dM i j)

theorem o2evc_ne_zero [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (c : Fin 8) {f : Fin 4 → Fin 8} (hf : Injective f)
    {s : Fin 8} (hs : ∀ i, f i ≠ s) {Q : MvPolynomial (Fin 4) K} (hQ : Q ≠ 0) : o2evc P c f Q ≠ 0 := by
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
theorem o2cube_rel [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hGA : GenericAgree (evalP P)) {N0 D0 K0 aM bM cM dM : MvPolynomial (Fin 4) K}
    (hB : BilinWit e2Lo2 e2Hi2 P N0 D0 K0 aM bM cM dM) (c : Fin 8) :
    o2evM P aM bM cM dM c 0 0 * o2evc P c e2Lo2 N0 * o2evc P c e2Hi2 N0 +
      o2evM P aM bM cM dM c 0 1 * o2evc P c e2Lo2 N0 * o2evc P c e2Hi2 D0 +
      o2evM P aM bM cM dM c 1 0 * o2evc P c e2Lo2 D0 * o2evc P c e2Hi2 N0 +
      o2evM P aM bM cM dM c 1 1 * o2evc P c e2Lo2 D0 * o2evc P c e2Hi2 D0 = 0 := by
  have h := congrArg (aeval (cubeRestrict P c)) hB.rep
  simp only [map_add, map_mul, aeval_rename, aeval_cubeRestrict_eq_zero hMA hGA c, mul_zero] at h
  simp only [o2evM, o2evc, matM, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  linear_combination -h

theorem o2pd_aeval_zero {u : Fin 11} {g : Fin 4 → RatF (Fin 11) K}
    (hg : ∀ t, pderivFrac u (g t) = 0) (Q : MvPolynomial (Fin 4) K) :
    pderivFrac u (aeval g Q) = 0 := by
  rw [pderivFrac_aeval]
  exact Finset.sum_eq_zero fun t _ ↦ by rw [hg t, mul_zero]

theorem o2pd_X {P : MvPolynomial (Fin 8) K} (u : Fin 11) {v : Fin 16} (w : Fin 11)
    (hv : solCoord P v = toRat (X w)) (hw : w ≠ u) : pderivFrac u (solCoord P v) = 0 := by
  rw [hv, pderivFrac_X, if_neg hw]

/-! ## §3. Abstract steps -/

section Abs

variable {F : Type*} [Field F] (M0 M1 M3 M4 : Fin 2 → Fin 2 → F)

/-- Steps 1–2: the four cube relations force the quadratic form to vanish. -/
private lemma chain_quad {n d y01 y02 y11 y12 z1 z2 : F}
    (hdet0 : o2qdet M0 ≠ 0) (hdet1 : o2qdet M1 ≠ 0) (hd : d ≠ 0) (hy02 : y02 ≠ 0) (hy12 : y12 ≠ 0)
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
    simp only [o2qdet]
    linear_combination M0 0 0 * hc.2 - M0 0 1 * hc.1
  have hw1 : M1 0 0 * n + M1 1 0 * d ≠ 0 ∨ M1 0 1 * n + M1 1 1 * d ≠ 0 := by
    by_contra hc
    push_neg at hc
    apply mul_ne_zero hdet1 hd
    simp only [o2qdet]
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
private lemma final_ratio (hdet0 : o2qdet M0 ≠ 0) (hdet1 : o2qdet M1 ≠ 0)
    (hα : qα M0 M1 M3 M4 = 0) (hβ : qβ M0 M1 M3 M4 = 0) (hγ : qγ M0 M1 M3 M4 = 0) (i j k l : Fin 2) :
    o2qB M3 M4 i j * o2qH M0 M1 k l = o2qB M3 M4 k l * o2qH M0 M1 i j := by
  apply mul_left_cancel₀ (mul_ne_zero hdet0 hdet1)
  linear_combination (o2qH M0 M1 k l) * D_id M0 M1 M3 M4 i j hα hβ hγ -
    (o2qH M0 M1 i j) * D_id M0 M1 M3 M4 k l hα hβ hγ

private lemma qH_ne (hdet0 : o2qdet M0 ≠ 0) (hdet1 : o2qdet M1 ≠ 0) : ∃ a b, o2qH M0 M1 a b ≠ 0 := by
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
    (i j : Fin 2) : pderivFrac u (o2qH M0 M1 i j) = 0 := by
  fin_cases i <;> fin_cases j <;>
    simp only [o2qH, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.zero_eta,
      Fin.mk_one, pderivFrac_add, pderivFrac_sub, pderivFrac_mul, pderivFrac_neg, h0, h1] <;>
    ring

/-- Step 3: a quadratic relation with coefficients free of `x_u`, in `r = n / d` which moves with
`x_u`, has zero coefficients. -/
theorem o2coeffs_zero [CharZero K] {α β γ n d : RatF (Fin 11) K}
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

/-! ## §4. The concrete cubes (orbit 2) -/

/-- The orbit-2 generic point `(q; p; u, v) = (x₃, x₂₃; x₄, x₂₄; x₃₄, x₂₃₄)`: slots
`(2, 4, 3, 5, 6, 7)` of cube `234` (cube index `3`). -/
def o2Pt (P : MvPolynomial (Fin 8) K) : Fin 6 → RatF (Fin 11) K :=
  fun i ↦ cubeRestrict P 3 (o1Emb i)

section Concrete

variable (P : MvPolynomial (Fin 8) K) (aM bM cM dM : MvPolynomial (Fin 4) K)

private lemma s01 : cubeRestrict P 1 ∘ e2Lo2 = cubeRestrict P 0 ∘ e2Lo2 := by
  funext i
  show solCoord P (cubeVertex 1 (e2Lo2 i)) = solCoord P (cubeVertex 0 (e2Lo2 i))
  congr 1; revert i; decide
private lemma s06 : cubeRestrict P 6 ∘ e2Lo2 = cubeRestrict P 0 ∘ e2Hi2 := by
  funext i
  show solCoord P (cubeVertex 6 (e2Lo2 i)) = solCoord P (cubeVertex 0 (e2Hi2 i))
  congr 1; revert i; decide
private lemma s17 : cubeRestrict P 7 ∘ e2Lo2 = cubeRestrict P 1 ∘ e2Hi2 := by
  funext i
  show solCoord P (cubeVertex 7 (e2Lo2 i)) = solCoord P (cubeVertex 1 (e2Hi2 i))
  congr 1; revert i; decide
private lemma s76 : cubeRestrict P 6 ∘ e2Hi2 = cubeRestrict P 7 ∘ e2Hi2 := by
  funext i
  show solCoord P (cubeVertex 6 (e2Hi2 i)) = solCoord P (cubeVertex 7 (e2Hi2 i))
  congr 1; revert i; decide
private lemma spq : o2Pt P ∘ cocWq = cubeRestrict P 6 ∘ bilinMid e2Lo2 e2Hi2 := by
  funext i
  show solCoord P (cubeVertex 3 ((o1Emb ∘ cocWq) i)) = solCoord P (cubeVertex 6 (bilinMid e2Lo2 e2Hi2 i))
  congr 1; revert i; decide
private lemma spp : o2Pt P ∘ cocWp = cubeRestrict P 7 ∘ bilinMid e2Lo2 e2Hi2 := by
  funext i
  show solCoord P (cubeVertex 3 ((o1Emb ∘ cocWp) i)) = solCoord P (cubeVertex 7 (bilinMid e2Lo2 e2Hi2 i))
  congr 1; revert i; decide

/-- Cube `123` `mid` = coordinates `(0, 2, 3, 8)`. -/
theorem o2_hent0 (u : Fin 11) (h0 : u ≠ 0) (h2 : u ≠ 2) (h3 : u ≠ 3) (h8 : u ≠ 8) (i j : Fin 2) :
    pderivFrac u (o2evM P aM bM cM dM 0 i j) = 0 := by
  apply o2pd_aeval_zero; intro t; fin_cases t
  · exact o2pd_X (P := P) (v := 0) u 0 rfl (Ne.symm h0)
  · exact o2pd_X (P := P) (v := 2) u 2 rfl (Ne.symm h2)
  · exact o2pd_X (P := P) (v := 3) u 3 rfl (Ne.symm h3)
  · exact o2pd_X (P := P) (v := 8) u 8 rfl (Ne.symm h8)

/-- Cube `124` `mid` = coordinates `(0, 2, 4, 9)`. -/
theorem o2_hent1 (u : Fin 11) (h0 : u ≠ 0) (h2 : u ≠ 2) (h4 : u ≠ 4) (h9 : u ≠ 9) (i j : Fin 2) :
    pderivFrac u (o2evM P aM bM cM dM 1 i j) = 0 := by
  apply o2pd_aeval_zero; intro t; fin_cases t
  · exact o2pd_X (P := P) (v := 0) u 0 rfl (Ne.symm h0)
  · exact o2pd_X (P := P) (v := 2) u 2 rfl (Ne.symm h2)
  · exact o2pd_X (P := P) (v := 4) u 4 rfl (Ne.symm h4)
  · exact o2pd_X (P := P) (v := 9) u 9 rfl (Ne.symm h9)

private lemma hent6 (hreg : regPoly (evalP P) ≠ 0) (i j : Fin 2) :
    pderivFrac 5 (o2evM P aM bM cM dM 6 i j) = 0 := by
  have h14 : pderivFrac 5 (solCoord P ⟨11 + (3 : Fin 4).val, by omega⟩) = 0 :=
    pderivFrac_solCoord_lower_eq_zero hreg 5 3 (by decide)
  apply o2pd_aeval_zero; intro t; fin_cases t
  · exact o2pd_X (P := P) (v := 3) 5 3 rfl (by decide)
  · exact o2pd_X (P := P) (v := 8) 5 8 rfl (by decide)
  · exact o2pd_X (P := P) (v := 10) 5 10 rfl (by decide)
  · exact h14

private lemma hent7 (hreg : regPoly (evalP P) ≠ 0) (i j : Fin 2) :
    pderivFrac 5 (o2evM P aM bM cM dM 7 i j) = 0 := by
  have h14 : pderivFrac 5 (solCoord P ⟨11 + (3 : Fin 4).val, by omega⟩) = 0 :=
    pderivFrac_solCoord_lower_eq_zero hreg 5 3 (by decide)
  apply o2pd_aeval_zero; intro t; fin_cases t
  · exact o2pd_X (P := P) (v := 4) 5 4 rfl (by decide)
  · exact o2pd_X (P := P) (v := 9) 5 9 rfl (by decide)
  · exact o2pd_X (P := P) (v := 10) 5 10 rfl (by decide)
  · exact h14

private lemma hlo0 (Q : MvPolynomial (Fin 4) K) :
    pderivFrac 5 (aeval (cubeRestrict P 0 ∘ e2Lo2) Q) =
      aeval (cubeRestrict P 0 ∘ e2Lo2) (pderiv 3 Q) := by
  rw [pderivFrac_aeval, Fin.sum_univ_four]
  have e0 : pderivFrac 5 ((cubeRestrict P 0 ∘ e2Lo2) 0) = 0 :=
    o2pd_X (P := P) (v := 0) 5 0 rfl (by decide)
  have e1 : pderivFrac 5 ((cubeRestrict P 0 ∘ e2Lo2) 1) = 0 :=
    o2pd_X (P := P) (v := 2) 5 2 rfl (by decide)
  have e2 : pderivFrac 5 ((cubeRestrict P 0 ∘ e2Lo2) 2) = 0 :=
    o2pd_X (P := P) (v := 1) 5 1 rfl (by decide)
  have e3 : pderivFrac 5 ((cubeRestrict P 0 ∘ e2Lo2) 3) = 1 := by
    show pderivFrac 5 (toRat (X 5)) = 1; rw [pderivFrac_X, if_pos rfl]
  rw [e0, e1, e2, e3]; ring

/-- `B°` at the generic point is `adj(M₄)ᵀ M₃ᵀ` for the `mid` matrices of `T₃(124)`, `T₄(123)`. -/
theorem o2_hBe (i j : Fin 2) :
    aeval (o2Pt P) (cocB aM bM cM dM i j) =
      o2qB (o2evM P aM bM cM dM 6) (o2evM P aM bM cM dM 7) i j := by
  fin_cases i <;> fin_cases j <;>
    simp only [cocB, o2qB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Fin.zero_eta, Fin.mk_one, map_sub, map_mul, aeval_rename, spq, spp, o2evM, o2evc, matM]

end Concrete

/-! ## §5. Lemma 6.3 for orbit 2 -/

/-- The `mid` determinant is nonzero on every cube. -/
theorem o2_det_ne [Infinite K] {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P))
    {N0 D0 K0 aM bM cM dM : MvPolynomial (Fin 4) K}
    (hB : BilinWit e2Lo2 e2Hi2 P N0 D0 K0 aM bM cM dM) (c : Fin 8) :
    o2qdet (o2evM P aM bM cM dM c) ≠ 0 := by
  have hmid : Injective (bilinMid e2Lo2 e2Hi2) := by decide
  have hmidS : ∀ i, bilinMid e2Lo2 e2Hi2 i ≠ 1 := by decide
  have := o2evc_ne_zero hirr hMA hvars hGA c hmid hmidS hB.hdet
  simpa [o2qdet, o2evM, o2evc, matM, map_sub, map_mul] using this

/-- **Lemma 6.3, orbit 2** (kernel-checked): `B°(f₃, f₄; f₃₄) ∥ H = J M₁ᵀ adj(M₀ᵀ) J⁻¹`. -/
theorem o2Lemma63 [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) {N0 D0 K0 aM bM cM dM : MvPolynomial (Fin 4) K}
    (hB : BilinWit e2Lo2 e2Hi2 P N0 D0 K0 aM bM cM dM) (i j k l : Fin 2) :
    aeval (o2Pt P) (cocB aM bM cM dM i j) *
        o2qH (o2evM P aM bM cM dM 0) (o2evM P aM bM cM dM 1) k l =
      aeval (o2Pt P) (cocB aM bM cM dM k l) *
        o2qH (o2evM P aM bM cM dM 0) (o2evM P aM bM cM dM 1) i j := by
  have : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  have hlo : Injective e2Lo2 := by decide
  have hhi : Injective e2Hi2 := by decide
  have hloS : ∀ i, e2Lo2 i ≠ 3 := by decide
  have hhiS : ∀ i, e2Hi2 i ≠ 0 := by decide
  have R0 := o2cube_rel hMA hGA hB 0
  have R1 := o2cube_rel hMA hGA hB 1
  have R6 := o2cube_rel hMA hGA hB 6
  have R7 := o2cube_rel hMA hGA hB 7
  simp only [o2evc, s01] at R1
  simp only [o2evc, s06, s76] at R6
  simp only [o2evc, s17] at R7
  simp only [o2evc] at R0
  have hdetc := o2_det_ne hirr hMA hvars hGA hB
  have hD0 : D0 ≠ 0 := fun h ↦ hB.hW2 (by rw [h]; simp)
  have hd := o2evc_ne_zero hirr hMA hvars hGA 0 hlo hloS hD0
  have hy02 := o2evc_ne_zero hirr hMA hvars hGA 0 hhi hhiS hD0
  have hy12 := o2evc_ne_zero hirr hMA hvars hGA 1 hhi hhiS hD0
  have hz2 := o2evc_ne_zero hirr hMA hvars hGA 7 hhi hhiS hD0
  simp only [o2evc] at hd hy02 hy12 hz2
  have hQ := chain_quad _ _ _ _ (hdetc 0) (hdetc 1) hd hy02 hy12 hz2 R0 R1 R6 R7
  obtain ⟨hpα, hpβ, hpγ⟩ := pd_q (u := 5) _ _ _ _
    (o2_hent0 P aM bM cM dM 5 (by decide) (by decide) (by decide) (by decide))
    (o2_hent1 P aM bM cM dM 5 (by decide) (by decide) (by decide) (by decide))
    (hent6 P aM bM cM dM hreg) (hent7 P aM bM cM dM hreg)
  have hW3 := o2evc_ne_zero hirr hMA hvars hGA 0 hlo hloS hB.hW3
  have hr : pderivFrac 5 (aeval (cubeRestrict P 0 ∘ e2Lo2) N0 /
      aeval (cubeRestrict P 0 ∘ e2Lo2) D0) ≠ 0 := by
    rw [pderivFrac_div, hlo0, hlo0]
    refine div_ne_zero ?_ (pow_ne_zero 2 hd)
    simpa [o2evc, e2W3, map_sub, map_mul] using hW3
  obtain ⟨hα, hβ, hγ⟩ := o2coeffs_zero hpα hpβ hpγ hd hr hQ
  rw [o2_hBe, o2_hBe]
  exact final_ratio _ _ _ _ (hdetc 0) (hdetc 1) hα hβ hγ i j k l

end

end IntegrableSystems.CubeType.O2DirectPhase3
