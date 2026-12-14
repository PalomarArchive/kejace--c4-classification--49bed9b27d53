/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.EscapeE2Orbit2Lemma63
public import IntegrableSystems.Classification.O2DirectPhase3.EscapeE2Orbit2Factor

/-!
# O2 Direct-Proof Phase 3 — orbit 2: the derivation along cube `234` (lane P7)

`docs/conjectures/o2-direct-phase3.md` §6.5 (rewritten), Steps 1 and 2.

* **Step 1.** `δ := g₁ ∂_x - g₀ ∂_{x₂}` (`g_s = ∂_sP` on cube `234`) kills `x₃, x₄, x₂₃, x₂₄, x₃₄` and
  `x₂₃₄` (cube `234`), hence every entry of `B°` at the generic point, hence (Lemma 6.3) the ratios
  of `H = J M₁ᵀ adj(M₀ᵀ) J⁻¹`: `g₁ · Wr₀(H_ij, H_kl) = g₀ · Wr₂(H_ij, H_kl)` (`o2_delta`).
* **Step 2.** On cube `234`, `g₁ · den = g₀ · num` with explicit polynomials in the coordinates of
  the `lo` and `mid` slots of cube `234` (`o2_slope`): `num = W₂(lo) · det M`,
  `den = W₀(lo) · det M + Q`, `Q = -r₀ n² + r₁ n d + r₂ d²`, `(r₀, r₁, r₂) = tl(∂_{Y₀} M · adj M)`.

Together (`o2_universal`): `num · Wr₀(H_ij, H_kl) = den · Wr₂(H_ij, H_kl)` as polynomials in the
eleven 4-cube coordinates, with `num, den` free of `x₂₄` (coordinate `9`).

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

/-! ## §1. Coordinates -/

/-- `M(f; f₃)`: `(x, x₂, x₃, x₂₃)`. -/
def o2mu0 : Fin 4 → Fin 11 := ![0, 2, 3, 8]
/-- `M(f; f₄)`: `(x, x₂, x₄, x₂₄)`. -/
def o2mu1 : Fin 4 → Fin 11 := ![0, 2, 4, 9]
/-- `lo` of cube `234`: `(x, x₃; x₂, x₂₃)`. -/
def o2lo3 : Fin 4 → Fin 11 := ![0, 3, 2, 8]
/-- `mid` of cube `234`: `(x, x₃, x₄, x₃₄)`. -/
def o2mid3 : Fin 4 → Fin 11 := ![0, 3, 4, 10]

/-- The matrix `M` renamed along `μ`. -/
def o2Mr (μ : Fin 4 → Fin 11) (aM bM cM dM : MvPolynomial (Fin 4) K) :
    Fin 2 → Fin 2 → MvPolynomial (Fin 11) K :=
  fun i j ↦ rename μ (matM aM bM cM dM i j)

/-- `H` as a polynomial matrix in the 4-cube coordinates. -/
def o2Hp (aM bM cM dM : MvPolynomial (Fin 4) K) : Fin 2 → Fin 2 → MvPolynomial (Fin 11) K :=
  o2qH (o2Mr o2mu0 aM bM cM dM) (o2Mr o2mu1 aM bM cM dM)

/-- The `Y₀`-Wronskian of `(N₀, D₀)`. -/
def e2W0 (N0 D0 : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 4) K :=
  pderiv 0 N0 * D0 - N0 * pderiv 0 D0

/-- `Q = -r₀ n² + r₁ n d + r₂ d²` on cube `234`. -/
def o2Q (N0 D0 aM bM cM dM : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 11) K :=
  -(rename o2mid3 (o2sRlog 0 (matM aM bM cM dM) 0) * rename o2lo3 N0 ^ 2) +
    rename o2mid3 (o2sRlog 0 (matM aM bM cM dM) 1) * rename o2lo3 N0 * rename o2lo3 D0 +
    rename o2mid3 (o2sRlog 0 (matM aM bM cM dM) 2) * rename o2lo3 D0 ^ 2

/-- `num = W₂(lo) · det M` on cube `234`. -/
def o2num (N0 D0 aM bM cM dM : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 11) K :=
  rename o2lo3 (e2W2 N0 D0) * rename o2mid3 (aM * dM - bM * cM)

/-- `den = W₀(lo) · det M + Q` on cube `234`. -/
def o2den (N0 D0 aM bM cM dM : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 11) K :=
  rename o2lo3 (e2W0 N0 D0) * rename o2mid3 (aM * dM - bM * cM) + o2Q N0 D0 aM bM cM dM

/-! ## §2. Evaluations -/

private lemma toRat_o2qH (M0 M1 : Fin 2 → Fin 2 → MvPolynomial (Fin 11) K) (i j : Fin 2) :
    toRat (o2qH M0 M1 i j) = o2qH (fun a b ↦ toRat (M0 a b)) (fun a b ↦ toRat (M1 a b)) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [o2qH, toRat_sub, toRat_mul, toRat_add, map_neg]

private lemma cr0 (P : MvPolynomial (Fin 8) K) :
    cubeRestrict P 0 ∘ bilinMid e2Lo2 e2Hi2 = fun i ↦ toRat (X (o2mu0 i)) := by
  funext i; fin_cases i <;> rfl
private lemma cr1 (P : MvPolynomial (Fin 8) K) :
    cubeRestrict P 1 ∘ bilinMid e2Lo2 e2Hi2 = fun i ↦ toRat (X (o2mu1 i)) := by
  funext i; fin_cases i <;> rfl
private lemma cr3lo (P : MvPolynomial (Fin 8) K) :
    cubeRestrict P 3 ∘ e2Lo2 = fun i ↦ toRat (X (o2lo3 i)) := by
  funext i; fin_cases i <;> rfl
private lemma cr3mid (P : MvPolynomial (Fin 8) K) :
    cubeRestrict P 3 ∘ bilinMid e2Lo2 e2Hi2 = fun i ↦ toRat (X (o2mid3 i)) := by
  funext i; fin_cases i <;> rfl

/-- `H` at the 4-cube is `toRat` of `o2Hp`. -/
theorem toRat_o2Hp (P : MvPolynomial (Fin 8) K) (aM bM cM dM : MvPolynomial (Fin 4) K)
    (i j : Fin 2) :
    toRat (o2Hp aM bM cM dM i j) =
      o2qH (o2evM P aM bM cM dM 0) (o2evM P aM bM cM dM 1) i j := by
  rw [o2Hp, toRat_o2qH]
  congr 1
  · funext a b; simp only [o2Mr, o2evM, o2evc, cr0, toRat_rename]
  · funext a b; simp only [o2Mr, o2evM, o2evc, cr1, toRat_rename]

/-! ## §3. Step 1: the derivation -/

/-- `δ` kills every polynomial expression in the generic point. -/
private lemma delta_pt [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (F : MvPolynomial (Fin 6) K) :
    gradP P 3 1 * pderivFrac 0 (aeval (o2Pt P) F) -
      gradP P 3 0 * pderivFrac 2 (aeval (o2Pt P) F) = 0 := by
  -- the cube equation along `x` and along `x₂`
  have h0 : gradP P 3 0 + gradP P 3 7 * pderivFrac 0 (cubeRestrict P 3 7) = 0 := by
    have h := congrArg (pderivFrac 0) (aeval_cubeRestrict_eq_zero hMA hGA 3)
    rw [pderivFrac_aeval, pderivFrac_zero, Fin.sum_univ_eight] at h
    have e : ∀ s : Fin 8, s ≠ 0 → s ≠ 7 → pderivFrac 0 (cubeRestrict P 3 s) = 0 := by
      intro s h0 h7
      fin_cases s <;> simp_all [cubeRestrict, cubeVertex, solCoord, pderivFrac_X]
    have e0 : pderivFrac 0 (cubeRestrict P 3 0) = 1 := by
      simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_X]
    rw [e 1 (by decide) (by decide), e 2 (by decide) (by decide), e 3 (by decide) (by decide),
      e 4 (by decide) (by decide), e 5 (by decide) (by decide), e 6 (by decide) (by decide), e0] at h
    simp only [gradP]
    linear_combination h
  have h2 : gradP P 3 1 + gradP P 3 7 * pderivFrac 2 (cubeRestrict P 3 7) = 0 := by
    have h := congrArg (pderivFrac 2) (aeval_cubeRestrict_eq_zero hMA hGA 3)
    rw [pderivFrac_aeval, pderivFrac_zero, Fin.sum_univ_eight] at h
    have e : ∀ s : Fin 8, s ≠ 1 → s ≠ 7 → pderivFrac 2 (cubeRestrict P 3 s) = 0 := by
      intro s h1 h7
      fin_cases s <;> simp_all [cubeRestrict, cubeVertex, solCoord, pderivFrac_X]
    have e1 : pderivFrac 2 (cubeRestrict P 3 1) = 1 := by
      simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_X]
    rw [e 0 (by decide) (by decide), e 2 (by decide) (by decide), e 3 (by decide) (by decide),
      e 4 (by decide) (by decide), e 5 (by decide) (by decide), e 6 (by decide) (by decide), e1] at h
    simp only [gradP]
    linear_combination h
  have hg7 : gradP P 3 7 ≠ 0 := gradP_ne_zero hirr hMA hvars hGA 3 7
  have hx : gradP P 3 1 * pderivFrac 0 (cubeRestrict P 3 7) -
      gradP P 3 0 * pderivFrac 2 (cubeRestrict P 3 7) = 0 := by
    have : gradP P 3 7 * (gradP P 3 1 * pderivFrac 0 (cubeRestrict P 3 7) -
        gradP P 3 0 * pderivFrac 2 (cubeRestrict P 3 7)) = 0 := by
      linear_combination (gradP P 3 1) * h0 - (gradP P 3 0) * h2
    exact (mul_eq_zero.mp this).resolve_left hg7
  -- chain rule
  have hpt : ∀ u : Fin 11, (u = 0 ∨ u = 2) → ∀ t : Fin 6, t ≠ 5 → pderivFrac u (o2Pt P t) = 0 := by
    intro u hu t ht
    rcases hu with rfl | rfl <;> fin_cases t <;>
      simp_all [o2Pt, o1Emb, cubeRestrict, cubeVertex, solCoord, pderivFrac_X]
  have h5 : o2Pt P 5 = cubeRestrict P 3 7 := rfl
  rw [pderivFrac_aeval, pderivFrac_aeval, Fin.sum_univ_six, Fin.sum_univ_six,
    hpt 0 (Or.inl rfl) 0 (by decide), hpt 0 (Or.inl rfl) 1 (by decide),
    hpt 0 (Or.inl rfl) 2 (by decide), hpt 0 (Or.inl rfl) 3 (by decide),
    hpt 0 (Or.inl rfl) 4 (by decide), hpt 2 (Or.inr rfl) 0 (by decide),
    hpt 2 (Or.inr rfl) 1 (by decide), hpt 2 (Or.inr rfl) 2 (by decide),
    hpt 2 (Or.inr rfl) 3 (by decide), hpt 2 (Or.inr rfl) 4 (by decide), h5]
  linear_combination (aeval (o2Pt P) (pderiv 5 F)) * hx

/-- **Step 1.** `g₁ · Wr₀(H_ij, H_kl) = g₀ · Wr₂(H_ij, H_kl)`. -/
theorem o2_delta [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) {N0 D0 K0 aM bM cM dM : MvPolynomial (Fin 4) K}
    (hB : BilinWit e2Lo2 e2Hi2 P N0 D0 K0 aM bM cM dM) (i j k l : Fin 2) :
    gradP P 3 1 * toRat (o2sWr 0 (o2Hp aM bM cM dM i j) (o2Hp aM bM cM dM k l)) =
      gradP P 3 0 * toRat (o2sWr 2 (o2Hp aM bM cM dM i j) (o2Hp aM bM cM dM k l)) := by
  have : Infinite K := IsAlgClosed.instInfinite
  rw [o2sWr, o2sWr, toRat_sub, toRat_sub, toRat_mul, toRat_mul, toRat_mul, toRat_mul,
    ← pderivFrac_toRat, ← pderivFrac_toRat, ← pderivFrac_toRat, ← pderivFrac_toRat,
    toRat_o2Hp P, toRat_o2Hp P]
  set H := o2qH (o2evM P aM bM cM dM 0) (o2evM P aM bM cM dM 1) with hHdef
  set B : Fin 2 → Fin 2 → RatF (Fin 11) K := fun a b ↦ aeval (o2Pt P) (cocB aM bM cM dM a b)
  have hrat : ∀ a b c d, B a b * H c d = B c d * H a b := fun a b c d ↦
    o2Lemma63 hirr hMA hvars hGA hB a b c d
  -- a nonzero entry of `B`
  have hdetB : B 0 0 * B 1 1 - B 0 1 * B 1 0 ≠ 0 := by
    have e : B 0 0 * B 1 1 - B 0 1 * B 1 0 =
        o2qdet (o2evM P aM bM cM dM 7) * o2qdet (o2evM P aM bM cM dM 6) := by
      simp only [B, o2_hBe, o2qB, o2qdet, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons]
      ring
    rw [e]
    exact mul_ne_zero (o2_det_ne hirr hMA hvars hGA hB 7) (o2_det_ne hirr hMA hvars hGA hB 6)
  obtain ⟨a, b, hab⟩ : ∃ a b : Fin 2, B a b ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hdetB (by rw [hc 0 0, hc 0 1]; ring)
  set t := H a b / B a b
  have hH : ∀ c d, H c d = t * B c d := fun c d ↦ by
    simp only [t]; field_simp; linear_combination (hrat c d a b).symm
  have hδB : ∀ c d, gradP P 3 1 * pderivFrac 0 (B c d) - gradP P 3 0 * pderivFrac 2 (B c d) = 0 :=
    fun c d ↦ delta_pt hirr hMA hvars hGA _
  rw [hH i j, hH k l]
  simp only [pderivFrac_mul]
  linear_combination (t * t * B k l) * hδB i j - (t * t * B i j) * hδB k l

/-! ## §4. Step 2: the slope ratio on cube `234` -/

private lemma pd_ren {n m : ℕ} {f : Fin n → Fin m} (hf : Injective f) {s : Fin m} {i : Fin n}
    (hi : f i = s) (Q : MvPolynomial (Fin n) K) : pderiv s (rename f Q) = rename f (pderiv i Q) := by
  subst hi; rw [rename_pderiv_of_injective hf]

private lemma pd_ren0 {n m : ℕ} {f : Fin n → Fin m} {s : Fin m} (hs : ∀ i, f i ≠ s)
    (Q : MvPolynomial (Fin n) K) : pderiv s (rename f Q) = 0 :=
  pderiv_eq_zero_of_notMem_vars fun h ↦ by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (vars_rename f Q h)
    exact hs i hi

/-- **Step 2.** `g₁ · den = g₀ · num` on cube `234`. -/
theorem o2_slope [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) {N0 D0 K0 aM bM cM dM : MvPolynomial (Fin 4) K}
    (hB : BilinWit e2Lo2 e2Hi2 P N0 D0 K0 aM bM cM dM) :
    gradP P 3 1 * toRat (o2den N0 D0 aM bM cM dM) =
      gradP P 3 0 * toRat (o2num N0 D0 aM bM cM dM) := by
  have hlo : Injective e2Lo2 := by decide
  have hmid : Injective (bilinMid e2Lo2 e2Hi2) := by decide
  have e0 := congrArg (pderiv 0) hB.rep
  have e1 := congrArg (pderiv 1) hB.rep
  have hl0 : e2Lo2 0 = 0 := rfl
  have hl2 : e2Lo2 2 = 1 := rfl
  have hm0 : bilinMid e2Lo2 e2Hi2 0 = 0 := rfl
  have hh0 : ∀ i, e2Hi2 i ≠ 0 := by decide
  have hh1 : ∀ i, e2Hi2 i ≠ 1 := by decide
  have hm1 : ∀ i, bilinMid e2Lo2 e2Hi2 i ≠ 1 := by decide
  simp only [Derivation.leibniz, smul_eq_mul, map_add, pd_ren hlo hl0, pd_ren hmid hm0,
    pd_ren hlo hl2, pd_ren0 hh0, pd_ren0 hh1, pd_ren0 hm1, mul_zero, zero_add, add_zero] at e0 e1
  have E0 := congrArg (aeval (cubeRestrict P 3)) e0
  have E1 := congrArg (aeval (cubeRestrict P 3)) e1
  have R := congrArg (aeval (cubeRestrict P 3)) hB.rep
  simp only [map_add, map_mul, aeval_rename, aeval_cubeRestrict_eq_zero hMA hGA 3, mul_zero,
    zero_add, add_zero, cr3lo, cr3mid, ← toRat_rename] at E0 E1 R
  -- `K₀ ≠ 0` on the cube
  have hK : toRat (rename o2mid3 K0) ≠ 0 := by
    rw [toRat_rename, ← cr3mid P]
    exact o2evc_ne_zero hirr hMA hvars hGA 3 hmid (s := 1) (by decide) hB.hK0
  have hg0 : gradP P 3 0 = aeval (cubeRestrict P 3) (pderiv 0 P) := rfl
  have hg1 : gradP P 3 1 = aeval (cubeRestrict P 3) (pderiv 1 P) := rfl
  apply mul_left_cancel₀ hK
  simp only [o2den, o2num, o2Q, e2W0, e2W2, o2sRlog, matM, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
    map_add, map_sub, map_mul, map_neg, map_pow, toRat_rename] at E0 E1 R ⊢
  rw [hg0, hg1]
  set n := aeval (fun s ↦ toRat (X (o2lo3 s)) : Fin 4 → RatF (Fin 11) K) N0
  set d := aeval (fun s ↦ toRat (X (o2lo3 s)) : Fin 4 → RatF (Fin 11) K) D0
  set y1 := aeval (cubeRestrict P 3 ∘ e2Hi2) N0
  set y2 := aeval (cubeRestrict P 3 ∘ e2Hi2) D0
  set a := aeval (fun s ↦ toRat (X (o2mid3 s)) : Fin 4 → RatF (Fin 11) K) aM
  set b := aeval (fun s ↦ toRat (X (o2mid3 s)) : Fin 4 → RatF (Fin 11) K) bM
  set c := aeval (fun s ↦ toRat (X (o2mid3 s)) : Fin 4 → RatF (Fin 11) K) cM
  set dd := aeval (fun s ↦ toRat (X (o2mid3 s)) : Fin 4 → RatF (Fin 11) K) dM
  set a0 := aeval (fun s ↦ toRat (X (o2mid3 s)) : Fin 4 → RatF (Fin 11) K) (pderiv 0 aM)
  set b0 := aeval (fun s ↦ toRat (X (o2mid3 s)) : Fin 4 → RatF (Fin 11) K) (pderiv 0 bM)
  set c0 := aeval (fun s ↦ toRat (X (o2mid3 s)) : Fin 4 → RatF (Fin 11) K) (pderiv 0 cM)
  set d0 := aeval (fun s ↦ toRat (X (o2mid3 s)) : Fin 4 → RatF (Fin 11) K) (pderiv 0 dM)
  set n0 := aeval (fun s ↦ toRat (X (o2lo3 s)) : Fin 4 → RatF (Fin 11) K) (pderiv 0 N0)
  set dn0 := aeval (fun s ↦ toRat (X (o2lo3 s)) : Fin 4 → RatF (Fin 11) K) (pderiv 0 D0)
  set n2 := aeval (fun s ↦ toRat (X (o2lo3 s)) : Fin 4 → RatF (Fin 11) K) (pderiv 2 N0)
  set dn2 := aeval (fun s ↦ toRat (X (o2lo3 s)) : Fin 4 → RatF (Fin 11) K) (pderiv 2 D0)
  linear_combination
    ((n0 * d - n * dn0) * (a * dd - b * c) + (-(a * b0 - a0 * b) * n ^ 2 +
      (-(a * d0) + a0 * dd + b * c0 - b0 * c) * n * d + (-(c * d0) + c0 * dd) * d ^ 2)) * E1 -
    ((n2 * d - n * dn2) * (a * dd - b * c)) * E0 -
    (-a*b0*n*n2 - a*d*d0*n2 - a*dd*dn0*n2 + a*dd*dn2*n0 + a0*b*n*n2 + a0*dd*dn2*n + b*c*dn0*n2 -
      b*c*dn2*n0 + b*c0*d*n2 - b0*c*dn2*n - c*d*d0*dn2 + c0*d*dd*dn2) * R

/-! ## §5. The universal identity -/

theorem o2num_ne_zero {N0 D0 aM bM cM dM : MvPolynomial (Fin 4) K}
    (hW2 : e2W2 N0 D0 ≠ 0) (hdet : aM * dM - bM * cM ≠ 0) : o2num N0 D0 aM bM cM dM ≠ 0 := by
  have hl : Injective o2lo3 := by decide
  have hm : Injective o2mid3 := by decide
  refine mul_ne_zero ?_ ?_
  · exact fun h ↦ hW2 (rename_injective _ hl (h.trans (map_zero _).symm))
  · exact fun h ↦ hdet (rename_injective _ hm (h.trans (map_zero _).symm))

theorem o2den_ne_zero [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) {N0 D0 K0 aM bM cM dM : MvPolynomial (Fin 4) K}
    (hB : BilinWit e2Lo2 e2Hi2 P N0 D0 K0 aM bM cM dM) : o2den N0 D0 aM bM cM dM ≠ 0 := by
  intro h0
  have e := o2_slope hirr hMA hvars hGA hB
  rw [h0, toRat_zero, mul_zero] at e
  have hn : toRat (o2num N0 D0 aM bM cM dM) ≠ 0 :=
    toRat_ne_zero_iff.mpr (o2num_ne_zero hB.hW2 hB.hdet)
  exact mul_ne_zero (gradP_ne_zero hirr hMA hvars hGA 3 0) hn e.symm

/-- **Steps 1–2 together**: `num · Wr₀(H_ij, H_kl) = den · Wr₂(H_ij, H_kl)` (polynomials). -/
theorem o2_universal [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) {N0 D0 K0 aM bM cM dM : MvPolynomial (Fin 4) K}
    (hB : BilinWit e2Lo2 e2Hi2 P N0 D0 K0 aM bM cM dM) (i j k l : Fin 2) :
    o2num N0 D0 aM bM cM dM * o2sWr 0 (o2Hp aM bM cM dM i j) (o2Hp aM bM cM dM k l) =
      o2den N0 D0 aM bM cM dM * o2sWr 2 (o2Hp aM bM cM dM i j) (o2Hp aM bM cM dM k l) := by
  have : Infinite K := IsAlgClosed.instInfinite
  have h1 := o2_delta hirr hMA hvars hGA hB i j k l
  have h2 := o2_slope hirr hMA hvars hGA hB
  have hg0 := gradP_ne_zero hirr hMA hvars hGA 3 0
  apply toRat_injective
  rw [toRat_mul, toRat_mul]
  apply mul_left_cancel₀ hg0
  linear_combination (toRat (o2sWr 0 (o2Hp aM bM cM dM i j) (o2Hp aM bM cM dM k l))) * h2.symm +
    (toRat (o2den N0 D0 aM bM cM dM)) * h1

end

end IntegrableSystems.CubeType.O2DirectPhase3
