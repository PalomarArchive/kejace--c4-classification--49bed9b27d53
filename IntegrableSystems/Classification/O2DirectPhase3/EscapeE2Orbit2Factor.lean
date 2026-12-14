/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2Direct.FourCubeRat

/-!
# O2 Direct-Proof Phase 3 — orbit 2: the factor lemma (lane P7)

Pure algebra for `docs/conjectures/o2-direct-phase3.md` §6.5 (orbit 2, rewritten proof), Steps 4 and 6.

For a `2 × 2` matrix `A` over `K[Y₀, …, Y₃]` and a variable `s`, write
`tl(∂_s A · adj A) = (r₀, r₁, r₂)` for the coordinates of the trace-free part of `∂_s A · adj A`
(`o2sRlog`).  **Factor lemma** (`o2s_factor_of_rlog`): if every `r_i / det A` is free of a second
variable `t ≠ s` (`Wr_t(r_i, det A) = 0`), then for a constant `c` with `det A|_{Y_t = c} ≠ 0`,

  `λ · A = λ' · A|_{Y_t = c} · R`, with `R` free of `Y_s` (and of every variable `A` is free of).

Proof: `N := adj(A|_{Y_t = c}) · A` satisfies `Wr_s(N_ij, N_kl) = 0` (an exact ring identity in the
specialised relations `r_i · det A_c = det A · r_i(A_c)`, coefficients found with Singular `lift`),
so the ratios of `N` are free of `Y_s` (characteristic 0).

Dependency discipline: ZERO import of `CubeTypeO2MainProof*`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob*`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct

noncomputable section

variable {K : Type*} [Field K]

/-! ## §1. Definitions -/

/-- Substitution `Y_t := c`. -/
def o2sSpec (t : Fin 4) (c : K) : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 4) K :=
  aeval (Function.update X t (C c))

/-- Determinant of a `2 × 2` matrix. -/
def o2sDet {R : Type*} [CommRing R] (A : Fin 2 → Fin 2 → R) : R := A 0 0 * A 1 1 - A 0 1 * A 1 0

/-- Coordinates `(T₀₁, T₀₀ - T₁₁, T₁₀)` of the trace-free part of `T = ∂_s A · adj A`. -/
def o2sRlog (s : Fin 4) (A : Fin 2 → Fin 2 → MvPolynomial (Fin 4) K) : Fin 3 → MvPolynomial (Fin 4) K :=
  ![A 0 0 * pderiv s (A 0 1) - pderiv s (A 0 0) * A 0 1,
    -(A 0 0 * pderiv s (A 1 1)) + pderiv s (A 0 0) * A 1 1 + A 0 1 * pderiv s (A 1 0) -
      pderiv s (A 0 1) * A 1 0,
    -(A 1 0 * pderiv s (A 1 1)) + pderiv s (A 1 0) * A 1 1]

/-- Wronskian in the variable `u`. -/
def o2sWr {σ : Type*} (u : σ) (f g : MvPolynomial σ K) : MvPolynomial σ K :=
  pderiv u f * g - f * pderiv u g

/-! ## §2. Substitution -/

theorem o2sSpec_pderiv {s t : Fin 4} (hst : s ≠ t) (c : K) (f : MvPolynomial (Fin 4) K) :
    o2sSpec t c (pderiv s f) = pderiv s (o2sSpec t c f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [o2sSpec]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i ih =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, ih, pderiv_X, Pi.single_apply]
    by_cases hi : i = t
    · subst hi; simp [o2sSpec, Ne.symm hst, pderiv_C]
    · by_cases his : i = s
      · subst his; simp [o2sSpec, Function.update_of_ne hi, pderiv_X]
      · simp [o2sSpec, Function.update_of_ne hi, pderiv_X, his, Ne.symm his]

theorem vars_o2sSpec (t : Fin 4) (c : K) (f : MvPolynomial (Fin 4) K) :
    (o2sSpec t c f).vars ⊆ f.vars.erase t := by
  classical
  unfold o2sSpec
  rw [aeval_eq_bind₁]
  refine (vars_bind₁ _ f).trans ?_
  intro v hv
  obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hv
  by_cases hit : i = t
  · subst hit; simp [vars_C] at hvi
  · rw [Function.update_of_ne hit, vars_X, Finset.mem_singleton] at hvi
    subst hvi
    exact Finset.mem_erase.mpr ⟨hit, hi⟩

theorem o2sSpec_of_notMem {t : Fin 4} (c : K) {f : MvPolynomial (Fin 4) K} (hf : t ∉ f.vars) :
    o2sSpec t c f = f := by
  unfold o2sSpec
  conv_rhs => rw [← aeval_X_left_apply f]
  refine aeval_congr_vars fun v hv ↦ ?_
  have : v ≠ t := fun h ↦ hf (h ▸ hv)
  rw [Function.update_of_ne this]

theorem exists_o2sSpec_ne_zero [Infinite K] (t : Fin 4) {f : MvPolynomial (Fin 4) K} (hf : f ≠ 0) :
    ∃ c : K, o2sSpec t c f ≠ 0 := by
  by_contra h
  push Not at h
  apply hf
  refine MvPolynomial.funext fun x ↦ ?_
  have := congrArg (MvPolynomial.eval x) (h (x t))
  rw [map_zero] at this
  have hx : (fun i ↦ MvPolynomial.eval x
      (Function.update (X : Fin 4 → MvPolynomial (Fin 4) K) t (C (x t)) i)) = x := by
    funext i
    by_cases hi : i = t
    · subst hi; simp
    · rw [Function.update_of_ne hi, eval_X]
  unfold o2sSpec at this
  rw [eval_aeval_eq, hx] at this
  rw [this, map_zero]

/-- A Wronskian relation lets one specialise: `Wr_t(f, g) = 0 ⟹ f · g|_c = g · f|_c`. -/
theorem o2s_spec_rel [CharZero K] {t : Fin 4} (c : K) {f g : MvPolynomial (Fin 4) K} (hg : g ≠ 0)
    (h : o2sWr t f g = 0) : f * o2sSpec t c g = g * o2sSpec t c f := by
  classical
  have hfz : ∀ u, u ∉ (Finset.univ.erase t) → pderivFrac u (toRat f / toRat g) = 0 := by
    intro u hu
    have hut : u = t := by
      by_contra hne; exact hu (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
    subst hut
    rw [pderivFrac_div_toRat u f g hg, ← toRat_mul, ← toRat_mul, ← toRat_sub,
      show pderiv u f * g - f * pderiv u g = 0 from h, toRat_zero, zero_div]
  obtain ⟨p, q, hq0, -, hp, hq, hfg⟩ := exists_vars_subset_of_pderivFrac_eq_zero hfz
  have hg' : toRat g ≠ 0 := toRat_ne_zero_iff.mpr hg
  have hq' : toRat q ≠ 0 := toRat_ne_zero_iff.mpr hq0
  have e1 : f * q = g * p := by
    apply toRat_injective
    rw [toRat_mul, toRat_mul]
    field_simp at hfg
    linear_combination hfg
  have htp : t ∉ p.vars := fun h ↦ by simpa using hp h
  have htq : t ∉ q.vars := fun h ↦ by simpa using hq h
  have e2 := congrArg (o2sSpec t c) e1
  rw [map_mul, map_mul, o2sSpec_of_notMem c htp, o2sSpec_of_notMem c htq] at e2
  apply mul_right_cancel₀ hq0
  linear_combination (o2sSpec t c g) * e1 - g * e2

/-! ## §3. The ring identity -/

section Ring

variable {R : Type*} [CommRing R]

/-- `N = adj(A₀) · A`. -/
private def nM (a b c d a0 b0 c0 d0 : R) : Fin 2 → Fin 2 → R :=
  ![![d0 * a - b0 * c, d0 * b - b0 * d], ![-(c0 * a) + a0 * c, -(c0 * b) + a0 * d]]

/-- `∂N = adj(∂A₀) · A + adj(A₀) · ∂A`. -/
private def nMp (a b c d ap bp cp dp a0 b0 c0 d0 a0p b0p c0p d0p : R) : Fin 2 → Fin 2 → R :=
  ![![d0p * a - b0p * c + (d0 * ap - b0 * cp), d0p * b - b0p * d + (d0 * bp - b0 * dp)],
    ![-(c0p * a) + a0p * c + (-(c0 * ap) + a0 * cp), -(c0p * b) + a0p * d + (-(c0 * bp) + a0 * dp)]]

private lemma wr_cert (a b c d ap bp cp dp a0 b0 c0 d0 a0p b0p c0p d0p : R)
    (h0 : (a * bp - ap * b) * (a0 * d0 - b0 * c0) - (a * d - b * c) * (a0 * b0p - a0p * b0) = 0)
    (h1 : (-(a * dp) + ap * d + b * cp - bp * c) * (a0 * d0 - b0 * c0) -
      (a * d - b * c) * (-(a0 * d0p) + a0p * d0 + b0 * c0p - b0p * c0) = 0)
    (h2 : (-(c * dp) + cp * d) * (a0 * d0 - b0 * c0) - (a * d - b * c) * (-(c0 * d0p) + c0p * d0) = 0)
    (i j k l : Fin 2) :
    (nMp a b c d ap bp cp dp a0 b0 c0 d0 a0p b0p c0p d0p i j * nM a b c d a0 b0 c0 d0 k l -
      nM a b c d a0 b0 c0 d0 i j * nMp a b c d ap bp cp dp a0 b0 c0 d0 a0p b0p c0p d0p k l) *
      ((a * d - b * c) * (a0 * d0 - b0 * c0)) = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp only [nM, nMp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.zero_eta, Fin.mk_one]
  · ring
  · linear_combination (-d0^2*(a*d - b*c)) * h0 + (-b0*d0*(a*d - b*c)) * h1 + (b0^2*(a*d - b*c)) * h2
  · linear_combination (c^2*(a0*d0 - b0*c0)) * h0 + (a*c*(a0*d0 - b0*c0)) * h1 + (-a^2*(a0*d0 - b0*c0)) * h2
  · linear_combination (a0*d0*c*d - b0*c0*c*d + c0*d0*a*d - c0*d0*b*c) * h0 + (a0*d0*a*d - b0*c0*b*c) * h1 + (-a0*b0*a*d + a0*b0*b*c - a0*d0*a*b + b0*c0*a*b) * h2
  · linear_combination (d0^2*(a*d - b*c)) * h0 + (b0*d0*(a*d - b*c)) * h1 + (-b0^2*(a*d - b*c)) * h2
  · ring
  · linear_combination (a0*d0*c*d - b0*c0*c*d - c0*d0*a*d + c0*d0*b*c) * h0 + (a0*d0*b*c - b0*c0*a*d) * h1 + (a0*b0*a*d - a0*b0*b*c - a0*d0*a*b + b0*c0*a*b) * h2
  · linear_combination (d^2*(a0*d0 - b0*c0)) * h0 + (b*d*(a0*d0 - b0*c0)) * h1 + (-b^2*(a0*d0 - b0*c0)) * h2
  · linear_combination (-c^2*(a0*d0 - b0*c0)) * h0 + (-a*c*(a0*d0 - b0*c0)) * h1 + (a^2*(a0*d0 - b0*c0)) * h2
  · linear_combination (-a0*d0*c*d + b0*c0*c*d + c0*d0*a*d - c0*d0*b*c) * h0 + (-a0*d0*b*c + b0*c0*a*d) * h1 + (-a0*b0*a*d + a0*b0*b*c + a0*d0*a*b - b0*c0*a*b) * h2
  · ring
  · linear_combination (-c0^2*(a*d - b*c)) * h0 + (-a0*c0*(a*d - b*c)) * h1 + (a0^2*(a*d - b*c)) * h2
  · linear_combination (-a0*d0*c*d + b0*c0*c*d - c0*d0*a*d + c0*d0*b*c) * h0 + (-a0*d0*a*d + b0*c0*b*c) * h1 + (a0*b0*a*d - a0*b0*b*c + a0*d0*a*b - b0*c0*a*b) * h2
  · linear_combination (-d^2*(a0*d0 - b0*c0)) * h0 + (-b*d*(a0*d0 - b0*c0)) * h1 + (b^2*(a0*d0 - b0*c0)) * h2
  · linear_combination (c0^2*(a*d - b*c)) * h0 + (a0*c0*(a*d - b*c)) * h1 + (-a0^2*(a*d - b*c)) * h2
  · ring

private lemma nM_det (a b c d a0 b0 c0 d0 : R) :
    o2sDet (nM a b c d a0 b0 c0 d0) = (a0 * d0 - b0 * c0) * (a * d - b * c) := by
  simp only [o2sDet, nM, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring

/-- `A₀ · adj(A₀) · A = det A₀ · A`. -/
private lemma nM_inv (a b c d a0 b0 c0 d0 : R) (i j : Fin 2) :
    (a0 * d0 - b0 * c0) * (![![a, b], ![c, d]] : Fin 2 → Fin 2 → R) i j =
      (![![a0, b0], ![c0, d0]] : Fin 2 → Fin 2 → R) i 0 * nM a b c d a0 b0 c0 d0 0 j +
      (![![a0, b0], ![c0, d0]] : Fin 2 → Fin 2 → R) i 1 * nM a b c d a0 b0 c0 d0 1 j := by
  fin_cases i <;> fin_cases j <;>
    simp only [nM, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.zero_eta, Fin.mk_one] <;> ring

end Ring

/-! ## §4. The factor lemma -/

private lemma mat_eta {R : Type*} (A : Fin 2 → Fin 2 → R) :
    A = ![![A 0 0, A 0 1], ![A 1 0, A 1 1]] := by
  funext i j; fin_cases i <;> fin_cases j <;> rfl

set_option maxHeartbeats 1600000 in
/-- **Factor lemma.** If `tl(∂_s A · adj A) / det A` is free of `Y_t` (`s ≠ t`), then
`λ A = λ' A|_{Y_t = c} · R` with `R` free of `Y_s` (and of every variable outside `S`). -/
theorem o2s_factor_of_rlog [CharZero K] [Infinite K] {s t : Fin 4} (hst : s ≠ t)
    {A : Fin 2 → Fin 2 → MvPolynomial (Fin 4) K} {S : Finset (Fin 4)} (hS : ∀ i j, (A i j).vars ⊆ S)
    (hdet : o2sDet A ≠ 0) (hW : ∀ i, o2sWr t (o2sRlog s A i) (o2sDet A) = 0) :
    ∃ (c : K) (R : Fin 2 → Fin 2 → MvPolynomial (Fin 4) K) (lam lam' : MvPolynomial (Fin 4) K),
      lam ≠ 0 ∧ lam' ≠ 0 ∧ o2sDet (fun i j ↦ o2sSpec t c (A i j)) ≠ 0 ∧ o2sDet R ≠ 0 ∧
      (∀ i j, (R i j).vars ⊆ S.erase s) ∧
      ∀ i j, lam * A i j =
        lam' * (o2sSpec t c (A i 0) * R 0 j + o2sSpec t c (A i 1) * R 1 j) := by
  classical
  obtain ⟨c, hc⟩ := exists_o2sSpec_ne_zero t hdet
  set φ := o2sSpec (K := K) t c
  set A0 : Fin 2 → Fin 2 → MvPolynomial (Fin 4) K := fun i j ↦ φ (A i j)
  have hdet0 : o2sDet A0 ≠ 0 := by
    simpa [o2sDet, A0, map_sub, map_mul] using hc
  -- the specialised relations
  have hrel : ∀ i, o2sRlog s A i * o2sDet A0 - o2sDet A * o2sRlog s A0 i = 0 := by
    intro i
    have e := o2s_spec_rel c hdet (hW i)
    have h1 : φ (o2sDet A) = o2sDet A0 := by simp [o2sDet, A0, map_sub, map_mul]
    have h2 : φ (o2sRlog s A i) = o2sRlog s A0 i := by
      fin_cases i <;> simp [o2sRlog, A0, map_sub, map_mul, map_add, map_neg,
        o2sSpec_pderiv hst, φ]
    rw [h1, h2] at e
    linear_combination e
  -- `N = adj(A₀) · A`
  set N := nM (A 0 0) (A 0 1) (A 1 0) (A 1 1) (A0 0 0) (A0 0 1) (A0 1 0) (A0 1 1)
  have hNp : ∀ i j, pderiv s (N i j) = nMp (A 0 0) (A 0 1) (A 1 0) (A 1 1)
      (pderiv s (A 0 0)) (pderiv s (A 0 1)) (pderiv s (A 1 0)) (pderiv s (A 1 1))
      (A0 0 0) (A0 0 1) (A0 1 0) (A0 1 1)
      (pderiv s (A0 0 0)) (pderiv s (A0 0 1)) (pderiv s (A0 1 0)) (pderiv s (A0 1 1)) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [N, nM, nMp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.zero_eta, Fin.mk_one, Derivation.leibniz, smul_eq_mul, map_sub, map_add, map_neg] <;>
      ring
  have hwr : ∀ i j k l, o2sWr s (N i j) (N k l) = 0 := by
    intro i j k l
    have h0 := hrel 0
    have h1 := hrel 1
    have h2 := hrel 2
    simp only [o2sRlog, o2sDet, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons] at h0 h1 h2
    have := wr_cert _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 i j k l
    have hdd : (A 0 0 * A 1 1 - A 0 1 * A 1 0) * (A0 0 0 * A0 1 1 - A0 0 1 * A0 1 0) ≠ 0 :=
      mul_ne_zero hdet hdet0
    rw [o2sWr, hNp, hNp]
    exact (mul_eq_zero.mp this).resolve_right hdd
  -- vars of `N`
  have hA0v : ∀ i j, (A0 i j).vars ⊆ S := fun i j ↦
    (vars_o2sSpec t c _).trans ((Finset.erase_subset _ _).trans (hS i j))
  have hvm : ∀ {P Q : MvPolynomial (Fin 4) K} {T : Finset (Fin 4)}, P.vars ⊆ T → Q.vars ⊆ T →
      (P * Q).vars ⊆ T := fun hP hQ ↦ (vars_mul _ _).trans (Finset.union_subset hP hQ)
  have hvs : ∀ {P Q : MvPolynomial (Fin 4) K} {T : Finset (Fin 4)}, P.vars ⊆ T → Q.vars ⊆ T →
      (P - Q).vars ⊆ T := fun hP hQ ↦ Finset.Subset.trans (vars_sub_subset _) (Finset.union_subset hP hQ)
  have hva : ∀ {P Q : MvPolynomial (Fin 4) K} {T : Finset (Fin 4)}, P.vars ⊆ T → Q.vars ⊆ T →
      (P + Q).vars ⊆ T := fun hP hQ ↦ (vars_add_subset _ _).trans (Finset.union_subset hP hQ)
  have hNv : ∀ i j, (N i j).vars ⊆ S := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [N, nM, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.zero_eta, Fin.mk_one]
    · exact hvs (hvm (hA0v _ _) (hS _ _)) (hvm (hA0v _ _) (hS _ _))
    · exact hvs (hvm (hA0v _ _) (hS _ _)) (hvm (hA0v _ _) (hS _ _))
    · exact hva (by rw [vars_neg]; exact hvm (hA0v _ _) (hS _ _)) (hvm (hA0v _ _) (hS _ _))
    · exact hva (by rw [vars_neg]; exact hvm (hA0v _ _) (hS _ _)) (hvm (hA0v _ _) (hS _ _))
  -- a nonzero entry
  have hdetN : o2sDet N ≠ 0 := by
    rw [nM_det]; exact mul_ne_zero hdet0 hdet
  obtain ⟨k, l, hkl⟩ : ∃ k l : Fin 2, N k l ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hdetN (by simp only [o2sDet, hcon]; ring)
  -- ratios
  have hrat : ∀ i j : Fin 2, ∃ r q : MvPolynomial (Fin 4) K, q ≠ 0 ∧ r.vars ⊆ S.erase s ∧
      q.vars ⊆ S.erase s ∧ N i j * q = N k l * r := by
    intro i j
    have hfz : ∀ u, u ∉ S.erase s → pderivFrac u (toRat (N i j) / toRat (N k l)) = 0 := by
      intro u hu
      by_cases hus : u = s
      · subst hus
        rw [pderivFrac_div_toRat u _ _ hkl, ← toRat_mul, ← toRat_mul, ← toRat_sub,
          show pderiv u (N i j) * N k l - N i j * pderiv u (N k l) = 0 from hwr i j k l,
          toRat_zero, zero_div]
      · have huS : u ∉ S := fun h ↦ hu (Finset.mem_erase.mpr ⟨hus, h⟩)
        exact pderivFrac_eq_zero_of_notMem_vars hkl (fun h ↦ huS (hNv i j h))
          (fun h ↦ huS (hNv k l h))
    obtain ⟨r, q, hq0, -, hr, hq, hrq⟩ := exists_vars_subset_of_pderivFrac_eq_zero hfz
    refine ⟨r, q, hq0, hr, hq, toRat_injective ?_⟩
    have hk' : toRat (N k l) ≠ 0 := toRat_ne_zero_iff.mpr hkl
    have hq' : toRat q ≠ 0 := toRat_ne_zero_iff.mpr hq0
    rw [toRat_mul, toRat_mul]
    field_simp at hrq
    linear_combination hrq
  choose r q hq0 hr hq hrq using hrat
  set Q := q 0 0 * q 0 1 * q 1 0 * q 1 1
  have hQ0 : Q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hq0 0 0) (hq0 0 1)) (hq0 1 0)) (hq0 1 1)
  set R : Fin 2 → Fin 2 → MvPolynomial (Fin 4) K :=
    ![![r 0 0 * q 0 1 * q 1 0 * q 1 1, q 0 0 * r 0 1 * q 1 0 * q 1 1],
      ![q 0 0 * q 0 1 * r 1 0 * q 1 1, q 0 0 * q 0 1 * q 1 0 * r 1 1]]
  have hQN : ∀ i j : Fin 2, Q * N i j = N k l * R i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Q, R, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Fin.zero_eta, Fin.mk_one]
    · linear_combination (q 0 1 * q 1 0 * q 1 1) * hrq 0 0
    · linear_combination (q 0 0 * q 1 0 * q 1 1) * hrq 0 1
    · linear_combination (q 0 0 * q 0 1 * q 1 1) * hrq 1 0
    · linear_combination (q 0 0 * q 0 1 * q 1 0) * hrq 1 1
  have hRv : ∀ i j : Fin 2, (R i j).vars ⊆ S.erase s := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [R, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Fin.zero_eta, Fin.mk_one]
    · exact hvm (hvm (hvm (hr 0 0) (hq 0 1)) (hq 1 0)) (hq 1 1)
    · exact hvm (hvm (hvm (hq 0 0) (hr 0 1)) (hq 1 0)) (hq 1 1)
    · exact hvm (hvm (hvm (hq 0 0) (hq 0 1)) (hr 1 0)) (hq 1 1)
    · exact hvm (hvm (hvm (hq 0 0) (hq 0 1)) (hq 1 0)) (hr 1 1)
  have hmain : ∀ i j, (Q * o2sDet A0) * A i j =
      N k l * (A0 i 0 * R 0 j + A0 i 1 * R 1 j) := by
    intro i j
    have e := nM_inv (A 0 0) (A 0 1) (A 1 0) (A 1 1) (A0 0 0) (A0 0 1) (A0 1 0) (A0 1 1) i j
    rw [← mat_eta A, ← mat_eta A0] at e
    simp only [o2sDet]
    linear_combination Q * e + (A0 i 0) * hQN 0 j + (A0 i 1) * hQN 1 j
  have hdetR : o2sDet R ≠ 0 := by
    intro h0
    have e : (Q * o2sDet A0) ^ 2 * o2sDet A = N k l ^ 2 * o2sDet A0 * o2sDet R := by
      have e1 : (Q * o2sDet A0) ^ 2 * o2sDet A =
          (Q * o2sDet A0 * A 0 0) * (Q * o2sDet A0 * A 1 1) -
            (Q * o2sDet A0 * A 0 1) * (Q * o2sDet A0 * A 1 0) := by
        simp only [o2sDet]; ring
      rw [e1, hmain 0 0, hmain 1 1, hmain 0 1, hmain 1 0]
      simp only [o2sDet, A0]; ring
    rw [h0, mul_zero] at e
    exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero hQ0 hdet0)) hdet e
  exact ⟨c, R, Q * o2sDet A0, N k l, mul_ne_zero hQ0 hdet0, hkl, hdet0, hdetR, hRv, hmain⟩

end

end IntegrableSystems.CubeType.O2DirectPhase3
