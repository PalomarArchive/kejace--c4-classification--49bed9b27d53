/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotAdditiveCube
public import IntegrableSystems.Classification.O2DirectPhase3.FaceLemmaAlg
public import IntegrableSystems.Classification.O2Direct.RationalSupport

/-!
# Polynomial specialization at a rational pole

These tools implement the substitutions used in the reviewed additive pole
argument (§10.7). The source of a specialization is a polynomial ring. An
extension to fractions is made only after injectivity has been proved.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotPoleTools

open Function Finset MvPolynomial O2Direct

noncomputable section

variable {K : Type*} [Field K] {σ : Type*} [DecidableEq σ]

/-- Replace one polynomial coordinate by a rational function. -/
def substitute (t : σ) (r : RatF σ K) : MvPolynomial σ K →ₐ[K] RatF σ K :=
  aeval (update (fun i ↦ toRat (X i)) t r)

/-- Specializing a coordinate absent from a polynomial leaves the polynomial unchanged. -/
theorem substitute_eq_toRat_of_notMem {t : σ} {r : RatF σ K} {P : MvPolynomial σ K}
    (h : t ∉ P.vars) : substitute t r P = toRat P := by
  calc
    _ = aeval (fun i ↦ toRat (X i)) P := by
      change aeval (update (fun i ↦ toRat (X i)) t r) P = _
      apply aeval_congr_vars
      intro i hi
      exact update_of_ne (show i ≠ t from fun he ↦ h (he ▸ hi)) _ _
    _ = toRat P := by simpa using (toRat_rename (id : σ → σ) P).symm

/-- In characteristic zero, a zero partial derivative suffices for specialization to fix a polynomial. -/
theorem substitute_eq_toRat [CharZero K] {t : σ} {r : RatF σ K} {P : MvPolynomial σ K}
    (h : pderiv t P = 0) : substitute t r P = toRat P :=
  substitute_eq_toRat_of_notMem (notMem_vars_of_pderiv_eq_zero h)

/-- A specialization not depending on a retained coordinate commutes with that derivative. -/
theorem pderivFrac_substitute [Fintype σ] {t u : σ} (hut : u ≠ t) {r : RatF σ K}
    (hr : pderivFrac u r = 0) (P : MvPolynomial σ K) :
    pderivFrac u (substitute t r P) = substitute t r (pderiv u P) := by
  rw [substitute, pderivFrac_aeval]
  have hd : ∀ j, pderivFrac u (update (fun i ↦ toRat (X i)) t r j) =
      if j = u then 1 else 0 := by
    intro j
    by_cases hj : j = t
    · subst j; simp [hr, Ne.symm hut]
    · rw [update_of_ne hj, pderivFrac_X]
  simp only [hd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The usual affine root kills its polynomial when the coefficients omit the root coordinate. -/
theorem substitute_linear_root [CharZero K] {t : σ} {A B : MvPolynomial σ K}
    (hA : A ≠ 0) (hAt : pderiv t A = 0) (hBt : pderiv t B = 0) :
    substitute t (-toRat B / toRat A) (A * X t + B) = 0 := by
  rw [map_add, map_mul, substitute_eq_toRat hAt, substitute_eq_toRat hBt]
  have hn := toRat_ne_zero_iff.mpr hA
  simp only [substitute, aeval_X, update_self]
  field_simp
  ring

/-- A retained nonzero derivative proves that a specialized polynomial is nonzero. -/
theorem substitute_ne_zero_of_derivative [CharZero K] [Fintype σ]
    {t u : σ} (hut : u ≠ t) {r : RatF σ K} (hr : pderivFrac u r = 0)
    {P Q : MvPolynomial σ K} (hP : pderiv u P = Q) (hQt : pderiv t Q = 0) (hQ : Q ≠ 0) :
    substitute t r P ≠ 0 := by
  intro hz
  have hd := congrArg (pderivFrac u) hz
  rw [pderivFrac_substitute hut hr, hP, substitute_eq_toRat hQt, pderivFrac_zero] at hd
  exact hQ (toRat_eq_zero_iff.mp hd)

variable {τ : Type*} [Fintype τ] [DecidableEq τ]

/-- Full derivative rank makes rational-coordinate polynomial evaluation injective.
This is the characteristic-zero Jacobian argument, by induction on total degree. -/
theorem aeval_injective_of_derivative_rank [CharZero K] (g : τ → RatF σ K)
    (hnd : ∀ v : τ → RatF σ K,
      (∀ i : σ, ∑ k, v k * pderivFrac i (g k) = 0) → ∀ k, v k = 0) :
    Function.Injective (aeval g : MvPolynomial τ K →ₐ[K] RatF σ K) := by
  have hzero : ∀ P : MvPolynomial τ K, aeval g P = 0 → P = 0 := by
    intro P
    induction hn : P.totalDegree using Nat.strong_induction_on generalizing P with
    | ind n ih =>
      intro hP
      have hd : ∀ k, aeval g (pderiv k P) = 0 := by
        apply hnd
        intro i
        rw [← pderivFrac_aeval, hP, pderivFrac_zero]
      have hp : ∀ k, pderiv k P = 0 := by
        intro k
        by_contra hk
        exact hk (ih _ (hn ▸ FaceLemmaAux.totalDegree_pderiv_lt hk) _ rfl (hd k))
      have hc : P = C (P.coeff 0) := FaceLemmaAux.eq_C_of_pderiv_eq_zero hp
      rw [hc, aeval_C] at hP
      have hz : P.coeff 0 = 0 := (algebraMap K (RatF σ K)).injective (by simpa using hP)
      rw [hc, hz, map_zero]
  intro P Q h
  have hz : aeval g (P - Q) = 0 := by rw [map_sub, h, sub_self]
  exact sub_eq_zero.mp (hzero _ hz)

/-- Only an injective polynomial evaluation may be extended to all rational functions. -/
def ratEval (g : τ → RatF σ K)
    (hg : Function.Injective (aeval g : MvPolynomial τ K →ₐ[K] RatF σ K)) :
    RatF τ K →ₐ[K] RatF σ K := IsFractionRing.liftAlgHom hg

omit [DecidableEq σ] [Fintype τ] [DecidableEq τ] in
/-- The fraction extension agrees with its polynomial evaluation. -/
@[simp] theorem ratEval_toRat (g : τ → RatF σ K)
    (hg : Function.Injective (aeval g : MvPolynomial τ K →ₐ[K] RatF σ K))
    (P : MvPolynomial τ K) : ratEval g hg (toRat P) = aeval g P :=
  IsFractionRing.lift_algebraMap hg P

/-- The extended evaluation omits a coordinate omitted by all of its rational arguments. -/
theorem pderivFrac_ratEval_omitted (g : τ → RatF σ K)
    (hg : Function.Injective (aeval g : MvPolynomial τ K →ₐ[K] RatF σ K))
    {j : σ} (hj : ∀ k, pderivFrac j (g k) = 0) (r : RatF τ K) :
    pderivFrac j (ratEval g hg r) = 0 := by
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial τ K) r
  change pderivFrac j (ratEval g hg (toRat p / toRat q)) = 0
  simp [map_div₀, pderivFrac_div, pderivFrac_aeval, hj]

omit [DecidableEq σ] [Fintype τ] in
/-- Two injective rational evaluations agree on functions supported where their arguments agree. -/
theorem ratEval_eq_of_derivatives_eq_zero [CharZero K] (g h : τ → RatF σ K)
    (hg : Function.Injective (aeval g : MvPolynomial τ K →ₐ[K] RatF σ K))
    (hh : Function.Injective (aeval h : MvPolynomial τ K →ₐ[K] RatF σ K))
    (S : Finset τ) {r : RatF τ K} (hr : ∀ i, i ∉ S → pderivFrac i r = 0)
    (he : ∀ i ∈ S, g i = h i) : ratEval g hg r = ratEval h hh r := by
  obtain ⟨p, q, _, _, hp, hq, hrpq⟩ := exists_vars_subset_of_pderivFrac_eq_zero hr
  rw [hrpq, map_div₀, map_div₀, ratEval_toRat, ratEval_toRat, ratEval_toRat, ratEval_toRat]
  rw [aeval_congr_vars (fun i hi ↦ he i (hp hi)),
    aeval_congr_vars (fun i hi ↦ he i (hq hi))]

omit [Fintype τ] [DecidableEq τ] in
/-- Evaluating at distinct coordinate variables is injective. -/
theorem aeval_coordinates_injective (f : τ ↪ σ) :
    Function.Injective (aeval (fun i ↦ toRat (X (f i))) : MvPolynomial τ K →ₐ[K] RatF σ K) := by
  intro P Q h
  rw [← toRat_rename, ← toRat_rename] at h
  exact rename_injective f f.injective (toRat_injective h)

omit [Fintype τ] [DecidableEq τ] in
/-- The injective fraction extension at coordinate variables is rational renaming. -/
theorem ratEval_coordinates (f : τ ↪ σ) (r : RatF τ K) :
    ratEval (fun i ↦ toRat (X (f i))) (aeval_coordinates_injective f) r =
      RationalSupport.ratRename f r := by
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial τ K) r
  change ratEval _ _ (toRat p / toRat q) = RationalSupport.ratRename f (toRat p / toRat q)
  simp only [map_div₀, ratEval_toRat, RationalSupport.ratRename_toRat, toRat_rename]

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotPoleTools
