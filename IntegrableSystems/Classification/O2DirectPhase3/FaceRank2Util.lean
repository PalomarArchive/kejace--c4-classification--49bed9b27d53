module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceRank2Sep

/-!
# Phase 3 (`FaceRank2Util`): Shared Univariate-Slope & 4-Cube Evaluation Toolkit

Exports the shared univariate rational-function evaluation toolkit (`evalUnivar`,
`exists_univar_rat4`, `liftEval4to11`, `aeval_cube_lo_injective`, `aeval_cube_hi_injective`,
`face_coupled_gradP_ratios`) and the universal univariate-slope → `ZeroFirstOrderType` bridge
(`zeroFirstOrderType_of_univar_slopes_and_R3_eq_R4`), shared by `FaceRank2_13` and `FaceRank2_12`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open O2MainConditional O2Thm5Statement O2ListLevelTwist ParityPencil

noncomputable section

variable {K : Type*} [Field K]

/-! ## §1. Univariate Rational Functions & 4-Cube Evaluation Toolkit -/

/-- A rational function in `RatF (Fin 4) K` whose partial derivatives all vanish is a constant `c : K`. -/
theorem exists_const_of_pderivFrac_eq_zero [CharZero K] {f : RatF (Fin 4) K}
    (hf : ∀ t : Fin 4, pderivFrac t f = 0) :
    ∃ c : K, f = algebraMap K (RatF (Fin 4) K) c := by
  obtain ⟨num, den, hden0, -, hnv, hdv, heq⟩ :=
    exists_vars_subset_of_pderivFrac_eq_zero (S := ∅) (f := f) (fun t _ ↦ hf t)
  have hnum_c : num = C (num.coeff 0) := by
    ext m; rw [coeff_C]; by_cases hm : m = 0
    · subst hm; simp
    · rw [if_neg (Ne.symm hm)]; by_contra hnz
      obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hm
      exact Finset.notMem_empty v (hnv ((mem_vars_iff_mem_support v).mpr ⟨m, mem_support_iff.mpr hnz, hv⟩))
  have hden_c : den = C (den.coeff 0) := by
    ext m; rw [coeff_C]; by_cases hm : m = 0
    · subst hm; simp
    · rw [if_neg (Ne.symm hm)]; by_contra hnz
      obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hm
      exact Finset.notMem_empty v (hdv ((mem_vars_iff_mem_support v).mpr ⟨m, mem_support_iff.mpr hnz, hv⟩))
  refine ⟨num.coeff 0 / den.coeff 0, ?_⟩
  rw [heq]; nth_rw 1 [hnum_c]; nth_rw 1 [hden_c]; rw [map_div₀]
  simp only [toRat, MvPolynomial.algebraMap_eq,
    IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 4) K) (RatF (Fin 4) K)]

/-- Extract a univariate polynomial from `r : MvPolynomial (Fin 4) K` whose variables lie in `{j0}`. -/
def polyOfVar4 (r : MvPolynomial (Fin 4) K) : Polynomial K :=
  MvPolynomial.eval₂ Polynomial.C (fun _ ↦ Polynomial.X) r

theorem aeval_X_polyOfVar4 (j0 : Fin 4) {r : MvPolynomial (Fin 4) K} (hr : r.vars ⊆ {j0}) :
    Polynomial.aeval (X j0 : MvPolynomial (Fin 4) K) (polyOfVar4 r) = r := by
  classical
  have hmem : r ∈ supported K (↑({j0} : Finset (Fin 4)) : Set (Fin 4)) :=
    mem_supported.mpr (by exact_mod_cast hr)
  rw [supported_eq_adjoin_X] at hmem
  refine Algebra.adjoin_induction
    (p := fun q _ ↦ Polynomial.aeval (X j0 : MvPolynomial (Fin 4) K) (polyOfVar4 q) = q)
    ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨v, hv, rfl⟩
    have hvj : v = j0 := by simpa using hv
    subst hvj; simp [polyOfVar4]
  · intro c; simp [polyOfVar4, MvPolynomial.algebraMap_eq]
  · intro a b _ _ ha hb; rw [polyOfVar4, eval₂_add, map_add, ← polyOfVar4, ← polyOfVar4, ha, hb]
  · intro a b _ _ ha hb; rw [polyOfVar4, eval₂_mul, map_mul, ← polyOfVar4, ← polyOfVar4, ha, hb]

theorem polyOfVar4_ne_zero (j0 : Fin 4) {r : MvPolynomial (Fin 4) K}
    (hr0 : r ≠ 0) (hr : r.vars ⊆ {j0}) : polyOfVar4 r ≠ 0 := fun h0 ↦
  hr0 (by rw [← aeval_X_polyOfVar4 j0 hr, h0, map_zero])

/-- Evaluate a univariate rational function `pn / qn` (`pn, qn : Polynomial K`) at any element `x`
of a `K`-algebra field `F`. -/
def evalUnivar {F : Type*} [Field F] [Algebra K F] (pn qn : Polynomial K) (x : F) : F :=
  Polynomial.aeval x pn / Polynomial.aeval x qn

/-- Chain rule for `pderivFrac u (Polynomial.aeval x p)` in any `RatF σ K`. -/
theorem pderivFrac_poly_aeval {σ : Type*} [DecidableEq σ] (u : σ) (x : RatF σ K) (p : Polynomial K) :
    pderivFrac u (Polynomial.aeval x p) = Polynomial.aeval x p.derivative * pderivFrac u x := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, pderivFrac_add, Polynomial.derivative_add, map_add, ha, hb]; ring
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial]
    induction n with
    | zero => simp [pderivFrac_C]
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, pderivFrac_mul]
      have hk : pderivFrac u (algebraMap K (RatF σ K) c * x ^ k) =
          algebraMap K (RatF σ K) (c * (k : K)) * x ^ (k - 1) * pderivFrac u x := by
        cases k with
        | zero => simp [pderivFrac_C]
        | succ m => simpa using ih
      rw [hk]
      cases k with
      | zero => simp [pderivFrac_C]
      | succ m =>
        simp only [Nat.cast_succ, Nat.add_sub_cancel, map_mul, map_add, map_one]
        ring

/-- Over `[CharZero K]`, a nonzero univariate polynomial does not vanish at a non-constant
rational function `x : RatF σ K` (`pderivFrac u x ≠ 0`). -/
theorem poly_aeval_ne_zero_of_pderivFrac [CharZero K] {σ : Type*} [DecidableEq σ]
    {u : σ} {x : RatF σ K} (hx : pderivFrac u x ≠ 0) {p : Polynomial K} (hp : p ≠ 0) :
    Polynomial.aeval x p ≠ 0 := by
  have hmain : ∀ d : ℕ, ∀ q : Polynomial K, q ≠ 0 → q.natDegree ≤ d → Polynomial.aeval x q ≠ 0 := by
    intro d
    induction d with
    | zero =>
      intro q hq0 hdeg h0
      rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)] at hq0 h0
      rw [Polynomial.aeval_C] at h0
      have hc0 : q.coeff 0 = 0 := (algebraMap K (RatF σ K)).injective (h0.trans (map_zero _).symm)
      exact hq0 (by rw [hc0, map_zero])
    | succ d ih =>
      intro q hq0 hdeg h0
      by_cases hdeg0 : q.natDegree = 0
      · exact ih q hq0 (by omega) h0
      · have hpd := congrArg (pderivFrac u) h0
        rw [pderivFrac_zero, pderivFrac_poly_aeval] at hpd
        have hderiv0 : Polynomial.aeval x q.derivative = 0 := (mul_eq_zero.mp hpd).resolve_right hx
        have hderiv_ne : q.derivative ≠ 0 := by
          intro hdz
          have hcoeff := congrArg (fun r : Polynomial K ↦ r.coeff (q.natDegree - 1)) hdz
          rw [Polynomial.coeff_zero, Polynomial.coeff_derivative] at hcoeff
          have hidx : q.natDegree - 1 + 1 = q.natDegree := Nat.sub_add_cancel (Nat.pos_of_ne_zero hdeg0)
          rw [hidx] at hcoeff
          have hnat : ((q.natDegree - 1 : ℕ) + 1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (q.natDegree - 1)
          have hlc : q.coeff q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
          exact hlc ((mul_eq_zero.mp hcoeff).resolve_right hnat)
        have hderiv_deg : q.derivative.natDegree ≤ d := by
          have := Polynomial.natDegree_derivative_lt hdeg0; omega
        exact ih q.derivative hderiv_ne hderiv_deg hderiv0
  exact hmain p.natDegree p hp le_rfl

/-- Chain rule for `evalUnivar pn qn x` when `Polynomial.aeval x qn ≠ 0`. -/
theorem pderivFrac_evalUnivar {σ : Type*} [DecidableEq σ] (u : σ) (pn qn : Polynomial K)
    (x : RatF σ K) :
    pderivFrac u (evalUnivar pn qn x) =
      evalUnivar (pn.derivative * qn - pn * qn.derivative) (qn ^ 2) x * pderivFrac u x := by
  unfold evalUnivar
  rw [pderivFrac_div, pderivFrac_poly_aeval, pderivFrac_poly_aeval]
  simp only [map_sub, map_mul, map_pow]
  ring

theorem evalUnivar_ne_zero_of_pderivFrac [CharZero K] {σ : Type*} [DecidableEq σ]
    {u : σ} {x : RatF σ K} (hx : pderivFrac u x ≠ 0)
    {pn qn : Polynomial K} (hp : pn ≠ 0) (hq : qn ≠ 0) :
    evalUnivar pn qn x ≠ 0 :=
  div_ne_zero (poly_aeval_ne_zero_of_pderivFrac hx hp) (poly_aeval_ne_zero_of_pderivFrac hx hq)

/-- Any nonzero `f : RatF (Fin 4) K` depending only on slot `j0` is `evalUnivar pn qn (toRat (X j0))`. -/
theorem exists_univar_rat4 [CharZero K] (j0 : Fin 4) {f : RatF (Fin 4) K}
    (hf0 : f ≠ 0) (hfree : ∀ t : Fin 4, t ≠ j0 → pderivFrac t f = 0) :
    ∃ pn qn : Polynomial K, pn ≠ 0 ∧ qn ≠ 0 ∧
      f = evalUnivar pn qn (toRat (X j0 : MvPolynomial (Fin 4) K)) := by
  obtain ⟨nf, df, hdf0, -, hnfv, hdfv, hfeq⟩ :=
    exists_vars_subset_of_pderivFrac_eq_zero (S := {j0}) (f := f)
      (fun t ht ↦ hfree t (by simpa using ht))
  have hnf0 : nf ≠ 0 := fun h0 ↦ hf0 (by rw [hfeq, h0, toRat_zero, zero_div])
  refine ⟨polyOfVar4 nf, polyOfVar4 df, polyOfVar4_ne_zero j0 hnf0 hnfv,
    polyOfVar4_ne_zero j0 hdf0 hdfv, ?_⟩
  have hlift : ∀ r : MvPolynomial (Fin 4) K, r.vars ⊆ {j0} →
      Polynomial.aeval (toRat (X j0 : MvPolynomial (Fin 4) K)) (polyOfVar4 r) = toRat r := fun r hr ↦ by
    have hcomp : Polynomial.aeval (toRat (X j0 : MvPolynomial (Fin 4) K)) (polyOfVar4 r) =
        toRat (Polynomial.aeval (X j0 : MvPolynomial (Fin 4) K) (polyOfVar4 r)) := by
      induction (polyOfVar4 r) using Polynomial.induction_on' with
      | add a b ha hb => simp [map_add, ha, hb]
      | monomial n c =>
        simp [Polynomial.aeval_monomial, toRat, MvPolynomial.algebraMap_eq,
          IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 4) K) (RatF (Fin 4) K)]
    rw [hcomp, aeval_X_polyOfVar4 j0 hr]
  unfold evalUnivar
  rw [hlift nf hnfv, hlift df hdfv, hfeq]

theorem rat4Swap_evalUnivar (σ : Equiv.Perm (Fin 4)) (j0 : Fin 4) (pn qn : Polynomial K) :
    rat4Swap σ (evalUnivar pn qn (toRat (X j0 : MvPolynomial (Fin 4) K))) =
      evalUnivar pn qn (toRat (X (σ j0) : MvPolynomial (Fin 4) K)) := by
  have hpoly : ∀ p : Polynomial K,
      rat4Swap σ (Polynomial.aeval (toRat (X j0 : MvPolynomial (Fin 4) K)) p) =
      Polynomial.aeval (toRat (X (σ j0) : MvPolynomial (Fin 4) K)) p := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul, AlgHom.commutes, map_pow,
        rat4Swap_toRat, rename_X]
  unfold evalUnivar; rw [map_div₀, hpoly pn, hpoly qn]

/-- Evaluate `RatF (Fin 4) K` at any 4-tuple `v : Fin 4 → RatF (Fin 11) K` with injective `aeval v`. -/
def liftEval4to11 (v : Fin 4 → RatF (Fin 11) K)
    (hinj : Function.Injective (aeval (R := K) v).toRingHom) :
    RatF (Fin 4) K →ₐ[K] RatF (Fin 11) K :=
  IsFractionRing.liftAlgHom (g := aeval (R := K) v) hinj

theorem liftEval4to11_toRat (v : Fin 4 → RatF (Fin 11) K)
    (hinj : Function.Injective (aeval (R := K) v).toRingHom) (q : MvPolynomial (Fin 4) K) :
    liftEval4to11 v hinj (toRat q) = aeval v q :=
  IsFractionRing.lift_algebraMap hinj q

theorem liftEval4to11_injective (v : Fin 4 → RatF (Fin 11) K)
    (hinj : Function.Injective (aeval (R := K) v).toRingHom) :
    Function.Injective (liftEval4to11 v hinj) :=
  (liftEval4to11 v hinj).toRingHom.injective

theorem liftEval4to11_slope4 (v : Fin 4 → RatF (Fin 11) K)
    (hinj : Function.Injective (aeval (R := K) v).toRingHom)
    (a b : MvPolynomial (Fin 4) K) (j : Fin 4) :
    liftEval4to11 v hinj (slope4 j a b) = aeval v (wronsk4 j a b) / aeval v (wronsk4 3 a b) := by
  unfold slope4; rw [map_div₀, liftEval4to11_toRat, liftEval4to11_toRat]

theorem liftEval4to11_evalUnivar (v : Fin 4 → RatF (Fin 11) K)
    (hinj : Function.Injective (aeval (R := K) v).toRingHom)
    (j0 : Fin 4) (pn qn : Polynomial K) :
    liftEval4to11 v hinj (evalUnivar pn qn (toRat (X j0 : MvPolynomial (Fin 4) K))) =
      evalUnivar pn qn (v j0) := by
  have hpoly : ∀ p : Polynomial K,
      liftEval4to11 v hinj (Polynomial.aeval (toRat (X j0 : MvPolynomial (Fin 4) K)) p) =
      Polynomial.aeval (v j0) p := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul, AlgHom.commutes, map_pow,
        liftEval4to11_toRat, aeval_X]
  unfold evalUnivar; rw [map_div₀, hpoly pn, hpoly qn]

theorem liftEval4to7_evalUnivar (v : Fin 4 → RatF (Fin 7) K)
    (hinj : Function.Injective (aeval (R := K) v).toRingHom)
    (j0 : Fin 4) (pn qn : Polynomial K) :
    liftEval4to7 v hinj (evalUnivar pn qn (toRat (X j0 : MvPolynomial (Fin 4) K))) =
      evalUnivar pn qn (v j0) := by
  have hpoly : ∀ p : Polynomial K,
      liftEval4to7 v hinj (Polynomial.aeval (toRat (X j0 : MvPolynomial (Fin 4) K)) p) =
      Polynomial.aeval (v j0) p := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul, AlgHom.commutes, map_pow,
        liftEval4to7_toRat, aeval_X]
  unfold evalUnivar; rw [map_div₀, hpoly pn, hpoly qn]

theorem pderivFrac_liftEval4to11 (u : Fin 11) (v : Fin 4 → RatF (Fin 11) K)
    (hinj : Function.Injective (aeval (R := K) v).toRingHom) (f : RatF (Fin 4) K) :
    pderivFrac u (liftEval4to11 v hinj f) =
      ∑ j : Fin 4, liftEval4to11 v hinj (pderivFrac j f) * pderivFrac u (v j) := by
  obtain ⟨num, den, hden0, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 4) K) f
  have hden_ne : den ≠ 0 := nonZeroDivisors.ne_zero hden0
  have haev_den : aeval v den ≠ 0 := fun h0 ↦ hden_ne (hinj (h0.trans (map_zero _).symm))
  change pderivFrac u (liftEval4to11 v hinj (toRat num / toRat den)) = _
  rw [map_div₀, liftEval4to11_toRat, liftEval4to11_toRat, pderivFrac_aeval_div u v num den haev_den, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pderivFrac_div_toRat j num den hden_ne, ← toRat_mul, ← toRat_mul, ← toRat_sub,
    map_div₀, map_pow, liftEval4to11_toRat, liftEval4to11_toRat]
  change aeval v (wronsk4 j num den) * pderivFrac u (v j) / aeval v den ^ 2 =
    aeval v (wronsk4 j num den) / aeval v den ^ 2 * pderivFrac u (v j)
  ring

/-- Injectivity of `aeval` on ANY lower-slot 4-tuple of ANY cube `c : Fin 8`. -/
theorem aeval_cube_lo_injective [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hreg : regPoly (evalP P) ≠ 0) (c : Fin 8) {emb : Fin 4 → Fin 8}
    (hinj : Function.Injective emb) (h7 : ∀ j : Fin 4, emb j ≠ 7) :
    Function.Injective (aeval (R := K) (fun j ↦ cubeRestrict P c (emb j))).toRingHom := by
  intro q1 q2 hq
  rw [← sub_eq_zero]; by_contra hne
  exact aeval_cube_lo_ne_zero hirr hMA hvars hreg c hinj h7 hne (by rw [map_sub]; exact sub_eq_zero.mpr hq)

/-- Injectivity of `aeval` on ANY upper-face 4-tuple (`emb 3 = 7`, missing slot `0`, with
`pderivFrac 0 (singleCubeCoord P 7) ≠ 0`) of ANY cube `c : Fin 8`! -/
theorem aeval_cube_hi_injective [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) {emb : Fin 4 → Fin 8}
    (hinj : Function.Injective emb) (h3 : emb 3 = 7) (hlo : ∀ j : Fin 4, j ≠ 3 → emb j ≠ 7)
    (h0not : ∀ j : Fin 4, emb j ≠ 0) (hy7_0 : pderivFrac 0 (singleCubeCoord P 7) ≠ 0)
    (c : Fin 8) :
    Function.Injective (aeval (R := K) (fun j ↦ cubeRestrict P c (emb j))).toRingHom := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  intro q1 q2 hq
  rw [← sub_eq_zero]; by_contra hne
  have hsub0 : aeval (fun j ↦ cubeRestrict P c (emb j)) (q1 - q2) = 0 := by
    rw [map_sub]; exact sub_eq_zero.mpr hq
  by_cases hc : c.val < 4
  · let ℓ : Fin 4 := ⟨c.val, hc⟩
    have hce : c = ⟨ℓ.val, by omega⟩ := Fin.ext rfl
    rw [hce] at hsub0
    exact aeval_lower_face_ne_zero hirr hMA hvars hreg ℓ hinj h0not hne hsub0
  · let i : Fin 4 := ⟨c.val - 4, by omega⟩
    have hce : c = ⟨4 + i.val, by omega⟩ := by ext; simp [i]; omega
    rw [hce] at hsub0
    have h7ne : aeval (fun j ↦ singleCubeCoord P (emb j)) (q1 - q2) ≠ 0 :=
      aeval_singleCube_hi_ne_zero hinj h3 hlo 0 (fun j _ ↦ h0not j) hy7_0 hne
    have hemb : embedUpperCube hirr hMA hvars hreg i (aeval (fun j ↦ singleCubeCoord P (emb j)) (q1 - q2)) = 0 := by
      rw [embedUpperCube_aeval hirr hMA hvars hGA i emb (q1 - q2)]
      exact hsub0
    exact h7ne (embedUpperCube_injective hirr hMA hvars hreg i (hemb.trans (map_zero _).symm))

/-- Every `solCoord P v` (`v : Fin 16`) is non-constant in `RatF (Fin 11) K` (`∃ u, pderivFrac u ≠ 0`). -/
theorem exists_pderivFrac_solCoord_ne_zero [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (v : Fin 16) :
    ∃ u : Fin 11, pderivFrac u (solCoord P v) ≠ 0 := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  by_cases hv : v.val < 11
  · let u : Fin 11 := ⟨v.val, hv⟩
    refine ⟨u, ?_⟩
    have hve : v = ⟨u.val, by omega⟩ := Fin.ext rfl
    rw [hve, solCoord_init, pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one]
    exact one_ne_zero
  · by_cases hv15 : v.val < 15
    · let ℓ : Fin 4 := ⟨v.val - 11, by omega⟩
      have hve : v = ⟨11 + ℓ.val, by omega⟩ := by ext; simp [ℓ]; omega
      rw [hve]
      exact ⟨faceMap ℓ 0, pderivFrac_solCoord_lower_ne_zero hirr hMA hvars hreg ℓ (s := 0) (by decide)⟩
    · have hv15' : v = 15 := by ext; omega
      rw [hv15']
      refine ⟨8, ?_⟩
      have h0 := congrArg (pderivFrac (8 : Fin 11)) (aeval_cubeRestrict_eq_zero hMA hGA 4)
      rw [pderivFrac_zero, pderivFrac_aeval, Fin.sum_univ_eight] at h0
      have hpd_i : ∀ w : Fin 11, pderivFrac 8 (solCoord P ⟨w.val, by omega⟩) = if w = 8 then 1 else 0 := fun w ↦ by
        rw [solCoord_init, pderivFrac_toRat, pderiv_X, Pi.single_apply]
        split_ifs <;> simp [toRat_one, toRat_zero]
      have h12 : pderivFrac 8 (solCoord P 12) = 0 :=
        pderivFrac_solCoord_lower_eq_zero hreg 8 1 (by intro s hs; revert s hs; decide)
      have h13 : pderivFrac 8 (solCoord P 13) = 0 :=
        pderivFrac_solCoord_lower_eq_zero hreg 8 2 (by intro s hs; revert s hs; decide)
      have h11 : pderivFrac 8 (solCoord P 11) ≠ 0 :=
        pderivFrac_solCoord_lower_ne_zero hirr hMA hvars hreg 0 (s := 6) (by decide)
      have hgrad4 : gradP P 4 4 ≠ 0 := gradP_ne_zero hirr hMA hvars hGA 4 4
      have hgrad7 : gradP P 4 7 ≠ 0 := gradP_ne_zero hirr hMA hvars hGA 4 7
      have h12' : pderivFrac 8 (cubeRestrict P 4 5) = 0 := h12
      have h13' : pderivFrac 8 (cubeRestrict P 4 6) = 0 := h13
      have h0' : pderivFrac 8 (cubeRestrict P 4 0) = 0 := (hpd_i 1).trans (if_neg (by decide))
      have h1' : pderivFrac 8 (cubeRestrict P 4 1) = 0 := (hpd_i 5).trans (if_neg (by decide))
      have h2' : pderivFrac 8 (cubeRestrict P 4 2) = 0 := (hpd_i 6).trans (if_neg (by decide))
      have h3' : pderivFrac 8 (cubeRestrict P 4 3) = 0 := (hpd_i 7).trans (if_neg (by decide))
      rw [h0', h1', h2', h3', h12', h13'] at h0
      intro h15
      have h15' : pderivFrac 8 (cubeRestrict P 4 7) = 0 := h15
      rw [h15'] at h0
      simp only [mul_zero, zero_add, add_zero] at h0
      exact mul_ne_zero hgrad4 h11 h0

/-! ## §2. Universal Bridge: Univariate Slopes → `ZeroFirstOrderType P` -/

/-- Exact gradient-ratio identity on a face-coupled cube `c : Fin 8`:
both `hiEmb` and `loEmb` gradients are proportional to the 4-variable Wronskians `wronsk4 j a b`! -/
theorem face_coupled_gradP_ratios [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {loEmb hiEmb : Fin 4 → Fin 8}
    (hlo_inj : Function.Injective loEmb) (hhi_inj : Function.Injective hiEmb)
    (hlo7 : ∀ j : Fin 4, loEmb j ≠ 7)
    (hhi3 : hiEmb 3 = 7) (hhi_lo : ∀ j : Fin 4, j ≠ 3 → hiEmb j ≠ 7)
    (hdisj : ∀ j k : Fin 4, loEmb j ≠ hiEmb k)
    {a b : MvPolynomial (Fin 4) K}
    (ha : ∀ j : Fin 4, a.degreeOf j ≤ 1) (hb : ∀ j : Fin 4, b.degreeOf j ≤ 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hpd3 : pderivFrac 3 (toRat a / toRat b) ≠ 0)
    {p q r s κ : K} (hdet : p * s - q * r ≠ 0) (hκ0 : κ ≠ 0)
    (hP : C (p * s - q * r) * P =
      C κ * (rename loEmb a * (C p * rename hiEmb b - C r * rename hiEmb a) -
             rename loEmb b * (C s * rename hiEmb a - C q * rename hiEmb b)))
    (c : Fin 8) (j : Fin 4) :
    gradP P c (hiEmb j) * aeval (fun k ↦ cubeRestrict P c (hiEmb k)) (wronsk4 3 a b) =
      gradP P c (hiEmb 3) * aeval (fun k ↦ cubeRestrict P c (hiEmb k)) (wronsk4 j a b) ∧
    gradP P c (loEmb j) * aeval (fun k ↦ cubeRestrict P c (loEmb k)) (wronsk4 3 a b) =
      gradP P c (loEmb 3) * aeval (fun k ↦ cubeRestrict P c (loEmb k)) (wronsk4 j a b) := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  have hprops := face_coupled_cube_props hirr hMA hvars hGA hlo_inj hhi_inj hlo7 hhi3 hhi_lo
    ha hb ha0 hb0 hpd3 hdet hκ0 hP c
  set lo := fun k : Fin 4 ↦ cubeRestrict P c (loEmb k)
  set hi := fun k : Fin 4 ↦ cubeRestrict P c (hiEmb k)
  have hA_lo : aeval lo a ≠ 0 := aeval_cube_lo_ne_zero hirr hMA hvars hreg c hlo_inj hlo7 ha0
  have hB_lo : aeval lo b ≠ 0 := aeval_cube_lo_ne_zero hirr hMA hvars hreg c hlo_inj hlo7 hb0
  have hB_hi : aeval hi b ≠ 0 := hprops.2.1
  have hdet_ne : algebraMap K (RatF (Fin 11) K) (p * s - q * r) ≠ 0 := (map_ne_zero _).mpr hdet
  have hκ_ne : algebraMap K (RatF (Fin 11) K) κ ≠ 0 := (map_ne_zero _).mpr hκ0
  have hP0 : aeval lo a * (algebraMap K _ p * aeval hi b - algebraMap K _ r * aeval hi a) =
      aeval lo b * (algebraMap K _ s * aeval hi a - algebraMap K _ q * aeval hi b) := by
    have h0 := congrArg (aeval (cubeRestrict P c)) hP
    rw [map_mul, aeval_cubeRestrict_eq_zero hMA hGA c, mul_zero] at h0
    simp only [map_mul, map_sub, aeval_C, ← aeval_face_eq_rename] at h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0.symm).resolve_left hκ_ne)
  have hhi_grad : ∀ t : Fin 4,
      algebraMap K (RatF (Fin 11) K) (p * s - q * r) * aeval hi b * gradP P c (hiEmb t) =
      -algebraMap K (RatF (Fin 11) K) κ *
        (algebraMap K _ r * aeval lo a + algebraMap K _ s * aeval lo b) *
        aeval hi (wronsk4 t a b) := fun t ↦ by
    have hpd := congrArg (fun f ↦ aeval (cubeRestrict P c) (pderiv (hiEmb t) f)) hP
    have hlo_kill : ∀ f : MvPolynomial (Fin 4) K, pderiv (hiEmb t) (rename loEmb f) = 0 := fun f ↦
      pderiv_eq_zero_of_notMem_vars (fun hmem ↦ by
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (vars_rename loEmb f hmem)
        exact hdisj k t hk)
    simp only [Derivation.leibniz, smul_eq_mul, pderiv_C, zero_mul, add_zero, map_mul, map_sub,
      hlo_kill, mul_zero, zero_add, ← rename_pderiv_of_injective hhi_inj,
      aeval_C, ← aeval_face_eq_rename] at hpd
    have hpd' : algebraMap K (RatF (Fin 11) K) (p * s - q * r) * gradP P c (hiEmb t) =
        algebraMap K (RatF (Fin 11) K) κ *
          (aeval lo a * (algebraMap K _ p * aeval hi (pderiv t b) - algebraMap K _ r * aeval hi (pderiv t a)) -
           aeval lo b * (algebraMap K _ s * aeval hi (pderiv t a) - algebraMap K _ q * aeval hi (pderiv t b))) := by
      have hL : aeval (cubeRestrict P c) ((C p * C s - C q * C r) * pderiv (hiEmb t) P + P * (0 - 0)) =
          algebraMap K (RatF (Fin 11) K) (p * s - q * r) * gradP P c (hiEmb t) := by
        simp only [sub_self, mul_zero, add_zero, map_mul, map_sub, aeval_C]; rfl
      rw [← hL]; exact hpd
    have hW : aeval hi (wronsk4 t a b) = aeval hi (pderiv t a) * aeval hi b - aeval hi a * aeval hi (pderiv t b) := by
      simp [wronsk4]
    rw [hW]
    have hP0' : (algebraMap K (RatF (Fin 11) K) p * aeval lo a + algebraMap K _ q * aeval lo b) * aeval hi b =
        (algebraMap K _ r * aeval lo a + algebraMap K _ s * aeval lo b) * aeval hi a := by
      linear_combination hP0
    linear_combination aeval hi b * hpd' + algebraMap K (RatF (Fin 11) K) κ * aeval hi (pderiv t b) * hP0'
  have hlo_grad : ∀ t : Fin 4,
      algebraMap K (RatF (Fin 11) K) (p * s - q * r) * aeval lo b * gradP P c (loEmb t) =
      algebraMap K (RatF (Fin 11) K) κ *
        (algebraMap K _ p * aeval hi b - algebraMap K _ r * aeval hi a) *
        aeval lo (wronsk4 t a b) := fun t ↦ by
    have hpd := congrArg (fun f ↦ aeval (cubeRestrict P c) (pderiv (loEmb t) f)) hP
    have hhi_kill : ∀ f : MvPolynomial (Fin 4) K, pderiv (loEmb t) (rename hiEmb f) = 0 := fun f ↦
      pderiv_eq_zero_of_notMem_vars (fun hmem ↦ by
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (vars_rename hiEmb f hmem)
        exact hdisj t k hk.symm)
    simp only [Derivation.leibniz, smul_eq_mul, pderiv_C, zero_mul, add_zero, map_mul, map_sub,
      hhi_kill, mul_zero, zero_add, ← rename_pderiv_of_injective hlo_inj,
      aeval_C, ← aeval_face_eq_rename] at hpd
    have hpd' : algebraMap K (RatF (Fin 11) K) (p * s - q * r) * gradP P c (loEmb t) =
        algebraMap K (RatF (Fin 11) K) κ *
          (aeval lo (pderiv t a) * (algebraMap K _ p * aeval hi b - algebraMap K _ r * aeval hi a) -
           aeval lo (pderiv t b) * (algebraMap K _ s * aeval hi a - algebraMap K _ q * aeval hi b)) := by
      simp only [sub_self, mul_zero, zero_add, add_zero, map_mul, map_sub, aeval_C,
        ← aeval_face_eq_rename] at hpd
      dsimp only [gradP]; rw [map_sub, map_mul, map_mul]; linear_combination hpd
    have hW : aeval lo (wronsk4 t a b) = aeval lo (pderiv t a) * aeval lo b - aeval lo a * aeval lo (pderiv t b) := by
      simp [wronsk4]
    rw [hW]
    linear_combination aeval lo b * hpd' + algebraMap K (RatF (Fin 11) K) κ * aeval lo (pderiv t b) * hP0
  refine ⟨?_, ?_⟩
  · refine mul_left_cancel₀ (mul_ne_zero hdet_ne hB_hi) ?_
    linear_combination aeval hi (wronsk4 3 a b) * hhi_grad j - aeval hi (wronsk4 j a b) * hhi_grad 3
  · refine mul_left_cancel₀ (mul_ne_zero hdet_ne hB_lo) ?_
    linear_combination aeval lo (wronsk4 3 a b) * hlo_grad j - aeval lo (wronsk4 j a b) * hlo_grad 3

/-- **Shared Universal Bridge (`Face12` & `Face13`)**: if `P` is coupled across `(loEmb, hiEmb)`
(either `Face13` or `Face12`) and all three slopes of `a / b` separate with the SAME univariate
rational function `f(t) = evalUnivar pn qn t`:
  `slope4 0 a b = c0 * f(u0)/f(u3)`, `slope4 1 a b = c1 * f(u1)/f(u3)`, `slope4 2 a b = c2 * f(u2)/f(u3)`,
and moreover the single-cube coupling ratio `R(lo)` is constant `γ : K` across all cubes,
then **`ZeroFirstOrderType P`** holds! -/
theorem zeroFirstOrderType_of_const_coupling_ratio [CharZero K]
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {loEmb hiEmb : Fin 4 → Fin 8}
    (hlo_inj : Function.Injective loEmb) (hhi_inj : Function.Injective hiEmb)
    (hlo7 : ∀ j : Fin 4, loEmb j ≠ 7)
    (hhi3 : hiEmb 3 = 7) (hhi_lo : ∀ j : Fin 4, j ≠ 3 → hiEmb j ≠ 7)
    (hhi0 : ∀ j : Fin 4, hiEmb j ≠ 0)
    (hdisj : ∀ j k : Fin 4, loEmb j ≠ hiEmb k)
    {a b : MvPolynomial (Fin 4) K}
    (ha : ∀ j : Fin 4, a.degreeOf j ≤ 1) (hb : ∀ j : Fin 4, b.degreeOf j ≤ 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hpd_all : ∀ j : Fin 4, pderivFrac j (toRat a / toRat b) ≠ 0)
    {p q r s κ : K} (hdet : p * s - q * r ≠ 0) (hκ0 : κ ≠ 0)
    (hP : C (p * s - q * r) * P =
      C κ * (rename loEmb a * (C p * rename hiEmb b - C r * rename hiEmb a) -
             rename loEmb b * (C s * rename hiEmb a - C q * rename hiEmb b)))
    {pn qn : Polynomial K} (hpn0 : pn ≠ 0) (hqn0 : qn ≠ 0)
    {c0 c1 c2 γ : K}
    (hp_eq : slope4 0 a b = algebraMap K (RatF (Fin 4) K) c0 *
      evalUnivar pn qn (toRat (X 0)) / evalUnivar pn qn (toRat (X 3)))
    (hq_eq : slope4 1 a b = algebraMap K (RatF (Fin 4) K) c1 *
      evalUnivar pn qn (toRat (X 1)) / evalUnivar pn qn (toRat (X 3)))
    (hr_eq : slope4 2 a b = algebraMap K (RatF (Fin 4) K) c2 *
      evalUnivar pn qn (toRat (X 2)) / evalUnivar pn qn (toRat (X 3)))
    (hR_const : ∀ c : Fin 8,
      gradP P c (loEmb 3) * evalUnivar pn qn (cubeRestrict P c (hiEmb 3)) =
      algebraMap K (RatF (Fin 11) K) γ *
        gradP P c (hiEmb 3) * evalUnivar pn qn (cubeRestrict P c (loEmb 3))) :
    ZeroFirstOrderType P := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  have hcov : ∀ t : Fin 8, (∃ j : Fin 4, loEmb j = t) ∨ (∃ j : Fin 4, hiEmb j = t) := by
    intro t
    have hcard : (Finset.univ.image loEmb ∪ Finset.univ.image hiEmb).card = 8 := by
      rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ hlo_inj,
        Finset.card_image_of_injective _ hhi_inj]
      · simp
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hx2
        exact hdisj j k hk.symm
    have huniv : Finset.univ.image loEmb ∪ Finset.univ.image hiEmb = Finset.univ :=
      Finset.eq_univ_of_card _ (by simp [hcard])
    have hmem : t ∈ Finset.univ.image loEmb ∪ Finset.univ.image hiEmb := by
      rw [huniv]; exact Finset.mem_univ t
    rcases Finset.mem_union.mp hmem with h1 | h2
    · left; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h1; exact ⟨j, hj⟩
    · right; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2; exact ⟨j, hj⟩
  have hy7_0 : pderivFrac 0 (singleCubeCoord P 7) ≠ 0 := by
    rcases hcov 0 with ⟨j0, hj0⟩ | ⟨j0, hj0⟩
    · exact (singleCube_coupled_pderiv_lo hirr hMA hvars hGA hlo_inj hhi_inj hdisj hlo7 hhi3 hhi_lo
        ha hb ha0 hb0 hpd_all hdet hκ0 hP j0 0 hj0).1
    · exact absurd hj0 (hhi0 j0)
  let mu : Fin 16 → RatF (Fin 11) K := fun v ↦ evalUnivar pn qn (solCoord P v)
  let lam : Fin 8 → RatF (Fin 11) K := fun c ↦ gradP P c (hiEmb 3) / mu (cubeVertex c (hiEmb 3))
  let cj : Fin 4 → K := ![c0, c1, c2, 1]
  classical
  let G0 : Fin 8 → Fin 8 → K := fun _ t ↦
    if h : ∃ j : Fin 4, hiEmb j = t then cj (Classical.choose h)
    else if h' : ∃ j : Fin 4, loEmb j = t then γ * cj (Classical.choose h')
    else 0
  refine ⟨lam, mu, G0, fun c t ↦ ?_⟩
  have hmu_ne : ∀ v : Fin 16, mu v ≠ 0 := fun v ↦ by
    obtain ⟨u, hu⟩ := exists_pderivFrac_solCoord_ne_zero hirr hMA hvars hGA v
    exact evalUnivar_ne_zero_of_pderivFrac hu hpn0 hqn0
  have hslope_eq : ∀ (v : Fin 4 → RatF (Fin 11) K)
      (hinj : Function.Injective (aeval (R := K) v).toRingHom)
      (hv3 : evalUnivar pn qn (v 3) ≠ 0) (j : Fin 4),
      aeval v (wronsk4 j a b) / aeval v (wronsk4 3 a b) =
        algebraMap K (RatF (Fin 11) K) (cj j) * evalUnivar pn qn (v j) / evalUnivar pn qn (v 3) := by
    intro v hinj hv3 j
    rw [← liftEval4to11_slope4 v hinj]
    match j with
    | 0 => rw [hp_eq, map_div₀, map_mul, AlgHom.commutes, liftEval4to11_evalUnivar, liftEval4to11_evalUnivar]; rfl
    | 1 => rw [hq_eq, map_div₀, map_mul, AlgHom.commutes, liftEval4to11_evalUnivar, liftEval4to11_evalUnivar]; rfl
    | 2 => rw [hr_eq, map_div₀, map_mul, AlgHom.commutes, liftEval4to11_evalUnivar, liftEval4to11_evalUnivar]; rfl
    | 3 =>
      have hW3 : aeval v (wronsk4 3 a b) ≠ 0 := fun h0 ↦
        wronsk4_ne_zero_of_pderivFrac hb0 (hpd_all 3) (hinj (h0.trans (map_zero _).symm))
      rw [liftEval4to11_slope4, div_self hW3]
      change 1 = algebraMap K (RatF (Fin 11) K) 1 * evalUnivar pn qn (v 3) / evalUnivar pn qn (v 3)
      rw [map_one, one_mul, div_self hv3]
  have hW3_ne : wronsk4 3 a b ≠ 0 := wronsk4_ne_zero_of_pderivFrac hb0 (hpd_all 3)
  rcases hcov t with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hnot_hi : ¬ ∃ k : Fin 4, hiEmb k = loEmb j := fun ⟨k, hk⟩ ↦ hdisj j k hk.symm
    have hex_lo : ∃ k : Fin 4, loEmb k = loEmb j := ⟨j, rfl⟩
    have hch : Classical.choose hex_lo = j := hlo_inj (Classical.choose_spec hex_lo)
    have hG : G0 c (loEmb j) = γ * cj j := by simp [G0, hnot_hi, hex_lo, hch]
    rw [hG, map_mul]
    have hinj := aeval_cube_lo_injective hirr hMA hvars hreg c hlo_inj hlo7
    have hW3 : aeval (fun k ↦ cubeRestrict P c (loEmb k)) (wronsk4 3 a b) ≠ 0 :=
      aeval_cube_lo_ne_zero hirr hMA hvars hreg c hlo_inj hlo7 hW3_ne
    have hrat := (face_coupled_gradP_ratios hirr hMA hvars hGA hlo_inj hhi_inj hlo7 hhi3 hhi_lo
      hdisj ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP c j).2
    have hmu_lo3 : mu (cubeVertex c (loEmb 3)) ≠ 0 := hmu_ne _
    have hmu_hi3 : mu (cubeVertex c (hiEmb 3)) ≠ 0 := hmu_ne _
    have hsl := hslope_eq (fun k ↦ cubeRestrict P c (loEmb k)) hinj hmu_lo3 j
    have hR := hR_const c
    dsimp only [lam, mu, cubeRestrict] at hR hrat hW3 hmu_lo3 hmu_hi3 hsl ⊢
    field_simp [hmu_hi3, hmu_lo3, hW3] at hsl ⊢
    refine mul_right_cancel₀ hmu_lo3 (mul_right_cancel₀ hW3 ?_)
    linear_combination evalUnivar pn qn (solCoord P (cubeVertex c (hiEmb 3))) *
        evalUnivar pn qn (solCoord P (cubeVertex c (loEmb 3))) * hrat +
      aeval (fun k ↦ solCoord P (cubeVertex c (loEmb k))) (wronsk4 j a b) *
        evalUnivar pn qn (solCoord P (cubeVertex c (loEmb 3))) * hR +
      algebraMap K (RatF (Fin 11) K) γ * gradP P c (hiEmb 3) *
        evalUnivar pn qn (solCoord P (cubeVertex c (loEmb 3))) * hsl
  · have hex_hi : ∃ k : Fin 4, hiEmb k = hiEmb j := ⟨j, rfl⟩
    have hch : Classical.choose hex_hi = j := hhi_inj (Classical.choose_spec hex_hi)
    have hG : G0 c (hiEmb j) = cj j := by simp [G0, hex_hi, hch]
    rw [hG]
    have hinj := aeval_cube_hi_injective hirr hMA hvars hGA hhi_inj hhi3 hhi_lo hhi0 hy7_0 c
    have hW3 : aeval (fun k ↦ cubeRestrict P c (hiEmb k)) (wronsk4 3 a b) ≠ 0 := fun h0 ↦
      hW3_ne (hinj (h0.trans (map_zero _).symm))
    have hrat := (face_coupled_gradP_ratios hirr hMA hvars hGA hlo_inj hhi_inj hlo7 hhi3 hhi_lo
      hdisj ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP c j).1
    have hmu_hi3 : mu (cubeVertex c (hiEmb 3)) ≠ 0 := hmu_ne _
    have hsl := hslope_eq (fun k ↦ cubeRestrict P c (hiEmb k)) hinj hmu_hi3 j
    dsimp only [lam, mu, cubeRestrict] at hrat hW3 hmu_hi3 hsl ⊢
    field_simp [hmu_hi3, hW3] at hsl ⊢
    refine mul_right_cancel₀ hW3 ?_
    linear_combination evalUnivar pn qn (solCoord P (cubeVertex c (hiEmb 3))) * hrat +
      gradP P c (hiEmb 3) * hsl

/-- **Shared Coupling-Ratio Lifting (`Face12` & `Face13`)**:
under the univariate-slope hypotheses, the face-coupling ratio
`R(c) = gradP P c (loEmb 3) * f(hi c 3) / (gradP P c (hiEmb 3) * f(lo c 3))`
is given on ALL 8 cubes `c : Fin 8` by evaluating a single 4-variable rational function
`R4 : RatF (Fin 4) K` at `lo c`, and `R4` satisfies `∂_j R4 = c_j * (f(u_j)/f(u_3)) * ∂_3 R4`! -/
theorem exists_couplingRatio4_of_univar_slopes [CharZero K]
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {loEmb hiEmb : Fin 4 → Fin 8}
    (hlo_inj : Function.Injective loEmb) (hhi_inj : Function.Injective hiEmb)
    (hlo7 : ∀ j : Fin 4, loEmb j ≠ 7)
    (hhi3 : hiEmb 3 = 7) (hhi_lo : ∀ j : Fin 4, j ≠ 3 → hiEmb j ≠ 7)
    (hhi0 : ∀ j : Fin 4, hiEmb j ≠ 0)
    (hdisj : ∀ j k : Fin 4, loEmb j ≠ hiEmb k)
    {a b : MvPolynomial (Fin 4) K}
    (ha : ∀ j : Fin 4, a.degreeOf j ≤ 1) (hb : ∀ j : Fin 4, b.degreeOf j ≤ 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hpd_all : ∀ j : Fin 4, pderivFrac j (toRat a / toRat b) ≠ 0)
    {p q r s κ : K} (hdet : p * s - q * r ≠ 0) (hκ0 : κ ≠ 0)
    (hP : C (p * s - q * r) * P =
      C κ * (rename loEmb a * (C p * rename hiEmb b - C r * rename hiEmb a) -
             rename loEmb b * (C s * rename hiEmb a - C q * rename hiEmb b)))
    {pn qn : Polynomial K} (hpn0 : pn ≠ 0) (hqn0 : qn ≠ 0)
    {c0 c1 c2 : K}
    (hp_eq : slope4 0 a b = algebraMap K (RatF (Fin 4) K) c0 *
      evalUnivar pn qn (toRat (X 0)) / evalUnivar pn qn (toRat (X 3)))
    (hq_eq : slope4 1 a b = algebraMap K (RatF (Fin 4) K) c1 *
      evalUnivar pn qn (toRat (X 1)) / evalUnivar pn qn (toRat (X 3)))
    (hr_eq : slope4 2 a b = algebraMap K (RatF (Fin 4) K) c2 *
      evalUnivar pn qn (toRat (X 2)) / evalUnivar pn qn (toRat (X 3))) :
    ∃ R4 : RatF (Fin 4) K,
      (∀ (c : Fin 8),
        let hinj := aeval_cube_lo_injective hirr hMA hvars
          ((genericAgree_iff (multiAffine_evalP hMA)).mp hGA).1 c hlo_inj hlo7
        gradP P c (loEmb 3) * evalUnivar pn qn (cubeRestrict P c (hiEmb 3)) =
          liftEval4to11 (fun k ↦ cubeRestrict P c (loEmb k)) hinj R4 *
            gradP P c (hiEmb 3) * evalUnivar pn qn (cubeRestrict P c (loEmb 3))) ∧
      (∀ j : Fin 4,
        pderivFrac j R4 * evalUnivar pn qn (toRat (X 3)) =
          algebraMap K (RatF (Fin 4) K) (![c0, c1, c2, 1] j) *
            evalUnivar pn qn (toRat (X j)) * pderivFrac 3 R4) := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  let cj : Fin 4 → K := ![c0, c1, c2, 1]
  have hcov : ∀ t : Fin 8, (∃ j : Fin 4, loEmb j = t) ∨ (∃ j : Fin 4, hiEmb j = t) := by
    intro t
    have hcard : (Finset.univ.image loEmb ∪ Finset.univ.image hiEmb).card = 8 := by
      rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ hlo_inj,
        Finset.card_image_of_injective _ hhi_inj]
      · simp
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hx2
        exact hdisj j k hk.symm
    have huniv : Finset.univ.image loEmb ∪ Finset.univ.image hiEmb = Finset.univ :=
      Finset.eq_univ_of_card _ (by simp [hcard])
    have hmem : t ∈ Finset.univ.image loEmb ∪ Finset.univ.image hiEmb := by
      rw [huniv]; exact Finset.mem_univ t
    rcases Finset.mem_union.mp hmem with h1 | h2
    · left; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h1; exact ⟨j, hj⟩
    · right; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2; exact ⟨j, hj⟩
  have hy7_0 : pderivFrac 0 (singleCubeCoord P 7) ≠ 0 := by
    rcases hcov 0 with ⟨j0, hj0⟩ | ⟨j0, hj0⟩
    · exact (singleCube_coupled_pderiv_lo hirr hMA hvars hGA hlo_inj hhi_inj hdisj hlo7 hhi3 hhi_lo
        ha hb ha0 hb0 hpd_all hdet hκ0 hP j0 0 hj0).1
    · exact absurd hj0 (hhi0 j0)
  have hf_ne : ∀ v : Fin 16, evalUnivar pn qn (solCoord P v) ≠ 0 := fun v ↦ by
    obtain ⟨u, hu⟩ := exists_pderivFrac_solCoord_ne_zero hirr hMA hvars hGA v
    exact evalUnivar_ne_zero_of_pderivFrac hu hpn0 hqn0
  have hW3_ne : wronsk4 3 a b ≠ 0 := wronsk4_ne_zero_of_pderivFrac hb0 (hpd_all 3)
  have hslope_eq : ∀ (v : Fin 4 → RatF (Fin 11) K)
      (hinj : Function.Injective (aeval (R := K) v).toRingHom)
      (hv3 : evalUnivar pn qn (v 3) ≠ 0) (j : Fin 4),
      aeval v (wronsk4 j a b) / aeval v (wronsk4 3 a b) =
        algebraMap K (RatF (Fin 11) K) (cj j) * evalUnivar pn qn (v j) / evalUnivar pn qn (v 3) := by
    intro v hinj hv3 j
    rw [← liftEval4to11_slope4 v hinj]
    match j with
    | 0 => rw [hp_eq, map_div₀, map_mul, AlgHom.commutes, liftEval4to11_evalUnivar, liftEval4to11_evalUnivar]; rfl
    | 1 => rw [hq_eq, map_div₀, map_mul, AlgHom.commutes, liftEval4to11_evalUnivar, liftEval4to11_evalUnivar]; rfl
    | 2 => rw [hr_eq, map_div₀, map_mul, AlgHom.commutes, liftEval4to11_evalUnivar, liftEval4to11_evalUnivar]; rfl
    | 3 =>
      have hW3 : aeval v (wronsk4 3 a b) ≠ 0 := fun h0 ↦ hW3_ne (hinj (h0.trans (map_zero _).symm))
      rw [liftEval4to11_slope4, div_self hW3]
      change 1 = algebraMap K (RatF (Fin 11) K) 1 * evalUnivar pn qn (v 3) / evalUnivar pn qn (v 3)
      rw [map_one, one_mul, div_self hv3]
  -- Work on lower cube `0`: `faceMap 0 : Fin 8 → Fin 11`, `solCoord P 11` is slot `7`.
  have hpd_init : ∀ (u w : Fin 11),
      pderivFrac u (solCoord P ⟨w.val, by omega⟩) = if w = u then 1 else 0 := fun u w ↦ by
    rw [solCoord_init, pderivFrac_toRat, pderiv_X, Pi.single_apply]
    split_ifs <;> simp [toRat_one, toRat_zero]
  have hcr0_ne7 : ∀ s : Fin 8, s ≠ 7 → cubeRestrict P 0 s = solCoord P ⟨(faceMap 0 s).val, by omega⟩ := by
    intro s hs; dsimp only [cubeRestrict]; congr 1
    fin_cases s <;> first | exact absurd rfl hs | rfl
  have hcr0_7 : cubeRestrict P 0 7 = solCoord P 11 := rfl
  have hpd_y11 : ∀ s : Fin 8, s ≠ 7 →
      pderivFrac (faceMap 0 s) (solCoord P 11) = -gradP P 0 s / gradP P 0 7 := by
    intro s hs
    have h0 := congrArg (pderivFrac (faceMap 0 s)) (aeval_cubeRestrict_eq_zero hMA hGA 0)
    rw [pderivFrac_zero, pderivFrac_aeval] at h0
    have hsum : ∑ t : Fin 8, gradP P 0 t * pderivFrac (faceMap 0 s) (cubeRestrict P 0 t) =
        gradP P 0 s + gradP P 0 7 * pderivFrac (faceMap 0 s) (solCoord P 11) := by
      have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin 8)))
        (f := fun t ↦ gradP P 0 t * pderivFrac (faceMap 0 s) (cubeRestrict P 0 t)) (a := 7) (Finset.mem_univ 7)
      rw [← hsplit, hcr0_7]
      have hrest : ∑ t ∈ Finset.univ.erase (7 : Fin 8),
          gradP P 0 t * pderivFrac (faceMap 0 s) (cubeRestrict P 0 t) = gradP P 0 s := by
        rw [Finset.sum_eq_single s]
        · rw [hcr0_ne7 s hs, hpd_init, if_pos rfl, mul_one]
        · intro t ht hts
          have ht7 : t ≠ 7 := (Finset.mem_erase.mp ht).1
          rw [hcr0_ne7 t ht7, hpd_init, if_neg (fun h ↦ hts (faceMap_injective 0 h)), mul_zero]
        · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩) hnot
      rw [hrest, add_comm]
    change ∑ t : Fin 8, gradP P 0 t * pderivFrac (faceMap 0 s) (cubeRestrict P 0 t) = 0 at h0
    rw [hsum] at h0
    have hg7 : gradP P 0 7 ≠ 0 := gradP_ne_zero hirr hMA hvars hGA 0 7
    field_simp [hg7]; linear_combination h0
  let R0 : RatF (Fin 11) K :=
    gradP P 0 (loEmb 3) * evalUnivar pn qn (solCoord P 11) /
      (gradP P 0 7 * evalUnivar pn qn (cubeRestrict P 0 (loEmb 3)))
  have hgrad0_hi : ∀ j : Fin 4, j ≠ 3 →
      pderivFrac (faceMap 0 (hiEmb j)) (solCoord P 11) =
        -algebraMap K (RatF (Fin 11) K) (cj j) *
          evalUnivar pn qn (cubeRestrict P 0 (hiEmb j)) / evalUnivar pn qn (solCoord P 11) := by
    intro j hj3
    rw [hpd_y11 (hiEmb j) (hhi_lo j hj3)]
    have hrat := (face_coupled_gradP_ratios hirr hMA hvars hGA hlo_inj hhi_inj hlo7 hhi3 hhi_lo
      hdisj ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP 0 j).1
    have hinj := aeval_cube_hi_injective hirr hMA hvars hGA hhi_inj hhi3 hhi_lo hhi0 hy7_0 0
    have hW3 : aeval (fun k ↦ cubeRestrict P 0 (hiEmb k)) (wronsk4 3 a b) ≠ 0 := fun h0 ↦
      hW3_ne (hinj (h0.trans (map_zero _).symm))
    have hf11 : evalUnivar pn qn (solCoord P 11) ≠ 0 := hf_ne 11
    have hsl := hslope_eq (fun k ↦ cubeRestrict P 0 (hiEmb k)) hinj (by rw [hhi3]; exact hf11) j
    have hg7 : gradP P 0 7 ≠ 0 := gradP_ne_zero hirr hMA hvars hGA 0 7
    rw [hhi3] at hrat hsl
    rw [hcr0_7] at hsl
    field_simp [hg7, hf11, hW3] at hsl ⊢
    refine mul_right_cancel₀ hW3 ?_
    linear_combination -evalUnivar pn qn (solCoord P 11) * hrat - gradP P 0 7 * hsl
  have hgrad0_lo : ∀ j : Fin 4,
      pderivFrac (faceMap 0 (loEmb j)) (solCoord P 11) =
        -R0 * algebraMap K (RatF (Fin 11) K) (cj j) *
          evalUnivar pn qn (cubeRestrict P 0 (loEmb j)) / evalUnivar pn qn (solCoord P 11) := by
    intro j
    rw [hpd_y11 (loEmb j) (hlo7 j)]
    have hrat := (face_coupled_gradP_ratios hirr hMA hvars hGA hlo_inj hhi_inj hlo7 hhi3 hhi_lo
      hdisj ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP 0 j).2
    have hinj := aeval_cube_lo_injective hirr hMA hvars hreg 0 hlo_inj hlo7
    have hW3 : aeval (fun k ↦ cubeRestrict P 0 (loEmb k)) (wronsk4 3 a b) ≠ 0 :=
      aeval_cube_lo_ne_zero hirr hMA hvars hreg 0 hlo_inj hlo7 hW3_ne
    have hfl3 : evalUnivar pn qn (cubeRestrict P 0 (loEmb 3)) ≠ 0 := hf_ne _
    have hf11 : evalUnivar pn qn (solCoord P 11) ≠ 0 := hf_ne 11
    have hsl := hslope_eq (fun k ↦ cubeRestrict P 0 (loEmb k)) hinj hfl3 j
    have hg7 : gradP P 0 7 ≠ 0 := gradP_ne_zero hirr hMA hvars hGA 0 7
    dsimp only [R0]
    field_simp [hg7, hf11, hfl3, hW3] at hsl ⊢
    refine mul_right_cancel₀ hW3 ?_
    linear_combination -evalUnivar pn qn (cubeRestrict P 0 (loEmb 3)) * hrat - gradP P 0 (loEmb 3) * hsl
  -- `R0` is free of `faceMap 0 (hiEmb j)` (`j ≠ 3`) and of all `u ∉ range (faceMap 0)`!
  have hR0_hi_free : ∀ j : Fin 4, j ≠ 3 → pderivFrac (faceMap 0 (hiEmb j)) R0 = 0 := by
    intro j hj3
    set u := faceMap 0 (hiEmb j)
    set v := faceMap 0 (loEmb 3)
    have huv : u ≠ v := fun h ↦ hdisj 3 j (faceMap_injective 0 h).symm
    have hcomm := pderivFrac_comm u v (solCoord P 11)
    have hdu := hgrad0_hi j hj3
    have hdv := hgrad0_lo 3
    have hcj3 : cj 3 = 1 := rfl
    rw [hcj3, map_one, mul_one] at hdv
    rw [hdu, hdv] at hcomm
    have hfu_v : pderivFrac v (evalUnivar pn qn (cubeRestrict P 0 (hiEmb j))) = 0 := by
      rw [pderivFrac_evalUnivar, hcr0_ne7 _ (hhi_lo j hj3), hpd_init, if_neg huv, mul_zero]
    have hfv_u : pderivFrac u (evalUnivar pn qn (cubeRestrict P 0 (loEmb 3))) = 0 := by
      rw [pderivFrac_evalUnivar, hcr0_ne7 _ (hlo7 3), hpd_init, if_neg huv.symm, mul_zero]
    have hf11 : evalUnivar pn qn (solCoord P 11) ≠ 0 := hf_ne 11
    have hfv : evalUnivar pn qn (cubeRestrict P 0 (loEmb 3)) ≠ 0 := hf_ne _
    have haux : ∀ R0' : RatF (Fin 11) K,
        pderivFrac v (solCoord P 11) = -R0' * evalUnivar pn qn (cubeRestrict P 0 (loEmb 3)) / evalUnivar pn qn (solCoord P 11) →
        pderivFrac u (-R0' * evalUnivar pn qn (cubeRestrict P 0 (loEmb 3)) / evalUnivar pn qn (solCoord P 11)) =
        pderivFrac v (-algebraMap K (RatF (Fin 11) K) (cj j) * evalUnivar pn qn (cubeRestrict P 0 (hiEmb j)) / evalUnivar pn qn (solCoord P 11)) →
        pderivFrac u R0' = 0 := fun R0' hdv' hcomm' ↦ by
      rw [pderivFrac_div, pderivFrac_mul, pderivFrac_neg, hfv_u, mul_zero, add_zero,
        pderivFrac_div, pderivFrac_mul, pderivFrac_neg, pderivFrac_C, hfu_v,
        pderivFrac_evalUnivar u, pderivFrac_evalUnivar v, hdu, hdv'] at hcomm'
      field_simp [hf11] at hcomm'
      have hnum : pderivFrac u R0' * evalUnivar pn qn (cubeRestrict P 0 (loEmb 3)) *
          evalUnivar pn qn (solCoord P 11) ^ 2 = 0 := by linear_combination -hcomm'
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hnum).resolve_right (pow_ne_zero 2 hf11))).resolve_right hfv
    exact haux R0 hdv hcomm
  have hR0_lo_rel : ∀ j : Fin 4, j ≠ 3 →
      pderivFrac (faceMap 0 (loEmb j)) R0 * evalUnivar pn qn (cubeRestrict P 0 (loEmb 3)) =
        algebraMap K (RatF (Fin 11) K) (cj j) * evalUnivar pn qn (cubeRestrict P 0 (loEmb j)) *
          pderivFrac (faceMap 0 (loEmb 3)) R0 := by
    intro j hj3
    set u := faceMap 0 (loEmb j)
    set v := faceMap 0 (loEmb 3)
    have huv : u ≠ v := fun h ↦ hj3 (hlo_inj (faceMap_injective 0 h))
    have hcomm := pderivFrac_comm u v (solCoord P 11)
    have hdu := hgrad0_lo j
    have hdv := hgrad0_lo 3
    have hcj3 : cj 3 = 1 := rfl
    rw [hcj3, map_one, mul_one] at hdv
    rw [hdu, hdv] at hcomm
    have hfu_v : pderivFrac v (evalUnivar pn qn (cubeRestrict P 0 (loEmb j))) = 0 := by
      rw [pderivFrac_evalUnivar, hcr0_ne7 _ (hlo7 j), hpd_init, if_neg huv, mul_zero]
    have hfv_u : pderivFrac u (evalUnivar pn qn (cubeRestrict P 0 (loEmb 3))) = 0 := by
      rw [pderivFrac_evalUnivar, hcr0_ne7 _ (hlo7 3), hpd_init, if_neg huv.symm, mul_zero]
    have hf11 : evalUnivar pn qn (solCoord P 11) ≠ 0 := hf_ne 11
    have haux : ∀ R0' : RatF (Fin 11) K,
        pderivFrac u (solCoord P 11) = -R0' * algebraMap K (RatF (Fin 11) K) (cj j) * evalUnivar pn qn (cubeRestrict P 0 (loEmb j)) / evalUnivar pn qn (solCoord P 11) →
        pderivFrac v (solCoord P 11) = -R0' * evalUnivar pn qn (cubeRestrict P 0 (loEmb 3)) / evalUnivar pn qn (solCoord P 11) →
        pderivFrac u (-R0' * evalUnivar pn qn (cubeRestrict P 0 (loEmb 3)) / evalUnivar pn qn (solCoord P 11)) =
        pderivFrac v (-R0' * algebraMap K (RatF (Fin 11) K) (cj j) * evalUnivar pn qn (cubeRestrict P 0 (loEmb j)) / evalUnivar pn qn (solCoord P 11)) →
        pderivFrac u R0' * evalUnivar pn qn (cubeRestrict P 0 (loEmb 3)) =
          algebraMap K (RatF (Fin 11) K) (cj j) * evalUnivar pn qn (cubeRestrict P 0 (loEmb j)) * pderivFrac v R0' := fun R0' hdu' hdv' hcomm' ↦ by
      rw [pderivFrac_div, pderivFrac_mul, pderivFrac_neg, hfv_u, mul_zero, add_zero,
        pderivFrac_div, pderivFrac_mul, pderivFrac_mul, pderivFrac_neg, pderivFrac_C, hfu_v,
        pderivFrac_evalUnivar u, pderivFrac_evalUnivar v, hdu', hdv'] at hcomm'
      field_simp [hf11] at hcomm'
      refine mul_right_cancel₀ (pow_ne_zero 2 hf11) ?_
      linear_combination -hcomm'
    exact haux R0 hdu hdv hcomm
  have hR0_out_free : ∀ u : Fin 11, (∀ s : Fin 8, s ≠ 7 → faceMap 0 s ≠ u) → pderivFrac u R0 = 0 := by
    intro u hu
    have hcr_free : ∀ t : Fin 8, pderivFrac u (cubeRestrict P 0 t) = 0 := fun t ↦ by
      by_cases ht7 : t = 7
      · subst ht7; exact pderivFrac_solCoord_lower_eq_zero hreg u 0 hu
      · rw [hcr0_ne7 t ht7, hpd_init, if_neg (hu t ht7)]
    have hgrad_free : ∀ t : Fin 8, pderivFrac u (gradP P 0 t) = 0 := fun t ↦ by
      dsimp only [gradP]; rw [pderivFrac_aeval]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [hcr_free k, mul_zero]
    dsimp only [R0]
    rw [pderivFrac_div, pderivFrac_mul, pderivFrac_mul, hgrad_free, hgrad_free,
      pderivFrac_evalUnivar, pderivFrac_evalUnivar, hcr_free (loEmb 3),
      show pderivFrac u (solCoord P 11) = 0 from hcr_free 7]
    ring
  -- Express `R0` in the 4 variables `S := Finset.univ.image (fun j ↦ faceMap 0 (loEmb j))`!
  let S : Finset (Fin 11) := Finset.univ.image (fun j : Fin 4 ↦ faceMap 0 (loEmb j))
  have hR0_free : ∀ u : Fin 11, u ∉ S → pderivFrac u R0 = 0 := by
    intro u hu
    by_cases hex : ∃ s : Fin 8, s ≠ 7 ∧ faceMap 0 s = u
    · obtain ⟨s, hs7, rfl⟩ := hex
      rcases hcov s with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact absurd (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩) hu
      · exact hR0_hi_free j (fun h ↦ hs7 (h ▸ hhi3))
    · push_neg at hex
      exact hR0_out_free u hex
  obtain ⟨num11, den11, hden11_ne, -, hnum11_v, hden11_v, hR0_eq⟩ :=
    exists_vars_subset_of_pderivFrac_eq_zero (S := S) hR0_free
  -- Pull `num11, den11` back to `MvPolynomial (Fin 4) K` via `j ↦ faceMap 0 (loEmb j)`!
  let emb11 : Fin 4 → Fin 11 := fun j ↦ faceMap 0 (loEmb j)
  have hemb11_inj : Function.Injective emb11 := (faceMap_injective 0).comp hlo_inj
  classical
  let inv11 : Fin 11 → Fin 4 := fun u ↦
    if h : ∃ j : Fin 4, emb11 j = u then Classical.choose h else 0
  have hinv11_emb : ∀ j : Fin 4, inv11 (emb11 j) = j := fun j ↦ by
    have hex : ∃ k : Fin 4, emb11 k = emb11 j := ⟨j, rfl⟩
    simp only [inv11, dif_pos hex]
    exact hemb11_inj (Classical.choose_spec hex)
  have hpull : ∀ q : MvPolynomial (Fin 11) K, q.vars ⊆ S → rename emb11 (rename inv11 q) = q := by
    intro q hqv
    rw [rename_rename]
    have hsub : q ∈ supported K (↑S : Set (Fin 11)) := mem_supported.mpr (by exact_mod_cast hqv)
    rw [supported_eq_adjoin_X] at hsub
    refine Algebra.adjoin_induction (p := fun r _ ↦ rename (emb11 ∘ inv11) r = r) ?_ ?_ ?_ ?_ hsub
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (by exact_mod_cast hu)
      change rename (emb11 ∘ inv11) (X (emb11 j)) = X (emb11 j)
      rw [rename_X, Function.comp_apply, hinv11_emb]
    · intro c; simp [MvPolynomial.algebraMap_eq]
    · intro x y _ _ hx hy; rw [map_add, hx, hy]
    · intro x y _ _ hx hy; rw [map_mul, hx, hy]
  let num4 : MvPolynomial (Fin 4) K := rename inv11 num11
  let den4 : MvPolynomial (Fin 4) K := rename inv11 den11
  have hden4_ne : den4 ≠ 0 := fun h0 ↦ hden11_ne (by
    rw [← hpull den11 hden11_v]; change rename emb11 den4 = 0; rw [h0, map_zero])
  let R4 : RatF (Fin 4) K := toRat num4 / toRat den4
  have haeval_lo0 : ∀ q : MvPolynomial (Fin 4) K,
      aeval (fun k ↦ cubeRestrict P 0 (loEmb k)) q = toRat (rename emb11 q) := fun q ↦ by
    rw [toRat_rename]
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | mul_X x k ih =>
      simp only [map_mul, aeval_X, ih, hcr0_ne7 (loEmb k) (hlo7 k), solCoord_init]
      rfl
  have hR0_lift : R0 = liftEval4to11 (fun k ↦ cubeRestrict P 0 (loEmb k))
      (aeval_cube_lo_injective hirr hMA hvars hreg 0 hlo_inj hlo7) R4 := by
    dsimp only [R4]
    rw [map_div₀, liftEval4to11_toRat, liftEval4to11_toRat, haeval_lo0, haeval_lo0,
      hpull num11 hnum11_v, hpull den11 hden11_v, hR0_eq]
  -- Lift the identity `R0 = aeval (lo 0) num4 / aeval (lo 0) den4` to ALL 8 cubes via `P ∣ Q`!
  let Qpoly : MvPolynomial (Fin 8) K :=
    pderiv (loEmb 3) P * Polynomial.aeval (X 7) pn * Polynomial.aeval (X (loEmb 3)) qn * rename loEmb den4 -
    pderiv 7 P * Polynomial.aeval (X (loEmb 3)) pn * Polynomial.aeval (X 7) qn * rename loEmb num4
  have hae_poly : ∀ (p0 : Polynomial K) (s : Fin 8) (c : Fin 8),
      aeval (cubeRestrict P c) (Polynomial.aeval (X s : MvPolynomial (Fin 8) K) p0) =
        Polynomial.aeval (cubeRestrict P c s) p0 := fun p0 s c ↦ by
    induction p0 using Polynomial.induction_on' with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | monomial n a =>
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul, AlgHom.commutes, map_pow, aeval_X]
  have hQ0 : aeval (cubeRestrict P 0) Qpoly = 0 := by
    dsimp only [Qpoly]
    simp only [map_sub, map_mul, hae_poly, ← aeval_face_eq_rename]
    change gradP P 0 (loEmb 3) * Polynomial.aeval (solCoord P 11) pn *
        Polynomial.aeval (cubeRestrict P 0 (loEmb 3)) qn *
        aeval (fun k ↦ cubeRestrict P 0 (loEmb k)) den4 -
      gradP P 0 7 * Polynomial.aeval (cubeRestrict P 0 (loEmb 3)) pn *
        Polynomial.aeval (solCoord P 11) qn *
        aeval (fun k ↦ cubeRestrict P 0 (loEmb k)) num4 = 0
    have hq11 : Polynomial.aeval (solCoord P 11) qn ≠ 0 :=
      poly_aeval_ne_zero_of_pderivFrac (exists_pderivFrac_solCoord_ne_zero hirr hMA hvars hGA 11).choose_spec hqn0
    have hql3 : Polynomial.aeval (cubeRestrict P 0 (loEmb 3)) qn ≠ 0 :=
      poly_aeval_ne_zero_of_pderivFrac (exists_pderivFrac_solCoord_ne_zero hirr hMA hvars hGA _).choose_spec hqn0
    have hpl3 : Polynomial.aeval (cubeRestrict P 0 (loEmb 3)) pn ≠ 0 :=
      poly_aeval_ne_zero_of_pderivFrac (exists_pderivFrac_solCoord_ne_zero hirr hMA hvars hGA _).choose_spec hpn0
    have hden0 : aeval (fun k ↦ cubeRestrict P 0 (loEmb k)) den4 ≠ 0 :=
      aeval_cube_lo_ne_zero hirr hMA hvars hreg 0 hlo_inj hlo7 hden4_ne
    have hg7 : gradP P 0 7 ≠ 0 := gradP_ne_zero hirr hMA hvars hGA 0 7
    have hEq := hR0_lift
    dsimp only [R0, R4] at hEq
    rw [map_div₀, liftEval4to11_toRat, liftEval4to11_toRat] at hEq
    unfold evalUnivar at hEq
    field_simp [hg7, hq11, hql3, hpl3, hden0] at hEq
    linear_combination hEq
  have hdvd : P ∣ Qpoly :=
    dvd_of_aeval_cubeRestrict_lower_zero hirr hMA (by rw [hvars]; exact Finset.mem_univ 7) hreg 0 hQ0
  refine ⟨R4, fun c ↦ ?_, fun j ↦ ?_⟩
  · intro hinj
    obtain ⟨U, hU⟩ := hdvd
    have hQc : aeval (cubeRestrict P c) Qpoly = 0 := by
      rw [hU, map_mul, aeval_cubeRestrict_eq_zero hMA hGA c, zero_mul]
    dsimp only [Qpoly] at hQc
    simp only [map_sub, map_mul, hae_poly, ← aeval_face_eq_rename] at hQc
    have hqc7 : Polynomial.aeval (cubeRestrict P c 7) qn ≠ 0 :=
      poly_aeval_ne_zero_of_pderivFrac (exists_pderivFrac_solCoord_ne_zero hirr hMA hvars hGA _).choose_spec hqn0
    have hqcl3 : Polynomial.aeval (cubeRestrict P c (loEmb 3)) qn ≠ 0 :=
      poly_aeval_ne_zero_of_pderivFrac (exists_pderivFrac_solCoord_ne_zero hirr hMA hvars hGA _).choose_spec hqn0
    have hden_c : aeval (fun k ↦ cubeRestrict P c (loEmb k)) den4 ≠ 0 :=
      aeval_cube_lo_ne_zero hirr hMA hvars hreg c hlo_inj hlo7 hden4_ne
    dsimp only [R4]
    rw [map_div₀, liftEval4to11_toRat, liftEval4to11_toRat, hhi3]
    unfold evalUnivar
    field_simp [hqc7, hqcl3, hden_c]
    dsimp only [gradP]
    linear_combination hQc
  · by_cases hj3 : j = 3
    · subst hj3; change _ = algebraMap K _ 1 * _ * _; rw [map_one, one_mul, mul_comm]
    · have hinj0 := aeval_cube_lo_injective hirr hMA hvars hreg 0 hlo_inj hlo7
      have hrel := hR0_lo_rel j hj3
      have hpd_lo0 : ∀ k : Fin 4,
          pderivFrac (faceMap 0 (loEmb k)) R0 =
            liftEval4to11 (fun t ↦ cubeRestrict P 0 (loEmb t)) hinj0 (pderivFrac k R4) := fun k ↦ by
        rw [hR0_lift, pderivFrac_liftEval4to11, Finset.sum_eq_single k]
        · rw [hcr0_ne7 (loEmb k) (hlo7 k), hpd_init, if_pos rfl, mul_one]
        · intro t _ htk
          rw [hcr0_ne7 (loEmb t) (hlo7 t), hpd_init,
            if_neg (fun h ↦ htk (hlo_inj (faceMap_injective 0 h))), mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ k) hnot
      rw [hpd_lo0 j, hpd_lo0 3] at hrel
      refine liftEval4to11_injective (fun t ↦ cubeRestrict P 0 (loEmb t)) hinj0 ?_
      rw [map_mul, map_mul, map_mul, AlgHom.commutes, liftEval4to11_evalUnivar, liftEval4to11_evalUnivar]
      exact hrel

/-- **Shared Universal Bridge from Univariate Slopes + `R(3) = R(4)` to `ZeroFirstOrderType P`**:
used in 10 lines by BOTH `FaceRank2_13` (`u = 7`, `k_lo = 2`, `ℓ_kill = 1`) and
`FaceRank2_12` (`u = 5`, `k_lo = 1`, `ℓ_kill = 0`)! -/
theorem zeroFirstOrderType_of_univar_slopes_and_R3_eq_R4 [CharZero K]
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {loEmb hiEmb : Fin 4 → Fin 8}
    (hlo_inj : Function.Injective loEmb) (hhi_inj : Function.Injective hiEmb)
    (hlo7 : ∀ j : Fin 4, loEmb j ≠ 7)
    (hhi3 : hiEmb 3 = 7) (hhi_lo : ∀ j : Fin 4, j ≠ 3 → hiEmb j ≠ 7)
    (hhi0 : ∀ j : Fin 4, hiEmb j ≠ 0)
    (hdisj : ∀ j k : Fin 4, loEmb j ≠ hiEmb k)
    {a b : MvPolynomial (Fin 4) K}
    (ha : ∀ j : Fin 4, a.degreeOf j ≤ 1) (hb : ∀ j : Fin 4, b.degreeOf j ≤ 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hpd_all : ∀ j : Fin 4, pderivFrac j (toRat a / toRat b) ≠ 0)
    {p q r s κ : K} (hdet : p * s - q * r ≠ 0) (hκ0 : κ ≠ 0)
    (hP : C (p * s - q * r) * P =
      C κ * (rename loEmb a * (C p * rename hiEmb b - C r * rename hiEmb a) -
             rename loEmb b * (C s * rename hiEmb a - C q * rename hiEmb b)))
    {pn qn : Polynomial K} (hpn0 : pn ≠ 0) (hqn0 : qn ≠ 0)
    {c0 c1 c2 : K}
    (hp_eq : slope4 0 a b = algebraMap K (RatF (Fin 4) K) c0 *
      evalUnivar pn qn (toRat (X 0)) / evalUnivar pn qn (toRat (X 3)))
    (hq_eq : slope4 1 a b = algebraMap K (RatF (Fin 4) K) c1 *
      evalUnivar pn qn (toRat (X 1)) / evalUnivar pn qn (toRat (X 3)))
    (hr_eq : slope4 2 a b = algebraMap K (RatF (Fin 4) K) c2 *
      evalUnivar pn qn (toRat (X 2)) / evalUnivar pn qn (toRat (X 3)))
    (hR34 : ∀ R4 : RatF (Fin 4) K,
      (∀ (c : Fin 8),
        let hinj := aeval_cube_lo_injective hirr hMA hvars
          ((genericAgree_iff (multiAffine_evalP hMA)).mp hGA).1 c hlo_inj hlo7
        gradP P c (loEmb 3) * evalUnivar pn qn (cubeRestrict P c (hiEmb 3)) =
          liftEval4to11 (fun k ↦ cubeRestrict P c (loEmb k)) hinj R4 *
            gradP P c (hiEmb 3) * evalUnivar pn qn (cubeRestrict P c (loEmb 3))) →
      liftEval4to11 (fun k ↦ cubeRestrict P 3 (loEmb k))
        (aeval_cube_lo_injective hirr hMA hvars ((genericAgree_iff (multiAffine_evalP hMA)).mp hGA).1 3 hlo_inj hlo7) R4 =
      liftEval4to11 (fun k ↦ cubeRestrict P 4 (loEmb k))
        (aeval_cube_lo_injective hirr hMA hvars ((genericAgree_iff (multiAffine_evalP hMA)).mp hGA).1 4 hlo_inj hlo7) R4)
    (u : Fin 11) (k_lo : Fin 4) (ℓ_kill : Fin 4)
    (hk3 : k_lo ≠ 3)
    (hlo3_free : ∀ j : Fin 4, pderivFrac u (cubeRestrict P 3 (loEmb j)) = 0)
    (hlo4_k : pderivFrac u (cubeRestrict P 4 (loEmb k_lo)) = 1)
    (hlo4_other : ∀ j : Fin 4, j ≠ k_lo → j ≠ 3 → pderivFrac u (cubeRestrict P 4 (loEmb j)) = 0)
    (hlo4_u : cubeRestrict P 4 (loEmb k_lo) = solCoord P ⟨u.val, by omega⟩)
    (hlo4_3 : cubeRestrict P 4 (loEmb 3) = solCoord P ⟨11 + ℓ_kill.val, by omega⟩)
    (hlo_kill_3 : cubeRestrict P ⟨ℓ_kill.val, by omega⟩ (loEmb 3) = solCoord P ⟨u.val, by omega⟩)
    (hlo_kill_slot : faceMap ℓ_kill (loEmb 3) = u) :
    ZeroFirstOrderType P := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  obtain ⟨R4, hRc, hR4_pd⟩ := exists_couplingRatio4_of_univar_slopes hirr hMA hvars hGA
    hlo_inj hhi_inj hlo7 hhi3 hhi_lo hhi0 hdisj ha hb ha0 hb0 hpd_all hdet hκ0 hP
    hpn0 hqn0 hp_eq hq_eq hr_eq
  have hEq34 := hR34 R4 hRc
  have hinj3 := aeval_cube_lo_injective hirr hMA hvars hreg 3 hlo_inj hlo7
  have hinj4 := aeval_cube_lo_injective hirr hMA hvars hreg 4 hlo_inj hlo7
  have hinjL := aeval_cube_lo_injective hirr hMA hvars hreg ⟨ℓ_kill.val, by omega⟩ hlo_inj hlo7
  -- Differentiate `hEq34` wrt `u`:
  have hdu := congrArg (pderivFrac u) hEq34
  rw [pderivFrac_liftEval4to11, pderivFrac_liftEval4to11] at hdu
  have hlhs0 : ∑ j : Fin 4, liftEval4to11 (fun k ↦ cubeRestrict P 3 (loEmb k)) hinj3 (pderivFrac j R4) *
      pderivFrac u (cubeRestrict P 3 (loEmb j)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hlo3_free j, mul_zero]
  rw [hlhs0] at hdu
  have hrhs_eq : ∑ j : Fin 4, liftEval4to11 (fun k ↦ cubeRestrict P 4 (loEmb k)) hinj4 (pderivFrac j R4) *
      pderivFrac u (cubeRestrict P 4 (loEmb j)) =
      liftEval4to11 (fun k ↦ cubeRestrict P 4 (loEmb k)) hinj4 (pderivFrac k_lo R4) +
      liftEval4to11 (fun k ↦ cubeRestrict P 4 (loEmb k)) hinj4 (pderivFrac 3 R4) *
        pderivFrac u (cubeRestrict P 4 (loEmb 3)) := by
    have hs1 := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin 4)))
      (f := fun j ↦ liftEval4to11 (fun k ↦ cubeRestrict P 4 (loEmb k)) hinj4 (pderivFrac j R4) *
        pderivFrac u (cubeRestrict P 4 (loEmb j))) (a := 3) (Finset.mem_univ 3)
    rw [← hs1]
    have hrest : ∑ j ∈ Finset.univ.erase (3 : Fin 4),
        liftEval4to11 (fun k ↦ cubeRestrict P 4 (loEmb k)) hinj4 (pderivFrac j R4) *
          pderivFrac u (cubeRestrict P 4 (loEmb j)) =
        liftEval4to11 (fun k ↦ cubeRestrict P 4 (loEmb k)) hinj4 (pderivFrac k_lo R4) := by
      rw [Finset.sum_eq_single k_lo]
      · rw [hlo4_k, mul_one]
      · intro j hj hjk
        rw [hlo4_other j hjk (Finset.mem_erase.mp hj).1, mul_zero]
      · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hk3, Finset.mem_univ k_lo⟩) hnot
    rw [hrest, add_comm]
  rw [hrhs_eq] at hdu
  -- Compute `pderivFrac u (solCoord P (11 + ℓ_kill))` from lower cube `ℓ_kill`:
  have hpd_kill : pderivFrac u (solCoord P ⟨11 + ℓ_kill.val, by omega⟩) =
      -liftEval4to11 (fun k ↦ cubeRestrict P ⟨ℓ_kill.val, by omega⟩ (loEmb k)) hinjL R4 *
        evalUnivar pn qn (solCoord P ⟨u.val, by omega⟩) /
        evalUnivar pn qn (solCoord P ⟨11 + ℓ_kill.val, by omega⟩) := by
    have h0 := congrArg (pderivFrac u) (aeval_cubeRestrict_eq_zero hMA hGA ⟨ℓ_kill.val, by omega⟩)
    rw [pderivFrac_zero, pderivFrac_aeval] at h0
    have hpd_init : ∀ w : Fin 11, pderivFrac u (solCoord P ⟨w.val, by omega⟩) = if w = u then 1 else 0 := fun w ↦ by
      rw [solCoord_init, pderivFrac_toRat, pderiv_X, Pi.single_apply]
      split_ifs <;> simp [toRat_one, toRat_zero]
    have hcrL_ne7 : ∀ s : Fin 8, s ≠ 7 →
        cubeRestrict P ⟨ℓ_kill.val, by omega⟩ s = solCoord P ⟨(faceMap ℓ_kill s).val, by omega⟩ := fun s hs ↦ by
      dsimp only [cubeRestrict]; congr 1
      fin_cases ℓ_kill <;> fin_cases s <;> first | exact absurd rfl hs | rfl
    have hcrL_7 : cubeRestrict P ⟨ℓ_kill.val, by omega⟩ 7 = solCoord P ⟨11 + ℓ_kill.val, by omega⟩ := by
      dsimp only [cubeRestrict]; congr 1; fin_cases ℓ_kill <;> rfl
    have hsum : ∑ t : Fin 8, gradP P ⟨ℓ_kill.val, by omega⟩ t *
        pderivFrac u (cubeRestrict P ⟨ℓ_kill.val, by omega⟩ t) =
        gradP P ⟨ℓ_kill.val, by omega⟩ (loEmb 3) +
        gradP P ⟨ℓ_kill.val, by omega⟩ 7 * pderivFrac u (solCoord P ⟨11 + ℓ_kill.val, by omega⟩) := by
      have hs := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin 8)))
        (f := fun t ↦ gradP P ⟨ℓ_kill.val, by omega⟩ t * pderivFrac u (cubeRestrict P ⟨ℓ_kill.val, by omega⟩ t))
        (a := 7) (Finset.mem_univ 7)
      rw [← hs, hcrL_7]
      have hrest : ∑ t ∈ Finset.univ.erase (7 : Fin 8),
          gradP P ⟨ℓ_kill.val, by omega⟩ t * pderivFrac u (cubeRestrict P ⟨ℓ_kill.val, by omega⟩ t) =
          gradP P ⟨ℓ_kill.val, by omega⟩ (loEmb 3) := by
        rw [Finset.sum_eq_single (loEmb 3)]
        · rw [hcrL_ne7 _ (hlo7 3), hpd_init, if_pos hlo_kill_slot, mul_one]
        · intro t ht htl
          rw [hcrL_ne7 t (Finset.mem_erase.mp ht).1, hpd_init,
            if_neg (fun h ↦ htl (faceMap_injective ℓ_kill (h.trans hlo_kill_slot.symm))), mul_zero]
        · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hlo7 3, Finset.mem_univ _⟩) hnot
      rw [hrest, add_comm]
    change ∑ t : Fin 8, gradP P ⟨ℓ_kill.val, by omega⟩ t *
      pderivFrac u (cubeRestrict P ⟨ℓ_kill.val, by omega⟩ t) = 0 at h0
    rw [hsum] at h0
    have hRL := hRc ⟨ℓ_kill.val, by omega⟩
    rw [hhi3, hcrL_7, hlo_kill_3] at hRL
    have hg7 : gradP P ⟨ℓ_kill.val, by omega⟩ 7 ≠ 0 := gradP_ne_zero hirr hMA hvars hGA _ 7
    have hfL : evalUnivar pn qn (solCoord P ⟨11 + ℓ_kill.val, by omega⟩) ≠ 0 :=
      evalUnivar_ne_zero_of_pderivFrac (exists_pderivFrac_solCoord_ne_zero hirr hMA hvars hGA _).choose_spec hpn0 hqn0
    field_simp [hg7, hfL]
    refine mul_left_cancel₀ hg7 ?_
    linear_combination evalUnivar pn qn (solCoord P ⟨11 + ℓ_kill.val, by omega⟩) * h0 - hRL
  -- Substitute `hR4_pd k_lo` and `hpd_kill` into `hdu`!
  have hrel4 := congrArg (liftEval4to11 (fun k ↦ cubeRestrict P 4 (loEmb k)) hinj4) (hR4_pd k_lo)
  rw [map_mul, map_mul, map_mul, AlgHom.commutes, liftEval4to11_evalUnivar, liftEval4to11_evalUnivar,
    hlo4_u, hlo4_3] at hrel4
  have hf_u : evalUnivar pn qn (solCoord P ⟨u.val, by omega⟩) ≠ 0 :=
    evalUnivar_ne_zero_of_pderivFrac (exists_pderivFrac_solCoord_ne_zero hirr hMA hvars hGA _).choose_spec hpn0 hqn0
  have hf_L : evalUnivar pn qn (solCoord P ⟨11 + ℓ_kill.val, by omega⟩) ≠ 0 :=
    evalUnivar_ne_zero_of_pderivFrac (exists_pderivFrac_solCoord_ne_zero hirr hMA hvars hGA _).choose_spec hpn0 hqn0
  rw [hlo4_3, hpd_kill] at hdu
  have hprod : liftEval4to11 (fun k ↦ cubeRestrict P 4 (loEmb k)) hinj4 (pderivFrac 3 R4) *
      (algebraMap K (RatF (Fin 11) K) (![c0, c1, c2, 1] k_lo) -
        liftEval4to11 (fun k ↦ cubeRestrict P ⟨ℓ_kill.val, by omega⟩ (loEmb k)) hinjL R4) *
      evalUnivar pn qn (solCoord P ⟨u.val, by omega⟩) = 0 := by
    field_simp [hf_L] at hdu
    linear_combination -hrel4 - hdu
  have hconst_R4 : ∃ γ : K, R4 = algebraMap K (RatF (Fin 4) K) γ := by
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hf_u) with hpd3_0 | hRL_c
    · have h3 : pderivFrac 3 R4 = 0 := liftEval4to11_injective _ hinj4 (hpd3_0.trans (map_zero _).symm)
      have hall0 : ∀ j : Fin 4, pderivFrac j R4 = 0 := fun j ↦ by
        have hj := hR4_pd j
        rw [h3, mul_zero] at hj
        have hf3 : evalUnivar pn qn (toRat (X 3 : MvPolynomial (Fin 4) K)) ≠ 0 :=
          evalUnivar_ne_zero_of_pderivFrac (u := 3)
            (by rw [pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one]; exact one_ne_zero) hpn0 hqn0
        exact (mul_eq_zero.mp hj).resolve_right hf3
      exact exists_const_of_pderivFrac_eq_zero hall0
    · refine ⟨![c0, c1, c2, 1] k_lo, liftEval4to11_injective _ hinjL ?_⟩
      rw [AlgHom.commutes]; exact (sub_eq_zero.mp hRL_c).symm
  obtain ⟨γ, rfl⟩ := hconst_R4
  refine zeroFirstOrderType_of_const_coupling_ratio hirr hMA hvars hGA hlo_inj hhi_inj hlo7 hhi3 hhi_lo
    hhi0 hdisj ha hb ha0 hb0 hpd_all hdet hκ0 hP hpn0 hqn0 hp_eq hq_eq hr_eq (γ := γ) (fun c ↦ ?_)
  have h := hRc c
  dsimp only at h
  rw [AlgHom.commutes] at h
  exact h


end

end IntegrableSystems.CubeType.O2DirectPhase3
