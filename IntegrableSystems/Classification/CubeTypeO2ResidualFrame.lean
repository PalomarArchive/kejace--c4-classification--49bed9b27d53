module

public import IntegrableSystems.Classification.CubeTypeO2ResidualFactors
public import IntegrableSystems.Classification.CubeTypeO2CommonMob
public import IntegrableSystems.Classification.CubeTypeO2RootCalc

/-!
# Normal frame and singular upper-pivot divisibility for O2 `(R-ds)` (Lemma 90.2, Prop 94.2)

Notes: `docs/conjectures/o2-jet-tower.md` §§84, 90 (Lemma 90.2), 94 (Proposition 94.2),
95, and 97 (Lemma 97.1, corrected degree bounds including degree-2 exits).

This module closes the two explicit prerequisites left open in `CubeTypeO2ResidualFactors`:

1. **`singularUpperPivotDivides_of_polyMA`** (`SingularUpperPivotDivides R`):
   Over a characteristic-zero field `K`, for any `PolyMA R` with a split level factorization
   `levelPoly R = rename embLeft S₀ * rename embMid ς₂ * rename embRight c₀` and
   `¬ LevelDatumReg R`, we prove `c₀ ∣ S₀ * rename midToRight ς₂`.
   - Proves the nonvanishing of the shifted leading coefficient `γ₀(a₂, φ(a₁, a₂)) ≢ 0`
     (`gamma_shifted_ne_zero`), using `eq_zero_of_eval_exit₂` when `φ` depends on `a₁`, and a
     univariate root-product argument when `φ = ψ(a₂)` is free of `a₁` (works for all degrees,
     including degree-2 exits; does not assume `φ` is Möbius).
   - Uses exact pseudo-division (`dvd_clearComp_sub`) and primality of `c₀` to deduce `c₀ ∣ S`.

2. **Common Möbius transport and `HasFullEndpointDegrees`**:
   - `revPoly_cubePull_const`: `revPoly (cubePull R (fun _ ↦ g)) = cubePull (revPoly R) (fun _ ↦ g)`.
   - `splitLevel_cubePull_const_iff`: `SplitLevel` is invariant under every invertible common
     Möbius map.
   - `levelDatumReg_cubePull_const_iff`: for a split rule, `LevelDatumReg` is invariant under
     invertible common Möbius maps whenever both `levelPivot R` and `levelPivot (cubePull R g)`
     are nonzero. (Note: when `levelPivot R = 0`, e.g. `R = X₄ X₅ X₆`, `¬ LevelDatumReg R` can
     fail to transport because the finite `LevelDatumReg` omits the point at `∞`; in `ResidualSplit`,
     `RReg` applied directly to `R'` and `revPoly R'` supplies `¬ LevelDatumReg` unconditionally.)
   - `exists_mobius_hasFullEndpointDegrees`: for any `PolyMA R` with `SplitLevel R` and
     `¬ TypeAlpha R`, an explicit invertible common Möbius map `g = (a, 1, 1, 0)` (`gdet g = -1`)
     achieves `HasFullEndpointDegrees (cubePull R (fun _ ↦ g))`.
   - `exists_normal_frame_of_goodRule_split`, `exists_normal_frame_shapes_of_RReg`, and
     `exists_normal_frame_shapes_of_nonzero_pivots`: complete input to
     `O2ResidualFactors.doubly_singular_shapes_of_frame`, yielding the genuine (D1)/(D2) split
     with corrected Lemma 97.1 degree bounds.

Not claimed: `(R-reg)`, `(R-ds)`, `conjS`, or Case Σ.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ResidualFrame

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2Thm5Statement
open IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2Residual
open IntegrableSystems.CubeType.O2ResidualFactors
open IntegrableSystems.CubeType.O2ConjS
open IntegrableSystems.CubeType.O2ConjS2
open IntegrableSystems.CubeType.O2ConjSInfra
open IntegrableSystems.CubeType.CornerReversal

noncomputable section

variable {K : Type*} [Field K]

/-! ## Local helpers -/

private theorem notMem_vars_mul {σ : Type*} [DecidableEq σ] {k : σ}
    {p q : MvPolynomial σ K} (hp : k ∉ p.vars) (hq : k ∉ q.vars) : k ∉ (p * q).vars :=
  fun hm => (Finset.mem_union.mp (vars_mul p q hm)).elim hp hq

private theorem degreeOf_eq_zero_of_isUnit_any {σ : Type*} [DecidableEq σ]
    {u : MvPolynomial σ K} (hu : IsUnit u) (k : σ) : u.degreeOf k = 0 := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hv0 : v ≠ 0 := by intro h; rw [h, mul_zero] at hv; exact zero_ne_one hv
  have hdeg := degreeOf_mul_eq (n := k) hu.ne_zero hv0
  rw [hv, degreeOf_one] at hdeg
  omega

private theorem exists_two_nonpole [Infinite K] {c d : K} (hcd : c ≠ 0 ∨ d ≠ 0) :
    ∃ u v : K, u ≠ v ∧ c * u + d ≠ 0 ∧ c * v + d ≠ 0 := by
  classical
  by_cases hc : c = 0
  · have hd : d ≠ 0 := hcd.resolve_left (not_not.mpr hc)
    exact ⟨0, 1, zero_ne_one, by simp [hc, hd], by simp [hc, hd]⟩
  · set p := -d / c
    obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset ({p} : Finset K)
    obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset ({p, u} : Finset K)
    have hpu : c * u + d ≠ 0 := fun h0 => by
      apply hu; simp only [Finset.mem_singleton, p]; field_simp [hc]; linear_combination h0
    have hpv : c * v + d ≠ 0 := fun h0 => by
      apply hv; simp only [Finset.mem_insert, Finset.mem_singleton, p]
      left; field_simp [hc]; linear_combination h0
    exact ⟨u, v, fun h => hv (by simp [h]), hpu, hpv⟩

private theorem notMem_vars_levelConst {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) :
    (3 : Fin 4) ∉ (levelConst R).vars := by
  have h := (aff_levelPoly hR).eq.1
  have hc : levelConst R = zs 3 (levelPoly R) := by
    unfold levelConst levelPivot; linear_combination h
  rw [hc]; exact notMem_vars_zs_self 3 _

/-! ## Section 1: Shifted `γ₀` nonvanishing and `SingularUpperPivotDivides` (Lemma 90.2) -/

/-- In characteristic zero, a polynomial whose partial derivative in `k` vanishes is free of `k`. -/
theorem notMem_vars_of_pderiv_eq_zero [CharZero K] {σ : Type*} [DecidableEq σ] {k : σ}
    {p : MvPolynomial σ K} (h : pderiv k p = 0) : k ∉ p.vars := by
  intro hm
  obtain ⟨m, hms, hkm⟩ := (mem_vars_iff_mem_support k).mp hm
  have hpos : 1 ≤ m k := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hkm)
  have hle : Finsupp.single k 1 ≤ m := Finsupp.single_le_iff.mpr hpos
  have hc := congrArg (fun q : MvPolynomial σ K => q.coeff (m - Finsupp.single k 1)) h
  simp only [coeff_pderiv, tsub_add_cancel_of_le hle, Finsupp.tsub_apply,
    Finsupp.single_eq_same] at hc
  have hz : (0 : MvPolynomial σ K).coeff (m - Finsupp.single k 1) = 0 := by simp
  rw [hz] at hc
  have h1 : ((m k - 1 : ℕ) : K) + 1 ≠ 0 := by norm_cast
  exact mul_ne_zero (mem_support_iff.mp hms) h1 hc

/-- A polynomial of any degree dividing its own partial derivative has zero partial derivative. -/
theorem pderiv_eq_zero_of_dvd_pderiv {σ : Type*} [DecidableEq σ] {k : σ}
    {p : MvPolynomial σ K} (h : p ∣ pderiv k p) : pderiv k p = 0 := by
  by_contra hd
  have hp0 : p ≠ 0 := fun h0 => hd (by rw [h0, map_zero])
  have hpdeg : 1 ≤ p.degreeOf k := by
    by_contra hlt
    have h0 : p.degreeOf k = 0 := by omega
    have hnot : k ∉ p.vars := by
      intro hm
      obtain ⟨m, hms, hkm⟩ := (mem_vars_iff_mem_support k).mp hm
      have h1 := monomial_le_degreeOf k hms
      have h2 := Finsupp.mem_support_iff.mp hkm
      omega
    exact hd (pderiv_eq_zero_of_notMem_vars hnot)
  obtain ⟨q, hq⟩ := h
  have hq0 : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hd)
  have hmul := degreeOf_mul_eq (n := k) hp0 hq0
  rw [← hq] at hmul
  have hle : (pderiv k p).degreeOf k ≤ p.degreeOf k - 1 := by
    rw [degreeOf_le_iff]
    intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    have hms : m + Finsupp.single k 1 ∈ p.support :=
      mem_support_iff.mpr (left_ne_zero_of_mul hm)
    have h1 := monomial_le_degreeOf k hms
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h1
    omega
  omega

private def projMidLeft : Fin 3 → Fin 2 := ![0, 1, 0]
private def projMidRight : Fin 3 → Fin 2 := ![0, 0, 1]

private theorem projMidLeft_midToLeft : LeftInverse projMidLeft midToLeft := by
  intro i; fin_cases i <;> rfl

private theorem projMidRight_midToRight : LeftInverse projMidRight midToRight := by
  intro i; fin_cases i <;> rfl

private theorem eval1_reconstruct {p : MvPolynomial (Fin 2) K} (hp : (0 : Fin 2) ∉ p.vars) :
    Polynomial.aeval (X 1 : MvPolynomial (Fin 2) K)
      (aeval (![0, Polynomial.X] : Fin 2 → Polynomial K) p) = p := by
  have hcomp : ((Polynomial.aeval (X 1 : MvPolynomial (Fin 2) K)).comp
      (aeval (![0, Polynomial.X] : Fin 2 → Polynomial K))) =
      aeval (![0, X 1] : Fin 2 → MvPolynomial (Fin 2) K) := by
    apply MvPolynomial.algHom_ext
    intro i; fin_cases i <;> simp
  change ((Polynomial.aeval (X 1 : MvPolynomial (Fin 2) K)).comp
      (aeval (![0, Polynomial.X] : Fin 2 → Polynomial K))) p = p
  rw [hcomp]
  exact aeval_eq_self fun l hl => by
    fin_cases l
    · exact absurd hl hp
    · rfl

private theorem eval_eq_eval1 {p : MvPolynomial (Fin 2) K} (hp : (0 : Fin 2) ∉ p.vars)
    (a : Fin 2 → K) :
    eval a p = (aeval (![0, Polynomial.X] : Fin 2 → Polynomial K) p).eval (a 1) := by
  have h := congrArg (MvPolynomial.eval a) (eval1_reconstruct hp)
  rw [← h]
  have hcomp : ((aeval a : MvPolynomial (Fin 2) K →ₐ[K] K).comp
      (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) K))) = Polynomial.aeval (a 1) := by
    apply Polynomial.algHom_ext
    simp
  have h1 := AlgHom.congr_fun hcomp (aeval (![0, Polynomial.X] : Fin 2 → Polynomial K) p)
  simpa [Polynomial.aeval_def, Polynomial.eval₂_id] using h1

/-- **Lemma 90.2 nonvanishing (`γ₀(a₂, φ(a₁, a₂)) ≢ 0`)**: for coprime `γ₂, δ₂ ∈ K[a₁, a₂]`
with `γ₂ ≠ 0`, the cleared composition `γ₂(a₂, -δ₂/γ₂)` is nonzero. Handles all degrees of
`γ₂, δ₂` (including degree-2 exits, without assuming `φ` is Möbius). -/
theorem gamma_shifted_ne_zero [CharZero K] {γ₂ δ₂ : MvPolynomial (Fin 2) K}
    (hγ : γ₂ ≠ 0) (hrel : IsRelPrime γ₂ δ₂) :
    clearComp γ₂ ![X 1, -δ₂] ![1, γ₂] ≠ 0 := by
  classical
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  intro hzero
  have hvan : ∀ a : Fin 2 → K, eval a γ₂ ≠ 0 →
      eval ![a 1, eval a (-δ₂) / eval a γ₂] γ₂ = 0 := by
    intro a ha
    have hD : ∀ k : Fin 2, aeval a ((![1, γ₂] : Fin 2 → MvPolynomial (Fin 2) K) k) ≠ 0 := by
      intro k; fin_cases k
      · simp
      · simpa using ha
    have hmc := map_clearComp (aeval a) γ₂ ![X 1, -δ₂] ![1, γ₂] hD
    rw [hzero, map_zero] at hmc
    have hprod : (∏ k : Fin 2, aeval a ((![1, γ₂] : Fin 2 → MvPolynomial (Fin 2) K) k)) ^
        γ₂.totalDegree ≠ 0 :=
      pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun k _ => hD k)
    have hval : eval (fun k => aeval a ((![X 1, -δ₂] : Fin 2 → MvPolynomial (Fin 2) K) k) /
        aeval a ((![1, γ₂] : Fin 2 → MvPolynomial (Fin 2) K) k)) γ₂ = 0 :=
      (mul_eq_zero.mp hmc.symm).resolve_left hprod
    have hfun : (![a 1, eval a (-δ₂) / eval a γ₂] : Fin 2 → K) =
        fun k => aeval a ((![X 1, -δ₂] : Fin 2 → MvPolynomial (Fin 2) K) k) /
          aeval a ((![1, γ₂] : Fin 2 → MvPolynomial (Fin 2) K) k) := by
      funext k; fin_cases k <;> simp
    rw [hfun]; exact hval
  by_cases hdep : γ₂ * pderiv 0 (-δ₂) ≠ -δ₂ * pderiv 0 γ₂
  · -- Case 1: `φ` depends on `a₁`; apply dense image (`eq_zero_of_eval_exit₂`)
    exact hγ (eq_zero_of_eval_exit₂ hγ hdep one_ne_zero fun a _ ha => hvan a ha)
  · -- Case 2: `φ` is free of `a₁`; coprimality frees `γ₂, δ₂` of `a₁`
    push Not at hdep
    have hwr : γ₂ * pderiv 0 δ₂ = δ₂ * pderiv 0 γ₂ := by
      rw [map_neg] at hdep; linear_combination -hdep
    have hdγ : pderiv 0 γ₂ = 0 :=
      pderiv_eq_zero_of_dvd_pderiv (hrel.dvd_of_dvd_mul_left ⟨pderiv 0 δ₂, hwr.symm⟩)
    have hdδ : pderiv 0 δ₂ = 0 :=
      pderiv_eq_zero_of_dvd_pderiv (hrel.symm.dvd_of_dvd_mul_left ⟨pderiv 0 γ₂, hwr⟩)
    have hγ0 : (0 : Fin 2) ∉ γ₂.vars := notMem_vars_of_pderiv_eq_zero hdγ
    have hδ0 : (0 : Fin 2) ∉ δ₂.vars := notMem_vars_of_pderiv_eq_zero hdδ
    set ev1 : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K := aeval ![0, Polynomial.X]
    set γ₁ : Polynomial K := ev1 γ₂
    set δ₁ : Polynomial K := ev1 δ₂
    have hγ₁ : γ₁ ≠ 0 := by
      intro h0
      have := eval1_reconstruct hγ0
      rw [show aeval (![0, Polynomial.X] : Fin 2 → Polynomial K) γ₂ = γ₁ from rfl, h0, map_zero]
        at this
      exact hγ this.symm
    have hvan1 : ∀ t : K, γ₁.eval t ≠ 0 → γ₁.eval (-δ₁.eval t / γ₁.eval t) = 0 := by
      intro t ht
      have ht' : eval ![0, t] γ₂ ≠ 0 := by
        rwa [eval_eq_eval1 hγ0 ![0, t]]
      have h1 := hvan ![0, t] ht'
      rw [eval_eq_eval1 hγ0] at h1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, map_neg] at h1
      rwa [eval_eq_eval1 hδ0 ![0, t], eval_eq_eval1 hγ0 ![0, t]] at h1
    set Q : Polynomial K := ∏ r ∈ γ₁.roots.toFinset, (δ₁ + Polynomial.C r * γ₁)
    have hQ0 : γ₁ * Q = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine Set.Infinite.mono ?_ Set.infinite_univ
      intro t _
      show (γ₁ * Q).eval t = 0
      rw [Polynomial.eval_mul]
      by_cases ht : γ₁.eval t = 0
      · rw [ht, zero_mul]
      · refine mul_eq_zero_of_right _ ?_
        rw [Polynomial.eval_prod]
        set r := -δ₁.eval t / γ₁.eval t
        have hr_mem : r ∈ γ₁.roots.toFinset :=
          Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hγ₁).mpr (hvan1 t ht))
        refine Finset.prod_eq_zero hr_mem ?_
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, r]
        field_simp [ht]
        ring
    have hQ_eq : Q = 0 := (mul_eq_zero.mp hQ0).resolve_left hγ₁
    obtain ⟨r, hr_mem, hr_eq⟩ := Finset.prod_eq_zero_iff.mp hQ_eq
    have hrel_eq : δ₂ + C r * γ₂ = 0 := by
      have h1 := congrArg (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) K)) hr_eq
      rw [map_zero, map_add, map_mul, Polynomial.aeval_C, eval1_reconstruct hδ0,
        eval1_reconstruct hγ0] at h1
      simpa [MvPolynomial.algebraMap_eq] using h1
    have hdvd : γ₂ ∣ δ₂ := ⟨-C r, by linear_combination hrel_eq⟩
    have hunit : IsUnit γ₂ := hrel dvd_rfl hdvd
    have hunit1 : IsUnit γ₁ := hunit.map ev1
    have hroot : γ₁.IsRoot r := (Polynomial.mem_roots hγ₁).mp (Multiset.mem_toFinset.mp hr_mem)
    obtain ⟨u, hu⟩ := hunit1.exists_right_inv
    have hev := congrArg (Polynomial.eval r) hu
    rw [Polynomial.eval_mul, Polynomial.eval_one, hroot.eq_zero, zero_mul] at hev
    exact zero_ne_one hev

/-- Exact pseudo-division of `S ∈ K[u, v, w]` by `c₀ = X 2 * γ₀ + δ₀`:
`c₀ ∣ γ₀ ^ S.totalDegree * S - rename midToLeft (clearComp S ![X 0, X 1, -δ₂] ![1, 1, γ₂])`. -/
theorem dvd_clearComp_sub (S : MvPolynomial (Fin 3) K) (γ₂ δ₂ : MvPolynomial (Fin 2) K) :
    (X 2 * rename midToLeft γ₂ + rename midToLeft δ₂) ∣
      (rename midToLeft γ₂) ^ S.totalDegree * S -
        rename midToLeft (clearComp S ![X 0, X 1, -δ₂] ![1, 1, γ₂]) := by
  set γ₀ : MvPolynomial (Fin 3) K := rename midToLeft γ₂
  set δ₀ : MvPolynomial (Fin 3) K := rename midToLeft δ₂
  set c₀ : MvPolynomial (Fin 3) K := X 2 * γ₀ + δ₀
  set d := S.totalDegree
  have hsum : γ₀ ^ d * S - rename midToLeft (clearComp S ![X 0, X 1, -δ₂] ![1, 1, γ₂]) =
      ∑ m ∈ S.support, C (S.coeff m) * X 0 ^ m 0 * X 1 ^ m 1 * γ₀ ^ (d - m 2) *
        ((γ₀ * X 2) ^ m 2 - (-δ₀) ^ m 2) := by
    have h1 : γ₀ ^ d * S = ∑ m ∈ S.support, γ₀ ^ d * monomial m (S.coeff m) := by
      conv_lhs => rw [S.as_sum]
      rw [Finset.mul_sum]
    have h2 : rename midToLeft (clearComp S ![X 0, X 1, -δ₂] ![1, 1, γ₂]) =
        ∑ m ∈ S.support, rename midToLeft
          (C (S.coeff m) * ∏ k : Fin 3,
            (![X 0, X 1, -δ₂] : Fin 3 → MvPolynomial (Fin 2) K) k ^ m k *
            (![1, 1, γ₂] : Fin 3 → MvPolynomial (Fin 2) K) k ^ (d - m k)) := by
      rw [clearComp, map_sum]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hle : m 2 ≤ d := (monomial_le_degreeOf 2 hm).trans (degreeOf_le_totalDegree S 2)
    have hpow : γ₀ ^ d = γ₀ ^ (d - m 2) * γ₀ ^ m 2 := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_three, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      one_pow, mul_one, map_mul, rename_C, map_pow, rename_X, map_neg]
    change γ₀ ^ d * (C (S.coeff m) * (X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2)) -
      C (S.coeff m) * (X 0 ^ m 0 * X 1 ^ m 1 * ((-δ₀) ^ m 2 * γ₀ ^ (d - m 2))) = _
    rw [hpow, mul_pow]
    ring
  rw [hsum]
  refine Finset.dvd_sum fun m _ => ?_
  have hdvd : c₀ ∣ (γ₀ * X 2) ^ m 2 - (-δ₀) ^ m 2 := by
    have hsub : γ₀ * X 2 - (-δ₀) = c₀ := by simp only [c₀]; ring
    rw [← hsub]
    exact sub_dvd_pow_sub_pow (γ₀ * X 2) (-δ₀) (m 2)
  exact dvd_mul_of_dvd_right hdvd _

/-- Slope of `evalP R` at a level point `loPt a₀ a₁ a₂ 0` equals `eval ![a₀, a₁, a₂, 0] (levelPivot R)`. -/
theorem slope_evalP_loPt {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (a₀ a₁ a₂ : K) :
    slope (evalP R) (loPt a₀ a₁ a₂ 0) = eval ![a₀, a₁, a₂, 0] (levelPivot R) := by
  have hu1 : update (loPt a₀ a₁ a₂ 0) 7 1 = loPt a₀ a₁ a₂ 1 := by
    ext i; fin_cases i <;> rfl
  have hu0 : update (loPt a₀ a₁ a₂ 0) 7 0 = loPt a₀ a₁ a₂ 0 := by
    ext i; fin_cases i <;> rfl
  rw [slope, hu1, hu0, evalP_loPt, evalP_loPt]
  have hL := levelPoly_eq R
  have h3p : (3 : Fin 4) ∉ (levelPivot R).vars := (aff_levelPoly hR).eq.2
  have h3c : (3 : Fin 4) ∉ (levelConst R).vars := notMem_vars_levelConst hR
  have e1 : eval ![a₀, a₁, a₂, 1] (levelPoly R) =
      eval ![a₀, a₁, a₂, 0] (levelPivot R) + eval ![a₀, a₁, a₂, 0] (levelConst R) := by
    conv_lhs => rw [hL]
    rw [map_add, map_mul, eval_X]
    have hup : (![a₀, a₁, a₂, 1] : Fin 4 → K) = update ![a₀, a₁, a₂, 0] 3 1 := by
      ext i; fin_cases i <;> rfl
    rw [hup, eval_update_of_notMem_vars h3p, eval_update_of_notMem_vars h3c]
    simp
  have e0 : eval ![a₀, a₁, a₂, 0] (levelPoly R) = eval ![a₀, a₁, a₂, 0] (levelConst R) := by
    conv_lhs => rw [hL]
    simp
  rw [e1, e0]
  ring

/-- Solved value of `evalP R` at `loPt a₀ a₁ a₂ 0` in terms of `levelConst` and `levelPivot`. -/
theorem solve_evalP_loPt {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (a₀ a₁ a₂ : K) :
    solve (evalP R) (loPt a₀ a₁ a₂ 0) =
      -eval ![a₀, a₁, a₂, 0] (levelConst R) / eval ![a₀, a₁, a₂, 0] (levelPivot R) := by
  have hu0 : update (loPt a₀ a₁ a₂ 0) 7 0 = loPt a₀ a₁ a₂ 0 := by
    ext i; fin_cases i <;> rfl
  rw [solve, hu0, evalP_loPt, slope_evalP_loPt hR]
  have e0 : eval ![a₀, a₁, a₂, 0] (levelPoly R) = eval ![a₀, a₁, a₂, 0] (levelConst R) := by
    conv_lhs => rw [levelPoly_eq R]
    simp
  rw [e0]

/-- Core vanishing step (Lemma 90.2): if `levelPoly R = rename embLeft S * rename embRight c₀`
with `S ≠ 0`, `c₀ = X 2 * rename midToLeft γ₂ + rename midToLeft δ₂`, `γ₂ ≠ 0`,
`IsRelPrime γ₂ δ₂`, and `¬ LevelDatumReg R`, then `clearComp S ![X 0, X 1, -δ₂] ![1, 1, γ₂] = 0`. -/
theorem clearComp_S_eq_zero_of_not_levelDatumReg [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) {S : MvPolynomial (Fin 3) K} {γ₂ δ₂ : MvPolynomial (Fin 2) K}
    (hfac : levelPoly R = rename embLeft S *
      rename embRight (X 2 * rename midToLeft γ₂ + rename midToLeft δ₂))
    (hS : S ≠ 0) (hγ : γ₂ ≠ 0) (hrel : IsRelPrime γ₂ δ₂) (hnreg : ¬ LevelDatumReg R) :
    clearComp S ![X 0, X 1, -δ₂] ![1, 1, γ₂] = 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hrm : (embRight ∘ midToLeft : Fin 2 → Fin 4) = embMid := by
    funext i; fin_cases i <;> rfl
  have hfac' : levelPoly R =
      X 3 * (rename embLeft S * rename embMid γ₂) + rename embLeft S * rename embMid δ₂ := by
    rw [hfac, map_add, map_mul, rename_X, rename_rename, rename_rename, hrm]
    have : embRight 2 = 3 := rfl
    rw [this]; ring
  have hfreeS : (3 : Fin 4) ∉ (rename embLeft S).vars := by
    intro hm
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename embLeft S hm)
    fin_cases i <;> simp [embLeft] at hi
  have hfreeγ : (3 : Fin 4) ∉ (rename embMid γ₂).vars := by
    intro hm
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename embMid γ₂ hm)
    fin_cases i <;> simp [embMid] at hi
  have hfreeδ : (3 : Fin 4) ∉ (rename embMid δ₂).vars := by
    intro hm
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename embMid δ₂ hm)
    fin_cases i <;> simp [embMid] at hi
  have hpiv : levelPivot R = rename embLeft S * rename embMid γ₂ := by
    unfold levelPivot
    rw [hfac', map_add, pderiv_mul, pderiv_X_self,
      pderiv_eq_zero_of_notMem_vars (notMem_vars_mul hfreeS hfreeγ),
      pderiv_eq_zero_of_notMem_vars (notMem_vars_mul hfreeS hfreeδ)]
    ring
  have hconst : levelConst R = rename embLeft S * rename embMid δ₂ := by
    unfold levelConst
    rw [hfac', hpiv]; ring
  have hslope_eq : ∀ a₀ a₁ a₂ : K,
      slope (evalP R) (loPt a₀ a₁ a₂ 0) = eval ![a₀, a₁, a₂] S * eval ![a₁, a₂] γ₂ := by
    intro a₀ a₁ a₂
    rw [slope_evalP_loPt hR, hpiv, map_mul, eval_rename, eval_rename]
    have e1 : (![a₀, a₁, a₂, 0] : Fin 4 → K) ∘ embLeft = ![a₀, a₁, a₂] := by
      funext i; fin_cases i <;> rfl
    have e2 : (![a₀, a₁, a₂, 0] : Fin 4 → K) ∘ embMid = ![a₁, a₂] := by
      funext i; fin_cases i <;> rfl
    rw [e1, e2]
  have hconst_eq : ∀ a₀ a₁ a₂ : K,
      eval ![a₀, a₁, a₂, 0] (levelConst R) = eval ![a₀, a₁, a₂] S * eval ![a₁, a₂] δ₂ := by
    intro a₀ a₁ a₂
    rw [hconst, map_mul, eval_rename, eval_rename]
    have e1 : (![a₀, a₁, a₂, 0] : Fin 4 → K) ∘ embLeft = ![a₀, a₁, a₂] := by
      funext i; fin_cases i <;> rfl
    have e2 : (![a₀, a₁, a₂, 0] : Fin 4 → K) ∘ embMid = ![a₁, a₂] := by
      funext i; fin_cases i <;> rfl
    rw [e1, e2]
  set P_S : MvPolynomial (Fin 2) K := clearComp S ![X 0, X 1, -δ₂] ![1, 1, γ₂]
  set P_γ : MvPolynomial (Fin 2) K := clearComp γ₂ ![X 1, -δ₂] ![1, γ₂]
  have hPγ : P_γ ≠ 0 := gamma_shifted_ne_zero hγ hrel
  have hH_ne : S * rename midToRight γ₂ ≠ 0 :=
    mul_ne_zero hS ((map_ne_zero_iff _ (rename_injective _ projMidRight_midToRight.injective)).mpr hγ)
  have hprod_zero : rename midToRight (P_S * P_γ) = 0 := by
    refine eq_zero_of_eval_eq_zero_on_nonzero_locus hH_ne fun a ha => ?_
    rw [map_mul, eval_rename] at ha
    have hSa : eval a S ≠ 0 := left_ne_zero_of_mul ha
    have hcomp_a : a ∘ midToRight = ![a 1, a 2] := by funext i; fin_cases i <;> rfl
    have hγa : eval ![a 1, a 2] γ₂ ≠ 0 := by
      rw [← hcomp_a]; exact right_ne_zero_of_mul ha
    have ha_eq : a = ![a 0, a 1, a 2] := by funext i; fin_cases i <;> rfl
    have hsl1 : slope (evalP R) (loPt (a 0) (a 1) (a 2) 0) ≠ 0 := by
      rw [hslope_eq, ← ha_eq]; exact mul_ne_zero hSa hγa
    have hsol : solve (evalP R) (loPt (a 0) (a 1) (a 2) 0) =
        -eval ![a 1, a 2] δ₂ / eval ![a 1, a 2] γ₂ := by
      rw [solve_evalP_loPt hR, hconst_eq, ← slope_evalP_loPt hR, hslope_eq, ← ha_eq]
      field_simp [hSa, hγa]
    have hsl2 : slope (evalP R) (loPt (a 1) (a 2) (solve (evalP R) (loPt (a 0) (a 1) (a 2) 0)) 0) = 0 := by
      by_contra hne
      exact hnreg ⟨a 0, a 1, a 2, hsl1, hne⟩
    rw [hsol, hslope_eq] at hsl2
    have hDS : ∀ k : Fin 3,
        aeval ![a 1, a 2] ((![1, 1, γ₂] : Fin 3 → MvPolynomial (Fin 2) K) k) ≠ 0 := by
      intro k; fin_cases k <;> simp [hγa]
    have hDγ : ∀ k : Fin 2,
        aeval ![a 1, a 2] ((![1, γ₂] : Fin 2 → MvPolynomial (Fin 2) K) k) ≠ 0 := by
      intro k; fin_cases k <;> simp [hγa]
    have hPS_val : eval ![a 1, a 2] P_S =
        (eval ![a 1, a 2] γ₂) ^ S.totalDegree *
          eval ![a 1, a 2, -eval ![a 1, a 2] δ₂ / eval ![a 1, a 2] γ₂] S := by
      have hm := map_clearComp (aeval ![a 1, a 2]) S ![X 0, X 1, -δ₂] ![1, 1, γ₂] hDS
      have hfun : (fun k : Fin 3 =>
          aeval ![a 1, a 2] ((![X 0, X 1, -δ₂] : Fin 3 → MvPolynomial (Fin 2) K) k) /
          aeval ![a 1, a 2] ((![1, 1, γ₂] : Fin 3 → MvPolynomial (Fin 2) K) k)) =
          ![a 1, a 2, -eval ![a 1, a 2] δ₂ / eval ![a 1, a 2] γ₂] := by
        funext k; fin_cases k <;> simp
      change aeval ![a 1, a 2] P_S = _
      rw [hm, hfun]
      simp [Fin.prod_univ_three]
    have hPγ_val : eval ![a 1, a 2] P_γ =
        (eval ![a 1, a 2] γ₂) ^ γ₂.totalDegree *
          eval ![a 2, -eval ![a 1, a 2] δ₂ / eval ![a 1, a 2] γ₂] γ₂ := by
      have hm := map_clearComp (aeval ![a 1, a 2]) γ₂ ![X 1, -δ₂] ![1, γ₂] hDγ
      have hfun : (fun k : Fin 2 =>
          aeval ![a 1, a 2] ((![X 1, -δ₂] : Fin 2 → MvPolynomial (Fin 2) K) k) /
          aeval ![a 1, a 2] ((![1, γ₂] : Fin 2 → MvPolynomial (Fin 2) K) k)) =
          ![a 2, -eval ![a 1, a 2] δ₂ / eval ![a 1, a 2] γ₂] := by
        funext k; fin_cases k <;> simp
      change aeval ![a 1, a 2] P_γ = _
      rw [hm, hfun]
      simp [Fin.prod_univ_two]
    rw [eval_rename, hcomp_a, map_mul, hPS_val, hPγ_val]
    linear_combination (eval ![a 1, a 2] γ₂) ^ S.totalDegree *
      (eval ![a 1, a 2] γ₂) ^ γ₂.totalDegree * hsl2
  have hmul0 : P_S * P_γ = 0 :=
    rename_injective midToRight projMidRight_midToRight.injective (hprod_zero.trans (map_zero _).symm)
  exact (mul_eq_zero.mp hmul0).resolve_right hPγ

/-- **Prerequisite 1 (`SingularUpperPivotDivides`) discharged (Lemma 90.2 + Proposition 94.2)**:
for any `PolyMA R` over a characteristic-zero field `K`, `¬ LevelDatumReg R` forces `c₀ ∣ S₀ * ς₂(v, w)`
in any split primitive factorization of `levelPoly R`. -/
theorem singularUpperPivotDivides_of_polyMA [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) : SingularUpperPivotDivides R := by
  intro S₀ c₀ ς₂ hfac hS₀ _ hc₀ hc₀_d2 hς₂ hnreg
  obtain ⟨he, h2γ⟩ := (aff_of_degreeOf_le (by omega : c₀.degreeOf 2 ≤ 1)).eq
  have h2δ : (2 : Fin 3) ∉ (zs 2 c₀).vars := notMem_vars_zs_self 2 c₀
  obtain ⟨γ₂, hγ₂⟩ := exists_rename_eq_of_vars_subset_range (pderiv 2 c₀) midToLeft
    projMidLeft_midToLeft.injective (fun v hv => by
      have hv2 : v ≠ 2 := by rintro rfl; exact h2γ (Finset.mem_coe.mp hv)
      fin_cases v
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact absurd rfl hv2)
  obtain ⟨δ₂, hδ₂⟩ := exists_rename_eq_of_vars_subset_range (zs 2 c₀) midToLeft
    projMidLeft_midToLeft.injective (fun v hv => by
      have hv2 : v ≠ 2 := by rintro rfl; exact h2δ (Finset.mem_coe.mp hv)
      fin_cases v
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact absurd rfl hv2)
  have hc₀_eq : c₀ = X 2 * rename midToLeft γ₂ + rename midToLeft δ₂ := by
    rw [hγ₂, hδ₂]; exact he
  have hγ₂_ne : γ₂ ≠ 0 := by
    intro h0
    have hpd : pderiv 2 c₀ = 0 := by rw [← hγ₂, h0, map_zero]
    have hnot : (2 : Fin 3) ∉ c₀.vars := notMem_vars_of_pderiv_eq_zero hpd
    have := degreeOf_eq_zero_of_notMem hnot
    omega
  have hrel : IsRelPrime γ₂ δ₂ := by
    intro d hdγ hdδ
    have hd_c : rename midToLeft d ∣ c₀ := by
      rw [hc₀_eq]
      exact dvd_add (dvd_mul_of_dvd_right (map_dvd (rename midToLeft) hdγ) _)
        (map_dvd (rename midToLeft) hdδ)
    obtain ⟨q, hq⟩ := hd_c
    rcases hc₀.isUnit_or_isUnit hq with hu | hq_u
    · have hu' := hu.map (rename projMidLeft)
      rwa [rename_rename, projMidLeft_midToLeft.comp_eq_id, rename_id] at hu'
    · exfalso
      have hd0 : (rename midToLeft d).degreeOf 2 = 0 := by
        apply degreeOf_eq_zero_of_notMem
        intro hm
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename midToLeft d hm)
        fin_cases i <;> simp [midToLeft] at hi
      have hq0 : q.degreeOf 2 = 0 := degreeOf_eq_zero_of_isUnit_any hq_u 2
      have hne1 : rename midToLeft d ≠ 0 := left_ne_zero_of_mul (hq ▸ hc₀.ne_zero)
      have hdeg := degreeOf_mul_eq (n := 2) hne1 hq_u.ne_zero
      rw [← hq, hc₀_d2, hd0, hq0] at hdeg
      omega
  set S : MvPolynomial (Fin 3) K := S₀ * rename midToRight ς₂
  have hS_ne : S ≠ 0 :=
    mul_ne_zero hS₀.ne_zero
      ((map_ne_zero_iff _ (rename_injective _ projMidRight_midToRight.injective)).mpr hς₂)
  have hfac' : levelPoly R = rename embLeft S *
      rename embRight (X 2 * rename midToLeft γ₂ + rename midToLeft δ₂) := by
    have hlm : (embLeft ∘ midToRight : Fin 2 → Fin 4) = embMid := by
      funext i; fin_cases i <;> rfl
    rw [← hc₀_eq, hfac]
    simp only [S, map_mul, rename_rename, hlm]
  have hPS0 : clearComp S ![X 0, X 1, -δ₂] ![1, 1, γ₂] = 0 :=
    clearComp_S_eq_zero_of_not_levelDatumReg hR hfac' hS_ne hγ₂_ne hrel hnreg
  have hdvd_pow : c₀ ∣ (rename midToLeft γ₂) ^ S.totalDegree * S := by
    have hsub := dvd_clearComp_sub S γ₂ δ₂
    rw [← hc₀_eq, hPS0, map_zero, sub_zero] at hsub
    exact hsub
  have hpc : Prime c₀ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hc₀
  have hndvd : ¬ (c₀ ∣ rename midToLeft γ₂) := by
    intro ⟨q, hq⟩
    have hγ₀_ne : rename midToLeft γ₂ ≠ 0 :=
      (map_ne_zero_iff _ (rename_injective _ projMidLeft_midToLeft.injective)).mpr hγ₂_ne
    have hq_ne : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hγ₀_ne)
    have hγ₀_d2 : (rename midToLeft γ₂).degreeOf 2 = 0 := by
      apply degreeOf_eq_zero_of_notMem
      intro hm
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename midToLeft γ₂ hm)
      fin_cases i <;> simp [midToLeft] at hi
    have hdeg := degreeOf_mul_eq (n := 2) hc₀.ne_zero hq_ne
    rw [← hq, hγ₀_d2, hc₀_d2] at hdeg
    omega
  rcases hpc.dvd_or_dvd hdvd_pow with hpow | hS_dvd
  · exact absurd (hpc.dvd_of_dvd_pow hpow) hndvd
  · exact hS_dvd

/-! ## Section 2: Common Möbius transport of `revPoly`, `SplitLevel`, and `LevelDatumReg` -/

private theorem linear_ne_zero_fin {n : ℕ} {i : Fin n} {c d : K} (hcd : c ≠ 0 ∨ d ≠ 0) :
    (C c * X i + C d : MvPolynomial (Fin n) K) ≠ 0 := by
  intro h0
  rcases hcd with hc | hd
  · have e1 := congrArg (MvPolynomial.eval (Pi.single i (1 : K))) h0
    have e0 := congrArg (MvPolynomial.eval (0 : Fin n → K)) h0
    simp at e1 e0
    exact hc (by rw [e0, add_zero] at e1; exact e1)
  · have e0 := congrArg (MvPolynomial.eval (0 : Fin n → K)) h0
    simp at e0
    exact hd e0

private theorem cd_ne_zero_of_gdet {g : K × K × K × K} (hg : gdet g ≠ 0) :
    g.2.2.1 ≠ 0 ∨ g.2.2.2 ≠ 0 := by
  by_contra h
  push Not at h
  exact hg (by simp [gdet, h.1, h.2])

/-- Common Möbius pullback commutes with corner reversal `revPoly`. -/
theorem revPoly_cubePull_const [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {g : K × K × K × K} (hg : gdet g ≠ 0) :
    revPoly (cubePull R (fun _ ↦ g)) = cubePull (revPoly R) (fun _ ↦ g) := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hcd := cd_ne_zero_of_gdet hg
  have hprod : (∏ k : Fin 8, (C g.2.2.1 * X k + C g.2.2.2 : MvPolynomial (Fin 8) K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => linear_ne_zero_fin hcd
  apply sub_eq_zero.mp
  refine eq_zero_of_eval_eq_zero_on_nonzero_locus hprod fun x hx => ?_
  rw [map_prod] at hx
  have hx' : ∀ k : Fin 8, g.2.2.1 * x k + g.2.2.2 ≠ 0 := fun k => by
    have := (Finset.prod_ne_zero_iff.mp hx) k (mem_univ k)
    simpa using this
  rw [map_sub, revPoly, eval_rename, eval_cubePull_const hR g (x ∘ Fin.rev) (fun k => hx' _),
    eval_cubePull_const (polyMA_revPoly hR) g x hx', revPoly, eval_rename]
  have hp : (∏ k : Fin 8, (g.2.2.1 * (x ∘ Fin.rev) k + g.2.2.2)) =
      ∏ k : Fin 8, (g.2.2.1 * x k + g.2.2.2) :=
    Fintype.prod_equiv Fin.revPerm _ _ fun _ => rfl
  rw [hp]
  exact sub_self _

/-- Evaluation of `levelPoly (cubePull R (fun _ ↦ g))` off the poles. -/
theorem eval_levelPoly_cubePull_const {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (g : K × K × K × K) (x : Fin 4 → K) (hx : ∀ i : Fin 4, g.2.2.1 * x i + g.2.2.2 ≠ 0) :
    eval x (levelPoly (cubePull R (fun _ ↦ g))) =
      (g.2.2.1 * x 0 + g.2.2.2) * (g.2.2.1 * x 1 + g.2.2.2) ^ 3 *
      (g.2.2.1 * x 2 + g.2.2.2) ^ 3 * (g.2.2.1 * x 3 + g.2.2.2) *
      eval (fun i => (g.1 * x i + g.2.1) / (g.2.2.1 * x i + g.2.2.2)) (levelPoly R) := by
  rw [levelPoly, eval_rename, eval_cubePull_const hR g (x ∘ levelMap) (fun k => hx _)]
  have hprod : (∏ k : Fin 8, (g.2.2.1 * (x ∘ levelMap) k + g.2.2.2)) =
      (g.2.2.1 * x 0 + g.2.2.2) * (g.2.2.1 * x 1 + g.2.2.2) ^ 3 *
      (g.2.2.1 * x 2 + g.2.2.2) ^ 3 * (g.2.2.1 * x 3 + g.2.2.2) := by
    simp only [Fin.prod_univ_eight, comp_apply, levelMap, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  rw [hprod]
  congr 1
  rw [levelPoly, eval_rename]
  rfl

/-- `SplitLevel` is preserved by every invertible common Möbius map. -/
theorem splitLevel_cubePull_const [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {g : K × K × K × K} (hg : gdet g ≠ 0) (hsp : SplitLevel R) :
    SplitLevel (cubePull R (fun _ ↦ g)) := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  by_cases hL0 : levelPoly R = 0
  · exact typeAlpha_splitLevel ((typeAlpha_cubePull_const_iff hR hg).mpr hL0)
  obtain ⟨F, G, hFG, _, _, _, hF3, _, hG0⟩ := splitLevel_factor_over_K hR hsp hL0
  set R' := cubePull R (fun _ ↦ g)
  have hR' : PolyMA R' := polyMA_cubePull R _
  set L' := levelPoly R'
  rw [splitLevel_iff_det hR']
  have hcd := cd_ne_zero_of_gdet hg
  obtain ⟨u, v, huv_ne, hpu, hpv⟩ := exists_two_nonpole hcd
  set D : MvPolynomial (Fin 4) K := d11 0 3 L' * d00 0 3 L' - d10 0 3 L' * d01 0 3 L'
  have hopen : ((C g.2.2.1 * X 1 + C g.2.2.2) * (C g.2.2.1 * X 2 + C g.2.2.2) :
      MvPolynomial (Fin 4) K) ≠ 0 :=
    mul_ne_zero (linear_ne_zero_fin hcd) (linear_ne_zero_fin hcd)
  apply sub_eq_zero.mp
  refine eq_zero_of_eval_eq_zero_on_nonzero_locus hopen fun x hx => ?_
  rw [map_mul] at hx
  have hx1 : g.2.2.1 * x 1 + g.2.2.2 ≠ 0 := by simpa using left_ne_zero_of_mul hx
  have hx2 : g.2.2.1 * x 2 + g.2.2.2 ≠ 0 := by simpa using right_ne_zero_of_mul hx
  have hexp : ∀ a b : K, eval ![a, x 1, x 2, b] L' =
      eval x (d00 0 3 L') + a * eval x (d10 0 3 L') + b * eval x (d01 0 3 L') +
        a * b * eval x (d11 0 3 L') := by
    intro a b
    have hupd : (![a, x 1, x 2, b] : Fin 4 → K) = update (update x 0 a) 3 b := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [show L' = levelPoly R' from rfl, levelPoly_exp2 hR']
    simp only [map_add, map_mul, eval_X, Matrix.cons_val_zero, Matrix.cons_val]
    rw [hupd,
      eval_update_of_notMem_vars d00_c, eval_update_of_notMem_vars d00_j,
      eval_update_of_notMem_vars d10_c, eval_update_of_notMem_vars (d10_j (aff0_levelPoly hR')),
      eval_update_of_notMem_vars (d01_c (by decide) (aff_levelPoly hR')),
      eval_update_of_notMem_vars d01_j,
      eval_update_of_notMem_vars (d11_c (aff_levelPoly hR')),
      eval_update_of_notMem_vars (d11_j (aff0_levelPoly hR'))]
  have hcross : eval ![u, x 1, x 2, u] L' * eval ![v, x 1, x 2, v] L' =
      eval ![u, x 1, x 2, v] L' * eval ![v, x 1, x 2, u] L' := by
    have hval : ∀ a b : K, g.2.2.1 * a + g.2.2.2 ≠ 0 → g.2.2.1 * b + g.2.2.2 ≠ 0 →
        eval ![a, x 1, x 2, b] L' =
          (g.2.2.1 * a + g.2.2.2) * (g.2.2.1 * x 1 + g.2.2.2) ^ 3 *
          (g.2.2.1 * x 2 + g.2.2.2) ^ 3 * (g.2.2.1 * b + g.2.2.2) *
          eval ![(g.1 * a + g.2.1) / (g.2.2.1 * a + g.2.2.2),
            (g.1 * x 1 + g.2.1) / (g.2.2.1 * x 1 + g.2.2.2),
            (g.1 * x 2 + g.2.1) / (g.2.2.1 * x 2 + g.2.2.2), 0] F *
          eval ![0, (g.1 * x 1 + g.2.1) / (g.2.2.1 * x 1 + g.2.2.2),
            (g.1 * x 2 + g.2.1) / (g.2.2.1 * x 2 + g.2.2.2),
            (g.1 * b + g.2.1) / (g.2.2.1 * b + g.2.2.2)] G := by
      intro a b ha hb
      rw [eval_levelPoly_cubePull_const hR g ![a, x 1, x 2, b]
        (fun i => by fin_cases i <;> simp [ha, hb, hx1, hx2]), hFG, map_mul]
      have hF_eq : eval (fun i => (g.1 * (![a, x 1, x 2, b] : Fin 4 → K) i + g.2.1) /
          (g.2.2.1 * (![a, x 1, x 2, b] : Fin 4 → K) i + g.2.2.2)) F =
          eval ![(g.1 * a + g.2.1) / (g.2.2.1 * a + g.2.2.2),
            (g.1 * x 1 + g.2.1) / (g.2.2.1 * x 1 + g.2.2.2),
            (g.1 * x 2 + g.2.1) / (g.2.2.1 * x 2 + g.2.2.2), 0] F := by
        have h1 := eval_update_of_notMem_vars hF3
          (fun i => (g.1 * (![a, x 1, x 2, b] : Fin 4 → K) i + g.2.1) /
            (g.2.2.1 * (![a, x 1, x 2, b] : Fin 4 → K) i + g.2.2.2)) 0
        rw [← h1]
        have hf : update (fun i : Fin 4 => (g.1 * (![a, x 1, x 2, b] : Fin 4 → K) i + g.2.1) /
            (g.2.2.1 * (![a, x 1, x 2, b] : Fin 4 → K) i + g.2.2.2)) 3 0 =
            ![(g.1 * a + g.2.1) / (g.2.2.1 * a + g.2.2.2),
              (g.1 * x 1 + g.2.1) / (g.2.2.1 * x 1 + g.2.2.2),
              (g.1 * x 2 + g.2.1) / (g.2.2.1 * x 2 + g.2.2.2), 0] := by
          funext i; fin_cases i <;> simp
        rw [hf]
      have hG_eq : eval (fun i => (g.1 * (![a, x 1, x 2, b] : Fin 4 → K) i + g.2.1) /
          (g.2.2.1 * (![a, x 1, x 2, b] : Fin 4 → K) i + g.2.2.2)) G =
          eval ![0, (g.1 * x 1 + g.2.1) / (g.2.2.1 * x 1 + g.2.2.2),
            (g.1 * x 2 + g.2.1) / (g.2.2.1 * x 2 + g.2.2.2),
            (g.1 * b + g.2.1) / (g.2.2.1 * b + g.2.2.2)] G := by
        have h1 := eval_update_of_notMem_vars hG0
          (fun i => (g.1 * (![a, x 1, x 2, b] : Fin 4 → K) i + g.2.1) /
            (g.2.2.1 * (![a, x 1, x 2, b] : Fin 4 → K) i + g.2.2.2)) 0
        rw [← h1]
        have hg' : update (fun i : Fin 4 => (g.1 * (![a, x 1, x 2, b] : Fin 4 → K) i + g.2.1) /
            (g.2.2.1 * (![a, x 1, x 2, b] : Fin 4 → K) i + g.2.2.2)) 0 0 =
            ![0, (g.1 * x 1 + g.2.1) / (g.2.2.1 * x 1 + g.2.2.2),
              (g.1 * x 2 + g.2.1) / (g.2.2.1 * x 2 + g.2.2.2),
              (g.1 * b + g.2.1) / (g.2.2.1 * b + g.2.2.2)] := by
          funext i; fin_cases i <;> simp
        rw [hg']
      rw [hF_eq, hG_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hval u u hpu hpu, hval v v hpv hpv, hval u v hpu hpv, hval v u hpv hpu]
    ring
  rw [hexp u u, hexp v v, hexp u v, hexp v u] at hcross
  have hfac_det : (u - v) ^ 2 * eval x D = 0 := by
    simp only [D, map_sub, map_mul]
    linear_combination hcross
  exact (mul_eq_zero.mp hfac_det).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr huv_ne))

/-- `SplitLevel` is invariant both ways under invertible common Möbius maps. -/
theorem splitLevel_cubePull_const_iff [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {g : K × K × K × K} (hg : gdet g ≠ 0) :
    SplitLevel (cubePull R (fun _ ↦ g)) ↔ SplitLevel R := by
  refine ⟨fun h => ?_, splitLevel_cubePull_const hR hg⟩
  have h1 := splitLevel_cubePull_const (polyMA_cubePull R _) (by rwa [gdet_gadj]) h
  rw [cubePull_const_gadj hR] at h1
  unfold SplitLevel levelPoly at h1 ⊢
  rw [map_mul, rename_C, pderiv_C_mul, pderiv_C_mul, pderiv_C_mul] at h1
  have hu : C (gdet g ^ 8) * C (gdet g ^ 8) ≠ (0 : MvPolynomial (Fin 4) K) :=
    mul_ne_zero (C_ne_zero.mpr (pow_ne_zero 8 hg)) (C_ne_zero.mpr (pow_ne_zero 8 hg))
  have h2 : C (gdet g ^ 8) * C (gdet g ^ 8) *
      (pderiv 3 (rename levelMap R) * pderiv 0 (rename levelMap R) -
        rename levelMap R * pderiv 0 (pderiv 3 (rename levelMap R))) = 0 := by
    linear_combination h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hu)

/-- Scaling by a nonzero constant preserves `LevelDatumReg`. -/
theorem levelDatumReg_C_mul_iff {R : MvPolynomial (Fin 8) K} {u : K} (hu : u ≠ 0) :
    LevelDatumReg (C u * R) ↔ LevelDatumReg R := by
  have hslope : ∀ w : Fin 8 → K, slope (evalP (C u * R)) w = u * slope (evalP R) w := fun w => by
    simp only [slope, evalP, map_mul, eval_C]; ring
  have hsolve : ∀ w : Fin 8 → K, solve (evalP (C u * R)) w = solve (evalP R) w := fun w => by
    simp only [solve, hslope, evalP, map_mul, eval_C]
    by_cases hs : slope (evalP R) w = 0
    · simp [hs]
    · field_simp [hu, hs]
  unfold LevelDatumReg
  constructor <;> rintro ⟨a₀, a₁, a₂, h1, h2⟩ <;> refine ⟨a₀, a₁, a₂, ?_, ?_⟩
  · rw [hslope] at h1; exact right_ne_zero_of_mul h1
  · rw [hsolve, hslope] at h2; exact right_ne_zero_of_mul h2
  · rw [hslope]; exact mul_ne_zero hu h1
  · rw [hsolve, hslope]; exact mul_ne_zero hu h2

/-- Helper: at a point `x : Fin 3 → K` off the pole of `g`, `eval ![x 0, x 1, x 2, 0]` of
`levelPivot (cubePull R g)` and `levelConst (cubePull R g)` are linear combinations of
`levelPivot R` and `levelConst R` at `M x` with determinant `κ² · gdet g`. -/
private theorem levelPivot_const_cubePull_at [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {g : K × K × K × K} (hg : gdet g ≠ 0) (x : Fin 3 → K)
    (hx : ∀ i : Fin 3, g.2.2.1 * x i + g.2.2.2 ≠ 0) :
    let R' := cubePull R (fun _ ↦ g)
    let M : K → K := fun t => (g.1 * t + g.2.1) / (g.2.2.1 * t + g.2.2.2)
    let κ := (g.2.2.1 * x 0 + g.2.2.2) * (g.2.2.1 * x 1 + g.2.2.2) ^ 3 *
      (g.2.2.1 * x 2 + g.2.2.2) ^ 3
    eval ![x 0, x 1, x 2, 0] (levelPivot R') =
      κ * (g.1 * eval ![M (x 0), M (x 1), M (x 2), 0] (levelPivot R) +
        g.2.2.1 * eval ![M (x 0), M (x 1), M (x 2), 0] (levelConst R)) ∧
    eval ![x 0, x 1, x 2, 0] (levelConst R') =
      κ * (g.2.1 * eval ![M (x 0), M (x 1), M (x 2), 0] (levelPivot R) +
        g.2.2.2 * eval ![M (x 0), M (x 1), M (x 2), 0] (levelConst R)) := by
  intro R' M κ
  have hR' : PolyMA R' := polyMA_cubePull R _
  obtain ⟨y₁, y₂, hy_ne, hy₁, hy₂⟩ := exists_two_nonpole (cd_ne_zero_of_gdet hg)
  have hboth : ∀ y : K, g.2.2.1 * y + g.2.2.2 ≠ 0 →
      y * eval ![x 0, x 1, x 2, 0] (levelPivot R') + eval ![x 0, x 1, x 2, 0] (levelConst R') =
        κ * ((g.1 * y + g.2.1) * eval ![M (x 0), M (x 1), M (x 2), 0] (levelPivot R) +
          (g.2.2.1 * y + g.2.2.2) * eval ![M (x 0), M (x 1), M (x 2), 0] (levelConst R)) := by
    intro y hy
    have hL'_aff : eval ![x 0, x 1, x 2, y] (levelPoly R') =
        y * eval ![x 0, x 1, x 2, 0] (levelPivot R') + eval ![x 0, x 1, x 2, 0] (levelConst R') := by
      conv_lhs => rw [levelPoly_eq R']
      rw [map_add, map_mul, eval_X]
      have hup : (![x 0, x 1, x 2, y] : Fin 4 → K) = update ![x 0, x 1, x 2, 0] 3 y := by
        ext i; fin_cases i <;> rfl
      rw [hup, update_self,
        eval_update_of_notMem_vars (show (3 : Fin 4) ∉ (levelPivot R').vars from (aff_levelPoly hR').eq.2),
        eval_update_of_notMem_vars (notMem_vars_levelConst hR')]
    rw [← hL'_aff, eval_levelPoly_cubePull_const hR g ![x 0, x 1, x 2, y]
      (fun i => by fin_cases i <;> simp [hx, hy])]
    have hL_aff : eval (fun i => (g.1 * (![x 0, x 1, x 2, y] : Fin 4 → K) i + g.2.1) /
        (g.2.2.1 * (![x 0, x 1, x 2, y] : Fin 4 → K) i + g.2.2.2)) (levelPoly R) =
        M y * eval ![M (x 0), M (x 1), M (x 2), 0] (levelPivot R) +
          eval ![M (x 0), M (x 1), M (x 2), 0] (levelConst R) := by
      conv_lhs => rw [levelPoly_eq R]
      rw [map_add, map_mul, eval_X]
      have hup : (fun i : Fin 4 => (g.1 * (![x 0, x 1, x 2, y] : Fin 4 → K) i + g.2.1) /
          (g.2.2.1 * (![x 0, x 1, x 2, y] : Fin 4 → K) i + g.2.2.2)) =
          update ![M (x 0), M (x 1), M (x 2), 0] 3 (M y) := by
        funext i; fin_cases i <;> rfl
      rw [hup,
        eval_update_of_notMem_vars (show (3 : Fin 4) ∉ (levelPivot R).vars from (aff_levelPoly hR).eq.2),
        eval_update_of_notMem_vars (notMem_vars_levelConst hR)]
      rfl
    rw [hL_aff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, M, κ]
    field_simp [hy]
  have e1 := hboth y₁ hy₁
  have e2 := hboth y₂ hy₂
  have hA : eval ![x 0, x 1, x 2, 0] (levelPivot R') =
      κ * (g.1 * eval ![M (x 0), M (x 1), M (x 2), 0] (levelPivot R) +
        g.2.2.1 * eval ![M (x 0), M (x 1), M (x 2), 0] (levelConst R)) := by
    have hdiff : (y₁ - y₂) * (eval ![x 0, x 1, x 2, 0] (levelPivot R') -
        κ * (g.1 * eval ![M (x 0), M (x 1), M (x 2), 0] (levelPivot R) +
          g.2.2.1 * eval ![M (x 0), M (x 1), M (x 2), 0] (levelConst R))) = 0 := by
      linear_combination e1 - e2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hy_ne))
  exact ⟨hA, by linear_combination e1 - y₁ * hA⟩

/-- One-way transport of `¬ LevelDatumReg` for a split rule with nonzero pivot:
if `PolyMA R`, `SplitLevel R`, `levelPivot R ≠ 0`, `gdet g ≠ 0`, and `¬ LevelDatumReg R`,
then `¬ LevelDatumReg (cubePull R (fun _ ↦ g))`. -/
theorem not_levelDatumReg_cubePull_const [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hsp : SplitLevel R) (hpiv : levelPivot R ≠ 0) {g : K × K × K × K} (hg : gdet g ≠ 0)
    (hnreg : ¬ LevelDatumReg R) : ¬ LevelDatumReg (cubePull R (fun _ ↦ g)) := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  set R' := cubePull R (fun _ ↦ g)
  have hR' : PolyMA R' := polyMA_cubePull R _
  by_cases hpiv' : levelPivot R' = 0
  · rintro ⟨a₀, a₁, a₂, h1, _⟩
    rw [slope_evalP_loPt hR', hpiv', map_zero] at h1
    exact h1 rfl
  -- Step 1: Factor `levelPoly R = rename embLeft S * rename embRight c₀` with `c₀` primitive in `y`
  have hL0 : levelPoly R ≠ 0 := fun h0 => hpiv (by unfold levelPivot; rw [h0, map_zero])
  obtain ⟨F, G, hFG, hF0, _, _, hF3, hG_aff, hG_f0⟩ := splitLevel_factor_over_K hR hsp hL0
  have hGp_ne : pderiv 3 G ≠ 0 := by
    intro h0
    apply hpiv
    unfold levelPivot
    rw [hFG, pderiv_mul, pderiv_eq_zero_of_notMem_vars hF3, h0]; ring
  obtain ⟨q, δG, γG, hδG, hγG, hrelG, hq0⟩ := exists_coprime_split (zs 3 G) (pderiv 3 G) hGp_ne
  have hγG_ne : γG ≠ 0 := right_ne_zero_of_mul (hγG ▸ hGp_ne)
  have hG_eq : G = q * (X 3 * γG + δG) := by
    have := hG_aff.eq.1
    rw [hγG, hδG] at this
    linear_combination this
  have hq3 : (3 : Fin 4) ∉ q.vars := (notMem_vars_factors hγG hq0 hγG_ne hG_aff.eq.2).1
  have hγG3 : (3 : Fin 4) ∉ γG.vars := (notMem_vars_factors hγG hq0 hγG_ne hG_aff.eq.2).2
  have hγG0 : (0 : Fin 4) ∉ γG.vars :=
    (notMem_vars_factors hγG hq0 hγG_ne (notMem_vars_pderiv 3 hG_f0)).2
  have hδG3 : (3 : Fin 4) ∉ δG.vars := by
    by_cases h : δG = 0
    · simp [h]
    · exact (notMem_vars_factors hδG hq0 h (notMem_vars_zs_self 3 G)).2
  have hδG0 : (0 : Fin 4) ∉ δG.vars := by
    by_cases h : δG = 0
    · simp [h]
    · exact (notMem_vars_factors hδG hq0 h (notMem_vars_zs hG_f0)).2
  have hFq3 : (3 : Fin 4) ∉ (F * q).vars := notMem_vars_mul hF3 hq3
  have hprojL : LeftInverse (![0, 1, 2, 0] : Fin 4 → Fin 3) embLeft := by intro i; fin_cases i <;> rfl
  have hprojM : LeftInverse (![0, 0, 1, 0] : Fin 4 → Fin 2) embMid := by intro i; fin_cases i <;> rfl
  obtain ⟨S, hS⟩ := exists_rename_eq_of_vars_subset_range (F * q) embLeft hprojL.injective
    (fun v hv => by
      have hv3 : v ≠ 3 := by rintro rfl; exact hFq3 (Finset.mem_coe.mp hv)
      fin_cases v
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact absurd rfl hv3)
  obtain ⟨γ₂, hγ₂⟩ := exists_rename_eq_of_vars_subset_range γG embMid hprojM.injective
    (fun v hv => by
      have hv0 : v ≠ 0 := by rintro rfl; exact hγG0 (Finset.mem_coe.mp hv)
      have hv3 : v ≠ 3 := by rintro rfl; exact hγG3 (Finset.mem_coe.mp hv)
      fin_cases v
      · exact absurd rfl hv0
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact absurd rfl hv3)
  obtain ⟨δ₂, hδ₂⟩ := exists_rename_eq_of_vars_subset_range δG embMid hprojM.injective
    (fun v hv => by
      have hv0 : v ≠ 0 := by rintro rfl; exact hδG0 (Finset.mem_coe.mp hv)
      have hv3 : v ≠ 3 := by rintro rfl; exact hδG3 (Finset.mem_coe.mp hv)
      fin_cases v
      · exact absurd rfl hv0
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact absurd rfl hv3)
  have hS_ne : S ≠ 0 := fun h0 => mul_ne_zero hF0 hq0 (by rw [← hS, h0, map_zero])
  have hγ₂_ne : γ₂ ≠ 0 := fun h0 => hγG_ne (by rw [← hγ₂, h0, map_zero])
  have hrel₂ : IsRelPrime γ₂ δ₂ := by
    intro d hdγ hdδ
    have hu := hrelG (hδ₂ ▸ map_dvd (rename embMid) hdδ) (hγ₂ ▸ map_dvd (rename embMid) hdγ)
    have hu' := hu.map (rename (![0, 0, 1, 0] : Fin 4 → Fin 2))
    rwa [rename_rename, hprojM.comp_eq_id, rename_id] at hu'
  have hrm : (embRight ∘ midToLeft : Fin 2 → Fin 4) = embMid := by funext i; fin_cases i <;> rfl
  have hfac : levelPoly R = rename embLeft S *
      rename embRight (X 2 * rename midToLeft γ₂ + rename midToLeft δ₂) := by
    rw [hFG, hG_eq, ← mul_assoc, ← hS]
    congr 1
    rw [map_add, map_mul, rename_X, rename_rename, rename_rename, hrm, hγ₂, hδ₂]
    rfl
  -- Step 2: `clearComp S ![X 0, X 1, -δ₂] ![1, 1, γ₂] = 0`
  have hPS0 : clearComp S ![X 0, X 1, -δ₂] ![1, 1, γ₂] = 0 :=
    clearComp_S_eq_zero_of_not_levelDatumReg hR hfac hS_ne hγ₂_ne hrel₂ hnreg
  -- Step 3: Descend `levelPivot R'` and `levelConst R'` to `Fin 3`
  have h3p' : (3 : Fin 4) ∉ (levelPivot R').vars := (aff_levelPoly hR').eq.2
  have h3c' : (3 : Fin 4) ∉ (levelConst R').vars := notMem_vars_levelConst hR'
  obtain ⟨A', hA'⟩ := exists_rename_eq_of_vars_subset_range (levelPivot R') embLeft hprojL.injective
    (fun v hv => by
      have hv3 : v ≠ 3 := by rintro rfl; exact h3p' (Finset.mem_coe.mp hv)
      fin_cases v
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact absurd rfl hv3)
  obtain ⟨B', hB'⟩ := exists_rename_eq_of_vars_subset_range (levelConst R') embLeft hprojL.injective
    (fun v hv => by
      have hv3 : v ≠ 3 := by rintro rfl; exact h3c' (Finset.mem_coe.mp hv)
      fin_cases v
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact absurd rfl hv3)
  have hA'_ne : A' ≠ 0 := fun h0 => hpiv' (by rw [← hA', h0, map_zero])
  have hA'_eval : ∀ x : Fin 3 → K, eval x A' = eval ![x 0, x 1, x 2, 0] (levelPivot R') := fun x => by
    rw [← hA', eval_rename]
    have : (![x 0, x 1, x 2, 0] : Fin 4 → K) ∘ embLeft = x := by funext i; fin_cases i <;> rfl
    rw [this]
  have hB'_eval : ∀ x : Fin 3 → K, eval x B' = eval ![x 0, x 1, x 2, 0] (levelConst R') := fun x => by
    rw [← hB', eval_rename]
    have : (![x 0, x 1, x 2, 0] : Fin 4 → K) ∘ embLeft = x := by funext i; fin_cases i <;> rfl
    rw [this]
  -- Step 4: `Ppole := C c * (-B') + C d * A' ≠ 0` (its value at `x` is `κ * gdet g * levelPivot R (M x)`)
  set Ppole : MvPolynomial (Fin 3) K := C g.2.2.1 * (-B') + C g.2.2.2 * A'
  have hcd := cd_ne_zero_of_gdet hg
  have hPpole_eval : ∀ (x : Fin 3 → K) (_ : ∀ i, g.2.2.1 * x i + g.2.2.2 ≠ 0),
      eval x Ppole =
        (g.2.2.1 * x 0 + g.2.2.2) * (g.2.2.1 * x 1 + g.2.2.2) ^ 3 *
        (g.2.2.1 * x 2 + g.2.2.2) ^ 3 * gdet g *
        eval ![(g.1 * x 0 + g.2.1) / (g.2.2.1 * x 0 + g.2.2.2),
          (g.1 * x 1 + g.2.1) / (g.2.2.1 * x 1 + g.2.2.2),
          (g.1 * x 2 + g.2.1) / (g.2.2.1 * x 2 + g.2.2.2), 0] (levelPivot R) := by
    intro x hx
    obtain ⟨h1, h2⟩ := levelPivot_const_cubePull_at hR hg x hx
    simp only [Ppole, map_add, map_mul, map_neg, eval_C, hA'_eval, hB'_eval, R', h1, h2, gdet]
    ring
  have hPpole_ne : Ppole ≠ 0 := by
    intro h0
    have hcd_adj := cd_ne_zero_of_gdet (by rwa [gdet_gadj] : gdet (gadj g) ≠ 0)
    have hden_w : (∏ i : Fin 4, (C (gadj g).2.2.1 * X i + C (gadj g).2.2.2 :
        MvPolynomial (Fin 4) K)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => linear_ne_zero_fin hcd_adj
    apply hpiv
    refine eq_zero_of_eval_eq_zero_on_nonzero_locus hden_w fun w hw => ?_
    rw [map_prod] at hw
    have hw' : ∀ i : Fin 4, (gadj g).2.2.1 * w i + (gadj g).2.2.2 ≠ 0 := fun i => by
      have := (Finset.prod_ne_zero_iff.mp hw) i (mem_univ i)
      simpa using this
    let x : Fin 3 → K := fun i =>
      ((gadj g).1 * w i.castSucc + (gadj g).2.1) /
        ((gadj g).2.2.1 * w i.castSucc + (gadj g).2.2.2)
    have hden_eq : ∀ i : Fin 3,
        g.2.2.1 * x i + g.2.2.2 = gdet g / (-g.2.2.1 * w i.castSucc + g.1) := fun i => by
      have hd : -g.2.2.1 * w i.castSucc + g.1 ≠ 0 := by simpa [gadj] using hw' i.castSucc
      have hxd : x i * (-g.2.2.1 * w i.castSucc + g.1) = g.2.2.2 * w i.castSucc - g.2.1 := by
        simp only [x, gadj]; rw [div_mul_cancel₀ _ hd]; ring
      rw [eq_div_iff hd]; simp only [gdet]; linear_combination g.2.2.1 * hxd
    have hx_den : ∀ i : Fin 3, g.2.2.1 * x i + g.2.2.2 ≠ 0 := fun i => by
      rw [hden_eq i]; exact div_ne_zero hg (by simpa [gadj] using hw' i.castSucc)
    have hMx : ∀ i : Fin 3,
        (g.1 * x i + g.2.1) / (g.2.2.1 * x i + g.2.2.2) = w i.castSucc := fun i => by
      have hd : -g.2.2.1 * w i.castSucc + g.1 ≠ 0 := by simpa [gadj] using hw' i.castSucc
      have hxd : x i * (-g.2.2.1 * w i.castSucc + g.1) = g.2.2.2 * w i.castSucc - g.2.1 := by
        simp only [x, gadj]; rw [div_mul_cancel₀ _ hd]; ring
      rw [div_eq_iff (hx_den i), hden_eq i]
      rw [mul_div_assoc' (w i.castSucc), eq_div_iff hd]
      simp only [gdet]; linear_combination g.1 * hxd
    have hp0 : eval x Ppole = 0 := by rw [h0, map_zero]
    rw [hPpole_eval x hx_den] at hp0
    have hκ : (g.2.2.1 * x 0 + g.2.2.2) * (g.2.2.1 * x 1 + g.2.2.2) ^ 3 *
        (g.2.2.1 * x 2 + g.2.2.2) ^ 3 * gdet g ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (hx_den 0) (pow_ne_zero 3 (hx_den 1)))
        (pow_ne_zero 3 (hx_den 2))) hg
    have hw0 := (mul_eq_zero.mp hp0).resolve_left hκ
    have hvec : (![(g.1 * x 0 + g.2.1) / (g.2.2.1 * x 0 + g.2.2.2),
        (g.1 * x 1 + g.2.1) / (g.2.2.1 * x 1 + g.2.2.2),
        (g.1 * x 2 + g.2.1) / (g.2.2.1 * x 2 + g.2.2.2), 0] : Fin 4 → K) = update w 3 0 := by
      funext i; fin_cases i
      · exact hMx 0
      · exact hMx 1
      · exact hMx 2
      · rfl
    rw [hvec,
      eval_update_of_notMem_vars (show (3 : Fin 4) ∉ (levelPivot R).vars from (aff_levelPoly hR).eq.2)]
      at hw0
    exact hw0
  -- Step 5: `U' := clearComp A' ![X 1, X 2, -B'] ![1, 1, A'] = 0`
  set U' : MvPolynomial (Fin 3) K := clearComp A' ![X 1, X 2, -B'] ![1, 1, A']
  have hden3 : (∏ i : Fin 3, (C g.2.2.1 * X i + C g.2.2.2 : MvPolynomial (Fin 3) K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => linear_ne_zero_fin hcd
  have hU'_zero : U' = 0 := by
    refine eq_zero_of_eval_eq_zero_on_nonzero_locus
      (mul_ne_zero (mul_ne_zero hden3 hA'_ne) hPpole_ne) fun x hx => ?_
    rw [map_mul, map_mul, map_prod] at hx
    have hx_den : ∀ i : Fin 3, g.2.2.1 * x i + g.2.2.2 ≠ 0 := fun i => by
      have := (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul hx))) i (mem_univ i)
      simpa using this
    have hAx : eval x A' ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hx)
    have hPx : eval x Ppole ≠ 0 := right_ne_zero_of_mul hx
    set x₃ := -eval x B' / eval x A'
    have hx₃_den : g.2.2.1 * x₃ + g.2.2.2 ≠ 0 := by
      have : g.2.2.1 * x₃ + g.2.2.2 = eval x Ppole / eval x A' := by
        simp only [x₃, Ppole, map_add, map_mul, map_neg, eval_C]
        field_simp [hAx]
      rw [this]; exact div_ne_zero hPx hAx
    let M : K → K := fun t => (g.1 * t + g.2.1) / (g.2.2.1 * t + g.2.2.2)
    have hAR_ne : eval ![M (x 0), M (x 1), M (x 2), 0] (levelPivot R) ≠ 0 := by
      rw [hPpole_eval x hx_den] at hPx
      exact right_ne_zero_of_mul hPx
    have hL'_zero : eval ![x 0, x 1, x 2, x₃] (levelPoly R') = 0 := by
      conv_lhs => rw [levelPoly_eq R', ← hA', ← hB']
      rw [map_add, map_mul, eval_X, eval_rename, eval_rename]
      have hx_eq : (![x 0, x 1, x 2, x₃] : Fin 4 → K) ∘ embLeft = x := by
        funext i; fin_cases i <;> rfl
      rw [hx_eq]
      simp only [Matrix.cons_val, x₃]
      field_simp [hAx]; ring
    have hL_zero : eval ![M (x 0), M (x 1), M (x 2), M x₃] (levelPoly R) = 0 := by
      have h1 := eval_levelPoly_cubePull_const hR g ![x 0, x 1, x 2, x₃]
        (fun i => by fin_cases i <;> simp [hx_den, hx₃_den])
      rw [hL'_zero] at h1
      have hfac_ne : (g.2.2.1 * x 0 + g.2.2.2) * (g.2.2.1 * x 1 + g.2.2.2) ^ 3 *
          (g.2.2.1 * x 2 + g.2.2.2) ^ 3 * (g.2.2.1 * x₃ + g.2.2.2) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (hx_den 0) (pow_ne_zero 3 (hx_den 1)))
          (pow_ne_zero 3 (hx_den 2))) hx₃_den
      have h2 := (mul_eq_zero.mp h1.symm).resolve_left hfac_ne
      have hf : (fun i : Fin 4 => (g.1 * (![x 0, x 1, x 2, x₃] : Fin 4 → K) i + g.2.1) /
          (g.2.2.1 * (![x 0, x 1, x 2, x₃] : Fin 4 → K) i + g.2.2.2)) =
          ![M (x 0), M (x 1), M (x 2), M x₃] := by funext i; fin_cases i <;> rfl
      rwa [hf] at h2
    -- Express `levelPivot R` via `hfac`
    have hpivR_eq : levelPivot R = rename embLeft S * rename embMid γ₂ := by
      have hfac' : levelPoly R =
          X 3 * (rename embLeft S * rename embMid γ₂) + rename embLeft S * rename embMid δ₂ := by
        rw [hfac, map_add, map_mul, rename_X, rename_rename, rename_rename, hrm]
        have : embRight 2 = 3 := rfl
        rw [this]; ring
      have hfS : (3 : Fin 4) ∉ (rename embLeft S).vars := by
        intro hm; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename embLeft S hm)
        fin_cases i <;> simp [embLeft] at hi
      have hfγ : (3 : Fin 4) ∉ (rename embMid γ₂).vars := by
        intro hm; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename embMid γ₂ hm)
        fin_cases i <;> simp [embMid] at hi
      have hfδ : (3 : Fin 4) ∉ (rename embMid δ₂).vars := by
        intro hm; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename embMid δ₂ hm)
        fin_cases i <;> simp [embMid] at hi
      unfold levelPivot
      rw [hfac', map_add, pderiv_mul, pderiv_X_self,
        pderiv_eq_zero_of_notMem_vars (notMem_vars_mul hfS hfγ),
        pderiv_eq_zero_of_notMem_vars (notMem_vars_mul hfS hfδ)]
      ring
    have hSγ_ne : eval ![M (x 0), M (x 1), M (x 2)] S * eval ![M (x 1), M (x 2)] γ₂ ≠ 0 := by
      rw [hpivR_eq, map_mul, eval_rename, eval_rename] at hAR_ne
      have eL : (![M (x 0), M (x 1), M (x 2), 0] : Fin 4 → K) ∘ embLeft = ![M (x 0), M (x 1), M (x 2)] := by
        funext i; fin_cases i <;> rfl
      have eM : (![M (x 0), M (x 1), M (x 2), 0] : Fin 4 → K) ∘ embMid = ![M (x 1), M (x 2)] := by
        funext i; fin_cases i <;> rfl
      rwa [eL, eM] at hAR_ne
    have hSM_ne : eval ![M (x 0), M (x 1), M (x 2)] S ≠ 0 := left_ne_zero_of_mul hSγ_ne
    have hγM_ne : eval ![M (x 1), M (x 2)] γ₂ ≠ 0 := right_ne_zero_of_mul hSγ_ne
    have hMx₃ : M x₃ = -eval ![M (x 1), M (x 2)] δ₂ / eval ![M (x 1), M (x 2)] γ₂ := by
      rw [hfac, map_mul, eval_rename, eval_rename] at hL_zero
      have eL : (![M (x 0), M (x 1), M (x 2), M x₃] : Fin 4 → K) ∘ embLeft =
          ![M (x 0), M (x 1), M (x 2)] := by funext i; fin_cases i <;> rfl
      have eR : (![M (x 0), M (x 1), M (x 2), M x₃] : Fin 4 → K) ∘ embRight =
          ![M (x 1), M (x 2), M x₃] := by funext i; fin_cases i <;> rfl
      rw [eL, eR] at hL_zero
      have hc0 := (mul_eq_zero.mp hL_zero).resolve_left hSM_ne
      rw [map_add, map_mul, eval_X, eval_rename, eval_rename] at hc0
      have eM : (![M (x 1), M (x 2), M x₃] : Fin 3 → K) ∘ midToLeft = ![M (x 1), M (x 2)] := by
        funext i; fin_cases i <;> rfl
      rw [eM] at hc0
      simp only [Matrix.cons_val] at hc0
      rw [eq_div_iff hγM_ne]
      linear_combination hc0
    have hS_up : eval ![M (x 1), M (x 2), M x₃] S = 0 := by
      have hDS : ∀ k : Fin 3,
          aeval ![M (x 1), M (x 2)] ((![1, 1, γ₂] : Fin 3 → MvPolynomial (Fin 2) K) k) ≠ 0 := by
        intro k; fin_cases k <;> simp [hγM_ne]
      have hm := map_clearComp (aeval ![M (x 1), M (x 2)]) S ![X 0, X 1, -δ₂] ![1, 1, γ₂] hDS
      rw [hPS0, map_zero] at hm
      have hpow : (∏ k : Fin 3, aeval ![M (x 1), M (x 2)]
          ((![1, 1, γ₂] : Fin 3 → MvPolynomial (Fin 2) K) k)) ^ S.totalDegree ≠ 0 :=
        pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun k _ => hDS k)
      have hval : eval (fun k : Fin 3 =>
          aeval ![M (x 1), M (x 2)] ((![X 0, X 1, -δ₂] : Fin 3 → MvPolynomial (Fin 2) K) k) /
          aeval ![M (x 1), M (x 2)] ((![1, 1, γ₂] : Fin 3 → MvPolynomial (Fin 2) K) k)) S = 0 :=
        (mul_eq_zero.mp hm.symm).resolve_left hpow
      have hfun : (![M (x 1), M (x 2), M x₃] : Fin 3 → K) = fun k =>
          aeval ![M (x 1), M (x 2)] ((![X 0, X 1, -δ₂] : Fin 3 → MvPolynomial (Fin 2) K) k) /
          aeval ![M (x 1), M (x 2)] ((![1, 1, γ₂] : Fin 3 → MvPolynomial (Fin 2) K) k) := by
        funext k; fin_cases k <;> simp [hMx₃]
      rw [hfun]; exact hval
    -- Both `levelPivot R` and `levelConst R` vanish at `(M x₁, M x₂, M x₃, 0)` since `S = 0` there
    have hconstR_eq : levelConst R = rename embLeft S * rename embMid δ₂ := by
      have hfac' : levelPoly R =
          X 3 * (rename embLeft S * rename embMid γ₂) + rename embLeft S * rename embMid δ₂ := by
        rw [hfac, map_add, map_mul, rename_X, rename_rename, rename_rename, hrm]
        have : embRight 2 = 3 := rfl
        rw [this]; ring
      unfold levelConst; rw [hfac', hpivR_eq]; ring
    have hAR_up : eval ![M (x 1), M (x 2), M x₃, 0] (levelPivot R) = 0 := by
      rw [hpivR_eq, map_mul, eval_rename]
      have eL : (![M (x 1), M (x 2), M x₃, 0] : Fin 4 → K) ∘ embLeft = ![M (x 1), M (x 2), M x₃] := by
        funext i; fin_cases i <;> rfl
      rw [eL, hS_up, zero_mul]
    have hBR_up : eval ![M (x 1), M (x 2), M x₃, 0] (levelConst R) = 0 := by
      rw [hconstR_eq, map_mul, eval_rename]
      have eL : (![M (x 1), M (x 2), M x₃, 0] : Fin 4 → K) ∘ embLeft = ![M (x 1), M (x 2), M x₃] := by
        funext i; fin_cases i <;> rfl
      rw [eL, hS_up, zero_mul]
    have hA'_up : eval ![x 1, x 2, x₃] A' = 0 := by
      rw [hA'_eval]
      have hxup : ∀ i : Fin 3, g.2.2.1 * (![x 1, x 2, x₃] : Fin 3 → K) i + g.2.2.2 ≠ 0 := by
        intro i; fin_cases i <;> simp [hx_den, hx₃_den]
      obtain ⟨h1, _⟩ := levelPivot_const_cubePull_at hR hg ![x 1, x 2, x₃] hxup
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, R'] at h1 ⊢
      rw [h1, hAR_up, hBR_up]; ring
    have hDA : ∀ k : Fin 3, aeval x ((![1, 1, A'] : Fin 3 → MvPolynomial (Fin 3) K) k) ≠ 0 := by
      intro k; fin_cases k <;> simp [hAx]
    have hm := map_clearComp (aeval x) A' ![X 1, X 2, -B'] ![1, 1, A'] hDA
    have hfun : (fun k : Fin 3 =>
        aeval x ((![X 1, X 2, -B'] : Fin 3 → MvPolynomial (Fin 3) K) k) /
        aeval x ((![1, 1, A'] : Fin 3 → MvPolynomial (Fin 3) K) k)) = ![x 1, x 2, x₃] := by
      funext k; fin_cases k <;> simp [x₃]
    change aeval x U' = _
    rw [hm, hfun]
    exact mul_eq_zero_of_right _ hA'_up
  -- Step 6: Since `U' = 0`, no `(a₀, a₁, a₂)` can be a regular level datum of `R'`
  rintro ⟨a₀, a₁, a₂, h1, h2⟩
  have h1' : eval ![a₀, a₁, a₂] A' ≠ 0 := by
    have hev := hA'_eval ![a₀, a₁, a₂]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hev
    rwa [slope_evalP_loPt hR', ← hev] at h1
  have hsol : solve (evalP R') (loPt a₀ a₁ a₂ 0) =
      -eval ![a₀, a₁, a₂] B' / eval ![a₀, a₁, a₂] A' := by
    have hevA := hA'_eval ![a₀, a₁, a₂]
    have hevB := hB'_eval ![a₀, a₁, a₂]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hevA hevB
    rw [solve_evalP_loPt hR', ← hevA, ← hevB]
  have hDA : ∀ k : Fin 3,
      aeval ![a₀, a₁, a₂] ((![1, 1, A'] : Fin 3 → MvPolynomial (Fin 3) K) k) ≠ 0 := by
    intro k; fin_cases k <;> simp [h1']
  have hm := map_clearComp (aeval ![a₀, a₁, a₂]) A' ![X 1, X 2, -B'] ![1, 1, A'] hDA
  rw [show clearComp A' ![X 1, X 2, -B'] ![1, 1, A'] = U' from rfl, hU'_zero, map_zero] at hm
  have hpow : (∏ k : Fin 3, aeval ![a₀, a₁, a₂]
      ((![1, 1, A'] : Fin 3 → MvPolynomial (Fin 3) K) k)) ^ A'.totalDegree ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun k _ => hDA k)
  have hval : eval (fun k : Fin 3 =>
      aeval ![a₀, a₁, a₂] ((![X 1, X 2, -B'] : Fin 3 → MvPolynomial (Fin 3) K) k) /
      aeval ![a₀, a₁, a₂] ((![1, 1, A'] : Fin 3 → MvPolynomial (Fin 3) K) k)) A' = 0 :=
    (mul_eq_zero.mp hm.symm).resolve_left hpow
  have hfun : (![a₁, a₂, solve (evalP R') (loPt a₀ a₁ a₂ 0)] : Fin 3 → K) = fun k =>
      aeval ![a₀, a₁, a₂] ((![X 1, X 2, -B'] : Fin 3 → MvPolynomial (Fin 3) K) k) /
      aeval ![a₀, a₁, a₂] ((![1, 1, A'] : Fin 3 → MvPolynomial (Fin 3) K) k) := by
    funext k; fin_cases k <;> simp [hsol]
  apply h2
  have hevA2 := hA'_eval ![a₁, a₂, solve (evalP R') (loPt a₀ a₁ a₂ 0)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hevA2
  rw [slope_evalP_loPt hR', ← hevA2, hfun]
  exact hval

/-- `LevelDatumReg` is invariant both ways under invertible common Möbius maps for a split rule
whose level pivot is nonzero before and after the map. -/
theorem levelDatumReg_cubePull_const_iff [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hsp : SplitLevel R) (hpiv : levelPivot R ≠ 0) {g : K × K × K × K} (hg : gdet g ≠ 0)
    (hpiv' : levelPivot (cubePull R (fun _ ↦ g)) ≠ 0) :
    LevelDatumReg (cubePull R (fun _ ↦ g)) ↔ LevelDatumReg R := by
  constructor
  · intro h
    by_contra hn
    exact not_levelDatumReg_cubePull_const hR hsp hpiv hg hn h
  · intro h
    by_contra hn'
    have hsp' := splitLevel_cubePull_const hR hg hsp
    have hback := not_levelDatumReg_cubePull_const (polyMA_cubePull R _) hsp' hpiv'
      (by rwa [gdet_gadj]) hn'
    rw [cubePull_const_gadj hR, levelDatumReg_C_mul_iff (pow_ne_zero 8 hg)] at hback
    exact hback h

/-! ## Section 3: Generic common Möbius map achieving `HasFullEndpointDegrees` -/

/-- **Prerequisite 2 (`HasFullEndpointDegrees`) discharged (Lemma 90.2)**:
for any `PolyMA R` with `SplitLevel R` and `¬ TypeAlpha R` over a characteristic-zero field `K`,
there exists an invertible common Möbius map `g = (a, 1, 1, 0)` (`gdet g = -1 ≠ 0`) such that
`HasFullEndpointDegrees (cubePull R (fun _ ↦ g))`. -/
theorem exists_mobius_hasFullEndpointDegrees [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (hsp : SplitLevel R) (hnTA : ¬ TypeAlpha R) :
    ∃ g : K × K × K × K, gdet g ≠ 0 ∧ HasFullEndpointDegrees (cubePull R (fun _ ↦ g)) := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hL0 : levelPoly R ≠ 0 := hnTA
  obtain ⟨F, G, hFG, hF0, hG0, _, hF3, _, hG0'⟩ := splitLevel_factor_over_K hR hsp hL0
  let φ : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 3) K := aeval ![X 0, X 1, X 2, X 0]
  have hφF : φ F ≠ 0 := by
    have hprojL : LeftInverse (![0, 1, 2, 0] : Fin 4 → Fin 3) embLeft := by intro i; fin_cases i <;> rfl
    obtain ⟨F', hF'⟩ := exists_rename_eq_of_vars_subset_range F embLeft hprojL.injective
      (fun v hv => by
        have hv3 : v ≠ 3 := by rintro rfl; exact hF3 (Finset.mem_coe.mp hv)
        fin_cases v
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact absurd rfl hv3)
    have hcomp : φ (rename embLeft F') = F' := by
      have : φ.comp (rename embLeft) = AlgHom.id K (MvPolynomial (Fin 3) K) := by
        apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [φ, embLeft]
      exact AlgHom.congr_fun this F'
    rw [← hF', hcomp]
    intro h0; exact hF0 (by rw [← hF', h0, map_zero])
  have hφG : φ G ≠ 0 := by
    have hprojR : LeftInverse (![0, 0, 1, 2] : Fin 4 → Fin 3) embRight := by intro i; fin_cases i <;> rfl
    obtain ⟨G', hG'⟩ := exists_rename_eq_of_vars_subset_range G embRight hprojR.injective
      (fun v hv => by
        have hv0 : v ≠ 0 := by rintro rfl; exact hG0' (Finset.mem_coe.mp hv)
        fin_cases v
        · exact absurd rfl hv0
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩)
    let τ : Fin 3 → Fin 3 := ![1, 2, 0]
    have hτ : Injective τ := by decide
    have hcomp : φ (rename embRight G') = rename τ G' := by
      have : φ.comp (rename embRight) = rename τ := by
        apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [φ, embRight, τ]
      exact AlgHom.congr_fun this G'
    rw [← hG', hcomp]
    intro h0
    have hG'0 : G' = 0 := rename_injective τ hτ (h0.trans (map_zero _).symm)
    exact hG0 (by rw [← hG', hG'0, map_zero])
  have hφL : φ (levelPoly R) ≠ 0 := by
    rw [hFG, map_mul]; exact mul_ne_zero hφF hφG
  have hne1 : (X 1 - X 0 : MvPolynomial (Fin 3) K) ≠ 0 := fun h0 => by
    have := congrArg (MvPolynomial.eval ![0, 1, 0]) h0; simp at this
  have hne2 : (X 2 - X 0 : MvPolynomial (Fin 3) K) ≠ 0 := fun h0 => by
    have := congrArg (MvPolynomial.eval ![0, 0, 1]) h0; simp at this
  obtain ⟨u, hu⟩ := exists_eval_ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero hφL hne1) hne2)
  rw [map_mul, map_mul, map_sub, map_sub, eval_X, eval_X, eval_X] at hu
  have huL : eval ![u 0, u 1, u 2, u 0] (levelPoly R) ≠ 0 := by
    have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul hu)
    rw [eval_aeval_subst] at h1
    have hfun : (fun i : Fin 4 => eval u ((![X 0, X 1, X 2, X 0] : Fin 4 → MvPolynomial (Fin 3) K) i)) =
        ![u 0, u 1, u 2, u 0] := by funext i; fin_cases i <;> simp
    rwa [hfun] at h1
  have hu1 : u 1 - u 0 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hu)
  have hu2 : u 2 - u 0 ≠ 0 := right_ne_zero_of_mul hu
  set a : K := u 0
  set g : K × K × K × K := (a, 1, 1, 0)
  have hg : gdet g ≠ 0 := by simp [g, gdet]
  set R' := cubePull R (fun _ ↦ g)
  have hR' : PolyMA R' := polyMA_cubePull R _
  have hsp' : SplitLevel R' := splitLevel_cubePull_const hR hg hsp
  refine ⟨g, hg, ?_⟩
  unfold HasFullEndpointDegrees
  rw [degreeOf_endpoints_eq_one_iff hR' hsp']
  set x₁ : K := (u 1 - a)⁻¹
  set x₂ : K := (u 2 - a)⁻¹
  have hx₁ : x₁ ≠ 0 := inv_ne_zero hu1
  have hx₂ : x₂ ≠ 0 := inv_ne_zero hu2
  have hM₁ : (a * x₁ + 1) / x₁ = u 1 := by
    rw [div_eq_iff hx₁, mul_comm (u 1) x₁]
    have hinv : (u 1 - a) * x₁ = 1 := mul_inv_cancel₀ hu1
    linear_combination -hinv
  have hM₂ : (a * x₂ + 1) / x₂ = u 2 := by
    rw [div_eq_iff hx₂, mul_comm (u 2) x₂]
    have hinv : (u 2 - a) * x₂ = 1 := mul_inv_cancel₀ hu2
    linear_combination -hinv
  intro hd11
  set L' := levelPoly R'
  have hL'_lin : ∀ x₀ x₃ : K, eval ![x₀, x₁, x₂, x₃] L' =
      eval ![0, x₁, x₂, 0] (d00 0 3 L') + x₀ * eval ![0, x₁, x₂, 0] (d10 0 3 L') +
        x₃ * eval ![0, x₁, x₂, 0] (d01 0 3 L') := fun x₀ x₃ => by
    conv_lhs => rw [show L' = levelPoly R' from rfl, levelPoly_exp2 hR', hd11]
    have hupd : (![x₀, x₁, x₂, x₃] : Fin 4 → K) = update (update ![0, x₁, x₂, 0] 0 x₀) 3 x₃ := by
      ext i; fin_cases i <;> simp
    simp only [mul_zero, add_zero, map_add, map_mul, eval_X, Matrix.cons_val_zero, Matrix.cons_val]
    rw [hupd,
      eval_update_of_notMem_vars d00_c, eval_update_of_notMem_vars d00_j,
      eval_update_of_notMem_vars d10_c, eval_update_of_notMem_vars (d10_j (aff0_levelPoly hR')),
      eval_update_of_notMem_vars (d01_c (by decide) (aff_levelPoly hR')),
      eval_update_of_notMem_vars d01_j]
  let P_lhs : Polynomial K :=
    Polynomial.C (MvPolynomial.eval ![0, x₁, x₂, 0] (d00 0 3 L')) * Polynomial.X ^ 2 +
    Polynomial.C (MvPolynomial.eval ![0, x₁, x₂, 0] (d10 0 3 L') +
      MvPolynomial.eval ![0, x₁, x₂, 0] (d01 0 3 L')) * Polynomial.X
  let P_rhs : Polynomial K :=
    Polynomial.C (x₁ ^ 3 * x₂ ^ 3) *
      aeval ![Polynomial.C a + Polynomial.X, Polynomial.C (u 1), Polynomial.C (u 2),
        Polynomial.C a + Polynomial.X] (levelPoly R)
  have hP_eval_at : ∀ t : K,
      Polynomial.eval t (aeval ![Polynomial.C a + Polynomial.X, Polynomial.C (u 1),
        Polynomial.C (u 2), Polynomial.C a + Polynomial.X] (levelPoly R)) =
      eval ![a + t, u 1, u 2, a + t] (levelPoly R) := fun t => by
    have hcomp : (Polynomial.aeval t).comp
        (aeval (![Polynomial.C a + Polynomial.X, Polynomial.C (u 1), Polynomial.C (u 2),
          Polynomial.C a + Polynomial.X] : Fin 4 → Polynomial K)) =
        aeval ![a + t, u 1, u 2, a + t] := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp
    have h1 := AlgHom.congr_fun hcomp (levelPoly R)
    simpa [Polynomial.aeval_def, Polynomial.eval₂_id] using h1
  have hP_eq : P_lhs = P_rhs := by
    apply sub_eq_zero.mp
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (s := (Set.univ : Set K) \ {0}) ?_
      (Set.infinite_univ.sdiff (Set.finite_singleton 0))
    intro t ht
    have ht0 : t ≠ 0 := by simpa using ht
    have hti : t⁻¹ ≠ 0 := inv_ne_zero ht0
    have h1 := eval_levelPoly_cubePull_const hR g ![t⁻¹, x₁, x₂, t⁻¹]
      (fun i => by fin_cases i <;> simp [g, hti, hx₁, hx₂])
    rw [hL'_lin t⁻¹ t⁻¹] at h1
    have hMt : (a * t⁻¹ + 1) / (1 * t⁻¹ + 0) = a + t := by
      field_simp [ht0]; ring
    have hev_R : eval (fun i => (g.1 * (![t⁻¹, x₁, x₂, t⁻¹] : Fin 4 → K) i + g.2.1) /
        (g.2.2.1 * (![t⁻¹, x₁, x₂, t⁻¹] : Fin 4 → K) i + g.2.2.2)) (levelPoly R) =
        eval ![a + t, u 1, u 2, a + t] (levelPoly R) := by
      congr 1; congr 1; funext i; fin_cases i
      · simpa [g] using hMt
      · simpa [g] using hM₁
      · simpa [g] using hM₂
      · simpa [g] using hMt
    rw [hev_R] at h1
    show (P_lhs - P_rhs).eval t = 0
    simp only [P_lhs, P_rhs, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, hP_eval_at, g] at h1 ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, add_zero] at h1
    have h2 := congrArg (t ^ 2 * ·) h1
    field_simp [ht0] at h2
    linear_combination h2
  have h0 := congrArg (Polynomial.eval 0) hP_eq
  simp only [P_lhs, P_rhs, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, zero_pow two_ne_zero, mul_zero, add_zero,
    hP_eval_at] at h0
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hx₁) (pow_ne_zero 3 hx₂)) huL h0.symm

/-! ## Section 4: Complete input to `doubly_singular_shapes_of_frame` -/

/-- **Normal-frame reduction for a split `GoodRule`**: transports `R` by an invertible common
Möbius map `g` to `R' = cubePull R (fun _ ↦ g)` with `GoodRule R'`, `SplitLevel R'`,
`¬ TypeAlpha R'`, `HasFullEndpointDegrees R'`, `IrrClass R' → IrrClass R`, both
`SingularUpperPivotDivides` hypotheses, and `¬ LevelDatumReg` transport whenever the original
pivots are nonzero. -/
theorem exists_normal_frame_of_goodRule_split [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hR : GoodRule R) (hsp : SplitLevel R) (hnTA : ¬ TypeAlpha R) :
    ∃ g : K × K × K × K, gdet g ≠ 0 ∧
      GoodRule (cubePull R (fun _ ↦ g)) ∧
      SplitLevel (cubePull R (fun _ ↦ g)) ∧
      ¬ TypeAlpha (cubePull R (fun _ ↦ g)) ∧
      HasFullEndpointDegrees (cubePull R (fun _ ↦ g)) ∧
      (IrrClass (cubePull R (fun _ ↦ g)) → IrrClass R) ∧
      SingularUpperPivotDivides (cubePull R (fun _ ↦ g)) ∧
      SingularUpperPivotDivides (revPoly (cubePull R (fun _ ↦ g))) ∧
      (levelPivot R ≠ 0 → ¬ LevelDatumReg R → ¬ LevelDatumReg (cubePull R (fun _ ↦ g))) ∧
      (levelPivot (revPoly R) ≠ 0 → ¬ LevelDatumReg (revPoly R) →
        ¬ LevelDatumReg (revPoly (cubePull R (fun _ ↦ g)))) := by
  obtain ⟨g, hg, hframe⟩ := exists_mobius_hasFullEndpointDegrees hR.1 hsp hnTA
  refine ⟨g, hg,
    goodRule_cubePull_const_of_gdet hR hg,
    splitLevel_cubePull_const hR.1 hg hsp,
    fun h => hnTA ((typeAlpha_cubePull_const_iff hR.1 hg).mp h),
    hframe,
    irrClass_of_irrClass_cubePull_const_of_gdet hR hg,
    singularUpperPivotDivides_of_polyMA (polyMA_cubePull R _),
    singularUpperPivotDivides_of_polyMA (polyMA_revPoly (polyMA_cubePull R _)),
    fun hpiv hn => not_levelDatumReg_cubePull_const hR.1 hsp hpiv hg hn,
    fun hpiv hn => ?_⟩
  rw [revPoly_cubePull_const hR.1 hg]
  exact not_levelDatumReg_cubePull_const (polyMA_revPoly hR.1)
    ((splitLevel_revPoly_iff R).mpr hsp) hpiv hg hn

/-- **Complete D1/D2 normal-frame split under `RReg`** (no pivot nonvanishing assumption on `R`):
produces an invertible common Möbius image `R' = cubePull R (fun _ ↦ g)` with `GoodRule R'`,
`IrrClass R' → IrrClass R`, and the full `(D1)` / `(D2)-proportional` / `(D2)-non-proportional`
factorization with corrected Lemma 97.1 degree bounds. -/
theorem exists_normal_frame_shapes_of_RReg [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hR : GoodRule R) (hsp : SplitLevel R) (hnTA : ¬ TypeAlpha R) (hreg : RReg (K := K)) :
    ∃ g : K × K × K × K, gdet g ≠ 0 ∧
      GoodRule (cubePull R (fun _ ↦ g)) ∧
      (IrrClass (cubePull R (fun _ ↦ g)) → IrrClass R) ∧
      ∃ (S₀ c₀ : MvPolynomial (Fin 3) K) (ς₂ : MvPolynomial (Fin 2) K),
        levelPoly (cubePull R (fun _ ↦ g)) =
          rename embLeft S₀ * rename embMid ς₂ * rename embRight c₀ ∧
        Irreducible S₀ ∧ S₀.degreeOf 0 = 1 ∧
        Irreducible c₀ ∧ c₀.degreeOf 2 = 1 ∧
        ς₂ ≠ 0 ∧
        ((Associated S₀ c₀ ∧ c₀.degreeOf 0 = 1 ∧ c₀.degreeOf 1 ≤ 2 ∧ c₀.degreeOf 2 = 1 ∧
            ς₂.degreeOf 0 + c₀.degreeOf 1 ≤ 2 ∧ ς₂.degreeOf 1 + c₀.degreeOf 1 ≤ 2) ∨
          (∃ c₀₂ ς'' : MvPolynomial (Fin 2) K,
            Irreducible c₀₂ ∧ c₀₂.degreeOf 0 = 1 ∧ c₀₂.degreeOf 1 = 1 ∧
            Associated S₀ (rename midToLeft c₀₂) ∧ c₀ = rename midToRight c₀₂ ∧
            ς₂ = c₀₂ * ς'' ∧ ς''.degreeOf 0 ≤ 1 ∧ ς''.degreeOf 1 ≤ 1) ∨
          (∃ S₀₂ c₀₂ ς'' : MvPolynomial (Fin 2) K,
            Irreducible S₀₂ ∧ Irreducible c₀₂ ∧ ¬ Associated S₀₂ c₀₂ ∧
            S₀₂.degreeOf 0 = 1 ∧ c₀₂.degreeOf 1 = 1 ∧
            S₀ = rename midToLeft S₀₂ ∧ c₀ = rename midToRight c₀₂ ∧
            ς₂ = S₀₂ * c₀₂ * ς'' ∧
            S₀₂.degreeOf 1 + c₀₂.degreeOf 0 ≤ 2 ∧
            S₀₂.degreeOf 1 + c₀₂.degreeOf 0 + ς''.degreeOf 0 ≤ 2 ∧
            S₀₂.degreeOf 1 + c₀₂.degreeOf 0 + ς''.degreeOf 1 ≤ 2)) := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  obtain ⟨g, hg, hR', hsp', _, hframe, hirr, hdiv, hdivRev, _, _⟩ :=
    exists_normal_frame_of_goodRule_split hR hsp hnTA
  have hnR' : ¬ LevelDatumReg (cubePull R (fun _ ↦ g)) :=
    hreg _ hR'.1 hR'.2.1 hR'.2.2.1 hR'.2.2.2 hsp'
  have hrevGA' : GenericAgree (evalP (revPoly (cubePull R (fun _ ↦ g)))) :=
    (genericAgree_revPoly_iff hR'.2.1 hR'.1 hR'.2.2.1).mpr hR'.2.2.2
  have hnRev' : ¬ LevelDatumReg (revPoly (cubePull R (fun _ ↦ g))) :=
    hreg _ (polyMA_revPoly hR'.1) (irreducible_revPoly hR'.2.1)
      (vars_revPoly_eq_univ hR'.2.2.1) hrevGA' ((splitLevel_revPoly_iff _).mpr hsp')
  exact ⟨g, hg, hR', hirr,
    doubly_singular_shapes_of_frame hR'.1 hsp' hframe hnR' hnRev' hdiv hdivRev⟩

/-- **Complete D1/D2 normal-frame split without `RReg`**, directly from `¬ LevelDatumReg R`,
`¬ LevelDatumReg (revPoly R)`, and nonvanishing of both level pivots. -/
theorem exists_normal_frame_shapes_of_nonzero_pivots [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hR : GoodRule R) (hsp : SplitLevel R) (hnTA : ¬ TypeAlpha R)
    (hpiv : levelPivot R ≠ 0) (hpivRev : levelPivot (revPoly R) ≠ 0)
    (hnR : ¬ LevelDatumReg R) (hnRev : ¬ LevelDatumReg (revPoly R)) :
    ∃ g : K × K × K × K, gdet g ≠ 0 ∧
      GoodRule (cubePull R (fun _ ↦ g)) ∧
      (IrrClass (cubePull R (fun _ ↦ g)) → IrrClass R) ∧
      ∃ (S₀ c₀ : MvPolynomial (Fin 3) K) (ς₂ : MvPolynomial (Fin 2) K),
        levelPoly (cubePull R (fun _ ↦ g)) =
          rename embLeft S₀ * rename embMid ς₂ * rename embRight c₀ ∧
        Irreducible S₀ ∧ S₀.degreeOf 0 = 1 ∧
        Irreducible c₀ ∧ c₀.degreeOf 2 = 1 ∧
        ς₂ ≠ 0 ∧
        ((Associated S₀ c₀ ∧ c₀.degreeOf 0 = 1 ∧ c₀.degreeOf 1 ≤ 2 ∧ c₀.degreeOf 2 = 1 ∧
            ς₂.degreeOf 0 + c₀.degreeOf 1 ≤ 2 ∧ ς₂.degreeOf 1 + c₀.degreeOf 1 ≤ 2) ∨
          (∃ c₀₂ ς'' : MvPolynomial (Fin 2) K,
            Irreducible c₀₂ ∧ c₀₂.degreeOf 0 = 1 ∧ c₀₂.degreeOf 1 = 1 ∧
            Associated S₀ (rename midToLeft c₀₂) ∧ c₀ = rename midToRight c₀₂ ∧
            ς₂ = c₀₂ * ς'' ∧ ς''.degreeOf 0 ≤ 1 ∧ ς''.degreeOf 1 ≤ 1) ∨
          (∃ S₀₂ c₀₂ ς'' : MvPolynomial (Fin 2) K,
            Irreducible S₀₂ ∧ Irreducible c₀₂ ∧ ¬ Associated S₀₂ c₀₂ ∧
            S₀₂.degreeOf 0 = 1 ∧ c₀₂.degreeOf 1 = 1 ∧
            S₀ = rename midToLeft S₀₂ ∧ c₀ = rename midToRight c₀₂ ∧
            ς₂ = S₀₂ * c₀₂ * ς'' ∧
            S₀₂.degreeOf 1 + c₀₂.degreeOf 0 ≤ 2 ∧
            S₀₂.degreeOf 1 + c₀₂.degreeOf 0 + ς''.degreeOf 0 ≤ 2 ∧
            S₀₂.degreeOf 1 + c₀₂.degreeOf 0 + ς''.degreeOf 1 ≤ 2)) := by
  obtain ⟨g, hg, hR', hsp', _, hframe, hirr, hdiv, hdivRev, htr, htrRev⟩ :=
    exists_normal_frame_of_goodRule_split hR hsp hnTA
  exact ⟨g, hg, hR', hirr,
    doubly_singular_shapes_of_frame hR'.1 hsp' hframe
      (htr hpiv hnR) (htrRev hpivRev hnRev) hdiv hdivRev⟩

end

end IntegrableSystems.CubeType.O2ResidualFrame
