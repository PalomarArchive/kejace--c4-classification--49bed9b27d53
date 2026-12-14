module

public import IntegrableSystems.Classification.CubeTypeO2ResidualD1

/-!
# Zero-coupling exclusion for the alternating D1 family (Theorem 40.1, `N = 0`)

Notes: `docs/conjectures/o2-rds-astra.md` §40 ("Zero coupling").

This module formalizes the complete zero-coupling branch (`N₀₁ = N₁₀ = 0`) of Theorem 40.1 for
the literal parameterized alternating D1 rule `d1Rule M 0 0 κ c` (`κ ≠ 0`, `M ≠ 0`), and combines
it with `O2ResidualD1.d1_coupling_eq_zero` to exclude all `(M, N₀₁, N₁₀, κ, c)` with `M ≠ 0, κ ≠ 0`:

* `ternAQ`, `ternBQ`, `ternDet`: exact top-linear coefficients `Q_t(a, b, r, z) = A_Q * z + B_Q`
  of the ternary restriction and its `t`-Wronskian `B_Q ∂_t A_Q - A_Q ∂_t B_Q`.
* `ternDet_ne_zero`: proves `∂_t τ_t ≠ 0` (`ternDet M ≠ 0`) from `Irreducible (d1Rule M 0 0 κ c)`
  and full support (`R.vars = univ`), by extracting the `t^0, t^1, t^2` coefficients and applying
  `exists_coprime_split` to produce a nontrivial top-linear factor if `ternDet M = 0`.
* `uncoupled_pderiv5_add_pderiv6`: exact identity `∂₅ R + ∂₆ R = (κ x + c - q₀) ∂_t Q_t` on the
  uncoupled slice `t₁ = t₂ = t` (equation (40.4) in cleared polynomial form).
* `eval_ratJacobianDet_up1_zeroSub_ne_zero` and `eval_ratJacobianDet_up2_zeroSub_ne_zero`:
  the two submersive `7 × 7` minors on the zero-coupling slice (`up₁` when `∂₆ R ≠ 0`, `up₂` when
  `∂₅ R ≠ 0`).
* `d1_zero_coupling_false`: `[CharZero K]`, `κ ≠ 0`, `M ≠ 0`,
  `GoodRule (d1Rule M 0 0 κ c)` → `False`.
* `d1_global_false`: `[CharZero K]`, `κ ≠ 0`, `M ≠ 0`,
  `GoodRule (d1Rule M N01 N10 κ c)` → `False`.

Not claimed: upstream reduction from an arbitrary doubly-singular D1 rule to `(40.1)`, or final
`(R-ds)`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ResidualD1Zero

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2ResidualPivot
open IntegrableSystems.CubeType.O2ResidualJacobianRational
open IntegrableSystems.CubeType.O2ResidualDivisor
open IntegrableSystems.CubeType.O2ResidualD1
open IntegrableSystems.CubeType.O2ConjS
open IntegrableSystems.CubeType.O2ConjS2
open IntegrableSystems.CubeType.O2ConjSInfra

noncomputable section

variable {K : Type*} [Field K]

/-! ## Section 1: Ternary restriction `Q_t(a, b, r, z) = A_Q z + B_Q` and `∂_t τ_t ≠ 0` -/

/-- The `z`-coefficient `A_j(a, b, r)` of `Q_j(a, b, r, z) = ∑ i, M i j * Evec i a b r z`
in `MvPolynomial (Fin 3) K` (variables `0 = a, 1 = b, 2 = r`). -/
def ternA (M : Fin 3 → Fin 3 → K) (j : Fin 3) : MvPolynomial (Fin 3) K :=
  -C (M 0 j) - C (M 1 j) * X 1 + C (M 2 j) * (X 0 * X 2 - X 0 * X 1 - X 1 * X 2)

/-- The `z`-free part `B_j(a, b, r)` of `Q_j(a, b, r, z) = ∑ i, M i j * Evec i a b r z`
in `MvPolynomial (Fin 3) K` (variables `0 = a, 1 = b, 2 = r`). -/
def ternB (M : Fin 3 → Fin 3 → K) (j : Fin 3) : MvPolynomial (Fin 3) K :=
  C (M 0 j) * (X 0 - X 1 + X 2) + C (M 1 j) * (X 0 * X 2) + C (M 2 j) * (X 0 * X 1 * X 2)

/-- The `z`-coefficient `A_Q(a, b, r, t) = ∑ j, A_j(a, b, r) * t^j` in `MvPolynomial (Fin 4) K`
(variables `0 = a, 1 = b, 2 = r, 3 = t`). -/
def ternAQ (M : Fin 3 → Fin 3 → K) : MvPolynomial (Fin 4) K :=
  ∑ j : Fin 3, rename (Fin.castSucc : Fin 3 → Fin 4) (ternA M j) * (X 3) ^ j.val

/-- The `z`-free part `B_Q(a, b, r, t) = ∑ j, B_j(a, b, r) * t^j` in `MvPolynomial (Fin 4) K`
(variables `0 = a, 1 = b, 2 = r, 3 = t`). -/
def ternBQ (M : Fin 3 → Fin 3 → K) : MvPolynomial (Fin 4) K :=
  ∑ j : Fin 3, rename (Fin.castSucc : Fin 3 → Fin 4) (ternB M j) * (X 3) ^ j.val

/-- Cleared `t`-derivative numerator `B_Q ∂_t A_Q - A_Q ∂_t B_Q` of the ternary root `τ_t = -B_Q / A_Q`. -/
def ternDet (M : Fin 3 → Fin 3 → K) : MvPolynomial (Fin 4) K :=
  ternBQ M * pderiv 3 (ternAQ M) - ternAQ M * pderiv 3 (ternBQ M)

/-- Exact expansion of `∑ i, M i j * Evec i a b r z` as `A_j(a,b,r) * z + B_j(a,b,r)`. -/
theorem aeval_ternA_mul_add_ternB {A : Type*} [CommRing A] [Algebra K A]
    (M : Fin 3 → Fin 3 → K) (j : Fin 3) (a b r z : A) :
    ∑ i : Fin 3, algebraMap K A (M i j) * Evec i a b r z =
      aeval ![a, b, r] (ternA M j) * z + aeval ![a, b, r] (ternB M j) := by
  simp only [ternA, ternB, Fin.sum_univ_three, Evec, E0, E1, E2, map_add, map_sub, map_mul,
    map_neg, aeval_C, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Exact expansion of `∑ i j, M i j * Evec i a b r z * t^j` as `A_Q(a,b,r,t) * z + B_Q(a,b,r,t)`. -/
theorem aeval_ternAQ_mul_add_ternBQ {A : Type*} [CommRing A] [Algebra K A]
    (M : Fin 3 → Fin 3 → K) (a b r t z : A) :
    ∑ i : Fin 3, ∑ j : Fin 3, algebraMap K A (M i j) * Evec i a b r z * t ^ j.val =
      aeval ![a, b, r, t] (ternAQ M) * z + aeval ![a, b, r, t] (ternBQ M) := by
  have hcomp : (![a, b, r, t] : Fin 4 → A) ∘ Fin.castSucc = ![a, b, r] := by
    funext i; fin_cases i <;> rfl
  simp only [ternAQ, ternBQ, map_sum, map_mul, map_pow, aeval_rename, aeval_X, hcomp,
    Matrix.cons_val, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, aeval_ternA_mul_add_ternB]
  ring

/-- Exact decomposition of `d1Rule M 0 0 κ c` using `ternA` and `ternB`. -/
theorem d1Rule_zero_eq_sum_tern (M : Fin 3 → Fin 3 → K) (κ c : K) :
    d1Rule M 0 0 κ c =
      ∑ j : Fin 3,
        (rename (![1, 2, 3] : Fin 3 → Fin 8) (ternA M j) * (C κ⁻¹ * (X 7 - C c)) +
          rename (![1, 2, 3] : Fin 3 → Fin 8) (ternB M j)) *
          Evec j (C κ * X 0 + C c) (X 4) (X 5) (X 6) := by
  have h1 := aeval_d1Rule (A := MvPolynomial (Fin 8) K) M 0 0 κ c
    ![X 0, X 1, X 2, X 3, X 4, X 5, X 6, X 7]
  have hid : aeval (![X 0, X 1, X 2, X 3, X 4, X 5, X 6, X 7] : Fin 8 → MvPolynomial (Fin 8) K) =
      AlgHom.id K (MvPolynomial (Fin 8) K) := by
    apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp
  rw [hid, AlgHom.id_apply] at h1
  rw [h1]
  simp only [map_zero, zero_mul, add_zero, MvPolynomial.algebraMap_eq, Matrix.cons_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  have hren : ∀ P : MvPolynomial (Fin 3) K,
      rename (![1, 2, 3] : Fin 3 → Fin 8) P =
        aeval (![X 1, X 2, X 3] : Fin 3 → MvPolynomial (Fin 8) K) P := fun P => by
    have hcomp : rename (![1, 2, 3] : Fin 3 → Fin 8) =
        aeval (![X 1, X 2, X 3] : Fin 3 → MvPolynomial (Fin 8) K) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp
    exact AlgHom.congr_fun hcomp P
  rw [hren, hren]
  simpa [MvPolynomial.algebraMap_eq] using
    aeval_ternA_mul_add_ternB (A := MvPolynomial (Fin 8) K) M j
      (X 1) (X 2) (X 3) (C κ⁻¹ * (X 7 - C c))

/-- Diagonal evaluation `A_Q(p, p, p, t) = -mEval M p t`. -/
theorem eval_ternAQ_diag (M : Fin 3 → Fin 3 → K) (p t : K) :
    eval ![p, p, p, t] (ternAQ M) = -mEval M p t := by
  have hcomp : (![p, p, p, t] : Fin 4 → K) ∘ Fin.castSucc = ![p, p, p] := by
    funext i; fin_cases i <;> rfl
  simp only [ternAQ, ternA, mEval, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    map_add, map_sub, map_mul, map_neg, map_pow, eval_rename, hcomp, eval_C, eval_X,
    Algebra.algebraMap_self, RingHom.id_apply, Matrix.cons_val]
  ring

/-- `mPoly M u v` is the bivariate polynomial `m(X_u, X_v) = ∑ i j, M i j * X_u^i * X_v^j`. -/
def mPoly (M : Fin 3 → Fin 3 → K) {n : ℕ} (u v : Fin n) : MvPolynomial (Fin n) K :=
  ∑ i : Fin 3, ∑ j : Fin 3, C (M i j) * (X u) ^ i.val * (X v) ^ j.val

theorem mPoly_ne_zero {M : Fin 3 → Fin 3 → K} (hM : M ≠ 0) {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    mPoly M u v ≠ 0 := by
  have hm2 : mPoly M (0 : Fin 2) 1 ≠ 0 := by
    intro h0
    apply hM
    funext i j
    let d : Fin 2 →₀ ℕ := Finsupp.single 0 i.val + Finsupp.single 1 j.val
    have hc := congrArg (fun p : MvPolynomial (Fin 2) K => p.coeff d) h0
    simp only [mPoly, coeff_sum] at hc
    have hz : (0 : MvPolynomial (Fin 2) K).coeff d = 0 := by simp
    rw [hz] at hc
    have hterm : ∀ i' j' : Fin 3,
        (C (M i' j') * (X 0 : MvPolynomial (Fin 2) K) ^ i'.val * (X 1) ^ j'.val).coeff d =
          if i' = i ∧ j' = j then M i' j' else 0 := fun i' j' => by
      have heq : C (M i' j') * (X 0 : MvPolynomial (Fin 2) K) ^ i'.val * (X 1) ^ j'.val =
          monomial (Finsupp.single 0 i'.val + Finsupp.single 1 j'.val) (M i' j') := by
        rw [C_mul_X_pow_eq_monomial, ← one_mul ((X 1 : MvPolynomial (Fin 2) K) ^ j'.val),
          ← C_1, C_mul_X_pow_eq_monomial, monomial_mul_monomial, mul_one]
      rw [heq, coeff_monomial]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; apply h2
        have h10 := congrArg (· (0 : Fin 2)) h1
        have h11 := congrArg (· (1 : Fin 2)) h1
        simp only [d, Finsupp.add_apply, Finsupp.single_apply] at h10 h11
        exact ⟨Fin.ext (by simpa using h10), Fin.ext (by simpa using h11)⟩
      · exfalso; apply h1; rcases h2 with ⟨rfl, rfl⟩; rfl
      · rfl
    simp only [hterm] at hc
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three] at hc <;> exact hc
  have hinj : Injective (![u, v] : Fin 2 → Fin n) := by
    intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab huv | exact absurd hab.symm huv
  have hren : rename (![u, v] : Fin 2 → Fin n) (mPoly M 0 1) = mPoly M u v := by
    simp [mPoly, map_sum, map_mul, map_pow]
  rw [← hren]
  exact (map_ne_zero_iff _ (rename_injective _ hinj)).mpr hm2

theorem ternAQ_ne_zero [CharZero K] {M : Fin 3 → Fin 3 → K} (hM : M ≠ 0) :
    ternAQ M ≠ 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  obtain ⟨v, hv⟩ := exists_eval_ne_zero_iff.mpr (mPoly_ne_zero hM (u := (0 : Fin 2)) (v := 1) (by decide))
  intro h0
  have hev := congrArg (MvPolynomial.eval ![v 0, v 0, v 0, v 1]) h0
  rw [map_zero, eval_ternAQ_diag] at hev
  apply hv
  have hm : eval v (mPoly M 0 1) = mEval M (v 0) (v 1) := by
    simp [mPoly, mEval, map_sum, map_mul, map_pow]
  rw [hm]
  exact neg_eq_zero.mp hev

/-- Helper: `pderiv 3 (rename Fin.castSucc P) = 0`. -/
private theorem pderiv_last_rename_castSucc (P : MvPolynomial (Fin 3) K) :
    pderiv (3 : Fin 4) (rename (Fin.castSucc : Fin 3 → Fin 4) P) = 0 := by
  refine pderiv_eq_zero_of_notMem_vars fun h => ?_
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (vars_rename _ P h)
  exact (Fin.castSucc_lt_last a).ne ha

/-- **Nonzero `t`-derivative of the ternary root (`∂_t τ_t ≠ 0`, §40)**:
if `R = d1Rule M 0 0 κ c` is irreducible with full support and `κ ≠ 0`, `M ≠ 0`, then
`ternDet M = B_Q ∂_t A_Q - A_Q ∂_t B_Q ≠ 0`. -/
theorem ternDet_ne_zero [CharZero K] {M : Fin 3 → Fin 3 → K} {κ c : K}
    (hκ : κ ≠ 0) (hM : M ≠ 0)
    (hIrr : Irreducible (d1Rule M 0 0 κ c))
    (hvars : (d1Rule M 0 0 κ c).vars = univ) :
    ternDet M ≠ 0 := by
  intro hdet0
  -- Express `ternDet M` explicitly in powers of `X 3` over `MvPolynomial (Fin 3) K`
  let ι : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 4) K := rename Fin.castSucc
  have hpd_ι : ∀ P : MvPolynomial (Fin 3) K, pderiv (3 : Fin 4) (ι P) = 0 :=
    pderiv_last_rename_castSucc
  have hpd_X3_sq : pderiv (3 : Fin 4) ((X 3 : MvPolynomial (Fin 4) K) ^ 2) = 2 * X 3 := by
    rw [sq, pderiv_mul, pderiv_X_self]; ring
  have hpd_2 : pderiv (3 : Fin 4) (2 : MvPolynomial (Fin 4) K) = 0 := by
    rw [show (2 : MvPolynomial (Fin 4) K) = C 2 from (map_ofNat C 2).symm, pderiv_C]
  have hAQ : ternAQ M = ι (ternA M 0) + ι (ternA M 1) * X 3 + ι (ternA M 2) * (X 3) ^ 2 := by
    simp [ternAQ, ι, Fin.sum_univ_three]
  have hBQ : ternBQ M = ι (ternB M 0) + ι (ternB M 1) * X 3 + ι (ternB M 2) * (X 3) ^ 2 := by
    simp [ternBQ, ι, Fin.sum_univ_three]
  have hdAQ : pderiv 3 (ternAQ M) = ι (ternA M 1) + 2 * ι (ternA M 2) * X 3 := by
    rw [hAQ]
    simp only [map_add, pderiv_mul, hpd_ι, pderiv_X_self, hpd_X3_sq]
    ring
  have hdBQ : pderiv 3 (ternBQ M) = ι (ternB M 1) + 2 * ι (ternB M 2) * X 3 := by
    rw [hBQ]
    simp only [map_add, pderiv_mul, hpd_ι, pderiv_X_self, hpd_X3_sq]
    ring
  have hdet_poly : ternDet M =
      ι (ternB M 0 * ternA M 1 - ternA M 0 * ternB M 1) +
        2 * ι (ternB M 0 * ternA M 2 - ternA M 0 * ternB M 2) * X 3 +
        ι (ternB M 1 * ternA M 2 - ternA M 1 * ternB M 2) * (X 3) ^ 2 := by
    rw [ternDet, hdAQ, hdBQ, hAQ, hBQ]
    simp only [map_sub, map_mul]
    ring
  -- Extract the three coefficients using `ev0 : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 3) K`
  -- setting `X 3 ↦ 0`, and `pderiv 3`
  let ev0 : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 3) K :=
    aeval ![X 0, X 1, X 2, 0]
  have hev0_ι : ∀ P : MvPolynomial (Fin 3) K, ev0 (ι P) = P := fun P => by
    have hcomp : ev0.comp ι = AlgHom.id K (MvPolynomial (Fin 3) K) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [ev0, ι]
    exact AlgHom.congr_fun hcomp P
  have hev0_X3 : ev0 (X 3) = 0 := by simp [ev0]
  have h2_ne : (2 : MvPolynomial (Fin 3) K) ≠ 0 := by
    intro h20
    have h := congrArg (MvPolynomial.eval (0 : Fin 3 → K)) h20
    simp only [map_ofNat, map_zero] at h
    exact two_ne_zero h
  have h01 : ternB M 0 * ternA M 1 - ternA M 0 * ternB M 1 = 0 := by
    have h := congrArg ev0 hdet0
    rw [hdet_poly, map_zero, map_add, map_add, map_mul, map_mul, map_mul, map_pow,
      hev0_ι, hev0_ι, hev0_ι, hev0_X3] at h
    simpa using h
  have hd1 : pderiv 3 (ternDet M) =
      2 * ι (ternB M 0 * ternA M 2 - ternA M 0 * ternB M 2) +
        2 * ι (ternB M 1 * ternA M 2 - ternA M 1 * ternB M 2) * X 3 := by
    rw [hdet_poly]
    simp only [map_add, pderiv_mul, hpd_ι, hpd_2, pderiv_X_self, hpd_X3_sq]
    ring
  have h02 : ternB M 0 * ternA M 2 - ternA M 0 * ternB M 2 = 0 := by
    have h := congrArg (fun p => ev0 (pderiv 3 p)) hdet0
    rw [hd1, map_zero, map_zero, map_add, map_mul, map_mul, map_mul, map_ofNat,
      hev0_ι, hev0_ι, hev0_X3] at h
    exact (mul_eq_zero.mp (by simpa using h)).resolve_left h2_ne
  have hd2 : pderiv 3 (pderiv 3 (ternDet M)) =
      2 * ι (ternB M 1 * ternA M 2 - ternA M 1 * ternB M 2) := by
    rw [hd1]
    simp only [map_add, pderiv_mul, hpd_ι, hpd_2, pderiv_X_self]
    ring
  have h12 : ternB M 1 * ternA M 2 - ternA M 1 * ternB M 2 = 0 := by
    have h := congrArg (fun p => ev0 (pderiv 3 (pderiv 3 p))) hdet0
    rw [hd2, map_zero, map_zero, map_zero, map_mul, map_ofNat, hev0_ι] at h
    exact (mul_eq_zero.mp h).resolve_left h2_ne
  -- Hence `ternA M j * ternB M k = ternA M k * ternB M j` for all `j, k : Fin 3`
  have hprop : ∀ j k : Fin 3, ternA M j * ternB M k = ternA M k * ternB M j
    | 0, 0 => rfl
    | 0, 1 => by linear_combination -h01
    | 0, 2 => by linear_combination -h02
    | 1, 0 => by linear_combination h01
    | 1, 1 => rfl
    | 1, 2 => by linear_combination -h12
    | 2, 0 => by linear_combination h02
    | 2, 1 => by linear_combination h12
    | 2, 2 => rfl
  -- Some `ternA M j₀ ≠ 0` since `ternAQ M ≠ 0`
  have hex : ∃ j₀ : Fin 3, ternA M j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply ternAQ_ne_zero hM
    simp [ternAQ, hall]
  obtain ⟨j₀, hAj₀⟩ := hex
  -- Coprime split of `(ternB M j₀, ternA M j₀)` gives a common top-linear factor of `d1Rule M 0 0 κ c`
  let _ : GCDMonoid (MvPolynomial (Fin 3) K) := UniqueFactorizationMonoid.toGCDMonoid _
  obtain ⟨b₀, a₀, hB0, hA0, hu_gcd⟩ := extract_gcd (ternB M j₀) (ternA M j₀)
  set g := gcd (ternB M j₀) (ternA M j₀)
  have hrel : IsRelPrime b₀ a₀ := gcd_isUnit_iff_isRelPrime.mp hu_gcd
  have hg : g ≠ 0 := fun h0 => hAj₀ (by rw [hA0, h0, zero_mul])
  have ha₀ : a₀ ≠ 0 := right_ne_zero_of_mul (hA0 ▸ hAj₀)
  have hfac_j : ∀ j : Fin 3, ∃ cj : MvPolynomial (Fin 3) K,
      ternA M j = a₀ * cj ∧ ternB M j = b₀ * cj := fun j => by
    have hcr : a₀ * ternB M j = b₀ * ternA M j := by
      have hm : g * (a₀ * ternB M j - b₀ * ternA M j) = 0 := by
        linear_combination hprop j₀ j - ternB M j * hA0 + ternA M j * hB0
      exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hg)
    obtain ⟨cj, hcj⟩ := hrel.symm.dvd_of_dvd_mul_left ⟨ternB M j, hcr.symm⟩
    refine ⟨cj, hcj, ?_⟩
    have hm : a₀ * (ternB M j - b₀ * cj) = 0 := by linear_combination hcr + b₀ * hcj
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left ha₀)
  choose cvec hcA hcB using hfac_j
  let Pfac : MvPolynomial (Fin 8) K :=
    rename (![1, 2, 3] : Fin 3 → Fin 8) a₀ * (C κ⁻¹ * (X 7 - C c)) +
      rename (![1, 2, 3] : Fin 3 → Fin 8) b₀
  let Gfac : MvPolynomial (Fin 8) K :=
    ∑ j : Fin 3, rename (![1, 2, 3] : Fin 3 → Fin 8) (cvec j) *
      Evec j (C κ * X 0 + C c) (X 4) (X 5) (X 6)
  have hR_eq : d1Rule M 0 0 κ c = Pfac * Gfac := by
    rw [d1Rule_zero_eq_sum_tern, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcA j, hcB j, map_mul, map_mul]
    ring
  -- Neither `Pfac` nor `Gfac` is a unit, contradicting `Irreducible (d1Rule M 0 0 κ c)`
  have hPfac_not_unit : ¬IsUnit Pfac := by
    intro hu
    have hpd7 : pderiv (7 : Fin 8) Pfac = rename (![1, 2, 3] : Fin 3 → Fin 8) a₀ * C κ⁻¹ := by
      have h7a : pderiv (7 : Fin 8) (rename (![1, 2, 3] : Fin 3 → Fin 8) a₀) = 0 := by
        refine pderiv_eq_zero_of_notMem_vars fun h => ?_
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (vars_rename _ a₀ h)
        fin_cases a <;> simp at ha
      have h7b : pderiv (7 : Fin 8) (rename (![1, 2, 3] : Fin 3 → Fin 8) b₀) = 0 := by
        refine pderiv_eq_zero_of_notMem_vars fun h => ?_
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (vars_rename _ b₀ h)
        fin_cases a <;> simp at ha
      simp only [Pfac, map_add, pderiv_mul, map_sub, pderiv_C, pderiv_X_self, h7a, h7b]
      ring
    have hpd7_ne : pderiv (7 : Fin 8) Pfac ≠ 0 := by
      rw [hpd7]
      exact mul_ne_zero ((map_ne_zero_iff _ (rename_injective _ (by decide))).mpr ha₀)
        (C_ne_zero.mpr (inv_ne_zero hκ))
    have h7_notMem : (7 : Fin 8) ∉ Pfac.vars := by
      obtain ⟨Q, hQ⟩ := hu.exists_right_inv
      have h0 : (Pfac * Q).degreeOf 7 = 0 := by rw [hQ]; simp
      rw [degreeOf_mul_eq (left_ne_zero_of_mul_eq_one hQ) (right_ne_zero_of_mul_eq_one hQ)] at h0
      intro hm; have := degreeOf_pos_of_mem_vars hm; omega
    exact hpd7_ne (pderiv_eq_zero_of_notMem_vars h7_notMem)
  have hGfac_not_unit : ¬IsUnit Gfac := by
    intro hu
    have h0_Gfac : (0 : Fin 8) ∉ Gfac.vars := by
      obtain ⟨Q, hQ⟩ := hu.exists_right_inv
      have h0 : (Gfac * Q).degreeOf 0 = 0 := by rw [hQ]; simp
      rw [degreeOf_mul_eq (left_ne_zero_of_mul_eq_one hQ) (right_ne_zero_of_mul_eq_one hQ)] at h0
      intro hm; have := degreeOf_pos_of_mem_vars hm; omega
    have h0_mem : (0 : Fin 8) ∈ (d1Rule M 0 0 κ c).vars := hvars ▸ mem_univ 0
    rw [hR_eq] at h0_mem
    have h0_Pfac : (0 : Fin 8) ∉ Pfac.vars := by
      intro h0
      have hsub : Pfac.vars ⊆
          (rename (![1, 2, 3] : Fin 3 → Fin 8) a₀ * (C κ⁻¹ * (X 7 - C c))).vars ∪
            (rename (![1, 2, 3] : Fin 3 → Fin 8) b₀).vars := vars_add_subset _ _
      rcases mem_union.mp (hsub h0) with hL | hR
      · rcases mem_union.mp (vars_mul _ _ hL) with hLa | hL7
        · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (vars_rename _ a₀ hLa)
          fin_cases a <;> simp at ha
        · rcases mem_union.mp (vars_mul _ _ hL7) with hC | h7c
          · simp at hC
          · rw [sub_eq_add_neg] at h7c
            rcases mem_union.mp (vars_add_subset _ _ h7c) with h7 | hc
            · simp at h7
            · rw [vars_neg] at hc; simp at hc
      · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (vars_rename _ b₀ hR)
        fin_cases a <;> simp at ha
    rcases mem_union.mp (vars_mul _ _ h0_mem) with hP | hG
    · exact h0_Pfac hP
    · exact h0_Gfac hG
  exact (hIrr.isUnit_or_isUnit hR_eq).elim hPfac_not_unit hGfac_not_unit

/-! ## Section 2: Uncoupled slice pivot, root, and `∂₅ R + ∂₆ R = (κ x + c - q₀) ∂_t Q_t` (40.4) -/

/-- Exact lower pivot on the uncoupled slice `t₁ = t₂ = t`:
`pivot7Free (d1Rule M 0 0 κ c)` at `(x, a, b, r, q₀, t, t)` equals
`κ⁻¹ * (κ x + c - q₀) * A_Q(a, b, r, t)`. -/
theorem uncoupled_pivot7_eq {A : Type*} [CommRing A] [Algebra K A]
    (M : Fin 3 → Fin 3 → K) (κ c : K) (hκ : κ ≠ 0) (x a b r q₀ t : A) :
    aeval ![x, a, b, r, q₀, t, t] (pivot7Free (d1Rule M 0 0 κ c)) =
      algebraMap K A κ⁻¹ * (algebraMap K A κ * x + algebraMap K A c - q₀) *
        aeval ![a, b, r, t] (ternAQ M) := by
  have hev : ∀ z : A,
      aeval ![x, a, b, r, q₀, t, t, algebraMap K A κ * z + algebraMap K A c] (d1Rule M 0 0 κ c) =
        (algebraMap K A κ * x + algebraMap K A c - q₀) *
          (aeval ![a, b, r, t] (ternAQ M) * z + aeval ![a, b, r, t] (ternBQ M)) := fun z => by
    rw [uncoupled_ternary_restriction M κ c hκ, aeval_ternAQ_mul_add_ternBQ]
  have hR := polyMA_d1Rule (K := K) M 0 0 κ c
  have hdecomp : ∀ y : A,
      aeval ![x, a, b, r, q₀, t, t, y] (d1Rule M 0 0 κ c) =
        y * aeval ![x, a, b, r, q₀, t, t] (pivot7Free (d1Rule M 0 0 κ c)) +
          aeval ![x, a, b, r, q₀, t, t] (const7Free (d1Rule M 0 0 κ c)) := fun y => by
    have hsnoc : Fin.snoc (![x, a, b, r, q₀, t, t] : Fin 7 → A) y = ![x, a, b, r, q₀, t, t, y] := by
      funext i; fin_cases i <;> rfl
    rw [← hsnoc]
    conv_lhs => rw [eq_X7_mul_pivot7Free_add_const7Free hR]
    have hcomp : Fin.snoc (![x, a, b, r, q₀, t, t] : Fin 7 → A) y ∘ Fin.castSucc =
        ![x, a, b, r, q₀, t, t] := by funext i; exact Fin.snoc_castSucc _ _ _
    have h7 : (Fin.snoc (![x, a, b, r, q₀, t, t] : Fin 7 → A) y : Fin 8 → A) 7 = y := by
      simp [Fin.snoc]
    rw [map_add, map_mul, aeval_X, aeval_rename, aeval_rename, hcomp, h7]
  have h1 := hev (algebraMap K A κ⁻¹ * (1 - algebraMap K A c))
  have h0 := hev (algebraMap K A κ⁻¹ * (0 - algebraMap K A c))
  have hk1 : algebraMap K A κ * (algebraMap K A κ⁻¹ * (1 - algebraMap K A c)) + algebraMap K A c = 1 := by
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hκ, map_one, one_mul]; ring
  have hk0 : algebraMap K A κ * (algebraMap K A κ⁻¹ * (0 - algebraMap K A c)) + algebraMap K A c = 0 := by
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hκ, map_one, one_mul]; ring
  rw [hk1, hdecomp 1] at h1
  rw [hk0, hdecomp 0] at h0
  linear_combination h1 - h0

/-- Exact polynomial identity `∂₅ R + ∂₆ R = (κ x + c - q₀) * (∂_t A_Q * z + ∂_t B_Q)` on the
uncoupled slice `t₁ = t₂ = t` (cleared form of equation (40.4)). -/
theorem uncoupled_pderiv5_add_pderiv6 {A : Type*} [CommRing A] [Algebra K A]
    (M : Fin 3 → Fin 3 → K) (κ c : K) (hκ : κ ≠ 0) (x a b r q₀ t z : A) :
    aeval ![x, a, b, r, q₀, t, t, algebraMap K A κ * z + algebraMap K A c]
        (pderiv (5 : Fin 8) (d1Rule M 0 0 κ c)) +
      aeval ![x, a, b, r, q₀, t, t, algebraMap K A κ * z + algebraMap K A c]
        (pderiv (6 : Fin 8) (d1Rule M 0 0 κ c)) =
      (algebraMap K A κ * x + algebraMap K A c - q₀) *
        (aeval ![a, b, r, t] (pderiv 3 (ternAQ M)) * z +
          aeval ![a, b, r, t] (pderiv 3 (ternBQ M))) := by
  have hinv : algebraMap K A κ⁻¹ * (algebraMap K A κ * z) = z := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hκ, map_one, one_mul]
  have hpd_X3_sq : pderiv (3 : Fin 4) ((X 3 : MvPolynomial (Fin 4) K) ^ 2) = 2 * X 3 := by
    rw [sq, pderiv_mul, pderiv_X_self]; ring
  have hdAQ : pderiv 3 (ternAQ M) =
      rename (Fin.castSucc : Fin 3 → Fin 4) (ternA M 1) +
        2 * rename (Fin.castSucc : Fin 3 → Fin 4) (ternA M 2) * X 3 := by
    have hAQ : ternAQ M = rename Fin.castSucc (ternA M 0) +
        rename Fin.castSucc (ternA M 1) * X 3 +
        rename Fin.castSucc (ternA M 2) * (X 3) ^ 2 := by
      simp [ternAQ, Fin.sum_univ_three]
    rw [hAQ]
    simp only [map_add, pderiv_mul, pderiv_last_rename_castSucc, pderiv_X_self, hpd_X3_sq]
    ring
  have hdBQ : pderiv 3 (ternBQ M) =
      rename (Fin.castSucc : Fin 3 → Fin 4) (ternB M 1) +
        2 * rename (Fin.castSucc : Fin 3 → Fin 4) (ternB M 2) * X 3 := by
    have hBQ : ternBQ M = rename Fin.castSucc (ternB M 0) +
        rename Fin.castSucc (ternB M 1) * X 3 +
        rename Fin.castSucc (ternB M 2) * (X 3) ^ 2 := by
      simp [ternBQ, Fin.sum_univ_three]
    rw [hBQ]
    simp only [map_add, pderiv_mul, pderiv_last_rename_castSucc, pderiv_X_self, hpd_X3_sq]
    ring
  rw [hdAQ, hdBQ, aeval_pderiv_d1Rule, aeval_pderiv_d1Rule, aeval_d1Rule, aeval_d1Rule,
    aeval_d1Rule, aeval_d1Rule]
  simp [ternA, ternB, Fin.sum_univ_three, Evec, E0, E1, E2, hinv]
  ring

/-- On the uncoupled slice over `K`, when `κ x + c ≠ q₀`, `A_Q(a,b,r,t) ≠ 0`, and
`ternDet(a,b,r,t) ≠ 0`, at the root `y₀ = κ * (-B_Q/A_Q) + c`, at least one of
`(∂₆ R)(x,a,b,r,q₀,t,t,y₀)` or `(∂₅ R)(x,a,b,r,q₀,t,t,y₀)` is nonzero. -/
theorem uncoupled_pderiv5_or_pderiv6_ne_zero
    {M : Fin 3 → Fin 3 → K} {κ c : K} (hκ : κ ≠ 0)
    {x a b r q₀ t : K}
    (hxq : κ * x + c ≠ q₀)
    (hAQ : eval ![a, b, r, t] (ternAQ M) ≠ 0)
    (hDet : eval ![a, b, r, t] (ternDet M) ≠ 0) :
    let z := -eval ![a, b, r, t] (ternBQ M) / eval ![a, b, r, t] (ternAQ M)
    let y₀ := κ * z + c
    eval ![x, a, b, r, q₀, t, t, y₀] (pderiv (6 : Fin 8) (d1Rule M 0 0 κ c)) ≠ 0 ∨
      eval ![x, a, b, r, q₀, t, t, y₀] (pderiv (5 : Fin 8) (d1Rule M 0 0 κ c)) ≠ 0 := by
  intro z y₀
  have hsum := uncoupled_pderiv5_add_pderiv6 (A := K) M κ c hκ x a b r q₀ t z
  simp only [aeval_eq_eval, Algebra.algebraMap_self, RingHom.id_apply] at hsum
  have hne : eval ![x, a, b, r, q₀, t, t, y₀] (pderiv (5 : Fin 8) (d1Rule M 0 0 κ c)) +
      eval ![x, a, b, r, q₀, t, t, y₀] (pderiv (6 : Fin 8) (d1Rule M 0 0 κ c)) ≠ 0 := by
    rw [hsum]
    have hmul : eval ![a, b, r, t] (ternAQ M) *
        (eval ![a, b, r, t] (pderiv 3 (ternAQ M)) * z + eval ![a, b, r, t] (pderiv 3 (ternBQ M))) =
        -eval ![a, b, r, t] (ternDet M) := by
      simp only [z, ternDet, map_sub, map_mul]
      field_simp [hAQ]
      ring
    have hrhs_ne : eval ![a, b, r, t] (pderiv 3 (ternAQ M)) * z +
        eval ![a, b, r, t] (pderiv 3 (ternBQ M)) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmul
      exact hDet (neg_eq_zero.mp hmul.symm)
    exact mul_ne_zero (sub_ne_zero.mpr hxq) hrhs_ne
  by_cases h6 : eval ![x, a, b, r, q₀, t, t, y₀] (pderiv (6 : Fin 8) (d1Rule M 0 0 κ c)) ≠ 0
  · exact Or.inl h6
  · push Not at h6
    right
    intro h5
    exact hne (by rw [h5, h6, add_zero])

/-! ## Section 3: Both 7×7 submersive minors (`up₁` and `up₂`) on the zero-coupling slice -/

/-- Numerators of the second upper cube `up₂ = (x₂; x₁₂, x₂₃, x₂₄; y₀, y₁, y₃)` over `lowDen R`. -/
def up2Num (R : MvPolynomial (Fin 8) K) : Fin 7 → MvPolynomial (Fin 11) K :=
  ![lowDen R * X 2, lowDen R * X 5, lowDen R * X 8, lowDen R * X 9,
    -lowB R 0 * (lowA R 1 * lowA R 2 * lowA R 3),
    -lowB R 1 * (lowA R 0 * lowA R 2 * lowA R 3),
    -lowB R 3 * (lowA R 0 * lowA R 1 * lowA R 2)]

/-- The 7 variables `(x₂, x₁₂, x₂₃, x₂₄, x₁₃, x₁₄, x₃)` for the submersive minor of `up₂`. -/
def up2Vars : Fin 7 → Fin 11 := ![2, 5, 8, 9, 6, 7, 3]

theorem up2Vars_injective : Injective up2Vars := by decide

/-- The 7-parameter zero-coupling slice point `(x, a, b, r, r, q₀, t, t, t, t, s)` in `K¹¹`. -/
def zeroSubPt (x a b r q₀ t s : K) : Fin 11 → K :=
  ![x, a, b, r, r, q₀, t, t, t, t, s]

private theorem pderiv_rename_eq_zero_of_notMem {σ τ : Type*} {f : σ → τ} {m : τ}
    (hm : ∀ a, f a ≠ m) (P : MvPolynomial σ K) : pderiv m (rename f P) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun h => ?_
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (vars_rename f P h)
  exact hm a ha

/-- General diagonal factorization of `ratJacobianDet (up1Num R) (lowDen R) up1Vars`. -/
private theorem ratJacobianDet_up1_eq_prod (R : MvPolynomial (Fin 8) K) :
    ratJacobianDet (up1Num R) (lowDen R) up1Vars =
      (lowDen R) ^ 8 *
        ((lowA R 1 * lowA R 2 * lowA R 3) ^ 2 *
          (lowB R 0 * rename (lowerFaceMap 0) (pderiv 6 (pivot7Free R)) -
            lowA R 0 * rename (lowerFaceMap 0) (pderiv 6 (const7Free R)))) *
        ((lowA R 0 * lowA R 2 * lowA R 3) ^ 2 *
          (lowB R 1 * rename (lowerFaceMap 1) (pderiv 6 (pivot7Free R)) -
            lowA R 1 * rename (lowerFaceMap 1) (pderiv 6 (const7Free R)))) *
        ((lowA R 0 * lowA R 1 * lowA R 3) ^ 2 *
          (lowB R 2 * rename (lowerFaceMap 2) (pderiv 2 (pivot7Free R)) -
            lowA R 2 * rename (lowerFaceMap 2) (pderiv 2 (const7Free R)))) := by
  set Mat : Matrix (Fin 7) (Fin 7) (MvPolynomial (Fin 11) K) := Matrix.of fun i j =>
    lowDen R * pderiv (up1Vars j) (up1Num R i) - up1Num R i * pderiv (up1Vars j) (lowDen R)
  change Mat.det = _
  have htop : ∀ i : Fin 7, i.val < 4 → ∀ j : Fin 7,
      Mat i j = if i = j then (lowDen R) ^ 2 else 0 := by
    intro i hi j
    have hNi : up1Num R i = lowDen R * X (up1Vars i) := by
      fin_cases i <;> first | rfl | (simp at hi)
    simp only [Mat, Matrix.of_apply, hNi]
    have halg : lowDen R * pderiv (up1Vars j) (lowDen R * X (up1Vars i)) -
        lowDen R * X (up1Vars i) * pderiv (up1Vars j) (lowDen R) =
        lowDen R ^ 2 * pderiv (up1Vars j) (X (up1Vars i)) := by rw [pderiv_mul]; ring
    rw [halg]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, pderiv_X_of_ne (fun h => hij (up1Vars_injective h))]
  have hrow_alg : ∀ (A B C : MvPolynomial (Fin 11) K) (v : Fin 11),
      (A * C) * pderiv v (-B * C) - (-B * C) * pderiv v (A * C) =
        C ^ 2 * (B * pderiv v A - A * pderiv v B) := fun A B C v => by
    rw [pderiv_mul, pderiv_mul, map_neg]; ring
  have h54 : Mat 5 4 = 0 := by
    have hq_eq : lowDen R = lowA R 1 * (lowA R 0 * lowA R 2 * lowA R 3) := by unfold lowDen; ring
    change lowDen R * pderiv 8 (-lowB R 1 * (lowA R 0 * lowA R 2 * lowA R 3)) -
      (-lowB R 1 * (lowA R 0 * lowA R 2 * lowA R 3)) * pderiv 8 (lowDen R) = 0
    rw [hq_eq, hrow_alg]; simp only [lowA, lowB]
    rw [pderiv_rename_eq_zero_of_notMem (by decide), pderiv_rename_eq_zero_of_notMem (by decide)]; ring
  have h64 : Mat 6 4 = 0 := by
    have hq_eq : lowDen R = lowA R 2 * (lowA R 0 * lowA R 1 * lowA R 3) := by unfold lowDen; ring
    change lowDen R * pderiv 8 (-lowB R 2 * (lowA R 0 * lowA R 1 * lowA R 3)) -
      (-lowB R 2 * (lowA R 0 * lowA R 1 * lowA R 3)) * pderiv 8 (lowDen R) = 0
    rw [hq_eq, hrow_alg]; simp only [lowA, lowB]
    rw [pderiv_rename_eq_zero_of_notMem (by decide), pderiv_rename_eq_zero_of_notMem (by decide)]; ring
  have h65 : Mat 6 5 = 0 := by
    have hq_eq : lowDen R = lowA R 2 * (lowA R 0 * lowA R 1 * lowA R 3) := by unfold lowDen; ring
    change lowDen R * pderiv 9 (-lowB R 2 * (lowA R 0 * lowA R 1 * lowA R 3)) -
      (-lowB R 2 * (lowA R 0 * lowA R 1 * lowA R 3)) * pderiv 9 (lowDen R) = 0
    rw [hq_eq, hrow_alg]; simp only [lowA, lowB]
    rw [pderiv_rename_eq_zero_of_notMem (by decide), pderiv_rename_eq_zero_of_notMem (by decide)]; ring
  have h44 : Mat 4 4 = (lowA R 1 * lowA R 2 * lowA R 3) ^ 2 *
      (lowB R 0 * rename (lowerFaceMap 0) (pderiv 6 (pivot7Free R)) -
        lowA R 0 * rename (lowerFaceMap 0) (pderiv 6 (const7Free R))) := by
    have hq_eq : lowDen R = lowA R 0 * (lowA R 1 * lowA R 2 * lowA R 3) := by unfold lowDen; ring
    change lowDen R * pderiv 8 (-lowB R 0 * (lowA R 1 * lowA R 2 * lowA R 3)) -
      (-lowB R 0 * (lowA R 1 * lowA R 2 * lowA R 3)) * pderiv 8 (lowDen R) = _
    rw [hq_eq, hrow_alg,
      show pderiv (8 : Fin 11) (lowA R 0) = rename (lowerFaceMap 0) (pderiv 6 (pivot7Free R)) from
        pderiv_rename (lowerFaceMap_injective 0) 6 (pivot7Free R),
      show pderiv (8 : Fin 11) (lowB R 0) = rename (lowerFaceMap 0) (pderiv 6 (const7Free R)) from
        pderiv_rename (lowerFaceMap_injective 0) 6 (const7Free R)]
  have h55 : Mat 5 5 = (lowA R 0 * lowA R 2 * lowA R 3) ^ 2 *
      (lowB R 1 * rename (lowerFaceMap 1) (pderiv 6 (pivot7Free R)) -
        lowA R 1 * rename (lowerFaceMap 1) (pderiv 6 (const7Free R))) := by
    have hq_eq : lowDen R = lowA R 1 * (lowA R 0 * lowA R 2 * lowA R 3) := by unfold lowDen; ring
    change lowDen R * pderiv 9 (-lowB R 1 * (lowA R 0 * lowA R 2 * lowA R 3)) -
      (-lowB R 1 * (lowA R 0 * lowA R 2 * lowA R 3)) * pderiv 9 (lowDen R) = _
    rw [hq_eq, hrow_alg,
      show pderiv (9 : Fin 11) (lowA R 1) = rename (lowerFaceMap 1) (pderiv 6 (pivot7Free R)) from
        pderiv_rename (lowerFaceMap_injective 1) 6 (pivot7Free R),
      show pderiv (9 : Fin 11) (lowB R 1) = rename (lowerFaceMap 1) (pderiv 6 (const7Free R)) from
        pderiv_rename (lowerFaceMap_injective 1) 6 (const7Free R)]
  have h66 : Mat 6 6 = (lowA R 0 * lowA R 1 * lowA R 3) ^ 2 *
      (lowB R 2 * rename (lowerFaceMap 2) (pderiv 2 (pivot7Free R)) -
        lowA R 2 * rename (lowerFaceMap 2) (pderiv 2 (const7Free R))) := by
    have hq_eq : lowDen R = lowA R 2 * (lowA R 0 * lowA R 1 * lowA R 3) := by unfold lowDen; ring
    change lowDen R * pderiv 3 (-lowB R 2 * (lowA R 0 * lowA R 1 * lowA R 3)) -
      (-lowB R 2 * (lowA R 0 * lowA R 1 * lowA R 3)) * pderiv 3 (lowDen R) = _
    rw [hq_eq, hrow_alg,
      show pderiv (3 : Fin 11) (lowA R 2) = rename (lowerFaceMap 2) (pderiv 2 (pivot7Free R)) from
        pderiv_rename (lowerFaceMap_injective 2) 2 (pivot7Free R),
      show pderiv (3 : Fin 11) (lowB R 2) = rename (lowerFaceMap 2) (pderiv 2 (const7Free R)) from
        pderiv_rename (lowerFaceMap_injective 2) 2 (const7Free R)]
  have hdet_diag : Mat.det = ∏ i : Fin 7, Mat i i := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    simp only [Matrix.transpose_apply]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 7))]
    · simp
    · intro σ _ hσ
      suffices hprod : ∏ i : Fin 7, Mat i (σ i) = 0 by rw [hprod, mul_zero]
      by_cases h0 : σ 0 ≠ 0
      · exact Finset.prod_eq_zero (mem_univ (0 : Fin 7)) (by rw [htop 0 (by decide) (σ 0)]; simp [h0.symm])
      by_cases h1 : σ 1 ≠ 1
      · exact Finset.prod_eq_zero (mem_univ (1 : Fin 7)) (by rw [htop 1 (by decide) (σ 1)]; simp [h1.symm])
      by_cases h2 : σ 2 ≠ 2
      · exact Finset.prod_eq_zero (mem_univ (2 : Fin 7)) (by rw [htop 2 (by decide) (σ 2)]; simp [h2.symm])
      by_cases h3 : σ 3 ≠ 3
      · exact Finset.prod_eq_zero (mem_univ (3 : Fin 7)) (by rw [htop 3 (by decide) (σ 3)]; simp [h3.symm])
      push Not at h0 h1 h2 h3
      have h6_mem : σ 6 = 4 ∨ σ 6 = 5 ∨ σ 6 = 6 := by
        have ne0 : σ 6 ≠ 0 := fun h => absurd (σ.injective (h.trans h0.symm)) (by decide)
        have ne1 : σ 6 ≠ 1 := fun h => absurd (σ.injective (h.trans h1.symm)) (by decide)
        have ne2 : σ 6 ≠ 2 := fun h => absurd (σ.injective (h.trans h2.symm)) (by decide)
        have ne3 : σ 6 ≠ 3 := fun h => absurd (σ.injective (h.trans h3.symm)) (by decide)
        revert ne0 ne1 ne2 ne3; generalize σ 6 = v; fin_cases v <;> decide
      rcases h6_mem with h64' | h65' | h66'
      · exact Finset.prod_eq_zero (mem_univ (6 : Fin 7)) (by rw [h64']; exact h64)
      · exact Finset.prod_eq_zero (mem_univ (6 : Fin 7)) (by rw [h65']; exact h65)
      · have h5_mem : σ 5 = 4 ∨ σ 5 = 5 := by
          have ne0 : σ 5 ≠ 0 := fun h => absurd (σ.injective (h.trans h0.symm)) (by decide)
          have ne1 : σ 5 ≠ 1 := fun h => absurd (σ.injective (h.trans h1.symm)) (by decide)
          have ne2 : σ 5 ≠ 2 := fun h => absurd (σ.injective (h.trans h2.symm)) (by decide)
          have ne3 : σ 5 ≠ 3 := fun h => absurd (σ.injective (h.trans h3.symm)) (by decide)
          have ne6 : σ 5 ≠ 6 := fun h => absurd (σ.injective (h.trans h66'.symm)) (by decide)
          revert ne0 ne1 ne2 ne3 ne6; generalize σ 5 = v; fin_cases v <;> decide
        rcases h5_mem with h54' | h55'
        · exact Finset.prod_eq_zero (mem_univ (5 : Fin 7)) (by rw [h54']; exact h54)
        · exfalso; apply hσ; ext i
          have h44' : σ 4 = 4 := by
            have ne0 : σ 4 ≠ 0 := fun h => absurd (σ.injective (h.trans h0.symm)) (by decide)
            have ne1 : σ 4 ≠ 1 := fun h => absurd (σ.injective (h.trans h1.symm)) (by decide)
            have ne2 : σ 4 ≠ 2 := fun h => absurd (σ.injective (h.trans h2.symm)) (by decide)
            have ne3 : σ 4 ≠ 3 := fun h => absurd (σ.injective (h.trans h3.symm)) (by decide)
            have ne5 : σ 4 ≠ 5 := fun h => absurd (σ.injective (h.trans h55'.symm)) (by decide)
            have ne6 : σ 4 ≠ 6 := fun h => absurd (σ.injective (h.trans h66'.symm)) (by decide)
            revert ne0 ne1 ne2 ne3 ne5 ne6; generalize σ 4 = v; fin_cases v <;> decide
          fin_cases i <;> simp [h0, h1, h2, h3, h44', h55', h66']
    · intro h; exact absurd (mem_univ _) h
  rw [hdet_diag, Fin.prod_univ_seven, htop 0 (by decide) 0, htop 1 (by decide) 1,
    htop 2 (by decide) 2, htop 3 (by decide) 3, h44, h55, h66]
  simp only [↓reduceIte]
  ring

/-- General diagonal factorization of `ratJacobianDet (up2Num R) (lowDen R) up2Vars`. -/
private theorem ratJacobianDet_up2_eq_prod (R : MvPolynomial (Fin 8) K) :
    ratJacobianDet (up2Num R) (lowDen R) up2Vars =
      (lowDen R) ^ 8 *
        ((lowA R 1 * lowA R 2 * lowA R 3) ^ 2 *
          (lowB R 0 * rename (lowerFaceMap 0) (pderiv 5 (pivot7Free R)) -
            lowA R 0 * rename (lowerFaceMap 0) (pderiv 5 (const7Free R)))) *
        ((lowA R 0 * lowA R 2 * lowA R 3) ^ 2 *
          (lowB R 1 * rename (lowerFaceMap 1) (pderiv 5 (pivot7Free R)) -
            lowA R 1 * rename (lowerFaceMap 1) (pderiv 5 (const7Free R)))) *
        ((lowA R 0 * lowA R 1 * lowA R 2) ^ 2 *
          (lowB R 3 * rename (lowerFaceMap 3) (pderiv 2 (pivot7Free R)) -
            lowA R 3 * rename (lowerFaceMap 3) (pderiv 2 (const7Free R)))) := by
  set Mat : Matrix (Fin 7) (Fin 7) (MvPolynomial (Fin 11) K) := Matrix.of fun i j =>
    lowDen R * pderiv (up2Vars j) (up2Num R i) - up2Num R i * pderiv (up2Vars j) (lowDen R)
  change Mat.det = _
  have htop : ∀ i : Fin 7, i.val < 4 → ∀ j : Fin 7,
      Mat i j = if i = j then (lowDen R) ^ 2 else 0 := by
    intro i hi j
    have hNi : up2Num R i = lowDen R * X (up2Vars i) := by
      fin_cases i <;> first | rfl | (simp at hi)
    simp only [Mat, Matrix.of_apply, hNi]
    have halg : lowDen R * pderiv (up2Vars j) (lowDen R * X (up2Vars i)) -
        lowDen R * X (up2Vars i) * pderiv (up2Vars j) (lowDen R) =
        lowDen R ^ 2 * pderiv (up2Vars j) (X (up2Vars i)) := by rw [pderiv_mul]; ring
    rw [halg]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, pderiv_X_of_ne (fun h => hij (up2Vars_injective h))]
  have hrow_alg : ∀ (A B C : MvPolynomial (Fin 11) K) (v : Fin 11),
      (A * C) * pderiv v (-B * C) - (-B * C) * pderiv v (A * C) =
        C ^ 2 * (B * pderiv v A - A * pderiv v B) := fun A B C v => by
    rw [pderiv_mul, pderiv_mul, map_neg]; ring
  have h54 : Mat 5 4 = 0 := by
    have hq_eq : lowDen R = lowA R 1 * (lowA R 0 * lowA R 2 * lowA R 3) := by unfold lowDen; ring
    change lowDen R * pderiv 6 (-lowB R 1 * (lowA R 0 * lowA R 2 * lowA R 3)) -
      (-lowB R 1 * (lowA R 0 * lowA R 2 * lowA R 3)) * pderiv 6 (lowDen R) = 0
    rw [hq_eq, hrow_alg]; simp only [lowA, lowB]
    rw [pderiv_rename_eq_zero_of_notMem (by decide), pderiv_rename_eq_zero_of_notMem (by decide)]; ring
  have h64 : Mat 6 4 = 0 := by
    have hq_eq : lowDen R = lowA R 3 * (lowA R 0 * lowA R 1 * lowA R 2) := by unfold lowDen; ring
    change lowDen R * pderiv 6 (-lowB R 3 * (lowA R 0 * lowA R 1 * lowA R 2)) -
      (-lowB R 3 * (lowA R 0 * lowA R 1 * lowA R 2)) * pderiv 6 (lowDen R) = 0
    rw [hq_eq, hrow_alg]; simp only [lowA, lowB]
    rw [pderiv_rename_eq_zero_of_notMem (by decide), pderiv_rename_eq_zero_of_notMem (by decide)]; ring
  have h65 : Mat 6 5 = 0 := by
    have hq_eq : lowDen R = lowA R 3 * (lowA R 0 * lowA R 1 * lowA R 2) := by unfold lowDen; ring
    change lowDen R * pderiv 7 (-lowB R 3 * (lowA R 0 * lowA R 1 * lowA R 2)) -
      (-lowB R 3 * (lowA R 0 * lowA R 1 * lowA R 2)) * pderiv 7 (lowDen R) = 0
    rw [hq_eq, hrow_alg]; simp only [lowA, lowB]
    rw [pderiv_rename_eq_zero_of_notMem (by decide), pderiv_rename_eq_zero_of_notMem (by decide)]; ring
  have h44 : Mat 4 4 = (lowA R 1 * lowA R 2 * lowA R 3) ^ 2 *
      (lowB R 0 * rename (lowerFaceMap 0) (pderiv 5 (pivot7Free R)) -
        lowA R 0 * rename (lowerFaceMap 0) (pderiv 5 (const7Free R))) := by
    have hq_eq : lowDen R = lowA R 0 * (lowA R 1 * lowA R 2 * lowA R 3) := by unfold lowDen; ring
    change lowDen R * pderiv 6 (-lowB R 0 * (lowA R 1 * lowA R 2 * lowA R 3)) -
      (-lowB R 0 * (lowA R 1 * lowA R 2 * lowA R 3)) * pderiv 6 (lowDen R) = _
    rw [hq_eq, hrow_alg,
      show pderiv (6 : Fin 11) (lowA R 0) = rename (lowerFaceMap 0) (pderiv 5 (pivot7Free R)) from
        pderiv_rename (lowerFaceMap_injective 0) 5 (pivot7Free R),
      show pderiv (6 : Fin 11) (lowB R 0) = rename (lowerFaceMap 0) (pderiv 5 (const7Free R)) from
        pderiv_rename (lowerFaceMap_injective 0) 5 (const7Free R)]
  have h55 : Mat 5 5 = (lowA R 0 * lowA R 2 * lowA R 3) ^ 2 *
      (lowB R 1 * rename (lowerFaceMap 1) (pderiv 5 (pivot7Free R)) -
        lowA R 1 * rename (lowerFaceMap 1) (pderiv 5 (const7Free R))) := by
    have hq_eq : lowDen R = lowA R 1 * (lowA R 0 * lowA R 2 * lowA R 3) := by unfold lowDen; ring
    change lowDen R * pderiv 7 (-lowB R 1 * (lowA R 0 * lowA R 2 * lowA R 3)) -
      (-lowB R 1 * (lowA R 0 * lowA R 2 * lowA R 3)) * pderiv 7 (lowDen R) = _
    rw [hq_eq, hrow_alg,
      show pderiv (7 : Fin 11) (lowA R 1) = rename (lowerFaceMap 1) (pderiv 5 (pivot7Free R)) from
        pderiv_rename (lowerFaceMap_injective 1) 5 (pivot7Free R),
      show pderiv (7 : Fin 11) (lowB R 1) = rename (lowerFaceMap 1) (pderiv 5 (const7Free R)) from
        pderiv_rename (lowerFaceMap_injective 1) 5 (const7Free R)]
  have h66 : Mat 6 6 = (lowA R 0 * lowA R 1 * lowA R 2) ^ 2 *
      (lowB R 3 * rename (lowerFaceMap 3) (pderiv 2 (pivot7Free R)) -
        lowA R 3 * rename (lowerFaceMap 3) (pderiv 2 (const7Free R))) := by
    have hq_eq : lowDen R = lowA R 3 * (lowA R 0 * lowA R 1 * lowA R 2) := by unfold lowDen; ring
    change lowDen R * pderiv 3 (-lowB R 3 * (lowA R 0 * lowA R 1 * lowA R 2)) -
      (-lowB R 3 * (lowA R 0 * lowA R 1 * lowA R 2)) * pderiv 3 (lowDen R) = _
    rw [hq_eq, hrow_alg,
      show pderiv (3 : Fin 11) (lowA R 3) = rename (lowerFaceMap 3) (pderiv 2 (pivot7Free R)) from
        pderiv_rename (lowerFaceMap_injective 3) 2 (pivot7Free R),
      show pderiv (3 : Fin 11) (lowB R 3) = rename (lowerFaceMap 3) (pderiv 2 (const7Free R)) from
        pderiv_rename (lowerFaceMap_injective 3) 2 (const7Free R)]
  have hdet_diag : Mat.det = ∏ i : Fin 7, Mat i i := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    simp only [Matrix.transpose_apply]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 7))]
    · simp
    · intro σ _ hσ
      suffices hprod : ∏ i : Fin 7, Mat i (σ i) = 0 by rw [hprod, mul_zero]
      by_cases h0 : σ 0 ≠ 0
      · exact Finset.prod_eq_zero (mem_univ (0 : Fin 7)) (by rw [htop 0 (by decide) (σ 0)]; simp [h0.symm])
      by_cases h1 : σ 1 ≠ 1
      · exact Finset.prod_eq_zero (mem_univ (1 : Fin 7)) (by rw [htop 1 (by decide) (σ 1)]; simp [h1.symm])
      by_cases h2 : σ 2 ≠ 2
      · exact Finset.prod_eq_zero (mem_univ (2 : Fin 7)) (by rw [htop 2 (by decide) (σ 2)]; simp [h2.symm])
      by_cases h3 : σ 3 ≠ 3
      · exact Finset.prod_eq_zero (mem_univ (3 : Fin 7)) (by rw [htop 3 (by decide) (σ 3)]; simp [h3.symm])
      push Not at h0 h1 h2 h3
      have h6_mem : σ 6 = 4 ∨ σ 6 = 5 ∨ σ 6 = 6 := by
        have ne0 : σ 6 ≠ 0 := fun h => absurd (σ.injective (h.trans h0.symm)) (by decide)
        have ne1 : σ 6 ≠ 1 := fun h => absurd (σ.injective (h.trans h1.symm)) (by decide)
        have ne2 : σ 6 ≠ 2 := fun h => absurd (σ.injective (h.trans h2.symm)) (by decide)
        have ne3 : σ 6 ≠ 3 := fun h => absurd (σ.injective (h.trans h3.symm)) (by decide)
        revert ne0 ne1 ne2 ne3; generalize σ 6 = v; fin_cases v <;> decide
      rcases h6_mem with h64' | h65' | h66'
      · exact Finset.prod_eq_zero (mem_univ (6 : Fin 7)) (by rw [h64']; exact h64)
      · exact Finset.prod_eq_zero (mem_univ (6 : Fin 7)) (by rw [h65']; exact h65)
      · have h5_mem : σ 5 = 4 ∨ σ 5 = 5 := by
          have ne0 : σ 5 ≠ 0 := fun h => absurd (σ.injective (h.trans h0.symm)) (by decide)
          have ne1 : σ 5 ≠ 1 := fun h => absurd (σ.injective (h.trans h1.symm)) (by decide)
          have ne2 : σ 5 ≠ 2 := fun h => absurd (σ.injective (h.trans h2.symm)) (by decide)
          have ne3 : σ 5 ≠ 3 := fun h => absurd (σ.injective (h.trans h3.symm)) (by decide)
          have ne6 : σ 5 ≠ 6 := fun h => absurd (σ.injective (h.trans h66'.symm)) (by decide)
          revert ne0 ne1 ne2 ne3 ne6; generalize σ 5 = v; fin_cases v <;> decide
        rcases h5_mem with h54' | h55'
        · exact Finset.prod_eq_zero (mem_univ (5 : Fin 7)) (by rw [h54']; exact h54)
        · exfalso; apply hσ; ext i
          have h44' : σ 4 = 4 := by
            have ne0 : σ 4 ≠ 0 := fun h => absurd (σ.injective (h.trans h0.symm)) (by decide)
            have ne1 : σ 4 ≠ 1 := fun h => absurd (σ.injective (h.trans h1.symm)) (by decide)
            have ne2 : σ 4 ≠ 2 := fun h => absurd (σ.injective (h.trans h2.symm)) (by decide)
            have ne3 : σ 4 ≠ 3 := fun h => absurd (σ.injective (h.trans h3.symm)) (by decide)
            have ne5 : σ 4 ≠ 5 := fun h => absurd (σ.injective (h.trans h55'.symm)) (by decide)
            have ne6 : σ 4 ≠ 6 := fun h => absurd (σ.injective (h.trans h66'.symm)) (by decide)
            revert ne0 ne1 ne2 ne3 ne5 ne6; generalize σ 4 = v; fin_cases v <;> decide
          fin_cases i <;> simp [h0, h1, h2, h3, h44', h55', h66']
    · intro h; exact absurd (mem_univ _) h
  rw [hdet_diag, Fin.prod_univ_seven, htop 0 (by decide) 0, htop 1 (by decide) 1,
    htop 2 (by decide) 2, htop 3 (by decide) 3, h44, h55, h66]
  simp only [↓reduceIte]
  ring

/-- Helper: root equation `y₀ * pivot7Free + const7Free = 0` on the uncoupled slice `t₁ = t₂ = t`. -/
private theorem uncoupled_face0_root {M : Fin 3 → Fin 3 → K} {κ c : K} (hκ : κ ≠ 0)
    {x a b r q₀ t : K} (hAQ : eval ![a, b, r, t] (ternAQ M) ≠ 0) :
    let R := d1Rule M 0 0 κ c
    let y₀ := κ * (-eval ![a, b, r, t] (ternBQ M) / eval ![a, b, r, t] (ternAQ M)) + c
    y₀ * eval ![x, a, b, r, q₀, t, t] (pivot7Free R) +
      eval ![x, a, b, r, q₀, t, t] (const7Free R) = 0 := by
  intro R y₀
  have hR : PolyMA R := polyMA_d1Rule M 0 0 κ c
  have h1 := uncoupled_ternary_restriction (A := K) M κ c hκ x a b r q₀ t
    (-eval ![a, b, r, t] (ternBQ M) / eval ![a, b, r, t] (ternAQ M))
  rw [aeval_ternAQ_mul_add_ternBQ] at h1
  simp only [aeval_eq_eval, Algebra.algebraMap_self, RingHom.id_apply] at h1
  have h0 : eval ![a, b, r, t] (ternAQ M) *
      (-eval ![a, b, r, t] (ternBQ M) / eval ![a, b, r, t] (ternAQ M)) +
      eval ![a, b, r, t] (ternBQ M) = 0 := by field_simp [hAQ]; ring
  rw [h0, mul_zero] at h1
  have hsnoc : Fin.snoc (![x, a, b, r, q₀, t, t] : Fin 7 → K) y₀ =
      ![x, a, b, r, q₀, t, t, y₀] := by funext i; fin_cases i <;> rfl
  change eval ![x, a, b, r, q₀, t, t, y₀] R = 0 at h1
  rw [← hsnoc] at h1
  conv_lhs at h1 => rw [eq_X7_mul_pivot7Free_add_const7Free hR]
  have hcomp : Fin.snoc (![x, a, b, r, q₀, t, t] : Fin 7 → K) y₀ ∘ Fin.castSucc =
      ![x, a, b, r, q₀, t, t] := by funext i; exact Fin.snoc_castSucc _ _ _
  have h7 : (Fin.snoc (![x, a, b, r, q₀, t, t] : Fin 7 → K) y₀ : Fin 8 → K) 7 = y₀ := by
    simp [Fin.snoc]
  rw [map_add, map_mul, eval_X, eval_rename, eval_rename, hcomp, h7] at h1
  exact h1

/-- Helper: root equation `y * pivot7Free + const7Free = 0` on `134` / `234`. -/
private theorem lower134_face_root {M : Fin 3 → Fin 3 → K} {κ c : K} (hκ : κ ≠ 0)
    (x u r t s : K) :
    let R := d1Rule M 0 0 κ c
    (κ * u + c) * eval ![x, u, r, r, t, t, s] (pivot7Free R) +
      eval ![x, u, r, r, t, t, s] (const7Free R) = 0 := by
  intro R
  have hR : PolyMA R := polyMA_d1Rule M 0 0 κ c
  have h1 := lower134_root (A := K) M 0 0 κ c hκ x u r t s
  change eval ![x, u, r, r, t, t, s, κ * u + c] R = 0 at h1
  have hsnoc : Fin.snoc (![x, u, r, r, t, t, s] : Fin 7 → K) (κ * u + c) =
      ![x, u, r, r, t, t, s, κ * u + c] := by funext i; fin_cases i <;> rfl
  rw [← hsnoc] at h1
  conv_lhs at h1 => rw [eq_X7_mul_pivot7Free_add_const7Free hR]
  have hcomp : Fin.snoc (![x, u, r, r, t, t, s] : Fin 7 → K) (κ * u + c) ∘ Fin.castSucc =
      ![x, u, r, r, t, t, s] := by funext i; exact Fin.snoc_castSucc _ _ _
  have h7 : (Fin.snoc (![x, u, r, r, t, t, s] : Fin 7 → K) (κ * u + c) : Fin 8 → K) 7 = κ * u + c := by
    simp [Fin.snoc]
  rw [map_add, map_mul, eval_X, eval_rename, eval_rename, hcomp, h7] at h1
  exact h1

/-- **Submersive minor for `up₁` on the zero-coupling slice (§40, `w ≠ 0` case)**:
when `∂₆ R ≠ 0` at the uncoupled root `y₀`, `lowDen R * ratJacobianDet (up1Num R) (lowDen R) up1Vars`
is nonzero at `zeroSubPt x a b r q₀ t s`. -/
theorem eval_ratJacobianDet_up1_zeroSub_ne_zero
    {M : Fin 3 → Fin 3 → K} {κ c : K} (hκ : κ ≠ 0)
    {x a b r q₀ t s : K}
    (hxq : κ * x + c ≠ q₀) (hxs : κ * x + c ≠ s)
    (hAQ : eval ![a, b, r, t] (ternAQ M) ≠ 0)
    (hmr : mEval M r t ≠ 0) (hma : mEval M a t ≠ 0)
    (hpd6 : eval ![x, a, b, r, q₀, t, t,
        κ * (-eval ![a, b, r, t] (ternBQ M) / eval ![a, b, r, t] (ternAQ M)) + c]
      (pderiv (6 : Fin 8) (d1Rule M 0 0 κ c)) ≠ 0) :
    let R := d1Rule M 0 0 κ c
    eval (zeroSubPt x a b r q₀ t s) (lowDen R * ratJacobianDet (up1Num R) (lowDen R) up1Vars) ≠ 0 := by
  intro R
  set w := zeroSubPt x a b r q₀ t s
  set y₀ := κ * (-eval ![a, b, r, t] (ternBQ M) / eval ![a, b, r, t] (ternAQ M)) + c
  have hR : PolyMA R := polyMA_d1Rule M 0 0 κ c
  have hA0_ne : eval w (lowA R 0) ≠ 0 := by
    rw [lowA, eval_rename]
    have hc : w ∘ lowerFaceMap 0 = ![x, a, b, r, q₀, t, t] := by funext i; fin_cases i <;> rfl
    rw [hc]
    have hp := uncoupled_pivot7_eq (A := K) M κ c hκ x a b r q₀ t
    simp only [aeval_eq_eval, Algebra.algebraMap_self, RingHom.id_apply] at hp
    change eval ![x, a, b, r, q₀, t, t] (pivot7Free (d1Rule M 0 0 κ c)) ≠ 0
    rw [hp]; exact mul_ne_zero (mul_ne_zero (inv_ne_zero hκ) (sub_ne_zero.mpr hxq)) hAQ
  have hA1_ne : eval w (lowA R 1) ≠ 0 := by
    rw [lowA, eval_rename]
    have hc : w ∘ lowerFaceMap 1 = ![x, a, b, r, q₀, t, t] := by funext i; fin_cases i <;> rfl
    rw [hc]
    have hp := uncoupled_pivot7_eq (A := K) M κ c hκ x a b r q₀ t
    simp only [aeval_eq_eval, Algebra.algebraMap_self, RingHom.id_apply] at hp
    change eval ![x, a, b, r, q₀, t, t] (pivot7Free (d1Rule M 0 0 κ c)) ≠ 0
    rw [hp]; exact mul_ne_zero (mul_ne_zero (inv_ne_zero hκ) (sub_ne_zero.mpr hxq)) hAQ
  have hA2_ne : eval w (lowA R 2) ≠ 0 := by
    rw [lowA, eval_rename]
    have hc : w ∘ lowerFaceMap 2 = ![x, a, r, r, t, t, s] := by funext i; fin_cases i <;> rfl
    rw [hc]
    have hp := lower134_pivot (A := K) M 0 0 κ c x a r t s
    simp only [aeval_eq_eval, Algebra.algebraMap_self, RingHom.id_apply] at hp
    change eval ![x, a, r, r, t, t, s] (pivot7Free (d1Rule M 0 0 κ c)) ≠ 0
    rw [hp]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hκ)) (sub_ne_zero.mpr hxs)) hmr
  have hA3_ne : eval w (lowA R 3) ≠ 0 := by
    rw [lowA, eval_rename]
    have hc : w ∘ lowerFaceMap 3 = ![x, b, r, r, t, t, s] := by funext i; fin_cases i <;> rfl
    rw [hc]
    have hp := lower134_pivot (A := K) M 0 0 κ c x b r t s
    simp only [aeval_eq_eval, Algebra.algebraMap_self, RingHom.id_apply] at hp
    change eval ![x, b, r, r, t, t, s] (pivot7Free (d1Rule M 0 0 κ c)) ≠ 0
    rw [hp]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hκ)) (sub_ne_zero.mpr hxs)) hmr
  have hq_ne : eval w (lowDen R) ≠ 0 := by
    simp only [lowDen, map_mul]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero hA0_ne hA1_ne) hA2_ne) hA3_ne
  have hroot0 := uncoupled_face0_root hκ (c := c) (x := x) (q₀ := q₀) hAQ
  have hroot2 := lower134_face_root (M := M) (c := c) hκ x a r t s
  have hcl0 : eval w (lowB R 0 * rename (lowerFaceMap 0) (pderiv 6 (pivot7Free R)) -
      lowA R 0 * rename (lowerFaceMap 0) (pderiv 6 (const7Free R))) ≠ 0 := by
    rw [map_sub, map_mul, map_mul, lowA, lowB, eval_rename, eval_rename, eval_rename, eval_rename]
    have hc : w ∘ lowerFaceMap 0 = ![x, a, b, r, q₀, t, t] := by funext i; fin_cases i <;> rfl
    rw [hc]
    have hcl := cleared_solve_pderiv_at_root (A := K) hR ![x, a, b, r, q₀, t, t] y₀ hroot0 6
    have hsnoc : Fin.snoc (![x, a, b, r, q₀, t, t] : Fin 7 → K) y₀ = ![x, a, b, r, q₀, t, t, y₀] := by
      funext i; fin_cases i <;> rfl
    rw [hsnoc] at hcl; simp only [aeval_eq_eval] at hcl
    rw [hcl]
    have hA0' : eval ![x, a, b, r, q₀, t, t] (pivot7Free R) ≠ 0 := by rw [← hc, ← eval_rename]; exact hA0_ne
    exact mul_ne_zero (neg_ne_zero.mpr hA0') hpd6
  have hcl1 : eval w (lowB R 1 * rename (lowerFaceMap 1) (pderiv 6 (pivot7Free R)) -
      lowA R 1 * rename (lowerFaceMap 1) (pderiv 6 (const7Free R))) ≠ 0 := by
    rw [map_sub, map_mul, map_mul, lowA, lowB, eval_rename, eval_rename, eval_rename, eval_rename]
    have hc : w ∘ lowerFaceMap 1 = ![x, a, b, r, q₀, t, t] := by funext i; fin_cases i <;> rfl
    rw [hc]
    have hcl := cleared_solve_pderiv_at_root (A := K) hR ![x, a, b, r, q₀, t, t] y₀ hroot0 6
    have hsnoc : Fin.snoc (![x, a, b, r, q₀, t, t] : Fin 7 → K) y₀ = ![x, a, b, r, q₀, t, t, y₀] := by
      funext i; fin_cases i <;> rfl
    rw [hsnoc] at hcl; simp only [aeval_eq_eval] at hcl
    rw [hcl]
    have hA1' : eval ![x, a, b, r, q₀, t, t] (pivot7Free R) ≠ 0 := by rw [← hc, ← eval_rename]; exact hA1_ne
    exact mul_ne_zero (neg_ne_zero.mpr hA1') hpd6
  have hcl2 : eval w (lowB R 2 * rename (lowerFaceMap 2) (pderiv 2 (pivot7Free R)) -
      lowA R 2 * rename (lowerFaceMap 2) (pderiv 2 (const7Free R))) ≠ 0 := by
    rw [map_sub, map_mul, map_mul, lowA, lowB, eval_rename, eval_rename, eval_rename, eval_rename]
    have hc : w ∘ lowerFaceMap 2 = ![x, a, r, r, t, t, s] := by funext i; fin_cases i <;> rfl
    rw [hc]
    have hcl := cleared_solve_pderiv_at_root (A := K) hR ![x, a, r, r, t, t, s] (κ * a + c) hroot2 2
    have hsnoc : Fin.snoc (![x, a, r, r, t, t, s] : Fin 7 → K) (κ * a + c) =
        ![x, a, r, r, t, t, s, κ * a + c] := by funext i; fin_cases i <;> rfl
    rw [hsnoc] at hcl
    have hpd := twoPlusTwo_lower134_pderiv (A := K) M 0 0 κ c hκ x a r t s 2
    simp only [aeval_eq_eval, Matrix.cons_val] at hcl hpd
    change eval ![x, a, r, r, t, t, s, κ * a + c] (pderiv (Fin.castSucc 2) R) =
      (κ * x + c - s) * -mEval M a t at hpd
    rw [hcl, hpd]
    have hA2' : eval ![x, a, r, r, t, t, s] (pivot7Free R) ≠ 0 := by rw [← hc, ← eval_rename]; exact hA2_ne
    exact mul_ne_zero (neg_ne_zero.mpr hA2') (mul_ne_zero (sub_ne_zero.mpr hxs) (neg_ne_zero.mpr hma))
  rw [ratJacobianDet_up1_eq_prod R]
  simp only [map_mul, map_pow]
  refine mul_ne_zero hq_ne (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 8 hq_ne) ?_) ?_) ?_)
  · exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hA1_ne hA2_ne) hA3_ne)) hcl0
  · exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hA0_ne hA2_ne) hA3_ne)) hcl1
  · exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hA0_ne hA1_ne) hA3_ne)) hcl2

/-- **Submersive minor for `up₂` on the zero-coupling slice (§40, `v ≠ 0` case)**:
when `∂₅ R ≠ 0` at the uncoupled root `y₀`, `lowDen R * ratJacobianDet (up2Num R) (lowDen R) up2Vars`
is nonzero at `zeroSubPt x a b r q₀ t s`. -/
theorem eval_ratJacobianDet_up2_zeroSub_ne_zero
    {M : Fin 3 → Fin 3 → K} {κ c : K} (hκ : κ ≠ 0)
    {x a b r q₀ t s : K}
    (hxq : κ * x + c ≠ q₀) (hxs : κ * x + c ≠ s)
    (hAQ : eval ![a, b, r, t] (ternAQ M) ≠ 0)
    (hmr : mEval M r t ≠ 0) (hmb : mEval M b t ≠ 0)
    (hpd5 : eval ![x, a, b, r, q₀, t, t,
        κ * (-eval ![a, b, r, t] (ternBQ M) / eval ![a, b, r, t] (ternAQ M)) + c]
      (pderiv (5 : Fin 8) (d1Rule M 0 0 κ c)) ≠ 0) :
    let R := d1Rule M 0 0 κ c
    eval (zeroSubPt x a b r q₀ t s) (lowDen R * ratJacobianDet (up2Num R) (lowDen R) up2Vars) ≠ 0 := by
  intro R
  set w := zeroSubPt x a b r q₀ t s
  set y₀ := κ * (-eval ![a, b, r, t] (ternBQ M) / eval ![a, b, r, t] (ternAQ M)) + c
  have hR : PolyMA R := polyMA_d1Rule M 0 0 κ c
  have hA0_ne : eval w (lowA R 0) ≠ 0 := by
    rw [lowA, eval_rename]
    have hc : w ∘ lowerFaceMap 0 = ![x, a, b, r, q₀, t, t] := by funext i; fin_cases i <;> rfl
    rw [hc]
    have hp := uncoupled_pivot7_eq (A := K) M κ c hκ x a b r q₀ t
    simp only [aeval_eq_eval, Algebra.algebraMap_self, RingHom.id_apply] at hp
    change eval ![x, a, b, r, q₀, t, t] (pivot7Free (d1Rule M 0 0 κ c)) ≠ 0
    rw [hp]; exact mul_ne_zero (mul_ne_zero (inv_ne_zero hκ) (sub_ne_zero.mpr hxq)) hAQ
  have hA1_ne : eval w (lowA R 1) ≠ 0 := by
    rw [lowA, eval_rename]
    have hc : w ∘ lowerFaceMap 1 = ![x, a, b, r, q₀, t, t] := by funext i; fin_cases i <;> rfl
    rw [hc]
    have hp := uncoupled_pivot7_eq (A := K) M κ c hκ x a b r q₀ t
    simp only [aeval_eq_eval, Algebra.algebraMap_self, RingHom.id_apply] at hp
    change eval ![x, a, b, r, q₀, t, t] (pivot7Free (d1Rule M 0 0 κ c)) ≠ 0
    rw [hp]; exact mul_ne_zero (mul_ne_zero (inv_ne_zero hκ) (sub_ne_zero.mpr hxq)) hAQ
  have hA2_ne : eval w (lowA R 2) ≠ 0 := by
    rw [lowA, eval_rename]
    have hc : w ∘ lowerFaceMap 2 = ![x, a, r, r, t, t, s] := by funext i; fin_cases i <;> rfl
    rw [hc]
    have hp := lower134_pivot (A := K) M 0 0 κ c x a r t s
    simp only [aeval_eq_eval, Algebra.algebraMap_self, RingHom.id_apply] at hp
    change eval ![x, a, r, r, t, t, s] (pivot7Free (d1Rule M 0 0 κ c)) ≠ 0
    rw [hp]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hκ)) (sub_ne_zero.mpr hxs)) hmr
  have hA3_ne : eval w (lowA R 3) ≠ 0 := by
    rw [lowA, eval_rename]
    have hc : w ∘ lowerFaceMap 3 = ![x, b, r, r, t, t, s] := by funext i; fin_cases i <;> rfl
    rw [hc]
    have hp := lower134_pivot (A := K) M 0 0 κ c x b r t s
    simp only [aeval_eq_eval, Algebra.algebraMap_self, RingHom.id_apply] at hp
    change eval ![x, b, r, r, t, t, s] (pivot7Free (d1Rule M 0 0 κ c)) ≠ 0
    rw [hp]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hκ)) (sub_ne_zero.mpr hxs)) hmr
  have hq_ne : eval w (lowDen R) ≠ 0 := by
    simp only [lowDen, map_mul]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero hA0_ne hA1_ne) hA2_ne) hA3_ne
  have hroot0 := uncoupled_face0_root hκ (c := c) (x := x) (q₀ := q₀) hAQ
  have hroot3 := lower134_face_root (M := M) (c := c) hκ x b r t s
  have hcl0 : eval w (lowB R 0 * rename (lowerFaceMap 0) (pderiv 5 (pivot7Free R)) -
      lowA R 0 * rename (lowerFaceMap 0) (pderiv 5 (const7Free R))) ≠ 0 := by
    rw [map_sub, map_mul, map_mul, lowA, lowB, eval_rename, eval_rename, eval_rename, eval_rename]
    have hc : w ∘ lowerFaceMap 0 = ![x, a, b, r, q₀, t, t] := by funext i; fin_cases i <;> rfl
    rw [hc]
    have hcl := cleared_solve_pderiv_at_root (A := K) hR ![x, a, b, r, q₀, t, t] y₀ hroot0 5
    have hsnoc : Fin.snoc (![x, a, b, r, q₀, t, t] : Fin 7 → K) y₀ = ![x, a, b, r, q₀, t, t, y₀] := by
      funext i; fin_cases i <;> rfl
    rw [hsnoc] at hcl; simp only [aeval_eq_eval] at hcl
    rw [hcl]
    have hA0' : eval ![x, a, b, r, q₀, t, t] (pivot7Free R) ≠ 0 := by rw [← hc, ← eval_rename]; exact hA0_ne
    exact mul_ne_zero (neg_ne_zero.mpr hA0') hpd5
  have hcl1 : eval w (lowB R 1 * rename (lowerFaceMap 1) (pderiv 5 (pivot7Free R)) -
      lowA R 1 * rename (lowerFaceMap 1) (pderiv 5 (const7Free R))) ≠ 0 := by
    rw [map_sub, map_mul, map_mul, lowA, lowB, eval_rename, eval_rename, eval_rename, eval_rename]
    have hc : w ∘ lowerFaceMap 1 = ![x, a, b, r, q₀, t, t] := by funext i; fin_cases i <;> rfl
    rw [hc]
    have hcl := cleared_solve_pderiv_at_root (A := K) hR ![x, a, b, r, q₀, t, t] y₀ hroot0 5
    have hsnoc : Fin.snoc (![x, a, b, r, q₀, t, t] : Fin 7 → K) y₀ = ![x, a, b, r, q₀, t, t, y₀] := by
      funext i; fin_cases i <;> rfl
    rw [hsnoc] at hcl; simp only [aeval_eq_eval] at hcl
    rw [hcl]
    have hA1' : eval ![x, a, b, r, q₀, t, t] (pivot7Free R) ≠ 0 := by rw [← hc, ← eval_rename]; exact hA1_ne
    exact mul_ne_zero (neg_ne_zero.mpr hA1') hpd5
  have hcl3 : eval w (lowB R 3 * rename (lowerFaceMap 3) (pderiv 2 (pivot7Free R)) -
      lowA R 3 * rename (lowerFaceMap 3) (pderiv 2 (const7Free R))) ≠ 0 := by
    rw [map_sub, map_mul, map_mul, lowA, lowB, eval_rename, eval_rename, eval_rename, eval_rename]
    have hc : w ∘ lowerFaceMap 3 = ![x, b, r, r, t, t, s] := by funext i; fin_cases i <;> rfl
    rw [hc]
    have hcl := cleared_solve_pderiv_at_root (A := K) hR ![x, b, r, r, t, t, s] (κ * b + c) hroot3 2
    have hsnoc : Fin.snoc (![x, b, r, r, t, t, s] : Fin 7 → K) (κ * b + c) =
        ![x, b, r, r, t, t, s, κ * b + c] := by funext i; fin_cases i <;> rfl
    rw [hsnoc] at hcl
    have hpd := twoPlusTwo_lower134_pderiv (A := K) M 0 0 κ c hκ x b r t s 2
    simp only [aeval_eq_eval, Matrix.cons_val] at hcl hpd
    change eval ![x, b, r, r, t, t, s, κ * b + c] (pderiv (Fin.castSucc 2) R) =
      (κ * x + c - s) * -mEval M b t at hpd
    rw [hcl, hpd]
    have hA3' : eval ![x, b, r, r, t, t, s] (pivot7Free R) ≠ 0 := by rw [← hc, ← eval_rename]; exact hA3_ne
    exact mul_ne_zero (neg_ne_zero.mpr hA3') (mul_ne_zero (sub_ne_zero.mpr hxs) (neg_ne_zero.mpr hmb))
  rw [ratJacobianDet_up2_eq_prod R]
  simp only [map_mul, map_pow]
  refine mul_ne_zero hq_ne (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 8 hq_ne) ?_) ?_) ?_)
  · exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hA1_ne hA2_ne) hA3_ne)) hcl0
  · exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hA0_ne hA2_ne) hA3_ne)) hcl1
  · exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hA0_ne hA1_ne) hA2_ne)) hcl3

/-- Existence of a generic point `(x, a, b, r, q₀, t, s)` on the zero-coupling slice where
all required denominators, `m(a,t), m(b,t), m(r,t)`, `A_Q(a,b,r,t)`, and `ternDet(a,b,r,t)`
are simultaneously nonzero. -/
theorem exists_zeroSub_generic_point [CharZero K] {M : Fin 3 → Fin 3 → K}
    (hM : M ≠ 0) (hDet : ternDet M ≠ 0) (κ c : K) :
    ∃ x a b r q₀ t s : K,
      κ * x + c ≠ q₀ ∧ κ * x + c ≠ s ∧
      eval ![a, b, r, t] (ternAQ M) ≠ 0 ∧
      eval ![a, b, r, t] (ternDet M) ≠ 0 ∧
      mEval M a t ≠ 0 ∧ mEval M b t ≠ 0 ∧ mEval M r t ≠ 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hP : ternAQ M * ternDet M * mPoly M (0 : Fin 4) 3 * mPoly M 1 3 * mPoly M 2 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (ternAQ_ne_zero hM) hDet)
      (mPoly_ne_zero hM (by decide))) (mPoly_ne_zero hM (by decide))) (mPoly_ne_zero hM (by decide))
  obtain ⟨v, hv⟩ := exists_eval_ne_zero_iff.mpr hP
  simp only [map_mul] at hv
  have hv_vec : v = ![v 0, v 1, v 2, v 3] := by funext i; fin_cases i <;> rfl
  have hm_eq : ∀ u : Fin 4, eval v (mPoly M u 3) = mEval M (v u) (v 3) := fun u => by
    simp [mPoly, mEval, map_sum, map_mul, map_pow]
  refine ⟨0, v 0, v 1, v 2, c + 1, v 3, c + 1, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hv_vec]; exact left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hv)))
  · rw [← hv_vec]; exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hv)))
  · rw [← hm_eq 0]; exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hv))
  · rw [← hm_eq 1]; exact right_ne_zero_of_mul (left_ne_zero_of_mul hv)
  · rw [← hm_eq 2]; exact right_ne_zero_of_mul hv

/-! ## Section 4: Cross-identity bridge for `up₂`, unified `fam8Hom` contradiction, and global D1 exclusion -/

/-- Localization cross-identity bridge for `up₂` and `up₃` (`crossPoly 1 2 = 0`). -/
theorem cross_identity_away_up2 [Infinite K]
    {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (hGA : GenericAgree (evalP R))
    {h : MvPolynomial (Fin 11) K} (hh : h ≠ 0) (hq : lowDen R ∣ h) :
    ratLocMapHom (up2Num R) hq (const7Free R) * ratLocMapHom (up3Num R) hq (pivot7Free R) =
      ratLocMapHom (up2Num R) hq (pivot7Free R) * ratLocMapHom (up3Num R) hq (const7Free R) := by
  let L := Localization.Away h
  let lhs := ratLocMapHom (up2Num R) hq (const7Free R) * ratLocMapHom (up3Num R) hq (pivot7Free R)
  let rhs := ratLocMapHom (up2Num R) hq (pivot7Free R) * ratLocMapHom (up3Num R) hq (const7Free R)
  obtain ⟨⟨p, ⟨_, n, rfl⟩⟩, hsurj⟩ := IsLocalization.surj (Submonoid.powers h) (lhs - rhs)
  have hp0 : p = 0 := by
    by_contra hp
    have hph : p * h ≠ 0 := mul_ne_zero hp hh
    obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr hph
    rw [map_mul] at hz
    have hpz : eval z p ≠ 0 := left_ne_zero_of_mul hz
    have hhz : eval z h ≠ 0 := right_ne_zero_of_mul hz
    apply hpz
    have hunit : IsUnit ((eval z : MvPolynomial (Fin 11) K →+* K) h) := isUnit_iff_ne_zero.mpr hhz
    let evZ : L →+* K := IsLocalization.Away.lift h hunit
    have hevZ_alg : ∀ f : MvPolynomial (Fin 11) K, evZ (algebraMap _ L f) = eval z f :=
      fun f => IsLocalization.Away.lift_eq h hunit f
    have hq_ne : eval z (lowDen R) ≠ 0 := by
      obtain ⟨k, hk⟩ := hq
      intro hq0; apply hhz; rw [hk, map_mul, hq0, zero_mul]
    have hA_ne : ∀ ℓ : Fin 4, eval z (lowA R ℓ) ≠ 0 := by
      intro ℓ
      simp only [lowDen, map_mul] at hq_ne
      fin_cases ℓ
      · exact left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hq_ne))
      · exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hq_ne))
      · exact right_ne_zero_of_mul (left_ne_zero_of_mul hq_ne)
      · exact right_ne_zero_of_mul hq_ne
    have hreg : ∀ ℓ : Fin 4, slope (evalP R) ((initialOfCoords z).lowerFace ℓ) ≠ 0 := fun ℓ => by
      rw [← eval_lowA hR z ℓ]; exact hA_ne ℓ
    have hrat_X : ∀ (N : Fin 7 → MvPolynomial (Fin 11) K) (i : Fin 7),
        evZ (ratLocMapHom N hq (X i)) = eval z (N i) / eval z (lowDen R) := fun N i => by
      have hmul := congrArg evZ (ratLocHom_X_mul_q N hq L i)
      rw [map_mul, hevZ_alg, hevZ_alg] at hmul
      exact (eq_div_iff hq_ne).mpr hmul
    have hev_rat : ∀ (N : Fin 7 → MvPolynomial (Fin 11) K) (P : MvPolynomial (Fin 7) K),
        evZ (ratLocMapHom N hq P) = eval (fun i => eval z (N i) / eval z (lowDen R)) P := fun N P => by
      have hhom : evZ.comp (ratLocMapHom N hq) =
          (eval (fun i => eval z (N i) / eval z (lowDen R)) : MvPolynomial (Fin 7) K →+* K) := by
        apply MvPolynomial.ringHom_ext
        · intro c
          simp only [RingHom.comp_apply, eval_C]
          rw [ratLocMapHom, ratLocHom_C, hevZ_alg, eval_C]
        · intro i
          simp only [RingHom.comp_apply, eval_X]
          exact hrat_X N i
      exact RingHom.congr_fun hhom P
    have hsol : ∀ ℓ : Fin 4, -eval z (lowB R ℓ) / eval z (lowA R ℓ) =
        solve (evalP R) ((initialOfCoords z).lowerFace ℓ) := fun ℓ => by
      rw [solve, eval_lowA hR, eval_lowB hR]
    have hup2_vec : (fun i : Fin 7 => eval z (up2Num R i) / eval z (lowDen R)) =
        (fun i : Fin 7 => (initialOfCoords z).upperFace (evalP R) 1 i.castSucc) := by
      funext i
      have h0 := hA_ne 0; have h1 := hA_ne 1; have h2 := hA_ne 2; have h3 := hA_ne 3
      fin_cases i
      · simp [up2Num, mul_div_cancel_left₀ _ hq_ne, Initial.upperFace, Initial.faceUpper₂, face, initialOfCoords]
      · simp [up2Num, mul_div_cancel_left₀ _ hq_ne, Initial.upperFace, Initial.faceUpper₂, face, initialOfCoords]
      · simp [up2Num, mul_div_cancel_left₀ _ hq_ne, Initial.upperFace, Initial.faceUpper₂, face, initialOfCoords]
      · simp [up2Num, mul_div_cancel_left₀ _ hq_ne, Initial.upperFace, Initial.faceUpper₂, face, initialOfCoords]
      · change eval z (-lowB R 0 * (lowA R 1 * lowA R 2 * lowA R 3)) / eval z (lowDen R) = _
        simp only [lowDen, map_mul, map_neg]
        rw [show -(eval z (lowB R 0)) * (eval z (lowA R 1) * eval z (lowA R 2) * eval z (lowA R 3)) /
            (eval z (lowA R 0) * eval z (lowA R 1) * eval z (lowA R 2) * eval z (lowA R 3)) =
            -eval z (lowB R 0) / eval z (lowA R 0) by field_simp [h0, h1, h2, h3]]
        rw [hsol 0]; rfl
      · change eval z (-lowB R 1 * (lowA R 0 * lowA R 2 * lowA R 3)) / eval z (lowDen R) = _
        simp only [lowDen, map_mul, map_neg]
        rw [show -(eval z (lowB R 1)) * (eval z (lowA R 0) * eval z (lowA R 2) * eval z (lowA R 3)) /
            (eval z (lowA R 0) * eval z (lowA R 1) * eval z (lowA R 2) * eval z (lowA R 3)) =
            -eval z (lowB R 1) / eval z (lowA R 1) by field_simp [h0, h1, h2, h3]]
        rw [hsol 1]; rfl
      · change eval z (-lowB R 3 * (lowA R 0 * lowA R 1 * lowA R 2)) / eval z (lowDen R) = _
        simp only [lowDen, map_mul, map_neg]
        rw [show -(eval z (lowB R 3)) * (eval z (lowA R 0) * eval z (lowA R 1) * eval z (lowA R 2)) /
            (eval z (lowA R 0) * eval z (lowA R 1) * eval z (lowA R 2) * eval z (lowA R 3)) =
            -eval z (lowB R 3) / eval z (lowA R 3) by field_simp [h0, h1, h2, h3]]
        rw [hsol 3]; rfl
    have hup3_vec : (fun i : Fin 7 => eval z (up3Num R i) / eval z (lowDen R)) =
        (fun i : Fin 7 => (initialOfCoords z).upperFace (evalP R) 2 i.castSucc) := by
      funext i
      have h0 := hA_ne 0; have h1 := hA_ne 1; have h2 := hA_ne 2; have h3 := hA_ne 3
      fin_cases i
      · simp [up3Num, mul_div_cancel_left₀ _ hq_ne, Initial.upperFace, Initial.faceUpper₃, face, initialOfCoords]
      · simp [up3Num, mul_div_cancel_left₀ _ hq_ne, Initial.upperFace, Initial.faceUpper₃, face, initialOfCoords]
      · simp [up3Num, mul_div_cancel_left₀ _ hq_ne, Initial.upperFace, Initial.faceUpper₃, face, initialOfCoords]
      · simp [up3Num, mul_div_cancel_left₀ _ hq_ne, Initial.upperFace, Initial.faceUpper₃, face, initialOfCoords]
      · change eval z (-lowB R 0 * (lowA R 1 * lowA R 2 * lowA R 3)) / eval z (lowDen R) = _
        simp only [lowDen, map_mul, map_neg]
        rw [show -(eval z (lowB R 0)) * (eval z (lowA R 1) * eval z (lowA R 2) * eval z (lowA R 3)) /
            (eval z (lowA R 0) * eval z (lowA R 1) * eval z (lowA R 2) * eval z (lowA R 3)) =
            -eval z (lowB R 0) / eval z (lowA R 0) by field_simp [h0, h1, h2, h3]]
        rw [hsol 0]; rfl
      · change eval z (-lowB R 2 * (lowA R 0 * lowA R 1 * lowA R 3)) / eval z (lowDen R) = _
        simp only [lowDen, map_mul, map_neg]
        rw [show -(eval z (lowB R 2)) * (eval z (lowA R 0) * eval z (lowA R 1) * eval z (lowA R 3)) /
            (eval z (lowA R 0) * eval z (lowA R 1) * eval z (lowA R 2) * eval z (lowA R 3)) =
            -eval z (lowB R 2) / eval z (lowA R 2) by field_simp [h0, h1, h2, h3]]
        rw [hsol 2]; rfl
      · change eval z (-lowB R 3 * (lowA R 0 * lowA R 1 * lowA R 2)) / eval z (lowDen R) = _
        simp only [lowDen, map_mul, map_neg]
        rw [show -(eval z (lowB R 3)) * (eval z (lowA R 0) * eval z (lowA R 1) * eval z (lowA R 2)) /
            (eval z (lowA R 0) * eval z (lowA R 1) * eval z (lowA R 2) * eval z (lowA R 3)) =
            -eval z (lowB R 3) / eval z (lowA R 3) by field_simp [h0, h1, h2, h3]]
        rw [hsol 3]; rfl
    have hup_AB : ∀ k : Fin 4,
        eval (fun i : Fin 7 => (initialOfCoords z).upperFace (evalP R) k i.castSucc) (pivot7Free R) =
          slope (evalP R) ((initialOfCoords z).upperFace (evalP R) k) ∧
        eval (fun i : Fin 7 => (initialOfCoords z).upperFace (evalP R) k i.castSucc) (const7Free R) =
          evalP R (update ((initialOfCoords z).upperFace (evalP R) k) 7 0) := fun k => by
      let uf : Fin 7 → K := fun i => (initialOfCoords z).upperFace (evalP R) k i.castSucc
      have hsnoc : ∀ t : K, update ((initialOfCoords z).upperFace (evalP R) k) 7 t =
          Fin.snoc uf t := fun t => by
        ext j; fin_cases j <;> simp [Fin.snoc, uf]
      have hev : ∀ t : K, evalP R (update ((initialOfCoords z).upperFace (evalP R) k) 7 t) =
          t * eval uf (pivot7Free R) + eval uf (const7Free R) := fun t => by
        rw [evalP, hsnoc t]
        conv_lhs => rw [eq_X7_mul_pivot7Free_add_const7Free hR]
        have hcomp : Fin.snoc uf t ∘ Fin.castSucc = uf := by funext i; exact Fin.snoc_castSucc _ _ _
        have h7 : (Fin.snoc uf t : Fin 8 → K) 7 = t := by simp [Fin.snoc]
        rw [map_add, map_mul, eval_X, eval_rename, eval_rename, hcomp, h7]
      exact ⟨by rw [slope, hev 1, hev 0]; ring, by rw [hev 0]; ring⟩
    have hcr := congrArg (MvPolynomial.eval z) (O2ConjSInfra.crossPoly_eq_zero_of_genericAgree hR hGA 1 2)
    rw [crossPoly, map_sub, map_mul, map_mul, map_zero, sub_eq_zero,
      eval_upperB (multiAffine_evalP hR) z 1 (fun j => hreg _),
      eval_upperA (multiAffine_evalP hR) z 1 (fun j => hreg _),
      eval_upperB (multiAffine_evalP hR) z 2 (fun j => hreg _),
      eval_upperA (multiAffine_evalP hR) z 2 (fun j => hreg _)] at hcr
    have hd1 : (∏ j, slope (evalP R) ((initialOfCoords z).lowerFace (upperLow 1 j))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => hreg _
    have hd2 : (∏ j, slope (evalP R) ((initialOfCoords z).lowerFace (upperLow 2 j))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => hreg _
    have hcr' : evalP R (update ((initialOfCoords z).upperFace (evalP R) 1) 7 0) *
        slope (evalP R) ((initialOfCoords z).upperFace (evalP R) 2) =
        slope (evalP R) ((initialOfCoords z).upperFace (evalP R) 1) *
        evalP R (update ((initialOfCoords z).upperFace (evalP R) 2) 7 0) := by
      have hmul : (∏ j, slope (evalP R) ((initialOfCoords z).lowerFace (upperLow 1 j))) *
          (∏ j, slope (evalP R) ((initialOfCoords z).lowerFace (upperLow 2 j))) *
          (evalP R (update ((initialOfCoords z).upperFace (evalP R) 1) 7 0) *
            slope (evalP R) ((initialOfCoords z).upperFace (evalP R) 2) -
            slope (evalP R) ((initialOfCoords z).upperFace (evalP R) 1) *
            evalP R (update ((initialOfCoords z).upperFace (evalP R) 2) 7 0)) = 0 := by
        linear_combination hcr
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hd1 hd2))
    have hev_diff : evZ (lhs - rhs) = 0 := by
      simp only [lhs, rhs, map_sub, map_mul, hev_rat, hup2_vec, hup3_vec,
        (hup_AB 1).1, (hup_AB 1).2, (hup_AB 2).1, (hup_AB 2).2]
      exact sub_eq_zero.mpr hcr'
    have hsurj_z := congrArg evZ hsurj
    rw [map_mul, hev_diff, zero_mul, hevZ_alg] at hsurj_z
    exact hsurj_z.symm
  rw [hp0, map_zero] at hsurj
  have hunit : IsUnit (algebraMap (MvPolynomial (Fin 11) K) L (h ^ n)) :=
    IsLocalization.map_units L (⟨h ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers h)
  exact sub_eq_zero.mp (hunit.mul_left_eq_zero.mp hsurj)

/-- Abstract triangular algebraic independence for the 7 upper-face-3 rational functions
`![X 3, X 5, X 6, X 7, P, κ X 1 + c, κ X 2 + c]` in `RatFn (Fin 8) K`. -/
private theorem algebraicIndependent_up3_fam8 [CharZero K] {κ c : K} (hκ : κ ≠ 0)
    (P : RatFn (Fin 8) K) (hP_dep : ratDeriv (0 : Fin 8) P ≠ 0) :
    AlgebraicIndependent K
      (![algebraMap (MvPolynomial (Fin 8) K) (RatFn (Fin 8) K) (X 3),
         algebraMap (MvPolynomial (Fin 8) K) (RatFn (Fin 8) K) (X 5),
         algebraMap (MvPolynomial (Fin 8) K) (RatFn (Fin 8) K) (X 6),
         algebraMap (MvPolynomial (Fin 8) K) (RatFn (Fin 8) K) (X 7),
         P,
         algebraMap K (RatFn (Fin 8) K) κ *
           algebraMap (MvPolynomial (Fin 8) K) (RatFn (Fin 8) K) (X 1) +
           algebraMap K (RatFn (Fin 8) K) c,
         algebraMap K (RatFn (Fin 8) K) κ *
           algebraMap (MvPolynomial (Fin 8) K) (RatFn (Fin 8) K) (X 2) +
           algebraMap K (RatFn (Fin 8) K) c] : Fin 7 → RatFn (Fin 8) K) := by
  let T := RatFn (Fin 8) K
  have hCharT : CharZero T := charZero_of_injective_algebraMap (algebraMap K T).injective
  have hrd_X : ∀ a b : Fin 8,
      ratDeriv a (algebraMap (MvPolynomial (Fin 8) K) T (X b)) = if a = b then 1 else 0 := by
    intro a b
    rw [ratDeriv_algebraMap, pderiv_X]
    by_cases h : a = b
    · subst h; simp
    · simp [h]
  have hrd_aff : ∀ a b : Fin 8,
      ratDeriv a (algebraMap K T κ * algebraMap (MvPolynomial (Fin 8) K) T (X b) +
        algebraMap K T c) = if a = b then algebraMap K T κ else 0 := by
    intro a b
    rw [map_add, Derivation.leibniz, Derivation.map_algebraMap, Derivation.map_algebraMap, hrd_X]
    split_ifs <;> simp
  have hrd_X_ne : ∀ {a b : Fin 8}, a ≠ b →
      ratDeriv a (algebraMap (MvPolynomial (Fin 8) K) T (X b)) = 0 := fun h => by rw [hrd_X]; simp [h]
  have hrd_aff_ne : ∀ {a b : Fin 8}, a ≠ b →
      ratDeriv a (algebraMap K T κ * algebraMap (MvPolynomial (Fin 8) K) T (X b) +
        algebraMap K T c) = 0 := fun h => by rw [hrd_aff]; simp [h]
  have hκT : algebraMap K T κ ≠ 0 := (map_ne_zero_iff _ (algebraMap K T).injective).mpr hκ
  let ψ : Fin 7 → T :=
    ![P, algebraMap (MvPolynomial (Fin 8) K) T (X 5), algebraMap (MvPolynomial (Fin 8) K) T (X 6),
      algebraMap (MvPolynomial (Fin 8) K) T (X 7), algebraMap (MvPolynomial (Fin 8) K) T (X 3),
      algebraMap K T κ * algebraMap (MvPolynomial (Fin 8) K) T (X 1) + algebraMap K T c,
      algebraMap K T κ * algebraMap (MvPolynomial (Fin 8) K) T (X 2) + algebraMap K T c]
  have hind_ψ : AlgebraicIndependent K ψ := by
    let priv : Fin 7 → Fin 8 := ![0, 5, 6, 7, 3, 1, 2]
    refine algebraicIndependent_of_triangular ψ (fun k => ratDeriv (priv k)) ?_ ?_
    · intro k
      fin_cases k
      · exact hP_dep
      · change ratDeriv 5 (algebraMap (MvPolynomial (Fin 8) K) T (X 5)) ≠ 0; rw [hrd_X]; simp
      · change ratDeriv 6 (algebraMap (MvPolynomial (Fin 8) K) T (X 6)) ≠ 0; rw [hrd_X]; simp
      · change ratDeriv 7 (algebraMap (MvPolynomial (Fin 8) K) T (X 7)) ≠ 0; rw [hrd_X]; simp
      · change ratDeriv 3 (algebraMap (MvPolynomial (Fin 8) K) T (X 3)) ≠ 0; rw [hrd_X]; simp
      · change ratDeriv 1 (algebraMap K T κ * algebraMap (MvPolynomial (Fin 8) K) T (X 1) +
          algebraMap K T c) ≠ 0; rw [hrd_aff]; simpa using hκT
      · change ratDeriv 2 (algebraMap K T κ * algebraMap (MvPolynomial (Fin 8) K) T (X 2) +
          algebraMap K T c) ≠ 0; rw [hrd_aff]; simpa using hκT
    · intro k i hki
      fin_cases i
      · exfalso; revert hki; fin_cases k <;> decide
      · change ratDeriv (priv k) (algebraMap (MvPolynomial (Fin 8) K) T (X 5)) = 0
        exact hrd_X_ne (by revert hki; fin_cases k <;> decide)
      · change ratDeriv (priv k) (algebraMap (MvPolynomial (Fin 8) K) T (X 6)) = 0
        exact hrd_X_ne (by revert hki; fin_cases k <;> decide)
      · change ratDeriv (priv k) (algebraMap (MvPolynomial (Fin 8) K) T (X 7)) = 0
        exact hrd_X_ne (by revert hki; fin_cases k <;> decide)
      · change ratDeriv (priv k) (algebraMap (MvPolynomial (Fin 8) K) T (X 3)) = 0
        exact hrd_X_ne (by revert hki; fin_cases k <;> decide)
      · change ratDeriv (priv k) (algebraMap K T κ * algebraMap (MvPolynomial (Fin 8) K) T (X 1) +
          algebraMap K T c) = 0
        exact hrd_aff_ne (by revert hki; fin_cases k <;> decide)
      · change ratDeriv (priv k) (algebraMap K T κ * algebraMap (MvPolynomial (Fin 8) K) T (X 2) +
          algebraMap K T c) = 0
        exact hrd_aff_ne (by revert hki; fin_cases k <;> decide)
  have hcomp :
      ![algebraMap (MvPolynomial (Fin 8) K) T (X 3), algebraMap (MvPolynomial (Fin 8) K) T (X 5),
        algebraMap (MvPolynomial (Fin 8) K) T (X 6), algebraMap (MvPolynomial (Fin 8) K) T (X 7),
        P, algebraMap K T κ * algebraMap (MvPolynomial (Fin 8) K) T (X 1) + algebraMap K T c,
        algebraMap K T κ * algebraMap (MvPolynomial (Fin 8) K) T (X 2) + algebraMap K T c] =
      ψ ∘ Equiv.swap 0 4 := by
    funext i; fin_cases i <;> rfl
  change AlgebraicIndependent K
    ![algebraMap (MvPolynomial (Fin 8) K) T (X 3), algebraMap (MvPolynomial (Fin 8) K) T (X 5),
      algebraMap (MvPolynomial (Fin 8) K) T (X 6), algebraMap (MvPolynomial (Fin 8) K) T (X 7),
      P, algebraMap K T κ * algebraMap (MvPolynomial (Fin 8) K) T (X 1) + algebraMap K T c,
      algebraMap K T κ * algebraMap (MvPolynomial (Fin 8) K) T (X 2) + algebraMap K T c]
  rw [hcomp]
  exact hind_ψ.comp (Equiv.swap 0 4) (Equiv.swap 0 4).injective

/-- Reusable contradiction on the exact 8-parameter singular family `fam8Hom`:
for any `d1Rule M N01 N10 κ c` (`κ ≠ 0`) satisfying `GoodRule`, if either `up₁` (with `up1Vars`)
or `up₂` (with `up2Vars`) has nonvanishing `lowDen * ratJacobianDet` on `fam8Hom`, then `False`. -/
theorem false_of_fam8_up1_or_up2_submersive [CharZero K]
    {M : Fin 3 → Fin 3 → K} {N01 N10 κ c : K} (hκ : κ ≠ 0)
    (hGood : GoodRule (d1Rule M N01 N10 κ c))
    (hsub : fam8Hom (lowDen (d1Rule M N01 N10 κ c) *
        ratJacobianDet (up1Num (d1Rule M N01 N10 κ c)) (lowDen (d1Rule M N01 N10 κ c)) up1Vars) ≠ 0 ∨
      fam8Hom (lowDen (d1Rule M N01 N10 κ c) *
        ratJacobianDet (up2Num (d1Rule M N01 N10 κ c)) (lowDen (d1Rule M N01 N10 κ c)) up2Vars) ≠ 0) :
    False := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  set R := d1Rule M N01 N10 κ c
  obtain ⟨hR, hIrr, hvars, hGA⟩ := hGood
  have h7 : (7 : Fin 8) ∈ R.vars := hvars ▸ mem_univ 7
  -- Unified worker for a chosen upper cube `(U, e)` with cross identity and zero upper pivot on `fam8Hom`
  have hwork : ∀ (U : Fin 7 → MvPolynomial (Fin 11) K) (e : Fin 7 → Fin 11) (_he : Injective e)
      (hfam8_h_ne : fam8Hom (lowDen R * ratJacobianDet U (lowDen R) e) ≠ 0)
      (_hcross :
        let h := lowDen R * ratJacobianDet U (lowDen R) e
        let hdvd_q : lowDen R ∣ h := dvd_mul_right _ _
        ratLocMapHom U hdvd_q (const7Free R) * ratLocMapHom (up3Num R) hdvd_q (pivot7Free R) =
          ratLocMapHom U hdvd_q (pivot7Free R) * ratLocMapHom (up3Num R) hdvd_q (const7Free R))
      (_hzero_fam8 :
        aeval (fun i => ratio (fam8Hom (U i)) (fam8Hom (lowDen R))) (pivot7Free R) = 0),
      False := by
    intro U e he hfam8_h_ne hcross hzero_fam8
    set h : MvPolynomial (Fin 11) K := lowDen R * ratJacobianDet U (lowDen R) e
    have hdvd_q : lowDen R ∣ h := dvd_mul_right _ _
    set T := RatFn (Fin 8) K
    let fam8T : MvPolynomial (Fin 11) K →+* T :=
      (algebraMap (MvPolynomial (Fin 8) K) T).comp fam8Hom.toRingHom
    have hunit_h : IsUnit (fam8T h) :=
      isUnit_iff_ne_zero.mpr
        (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hfam8_h_ne))
    let π : Localization.Away h →+* T := IsLocalization.Away.lift h hunit_h
    have hπ_alg : ∀ f : MvPolynomial (Fin 11) K,
        π (algebraMap _ (Localization.Away h) f) = algebraMap _ T (fam8Hom f) := fun f =>
      IsLocalization.Away.lift_eq h hunit_h f
    have hfam8_q_ne : fam8Hom (lowDen R) ≠ 0 := fun h0 => hfam8_h_ne (by simp [h, map_mul, h0])
    have hfam8_A_ne : ∀ ℓ : Fin 4, fam8Hom (lowA R ℓ) ≠ 0 := by
      intro ℓ; simp only [lowDen, map_mul] at hfam8_q_ne
      fin_cases ℓ
      · exact left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hfam8_q_ne))
      · exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hfam8_q_ne))
      · exact right_ne_zero_of_mul (left_ne_zero_of_mul hfam8_q_ne)
      · exact right_ne_zero_of_mul hfam8_q_ne
    have hAT : ∀ ℓ : Fin 4, algebraMap (MvPolynomial (Fin 8) K) T (fam8Hom (lowA R ℓ)) ≠ 0 := fun ℓ =>
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero (hfam8_A_ne ℓ))
    have hqT : algebraMap (MvPolynomial (Fin 8) K) T (fam8Hom (lowDen R)) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hfam8_q_ne)
    have hπ_rat_X : ∀ (N : Fin 7 → MvPolynomial (Fin 11) K) (i : Fin 7),
        π (ratLocMapHom N hdvd_q (X i)) = ratio (fam8Hom (N i)) (fam8Hom (lowDen R)) := fun N i => by
      have hmul := congrArg π (ratLocHom_X_mul_q N hdvd_q (Localization.Away h) i)
      rw [map_mul, hπ_alg, hπ_alg] at hmul
      rw [ratio, eq_div_iff hqT]; exact hmul
    have hπ_rat_eq : ∀ (N : Fin 7 → MvPolynomial (Fin 11) K),
        π.comp (ratLocMapHom N hdvd_q) =
          (aeval (fun i => ratio (fam8Hom (N i)) (fam8Hom (lowDen R))) :
            MvPolynomial (Fin 7) K →ₐ[K] T).toRingHom := fun N => by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
        rw [ratLocMapHom, ratLocHom_C, hπ_alg, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
          ← IsScalarTower.algebraMap_apply]
      · intro i
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
        exact hπ_rat_X N i
    have hzero : π (ratLocMapHom U hdvd_q (pivot7Free R)) = 0 := by
      change (π.comp (ratLocMapHom U hdvd_q)) (pivot7Free R) = 0
      rw [hπ_rat_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact hzero_fam8
    -- Dominance of `up₃` on `fam8Hom`
    have hroot_134 : (C κ * X 1 + C c : MvPolynomial (Fin 8) K) * fam8Hom (lowA R 2) +
        fam8Hom (lowB R 2) = 0 := by
      have h1 := lower134_root (A := MvPolynomial (Fin 8) K) M N01 N10 κ c hκ
        (X 0) (X 1) (X 3) (X 5) (X 7)
      have hsnoc : Fin.snoc (![X 0, X 1, X 3, X 3, X 5, X 5, X 7] : Fin 7 → MvPolynomial (Fin 8) K)
          (C κ * X 1 + C c) =
          ![X 0, X 1, X 3, X 3, X 5, X 5, X 7, algebraMap K (MvPolynomial (Fin 8) K) κ * X 1 +
            algebraMap K (MvPolynomial (Fin 8) K) c] := by
        funext i; fin_cases i <;> simp [MvPolynomial.algebraMap_eq]
      rw [← hsnoc] at h1; change aeval _ R = 0 at h1
      conv_lhs at h1 => rw [eq_X7_mul_pivot7Free_add_const7Free hR]
      have hcomp : Fin.snoc (![X 0, X 1, X 3, X 3, X 5, X 5, X 7] : Fin 7 → MvPolynomial (Fin 8) K)
          (C κ * X 1 + C c) ∘ Fin.castSucc = ![X 0, X 1, X 3, X 3, X 5, X 5, X 7] := by
        funext i; exact Fin.snoc_castSucc _ _ _
      have h7' : (Fin.snoc (![X 0, X 1, X 3, X 3, X 5, X 5, X 7] : Fin 7 → MvPolynomial (Fin 8) K)
          (C κ * X 1 + C c) : Fin 8 → MvPolynomial (Fin 8) K) 7 = C κ * X 1 + C c := by simp [Fin.snoc]
      rw [map_add, map_mul, aeval_X, aeval_rename, aeval_rename, hcomp, h7'] at h1
      have hface2 : fam8Hom.comp (rename (lowerFaceMap 2)) =
          aeval (![X 0, X 1, X 3, X 3, X 5, X 5, X 7] : Fin 7 → MvPolynomial (Fin 8) K) := by
        apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [fam8Hom, lowerFaceMap]
      rw [lowA, lowB, ← AlgHom.comp_apply, ← AlgHom.comp_apply, hface2]; exact h1
    have hroot_234 : (C κ * X 2 + C c : MvPolynomial (Fin 8) K) * fam8Hom (lowA R 3) +
        fam8Hom (lowB R 3) = 0 := by
      have h1 := lower134_root (A := MvPolynomial (Fin 8) K) M N01 N10 κ c hκ
        (X 0) (X 2) (X 3) (X 6) (X 7)
      have hsnoc : Fin.snoc (![X 0, X 2, X 3, X 3, X 6, X 6, X 7] : Fin 7 → MvPolynomial (Fin 8) K)
          (C κ * X 2 + C c) =
          ![X 0, X 2, X 3, X 3, X 6, X 6, X 7, algebraMap K (MvPolynomial (Fin 8) K) κ * X 2 +
            algebraMap K (MvPolynomial (Fin 8) K) c] := by
        funext i; fin_cases i <;> simp [MvPolynomial.algebraMap_eq]
      rw [← hsnoc] at h1; change aeval _ R = 0 at h1
      conv_lhs at h1 => rw [eq_X7_mul_pivot7Free_add_const7Free hR]
      have hcomp : Fin.snoc (![X 0, X 2, X 3, X 3, X 6, X 6, X 7] : Fin 7 → MvPolynomial (Fin 8) K)
          (C κ * X 2 + C c) ∘ Fin.castSucc = ![X 0, X 2, X 3, X 3, X 6, X 6, X 7] := by
        funext i; exact Fin.snoc_castSucc _ _ _
      have h7' : (Fin.snoc (![X 0, X 2, X 3, X 3, X 6, X 6, X 7] : Fin 7 → MvPolynomial (Fin 8) K)
          (C κ * X 2 + C c) : Fin 8 → MvPolynomial (Fin 8) K) 7 = C κ * X 2 + C c := by simp [Fin.snoc]
      rw [map_add, map_mul, aeval_X, aeval_rename, aeval_rename, hcomp, h7'] at h1
      have hface3 : fam8Hom.comp (rename (lowerFaceMap 3)) =
          aeval (![X 0, X 2, X 3, X 3, X 6, X 6, X 7] : Fin 7 → MvPolynomial (Fin 8) K) := by
        apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [fam8Hom, lowerFaceMap]
      rw [lowA, lowB, ← AlgHom.comp_apply, ← AlgHom.comp_apply, hface3]; exact h1
    let P : T := ratio (-fam8Hom (lowB R 0)) (fam8Hom (lowA R 0))
    have hy2 : ratio (-fam8Hom (lowB R 2)) (fam8Hom (lowA R 2)) =
        algebraMap K T κ * algebraMap (MvPolynomial (Fin 8) K) T (X 1) + algebraMap K T c := by
      rw [ratio, div_eq_iff (hAT 2)]
      have h1 := congrArg (algebraMap (MvPolynomial (Fin 8) K) T) hroot_134
      simp only [map_add, map_mul, map_zero, ← MvPolynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply] at h1
      rw [map_neg]; linear_combination -h1
    have hy3 : ratio (-fam8Hom (lowB R 3)) (fam8Hom (lowA R 3)) =
        algebraMap K T κ * algebraMap (MvPolynomial (Fin 8) K) T (X 2) + algebraMap K T c := by
      rw [ratio, div_eq_iff (hAT 3)]
      have h1 := congrArg (algebraMap (MvPolynomial (Fin 8) K) T) hroot_234
      simp only [map_add, map_mul, map_zero, ← MvPolynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply] at h1
      rw [map_neg]; linear_combination -h1
    have hratio_var : ∀ v : Fin 11,
        ratio (fam8Hom (lowDen R * X v)) (fam8Hom (lowDen R)) =
          algebraMap (MvPolynomial (Fin 8) K) T (fam8Hom (X v)) := fun v => by
      rw [map_mul, ratio, map_mul, mul_div_cancel_left₀ _ hqT]
    have hcancel : ∀ (B A C : MvPolynomial (Fin 11) K),
        algebraMap (MvPolynomial (Fin 8) K) T (fam8Hom C) ≠ 0 →
        ratio (fam8Hom (-B * C)) (fam8Hom (A * C)) = ratio (-fam8Hom B) (fam8Hom A) := fun B A C hC => by
      simp only [ratio, map_mul, map_neg]; exact mul_div_mul_right _ _ hC
    have hdominant : Function.Injective (π.comp (ratLocMapHom (up3Num R) hdvd_q)) := by
      rw [hπ_rat_eq]
      have hfun : (fun i : Fin 7 => ratio (fam8Hom (up3Num R i)) (fam8Hom (lowDen R))) =
          ![algebraMap (MvPolynomial (Fin 8) K) T (X 3), algebraMap (MvPolynomial (Fin 8) K) T (X 5),
            algebraMap (MvPolynomial (Fin 8) K) T (X 6), algebraMap (MvPolynomial (Fin 8) K) T (X 7),
            P, algebraMap K T κ * algebraMap (MvPolynomial (Fin 8) K) T (X 1) + algebraMap K T c,
            algebraMap K T κ * algebraMap (MvPolynomial (Fin 8) K) T (X 2) + algebraMap K T c] := by
        have h0 := hAT 0; have h1 := hAT 1; have h2 := hAT 2; have h3 := hAT 3
        funext i; fin_cases i
        · change ratio (fam8Hom (lowDen R * X 3)) (fam8Hom (lowDen R)) = _; rw [hratio_var]; simp [fam8Hom]
        · change ratio (fam8Hom (lowDen R * X 6)) (fam8Hom (lowDen R)) = _; rw [hratio_var]; simp [fam8Hom]
        · change ratio (fam8Hom (lowDen R * X 8)) (fam8Hom (lowDen R)) = _; rw [hratio_var]; simp [fam8Hom]
        · change ratio (fam8Hom (lowDen R * X 10)) (fam8Hom (lowDen R)) = _; rw [hratio_var]; simp [fam8Hom]
        · change ratio (fam8Hom (-lowB R 0 * (lowA R 1 * lowA R 2 * lowA R 3))) (fam8Hom (lowDen R)) = P
          rw [show lowDen R = lowA R 0 * (lowA R 1 * lowA R 2 * lowA R 3) by unfold lowDen; ring]
          exact hcancel _ _ _ (by simp only [map_mul]; exact mul_ne_zero (mul_ne_zero h1 h2) h3)
        · change ratio (fam8Hom (-lowB R 2 * (lowA R 0 * lowA R 1 * lowA R 3))) (fam8Hom (lowDen R)) = _
          rw [← hy2, show lowDen R = lowA R 2 * (lowA R 0 * lowA R 1 * lowA R 3) by unfold lowDen; ring]
          exact hcancel _ _ _ (by simp only [map_mul]; exact mul_ne_zero (mul_ne_zero h0 h1) h3)
        · change ratio (fam8Hom (-lowB R 3 * (lowA R 0 * lowA R 1 * lowA R 2))) (fam8Hom (lowDen R)) = _
          rw [← hy3, show lowDen R = lowA R 3 * (lowA R 0 * lowA R 1 * lowA R 2) by unfold lowDen; ring]
          exact hcancel _ _ _ (by simp only [map_mul]; exact mul_ne_zero (mul_ne_zero h0 h1) h2)
      rw [hfun]
      have hP_dep : ratDeriv (0 : Fin 8) P ≠ 0 := by
        rw [Ne, ratDeriv_ratio_eq_zero_iff 0 (-fam8Hom (lowB R 0)) (hfam8_A_ne 0)]
        have hface0 : (fam8Hom (K := K)).comp (rename (R := K) (lowerFaceMap 0)) =
            rename (R := K) (Fin.castSucc : Fin 7 → Fin 8) := by
          apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [fam8Hom, lowerFaceMap]
        have hA0_eq : fam8Hom (lowA R 0) = pderiv 7 R := by
          rw [lowA, ← AlgHom.comp_apply, hface0, rename_castSucc_pivotFree (aff_of_degreeOf_le (hR 7))]; rfl
        have hB0_eq : fam8Hom (lowB R 0) = R - X 7 * pderiv 7 R := by
          rw [lowB, ← AlgHom.comp_apply, hface0, rename_castSucc_constFree]
          have h1 := (aff_of_degreeOf_le (hR 7)).eq.1
          change zs 7 R = R - X 7 * pderiv 7 R
          linear_combination -h1
        rw [hA0_eq, hB0_eq, map_neg]
        intro hdep
        apply solvedDep_of_irreducible hR hIrr hvars (s := 0) (by decide)
        linear_combination hdep
      exact algebraicIndependent_iff_injective_aeval.mp (algebraicIndependent_up3_fam8 hκ P hP_dep)
    exact false_of_rational_pivot_specialization hR hIrr h7 U (lowDen R) e he (dvd_refl h)
      (ratLocMapHom (up3Num R) hdvd_q) π hcross hzero hdominant
  -- Common `fam8Hom` lower-face identities for showing `pivot7Free R = 0` on `up₁` or `up₂`
  have hfam8_face01 : fam8Hom (lowA R 1) = fam8Hom (lowA R 0) ∧
      fam8Hom (lowB R 1) = fam8Hom (lowB R 0) := by
    have hcomp : (fam8Hom (K := K)).comp (rename (R := K) (lowerFaceMap 1)) =
        (fam8Hom (K := K)).comp (rename (R := K) (lowerFaceMap 0)) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [fam8Hom, lowerFaceMap]
    exact ⟨AlgHom.congr_fun hcomp (pivot7Free R), AlgHom.congr_fun hcomp (const7Free R)⟩
  set T := RatFn (Fin 8) K
  rcases hsub with hsub1 | hsub2
  · -- Branch 1: `up₁` is submersive on `fam8Hom`
    have hh_ne : lowDen R * ratJacobianDet (up1Num R) (lowDen R) up1Vars ≠ 0 :=
      fun h0 => hsub1 (by rw [h0, map_zero])
    have hfam8_q_ne : fam8Hom (lowDen R) ≠ 0 := fun h0 => hsub1 (by simp [map_mul, h0])
    have hfam8_A_ne : ∀ ℓ : Fin 4, fam8Hom (lowA R ℓ) ≠ 0 := by
      intro ℓ; simp only [lowDen, map_mul] at hfam8_q_ne
      fin_cases ℓ
      · exact left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hfam8_q_ne))
      · exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hfam8_q_ne))
      · exact right_ne_zero_of_mul (left_ne_zero_of_mul hfam8_q_ne)
      · exact right_ne_zero_of_mul hfam8_q_ne
    have hAT : ∀ ℓ : Fin 4, algebraMap (MvPolynomial (Fin 8) K) T (fam8Hom (lowA R ℓ)) ≠ 0 := fun ℓ =>
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero (hfam8_A_ne ℓ))
    have hqT : algebraMap (MvPolynomial (Fin 8) K) T (fam8Hom (lowDen R)) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hfam8_q_ne)
    have hroot_134 : (C κ * X 1 + C c : MvPolynomial (Fin 8) K) * fam8Hom (lowA R 2) +
        fam8Hom (lowB R 2) = 0 := by
      have h1 := lower134_root (A := MvPolynomial (Fin 8) K) M N01 N10 κ c hκ (X 0) (X 1) (X 3) (X 5) (X 7)
      have hsnoc : Fin.snoc (![X 0, X 1, X 3, X 3, X 5, X 5, X 7] : Fin 7 → MvPolynomial (Fin 8) K)
          (C κ * X 1 + C c) =
          ![X 0, X 1, X 3, X 3, X 5, X 5, X 7, algebraMap K (MvPolynomial (Fin 8) K) κ * X 1 +
            algebraMap K (MvPolynomial (Fin 8) K) c] := by
        funext i; fin_cases i <;> simp [MvPolynomial.algebraMap_eq]
      rw [← hsnoc] at h1; change aeval _ R = 0 at h1
      conv_lhs at h1 => rw [eq_X7_mul_pivot7Free_add_const7Free hR]
      have hcomp : Fin.snoc (![X 0, X 1, X 3, X 3, X 5, X 5, X 7] : Fin 7 → MvPolynomial (Fin 8) K)
          (C κ * X 1 + C c) ∘ Fin.castSucc = ![X 0, X 1, X 3, X 3, X 5, X 5, X 7] := by
        funext i; exact Fin.snoc_castSucc _ _ _
      have h7' : (Fin.snoc (![X 0, X 1, X 3, X 3, X 5, X 5, X 7] : Fin 7 → MvPolynomial (Fin 8) K)
          (C κ * X 1 + C c) : Fin 8 → MvPolynomial (Fin 8) K) 7 = C κ * X 1 + C c := by simp [Fin.snoc]
      rw [map_add, map_mul, aeval_X, aeval_rename, aeval_rename, hcomp, h7'] at h1
      have hface2 : fam8Hom.comp (rename (lowerFaceMap 2)) =
          aeval (![X 0, X 1, X 3, X 3, X 5, X 5, X 7] : Fin 7 → MvPolynomial (Fin 8) K) := by
        apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [fam8Hom, lowerFaceMap]
      rw [lowA, lowB, ← AlgHom.comp_apply, ← AlgHom.comp_apply, hface2]; exact h1
    have hy2 : ratio (-fam8Hom (lowB R 2)) (fam8Hom (lowA R 2)) =
        algebraMap K T κ * algebraMap (MvPolynomial (Fin 8) K) T (X 1) + algebraMap K T c := by
      rw [ratio, div_eq_iff (hAT 2)]
      have h1 := congrArg (algebraMap (MvPolynomial (Fin 8) K) T) hroot_134
      simp only [map_add, map_mul, map_zero, ← MvPolynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply] at h1
      rw [map_neg]; linear_combination -h1
    have hratio_var : ∀ v : Fin 11,
        ratio (fam8Hom (lowDen R * X v)) (fam8Hom (lowDen R)) =
          algebraMap (MvPolynomial (Fin 8) K) T (fam8Hom (X v)) := fun v => by
      rw [map_mul, ratio, map_mul, mul_div_cancel_left₀ _ hqT]
    have hcancel : ∀ (B A C : MvPolynomial (Fin 11) K),
        algebraMap (MvPolynomial (Fin 8) K) T (fam8Hom C) ≠ 0 →
        ratio (fam8Hom (-B * C)) (fam8Hom (A * C)) = ratio (-fam8Hom B) (fam8Hom A) := fun B A C hC => by
      simp only [ratio, map_mul, map_neg]; exact mul_div_mul_right _ _ hC
    let P : T := ratio (-fam8Hom (lowB R 0)) (fam8Hom (lowA R 0))
    refine hwork (up1Num R) up1Vars up1Vars_injective hsub1
      (cross_identity_away hR hGA hh_ne (dvd_mul_right _ _)) ?_
    have hfun : (fun i : Fin 7 => ratio (fam8Hom (up1Num R i)) (fam8Hom (lowDen R))) =
        ![algebraMap (MvPolynomial (Fin 8) K) T (X 1), algebraMap (MvPolynomial (Fin 8) K) T (X 4),
          algebraMap (MvPolynomial (Fin 8) K) T (X 5), algebraMap (MvPolynomial (Fin 8) K) T (X 5),
          P, P, algebraMap K T κ * algebraMap (MvPolynomial (Fin 8) K) T (X 1) + algebraMap K T c] := by
      have h0 := hAT 0; have h1 := hAT 1; have h2 := hAT 2; have h3 := hAT 3
      funext i; fin_cases i
      · change ratio (fam8Hom (lowDen R * X 1)) (fam8Hom (lowDen R)) = _; rw [hratio_var]; simp [fam8Hom]
      · change ratio (fam8Hom (lowDen R * X 5)) (fam8Hom (lowDen R)) = _; rw [hratio_var]; simp [fam8Hom]
      · change ratio (fam8Hom (lowDen R * X 6)) (fam8Hom (lowDen R)) = _; rw [hratio_var]; simp [fam8Hom]
      · change ratio (fam8Hom (lowDen R * X 7)) (fam8Hom (lowDen R)) = _; rw [hratio_var]; simp [fam8Hom]
      · change ratio (fam8Hom (-lowB R 0 * (lowA R 1 * lowA R 2 * lowA R 3))) (fam8Hom (lowDen R)) = P
        rw [show lowDen R = lowA R 0 * (lowA R 1 * lowA R 2 * lowA R 3) by unfold lowDen; ring]
        exact hcancel _ _ _ (by simp only [map_mul]; exact mul_ne_zero (mul_ne_zero h1 h2) h3)
      · change ratio (fam8Hom (-lowB R 1 * (lowA R 0 * lowA R 2 * lowA R 3))) (fam8Hom (lowDen R)) = P
        rw [show lowDen R = lowA R 1 * (lowA R 0 * lowA R 2 * lowA R 3) by unfold lowDen; ring,
          hcancel _ _ _ (by simp only [map_mul]; exact mul_ne_zero (mul_ne_zero h0 h2) h3),
          hfam8_face01.1, hfam8_face01.2]
      · change ratio (fam8Hom (-lowB R 2 * (lowA R 0 * lowA R 1 * lowA R 3))) (fam8Hom (lowDen R)) = _
        rw [← hy2, show lowDen R = lowA R 2 * (lowA R 0 * lowA R 1 * lowA R 3) by unfold lowDen; ring]
        exact hcancel _ _ _ (by simp only [map_mul]; exact mul_ne_zero (mul_ne_zero h0 h1) h3)
    rw [hfun]
    exact upper_pivot_zero M N01 N10 κ c (algebraMap (MvPolynomial (Fin 8) K) T (X 1))
      (algebraMap (MvPolynomial (Fin 8) K) T (X 4)) (algebraMap (MvPolynomial (Fin 8) K) T (X 5)) P
  · -- Branch 2: `up₂` is submersive on `fam8Hom`
    have hh_ne : lowDen R * ratJacobianDet (up2Num R) (lowDen R) up2Vars ≠ 0 :=
      fun h0 => hsub2 (by rw [h0, map_zero])
    have hfam8_q_ne : fam8Hom (lowDen R) ≠ 0 := fun h0 => hsub2 (by simp [map_mul, h0])
    have hfam8_A_ne : ∀ ℓ : Fin 4, fam8Hom (lowA R ℓ) ≠ 0 := by
      intro ℓ; simp only [lowDen, map_mul] at hfam8_q_ne
      fin_cases ℓ
      · exact left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hfam8_q_ne))
      · exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hfam8_q_ne))
      · exact right_ne_zero_of_mul (left_ne_zero_of_mul hfam8_q_ne)
      · exact right_ne_zero_of_mul hfam8_q_ne
    have hAT : ∀ ℓ : Fin 4, algebraMap (MvPolynomial (Fin 8) K) T (fam8Hom (lowA R ℓ)) ≠ 0 := fun ℓ =>
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero (hfam8_A_ne ℓ))
    have hqT : algebraMap (MvPolynomial (Fin 8) K) T (fam8Hom (lowDen R)) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hfam8_q_ne)
    have hroot_234 : (C κ * X 2 + C c : MvPolynomial (Fin 8) K) * fam8Hom (lowA R 3) +
        fam8Hom (lowB R 3) = 0 := by
      have h1 := lower134_root (A := MvPolynomial (Fin 8) K) M N01 N10 κ c hκ (X 0) (X 2) (X 3) (X 6) (X 7)
      have hsnoc : Fin.snoc (![X 0, X 2, X 3, X 3, X 6, X 6, X 7] : Fin 7 → MvPolynomial (Fin 8) K)
          (C κ * X 2 + C c) =
          ![X 0, X 2, X 3, X 3, X 6, X 6, X 7, algebraMap K (MvPolynomial (Fin 8) K) κ * X 2 +
            algebraMap K (MvPolynomial (Fin 8) K) c] := by
        funext i; fin_cases i <;> simp [MvPolynomial.algebraMap_eq]
      rw [← hsnoc] at h1; change aeval _ R = 0 at h1
      conv_lhs at h1 => rw [eq_X7_mul_pivot7Free_add_const7Free hR]
      have hcomp : Fin.snoc (![X 0, X 2, X 3, X 3, X 6, X 6, X 7] : Fin 7 → MvPolynomial (Fin 8) K)
          (C κ * X 2 + C c) ∘ Fin.castSucc = ![X 0, X 2, X 3, X 3, X 6, X 6, X 7] := by
        funext i; exact Fin.snoc_castSucc _ _ _
      have h7' : (Fin.snoc (![X 0, X 2, X 3, X 3, X 6, X 6, X 7] : Fin 7 → MvPolynomial (Fin 8) K)
          (C κ * X 2 + C c) : Fin 8 → MvPolynomial (Fin 8) K) 7 = C κ * X 2 + C c := by simp [Fin.snoc]
      rw [map_add, map_mul, aeval_X, aeval_rename, aeval_rename, hcomp, h7'] at h1
      have hface3 : fam8Hom.comp (rename (lowerFaceMap 3)) =
          aeval (![X 0, X 2, X 3, X 3, X 6, X 6, X 7] : Fin 7 → MvPolynomial (Fin 8) K) := by
        apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [fam8Hom, lowerFaceMap]
      rw [lowA, lowB, ← AlgHom.comp_apply, ← AlgHom.comp_apply, hface3]; exact h1
    have hy3 : ratio (-fam8Hom (lowB R 3)) (fam8Hom (lowA R 3)) =
        algebraMap K T κ * algebraMap (MvPolynomial (Fin 8) K) T (X 2) + algebraMap K T c := by
      rw [ratio, div_eq_iff (hAT 3)]
      have h1 := congrArg (algebraMap (MvPolynomial (Fin 8) K) T) hroot_234
      simp only [map_add, map_mul, map_zero, ← MvPolynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply] at h1
      rw [map_neg]; linear_combination -h1
    have hratio_var : ∀ v : Fin 11,
        ratio (fam8Hom (lowDen R * X v)) (fam8Hom (lowDen R)) =
          algebraMap (MvPolynomial (Fin 8) K) T (fam8Hom (X v)) := fun v => by
      rw [map_mul, ratio, map_mul, mul_div_cancel_left₀ _ hqT]
    have hcancel : ∀ (B A C : MvPolynomial (Fin 11) K),
        algebraMap (MvPolynomial (Fin 8) K) T (fam8Hom C) ≠ 0 →
        ratio (fam8Hom (-B * C)) (fam8Hom (A * C)) = ratio (-fam8Hom B) (fam8Hom A) := fun B A C hC => by
      simp only [ratio, map_mul, map_neg]; exact mul_div_mul_right _ _ hC
    let P : T := ratio (-fam8Hom (lowB R 0)) (fam8Hom (lowA R 0))
    refine hwork (up2Num R) up2Vars up2Vars_injective hsub2
      (cross_identity_away_up2 hR hGA hh_ne (dvd_mul_right _ _)) ?_
    have hfun : (fun i : Fin 7 => ratio (fam8Hom (up2Num R i)) (fam8Hom (lowDen R))) =
        ![algebraMap (MvPolynomial (Fin 8) K) T (X 2), algebraMap (MvPolynomial (Fin 8) K) T (X 4),
          algebraMap (MvPolynomial (Fin 8) K) T (X 6), algebraMap (MvPolynomial (Fin 8) K) T (X 6),
          P, P, algebraMap K T κ * algebraMap (MvPolynomial (Fin 8) K) T (X 2) + algebraMap K T c] := by
      have h0 := hAT 0; have h1 := hAT 1; have h2 := hAT 2; have h3 := hAT 3
      funext i; fin_cases i
      · change ratio (fam8Hom (lowDen R * X 2)) (fam8Hom (lowDen R)) = _; rw [hratio_var]; simp [fam8Hom]
      · change ratio (fam8Hom (lowDen R * X 5)) (fam8Hom (lowDen R)) = _; rw [hratio_var]; simp [fam8Hom]
      · change ratio (fam8Hom (lowDen R * X 8)) (fam8Hom (lowDen R)) = _; rw [hratio_var]; simp [fam8Hom]
      · change ratio (fam8Hom (lowDen R * X 9)) (fam8Hom (lowDen R)) = _; rw [hratio_var]; simp [fam8Hom]
      · change ratio (fam8Hom (-lowB R 0 * (lowA R 1 * lowA R 2 * lowA R 3))) (fam8Hom (lowDen R)) = P
        rw [show lowDen R = lowA R 0 * (lowA R 1 * lowA R 2 * lowA R 3) by unfold lowDen; ring]
        exact hcancel _ _ _ (by simp only [map_mul]; exact mul_ne_zero (mul_ne_zero h1 h2) h3)
      · change ratio (fam8Hom (-lowB R 1 * (lowA R 0 * lowA R 2 * lowA R 3))) (fam8Hom (lowDen R)) = P
        rw [show lowDen R = lowA R 1 * (lowA R 0 * lowA R 2 * lowA R 3) by unfold lowDen; ring,
          hcancel _ _ _ (by simp only [map_mul]; exact mul_ne_zero (mul_ne_zero h0 h2) h3),
          hfam8_face01.1, hfam8_face01.2]
      · change ratio (fam8Hom (-lowB R 3 * (lowA R 0 * lowA R 1 * lowA R 2))) (fam8Hom (lowDen R)) = _
        rw [← hy3, show lowDen R = lowA R 3 * (lowA R 0 * lowA R 1 * lowA R 2) by unfold lowDen; ring]
        exact hcancel _ _ _ (by simp only [map_mul]; exact mul_ne_zero (mul_ne_zero h0 h1) h2)
    rw [hfun]
    exact upper_pivot_zero M N01 N10 κ c (algebraMap (MvPolynomial (Fin 8) K) T (X 2))
      (algebraMap (MvPolynomial (Fin 8) K) T (X 4)) (algebraMap (MvPolynomial (Fin 8) K) T (X 6)) P

/-- **Theorem 40.1 (zero coupling, `N₀₁ = N₁₀ = 0`)**: no irreducible, full-support, GA alternating
D1 rule (40.1) with `N₀₁ = N₁₀ = 0`, `κ ≠ 0`, `M ≠ 0` exists over a characteristic-zero field `K`. -/
theorem d1_zero_coupling_false [CharZero K] {M : Fin 3 → Fin 3 → K} {κ c : K}
    (hκ : κ ≠ 0) (hM : M ≠ 0) (hGood : GoodRule (d1Rule M 0 0 κ c)) : False := by
  have hDet : ternDet M ≠ 0 := ternDet_ne_zero hκ hM hGood.2.1 hGood.2.2.1
  obtain ⟨x, a, b, r, q₀, t, s, hxq, hxs, hAQ, hDet_pt, hma, hmb, hmr⟩ :=
    exists_zeroSub_generic_point hM hDet κ c
  have hcomp : (aeval ![x, a, b, r, q₀, t, t, s] : MvPolynomial (Fin 8) K →ₐ[K] K).comp
      fam8Hom = aeval (zeroSubPt x a b r q₀ t s) := by
    apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [fam8Hom, zeroSubPt]
  have hfam8_ne : ∀ f : MvPolynomial (Fin 11) K,
      eval (zeroSubPt x a b r q₀ t s) f ≠ 0 → fam8Hom f ≠ 0 := fun f hf h0 => by
    have hev := AlgHom.congr_fun hcomp f
    simp only [AlgHom.comp_apply, h0, map_zero, aeval_eq_eval] at hev
    exact hf hev.symm
  rcases uncoupled_pderiv5_or_pderiv6_ne_zero hκ hxq hAQ hDet_pt with hpd6 | hpd5
  · exact false_of_fam8_up1_or_up2_submersive hκ hGood
      (Or.inl (hfam8_ne _ (eval_ratJacobianDet_up1_zeroSub_ne_zero hκ hxq hxs hAQ hmr hma hpd6)))
  · exact false_of_fam8_up1_or_up2_submersive hκ hGood
      (Or.inr (hfam8_ne _ (eval_ratJacobianDet_up2_zeroSub_ne_zero hκ hxq hxs hAQ hmr hmb hpd5)))

/-- **Complete Theorem 40.1 (all `N₀₁, N₁₀`)**: no irreducible, full-support, GA alternating D1
rule `d1Rule M N01 N10 κ c` with `κ ≠ 0` and `M ≠ 0` exists over a characteristic-zero field `K`. -/
theorem d1_global_false [CharZero K] {M : Fin 3 → Fin 3 → K} {N01 N10 κ c : K}
    (hκ : κ ≠ 0) (hM : M ≠ 0) (hGood : GoodRule (d1Rule M N01 N10 κ c)) : False := by
  obtain ⟨rfl, rfl⟩ := d1_coupling_eq_zero hκ hM hGood
  exact d1_zero_coupling_false hκ hM hGood

end

end IntegrableSystems.CubeType.O2ResidualD1Zero
