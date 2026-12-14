module

public import IntegrableSystems.Classification.CubeTypeO2LevelIdeal
public import IntegrableSystems.Classification.CubeTypeO2ConjSFamily

/-!
# Algebraic pivot coprimality and endpoint-free normal form for R-ds

Notes: `docs/conjectures/o2-rds-astra.md` §§31.1–31.3, §39.1.

For an irreducible polynomial `R` that is affine in a present variable `k` (`O2LevelIdeal.Aff k R`
and `k ∈ R.vars`), writing `R = X k * A + B` with `A = pderiv k R` and `B = O2LevelIdeal.zs k R`:

* `pderiv_ne_zero_of_aff_mem_vars`: `A ≠ 0`.
* `isRelPrime_pderiv_zs_of_irreducible`: `IsRelPrime A B` (relative primality in the UFD, not
  Bézout `IsCoprime`). Any common divisor `d` of `A` and `B` divides `R`; irreducibility forces
  either `IsUnit d` or `R ∣ d`, and the latter gives `R ∣ A`, contradicting `degreeOf k A = 0 <
  degreeOf k R`.
* `dvd_of_dvd_mul_zs_of_irreducible`: `∀ c, A ∣ B * c → A ∣ c` (the cancellation hypothesis of
  flat base change in `CubeTypeO2ResidualFlat`).
* `pivot7_ne_zero`, `isRelPrime_pivot7_const7`, `dvd_of_dvd_const7_mul` (and `_of_vars` variants
  under `R.vars = Finset.univ`): specializations to `PolyMA R` and the endpoint `X 7` on `Fin 8`.
* `dropLast`, `pivotFree`, `constFree` (and `pivot7Free`, `const7Free` on `Fin 7`): endpoint-free
  normal form `R = X (Fin.last n) * rename Fin.castSucc A' + rename Fin.castSucc B'` preserving
  `A' ≠ 0`, `IsRelPrime A' B'`, and `∀ c, A' ∣ B' * c → A' ∣ c` in `MvPolynomial (Fin n) K`, ready
  to specialize flat base-change / power-series divisibility lemmas.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ResidualPivot

open Function MvPolynomial
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2ConjSInfra

noncomputable section

/-! ## General variable `k : σ` -/

section General

variable {σ K : Type*} [DecidableEq σ] [Field K]

/-- For a polynomial affine in a present variable `k`, the partial derivative `pderiv k R` is
nonzero. -/
theorem pderiv_ne_zero_of_aff_mem_vars {k : σ} {R : MvPolynomial σ K}
    (hAff : Aff k R) (hk : k ∈ R.vars) : pderiv k R ≠ 0 := by
  intro h0
  have hR : R = zs k R := by
    have := hAff.eq.1
    rwa [h0, mul_zero, zero_add] at this
  have hnot : k ∉ R.vars := by
    rw [hR]
    exact notMem_vars_zs_self k R
  exact hnot hk

/-- For an irreducible polynomial affine in a present variable `k`, `A = pderiv k R` and
`B = zs k R` are relatively prime (`IsRelPrime`). -/
theorem isRelPrime_pderiv_zs_of_irreducible {k : σ} {R : MvPolynomial σ K}
    (hAff : Aff k R) (hIrr : Irreducible R) (hk : k ∈ R.vars) :
    IsRelPrime (pderiv k R) (zs k R) := by
  intro d hdA hdB
  have hR : R = X k * pderiv k R + zs k R := hAff.eq.1
  have hdR : d ∣ R := by
    rw [hR]
    exact dvd_add (dvd_mul_of_dvd_right hdA (X k)) hdB
  obtain ⟨q, hq⟩ := hdR
  rcases hIrr.isUnit_or_isUnit hq with hdU | hqU
  · exact hdU
  · exfalso
    obtain ⟨u, rfl⟩ := hqU
    have hRd : R ∣ d := ⟨(u⁻¹ : (MvPolynomial σ K)ˣ), by
      rw [hq, mul_assoc, Units.mul_inv, mul_one]⟩
    have hRA : R ∣ pderiv k R := dvd_trans hRd hdA
    have hA0 : pderiv k R ≠ 0 := pderiv_ne_zero_of_aff_mem_vars hAff hk
    have hdeg := degreeOf_le_of_dvd hRA hA0 k
    have hdegA : (pderiv k R).degreeOf k = 0 := degreeOf_eq_zero_of_notMem hAff.eq.2
    have hdegR : 0 < R.degreeOf k := degreeOf_pos_of_mem_vars hk
    omega

/-- Cancellation modulo `A = pderiv k R` for an irreducible polynomial affine in a present variable
`k`: `A ∣ B * c → A ∣ c`. -/
theorem dvd_of_dvd_mul_zs_of_irreducible {k : σ} {R : MvPolynomial σ K}
    (hAff : Aff k R) (hIrr : Irreducible R) (hk : k ∈ R.vars)
    (c : MvPolynomial σ K) (h : pderiv k R ∣ zs k R * c) : pderiv k R ∣ c :=
  (isRelPrime_pderiv_zs_of_irreducible hAff hIrr hk).dvd_of_dvd_mul_left h

/-- Right-multiplication form of cancellation modulo `A = pderiv k R`:
`A ∣ c * B → A ∣ c`. -/
theorem dvd_of_dvd_zs_mul_of_irreducible {k : σ} {R : MvPolynomial σ K}
    (hAff : Aff k R) (hIrr : Irreducible R) (hk : k ∈ R.vars)
    (c : MvPolynomial σ K) (h : pderiv k R ∣ c * zs k R) : pderiv k R ∣ c :=
  (isRelPrime_pderiv_zs_of_irreducible hAff hIrr hk).dvd_of_dvd_mul_right h

end General

/-! ## Endpoint `X 7` for multiaffine 8-vertex rules -/

section Endpoint7

variable {K : Type*} [Field K]

/-- For a multiaffine 8-vertex rule with `X 7` present, the pivot `pderiv 7 R` is nonzero. -/
theorem pivot7_ne_zero {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (h7 : (7 : Fin 8) ∈ R.vars) :
    pderiv 7 R ≠ 0 :=
  pderiv_ne_zero_of_aff_mem_vars (aff_of_degreeOf_le (hR 7)) h7

/-- Full-support variant of `pivot7_ne_zero`. -/
theorem pivot7_ne_zero_of_vars {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hvars : R.vars = Finset.univ) : pderiv 7 R ≠ 0 :=
  pivot7_ne_zero hR (hvars ▸ Finset.mem_univ 7)

/-- For an irreducible multiaffine 8-vertex rule with `X 7` present, `A = pderiv 7 R` and
`B = zs 7 R` are relatively prime. -/
theorem isRelPrime_pivot7_const7 {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hIrr : Irreducible R) (h7 : (7 : Fin 8) ∈ R.vars) :
    IsRelPrime (pderiv 7 R) (zs 7 R) :=
  isRelPrime_pderiv_zs_of_irreducible (aff_of_degreeOf_le (hR 7)) hIrr h7

/-- Full-support variant of `isRelPrime_pivot7_const7`. -/
theorem isRelPrime_pivot7_const7_of_vars {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hIrr : Irreducible R) (hvars : R.vars = Finset.univ) :
    IsRelPrime (pderiv 7 R) (zs 7 R) :=
  isRelPrime_pivot7_const7 hR hIrr (hvars ▸ Finset.mem_univ 7)

/-- Cancellation modulo `A = pderiv 7 R`: `∀ c, A ∣ B * c → A ∣ c`. -/
theorem dvd_of_dvd_const7_mul {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hIrr : Irreducible R) (h7 : (7 : Fin 8) ∈ R.vars) :
    ∀ c : MvPolynomial (Fin 8) K, pderiv 7 R ∣ zs 7 R * c → pderiv 7 R ∣ c :=
  dvd_of_dvd_mul_zs_of_irreducible (aff_of_degreeOf_le (hR 7)) hIrr h7

/-- Full-support variant of `dvd_of_dvd_const7_mul`. -/
theorem dvd_of_dvd_const7_mul_of_vars {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hIrr : Irreducible R) (hvars : R.vars = Finset.univ) :
    ∀ c : MvPolynomial (Fin 8) K, pderiv 7 R ∣ zs 7 R * c → pderiv 7 R ∣ c :=
  dvd_of_dvd_const7_mul hR hIrr (hvars ▸ Finset.mem_univ 7)

end Endpoint7

/-! ## Endpoint-free `A / B` normal form in `MvPolynomial (Fin n) K` -/

section EndpointFree

variable {K : Type*} [Field K]

/-- Project `MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin n) K` by setting the last
variable `X (Fin.last n)` to `0`. -/
def dropLast (n : ℕ) : MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval (Fin.snoc X 0)

@[simp]
theorem dropLast_rename_castSucc {n : ℕ} (p : MvPolynomial (Fin n) K) :
    dropLast n (rename Fin.castSucc p) = p := by
  rw [dropLast, aeval_rename]
  have hcomp : Fin.snoc (X : Fin n → MvPolynomial (Fin n) K) 0 ∘ Fin.castSucc = X := by
    funext i
    exact Fin.snoc_castSucc _ _ _
  simp [hcomp]

theorem rename_castSucc_dropLast {n : ℕ} {p : MvPolynomial (Fin (n + 1)) K}
    (hp : Fin.last n ∉ p.vars) :
    rename Fin.castSucc (dropLast n p) = p := by
  have h := MvPolynomial.hom_congr_vars
    (f₁ := (rename (Fin.castSucc : Fin n → Fin (n + 1))).toRingHom.comp
      (dropLast (K := K) n).toRingHom)
    (f₂ := RingHom.id (MvPolynomial (Fin (n + 1)) K))
    (p₁ := p) (p₂ := p)
    (RingHom.ext fun r ↦ by simp [dropLast])
    (fun i hi _ ↦ by
      have hne : i ≠ Fin.last n := fun h ↦ hp (h ▸ hi)
      revert hne
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · intro hne; exact absurd rfl hne
      · intro _; simp [dropLast])
    rfl
  simpa using h

/-- The endpoint-free pivot `A' ∈ K[X₀, …, X_{n-1}]`. -/
def pivotFree {n : ℕ} (R : MvPolynomial (Fin (n + 1)) K) : MvPolynomial (Fin n) K :=
  dropLast n (pderiv (Fin.last n) R)

/-- The endpoint-free constant term `B' ∈ K[X₀, …, X_{n-1}]`. -/
def constFree {n : ℕ} (R : MvPolynomial (Fin (n + 1)) K) : MvPolynomial (Fin n) K :=
  dropLast n (zs (Fin.last n) R)

theorem rename_castSucc_pivotFree {n : ℕ} {R : MvPolynomial (Fin (n + 1)) K}
    (hAff : Aff (Fin.last n) R) :
    rename Fin.castSucc (pivotFree R) = pderiv (Fin.last n) R :=
  rename_castSucc_dropLast hAff.eq.2

theorem rename_castSucc_constFree {n : ℕ} (R : MvPolynomial (Fin (n + 1)) K) :
    rename Fin.castSucc (constFree R) = zs (Fin.last n) R :=
  rename_castSucc_dropLast (notMem_vars_zs_self (Fin.last n) R)

/-- Endpoint-free normal form: `R = X (Fin.last n) * rename castSucc A' + rename castSucc B'`. -/
theorem eq_X_last_mul_pivotFree_add_constFree {n : ℕ} {R : MvPolynomial (Fin (n + 1)) K}
    (hAff : Aff (Fin.last n) R) :
    R = X (Fin.last n) * rename Fin.castSucc (pivotFree R) + rename Fin.castSucc (constFree R) := by
  rw [rename_castSucc_pivotFree hAff, rename_castSucc_constFree]
  exact hAff.eq.1

/-- Evaluation of `pivotFree R` under any `K`-algebra map `aeval f` agrees with evaluating
`pderiv (Fin.last n) R` at `Fin.snoc f y` (for any `y`). -/
theorem aeval_pivotFree {L : Type*} [CommRing L] [Algebra K L] {n : ℕ}
    {R : MvPolynomial (Fin (n + 1)) K} (hAff : Aff (Fin.last n) R) (f : Fin n → L) (y : L) :
    aeval f (pivotFree R) = aeval (Fin.snoc f y) (pderiv (Fin.last n) R) := by
  rw [← rename_castSucc_pivotFree hAff, aeval_rename]
  have hcomp : Fin.snoc f y ∘ Fin.castSucc = f := by funext i; exact Fin.snoc_castSucc _ _ _
  rw [hcomp]

/-- Evaluation of `constFree R` under any `K`-algebra map `aeval f` agrees with evaluating
`zs (Fin.last n) R` at `Fin.snoc f y` (for any `y`). -/
theorem aeval_constFree {L : Type*} [CommRing L] [Algebra K L] {n : ℕ}
    (R : MvPolynomial (Fin (n + 1)) K) (f : Fin n → L) (y : L) :
    aeval f (constFree R) = aeval (Fin.snoc f y) (zs (Fin.last n) R) := by
  rw [← rename_castSucc_constFree R, aeval_rename]
  have hcomp : Fin.snoc f y ∘ Fin.castSucc = f := by funext i; exact Fin.snoc_castSucc _ _ _
  rw [hcomp]

theorem pivotFree_ne_zero {n : ℕ} {R : MvPolynomial (Fin (n + 1)) K}
    (hAff : Aff (Fin.last n) R) (hlast : Fin.last n ∈ R.vars) :
    pivotFree R ≠ 0 := by
  intro h0
  apply pderiv_ne_zero_of_aff_mem_vars hAff hlast
  rw [← rename_castSucc_pivotFree hAff, h0, map_zero]

theorem isRelPrime_pivotFree_constFree {n : ℕ} {R : MvPolynomial (Fin (n + 1)) K}
    (hAff : Aff (Fin.last n) R) (hIrr : Irreducible R) (hlast : Fin.last n ∈ R.vars) :
    IsRelPrime (pivotFree R) (constFree R) := by
  intro d hdA hdB
  have hA : rename Fin.castSucc d ∣ pderiv (Fin.last n) R := by
    rw [← rename_castSucc_pivotFree hAff]
    exact map_dvd (rename Fin.castSucc) hdA
  have hB : rename Fin.castSucc d ∣ zs (Fin.last n) R := by
    rw [← rename_castSucc_constFree R]
    exact map_dvd (rename Fin.castSucc) hdB
  have hU : IsUnit (rename Fin.castSucc d) :=
    isRelPrime_pderiv_zs_of_irreducible hAff hIrr hlast hA hB
  simpa using hU.map (dropLast n).toRingHom

/-- Cancellation modulo the endpoint-free pivot `A' ∈ MvPolynomial (Fin n) K`:
`∀ c, A' ∣ B' * c → A' ∣ c`. -/
theorem dvd_of_dvd_constFree_mul {n : ℕ} {R : MvPolynomial (Fin (n + 1)) K}
    (hAff : Aff (Fin.last n) R) (hIrr : Irreducible R) (hlast : Fin.last n ∈ R.vars) :
    ∀ c : MvPolynomial (Fin n) K, pivotFree R ∣ constFree R * c → pivotFree R ∣ c :=
  fun _ h ↦ (isRelPrime_pivotFree_constFree hAff hIrr hlast).dvd_of_dvd_mul_left h

/-! ### Specialization to `Fin 8` / `Fin 7` -/

/-- The `X 7`-free pivot in `MvPolynomial (Fin 7) K`. -/
abbrev pivot7Free (R : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 7) K :=
  pivotFree R

/-- The `X 7`-free constant part in `MvPolynomial (Fin 7) K`. -/
abbrev const7Free (R : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 7) K :=
  constFree R

theorem eq_X7_mul_pivot7Free_add_const7Free {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) :
    R = X 7 * rename Fin.castSucc (pivot7Free R) + rename Fin.castSucc (const7Free R) :=
  eq_X_last_mul_pivotFree_add_constFree (aff_of_degreeOf_le (hR 7))

theorem pivot7Free_ne_zero {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (h7 : (7 : Fin 8) ∈ R.vars) : pivot7Free R ≠ 0 :=
  pivotFree_ne_zero (aff_of_degreeOf_le (hR 7)) h7

theorem isRelPrime_pivot7Free_const7Free {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hIrr : Irreducible R) (h7 : (7 : Fin 8) ∈ R.vars) :
    IsRelPrime (pivot7Free R) (const7Free R) :=
  isRelPrime_pivotFree_constFree (aff_of_degreeOf_le (hR 7)) hIrr h7

theorem dvd_of_dvd_const7Free_mul {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hIrr : Irreducible R) (h7 : (7 : Fin 8) ∈ R.vars) :
    ∀ c : MvPolynomial (Fin 7) K, pivot7Free R ∣ const7Free R * c → pivot7Free R ∣ c :=
  dvd_of_dvd_constFree_mul (aff_of_degreeOf_le (hR 7)) hIrr h7

theorem dvd_of_dvd_const7Free_mul_of_vars {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hIrr : Irreducible R) (hvars : R.vars = Finset.univ) :
    ∀ c : MvPolynomial (Fin 7) K, pivot7Free R ∣ const7Free R * c → pivot7Free R ∣ c :=
  dvd_of_dvd_const7Free_mul hR hIrr (hvars ▸ Finset.mem_univ 7)

end EndpointFree

end

end IntegrableSystems.CubeType.O2ResidualPivot
