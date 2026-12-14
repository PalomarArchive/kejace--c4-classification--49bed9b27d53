module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Defs

/-!
# S1: the exit point is generic when the exit depends on `a₀` (O2F-76)

Tickets `docs/formalization/o2-conjS-tickets.md` §7 (O2F-76, paper gap 5); jet tower
`docs/conjectures/o2-jet-tower.md` Proposition 45.2 (2), Lemma 56.5, Lemma 59.1 (1), Lemma 65.1.

The paper argues "if `∂₀e ≢ 0`, the point `a′ = (a₁, a₂, e(a))` is generic". The precise content is
a substitution lemma: if `F(a₁, a₂, e(a)) = 0` in `K(a)` and `∂₀e ≢ 0`, then `F = 0`. The proof is
by descent on the degree of `F` in its last variable: differentiating the cleared relation
`Σ_k f_k(a₁, a₂) N^k D^{n−k} = 0` along `a₀` gives the cleared relation of `∂_w F` times the
Wronskian `N′D − ND′` (which is `D²·∂₀e`), so in characteristic zero `F` is free of `w`, and then
`F(a₁, a₂) = 0` forces `F = 0`.

* `clearHom N D n p = Σ_{k ≤ n} p_k N^k D^{n−k}` and `eval_mul_pow_eq_clearHom` (the cleared form).
* `clearHom_deriv`: `D·∂ᵢ(clearHom (m+1) p) − (m+1)·∂ᵢD·clearHom (m+1) p =
  (∂ᵢN·D − N·∂ᵢD)·clearHom m p′` when the coefficients of `p` are `∂ᵢ`-constants.
* `eq_zero_of_clearHom_eq_zero` (the descent).
* **`eq_zero_of_aeval_exit3`**: `F(a₁, a₂, N/D) = 0` in `K(a₀, a₁, a₂)`, `D ≠ 0`, `∂₀N·D − N·∂₀D ≠ 0`
  ⇒ `F = 0`.
* **`eq_zero_of_aeval_exit2`**: the two-variable variant `F(a₂, N/D) = 0`, `∂₁N·D − N·∂₁D ≠ 0` ⇒
  `F = 0` (Proposition 45.2 (2): the point `(a₂, e(a₁, a₂))` is generic when `∂_u e ≢ 0`).
* `ExitData.eq_zero_of_aeval_upPt`: the first one for `a′ = E.upPt`.

Not claimed: the paper statements that use these lemmas (Prop 45.2 (2), Lemmas 56.5, 59.1, 65.1);
they need the pair results of the (B) branch.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open Finset MvPolynomial

noncomputable section

section Core

variable {σ K : Type*} [Field K]

local notation "Rσ" => MvPolynomial σ K

/-- The cleared form `Σ_{k ≤ n} p_k N^k D^{n−k}` of `p(N/D)·Dⁿ`. -/
def clearHom (N D : Rσ) (n : ℕ) (p : Polynomial Rσ) : Rσ :=
  ∑ k ∈ range (n + 1), p.coeff k * N ^ k * D ^ (n - k)

/-- **The cleared form of an evaluation at a fraction.** -/
theorem eval_mul_pow_eq_clearHom {L : Type*} [Field L] (φ : Rσ →+* L) (N D : Rσ) (hD : φ D ≠ 0)
    {n : ℕ} {p : Polynomial Rσ} (hp : p.natDegree ≤ n) :
    p.eval₂ φ (φ N / φ D) * φ D ^ n = φ (clearHom N D n p) := by
  rw [Polynomial.eval₂_eq_sum_range' φ (Nat.lt_succ_of_le hp), Finset.sum_mul, clearHom, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk'
  rw [Nat.add_sub_cancel_left, map_mul, map_mul, map_pow, map_pow, div_pow, pow_add]
  field_simp

variable (i : σ)

/-- **The derivative identity of the cleared form.** -/
theorem clearHom_deriv (N D : Rσ) (m : ℕ) (p : Polynomial Rσ)
    (hp : ∀ k, pderiv i (p.coeff k) = 0) :
    D * pderiv i (clearHom N D (m + 1) p) - ((m + 1 : ℕ) : Rσ) * pderiv i D * clearHom N D (m + 1) p =
      (pderiv i N * D - N * pderiv i D) * clearHom N D m (Polynomial.derivative p) := by
  rw [clearHom, clearHom, map_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, Finset.sum_range_succ']
  have h0 : D * pderiv i (p.coeff 0 * N ^ 0 * D ^ (m + 1 - 0)) -
      ((m + 1 : ℕ) : Rσ) * pderiv i D * (p.coeff 0 * N ^ 0 * D ^ (m + 1 - 0)) = 0 := by
    simp only [pow_zero, mul_one, Nat.sub_zero, Derivation.leibniz, hp, Derivation.leibniz_pow,
      nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel]
    push_cast; ring
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk'
  rw [show k + r + 1 - (k + 1) = r by omega, Nat.add_sub_cancel_left, Polynomial.coeff_derivative]
  simp only [Derivation.leibniz, hp, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul,
    Nat.add_sub_cancel]
  rcases r with _ | r
  · simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, add_zero, Nat.zero_sub, mul_zero]
    push_cast; ring
  · simp only [Nat.add_sub_cancel]
    push_cast; ring

/-- **The descent**: with `D ≠ 0` and nonzero Wronskian, a polynomial with `∂ᵢ`-constant
coefficients whose cleared form at `N/D` vanishes is zero. -/
theorem eq_zero_of_clearHom_eq_zero [CharZero K] {N D : Rσ} (hD : D ≠ 0) (hW : pderiv i N * D - N * pderiv i D ≠ 0) :
    ∀ (n : ℕ) (p : Polynomial Rσ), p.natDegree ≤ n → (∀ k, pderiv i (p.coeff k) = 0) →
      clearHom N D n p = 0 → p = 0 := by
  intro n
  induction n with
  | zero =>
    intro p hp _ h
    rw [Polynomial.eq_C_of_natDegree_le_zero hp]
    simpa [clearHom] using h
  | succ m ih =>
    intro p hp hc h
    have h1 := clearHom_deriv i N D m p hc
    rw [h, mul_zero, sub_zero, map_zero, mul_zero] at h1
    have h2 : clearHom N D m (Polynomial.derivative p) = 0 :=
      (mul_eq_zero.mp h1.symm).resolve_left hW
    have hdc : ∀ k, pderiv i ((Polynomial.derivative p).coeff k) = 0 := fun k ↦ by
      rw [Polynomial.coeff_derivative, Derivation.leibniz, hc]
      have : ((k : Rσ) + 1) = ((k + 1 : ℕ) : Rσ) := by push_cast; ring
      rw [this, Derivation.map_natCast]; simp
    have hdeg : (Polynomial.derivative p).natDegree ≤ m :=
      (Polynomial.natDegree_derivative_le p).trans (by omega)
    have h3 := ih _ hdeg hdc h2
    have h4 := Polynomial.eq_C_of_derivative_eq_zero h3
    rw [h4] at h ⊢
    have h5 : clearHom N D (m + 1) (Polynomial.C (p.coeff 0)) = p.coeff 0 * D ^ (m + 1) := by
      rw [clearHom, Finset.sum_range_succ']
      simp only [Polynomial.coeff_C_succ, zero_mul, Finset.sum_const_zero, zero_add,
        Polynomial.coeff_C_zero, pow_zero, mul_one, Nat.sub_zero]
    rw [h5] at h
    rw [(mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hD), map_zero]

end Core

section Exit

variable {K : Type*} [Field K]

local notation "R3" => MvPolynomial (Fin 3) K
local notation "Fr" => FractionRing (MvPolynomial (Fin 3) K)

/-- Polynomials over `K[a₀, a₁, a₂]` whose coefficients are `∂ᵢ`-constants. -/
def constCoeffSub (i : Fin 3) : Subalgebra K (Polynomial R3) where
  carrier := {p | ∀ k, pderiv i (p.coeff k) = 0}
  mul_mem' {p q} hp hq k := by
    rw [Polynomial.coeff_mul, map_sum]
    exact Finset.sum_eq_zero fun x _ ↦ by rw [Derivation.leibniz, hp, hq]; simp
  add_mem' {p q} hp hq k := by
    rw [Polynomial.coeff_add, map_add, hp, hq, add_zero]
  algebraMap_mem' a k := by
    simp only [Polynomial.algebraMap_apply, Polynomial.coeff_C]
    split_ifs
    · exact (pderiv i).map_algebraMap a
    · exact map_zero _

theorem aeval_mem_constCoeffSub {n : ℕ} (i : Fin 3) (v : Fin n → Polynomial R3)
    (hv : ∀ j, v j ∈ constCoeffSub i) (F : MvPolynomial (Fin n) K) :
    aeval v F ∈ constCoeffSub i := by
  induction F using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact Subalgebra.algebraMap_mem _ a
  | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact Subalgebra.mul_mem _ hp (hv j)

theorem C_X_mem_constCoeffSub {i j : Fin 3} (h : j ≠ i) :
    (Polynomial.C (X j : R3)) ∈ constCoeffSub i := fun k ↦ by
  rw [Polynomial.coeff_C]; split_ifs
  · exact pderiv_X_of_ne h
  · exact map_zero _

theorem X_mem_constCoeffSub (i : Fin 3) : (Polynomial.X : Polynomial R3) ∈ constCoeffSub i :=
  fun k ↦ by rw [Polynomial.coeff_X]; split_ifs <;> simp

theorem eval₂_aeval {n : ℕ} (v : Fin n → Polynomial R3) (x : Fr) (F : MvPolynomial (Fin n) K) :
    (aeval v F).eval₂ (algebraMap R3 Fr) x = aeval (fun j ↦ (v j).eval₂ (algebraMap R3 Fr) x) F := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C, Polynomial.algebraMap_apply, Polynomial.eval₂_C]
    rw [← IsScalarTower.algebraMap_apply]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p j hp => rw [map_mul, Polynomial.eval₂_mul, hp, aeval_X, map_mul, aeval_X]

/-- A left inverse: `Polynomial.eval₂ (aeval w) x` undoes `aeval v` when it sends `v j` to `X j`. -/
theorem eq_of_aeval_eq_zero {n : ℕ} (v : Fin n → Polynomial R3) (w : Fin 3 → MvPolynomial (Fin n) K)
    (x : MvPolynomial (Fin n) K)
    (hv : ∀ j, (v j).eval₂ (aeval w).toRingHom x = X j) (F : MvPolynomial (Fin n) K)
    (h : aeval v F = 0) : F = 0 := by
  have key : ∀ G : MvPolynomial (Fin n) K, (aeval v G).eval₂ (aeval w).toRingHom x = G := by
    intro G
    induction G using MvPolynomial.induction_on with
    | C a =>
      simp only [aeval_C, Polynomial.algebraMap_apply, Polynomial.eval₂_C]
      simp
    | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq]
    | mul_X p j hp => rw [map_mul, Polynomial.eval₂_mul, hp, aeval_X, hv]
  rw [← key F, h, Polynomial.eval₂_zero]

/-- **The exit point is generic** (three variables): `F(a₁, a₂, N/D) = 0` in `K(a₀, a₁, a₂)`,
`D ≠ 0` and `∂₀N·D − N·∂₀D ≠ 0` (`∂₀(N/D) ≢ 0`) ⇒ `F = 0`. -/
theorem eq_zero_of_aeval_exit3 [CharZero K] {N D : R3} (hD : D ≠ 0) (hW : pderiv 0 N * D - N * pderiv 0 D ≠ 0)
    {F : R3}
    (hF : aeval ![algebraMap R3 Fr (X 1), algebraMap R3 Fr (X 2), algebraMap R3 Fr N / algebraMap R3 Fr D]
      F = 0) : F = 0 := by
  set v : Fin 3 → Polynomial R3 := ![Polynomial.C (X 1), Polynomial.C (X 2), Polynomial.X]
  have hmem : aeval v F ∈ constCoeffSub 0 := aeval_mem_constCoeffSub 0 v (fun j ↦ by
    fin_cases j
    · exact C_X_mem_constCoeffSub (by decide)
    · exact C_X_mem_constCoeffSub (by decide)
    · exact X_mem_constCoeffSub 0) F
  have hinj := IsFractionRing.injective R3 Fr
  have hD' : algebraMap R3 Fr D ≠ 0 := fun h ↦ hD (hinj (by rw [h, map_zero]))
  have hev : (aeval v F).eval₂ (algebraMap R3 Fr) (algebraMap R3 Fr N / algebraMap R3 Fr D) = 0 := by
    rw [eval₂_aeval]
    convert hF using 2
    congr 1
    funext j; fin_cases j <;> simp [v]
  have hc := eval_mul_pow_eq_clearHom (algebraMap R3 Fr) N D hD' (le_refl (aeval v F).natDegree)
  rw [hev, zero_mul] at hc
  have hc' : clearHom N D _ (aeval v F) = 0 := hinj (by rw [← hc, map_zero])
  have hp := eq_zero_of_clearHom_eq_zero 0 hD hW _ _ le_rfl hmem hc'
  refine eq_of_aeval_eq_zero v ![0, X 0, X 1] (X 2) (fun j ↦ ?_) F hp
  fin_cases j <;> simp [v]

/-- **The two-variable variant** (Proposition 45.2 (2)): `F(a₂, N/D) = 0` in `K(a₀, a₁, a₂)`,
`D ≠ 0` and `∂₁N·D − N·∂₁D ≠ 0` ⇒ `F = 0`. -/
theorem eq_zero_of_aeval_exit2 [CharZero K] {N D : R3} (hD : D ≠ 0) (hW : pderiv 1 N * D - N * pderiv 1 D ≠ 0)
    {F : MvPolynomial (Fin 2) K}
    (hF : aeval ![algebraMap R3 Fr (X 2), algebraMap R3 Fr N / algebraMap R3 Fr D] F = 0) :
    F = 0 := by
  set v : Fin 2 → Polynomial R3 := ![Polynomial.C (X 2), Polynomial.X]
  have hmem : aeval v F ∈ constCoeffSub 1 := aeval_mem_constCoeffSub 1 v (fun j ↦ by
    fin_cases j
    · exact C_X_mem_constCoeffSub (by decide)
    · exact X_mem_constCoeffSub 1) F
  have hinj := IsFractionRing.injective R3 Fr
  have hD' : algebraMap R3 Fr D ≠ 0 := fun h ↦ hD (hinj (by rw [h, map_zero]))
  have hev : (aeval v F).eval₂ (algebraMap R3 Fr) (algebraMap R3 Fr N / algebraMap R3 Fr D) = 0 := by
    rw [eval₂_aeval]
    convert hF using 2
    congr 1
    funext j; fin_cases j <;> simp [v]
  have hc := eval_mul_pow_eq_clearHom (algebraMap R3 Fr) N D hD' (le_refl (aeval v F).natDegree)
  rw [hev, zero_mul] at hc
  have hc' : clearHom N D _ (aeval v F) = 0 := hinj (by rw [← hc, map_zero])
  have hp := eq_zero_of_clearHom_eq_zero 1 hD hW _ _ le_rfl hmem hc'
  refine eq_of_aeval_eq_zero v ![0, 0, X 0] (X 1) (fun j ↦ ?_) F hp
  fin_cases j <;> simp [v]

/-- **`a′` is generic when `∂₀e ≢ 0`**, for the exit data of sub-case (B):
`F(a′) = 0` with `a′ = E.upPt` forces `F = 0`. The Wronskian hypothesis is `∂₀e ≢ 0`. -/
theorem ExitData.eq_zero_of_aeval_upPt [CharZero K] {R : MvPolynomial (Fin 8) K} (E : ExitData R)
    (hD : E.eD ≠ 0) (hW : pderiv 0 E.eN * E.eD - E.eN * pderiv 0 E.eD ≠ 0) {F : R3}
    (hF : aeval E.upPt F = 0) : F = 0 := by
  refine eq_zero_of_aeval_exit3 (N := -E.eN) hD (fun h ↦ hW ?_) ?_
  · rw [map_neg] at h; linear_combination -h
  · convert hF using 2
    congr 1
    funext j; fin_cases j <;> simp [ExitData.upPt, ExitData.exit, neg_div]

end Exit

end

end IntegrableSystems.CubeType.O2ConjS1
