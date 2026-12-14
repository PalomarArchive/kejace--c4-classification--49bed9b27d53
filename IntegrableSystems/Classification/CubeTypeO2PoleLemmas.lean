module

public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# The N/W decomposition and the pole lemma

Ticket O2F-16 of `docs/formalization/o2-tickets.json`: the polynomial form of the "residue along
`H_c`" arguments of the jet tower (Theorems 55.1, 64.2, 86.13, 87.3, 89.2 of
`docs/conjectures/o2-jet-tower.md`).

* `nw_decomp`: `γ P = ∂₇P · (γ X₇ + δ) + (γ (P − X₇ ∂₇P) − δ ∂₇P)` (a ring identity).
* `dvd_of_sum_mul_prod_eq` (pole lemma): if `Σ_i S_i ∏_{j ≠ i} ℓ_j = G ∏_j ℓ_j` with pairwise
  non-dividing primes `ℓ_j`, then `ℓ_i ∣ S_i` for every `i` (the residue of `Σ_i S_i / ℓ_i` along
  each `ℓ_i = 0` vanishes).
* `prime_of_totalDegree_eq_one`: a polynomial of total degree one over a field is prime.

Not claimed: any of the residue arguments themselves.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2PoleLemmas

open MvPolynomial

variable {K : Type*} [Field K]

/-- **The N/W decomposition** along `X₇`. -/
theorem nw_decomp (P γ δ : MvPolynomial (Fin 8) K) :
    γ * P = pderiv 7 P * (γ * X 7 + δ) + (γ * (P - X 7 * pderiv 7 P) - δ * pderiv 7 P) := by
  ring

/-- **The pole lemma**: if `Σ_i S_i ∏_{j ≠ i} ℓ_j = G ∏_j ℓ_j` with primes `ℓ_j` none of which
divides another, then `ℓ_i ∣ S_i` for every `i`. -/
theorem dvd_of_sum_mul_prod_eq {σ ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℓ : ι → MvPolynomial σ K} (hℓ : ∀ i, Prime (ℓ i)) (hcop : ∀ i j, i ≠ j → ¬ ℓ i ∣ ℓ j)
    {S : ι → MvPolynomial σ K} {G : MvPolynomial σ K}
    (h : ∑ i, S i * ∏ j ∈ Finset.univ.erase i, ℓ j = G * ∏ j, ℓ j) : ∀ i, ℓ i ∣ S i := by
  intro i
  have hall : ℓ i ∣ ∑ k, S k * ∏ j ∈ Finset.univ.erase k, ℓ j :=
    h ▸ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem ℓ (Finset.mem_univ i)) G
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hall
  have hrest : ℓ i ∣ ∑ k ∈ Finset.univ.erase i, S k * ∏ j ∈ Finset.univ.erase k, ℓ j :=
    Finset.dvd_sum fun k hk => dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem ℓ (Finset.mem_erase.mpr
        ⟨fun hik => (Finset.mem_erase.mp hk).1 hik.symm, Finset.mem_univ i⟩)) _
  have hSi := (dvd_add_left hrest).mp hall
  rcases (hℓ i).dvd_or_dvd hSi with hS | hP
  · exact hS
  · obtain ⟨j, hj, hij⟩ := ((hℓ i).dvd_finsetProd_iff ℓ).mp hP
    exact absurd hij (hcop i j (Finset.mem_erase.mp hj).1.symm)

/-- **A polynomial of total degree one over a field is prime.** -/
theorem prime_of_totalDegree_eq_one {σ : Type*} {f : MvPolynomial σ K}
    (hf : f.totalDegree = 1) : Prime f := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  obtain ⟨m, hm⟩ := exists_coeff_ne_zero hf0
  refine UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (irreducible_of_totalDegree_eq_one hf fun x hx => ?_)
  exact isUnit_iff_ne_zero.mpr fun h0 => hm (zero_dvd_iff.mp (h0 ▸ hx m))

end IntegrableSystems.CubeType.O2PoleLemmas
