module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# A Jacobian criterion for polynomial relations

Tool for Lemma C_S of `docs/conjectures/o2-conjecture-E.md` (Round 2, R2): over a field of
characteristic zero, a polynomial relation `f(φ₁, …, φₙ) = 0` among polynomials `φₐ` forces
`f = 0` as soon as the Jacobian of `φ` has trivial left kernel over the polynomial ring.

* `derivation_aeval` (**chain rule**): for a `K`-derivation `D` of `K[σ]` and `φ : ι → K[σ]`,
  `D (f ∘ φ) = ∑ₐ (∂ₐ f) ∘ φ · D φₐ`.
* `eq_C_of_forall_pderiv_eq_zero`: in characteristic zero a polynomial with all partial
  derivatives zero is constant.
* `totalDegree_pderiv_lt`: a partial derivative lowers the total degree of a nonconstant
  polynomial.
* `eq_zero_of_aeval_eq_zero` (**Jacobian criterion**, kernel form): let `Dᵦ` be derivations of
  `K[σ]`; if the only `u : ι → K[σ]` with `∑ₐ uₐ · Dᵦ φₐ = 0` for every `b` is `u = 0`, then
  `aeval φ f = 0` implies `f = 0`, i.e. the `φₐ` are algebraically independent.

Scope: a general algebraic lemma, not a statement about cube rules.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.ConjE

open MvPolynomial

variable {K : Type*} [Field K] {σ ι : Type*}

/-- **Chain rule** for a derivation of a polynomial ring applied to a composite
`aeval φ f`. -/
theorem derivation_aeval [Fintype ι] (D : Derivation K (MvPolynomial σ K) (MvPolynomial σ K))
    (φ : ι → MvPolynomial σ K) (f : MvPolynomial ι K) :
    D (aeval φ f) = ∑ a, aeval φ (pderiv a f) * D (φ a) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C, Derivation.map_algebraMap, pderiv_C, map_zero, zero_mul,
      Finset.sum_const_zero]
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    have h2 : ∀ a, aeval φ (pderiv a (p * X n)) * D (φ a) =
        aeval φ (pderiv a p) * φ n * D (φ a) + if a = n then aeval φ p * D (φ n) else 0 := by
      intro a
      rw [pderiv_mul, map_add, map_mul, map_mul, aeval_X]
      by_cases ha : a = n
      · subst ha; simp; ring
      · simp [pderiv_X_of_ne (Ne.symm ha), ha]
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul]
    simp only [h2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.mul_sum]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- In characteristic zero, a polynomial whose partial derivatives all vanish is constant. -/
theorem eq_C_of_forall_pderiv_eq_zero [CharZero K] {f : MvPolynomial ι K}
    (h : ∀ a, pderiv a f = 0) : f = C (f.coeff 0) := by
  classical
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  obtain ⟨a, ha⟩ : ∃ a, m a ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hm (Finsupp.ext fun a ↦ by simp [hcon a])
  have hm' : m - Finsupp.single a 1 + Finsupp.single a 1 = m := by
    ext b
    by_cases hb : b = a
    · subst hb; simp; omega
    · simp [Ne.symm hb]
  have hc := coeff_pderiv (i := a) f (m - Finsupp.single a 1)
  rw [hm', h a] at hc
  have hne : (((m - Finsupp.single a 1 : ι →₀ ℕ) a : ℕ) : K) + 1 ≠ 0 :=
    Nat.cast_add_one_ne_zero _
  refine (mul_eq_zero.mp ?_).resolve_right hne
  rw [← hc]
  simp

/-- A partial derivative lowers the total degree by at least one. -/
theorem totalDegree_pderiv_le (f : MvPolynomial ι K) (a : ι) :
    (pderiv a f).totalDegree + 1 ≤ f.totalDegree ∨ pderiv a f = 0 := by
  classical
  by_cases h0 : pderiv a f = 0
  · exact Or.inr h0
  left
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (pderiv a f).support
    (fun s ↦ s.sum fun _ e ↦ e) (support_nonempty.mpr h0)
  have htd : (pderiv a f).totalDegree = m.sum fun _ e ↦ e :=
    le_antisymm (Finset.sup_le fun s hs ↦ hmax s hs) (le_totalDegree hm)
  have hc : f.coeff (m + Finsupp.single a 1) ≠ 0 := by
    have := mem_support_iff.mp hm
    rw [coeff_pderiv] at this
    exact left_ne_zero_of_mul this
  have hle := le_totalDegree (mem_support_iff.mpr hc)
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl] at hle
  omega

/-- **Jacobian criterion** (kernel form): over a field of characteristic zero, if the matrix
`(Dᵦ φₐ)` has trivial left kernel over `K[σ]`, then every polynomial relation `f(φ) = 0` is
trivial. -/
theorem eq_zero_of_aeval_eq_zero [CharZero K] [Fintype ι] {κ : Type*} (φ : ι → MvPolynomial σ K)
    (D : κ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K))
    (hker : ∀ u : ι → MvPolynomial σ K, (∀ b, ∑ a, u a * D b (φ a) = 0) → u = 0)
    {f : MvPolynomial ι K} (hf : aeval φ f = 0) : f = 0 := by
  induction hn : f.totalDegree using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    have hu : (fun a ↦ aeval φ (pderiv a f)) = 0 :=
      hker _ fun b ↦ by rw [← derivation_aeval, hf, map_zero]
    have hp : ∀ a, pderiv a f = 0 := by
      intro a
      rcases totalDegree_pderiv_le f a with hlt | h0
      · exact ih _ (by omega) (congrFun hu a) rfl
      · exact h0
    have hC := eq_C_of_forall_pderiv_eq_zero hp
    rw [hC, aeval_C] at hf
    rw [hC, (algebraMap K (MvPolynomial σ K)).injective (hf.trans (map_zero _).symm), C_0]

/-- **Jacobian criterion**, determinant form: a square matrix `(Dᵦ φₐ)` with nonzero
determinant. -/
theorem eq_zero_of_aeval_eq_zero_of_det [CharZero K] [Fintype ι] [DecidableEq ι]
    (φ : ι → MvPolynomial σ K) (D : ι → Derivation K (MvPolynomial σ K) (MvPolynomial σ K))
    (hdet : (Matrix.of fun a b ↦ D b (φ a)).det ≠ 0) {f : MvPolynomial ι K}
    (hf : aeval φ f = 0) : f = 0 :=
  eq_zero_of_aeval_eq_zero φ D (fun u hu ↦ Matrix.eq_zero_of_vecMul_eq_zero hdet
    (funext fun b ↦ by simpa [Matrix.vecMul, dotProduct] using hu b)) hf

end IntegrableSystems.CubeType.ConjE
