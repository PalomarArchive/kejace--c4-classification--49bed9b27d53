module

public import IntegrableSystems.Classification.CubeTypeO2RootCalc
public import IntegrableSystems.Classification.CubeTypeO2ResidualJacobian
public import IntegrableSystems.Classification.CubeTypeO2ResidualWeighted

/-!
# Common rational invariants of polynomial maps and the §37 differential criterion

Notes: `docs/conjectures/o2-rds-astra.md` §37 (§37.1, §37.2, §37.3).

This module establishes the reusable differential machinery supplying `CommonRatInvariantRigidFrac`
(from `CubeTypeO2ResidualWeighted`) for polynomial maps `W : Fin (k + 1) → Fin n → MvPolynomial
(Fin m) L` over a characteristic-zero field `L`, where `L` is the coefficient field and
`RatFn (Fin m) L = FractionRing (MvPolynomial (Fin m) L)` is the independent source function field.

## Main results

1. **Dominance from a nonzero Jacobian minor** (`aeval_injective_of_jacobianDet_ne_zero`):
   if `jacobianDet W e ≠ 0` for an injection `e : Fin n → Fin m`, then `aeval W` is injective
   (proved via `O2ResidualJacobian.ringHom_flat_locMapHom` and flatness on a domain).
2. **Rational constant theorem** (`exists_eq_C_mul_of_forall_pderiv_eq`):
   over a characteristic-zero field `L`, if `P, Q : MvPolynomial (Fin n) L` with `P ≠ 0` satisfy
   `P * pderiv i Q = Q * pderiv i P` for all `i : Fin n`, then `∃ c : L, Q = C c * P`.
3. **Chain rule in the source function field** (`pderiv_aeval_chain`, `ratDeriv_aeval_ratio_chain`):
   for `P, Q : MvPolynomial (Fin n) L` with `aeval W P ≠ 0`, `ratDeriv j (ratio (aeval W Q)
   (aeval W P)) = ∑ i, pullbackDerivVec W P Q i * pderiv j (W i)`.
4. **General differential criterion (37.2)** (`blockDiffMatrix`, `blockDiffMatrix_mulVec`,
   `commonRatInvariantRigidFrac_of_mulVec_injective`, `mulVec_injective_of_leftInverse_eval`):
   injectivity of the block difference matrix `M` over `RatFn (Fin m) L` (certified by any
   specialization `Lmat * M(z) = d • I` with `d ≠ 0`) together with dominance implies
   `CommonRatInvariantRigidFrac W`.
5. **Exact Hessian maps (37.1) and exceptional `J` cocycle same-function rigidity (§37.3)**:
   * `hessianN`, `hessianW`, and the universal cocycle identity `hessianJ_cocycle : P - Q + R - S = 0`
     for `K = (-1, 1; 1, 0)`.
   * `poly_exists_eq_C_mul_of_periodic` (periodic univariate rational functions over a char-0 field
     are constant) and `cocycle_same_function_rigid` (the ordered same-function identities (37.7)
     `H(P, Q, R) = H(P, Q, P - Q + R) = H(P, R, P - Q + R) = H(Q, R, P - Q + R)` force `H` to be
     constant in `L`, even though the intersection of the four function fields is 3-dimensional).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ResidualInvariant

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.O2ConjSInfra
open IntegrableSystems.CubeType.O2ResidualJacobian
open IntegrableSystems.CubeType.O2ResidualWeighted

noncomputable section

/-! ## 1. Dominance (injectivity of `aeval`) from a nonzero Jacobian minor -/

section Dominance

variable {L : Type*} [CommRing L] [IsDomain L]

/-- **Jacobian dominance criterion**: if a polynomial map `W : Fin n → MvPolynomial (Fin m) L`
over an integral domain has a nonzero `n × n` Jacobian minor `jacobianDet W e ≠ 0`, then
`aeval W : MvPolynomial (Fin n) L →ₐ[L] MvPolynomial (Fin m) L` is injective. -/
theorem aeval_injective_of_jacobianDet_ne_zero {n m : ℕ}
    (W : Fin n → MvPolynomial (Fin m) L) (e : Fin n → Fin m) (he : Function.Injective e)
    (hD : jacobianDet W e ≠ 0) :
    Function.Injective (aeval W : MvPolynomial (Fin n) L →ₐ[L] MvPolynomial (Fin m) L) := by
  have hnt : Nontrivial (Localization.Away (jacobianDet W e)) := by
    refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
    have h10' : algebraMap (MvPolynomial (Fin m) L) (Localization.Away (jacobianDet W e)) 1 =
        algebraMap (MvPolynomial (Fin m) L) (Localization.Away (jacobianDet W e)) 0 := by
      simpa using h10
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := IsLocalization.exists_of_eq
      (M := Submonoid.powers (jacobianDet W e)) h10'
    exact pow_ne_zero k hD (by simpa using hk)
  let : Algebra (MvPolynomial (Fin n) L) (Localization.Away (jacobianDet W e)) :=
    (locMapHom W (jacobianDet W e)).toAlgebra
  have : Module.Flat (MvPolynomial (Fin n) L) (Localization.Away (jacobianDet W e)) :=
    ringHom_flat_locMapHom W e he
  rw [injective_iff_map_eq_zero]
  intro r hr
  by_contra hr0
  have hmul_inj : Function.Injective (LinearMap.mulLeft (MvPolynomial (Fin n) L) r) :=
    fun x y hxy ↦ mul_left_cancel₀ hr0 hxy
  have hten_inj : Function.Injective
      ((LinearMap.mulLeft (MvPolynomial (Fin n) L) r).rTensor
        (Localization.Away (jacobianDet W e))) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ hmul_inj
  have hrT : algebraMap (MvPolynomial (Fin n) L) (Localization.Away (jacobianDet W e)) r = 0 := by
    change algebraMap (MvPolynomial (Fin m) L) (Localization.Away (jacobianDet W e)) (aeval W r) = 0
    rw [hr, map_zero]
  have h10 : ((LinearMap.mulLeft (MvPolynomial (Fin n) L) r).rTensor
        (Localization.Away (jacobianDet W e)))
        (TensorProduct.tmul (MvPolynomial (Fin n) L) (1 : MvPolynomial (Fin n) L)
          (1 : Localization.Away (jacobianDet W e))) =
      ((LinearMap.mulLeft (MvPolynomial (Fin n) L) r).rTensor
        (Localization.Away (jacobianDet W e)))
        (TensorProduct.tmul (MvPolynomial (Fin n) L) (0 : MvPolynomial (Fin n) L)
          (1 : Localization.Away (jacobianDet W e))) := by
    simp only [LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, mul_one, mul_zero]
    calc
      TensorProduct.tmul (MvPolynomial (Fin n) L) r (1 : Localization.Away (jacobianDet W e))
        = TensorProduct.tmul (MvPolynomial (Fin n) L) (r • (1 : MvPolynomial (Fin n) L))
            (1 : Localization.Away (jacobianDet W e)) := by simp
      _ = TensorProduct.tmul (MvPolynomial (Fin n) L) (1 : MvPolynomial (Fin n) L)
            (r • (1 : Localization.Away (jacobianDet W e))) :=
          TensorProduct.smul_tmul r _ _
      _ = TensorProduct.tmul (MvPolynomial (Fin n) L) (1 : MvPolynomial (Fin n) L)
            (0 : Localization.Away (jacobianDet W e)) := by
          rw [Algebra.smul_def, hrT, zero_mul]
      _ = TensorProduct.tmul (MvPolynomial (Fin n) L) (0 : MvPolynomial (Fin n) L)
            (1 : Localization.Away (jacobianDet W e)) := by simp
  have htmul := hten_inj h10
  have h10T : (1 : Localization.Away (jacobianDet W e)) = 0 := by
    have := congrArg (TensorProduct.lid (MvPolynomial (Fin n) L)
      (Localization.Away (jacobianDet W e))) htmul
    simp at this
  exact one_ne_zero h10T

end Dominance

/-! ## 2. Rational constant theorem over a characteristic-zero field -/

section RationalConstant

variable {L : Type*} [Field L]

/-- Univariate rational constant lemma: over a characteristic-zero field `F`, if `p, q : Polynomial F`
with `p ≠ 0` satisfy `p * q' = q * p'`, then `∃ a : F, q = Polynomial.C a * p`. -/
private theorem poly_exists_eq_C_mul_of_deriv_eq {F : Type*} [Field F] [CharZero F]
    {p q : Polynomial F} (hp : p ≠ 0)
    (h : p * Polynomial.derivative q = q * Polynomial.derivative p) :
    ∃ a : F, q = Polynomial.C a * p := by
  classical
  let d := EuclideanDomain.gcd p q
  obtain ⟨p₁, hp₁⟩ : d ∣ p := EuclideanDomain.gcd_dvd_left p q
  obtain ⟨q₁, hq₁⟩ : d ∣ q := EuclideanDomain.gcd_dvd_right p q
  have hd0 : d ≠ 0 := fun h0 ↦ hp (by rw [hp₁, h0, zero_mul])
  have hp₁0 : p₁ ≠ 0 := fun h0 ↦ hp (by rw [hp₁, h0, mul_zero])
  have hrel : IsRelPrime p₁ q₁ := by
    intro g hgp hgq
    have hdg : d * g ∣ d :=
      EuclideanDomain.dvd_gcd (hp₁ ▸ mul_dvd_mul_left d hgp) (hq₁ ▸ mul_dvd_mul_left d hgq)
    obtain ⟨u, hu⟩ := hdg
    exact isUnit_iff_exists_inv.mpr ⟨u, mul_left_cancel₀ hd0 (by linear_combination -hu)⟩
  have hderiv : p₁ * Polynomial.derivative q₁ = q₁ * Polynomial.derivative p₁ := by
    have h' : (d * p₁) * Polynomial.derivative (d * q₁) =
        (d * q₁) * Polynomial.derivative (d * p₁) := by
      rwa [← hp₁, ← hq₁]
    rw [Polynomial.derivative_mul, Polynomial.derivative_mul] at h'
    have h2 : d ^ 2 * (p₁ * Polynomial.derivative q₁ - q₁ * Polynomial.derivative p₁) = 0 := by
      linear_combination h'
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 hd0))
  have hp₁_dvd_deriv : p₁ ∣ Polynomial.derivative p₁ :=
    hrel.dvd_of_dvd_mul_left ⟨Polynomial.derivative q₁, hderiv.symm⟩
  have hp₁_deriv0 : Polynomial.derivative p₁ = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hp₁_dvd_deriv hne
    have hlt := Polynomial.natDegree_derivative_lt (p := p₁) (by
      intro hdeg0
      exact hne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.derivative_C]))
    omega
  have hp₁C : p₁ = Polynomial.C (p₁.coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.mp hp₁_deriv0)
  have hq₁_deriv0 : Polynomial.derivative q₁ = 0 := by
    rw [hp₁_deriv0, mul_zero] at hderiv
    exact (mul_eq_zero.mp hderiv).resolve_left hp₁0
  have hq₁C : q₁ = Polynomial.C (q₁.coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.mp hq₁_deriv0)
  have hu0 : p₁.coeff 0 ≠ 0 := fun h0 ↦ hp₁0 (by rw [hp₁C, h0, map_zero])
  refine ⟨q₁.coeff 0 / p₁.coeff 0, ?_⟩
  have hc : Polynomial.C (q₁.coeff 0 / p₁.coeff 0) * Polynomial.C (p₁.coeff 0) =
      Polynomial.C (q₁.coeff 0) := by
    rw [← map_mul, div_mul_cancel₀ _ hu0]
  calc
    q = d * q₁ := hq₁
    _ = d * Polynomial.C (q₁.coeff 0) := by conv_lhs => rw [hq₁C]
    _ = d * (Polynomial.C (q₁.coeff 0 / p₁.coeff 0) * Polynomial.C (p₁.coeff 0)) := by rw [hc]
    _ = Polynomial.C (q₁.coeff 0 / p₁.coeff 0) * (d * Polynomial.C (p₁.coeff 0)) := by ring
    _ = Polynomial.C (q₁.coeff 0 / p₁.coeff 0) * (d * p₁) := by conv_rhs => rw [hp₁C]; simp
    _ = Polynomial.C (q₁.coeff 0 / p₁.coeff 0) * p := by rw [← hp₁]

/-- `finSuccEquiv` intertwines `pderiv 0` with `Polynomial.derivative`. -/
private theorem finSuccEquiv_pderiv_zero {n : ℕ} (P : MvPolynomial (Fin (n + 1)) L) :
    finSuccEquiv L n (pderiv 0 P) = Polynomial.derivative (finSuccEquiv L n P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [finSuccEquiv_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i ih =>
    simp only [pderiv_mul, map_add, map_mul, ih, Polynomial.derivative_mul]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [finSuccEquiv_X_zero]
    · simp [finSuccEquiv_X_succ, pderiv_X_of_ne (Fin.succ_ne_zero j)]

/-- `finSuccEquiv` sends `rename Fin.succ f` to `Polynomial.C f`. -/
private theorem finSuccEquiv_rename_succ {n : ℕ} (f : MvPolynomial (Fin n) L) :
    finSuccEquiv L n (rename Fin.succ f) = Polynomial.C f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [finSuccEquiv_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j ih => simp only [map_mul, rename_X, finSuccEquiv_X_succ, ih]

/-- **Rational constant theorem**: over a characteristic-zero field `L`, if `P, Q : MvPolynomial
(Fin n) L` with `P ≠ 0` satisfy `P * pderiv i Q = Q * pderiv i P` for every `i : Fin n`, then
`∃ c : L, Q = C c * P`. -/
theorem exists_eq_C_mul_of_forall_pderiv_eq [CharZero L] :
    ∀ {n : ℕ} {P Q : MvPolynomial (Fin n) L}, P ≠ 0 →
      (∀ i : Fin n, P * pderiv i Q = Q * pderiv i P) →
      ∃ c : L, Q = C c * P
  | 0, P, Q, hP, _ => by
    have hP0 : P = C (P.coeff 0) := by
      ext m; rw [coeff_C, ite_eq_left (Subsingleton.elim 0 m), Subsingleton.elim m 0]
    have hQ0 : Q = C (Q.coeff 0) := by
      ext m; rw [coeff_C, ite_eq_left (Subsingleton.elim 0 m), Subsingleton.elim m 0]
    have hp0 : P.coeff 0 ≠ 0 := fun h0 ↦ hP (by rw [hP0, h0, map_zero])
    refine ⟨Q.coeff 0 / P.coeff 0, ?_⟩
    calc
      Q = C (Q.coeff 0) := hQ0
      _ = C (Q.coeff 0 / P.coeff 0 * P.coeff 0) := by rw [div_mul_cancel₀ _ hp0]
      _ = C (Q.coeff 0 / P.coeff 0) * C (P.coeff 0) := map_mul C _ _
      _ = C (Q.coeff 0 / P.coeff 0) * P := by rw [← hP0]
  | n + 1, P, Q, hP, hderiv => by
    set A := MvPolynomial (Fin n) L
    set F := FractionRing A
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap L F).injective
    have hinjAF : Function.Injective (algebraMap A F) := IsFractionRing.injective A F
    have hinjPF : Function.Injective (Polynomial.map (algebraMap A F)) :=
      Polynomial.map_injective (algebraMap A F) hinjAF
    set pF : Polynomial F := (finSuccEquiv L n P).map (algebraMap A F)
    set qF : Polynomial F := (finSuccEquiv L n Q).map (algebraMap A F)
    have hpF0 : pF ≠ 0 := by
      intro h0
      have h1 : finSuccEquiv L n P = 0 := hinjPF (by simpa [pF] using h0)
      exact hP ((finSuccEquiv L n).injective (by simpa using h1))
    have hderivF : pF * Polynomial.derivative qF = qF * Polynomial.derivative pF := by
      have h0 := congrArg (fun R ↦ (finSuccEquiv L n R).map (algebraMap A F)) (hderiv 0)
      simp only [map_mul, Polynomial.map_mul, finSuccEquiv_pderiv_zero,
        ← Polynomial.derivative_map] at h0
      exact h0
    obtain ⟨a, ha⟩ := poly_exists_eq_C_mul_of_deriv_eq hpF0 hderivF
    obtain ⟨⟨b, ⟨a₀, ha₀_mem⟩⟩, ha_eq⟩ := IsLocalization.surj (nonZeroDivisors A) a
    have ha₀ : a₀ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ha₀_mem
    have hCmul : Polynomial.C (algebraMap A F a₀) * qF = Polynomial.C (algebraMap A F b) * pF := by
      rw [ha, ← mul_assoc, ← Polynomial.C_mul, mul_comm (algebraMap A F a₀) a, ha_eq]
    have hfin : Polynomial.C a₀ * finSuccEquiv L n Q = Polynomial.C b * finSuccEquiv L n P := by
      apply hinjPF
      simpa only [Polynomial.map_mul, Polynomial.map_C] using hCmul
    have hPQ : rename Fin.succ a₀ * Q = rename Fin.succ b * P := by
      apply (finSuccEquiv L n).injective
      simpa only [map_mul, finSuccEquiv_rename_succ] using hfin
    have hab_deriv : ∀ j : Fin n, a₀ * pderiv j b = b * pderiv j a₀ := fun j ↦ by
      have hpd := congrArg (pderiv j.succ) hPQ
      simp only [pderiv_mul, pderiv_rename (Fin.succ_injective n)] at hpd
      have hmul : rename Fin.succ (a₀ * pderiv j b - b * pderiv j a₀) * P ^ 2 = 0 := by
        rw [map_sub, map_mul, map_mul]
        have hj := hderiv j.succ
        linear_combination -rename Fin.succ a₀ * P * hpd +
          rename Fin.succ a₀ * rename Fin.succ a₀ * hj +
          rename Fin.succ (pderiv j a₀) * P * hPQ +
          rename Fin.succ a₀ * pderiv j.succ P * hPQ
      have hzero : rename Fin.succ (a₀ * pderiv j b - b * pderiv j a₀) = 0 :=
        (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 hP)
      exact sub_eq_zero.mp ((rename_injective Fin.succ (Fin.succ_injective n)) (by simpa using hzero))
    obtain ⟨c, hc⟩ := exists_eq_C_mul_of_forall_pderiv_eq ha₀ hab_deriv
    refine ⟨c, ?_⟩
    have ha₀' : rename Fin.succ a₀ ≠ 0 := fun h0 ↦
      ha₀ ((rename_injective Fin.succ (Fin.succ_injective n)) (by simpa using h0))
    apply mul_left_cancel₀ ha₀'
    rw [hPQ, hc, map_mul, rename_C]
    ring

end RationalConstant

/-! ## 3. Polynomial and rational chain rules in the source function field -/

section ChainRule

variable {L : Type*} [Field L]

/-- Polynomial chain rule: `∂_k (P(W)) = ∑ i, (∂_i P)(W) * ∂_k (W i)`. -/
theorem pderiv_aeval_chain {n m : ℕ} (W : Fin n → MvPolynomial (Fin m) L)
    (P : MvPolynomial (Fin n) L) (k : Fin m) :
    pderiv k (aeval W P) = ∑ i : Fin n, aeval W (pderiv i P) * pderiv k (W i) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j ih =>
    rw [map_mul, aeval_X, pderiv_mul, ih, Finset.sum_mul]
    have hrhs : (∑ i : Fin n, aeval W (pderiv i (p * X j)) * pderiv k (W i)) =
        (∑ i : Fin n, aeval W (pderiv i p) * pderiv k (W i) * W j) +
        (∑ i : Fin n, aeval W p * aeval W (pderiv i (X j : MvPolynomial (Fin n) L)) *
          pderiv k (W i)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pderiv_mul, map_add, map_mul, map_mul, aeval_X]
      ring
    rw [hrhs]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [pderiv_X_of_ne (Ne.symm hij)]
    · intro hnot
      exact absurd (Finset.mem_univ j) hnot

/-- The pulled-back partial derivative covector `v_i = ((P ∂_i Q - Q ∂_i P)(W)) / (P(W))²`
in `RatFn (Fin m) L`. -/
def pullbackDerivVec {n m : ℕ} (W : Fin n → MvPolynomial (Fin m) L)
    (P Q : MvPolynomial (Fin n) L) (i : Fin n) : RatFn (Fin m) L :=
  algebraMap (MvPolynomial (Fin m) L) (RatFn (Fin m) L)
      (aeval W (P * pderiv i Q - Q * pderiv i P)) /
    (algebraMap (MvPolynomial (Fin m) L) (RatFn (Fin m) L) (aeval W P)) ^ 2

/-- **Rational chain rule** in `RatFn (Fin m) L`:
`∂_k (Q(W) / P(W)) = ∑ i, pullbackDerivVec W P Q i * ∂_k (W i)`. -/
theorem ratDeriv_aeval_ratio_chain {n m : ℕ} (W : Fin n → MvPolynomial (Fin m) L)
    {P Q : MvPolynomial (Fin n) L} (hPW : aeval W P ≠ 0) (k : Fin m) :
    ratDeriv k (ratio (aeval W Q) (aeval W P)) =
      ∑ i : Fin n, pullbackDerivVec W P Q i *
        algebraMap (MvPolynomial (Fin m) L) (RatFn (Fin m) L) (pderiv k (W i)) := by
  rw [ratio, ratDeriv, fracDeriv_div _ _ _ hPW, pderiv_aeval_chain W Q k, pderiv_aeval_chain W P k]
  simp only [pullbackDerivVec, div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  simp only [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, map_sub, map_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end ChainRule

/-! ## 4. General differential criterion (37.2) and specialization certificates -/

section DiffCriterion

variable {L : Type*} [Field L]

/-- The `(k · m) × ((k + 1) · n)` block difference matrix `M` of (37.2) over `MvPolynomial (Fin m) L`:
acting on `v : Fin (k + 1) × Fin n → F`, block `(l, j)` computes `(J_{l+1}^T v_{l+1} - J_0^T v_0)_j`. -/
def blockDiffMatrix {k n m : ℕ} (W : Fin (k + 1) → Fin n → MvPolynomial (Fin m) L) :
    Matrix (Fin k × Fin m) (Fin (k + 1) × Fin n) (MvPolynomial (Fin m) L) :=
  Matrix.of fun r c ↦
    if c.1 = r.1.succ then pderiv r.2 (W r.1.succ c.2)
    else if c.1 = 0 then -pderiv r.2 (W 0 c.2)
    else 0

/-- Action of `blockDiffMatrix W` over `RatFn (Fin m) L`:
`(M *ᵥ v) (l, j) = ∑ i, ∂_j(W (l+1) i) * v (l+1, i) - ∑ i, ∂_j(W 0 i) * v (0, i)`. -/
theorem blockDiffMatrix_mulVec {k n m : ℕ} (W : Fin (k + 1) → Fin n → MvPolynomial (Fin m) L)
    (v : Fin (k + 1) × Fin n → RatFn (Fin m) L) (l : Fin k) (j : Fin m) :
    ((blockDiffMatrix W).map (algebraMap (MvPolynomial (Fin m) L) (RatFn (Fin m) L))).mulVec v
        (l, j) =
      (∑ i : Fin n, algebraMap (MvPolynomial (Fin m) L) (RatFn (Fin m) L)
          (pderiv j (W l.succ i)) * v (l.succ, i)) -
      (∑ i : Fin n, algebraMap (MvPolynomial (Fin m) L) (RatFn (Fin m) L)
          (pderiv j (W 0 i)) * v (0, i)) := by
  set ι := algebraMap (MvPolynomial (Fin m) L) (RatFn (Fin m) L)
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ]
  have hzero : (∑ i : Fin n, ι (blockDiffMatrix W (l, j) (0, i)) * v (0, i)) =
      -(∑ i : Fin n, ι (pderiv j (W 0 i)) * v (0, i)) := by
    simp [blockDiffMatrix, (Fin.succ_ne_zero l).symm, Finset.sum_neg_distrib]
  have hsucc : ∀ r : Fin k,
      (∑ i : Fin n, ι (blockDiffMatrix W (l, j) (r.succ, i)) * v (r.succ, i)) =
        if r = l then ∑ i : Fin n, ι (pderiv j (W l.succ i)) * v (l.succ, i) else 0 := fun r ↦ by
    by_cases hrl : r = l
    · subst hrl; simp [blockDiffMatrix]
    · simp [blockDiffMatrix, hrl, (Fin.succ_injective k).ne hrl, Fin.succ_ne_zero]
  simp only [Matrix.map_apply]
  rw [hzero]
  simp_rw [hsucc]
  rw [Finset.sum_ite_eq' Finset.univ l, ite_eq_left (Finset.mem_univ l)]
  ring

/-- **Differential criterion (§37.1)**: if `W : Fin (k + 1) → Fin n → MvPolynomial (Fin m) L`
over a characteristic-zero field `L` has dominant `W l` (`aeval (W l)` injective) and the block
difference matrix `blockDiffMatrix W` is injective on covectors over `RatFn (Fin m) L`, then
`CommonRatInvariantRigidFrac (L := L) W` holds. -/
theorem commonRatInvariantRigidFrac_of_mulVec_injective [CharZero L] {k n m : ℕ}
    (W : Fin (k + 1) → Fin n → MvPolynomial (Fin m) L)
    (hdom : ∀ l : Fin (k + 1),
      Function.Injective (aeval (W l) : MvPolynomial (Fin n) L →ₐ[L] MvPolynomial (Fin m) L))
    (hinj : Function.Injective
      (((blockDiffMatrix W).map
        (algebraMap (MvPolynomial (Fin m) L) (RatFn (Fin m) L))).mulVec)) :
    CommonRatInvariantRigidFrac (L := L) W := by
  intro P Q hP hfrac
  have hPW : ∀ l : Fin (k + 1), aeval (W l) P ≠ 0 := fun l h0 ↦
    hP (hdom l (by rw [h0, map_zero]))
  set v : Fin (k + 1) × Fin n → RatFn (Fin m) L :=
    fun c ↦ pullbackDerivVec (W c.1) P Q c.2
  have hMv : ((blockDiffMatrix W).map
      (algebraMap (MvPolynomial (Fin m) L) (RatFn (Fin m) L))).mulVec v = 0 := by
    funext ⟨l, j⟩
    rw [blockDiffMatrix_mulVec]
    have hl := ratDeriv_aeval_ratio_chain (Q := Q) (W l.succ) (hPW l.succ) j
    have h0 := ratDeriv_aeval_ratio_chain (Q := Q) (W 0) (hPW 0) j
    have heq : ratio (aeval (W l.succ) Q) (aeval (W l.succ) P) =
        ratio (aeval (W 0) Q) (aeval (W 0) P) := hfrac l.succ 0
    have hd : ratDeriv j (ratio (aeval (W l.succ) Q) (aeval (W l.succ) P)) =
        ratDeriv j (ratio (aeval (W 0) Q) (aeval (W 0) P)) := congrArg (ratDeriv j) heq
    rw [hl, h0] at hd
    have hcomm : ∀ r : Fin (k + 1),
        (∑ i : Fin n, algebraMap (MvPolynomial (Fin m) L) (RatFn (Fin m) L)
            (pderiv j (W r i)) * v (r, i)) =
          ∑ i : Fin n, pullbackDerivVec (W r) P Q i *
            algebraMap (MvPolynomial (Fin m) L) (RatFn (Fin m) L) (pderiv j (W r i)) :=
      fun r ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hcomm l.succ, hcomm 0, hd, sub_self]
    rfl
  have hv0 : v = 0 := hinj (by rw [hMv, Matrix.mulVec_zero])
  have hpd : ∀ i : Fin n, P * pderiv i Q = Q * pderiv i P := fun i ↦ by
    have hvi : pullbackDerivVec (W 0) P Q i = 0 := congrFun hv0 (0, i)
    unfold pullbackDerivVec at hvi
    have hden : (algebraMap (MvPolynomial (Fin m) L) (RatFn (Fin m) L) (aeval (W 0) P)) ^ 2 ≠ 0 :=
      pow_ne_zero 2 ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (hPW 0))
    have hnum : algebraMap (MvPolynomial (Fin m) L) (RatFn (Fin m) L)
        (aeval (W 0) (P * pderiv i Q - Q * pderiv i P)) = 0 :=
      (div_eq_zero_iff.mp hvi).resolve_right hden
    have hnum' : aeval (W 0) (P * pderiv i Q - Q * pderiv i P) = 0 :=
      (IsFractionRing.injective (MvPolynomial (Fin m) L) (RatFn (Fin m) L))
        (by rw [hnum, map_zero])
    exact sub_eq_zero.mp (hdom 0 (by simpa using hnum'))
  exact exists_eq_C_mul_of_forall_pderiv_eq hP hpd

/-- **Specialization certificate bridge (§37.2)**: if a polynomial matrix `M : Matrix α β
(MvPolynomial (Fin m) L)` admits a left inverse modulo a nonzero scalar `d ≠ 0` at a single
point `z : Fin m → L` (`Lmat * M.map (eval z) = d • 1`), then `M` is injective on vectors over
the source function field `RatFn (Fin m) L`. -/
theorem mulVec_injective_of_leftInverse_eval {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] {m : ℕ}
    (M : Matrix α β (MvPolynomial (Fin m) L)) (z : Fin m → L)
    (Lmat : Matrix β α L) {d : L} (hd : d ≠ 0)
    (hinv : Lmat * M.map (MvPolynomial.eval z) = d • (1 : Matrix β β L)) :
    Function.Injective
      ((M.map (algebraMap (MvPolynomial (Fin m) L) (RatFn (Fin m) L))).mulVec) := by
  let ι := algebraMap (MvPolynomial (Fin m) L) (RatFn (Fin m) L)
  let Lpoly : Matrix β α (MvPolynomial (Fin m) L) := Lmat.map C
  let Pmat : Matrix β β (MvPolynomial (Fin m) L) := Lpoly * M
  have hPmap : Pmat.map (MvPolynomial.eval z) = d • (1 : Matrix β β L) := by
    have hmul : (Lpoly * M).map (MvPolynomial.eval z) =
        Lpoly.map (MvPolynomial.eval z) * M.map (MvPolynomial.eval z) := by
      ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
    have hL : Lpoly.map (MvPolynomial.eval z) = Lmat := by
      ext i j; simp [Lpoly]
    rw [hmul, hL, hinv]
  have hdet_ne : Pmat.det ≠ 0 := by
    intro h0
    have hev : MvPolynomial.eval z Pmat.det = 0 := by rw [h0, map_zero]
    rw [RingHom.map_det, show (MvPolynomial.eval z).mapMatrix Pmat =
        Pmat.map (MvPolynomial.eval z) from rfl,
      hPmap, Matrix.det_smul, Matrix.det_one, mul_one] at hev
    exact pow_ne_zero _ hd hev
  have hdetF : (Pmat.map ι).det ≠ 0 := by
    have : (Pmat.map ι).det = ι Pmat.det := (RingHom.map_det ι Pmat).symm
    rw [this]
    exact (map_ne_zero_iff ι (IsFractionRing.injective (MvPolynomial (Fin m) L) (RatFn (Fin m) L))).mpr hdet_ne
  have hPunit : IsUnit (Pmat.map ι) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdetF)
  intro x y hxy
  have hmulF : Pmat.map ι = Lpoly.map ι * M.map ι := by
    ext i j; simp [Pmat, Matrix.mul_apply, map_sum, map_mul]
  have hPx : (Pmat.map ι).mulVec x = (Pmat.map ι).mulVec y := by
    rw [hmulF, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]
  obtain ⟨U, hU⟩ := hPunit
  have h1 : ((U⁻¹ : (Matrix β β (RatFn (Fin m) L))ˣ) : Matrix β β (RatFn (Fin m) L)).mulVec
        ((Pmat.map ι).mulVec x) =
      ((U⁻¹ : (Matrix β β (RatFn (Fin m) L))ˣ) : Matrix β β (RatFn (Fin m) L)).mulVec
        ((Pmat.map ι).mulVec y) :=
    congrArg _ hPx
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hU, Units.inv_mul,
    Matrix.one_mulVec, Matrix.one_mulVec] at h1
  exact h1

end DiffCriterion

/-! ## 5. Exact Hessian maps (37.1) and the exceptional `J` cocycle (§37.3) -/

section HessianMaps

variable {L : Type*} [CommRing L]

/-- The bilinear lower-output form `N(u, v, w; E, F, H)` of (37.1). -/
def hessianN (a b c d : L) (u v w E F H : MvPolynomial (Fin 10) L) : MvPolynomial (Fin 10) L :=
  C a * (u - w) * (E - H) + C b * (u - w) * (F - H) +
    C c * (v - w) * (E - H) + C d * (v - w) * (F - H)

/-- The four ordered weighted upper maps `W₁, W₂, W₃, W₄ : Fin 7 → MvPolynomial (Fin 10) L`
of (37.1) in variables `(s₁, s₂, s₃, s₄, e, f, g, h, i, j)`. -/
def hessianW (a b c d : L) : Fin 4 → Fin 7 → MvPolynomial (Fin 10) L :=
  let s1 : MvPolynomial (Fin 10) L := X 0
  let s2 : MvPolynomial (Fin 10) L := X 1
  let s3 : MvPolynomial (Fin 10) L := X 2
  let s4 : MvPolynomial (Fin 10) L := X 3
  let e : MvPolynomial (Fin 10) L := X 4
  let f : MvPolynomial (Fin 10) L := X 5
  let g : MvPolynomial (Fin 10) L := X 6
  let h : MvPolynomial (Fin 10) L := X 7
  let i : MvPolynomial (Fin 10) L := X 8
  let j : MvPolynomial (Fin 10) L := X 9
  let P := hessianN a b c d s1 s2 s3 e f h
  let Q := hessianN a b c d s1 s2 s4 e g i
  let R := hessianN a b c d s1 s3 s4 f g j
  let S := hessianN a b c d s2 s3 s4 h i j
  ![![s1, e, f, g, P, Q, R],
    ![s2, e, h, i, P, Q, S],
    ![s3, f, h, j, P, R, S],
    ![s4, g, i, j, Q, R, S]]

/-- **Universal cocycle identity (37.6)**: for `K = J = (-1, 1; 1, 0)`, the four lower quadratic
values satisfy `P - Q + R - S = 0` identically. -/
theorem hessianJ_cocycle :
    hessianW (-1 : L) 1 1 0 0 4 - hessianW (-1 : L) 1 1 0 0 5 +
      hessianW (-1 : L) 1 1 0 0 6 - hessianW (-1 : L) 1 1 0 1 6 = 0 := by
  simp only [hessianW, hessianN, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    map_neg, map_one, map_zero]
  ring

end HessianMaps

/-! ## 6. Exceptional `J` cocycle same-function rigidity (§37.3, equation (37.7)) -/

section CocycleRigidity

variable {L : Type*} [Field L] [CharZero L]

/-- Over a characteristic-zero field `E`, a polynomial `f : Polynomial E` invariant under a nonzero
translation `X ↦ X + a` is constant. -/
theorem poly_eq_C_of_comp_X_add_C_eq {E : Type*} [Field E] [CharZero E]
    {f : Polynomial E} {a : E} (ha : a ≠ 0)
    (h : f.comp (Polynomial.X + Polynomial.C a) = f) :
    f = Polynomial.C (f.eval 0) := by
  classical
  have heval : ∀ n : ℕ, f.eval ((n : E) * a) = f.eval 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep := congrArg (fun p : Polynomial E ↦ p.eval ((n : E) * a)) h
      rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hstep
      have hcast : (((n + 1 : ℕ) : E) * a) = (n : E) * a + a := by push_cast; ring
      rw [hcast, hstep, ih]
  set g : Polynomial E := f - Polynomial.C (f.eval 0)
  have hg0 : g = 0 := by
    by_contra hne
    have hinf : Set.Infinite {x : E | g.IsRoot x} := by
      refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (n : E) * a) ?_ ?_
      · intro n₁ n₂ h12
        exact Nat.cast_injective (mul_right_cancel₀ ha h12)
      · intro n
        simp [Polynomial.IsRoot.def, g, heval n]
    exact hinf (g.roots.toFinset.finite_toSet.subset fun x hx ↦ by
      simp [Polynomial.mem_roots hne]; exact hx)
  exact sub_eq_zero.mp hg0

/-- **Periodic univariate rational function theorem (§37.3)**: over a characteristic-zero field `E`,
if `p, q : Polynomial E` (`p ≠ 0`) and `a ≠ 0` satisfy `q(X + a) * p(X) = q(X) * p(X + a)`, then
`∃ c : E, q = Polynomial.C c * p`. -/
theorem poly_exists_eq_C_mul_of_periodic {E : Type*} [Field E] [CharZero E]
    {p q : Polynomial E} {a : E} (hp : p ≠ 0) (ha : a ≠ 0)
    (h : q.comp (Polynomial.X + Polynomial.C a) * p =
      q * p.comp (Polynomial.X + Polynomial.C a)) :
    ∃ c : E, q = Polynomial.C c * p := by
  classical
  set τ : Polynomial E →+* Polynomial E := (Polynomial.aeval (Polynomial.X + Polynomial.C a)).toRingHom
  have hτ_eq : ∀ f : Polynomial E, τ f = f.comp (Polynomial.X + Polynomial.C a) := fun f ↦ by
    induction f using Polynomial.induction_on' with
    | add r s hr hs => simp only [map_add, Polynomial.add_comp, hr, hs]
    | monomial k c =>
      change Polynomial.aeval (Polynomial.X + Polynomial.C a) (Polynomial.monomial k c) = _
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
        Polynomial.X_comp]
      rfl
  have hτ_inj : Function.Injective τ := by
    intro f₁ f₂ h12
    have hback := congrArg (Polynomial.aeval (Polynomial.X - Polynomial.C a)) h12
    have hcomp_id : ∀ f : Polynomial E,
        Polynomial.aeval (Polynomial.X - Polynomial.C a) (τ f) = f := fun f ↦ by
      rw [hτ_eq]
      induction f using Polynomial.induction_on' with
      | add r s hr hs => simp only [Polynomial.add_comp, map_add, hr, hs]
      | monomial k c =>
        simp [Polynomial.monomial_comp, sub_add_cancel, Polynomial.C_mul_X_pow_eq_monomial]
    rwa [hcomp_id, hcomp_id] at hback
  let d := EuclideanDomain.gcd p q
  obtain ⟨p₁, hp₁⟩ : d ∣ p := EuclideanDomain.gcd_dvd_left p q
  obtain ⟨q₁, hq₁⟩ : d ∣ q := EuclideanDomain.gcd_dvd_right p q
  have hd0 : d ≠ 0 := fun h0 ↦ hp (by rw [hp₁, h0, zero_mul])
  have hp₁0 : p₁ ≠ 0 := fun h0 ↦ hp (by rw [hp₁, h0, mul_zero])
  have hτd0 : τ d ≠ 0 := fun h0 ↦ hd0 (hτ_inj (by rw [h0, map_zero]))
  have hrel : IsRelPrime p₁ q₁ := by
    intro g hgp hgq
    have hdg : d * g ∣ d :=
      EuclideanDomain.dvd_gcd (hp₁ ▸ mul_dvd_mul_left d hgp) (hq₁ ▸ mul_dvd_mul_left d hgq)
    obtain ⟨u, hu⟩ := hdg
    exact isUnit_iff_exists_inv.mpr ⟨u, mul_left_cancel₀ hd0 (by linear_combination -hu)⟩
  have hper₁ : τ q₁ * p₁ = q₁ * τ p₁ := by
    have h' : τ (d * q₁) * (d * p₁) = (d * q₁) * τ (d * p₁) := by
      rw [hτ_eq, hτ_eq, ← hp₁, ← hq₁]; exact h
    rw [map_mul, map_mul] at h'
    have h2 : (d * τ d) * (τ q₁ * p₁ - q₁ * τ p₁) = 0 := by linear_combination h'
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (mul_ne_zero hd0 hτd0))
  have hp₁_dvd : p₁ ∣ τ p₁ := hrel.dvd_of_dvd_mul_left ⟨τ q₁, by rw [← hper₁, mul_comm]⟩
  obtain ⟨u, hu⟩ := hp₁_dvd
  have hdeg_τ : (τ p₁).natDegree = p₁.natDegree := by
    rw [hτ_eq, Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
  have hτp₁0 : τ p₁ ≠ 0 := fun h0 ↦ hp₁0 (hτ_inj (by rw [h0, map_zero]))
  have hu0 : u ≠ 0 := fun h0 ↦ hτp₁0 (by rw [hu, h0, mul_zero])
  have hdeg_u : u.natDegree = 0 := by
    have hmul := Polynomial.natDegree_mul hp₁0 hu0
    rw [← hu, hdeg_τ] at hmul
    omega
  have huC : u = Polynomial.C (u.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg_u
  have hlc_τ : (τ p₁).leadingCoeff = p₁.leadingCoeff := by
    rw [hτ_eq, Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; omega)]
    simp [Polynomial.leadingCoeff_X_add_C]
  have hu1 : u.coeff 0 = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hu
    rw [hlc_τ, huC, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C] at hlc
    exact mul_left_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp₁0) (by linear_combination -hlc)
  have hτp₁_eq : p₁.comp (Polynomial.X + Polynomial.C a) = p₁ := by
    rw [← hτ_eq, hu, huC, hu1, map_one, mul_one]
  have hp₁C : p₁ = Polynomial.C (p₁.eval 0) := poly_eq_C_of_comp_X_add_C_eq ha hτp₁_eq
  have hτq₁_eq : q₁.comp (Polynomial.X + Polynomial.C a) = q₁ := by
    rw [hτ_eq, hτ_eq, hτp₁_eq] at hper₁
    exact mul_right_cancel₀ hp₁0 hper₁
  have hq₁C : q₁ = Polynomial.C (q₁.eval 0) := poly_eq_C_of_comp_X_add_C_eq ha hτq₁_eq
  have hp₁ev0 : p₁.eval 0 ≠ 0 := fun h0 ↦ hp₁0 (by rw [hp₁C, h0, map_zero])
  refine ⟨q₁.eval 0 / p₁.eval 0, ?_⟩
  have hc : Polynomial.C (q₁.eval 0 / p₁.eval 0) * Polynomial.C (p₁.eval 0) =
      Polynomial.C (q₁.eval 0) := by
    rw [← map_mul, div_mul_cancel₀ _ hp₁ev0]
  calc
    q = d * q₁ := hq₁
    _ = d * Polynomial.C (q₁.eval 0) := by conv_lhs => rw [hq₁C]
    _ = d * (Polynomial.C (q₁.eval 0 / p₁.eval 0) * Polynomial.C (p₁.eval 0)) := by rw [hc]
    _ = Polynomial.C (q₁.eval 0 / p₁.eval 0) * (d * Polynomial.C (p₁.eval 0)) := by ring
    _ = Polynomial.C (q₁.eval 0 / p₁.eval 0) * (d * p₁) := by conv_rhs => rw [hp₁C]; simp
    _ = Polynomial.C (q₁.eval 0 / p₁.eval 0) * p := by rw [← hp₁]

/-- Step 1 of `cocycle_same_function_rigid`: periodicity in `X 2` with nonzero period `X 0 - X 1`
yields `a₀, b : MvPolynomial (Fin 2) L` with `a₀ ≠ 0` and
`rename Fin.castSucc a₀ * Q = rename Fin.castSucc b * P`. -/
private theorem cocycle_step1_elim_X2 {P Q : MvPolynomial (Fin 3) L} (hP : P ≠ 0)
    (h1 : aeval ![X 0, X 1, X 0 - X 1 + X 2] Q * P =
      Q * aeval ![X 0, X 1, X 0 - X 1 + X 2] P) :
    ∃ a₀ b : MvPolynomial (Fin 2) L, a₀ ≠ 0 ∧
      rename Fin.castSucc a₀ * Q = rename Fin.castSucc b * P := by
  set sw : Fin 3 ≃ Fin 3 := Equiv.swap 0 2
  set A := MvPolynomial (Fin 2) L
  set E := FractionRing A
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  have hinjAE : Function.Injective (algebraMap A E) := IsFractionRing.injective A E
  have hinjPE : Function.Injective (Polynomial.map (algebraMap A E)) :=
    Polynomial.map_injective (algebraMap A E) hinjAE
  let φ : MvPolynomial (Fin 3) L → Polynomial E :=
    fun R ↦ (finSuccEquiv L 2 (rename sw R)).map (algebraMap A E)
  have hφ_add : ∀ r s, φ (r + s) = φ r + φ s := fun r s ↦ by
    simp only [φ, map_add, Polynomial.map_add]
  have hφ_mul : ∀ r s, φ (r * s) = φ r * φ s := fun r s ↦ by
    simp only [φ, map_mul, Polynomial.map_mul]
  have hφ_zero : φ 0 = 0 := by simp [φ]
  have hφ_inj : Function.Injective φ :=
    hinjPE.comp ((finSuccEquiv L 2).injective.comp (rename_injective sw sw.injective))
  set a : E := algebraMap A E (X 1 - X 0)
  have ha0 : a ≠ 0 := by
    intro h0
    have h10 : (X 1 - X 0 : MvPolynomial (Fin 2) L) = 0 := hinjAE (by simpa [a] using h0)
    have hev := congrArg (MvPolynomial.eval ![0, (1 : L)]) h10
    simp at hev
  have hφ_X0 : φ (X 0) = Polynomial.C (algebraMap A E (X 1)) := by
    change (finSuccEquiv L 2 (rename sw (X 0))).map (algebraMap A E) = _
    rw [rename_X, show sw 0 = Fin.succ (1 : Fin 2) by decide, finSuccEquiv_X_succ, Polynomial.map_C]
  have hφ_X1 : φ (X 1) = Polynomial.C (algebraMap A E (X 0)) := by
    change (finSuccEquiv L 2 (rename sw (X 1))).map (algebraMap A E) = _
    rw [rename_X, show sw 1 = Fin.succ (0 : Fin 2) by decide, finSuccEquiv_X_succ, Polynomial.map_C]
  have hφ_X2 : φ (X 2) = Polynomial.X := by
    change (finSuccEquiv L 2 (rename sw (X 2))).map (algebraMap A E) = _
    rw [rename_X, show sw 2 = (0 : Fin 3) by decide, finSuccEquiv_X_zero, Polynomial.map_X]
  have hφ_shift : ∀ R : MvPolynomial (Fin 3) L,
      φ (aeval ![X 0, X 1, X 0 - X 1 + X 2] R) =
        (φ R).comp (Polynomial.X + Polynomial.C a) := fun R ↦ by
    induction R using MvPolynomial.induction_on with
    | C c =>
      simp only [algHom_C]
      change (finSuccEquiv L 2 (rename sw (C c))).map (algebraMap A E) =
        ((finSuccEquiv L 2 (rename sw (C c))).map (algebraMap A E)).comp _
      simp [finSuccEquiv_apply]
    | add r s hr hs =>
      rw [map_add, hφ_add, hφ_add, Polynomial.add_comp, hr, hs]
    | mul_X r i ih =>
      rw [map_mul, hφ_mul, hφ_mul, Polynomial.mul_comp, ih]
      have hXi : φ (aeval ![X 0, X 1, X 0 - X 1 + X 2] (X i : MvPolynomial (Fin 3) L)) =
          (φ (X i)).comp (Polynomial.X + Polynomial.C a) := by
        fin_cases i
        · rw [aeval_X]
          change φ (X 0) = (φ (X 0)).comp _
          rw [hφ_X0, Polynomial.C_comp]
        · rw [aeval_X]
          change φ (X 1) = (φ (X 1)).comp _
          rw [hφ_X1, Polynomial.C_comp]
        · rw [aeval_X]
          change φ (X 0 - X 1 + X 2) = (φ (X 2)).comp (Polynomial.X + Polynomial.C a)
          have hsub : φ (X 0 - X 1) = φ (X 0) - φ (X 1) := by
            simp only [φ, map_sub, Polynomial.map_sub]
          rw [hφ_add, hsub, hφ_X0, hφ_X1, hφ_X2, Polynomial.X_comp]
          simp only [a, map_sub]
          ring
      rw [hXi]
  have hφP0 : φ P ≠ 0 := fun h0 ↦ hP (hφ_inj (by rw [h0, hφ_zero]))
  have hper : (φ Q).comp (Polynomial.X + Polynomial.C a) * φ P =
      φ Q * (φ P).comp (Polynomial.X + Polynomial.C a) := by
    have := congrArg φ h1
    simpa only [hφ_mul, hφ_shift] using this
  obtain ⟨u, hu⟩ := poly_exists_eq_C_mul_of_periodic hφP0 ha0 hper
  obtain ⟨⟨b₁, ⟨a₁, ha₁_mem⟩⟩, hu_eq⟩ := IsLocalization.surj (nonZeroDivisors A) u
  have ha₁ : a₁ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ha₁_mem
  have hCmul : Polynomial.C (algebraMap A E a₁) * φ Q = Polynomial.C (algebraMap A E b₁) * φ P := by
    rw [hu, ← mul_assoc, ← Polynomial.C_mul, mul_comm (algebraMap A E a₁) u, hu_eq]
  set swap01 : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  refine ⟨rename swap01 a₁, rename swap01 b₁, ?_, ?_⟩
  · exact fun h0 ↦ ha₁ ((rename_injective swap01 swap01.injective) (by simpa using h0))
  · have hφ_cast : ∀ f : MvPolynomial (Fin 2) L,
        φ (rename Fin.castSucc (rename swap01 f)) = Polynomial.C (algebraMap A E f) := fun f ↦ by
      have hcomp : (sw : Fin 3 → Fin 3) ∘ Fin.castSucc ∘ (swap01 : Fin 2 → Fin 2) = Fin.succ := by
        funext i; fin_cases i <;> decide
      simp only [φ, rename_rename, hcomp, finSuccEquiv_rename_succ, Polynomial.map_C]
    apply hφ_inj
    rw [hφ_mul, hφ_mul, hφ_cast a₁, hφ_cast b₁]
    exact hCmul

omit [CharZero L] in
/-- Step 2 of `cocycle_same_function_rigid`: `H(P, Q) = H(P, R)` forces `∂₁(b / a₀) = 0`. -/
private theorem cocycle_step2_pderiv1 {P Q : MvPolynomial (Fin 3) L}
    {a₀ b : MvPolynomial (Fin 2) L} (hP : P ≠ 0) (ha₀ : a₀ ≠ 0)
    (hPQ : rename Fin.castSucc a₀ * Q = rename Fin.castSucc b * P)
    (h2 : aeval ![X 0, X 2, X 0 - X 1 + X 2] Q * P =
      Q * aeval ![X 0, X 2, X 0 - X 1 + X 2] P) :
    a₀ * pderiv 1 b = b * pderiv 1 a₀ := by
  have h2_inj : Function.Injective
      (aeval (R := L) (![X 0, X 2, X 0 - X 1 + X 2] : Fin 3 → MvPolynomial (Fin 3) L)) := by
    intro r₁ r₂ hr
    have hback := congrArg
      (aeval (R := L) (![X 0, X 0 + X 1 - X 2, X 1] : Fin 3 → MvPolynomial (Fin 3) L)) hr
    have hid : ∀ r : MvPolynomial (Fin 3) L,
        aeval (![X 0, X 0 + X 1 - X 2, X 1] : Fin 3 → MvPolynomial (Fin 3) L)
          (aeval (![X 0, X 2, X 0 - X 1 + X 2] : Fin 3 → MvPolynomial (Fin 3) L) r) = r := fun r ↦ by
      induction r using MvPolynomial.induction_on with
      | C c => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | mul_X x i ih =>
        rw [map_mul, map_mul, ih]
        congr 1
        fin_cases i <;> (simp; try ring)
    rwa [hid, hid] at hback
  have hP2 : aeval (![X 0, X 2, X 0 - X 1 + X 2] : Fin 3 → MvPolynomial (Fin 3) L) P ≠ 0 :=
    fun h0 ↦ hP (h2_inj (by rw [h0, map_zero]))
  have haeval2_cast : ∀ f : MvPolynomial (Fin 2) L,
      aeval (![X 0, X 2, X 0 - X 1 + X 2] : Fin 3 → MvPolynomial (Fin 3) L)
        (rename Fin.castSucc f) = rename (![0, 2] : Fin 2 → Fin 3) f := fun f ↦ by
    rw [aeval_rename, rename_eq_aeval]
    have hcomp : (![X 0, X 2, X 0 - X 1 + X 2] : Fin 3 → MvPolynomial (Fin 3) L) ∘ Fin.castSucc =
        X ∘ (![0, 2] : Fin 2 → Fin 3) := by
      funext i; fin_cases i <;> rfl
    rw [hcomp]
  have h2ab : rename (![0, 2] : Fin 2 → Fin 3) b * rename Fin.castSucc a₀ =
      rename Fin.castSucc b * rename (![0, 2] : Fin 2 → Fin 3) a₀ := by
    have hPQ2 := congrArg (aeval (![X 0, X 2, X 0 - X 1 + X 2] : Fin 3 → MvPolynomial (Fin 3) L)) hPQ
    rw [map_mul, map_mul, haeval2_cast, haeval2_cast] at hPQ2
    have hmul : (rename (![0, 2] : Fin 2 → Fin 3) b * rename Fin.castSucc a₀ -
        rename Fin.castSucc b * rename (![0, 2] : Fin 2 → Fin 3) a₀) *
        (P * aeval (![X 0, X 2, X 0 - X 1 + X 2] : Fin 3 → MvPolynomial (Fin 3) L) P) = 0 := by
      linear_combination -rename Fin.castSucc a₀ * P * hPQ2 +
        rename (![0, 2] : Fin 2 → Fin 3) a₀ * aeval ![X 0, X 2, X 0 - X 1 + X 2] P * hPQ +
        rename (![0, 2] : Fin 2 → Fin 3) a₀ * rename Fin.castSucc a₀ * h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (mul_ne_zero hP hP2))
  have h02_not1 : ∀ f : MvPolynomial (Fin 2) L,
      pderiv (1 : Fin 3) (rename (![0, 2] : Fin 2 → Fin 3) f) = 0 := fun f ↦ by
    refine pderiv_eq_zero_of_notMem_vars fun hm ↦ ?_
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (vars_rename _ f hm)
    fin_cases j <;> simp at hj
  have hpd := congrArg (pderiv (1 : Fin 3)) h2ab
  simp only [pderiv_mul, h02_not1, zero_mul, zero_add] at hpd
  have hcast1 : ∀ f : MvPolynomial (Fin 2) L,
      pderiv (1 : Fin 3) (rename Fin.castSucc f) = rename Fin.castSucc (pderiv 1 f) := fun f ↦
    pderiv_rename (Fin.castSucc_injective 2) 1 f
  rw [hcast1, hcast1] at hpd
  have hmul : rename (![0, 2] : Fin 2 → Fin 3) a₀ *
      rename Fin.castSucc (a₀ * pderiv 1 b - b * pderiv 1 a₀) = 0 := by
    rw [map_sub, map_mul, map_mul]
    linear_combination -rename Fin.castSucc a₀ * hpd + rename Fin.castSucc (pderiv 1 a₀) * h2ab
  have ha02 : rename (![0, 2] : Fin 2 → Fin 3) a₀ ≠ 0 := by
    have hinj02 : Function.Injective (![0, 2] : Fin 2 → Fin 3) := by decide
    intro h0; exact ha₀ ((rename_injective _ hinj02) (by simpa using h0))
  have hzero := (mul_eq_zero.mp hmul).resolve_left ha02
  exact sub_eq_zero.mp ((rename_injective Fin.castSucc (Fin.castSucc_injective 2)) (by simpa using hzero))

omit [CharZero L] in
/-- Step 3 of `cocycle_same_function_rigid`: `H(P, Q) = H(Q, R)` forces `∂₀(b / a₀) = 0`. -/
private theorem cocycle_step3_pderiv0 {P Q : MvPolynomial (Fin 3) L}
    {a₀ b : MvPolynomial (Fin 2) L} (hP : P ≠ 0) (ha₀ : a₀ ≠ 0)
    (hPQ : rename Fin.castSucc a₀ * Q = rename Fin.castSucc b * P)
    (h3 : aeval ![X 1, X 2, X 0 - X 1 + X 2] Q * P =
      Q * aeval ![X 1, X 2, X 0 - X 1 + X 2] P) :
    a₀ * pderiv 0 b = b * pderiv 0 a₀ := by
  have h3_inj : Function.Injective
      (aeval (R := L) (![X 1, X 2, X 0 - X 1 + X 2] : Fin 3 → MvPolynomial (Fin 3) L)) := by
    intro r₁ r₂ hr
    have hback := congrArg
      (aeval (R := L) (![X 2 + X 0 - X 1, X 0, X 1] : Fin 3 → MvPolynomial (Fin 3) L)) hr
    have hid : ∀ r : MvPolynomial (Fin 3) L,
        aeval (![X 2 + X 0 - X 1, X 0, X 1] : Fin 3 → MvPolynomial (Fin 3) L)
          (aeval (![X 1, X 2, X 0 - X 1 + X 2] : Fin 3 → MvPolynomial (Fin 3) L) r) = r := fun r ↦ by
      induction r using MvPolynomial.induction_on with
      | C c => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | mul_X x i ih =>
        rw [map_mul, map_mul, ih]
        congr 1
        fin_cases i <;> (simp; try ring)
    rwa [hid, hid] at hback
  have hP3 : aeval (![X 1, X 2, X 0 - X 1 + X 2] : Fin 3 → MvPolynomial (Fin 3) L) P ≠ 0 :=
    fun h0 ↦ hP (h3_inj (by rw [h0, map_zero]))
  have haeval3_cast : ∀ f : MvPolynomial (Fin 2) L,
      aeval (![X 1, X 2, X 0 - X 1 + X 2] : Fin 3 → MvPolynomial (Fin 3) L)
        (rename Fin.castSucc f) = rename (![1, 2] : Fin 2 → Fin 3) f := fun f ↦ by
    rw [aeval_rename, rename_eq_aeval]
    have hcomp : (![X 1, X 2, X 0 - X 1 + X 2] : Fin 3 → MvPolynomial (Fin 3) L) ∘ Fin.castSucc =
        X ∘ (![1, 2] : Fin 2 → Fin 3) := by
      funext i; fin_cases i <;> rfl
    rw [hcomp]
  have h3ab : rename (![1, 2] : Fin 2 → Fin 3) b * rename Fin.castSucc a₀ =
      rename Fin.castSucc b * rename (![1, 2] : Fin 2 → Fin 3) a₀ := by
    have hPQ3 := congrArg (aeval (![X 1, X 2, X 0 - X 1 + X 2] : Fin 3 → MvPolynomial (Fin 3) L)) hPQ
    rw [map_mul, map_mul, haeval3_cast, haeval3_cast] at hPQ3
    have hmul : (rename (![1, 2] : Fin 2 → Fin 3) b * rename Fin.castSucc a₀ -
        rename Fin.castSucc b * rename (![1, 2] : Fin 2 → Fin 3) a₀) *
        (P * aeval (![X 1, X 2, X 0 - X 1 + X 2] : Fin 3 → MvPolynomial (Fin 3) L) P) = 0 := by
      linear_combination -rename Fin.castSucc a₀ * P * hPQ3 +
        rename (![1, 2] : Fin 2 → Fin 3) a₀ * aeval ![X 1, X 2, X 0 - X 1 + X 2] P * hPQ +
        rename (![1, 2] : Fin 2 → Fin 3) a₀ * rename Fin.castSucc a₀ * h3
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (mul_ne_zero hP hP3))
  have h12_not0 : ∀ f : MvPolynomial (Fin 2) L,
      pderiv (0 : Fin 3) (rename (![1, 2] : Fin 2 → Fin 3) f) = 0 := fun f ↦ by
    refine pderiv_eq_zero_of_notMem_vars fun hm ↦ ?_
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (vars_rename _ f hm)
    fin_cases j <;> simp at hj
  have hpd := congrArg (pderiv (0 : Fin 3)) h3ab
  simp only [pderiv_mul, h12_not0, zero_mul, zero_add] at hpd
  have hcast0 : ∀ f : MvPolynomial (Fin 2) L,
      pderiv (0 : Fin 3) (rename Fin.castSucc f) = rename Fin.castSucc (pderiv 0 f) := fun f ↦
    pderiv_rename (Fin.castSucc_injective 2) 0 f
  rw [hcast0, hcast0] at hpd
  have hmul : rename (![1, 2] : Fin 2 → Fin 3) a₀ *
      rename Fin.castSucc (a₀ * pderiv 0 b - b * pderiv 0 a₀) = 0 := by
    rw [map_sub, map_mul, map_mul]
    linear_combination -rename Fin.castSucc a₀ * hpd + rename Fin.castSucc (pderiv 0 a₀) * h3ab
  have ha12 : rename (![1, 2] : Fin 2 → Fin 3) a₀ ≠ 0 := by
    have hinj12 : Function.Injective (![1, 2] : Fin 2 → Fin 3) := by decide
    intro h0; exact ha₀ ((rename_injective _ hinj12) (by simpa using h0))
  have hzero := (mul_eq_zero.mp hmul).resolve_left ha12
  exact sub_eq_zero.mp ((rename_injective Fin.castSucc (Fin.castSucc_injective 2)) (by simpa using hzero))

/-- **Exceptional `J` cocycle same-function rigidity (§37.3, equation (37.7))**:
over a characteristic-zero field `L`, if `P, Q : MvPolynomial (Fin 3) L` (`P ≠ 0`) represent a
rational function `H(P, Q, R) = Q / P` satisfying the three ordered same-function identities
`H(P, Q, R) = H(P, Q, P - Q + R) = H(P, R, P - Q + R) = H(Q, R, P - Q + R)` (in cleared form),
then `∃ c : L, Q = C c * P`. -/
theorem cocycle_same_function_rigid {P Q : MvPolynomial (Fin 3) L} (hP : P ≠ 0)
    (h1 : aeval ![X 0, X 1, X 0 - X 1 + X 2] Q * P =
      Q * aeval ![X 0, X 1, X 0 - X 1 + X 2] P)
    (h2 : aeval ![X 0, X 2, X 0 - X 1 + X 2] Q * P =
      Q * aeval ![X 0, X 2, X 0 - X 1 + X 2] P)
    (h3 : aeval ![X 1, X 2, X 0 - X 1 + X 2] Q * P =
      Q * aeval ![X 1, X 2, X 0 - X 1 + X 2] P) :
    ∃ c : L, Q = C c * P := by
  obtain ⟨a₀, b, ha₀, hPQ⟩ := cocycle_step1_elim_X2 hP h1
  have hpderiv1 := cocycle_step2_pderiv1 hP ha₀ hPQ h2
  have hpderiv0 := cocycle_step3_pderiv0 hP ha₀ hPQ h3
  obtain ⟨c, hc⟩ := exists_eq_C_mul_of_forall_pderiv_eq ha₀ fun i ↦ by
    fin_cases i
    · exact hpderiv0
    · exact hpderiv1
  refine ⟨c, ?_⟩
  have ha₀' : rename Fin.castSucc a₀ ≠ 0 := fun h0 ↦
    ha₀ ((rename_injective Fin.castSucc (Fin.castSucc_injective 2)) (by simpa using h0))
  apply mul_left_cancel₀ ha₀'
  rw [hPQ, hc, map_mul, rename_C]
  ring

end CocycleRigidity

end

end IntegrableSystems.CubeType.O2ResidualInvariant
