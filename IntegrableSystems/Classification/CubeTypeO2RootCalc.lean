module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.CharP.Algebra
public import IntegrableSystems.Classification.CubeTypeCertificates
public import IntegrableSystems.Classification.CubeTypeO2ConjS2Defs

/-!
# Root calculus and the dense-image lemma (ticket O2F-33, with O2F-76)

The shared tool behind every "for generic `a` … hence identically", "these points are dense"
and "independent arguments" step of the jet tower (§§17–19, 110 for S2; Prop 45.2 (2),
Lemmas 56.5, 59.1, 65.1 for S1).

## Derivations on fraction fields

* `fracDeriv D`: a derivation `D` of a domain `A` extends to `FractionRing A`
  (`fracDeriv_algebraMap`, `fracDeriv_div`). Built from the dual-number lift `A → F[ε]`.
* `ratDeriv k`: the extension of `pderiv k` to `K(t) = FractionRing (MvPolynomial σ K)`;
  `ratio N D = N / D`; `ratDeriv_ratio_eq_zero_iff`: `∂ₖ(N/D) = 0 ↔ D ∂ₖN = N ∂ₖD`
  (the cleared "does not involve `tₖ`" condition, same shape as `RootFree` and `SolvedDep`).

## Dense image (triangular independence)

* `eq_zero_of_eval_of_derivation_eq_zero`: over a characteristic-zero domain, a one-variable
  polynomial with `D`-constant coefficients that vanishes at `x` with `D x ≠ 0` is zero.
* `algebraicIndependent_of_triangular`: if `D k (φ k) ≠ 0` and `D k (φ i) = 0` for `k < i`,
  then `φ` is algebraically independent over `K`.
* `eq_zero_of_eval_triangular` (**the dense-image lemma, pointwise form**): for rational
  functions `φₖ = Nₖ / Dₖ` in variables `t` and private variables `j k` with
  `∂_{j k} φₖ ≠ 0` and `∂_{j k} φᵢ = 0` for `k < i` (all cleared), a polynomial `G` with
  `G(φ(t)) = 0` at every `t` of a nonempty principal open set is zero.

## Exit forms (O2F-76) and root calculus

* `eq_zero_of_eval_exit`, `eq_zero_of_eval_exit₂`: `F(a₁, a₂, e(a)) = 0` (resp. `F(a₂, e)`) on
  an open set with `e = N/D` depending on `a₀` (resp. `a₁`) forces `F = 0`.
* `root f = −f⁰/f¹ ∈ K(z)`; `rootFree_iff_ratDeriv` (`RootFree f k ↔ ∂ₖ(root f) = 0`, the bridge
  to the dense-image lemma); `rootFree_iff_minor` (the `2 × 2` minor form in `z_k`);
  `X3_sub_C_dvd_iff` (constant root `c` iff `f⁰ + c f¹ = 0`); `rootSubst`,
  `rootSubst_eq_zero_iff` (equal roots, cleared); `mobius_cross`, `mobius_injective`.
* `RootFreeFactor` [open, named Prop]: the factorisation `f = c(z₁, z₂) · b(z₀, z₃)` of a rule
  whose root is free of `z₁, z₂` and not constant.

Orientation convention: element `k` has a private variable `j k` that the **later** elements
`φ i`, `i > k`, do not involve. The paper's "each `φₖ` involves a variable that `φ₁, …, φₖ₋₁`
do not" is the same condition with the list reversed.

Scope: infrastructure only; no claim of the jet tower is proved here.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjSInfra

open MvPolynomial

noncomputable section

/-! ## Derivations on the fraction field -/

section FracDeriv

variable {R A : Type*} [CommRing R] [CommRing A] [IsDomain A] [Algebra R A]

local notation "F" => FractionRing A

/-- The dual-number lift `a ↦ a + ε D a` of a derivation, into `F[ε]`. -/
def dualOf (D : Derivation R A A) : A →+* TrivSqZeroExt F F where
  toFun a := TrivSqZeroExt.inl (algebraMap A F a) + TrivSqZeroExt.inr (algebraMap A F (D a))
  map_one' := by
    ext
    · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
        map_one, TrivSqZeroExt.fst_one]
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        Derivation.map_one_eq_zero, map_zero, TrivSqZeroExt.snd_one]
  map_mul' a b := by
    ext
    · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
        map_mul, TrivSqZeroExt.fst_mul]
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
        TrivSqZeroExt.snd_mul, Derivation.leibniz, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, map_add, map_mul]
      ring
  map_zero' := by
    ext
    · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
        map_zero, TrivSqZeroExt.fst_zero]
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        map_zero, TrivSqZeroExt.snd_zero]
  map_add' a b := by
    ext
    · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
        map_add]
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        map_add]

omit [IsDomain A] in
private theorem dualOf_fst (D : Derivation R A A) (a : A) :
    (dualOf D a).fst = algebraMap A F a := by
  simp only [dualOf, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, TrivSqZeroExt.fst_add,
    TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]

omit [IsDomain A] in
private theorem dualOf_snd (D : Derivation R A A) (a : A) :
    (dualOf D a).snd = algebraMap A F (D a) := by
  simp only [dualOf, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, TrivSqZeroExt.snd_add,
    TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]

theorem dualOf_isUnit (D : Derivation R A A) (s : nonZeroDivisors A) :
    IsUnit (dualOf D s) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, dualOf_fst, isUnit_iff_ne_zero]
  exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2

/-- The lift of `dualOf D` to the fraction field. -/
def dualLift (D : Derivation R A A) : F →+* TrivSqZeroExt F F :=
  IsLocalization.lift (M := nonZeroDivisors A) (dualOf_isUnit D)

private theorem dualLift_algebraMap (D : Derivation R A A) (a : A) :
    dualLift D (algebraMap A F a) = dualOf D a :=
  IsLocalization.lift_eq _ _

private theorem dualLift_fst (D : Derivation R A A) (x : F) : (dualLift D x).fst = x := by
  have : (TrivSqZeroExt.fstHom F F F).toRingHom.comp (dualLift D) = RingHom.id F := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors A)
    ext a
    simp [dualLift_algebraMap, dualOf_fst]
  exact congrArg (· x) (congrArg DFunLike.coe this)

/-- **Extension of a derivation to the fraction field**: `D (a / s) = (s D a − a D s) / s²`.
Project-local Mathlib supplement. -/
def fracDeriv (D : Derivation R A A) : Derivation R F F :=
  Derivation.mk'
    { toFun := fun x ↦ (dualLift D x).snd
      map_add' := fun x y ↦ by simp
      map_smul' := fun c x ↦ by
        rw [Algebra.smul_def, map_mul, TrivSqZeroExt.snd_mul, dualLift_fst, dualLift_fst,
          IsScalarTower.algebraMap_apply R A F, dualLift_algebraMap, dualOf_snd,
          Derivation.map_algebraMap, map_zero, smul_zero, add_zero]
        simp [Algebra.smul_def, IsScalarTower.algebraMap_apply R A F] }
    fun x y ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, TrivSqZeroExt.snd_mul, dualLift_fst,
        smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      ring

/-- `fracDeriv D` extends `D`. -/
@[simp]
theorem fracDeriv_algebraMap (D : Derivation R A A) (a : A) :
    fracDeriv D (algebraMap A F a) = algebraMap A F (D a) := by
  change (dualLift D (algebraMap A F a)).snd = _
  rw [dualLift_algebraMap, dualOf_snd]

/-- **Quotient rule** for `fracDeriv`. -/
theorem fracDeriv_div (D : Derivation R A A) (a s : A) (hs : s ≠ 0) :
    fracDeriv D (algebraMap A F a / algebraMap A F s) =
      (algebraMap A F s * algebraMap A F (D a) - algebraMap A F a * algebraMap A F (D s)) /
        algebraMap A F s ^ 2 := by
  have hs' : algebraMap A F s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hs)
  have key : algebraMap A F a = algebraMap A F a / algebraMap A F s * algebraMap A F s := by
    field_simp
  have h := congrArg (fracDeriv D) key
  rw [Derivation.leibniz, fracDeriv_algebraMap, fracDeriv_algebraMap, smul_eq_mul,
    smul_eq_mul] at h
  have e : algebraMap A F a / algebraMap A F s * algebraMap A F s = algebraMap A F a :=
    div_mul_cancel₀ _ hs'
  rw [eq_div_iff (pow_ne_zero 2 hs')]
  linear_combination (-algebraMap A F s) * h - algebraMap A F (D s) * e

end FracDeriv


/-! ## Polynomials with constant coefficients -/

section Core

variable {K L : Type*} [CommRing K] [CommRing L] [Algebra K L]

/-- **Chain rule** for a one-variable polynomial with `D`-constant coefficients:
`D (q x) = q' x · D x`. -/
theorem derivation_eval_of_coeff (D : Derivation K L L) (x : L) {q : Polynomial L}
    (hq : ∀ n, D (q.coeff n) = 0) : D (q.eval x) = (Polynomial.derivative q).eval x * D x := by
  rw [Polynomial.eval_eq_sum, Polynomial.derivative_apply, Polynomial.sum, Polynomial.sum,
    map_sum, Polynomial.eval_finsetSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, hq n, smul_zero, add_zero]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    smul_eq_mul, nsmul_eq_mul]
  ring

/-- **A polynomial with constant coefficients vanishing at a non-constant element is zero**
(characteristic zero, domain): `q x = 0`, `D x ≠ 0`, `D (coeff q n) = 0` for all `n` imply
`q = 0`. -/
theorem eq_zero_of_eval_of_derivation_eq_zero [IsDomain L] [CharZero L] (D : Derivation K L L)
    {x : L} (hx : D x ≠ 0) {q : Polynomial L} (hq : ∀ n, D (q.coeff n) = 0)
    (h : q.eval x = 0) : q = 0 := by
  induction hn : q.natDegree using Nat.strong_induction_on generalizing q with
  | _ n ih =>
    have hd : (Polynomial.derivative q).eval x = 0 := by
      have := derivation_eval_of_coeff D x hq
      rw [h, map_zero, eq_comm, mul_eq_zero] at this
      exact this.resolve_right hx
    have hq' : ∀ m, D ((Polynomial.derivative q).coeff m) = 0 := fun m ↦ by
      have h1 : D ((m : L) + 1) = 0 := by
        rw [map_add, Derivation.map_natCast, Derivation.map_one_eq_zero, add_zero]
      rw [Polynomial.coeff_derivative, Derivation.leibniz, hq, h1, smul_zero, smul_zero,
        add_zero]
    have h0 : Polynomial.derivative q = 0 := by
      rcases Nat.eq_zero_or_pos n with hn0 | hn0
      · rw [← hn] at hn0
        rw [Polynomial.eq_C_of_natDegree_eq_zero hn0, Polynomial.derivative_C]
      · exact ih _ (hn ▸ Polynomial.natDegree_derivative_lt (by omega)) hq' hd rfl
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.mp h0)]
      at h ⊢
    rw [Polynomial.eval_C] at h
    rw [h, map_zero]

/-- A `K`-derivation that kills each `ψ i` kills `aeval ψ P`. -/
theorem derivation_aeval_eq_zero {ι : Type*} (D : Derivation K L L) {ψ : ι → L}
    (hψ : ∀ i, D (ψ i) = 0) (P : MvPolynomial ι K) : D (aeval ψ P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C, Derivation.map_algebraMap]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp => rw [map_mul, aeval_X, Derivation.leibniz, hp, hψ, smul_zero, smul_zero,
      add_zero]

/-- `aeval` on `Fin (r + 1)` variables through `finSuccEquiv`. -/
theorem aeval_eq_eval_finSuccEquiv {r : ℕ} (φ : Fin (r + 1) → L)
    (G : MvPolynomial (Fin (r + 1)) K) :
    aeval φ G = ((finSuccEquiv K r G).map (aeval (φ ∘ Fin.succ)).toRingHom).eval (φ 0) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [finSuccEquiv_apply]
  | add p q hp hq => rw [map_add, hp, hq, map_add, Polynomial.map_add, Polynomial.eval_add]
  | mul_X p i hp =>
    rw [map_mul, hp, map_mul, Polynomial.map_mul, Polynomial.eval_mul, aeval_X]
    congr 1
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · simp [finSuccEquiv_X_zero]
    · simp [finSuccEquiv_X_succ]

/-- **Triangular independence**: over a field `K` and a domain `L` of characteristic zero, if
`D k (φ k) ≠ 0` and `D k (φ i) = 0` for `k < i`, then `φ` is algebraically independent over
`K`. (Element `k` has a derivation that kills all later elements.) -/
theorem algebraicIndependent_of_triangular {K : Type*} [Field K] [Algebra K L] [IsDomain L]
    [CharZero L] {r : ℕ} (φ : Fin r → L) (D : Fin r → Derivation K L L)
    (hself : ∀ k, D k (φ k) ≠ 0) (hlow : ∀ k i, k < i → D k (φ i) = 0) :
    AlgebraicIndependent K φ := by
  induction r with
  | zero => exact algebraicIndependent_empty_type
  | succ r ih =>
    have ih' := ih (φ ∘ Fin.succ) (D ∘ Fin.succ) (fun k ↦ hself _)
      (fun k i hki ↦ hlow _ _ (Fin.succ_lt_succ_iff.mpr hki))
    rw [algebraicIndependent_iff] at ih' ⊢
    intro G hG
    rw [aeval_eq_eval_finSuccEquiv] at hG
    have hc : ∀ n, D 0 (((finSuccEquiv K r G).map (aeval (φ ∘ Fin.succ)).toRingHom).coeff n) =
        0 := fun n ↦ by
      rw [Polynomial.coeff_map]
      apply derivation_aeval_eq_zero
      intro i
      exact hlow 0 i.succ (Fin.succ_pos i)
    have h0 := eq_zero_of_eval_of_derivation_eq_zero (D 0) (hself 0) hc hG
    have : finSuccEquiv K r G = 0 := by
      refine Polynomial.ext fun n ↦ ?_
      have := congrArg (fun q : Polynomial L ↦ q.coeff n) h0
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at this
      rw [ih' _ this, Polynomial.coeff_zero]
    simpa using congrArg (finSuccEquiv K r).symm this

end Core

/-! ## Rational functions in several variables -/

section Rat

variable {σ K : Type*} [Field K]

/-- The field `K(t)` of rational functions in the variables `σ`. -/
abbrev RatFn (σ K : Type*) [Field K] := FractionRing (MvPolynomial σ K)

/-- The partial derivative `∂ₖ` on `K(t)`. -/
def ratDeriv (k : σ) : Derivation K (RatFn σ K) (RatFn σ K) := fracDeriv (pderiv k)

/-- The rational function `N / D`. -/
def ratio (N D : MvPolynomial σ K) : RatFn σ K :=
  algebraMap (MvPolynomial σ K) (RatFn σ K) N / algebraMap (MvPolynomial σ K) (RatFn σ K) D

@[simp]
theorem ratDeriv_algebraMap (k : σ) (p : MvPolynomial σ K) :
    ratDeriv k (algebraMap (MvPolynomial σ K) (RatFn σ K) p) =
      algebraMap (MvPolynomial σ K) (RatFn σ K) (pderiv k p) :=
  fracDeriv_algebraMap _ p

/-- **`N / D` does not involve `tₖ`** iff the cleared identity `D ∂ₖN = N ∂ₖD` holds. -/
theorem ratDeriv_ratio_eq_zero_iff (k : σ) (N : MvPolynomial σ K) {D : MvPolynomial σ K}
    (hD : D ≠ 0) : ratDeriv k (ratio N D) = 0 ↔ D * pderiv k N = N * pderiv k D := by
  have hD' : algebraMap (MvPolynomial σ K) (RatFn σ K) D ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hD)
  rw [ratio, ratDeriv, fracDeriv_div _ _ _ hD, div_eq_zero_iff, sub_eq_zero, ← map_mul,
    ← map_mul, (IsFractionRing.injective (MvPolynomial σ K) (RatFn σ K)).eq_iff]
  simp [hD']

end Rat

/-! ## The dense-image lemma -/

section Dense

variable {σ K : Type*} [Field K]

/-- The cleared composite `(∏ₖ Dₖ)^d · G(N / D)`, `d = totalDegree G`, as a polynomial. -/
def clearComp {r : ℕ} (G : MvPolynomial (Fin r) K) (N D : Fin r → MvPolynomial σ K) :
    MvPolynomial σ K :=
  ∑ m ∈ G.support, C (G.coeff m) * ∏ k, N k ^ m k * D k ^ (G.totalDegree - m k)

/-- **Evaluation of the cleared composite** under any `K`-algebra map `ψ` into a field with
`ψ (D k) ≠ 0`: `ψ (clearComp G N D) = (∏ₖ ψ Dₖ)^d · G(ψ N / ψ D)`. -/
theorem map_clearComp {L : Type*} [Field L] [Algebra K L] {r : ℕ}
    (ψ : MvPolynomial σ K →ₐ[K] L) (G : MvPolynomial (Fin r) K) (N D : Fin r → MvPolynomial σ K)
    (hD : ∀ k, ψ (D k) ≠ 0) :
    ψ (clearComp G N D) =
      (∏ k, ψ (D k)) ^ G.totalDegree * aeval (fun k ↦ ψ (N k) / ψ (D k)) G := by
  rw [clearComp, aeval_def, eval₂_eq', map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hle : ∀ k, m k ≤ G.totalDegree := fun k ↦
    (monomial_le_degreeOf k hm).trans (degreeOf_le_totalDegree G k)
  rw [map_mul, algHom_C, map_prod, ← Finset.prod_pow, mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have e : ψ (D k) ^ G.totalDegree = ψ (D k) ^ (G.totalDegree - m k) * ψ (D k) ^ m k := by
    rw [← pow_add, Nat.sub_add_cancel (hle k)]
  rw [map_mul, map_pow, map_pow, div_pow, e]
  field_simp [hD k]

/-- **Dense image, algebraic form**: under the triangular cleared conditions
(`∂_{j k}(Nₖ/Dₖ) ≠ 0`, and `∂_{j k}(Nᵢ/Dᵢ) = 0` for `k < i`), the rational functions
`Nₖ / Dₖ` are algebraically independent over `K` (characteristic zero). -/
theorem algebraicIndependent_ratio [CharZero K] {r : ℕ} (N D : Fin r → MvPolynomial σ K)
    (j : Fin r → σ) (hD : ∀ k, D k ≠ 0)
    (hself : ∀ k, D k * pderiv (j k) (N k) ≠ N k * pderiv (j k) (D k))
    (hlow : ∀ k i, k < i → D i * pderiv (j k) (N i) = N i * pderiv (j k) (D i)) :
    AlgebraicIndependent K fun k ↦ ratio (N k) (D k) := by
  have : CharZero (RatFn σ K) :=
    charZero_of_injective_algebraMap (algebraMap K (RatFn σ K)).injective
  refine algebraicIndependent_of_triangular _ (fun k ↦ ratDeriv (j k)) (fun k ↦ ?_)
    (fun k i hki ↦ ?_)
  · rw [Ne, ratDeriv_ratio_eq_zero_iff _ _ (hD k)]
    exact hself k
  · exact (ratDeriv_ratio_eq_zero_iff _ _ (hD i)).mpr (hlow k i hki)

/-- **The dense-image lemma** (pointwise form; jet tower "these points are dense",
"independent arguments", "`a′` is generic"). Let `φₖ = Nₖ / Dₖ` (`k < r`) be rational
functions in the variables `t : σ → K`, with private variables `j k` such that
`∂_{j k} φₖ ≠ 0` and `∂_{j k} φᵢ = 0` for every later `i > k` (both in cleared form). If a
polynomial `G` vanishes at `φ(t)` for every `t` in the principal open set `{h ≠ 0}`
(`h ≠ 0`) where the denominators do not vanish, then `G = 0`. Characteristic zero. -/
theorem eq_zero_of_eval_triangular [CharZero K] {r : ℕ} (N D : Fin r → MvPolynomial σ K)
    (j : Fin r → σ) (hD : ∀ k, D k ≠ 0)
    (hself : ∀ k, D k * pderiv (j k) (N k) ≠ N k * pderiv (j k) (D k))
    (hlow : ∀ k i, k < i → D i * pderiv (j k) (N i) = N i * pderiv (j k) (D i))
    {h : MvPolynomial σ K} (hh : h ≠ 0) {G : MvPolynomial (Fin r) K}
    (hG : ∀ t : σ → K, eval t h ≠ 0 → (∀ k, eval t (D k) ≠ 0) →
      eval (fun k ↦ eval t (N k) / eval t (D k)) G = 0) :
    G = 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hDF : ∀ k, algebraMap (MvPolynomial σ K) (RatFn σ K) (D k) ≠ 0 := fun k ↦
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero (hD k))
  have hprod : h * ∏ k, D k ≠ 0 :=
    mul_ne_zero hh (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hD k)
  have hH : clearComp G N D = 0 := by
    refine eq_zero_of_eval_eq_zero_on_nonzero_locus hprod fun t ht ↦ ?_
    rw [map_mul, map_prod] at ht
    have hDt : ∀ k, eval t (D k) ≠ 0 := fun k ↦
      (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ht)) k (Finset.mem_univ k)
    have := map_clearComp (aeval t) G N D (by simpa using hDt)
    change aeval t (clearComp G N D) = 0
    rw [this]
    exact mul_eq_zero_of_right _ (hG t (left_ne_zero_of_mul ht) hDt)
  have hF := map_clearComp (IsScalarTower.toAlgHom K (MvPolynomial σ K) (RatFn σ K)) G N D
    (by simpa using hDF)
  simp only [IsScalarTower.coe_toAlgHom', hH, map_zero] at hF
  have hA : aeval (fun k ↦ ratio (N k) (D k)) G = 0 :=
    (mul_eq_zero.mp hF.symm).resolve_left
      (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hDF k))
  exact (algebraicIndependent_iff.mp (algebraicIndependent_ratio N D j hD hself hlow)) G hA

end Dense

/-! ## Exit forms (O2F-76) -/

section Exit

variable {K : Type*} [Field K]

/-- **Dense image of `(a₁, a₂, e(a))`** (S1 "`a′` is generic": Prop 45.2 (2), Lemmas 56.5,
59.1 (1), 65.1 (1); S2 Theorem 15 (1)). If `e = N / D` depends on `a₀`
(`D ∂₀N ≠ N ∂₀D`) and `F(a₁, a₂, e(a)) = 0` on a nonempty principal open set, then `F = 0`. -/
theorem eq_zero_of_eval_exit [CharZero K] {N D : MvPolynomial (Fin 3) K} (hD : D ≠ 0)
    (hdep : D * pderiv 0 N ≠ N * pderiv 0 D) {h : MvPolynomial (Fin 3) K} (hh : h ≠ 0)
    {F : MvPolynomial (Fin 3) K}
    (hF : ∀ a : Fin 3 → K, eval a h ≠ 0 → eval a D ≠ 0 →
      eval ![a 1, a 2, eval a N / eval a D] F = 0) : F = 0 := by
  have hτ : Function.Injective (![1, 2, 0] : Fin 3 → Fin 3) := by decide
  suffices hG : rename (![1, 2, 0] : Fin 3 → Fin 3) F = 0 from
    (map_eq_zero_iff _ (rename_injective _ hτ)).mp hG
  refine eq_zero_of_eval_triangular (G := rename (![1, 2, 0] : Fin 3 → Fin 3) F) ![N, X 1, X 2] ![D, 1, 1]
    (![0, 1, 2] : Fin 3 → Fin 3) ?_ ?_ ?_ hh ?_
  · intro k; fin_cases k <;> simp [hD]
  · intro k; fin_cases k
    · exact hdep
    all_goals simp
  · intro k i hki
    fin_cases k <;> fin_cases i <;> simp at hki <;> simp [pderiv_X]
  · intro t ht hDt
    rw [eval_rename]
    convert hF t ht (by simpa using hDt 0) using 3
    funext s
    fin_cases s <;> simp

/-- **Dense image of `(a₂, e(a₁, a₂))`** (the two-variable variant): if `e = N / D` depends on
`a₁` (variable `0`) and `F(a₂, e) = 0` on a nonempty principal open set, then `F = 0`. -/
theorem eq_zero_of_eval_exit₂ [CharZero K] {N D : MvPolynomial (Fin 2) K} (hD : D ≠ 0)
    (hdep : D * pderiv 0 N ≠ N * pderiv 0 D) {h : MvPolynomial (Fin 2) K} (hh : h ≠ 0)
    {F : MvPolynomial (Fin 2) K}
    (hF : ∀ a : Fin 2 → K, eval a h ≠ 0 → eval a D ≠ 0 →
      eval ![a 1, eval a N / eval a D] F = 0) : F = 0 := by
  have hτ : Function.Injective (![1, 0] : Fin 2 → Fin 2) := by decide
  suffices hG : rename (![1, 0] : Fin 2 → Fin 2) F = 0 from
    (map_eq_zero_iff _ (rename_injective _ hτ)).mp hG
  refine eq_zero_of_eval_triangular (G := rename (![1, 0] : Fin 2 → Fin 2) F) ![N, X 1] ![D, 1]
    (![0, 1] : Fin 2 → Fin 2) ?_ ?_ ?_ hh ?_
  · intro k; fin_cases k <;> simp [hD]
  · intro k; fin_cases k
    · exact hdep
    all_goals simp
  · intro k i hki
    fin_cases k <;> fin_cases i <;> simp at hki <;> simp [pderiv_X]
  · intro t ht hDt
    rw [eval_rename]
    convert hF t ht (by simpa using hDt 0) using 3
    funext s
    fin_cases s <;> simp

end Exit

/-! ## Root calculus in `z₃` -/

section Root

open IntegrableSystems.CubeType.O2LevelIdeal IntegrableSystems.CubeType.O2ConjS2

variable {K : Type*} [Field K]

/-- The root `−f⁰ / f¹` of `f = z₃ f¹ + f⁰` in `z₃`, as an element of `K(z₀, …, z₃)`
(`f⁰ = zs 3 f`, `f¹ = ∂₃ f`; both free of `z₃`). -/
def root (f : MvPolynomial (Fin 4) K) : RatFn (Fin 4) K := ratio (-zs 3 f) (pderiv 3 f)

/-- **`RootFree` is the vanishing of `∂ₖ` on the root**. -/
theorem rootFree_iff_ratDeriv {f : MvPolynomial (Fin 4) K} (k : Fin 4) (hf : pderiv 3 f ≠ 0) :
    RootFree f k ↔ ratDeriv k (root f) = 0 := by
  rw [root, ratDeriv_ratio_eq_zero_iff _ _ hf, RootFree, map_neg]
  constructor <;> intro h <;> linear_combination h

/-- **`RootFree` as a `2 × 2` minor**: for `f` affine in `z_k` (`k ≠ 3`), writing
`f⁰ = A₀ + z_k A₁`, `f¹ = B₀ + z_k B₁`, the root is free of `z_k` iff `A₀ B₁ = A₁ B₀`. -/
theorem rootFree_iff_minor {f : MvPolynomial (Fin 4) K} {k : Fin 4} (hk : k ≠ 3)
    (hf : Aff k f) :
    RootFree f k ↔ zs k (zs 3 f) * pderiv k (pderiv 3 f) =
      pderiv k (zs 3 f) * zs k (pderiv 3 f) := by
  obtain ⟨hPe, -⟩ := (aff_zs (Ne.symm hk) hf).eq
  obtain ⟨hQe, -⟩ := (aff_pderiv 3 hf).eq
  rw [RootFree]
  constructor <;> intro h
  · linear_combination h - pderiv k (pderiv 3 f) * hPe + pderiv k (zs 3 f) * hQe
  · linear_combination h + pderiv k (pderiv 3 f) * hPe - pderiv k (zs 3 f) * hQe

/-- **Constant root**: for `f` affine in `z₃`, `(z₃ − c) ∣ f` iff `f⁰ + c f¹ = 0`. -/
theorem X3_sub_C_dvd_iff {f : MvPolynomial (Fin 4) K} (hf : Aff 3 f) (c : K) :
    (X 3 - C c) ∣ f ↔ zs 3 f + C c * pderiv 3 f = 0 := by
  obtain ⟨he, h3⟩ := hf.eq
  constructor
  · rintro ⟨q, hq⟩
    have hψ : aeval (Function.update (X : Fin 4 → MvPolynomial (Fin 4) K) 3 (C c)) f = 0 := by
      rw [hq, map_mul]; simp
    rw [he, map_add, map_mul, aeval_X, Function.update_self,
      aeval_eq_self (fun l hl ↦ Function.update_of_ne (ne_of_mem_of_not_mem hl h3) _ _),
      aeval_eq_self (fun l hl ↦ Function.update_of_ne
        (ne_of_mem_of_not_mem hl (notMem_vars_zs_self 3 f)) _ _)] at hψ
    linear_combination hψ
  · intro h
    refine ⟨pderiv 3 f, ?_⟩
    rw [eq_neg_of_add_eq_zero_left h] at he
    conv_lhs => rw [he]
    ring

/-- Cleared comparison of two roots: `g⁰ f¹ − g¹ f⁰`. -/
def rootSubst (g f : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 4) K :=
  zs 3 g * pderiv 3 f - pderiv 3 g * zs 3 f

/-- **Equal roots** iff the cleared comparison vanishes. -/
theorem rootSubst_eq_zero_iff {f g : MvPolynomial (Fin 4) K} (hf : pderiv 3 f ≠ 0)
    (hg : pderiv 3 g ≠ 0) : rootSubst g f = 0 ↔ root g = root f := by
  have inj := IsFractionRing.injective (MvPolynomial (Fin 4) K) (RatFn (Fin 4) K)
  have hf' : algebraMap (MvPolynomial (Fin 4) K) (RatFn (Fin 4) K) (pderiv 3 f) ≠ 0 :=
    (map_ne_zero_iff _ inj).mpr hf
  have hg' : algebraMap (MvPolynomial (Fin 4) K) (RatFn (Fin 4) K) (pderiv 3 g) ≠ 0 :=
    (map_ne_zero_iff _ inj).mpr hg
  rw [root, root, ratio, ratio, div_eq_div_iff hg' hf', ← map_mul, ← map_mul, inj.eq_iff,
    rootSubst, sub_eq_zero]
  constructor <;> intro h <;> linear_combination -h

/-- **Möbius maps are injective** (cleared): `(ax+b)(cy+d) − (ay+b)(cx+d) = (ad − bc)(x − y)`. -/
theorem mobius_cross {R : Type*} [CommRing R] (a b c d x y : R) :
    (a * x + b) * (c * y + d) - (a * y + b) * (c * x + d) = (a * d - b * c) * (x - y) := by
  ring

/-- **Injectivity of a Möbius map in one argument** (Theorem 17 (i′)). -/
theorem mobius_injective {L : Type*} [Field L] {a b c d x y : L} (hΔ : a * d - b * c ≠ 0)
    (hx : c * x + d ≠ 0) (hy : c * y + d ≠ 0)
    (h : (a * x + b) / (c * x + d) = (a * y + b) / (c * y + d)) : x = y := by
  rw [div_eq_div_iff hx hy] at h
  have := mobius_cross a b c d x y
  rw [h, sub_self, eq_comm, mul_eq_zero] at this
  exact sub_eq_zero.mp (this.resolve_left hΔ)

/-- **Factorisation of a root free of `z₁, z₂`** [open, named]: the step of Lemma 19.6 /
Theorem 15 (2) / Theorem 110.3 Step 1 (b). If the root of `f` in `z₃` involves neither `z₁` nor
`z₂`, then either the root is a constant `a` (`(z₃ − a) ∣ f`), or `f = c · b` with `c` free of
`z₀, z₃` and `b` free of `z₁, z₂`. The first alternative cannot be dropped: `(z₀ + z₁)(z₃ − 1)`
has constant root `1` and no factorisation `c(z₁, z₂) · b(z₀, z₃)`. Route: the root lies in
`K(z₀)` (constants of `∂₁, ∂₂`), write it as `−p/q` with `p, q ∈ K[z₀]` coprime of degree `≤ 1`;
then `f¹ = c q`, `f⁰ = c p` by unique factorisation, and `c` is free of `z₀` unless `p, q` are
both constant. -/
def RootFreeFactor : Prop :=
  ∀ f : MvPolynomial (Fin 4) K, MA4 f → pderiv 3 f ≠ 0 → RootFree f 1 → RootFree f 2 →
    (∃ a : K, (X 3 - C a) ∣ f) ∨
      ∃ c b : MvPolynomial (Fin 4) K, f = c * b ∧ (0 : Fin 4) ∉ c.vars ∧ (3 : Fin 4) ∉ c.vars ∧
        (1 : Fin 4) ∉ b.vars ∧ (2 : Fin 4) ∉ b.vars

end Root

end

end IntegrableSystems.CubeType.O2ConjSInfra
