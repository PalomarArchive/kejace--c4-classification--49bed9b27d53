module

public import IntegrableSystems.Classification.CubeTypeO2ResidualD2MovingSetup
public import IntegrableSystems.Classification.CubeTypeO2ResidualWeightedCube
public import IntegrableSystems.Classification.CubeTypeReversalTransport
public import Mathlib.Algebra.DualNumber

/-!
# First-Order Blindness & Regularity Infrastructure for Nonconstant-Exit D2
(`docs/conjectures/o2-rds-astra.md` §§2–4, §9.1, §12; `docs/conjectures/o2-jet-tower.md` §§105–106)

This module proves the algebraic core needed for Theorem 9.3 (`CubeTypeO2ResidualD2FirstOrder.lean`),
with zero CAS certificates and 100% elementary commutative algebra:

1. **Rational partial derivatives & Jacobian injectivity**: `ratPDeriv` on
   `FractionRing (MvPolynomial (Fin m) K)`, chain rule, zero-derivative variable independence
   (`exists_free_of_ratPDeriv_eq_zero`), and `aeval_injective_of_jacDet_ne_zero`.
2. **Universal GA cross identity** (`cross_identity_of_isUnit_lowerA`): lifts
   `cross_identity_away_all` to any commutative `K`-algebra `S` (both function fields and
   `DualNumber F`) whenever all four lower pivots are units.
3. **`Symmetry.gen 2` transport** preserving `GoodRule`, `levelPoly`, `IsD2MovingShape`, and
   exchanging `M₃ ↔ M₁`, `L₁₂ ↔ L₂₃`, `H₅₆ ↔ H₄₅`, `G ↦ revG G`.
4. **Lemma 104.2(1)** (`wronskian_ne_zero_of_goodRule`): `A * ∂_v B - B * ∂_v A ≠ 0` for all `v`.
5. **Theorems 105.1–105.2** (`not_P45_of_d2_moving`): `P₄₅` forces `G 3 = G 4 = G 5 = 0`,
   contradicting `G 3 + G 4 + G 5 ≠ 0`.
6. **Lemma 12.1 + Theorem 106.1** (`not_fM1_eq_psi_of_d2_moving`, `not_fM3_eq_psi_of_d2_moving`):
   `f|_{M₁} = ψ(X₄) → P₄₅ → False`, and its `Symmetry.gen 2` mirror `f|_{M₃} = ψ(X₅) → False`.
7. **Theorem 3.1 + Corollary 4.1 + Lemma 9.1**:
   - `h3_b2_of_h3_b1`: in D2, `(H3)(b1)` implies `(H3)(b2)`.
   - `h3_a_of_h3_b1` (Theorem 3.1): in nonconstant D2, `(H3)(b1)` implies `(H3)(a)`.
   - `lemma91_of_not_h3_b1`: `¬(H3)(b1) → G 2 = 0 ∧ G 3 ≠ 0`, and its mirror `¬(H1)(b1) → G 0 = 0 ∧ G 5 ≠ 0`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace IntegrableSystems.CubeType.O2ResidualD2Moving

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2Thm5Statement
open IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2ConjSInfra
open IntegrableSystems.CubeType.O2ConjS2
open IntegrableSystems.CubeType.O2Residual
open IntegrableSystems.CubeType.O2ResidualFactors
open IntegrableSystems.CubeType.O2ResidualFrame
open IntegrableSystems.CubeType.O2ResidualPivot
open IntegrableSystems.CubeType.O2ResidualWeightedCube
open IntegrableSystems.CubeType.O2ResidualJacobianRational
open IntegrableSystems.CubeType.O2ResidualD1Reduction
open IntegrableSystems.CubeType.O2ResidualD1DirectBridge
open IntegrableSystems.CubeType.ReversalTransport

noncomputable section

/-! ## Section 1: Rational partial derivatives & Jacobian injectivity -/

section RatPDeriv

variable {K : Type*} [Field K]

/-- Abbreviation for the `m`-variable rational function field `K(X₀, …, X_{m-1})`. -/
abbrev RatField (m : ℕ) (K : Type*) [Field K] := FractionRing (MvPolynomial (Fin m) K)

/-- Canonical embedding `MvPolynomial (Fin m) K →+* RatField m K`. -/
abbrev ratEmb (m : ℕ) (K : Type*) [Field K] : MvPolynomial (Fin m) K →+* RatField m K :=
  algebraMap (MvPolynomial (Fin m) K) (RatField m K)

theorem ratEmb_injective (m : ℕ) : Function.Injective (ratEmb m K) :=
  IsFractionRing.injective (MvPolynomial (Fin m) K) (RatField m K)

@[simp]
theorem ratEmb_C (m : ℕ) (c : K) : ratEmb m K (C c) = algebraMap K (RatField m K) c := rfl

theorem ratEmb_aeval {n m : ℕ} (f : Fin n → MvPolynomial (Fin m) K) (P : MvPolynomial (Fin n) K) :
    ratEmb m K (aeval f P) = aeval (fun i => ratEmb m K (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p j hp => rw [map_mul, map_mul, map_mul, aeval_X, aeval_X, hp]

theorem degreeOf_pderiv_le' {n : ℕ} (j i : Fin n) (P : MvPolynomial (Fin n) K) :
    (pderiv j P).degreeOf i ≤ P.degreeOf i := by
  rw [degreeOf_le_iff]
  intro m hm
  rw [mem_support_iff, coeff_pderiv] at hm
  have h1 := le_degreeOf_of_mem_support i (mem_support_iff.mpr (left_ne_zero_of_mul hm))
  simp only [Finsupp.coe_add, Pi.add_apply] at h1
  omega

/-- Partial derivative on `RatField m K` defined via the quotient rule. -/
def ratPDeriv {m : ℕ} (i : Fin m) (x : RatField m K) : RatField m K :=
  Localization.liftOn x
    (fun p s => Localization.mk (s.1 * pderiv i p - p * pderiv i s.1) (s * s))
    (by
      intro p₁ p₂ s₁ s₂ h
      rw [Localization.r_iff_exists] at h
      obtain ⟨c, hc⟩ := h
      have hc0 : (c : MvPolynomial (Fin m) K) ≠ 0 := nonZeroDivisors.ne_zero c.2
      have heq : s₂.1 * p₁ = s₁.1 * p₂ := mul_left_cancel₀ hc0 (by simpa [mul_comm, mul_left_cancel₀] using hc)
      have hder := congrArg (pderiv i) heq
      simp only [Derivation.leibniz, smul_eq_mul] at hder
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [Submonoid.coe_one, Submonoid.coe_mul, one_mul]
      linear_combination s₁.1 * s₂.1 * hder -
        (s₂.1 * pderiv i s₁.1 + s₁.1 * pderiv i s₂.1) * heq)

theorem ratPDeriv_mk {m : ℕ} (i : Fin m) (p : MvPolynomial (Fin m) K)
    (s : nonZeroDivisors (MvPolynomial (Fin m) K)) :
    ratPDeriv i (Localization.mk p s : RatField m K) =
      Localization.mk (s.1 * pderiv i p - p * pderiv i s.1) (s * s) :=
  Localization.liftOn_mk _ _ p s

theorem ratPDeriv_algebraMap {m : ℕ} (i : Fin m) (p : MvPolynomial (Fin m) K) :
    ratPDeriv i (ratEmb m K p) = ratEmb m K (pderiv i p) := by
  change ratPDeriv i (Localization.mk p 1) = Localization.mk (pderiv i p) 1
  rw [ratPDeriv_mk]
  simp

theorem ratPDeriv_zero {m : ℕ} (i : Fin m) : ratPDeriv (K := K) i 0 = 0 := by
  simpa using ratPDeriv_algebraMap (K := K) i (0 : MvPolynomial (Fin m) K)

theorem ratPDeriv_one {m : ℕ} (i : Fin m) : ratPDeriv (K := K) i 1 = 0 := by
  simpa using ratPDeriv_algebraMap (K := K) i (1 : MvPolynomial (Fin m) K)

theorem ratPDeriv_C {m : ℕ} (i : Fin m) (c : K) :
    ratPDeriv i (algebraMap K (RatField m K) c) = 0 := by
  have h : algebraMap K (RatField m K) c = ratEmb m K (C c) := rfl
  rw [h, ratPDeriv_algebraMap, pderiv_C, map_zero]

theorem ratPDeriv_X {m : ℕ} (i j : Fin m) :
    ratPDeriv i (ratEmb m K (X j)) = if j = i then 1 else 0 := by
  rw [ratPDeriv_algebraMap, pderiv_X]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem ratPDeriv_add {m : ℕ} (i : Fin m) (f g : RatField m K) :
    ratPDeriv i (f + g) = ratPDeriv i f + ratPDeriv i g := by
  refine Localization.induction_on₂ f g ?_
  rintro ⟨p₁, s₁⟩ ⟨p₂, s₂⟩
  rw [Localization.add_mk, ratPDeriv_mk, ratPDeriv_mk, ratPDeriv_mk, Localization.add_mk,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Submonoid.coe_one, Submonoid.coe_mul, one_mul, map_add, Derivation.leibniz, smul_eq_mul]
  ring

theorem ratPDeriv_neg {m : ℕ} (i : Fin m) (f : RatField m K) :
    ratPDeriv i (-f) = -ratPDeriv i f := by
  have h := ratPDeriv_add i f (-f)
  rw [add_neg_cancel, ratPDeriv_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem ratPDeriv_sub {m : ℕ} (i : Fin m) (f g : RatField m K) :
    ratPDeriv i (f - g) = ratPDeriv i f - ratPDeriv i g := by
  rw [sub_eq_add_neg, ratPDeriv_add, ratPDeriv_neg, ← sub_eq_add_neg]

theorem ratPDeriv_mul {m : ℕ} (i : Fin m) (f g : RatField m K) :
    ratPDeriv i (f * g) = f * ratPDeriv i g + g * ratPDeriv i f := by
  refine Localization.induction_on₂ f g ?_
  rintro ⟨p₁, s₁⟩ ⟨p₂, s₂⟩
  rw [Localization.mk_mul, ratPDeriv_mk, ratPDeriv_mk, ratPDeriv_mk, Localization.mk_mul,
    Localization.mk_mul, Localization.add_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Submonoid.coe_one, Submonoid.coe_mul, one_mul, Derivation.leibniz, smul_eq_mul]
  ring

theorem ratPDeriv_div {m : ℕ} (i : Fin m) (f g : RatField m K) (hg : g ≠ 0) :
    ratPDeriv i (f / g) = (g * ratPDeriv i f - f * ratPDeriv i g) / (g * g) := by
  have h := ratPDeriv_mul i (f / g) g
  rw [div_mul_cancel₀ _ hg] at h
  have h1 : g * ratPDeriv i (f / g) = ratPDeriv i f - (f / g) * ratPDeriv i g := by
    linear_combination h.symm
  have h2 : (g * g) * ratPDeriv i (f / g) = g * ratPDeriv i f - f * ratPDeriv i g := by
    have hmul : g * (f / g) = f := mul_div_cancel₀ f hg
    linear_combination g * h1 - ratPDeriv i g * hmul
  exact eq_div_of_mul_eq (mul_ne_zero hg hg) (by linear_combination h2)

theorem ratPDeriv_div_eq_zero_iff {m : ℕ} (i : Fin m) (f g : RatField m K) (hg : g ≠ 0) :
    ratPDeriv i (f / g) = 0 ↔ g * ratPDeriv i f - f * ratPDeriv i g = 0 := by
  rw [ratPDeriv_div i f g hg, div_eq_zero_iff]
  exact ⟨fun h => h.resolve_right (mul_ne_zero hg hg), Or.inl⟩

/-- Chain rule for `ratPDeriv` applied to `aeval u P`. -/
theorem ratPDeriv_aeval {n m : ℕ} (i : Fin m) (u : Fin n → RatField m K)
    (P : MvPolynomial (Fin n) K) :
    ratPDeriv i (aeval u P) = ∑ j : Fin n, aeval u (pderiv j P) * ratPDeriv i (u j) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp [ratPDeriv_C]
  | add p q hp hq =>
    simp only [map_add, ratPDeriv_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p k hp =>
    simp only [map_mul, aeval_X, ratPDeriv_mul, hp, Derivation.leibniz, pderiv_X, smul_eq_mul,
      Pi.single_apply, map_add, apply_ite (aeval u), map_one, map_zero]
    rw [Finset.mul_sum]
    have hsplit : ∑ j : Fin n, (aeval u p * (if k = j then 1 else 0) +
          u k * aeval u (pderiv j p)) * ratPDeriv i (u j) =
        (∑ j : Fin n, aeval u p * (if k = j then 1 else 0) * ratPDeriv i (u j)) +
        (∑ j : Fin n, u k * aeval u (pderiv j p) * ratPDeriv i (u j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [hsplit]
    have h1 : ∑ j : Fin n, aeval u p * (if k = j then 1 else 0) * ratPDeriv i (u j) =
        aeval u p * ratPDeriv i (u k) := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Ne.symm hjk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : ∑ j : Fin n, u k * aeval u (pderiv j p) * ratPDeriv i (u j) =
        ∑ j : Fin n, u k * (aeval u (pderiv j p) * ratPDeriv i (u j)) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2]

/-- In characteristic zero, `pderiv i P = 0 ↔ P.degreeOf i = 0`. -/
theorem pderiv_eq_zero_iff_degreeOf_eq_zero [CharZero K] {n : ℕ} (i : Fin n)
    (P : MvPolynomial (Fin n) K) :
    pderiv i P = 0 ↔ P.degreeOf i = 0 := by
  constructor
  · intro h
    apply Nat.eq_zero_of_le_zero
    rw [degreeOf_le_iff]
    intro m hm
    by_contra hpos
    have hgt : 0 < m i := Nat.lt_of_not_ge hpos
    let m' : Fin n →₀ ℕ := m - Finsupp.single i 1
    have hm_eq : m' + Finsupp.single i 1 = m := by
      ext j
      simp only [m', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
      by_cases hj : j = i
      · subst hj; simp [Nat.sub_add_cancel hgt]
      · simp [hj]
    have hc := congrArg (fun Q : MvPolynomial (Fin n) K => Q.coeff m') h
    rw [coeff_pderiv, hm_eq] at hc
    change P.coeff m * ((m' i : K) + 1) = 0 at hc
    have hcast : ((m' i : K) + 1) ≠ 0 := by
      rw [← Nat.cast_add_one]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hcoeff0 : P.coeff m = 0 := (mul_eq_zero.mp hc).resolve_right hcast
    exact mem_support_iff.mp hm hcoeff0
  · exact pderiv_eq_zero_of_degreeOf_eq_zero

/-- Over an infinite field, a nonzero polynomial in `Fin m` admits a constant `c : K` at coordinate
`i` such that specializing `X i ↦ C c` keeps the polynomial nonzero. -/
theorem exists_const_aeval_update_ne_zero [Infinite K] {m : ℕ} (i : Fin m)
    {q : MvPolynomial (Fin m) K} (hq : q ≠ 0) :
    ∃ c : K, aeval (update (X : Fin m → MvPolynomial (Fin m) K) i (C c)) q ≠ 0 := by
  by_contra hall
  push Not at hall
  have hfun : ∀ z : Fin m → K, MvPolynomial.eval z q = 0 := by
    intro z
    have hc := congrArg (MvPolynomial.eval z) (hall (z i))
    rw [map_zero, aeval_def, eval_eval₂] at hc
    have heq : (fun j : Fin m => MvPolynomial.eval z (update (X : Fin m → MvPolynomial (Fin m) K) i (C (z i)) j)) = z := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    have hid : (MvPolynomial.eval z).comp (algebraMap K (MvPolynomial (Fin m) K)) = RingHom.id K :=
      RingHom.ext fun c => by simp
    rw [heq, hid] at hc
    exact hc
  exact hq (MvPolynomial.funext fun z => by rw [hfun z, map_zero])

/-- In characteristic zero, if `ratPDeriv i f = 0`, then `f = p' / q'` for polynomials `p', q'`
with `q' ≠ 0` and both independent of `X i`. -/
theorem aeval_X_self {m : ℕ} (P : MvPolynomial (Fin m) K) :
    aeval (X : Fin m → MvPolynomial (Fin m) K) P = P :=
  AlgHom.congr_fun aeval_X_left P

theorem aeval_eq_of_vars {α S : Type*} [Fintype α] [CommSemiring S] [Algebra K S]
    (f g : α → S) (P : MvPolynomial α K) (h : ∀ i ∈ P.vars, f i = g i) :
    aeval f P = aeval g P := by
  classical
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq']
  refine Finset.sum_congr rfl fun d hd => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hdi : d i = 0
  · simp [hdi]
  · rw [h i ((mem_vars_iff_mem_support i).mpr ⟨d, hd, Finsupp.mem_support_iff.mpr hdi⟩)]

theorem degreeOf_aeval_eq_zero [CharZero K] {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → MvPolynomial β K) (P : MvPolynomial α K) (j : β)
    (h : ∀ i ∈ P.vars, (f i).degreeOf j = 0) :
    (aeval f P).degreeOf j = 0 := by
  classical
  rw [aeval_def, eval₂_eq']
  apply Nat.eq_zero_of_le_zero
  refine le_trans (degreeOf_sum_le j _ _) ?_
  rw [Finset.sup_le_iff]
  intro d hd
  refine le_trans (degreeOf_mul_le j _ _) ?_
  change (C (P.coeff d)).degreeOf j + _ ≤ 0
  rw [degreeOf_C, zero_add]
  refine le_trans (degreeOf_prod_le j _ _) ?_
  rw [Finset.sum_eq_zero]
  intro i _
  by_cases hdi : d i = 0
  · simp [hdi]
  · have hi : i ∈ P.vars := (mem_vars_iff_mem_support i).mpr ⟨d, hd, Finsupp.mem_support_iff.mpr hdi⟩
    exact Nat.eq_zero_of_le_zero (le_trans (degreeOf_pow_le j _ _) (by rw [h i hi]; simp))

theorem exists_free_of_ratPDeriv_eq_zero [CharZero K] {m : ℕ} (i : Fin m) {f : RatField m K}
    (hf : ratPDeriv i f = 0) :
    ∃ p' q' : MvPolynomial (Fin m) K,
      q' ≠ 0 ∧ p'.degreeOf i = 0 ∧ q'.degreeOf i = 0 ∧
      f = ratEmb m K p' / ratEmb m K q' := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  revert hf
  refine Localization.induction_on f fun ⟨p, s⟩ hf => ?_
  dsimp only at hf
  set q : MvPolynomial (Fin m) K := s.1
  have hq : q ≠ 0 := nonZeroDivisors.ne_zero s.2
  rw [ratPDeriv_mk] at hf
  have hwr : q * pderiv i p = p * pderiv i q := by
    have h0 : (Localization.mk (q * pderiv i p - p * pderiv i q) (s * s) : RatField m K) =
        Localization.mk 0 1 := by
      simpa [Localization.mk_zero] using hf
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h0
    obtain ⟨c, hc⟩ := h0
    have hc0 : (c : MvPolynomial (Fin m) K) ≠ 0 := nonZeroDivisors.ne_zero c.2
    simp only [Submonoid.coe_one, one_mul, mul_zero] at hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hc0)
  obtain ⟨c, hqc⟩ := exists_const_aeval_update_ne_zero i hq
  let evc : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin m) K :=
    aeval (update (X : Fin m → MvPolynomial (Fin m) K) i (C c))
  set p' := evc p
  set q' := evc q
  have hdeg_evc : ∀ Q : MvPolynomial (Fin m) K, (evc Q).degreeOf i = 0 := by
    intro Q
    rw [← pderiv_eq_zero_iff_degreeOf_eq_zero]
    induction Q using MvPolynomial.induction_on with
    | C a => simp [evc]
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | mul_X a j ha =>
      rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ha, mul_zero, add_zero]
      dsimp only [evc]; rw [aeval_X]
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, pderiv_X_of_ne hj]
  have hp'_d : p'.degreeOf i = 0 := hdeg_evc p
  have hq'_d : q'.degreeOf i = 0 := hdeg_evc q
  have hH_zero : p * q' - q * p' = 0 := by
    set H := p * q' - q * p'
    have hH_ode : q * pderiv i H = H * pderiv i q := by
      have hp'0 : pderiv i p' = 0 := pderiv_eq_zero_of_degreeOf_eq_zero hp'_d
      have hq'0 : pderiv i q' = 0 := pderiv_eq_zero_of_degreeOf_eq_zero hq'_d
      have hpdH : pderiv i H = q' * pderiv i p - p' * pderiv i q := by
        dsimp only [H]
        simp only [map_sub, Derivation.leibniz, smul_eq_mul, hp'0, hq'0, mul_zero, zero_add]
        try ring
      rw [hpdH]
      linear_combination q' * hwr
    have hH_evc : evc H = 0 := by
      dsimp only [H]
      simp only [map_sub, map_mul, p', q']
      have hidem : ∀ Q : MvPolynomial (Fin m) K, evc (evc Q) = evc Q := fun Q => by
        dsimp only [evc]
        rw [aeval_comp_aeval]
        congr 2; funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      rw [hidem, hidem]; ring
    -- Prove `H = 0` by strong induction on `H.degreeOf i` via `linear_sub_dvd_sub_aeval`
    have hlin_deg : (X i - C c : MvPolynomial (Fin m) K).degreeOf i = 1 := by
      have h1 : (X i - C c : MvPolynomial (Fin m) K).degreeOf i ≤ 1 := by
        rw [sub_eq_add_neg]
        exact le_trans (degreeOf_add_le _ _ _) (max_le (by rw [degreeOf_X]; simp)
          (by rw [degreeOf_neg, degreeOf_C]; omega))
      have h2 : 1 ≤ (X i - C c : MvPolynomial (Fin m) K).degreeOf i := by
        have hc1 : (X i - C c : MvPolynomial (Fin m) K).coeff (Finsupp.single i 1) = 1 := by
          rw [coeff_sub, coeff_X, coeff_C]
          have hne : (0 : Fin m →₀ ℕ) ≠ Finsupp.single i 1 := by
            intro h0; have := congrArg (fun f : Fin m →₀ ℕ => f i) h0; simp at this
          simp [hne]
        have := le_degreeOf_of_mem_support i (mem_support_iff.mpr (by rw [hc1]; exact one_ne_zero))
        simpa using this
      omega
    have hlin_ne : (X i - C c : MvPolynomial (Fin m) K) ≠ 0 := by
      intro h0; rw [h0, degreeOf_zero] at hlin_deg; omega
    have hlin_evc : evc (X i - C c) = 0 := by simp [evc]
    have hlin_pd : pderiv i (X i - C c) = 1 := by simp
    -- Factor out `(X i - C c) ^ k` maximally from `H`
    by_contra hH_ne
    have hmax : ∀ (d : ℕ) (U : MvPolynomial (Fin m) K), U.degreeOf i ≤ d → U ≠ 0 →
        ∃ (k : ℕ) (V : MvPolynomial (Fin m) K), evc V ≠ 0 ∧ U = (X i - C c) ^ k * V := by
      intro d
      induction d with
      | zero =>
        intro U hd hUne
        refine ⟨0, U, ?_, by simp⟩
        have hU0 : U.degreeOf i = 0 := Nat.eq_zero_of_le_zero hd
        have heqU : evc U = U := by
          have h1 := aeval_eq_of_degreeOf_eq_zero hU0
            (f := update (X : Fin m → MvPolynomial (Fin m) K) i (C c)) (g := X)
            (fun j hj => by simp [hj])
          simpa only [evc, aeval_X_self] using h1
        rwa [heqU]
      | succ d ih =>
        intro U hd hUne
        by_cases hev : evc U = 0
        · have hdvd : (X i - C c) ∣ U := by
            have := linear_sub_dvd_sub_aeval i (Q := C c) U
            change (X i - C c) ∣ U - evc U at this
            rwa [hev, sub_zero] at this
          obtain ⟨U₁, hU₁⟩ := hdvd
          have hU₁_ne : U₁ ≠ 0 := right_ne_zero_of_mul (hU₁ ▸ hUne)
          have hdeg_eq := degreeOf_mul_eq (n := i) hlin_ne hU₁_ne
          rw [← hU₁, hlin_deg] at hdeg_eq
          obtain ⟨k, V, hVne, hU₁_eq⟩ := ih U₁ (by omega) hU₁_ne
          exact ⟨k + 1, V, hVne, by rw [hU₁, hU₁_eq, pow_succ']; ring⟩
        · exact ⟨0, U, hev, by simp⟩
    obtain ⟨k, V, hVne, hH_eq⟩ := hmax (H.degreeOf i) H le_rfl hH_ne
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hk' : k = 0 := by omega
      subst hk'; simp only [pow_zero, one_mul] at hH_eq
      exact hVne (hH_eq ▸ hH_evc)
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hpd_pow : pderiv i ((X i - C c) ^ (k' + 1)) = C ((k' + 1 : ℕ) : K) * (X i - C c) ^ k' := by
      rw [Derivation.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul, hlin_pd, mul_one,
        nsmul_eq_mul, ← map_natCast C]
    rw [hH_eq, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hpd_pow, pow_succ'] at hH_ode
    have hfac : (X i - C c) ^ k' * (q * (C ((k' + 1 : ℕ) : K) * V + (X i - C c) * pderiv i V) -
        (X i - C c) * V * pderiv i q) = 0 := by
      linear_combination hH_ode
    have hrem : q * (C ((k' + 1 : ℕ) : K) * V + (X i - C c) * pderiv i V) -
        (X i - C c) * V * pderiv i q = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero k' hlin_ne)
    have hev0 := congrArg evc hrem
    simp only [map_sub, map_add, map_mul, hlin_evc, zero_mul, add_zero, sub_zero, map_zero] at hev0
    have hevC : evc (C ((k' + 1 : ℕ) : K)) = C ((k' + 1 : ℕ) : K) := by simp [evc]
    rw [hevC] at hev0
    have hcast : C ((k' + 1 : ℕ) : K) ≠ (0 : MvPolynomial (Fin m) K) :=
      C_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k'))
    exact hVne ((mul_eq_zero.mp ((mul_eq_zero.mp hev0).resolve_left hqc)).resolve_left hcast)
  refine ⟨p', q', hqc, hp'_d, hq'_d, ?_⟩
  have hmk : (Localization.mk p s : RatField m K) = ratEmb m K p / ratEmb m K q := by
    rw [eq_div_iff (show ratEmb m K q ≠ 0 from fun h => hq (ratEmb_injective m (by simpa using h)))]
    change Localization.mk p s * Localization.mk q 1 = Localization.mk p 1
    rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp [q, mul_comm]⟩
  rw [hmk, div_eq_div_iff (fun h => hq (ratEmb_injective m (by simpa using h)))
    (fun h => hqc (ratEmb_injective m (by simpa using h)))]
  rw [← map_mul, ← map_mul]
  exact congrArg (ratEmb m K) (by linear_combination hH_zero)

/-- In characteristic zero, a polynomial of positive `totalDegree` has some partial derivative that
is nonzero and of strictly smaller `totalDegree`. -/
theorem exists_pderiv_ne_zero_totalDegree_lt [CharZero K] {n : ℕ} {P : MvPolynomial (Fin n) K}
    (hpos : 0 < P.totalDegree) :
    ∃ i : Fin n, pderiv i P ≠ 0 ∧ (pderiv i P).totalDegree < P.totalDegree := by
  have hPne : P ≠ 0 := fun h => by rw [h, totalDegree_zero] at hpos; omega
  have hsup_ne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hPne
  obtain ⟨m, hm, hdeg⟩ := Finset.exists_mem_eq_sup P.support hsup_ne (fun s => s.sum fun _ e => e)
  have hm_sum : m.sum (fun _ e => e) = P.totalDegree := by
    rw [totalDegree]; exact hdeg.symm
  have hex_i : ∃ i : Fin n, 0 < m i := by
    by_contra hall
    push Not at hall
    have hm0 : m.sum (fun _ e => e) = 0 := by
      rw [Finsupp.sum]
      exact Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall i)
    omega
  obtain ⟨i, hi⟩ := hex_i
  let m' : Fin n →₀ ℕ := m - Finsupp.single i 1
  have hm_eq : m' + Finsupp.single i 1 = m := by
    ext j
    simp only [m', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
    by_cases hj : j = i
    · subst hj; simp [Nat.sub_add_cancel hi]
    · simp [hj]
  have hpd_ne : pderiv i P ≠ 0 := by
    intro h0
    have hc := congrArg (fun Q : MvPolynomial (Fin n) K => Q.coeff m') h0
    rw [coeff_pderiv, hm_eq] at hc
    change P.coeff m * ((m' i : K) + 1) = 0 at hc
    have hcast : ((m' i : K) + 1) ≠ 0 := by
      rw [← Nat.cast_add_one]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    exact (mem_support_iff.mp hm) ((mul_eq_zero.mp hc).resolve_right hcast)
  have hlt : (pderiv i P).totalDegree < P.totalDegree := by
    rw [totalDegree]
    refine (Finset.sup_lt_iff hpos).mpr fun s hs => ?_
    rw [mem_support_iff, coeff_pderiv] at hs
    have hs_mem : s + Finsupp.single i 1 ∈ P.support := mem_support_iff.mpr (left_ne_zero_of_mul hs)
    have hle : (s + Finsupp.single i 1).sum (fun _ e => e) ≤ P.totalDegree :=
      le_totalDegree hs_mem
    have hadd : (s + Finsupp.single i 1).sum (fun _ e => e) = s.sum (fun _ e => e) + 1 := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    omega
  exact ⟨i, hpd_ne, hlt⟩

/-- **Jacobian injectivity criterion**: in characteristic zero, if the `n × n` Jacobian matrix
`J_{k, j} = ratPDeriv (e j) (u k)` of `u : Fin n → RatField m K` has nonzero determinant, then
`aeval u : MvPolynomial (Fin n) K →+* RatField m K` is injective (`aeval u P = 0 → P = 0`). -/
theorem aeval_injective_of_jacDet_ne_zero [CharZero K] {n m : ℕ}
    (u : Fin n → RatField m K) (e : Fin n → Fin m)
    (hdet : (Matrix.of fun k j : Fin n => ratPDeriv (e j) (u k)).det ≠ 0) :
    Function.Injective (aeval u : MvPolynomial (Fin n) K →ₐ[K] RatField m K) := by
  suffices hker : ∀ P : MvPolynomial (Fin n) K, aeval u P = 0 → P = 0 by
    intro P Q hPQ
    exact sub_eq_zero.mp (hker (P - Q) (by rw [map_sub, hPQ, sub_self]))
  intro P hP
  by_contra hPne
  have hex : ∃ d : ℕ, ∃ Q : MvPolynomial (Fin n) K, Q ≠ 0 ∧ Q.totalDegree = d ∧ aeval u Q = 0 :=
    ⟨P.totalDegree, P, hPne, rfl, hP⟩
  classical
  let d₀ := Nat.find hex
  obtain ⟨Q, hQne, hQdeg, hQev⟩ := Nat.find_spec hex
  have hQpos : 0 < Q.totalDegree := by
    by_contra h0
    have hd0 : Q.totalDegree = 0 := Nat.eq_zero_of_le_zero (by omega)
    have hQC : Q = C (Q.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hd0
    have hc0 : Q.coeff 0 ≠ 0 := fun h => hQne (by rw [hQC, h, map_zero])
    rw [hQC, aeval_C] at hQev
    exact hc0 ((map_eq_zero_iff (algebraMap K (RatField m K)) (RingHom.injective _)).mp hQev)
  let J : Matrix (Fin n) (Fin n) (RatField m K) := Matrix.of fun k j => ratPDeriv (e j) (u k)
  let v : Fin n → RatField m K := fun k => aeval u (pderiv k Q)
  have hvJ : Matrix.vecMul v J = 0 := by
    ext j
    simp only [Matrix.vecMul, dotProduct, v, J, Matrix.of_apply, Pi.zero_apply]
    have h1 := congrArg (ratPDeriv (e j)) hQev
    rwa [ratPDeriv_zero, ratPDeriv_aeval] at h1
  have hv0 : v = 0 := by
    have hmul := congrArg (fun w => Matrix.vecMul w J.adjugate) hvJ
    rw [Matrix.zero_vecMul, Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul,
      Matrix.vecMul_one] at hmul
    ext k
    have hk := congrFun hmul k
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
    exact (mul_eq_zero.mp hk).resolve_left hdet
  obtain ⟨i, hpd_ne, hpd_lt⟩ := exists_pderiv_ne_zero_totalDegree_lt hQpos
  have hpd_ev : aeval u (pderiv i Q) = 0 := congrFun hv0 i
  exact Nat.find_min hex (hQdeg ▸ hpd_lt) ⟨pderiv i Q, hpd_ne, rfl, hpd_ev⟩

/-- A `1 × 1` specialization of Jacobian injectivity: if `ratPDeriv i f ≠ 0`, then `f` is
transcendental over `K` (`aeval ![f, 0] P = 0 → P = 0` for `P` with `P.degreeOf 1 = 0`). -/
theorem aeval_uni_ne_zero_of_ratPDeriv_ne_zero [CharZero K] {m : ℕ}
    {i : Fin m} {f : RatField m K} (hf : ratPDeriv i f ≠ 0)
    {P : MvPolynomial (Fin 2) K} (hP1 : P.degreeOf 1 = 0) (hPne : P ≠ 0) :
    aeval (![f, 0] : Fin 2 → RatField m K) P ≠ 0 := by
  let P1 : MvPolynomial (Fin 1) K := aeval (![X 0, 0] : Fin 2 → MvPolynomial (Fin 1) K) P
  have hP_eq : P = rename (![0] : Fin 1 → Fin 2) P1 := by
    rw [rename_eq_aeval_X, aeval_comp_aeval]
    conv_lhs => rw [← aeval_update_zero_of_degreeOf_eq_zero hP1]
    congr 2; funext j; fin_cases j <;> simp
  have hP1_ne : P1 ≠ 0 := fun h => hPne (by rw [hP_eq, h, map_zero])
  have hinj := aeval_injective_of_jacDet_ne_zero (u := ![f]) (e := ![i]) (by
    simpa [Matrix.det_fin_one] using hf)
  intro h0
  rw [hP_eq, aeval_rename] at h0
  have hcomp : (![f, 0] : Fin 2 → RatField m K) ∘ ![0] = ![f] := by funext j; fin_cases j; rfl
  rw [hcomp] at h0
  exact hP1_ne (hinj (h0.trans (map_zero _).symm))

/-- Lift an injective `aeval u : MvPolynomial (Fin n) K →+* F` to a ring homomorphism
`RatField n K →+* F` (automatically injective since `RatField n K` is a field). -/
def fracLiftOfInj {n : ℕ} {F : Type*} [Field F] [Algebra K F]
    (u : Fin n → F) (hinj : Function.Injective (aeval u : MvPolynomial (Fin n) K →ₐ[K] F)) :
    RatField n K →+* F :=
  IsFractionRing.lift (show Function.Injective (aeval u : MvPolynomial (Fin n) K →ₐ[K] F).toRingHom from hinj)

theorem fracLiftOfInj_algebraMap {n : ℕ} {F : Type*} [Field F] [Algebra K F]
    (u : Fin n → F) (hinj : Function.Injective (aeval u : MvPolynomial (Fin n) K →ₐ[K] F))
    (P : MvPolynomial (Fin n) K) :
    fracLiftOfInj u hinj (ratEmb n K P) = aeval u P :=
  IsFractionRing.lift_algebraMap
    (show Function.Injective (aeval u : MvPolynomial (Fin n) K →ₐ[K] F).toRingHom from hinj) P

theorem fracLiftOfInj_algebraMap_K {n : ℕ} {F : Type*} [Field F] [Algebra K F]
    (u : Fin n → F) (hinj : Function.Injective (aeval u : MvPolynomial (Fin n) K →ₐ[K] F))
    (c : K) :
    fracLiftOfInj u hinj (algebraMap K (RatField n K) c) = algebraMap K F c := by
  rw [← ratEmb_C n c, fracLiftOfInj_algebraMap, aeval_C]

end RatPDeriv

/-! ## Section 2: Universal GA cross identity over any commutative `K`-algebra & `DualNumber` -/

section UniversalCross

variable {K : Type*} [Field K]

/-- Given 11 initial coordinates `z : Fin 11 → S` and 4 lower solves `y : Fin 4 → S`, construct the
4 upper cube 7-vectors `upVec z y : Fin 4 → Fin 7 → S`. -/
def upVec {S : Type*} (z : Fin 11 → S) (y : Fin 4 → S) : Fin 4 → Fin 7 → S :=
  ![![z 1, z 5, z 6, z 7, y 0, y 1, y 2],
    ![z 2, z 5, z 8, z 9, y 0, y 1, y 3],
    ![z 3, z 6, z 8, z 10, y 0, y 2, y 3],
    ![z 4, z 7, z 9, z 10, y 1, y 2, y 3]]

/-- Over an infinite field, `lowDen R ≠ 0` whenever `R` is multiaffine with `7 ∈ R.vars`. -/
theorem lowDen_ne_zero [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (h7 : (7 : Fin 8) ∈ R.vars) : lowDen R ≠ 0 := by
  have hA : pivot7Free R ≠ 0 := pivot7Free_ne_zero hR h7
  have hℓ : ∀ ℓ : Fin 4, lowerA (evalP R) ℓ ≠ 0 := fun ℓ => by
    rw [lowerA_eq_rename hR ℓ]
    have hinj : Function.Injective (lowerFaceMap ℓ) := by fin_cases ℓ <;> decide
    exact fun h => hA (rename_injective _ hinj (h.trans (map_zero _).symm))
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hℓ 0) (hℓ 1)) (hℓ 2)) (hℓ 3)

/-- **Universal cleared GA cross identity** over ANY commutative `K`-algebra `S`:
if all four lower pivots `A(z ∘ lowerFaceMap ℓ)` are units `u ℓ : Sˣ` and
`y ℓ = -B(z ∘ lowerFaceMap ℓ) * (u ℓ)⁻¹`, then for every pair `(l, m) : Fin 4 × Fin 4`:
`A(up l) * B(up m) = A(up m) * B(up l)` in `S`. -/
theorem cross_identity_of_isUnit_lowerA [Infinite K] {S : Type*} [CommRing S] [Algebra K S]
    {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (h7 : (7 : Fin 8) ∈ R.vars)
    (hGA : GenericAgree (evalP R))
    (z : Fin 11 → S) (u : Fin 4 → Sˣ)
    (hu : ∀ ℓ : Fin 4, aeval (z ∘ lowerFaceMap ℓ) (pivot7Free R) = (u ℓ : S))
    (l m : Fin 4) :
    let y : Fin 4 → S := fun ℓ => -aeval (z ∘ lowerFaceMap ℓ) (const7Free R) * ↑(u ℓ)⁻¹
    aeval (upVec z y l) (pivot7Free R) * aeval (upVec z y m) (const7Free R) =
      aeval (upVec z y m) (pivot7Free R) * aeval (upVec z y l) (const7Free R) := by
  intro y
  have hq0 : lowDen R ≠ 0 := lowDen_ne_zero hR h7
  have hA_ev : ∀ ℓ : Fin 4, aeval z (lowerA (evalP R) ℓ) = (u ℓ : S) := fun ℓ => by
    rw [lowerA_eq_rename hR ℓ, aeval_rename]; exact hu ℓ
  have hB_ev : ∀ ℓ : Fin 4, aeval z (lowerB (evalP R) ℓ) = aeval (z ∘ lowerFaceMap ℓ) (const7Free R) := fun ℓ => by
    rw [lowerB_eq_rename hR ℓ, aeval_rename]
  have hq_unit : IsUnit (aeval z (lowDen R)) := by
    rw [lowDen, map_mul, map_mul, map_mul, hA_ev 0, hA_ev 1, hA_ev 2, hA_ev 3]
    exact (((u 0).isUnit.mul (u 1).isUnit).mul (u 2).isUnit).mul (u 3).isUnit
  let φ : Localization.Away (lowDen R) →+* S :=
    IsLocalization.Away.lift (S := Localization.Away (lowDen R)) (lowDen R) (g := (aeval z).toRingHom) hq_unit
  have hφ_alg : ∀ f : MvPolynomial (Fin 11) K,
      φ (algebraMap (MvPolynomial (Fin 11) K) (Localization.Away (lowDen R)) f) = aeval z f :=
    fun f => IsLocalization.Away.lift_eq (S := Localization.Away (lowDen R)) (lowDen R) hq_unit f
  have hφ_rat : ∀ (k : Fin 4) (P : MvPolynomial (Fin 7) K),
      φ (ratLocMapHom (upNum R k) (dvd_refl (lowDen R)) P) = aeval (upVec z y k) P := by
    intro k P
    have hhom : φ.comp (ratLocMapHom (upNum R k) (dvd_refl (lowDen R))) =
        (aeval (upVec z y k) : MvPolynomial (Fin 7) K →ₐ[K] S).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
        rw [ratLocMapHom, ratLocHom_C, hφ_alg, aeval_C]
      · intro i
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
        have hmul := congrArg φ (ratLocHom_X_mul_q (upNum R k) (dvd_refl (lowDen R))
          (Localization.Away (lowDen R)) i)
        rw [map_mul, hφ_alg, hφ_alg] at hmul
        refine hq_unit.mul_right_cancel ?_
        rw [ratLocMapHom, hmul]
        have hq_eq : aeval z (lowDen R) = (u 0 : S) * (u 1 : S) * (u 2 : S) * (u 3 : S) := by
          rw [lowDen, map_mul, map_mul, map_mul, hA_ev 0, hA_ev 1, hA_ev 2, hA_ev 3]
        have hinv : ∀ ℓ : Fin 4, (↑(u ℓ)⁻¹ : S) * (u ℓ : S) = 1 := fun ℓ => Units.inv_mul (u ℓ)
        fin_cases k <;> fin_cases i <;>
          dsimp only [upNum, upVec, y] <;>
          simp only [Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            map_mul, map_neg, aeval_X, hA_ev, hB_ev, hq_eq] <;>
          (try ring) <;>
          (first
            | (have := hinv 0; linear_combination (aeval (z ∘ lowerFaceMap 0) (const7Free R) * (u 1 : S) * (u 2 : S) * (u 3 : S)) * this)
            | (have := hinv 1; linear_combination (aeval (z ∘ lowerFaceMap 1) (const7Free R) * (u 0 : S) * (u 2 : S) * (u 3 : S)) * this)
            | (have := hinv 2; linear_combination (aeval (z ∘ lowerFaceMap 2) (const7Free R) * (u 0 : S) * (u 1 : S) * (u 3 : S)) * this)
            | (have := hinv 3; linear_combination (aeval (z ∘ lowerFaceMap 3) (const7Free R) * (u 0 : S) * (u 1 : S) * (u 2 : S)) * this))
    exact RingHom.congr_fun hhom P
  have hcr := congrArg φ (cross_identity_away_all hR hGA hq0 l m)
  simpa only [map_mul, hφ_rat] using hcr

/-- Specialization of `cross_identity_of_isUnit_lowerA` to a field `F`. -/
theorem cross_identity_field [Infinite K] {F : Type*} [Field F] [Algebra K F]
    {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (h7 : (7 : Fin 8) ∈ R.vars)
    (hGA : GenericAgree (evalP R))
    (z : Fin 11 → F)
    (hA : ∀ ℓ : Fin 4, aeval (z ∘ lowerFaceMap ℓ) (pivot7Free R) ≠ 0)
    (l m : Fin 4) :
    let y : Fin 4 → F := fun ℓ =>
      -aeval (z ∘ lowerFaceMap ℓ) (const7Free R) / aeval (z ∘ lowerFaceMap ℓ) (pivot7Free R)
    aeval (upVec z y l) (pivot7Free R) * aeval (upVec z y m) (const7Free R) =
      aeval (upVec z y m) (pivot7Free R) * aeval (upVec z y l) (const7Free R) := by
  let u : Fin 4 → Fˣ := fun ℓ => Units.mk0 _ (hA ℓ)
  simpa only [u, Units.val_mk0, Units.val_inv_eq_inv_val, div_eq_mul_inv] using
    cross_identity_of_isUnit_lowerA hR h7 hGA z u (fun _ => rfl) l m

/-! ### `DualNumber F` evaluation and first-order derivative helpers -/

/-- The `K`-algebra structure on `DualNumber F` induced by `[Algebra K F]`. -/
def dualAlgMap {F : Type*} [Field F] [Algebra K F] : K →+* DualNumber F :=
  (TrivSqZeroExt.inlHom F F).comp (algebraMap K F)

theorem aeval_dual_fst {F : Type*} [Field F] [Algebra K F] {n : ℕ}
    (u : Fin n → DualNumber F) (P : MvPolynomial (Fin n) K) :
    (aeval u P).fst = aeval (fun i => (u i).fst) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C]
    rfl
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp => simp [map_mul, hp]

theorem aeval_dual_snd {F : Type*} [Field F] [Algebra K F] {n : ℕ}
    (u : Fin n → DualNumber F) (P : MvPolynomial (Fin n) K) :
    (aeval u P).snd = ∑ i : Fin n, aeval (fun j => (u j).fst) (pderiv i P) * (u i).snd := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
    rfl
  | add p q hp hq =>
    simp only [map_add, TrivSqZeroExt.snd_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p k hp =>
    simp only [map_mul, aeval_X, TrivSqZeroExt.snd_mul, aeval_dual_fst, hp, Derivation.leibniz,
      pderiv_X, smul_eq_mul, op_smul_eq_mul, Pi.single_apply, map_add, apply_ite (aeval _),
      map_one, map_zero]
    rw [Finset.sum_mul]
    have hsplit : ∑ i : Fin n, (aeval (fun j => (u j).fst) p * (if k = i then 1 else 0) +
          (u k).fst * aeval (fun j => (u j).fst) (pderiv i p)) * (u i).snd =
        (∑ i : Fin n, aeval (fun j => (u j).fst) p * (if k = i then 1 else 0) * (u i).snd) +
        (∑ i : Fin n, (u k).fst * aeval (fun j => (u j).fst) (pderiv i p) * (u i).snd) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [hsplit]
    have h1 : ∑ i : Fin n, aeval (fun j => (u j).fst) p * (if k = i then 1 else 0) * (u i).snd =
        aeval (fun j => (u j).fst) p * (u k).snd := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [Ne.symm hik]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : ∑ i : Fin n, (u k).fst * aeval (fun j => (u j).fst) (pderiv i p) * (u i).snd =
        ∑ i : Fin n, aeval (fun j => (u j).fst) (pderiv i p) * (u i).snd * (u k).fst :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [h1, h2]

/-- Explicit unit in `DualNumber F` when `.fst ≠ 0`. -/
def dualUnit {F : Type*} [Field F] (a : DualNumber F) (ha : a.fst ≠ 0) : (DualNumber F)ˣ where
  val := a
  inv := TrivSqZeroExt.inl a.fst⁻¹ + TrivSqZeroExt.inr (-a.snd * a.fst⁻¹ * a.fst⁻¹)
  val_inv := by
    ext
    · simp [ha]
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
        TrivSqZeroExt.snd_one, smul_eq_mul, op_smul_eq_mul, add_zero, zero_add]
      field_simp [ha]; ring
  inv_val := by
    ext
    · simp [ha]
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
        TrivSqZeroExt.snd_one, smul_eq_mul, op_smul_eq_mul, add_zero, zero_add]
      field_simp [ha]; ring

theorem dual_solve_fst {F : Type*} [Field F] [Algebra K F]
    {R : MvPolynomial (Fin 8) K} (v : Fin 7 → DualNumber F)
    (hA : (aeval v (pivot7Free R)).fst ≠ 0) :
    (-aeval v (const7Free R) * ↑(dualUnit (aeval v (pivot7Free R)) hA)⁻¹).fst =
      -aeval (fun i => (v i).fst) (const7Free R) / aeval (fun i => (v i).fst) (pivot7Free R) := by
  change (-(aeval v (const7Free R)) * (TrivSqZeroExt.inl (aeval v (pivot7Free R)).fst⁻¹ +
    TrivSqZeroExt.inr (-(aeval v (pivot7Free R)).snd * (aeval v (pivot7Free R)).fst⁻¹ *
      (aeval v (pivot7Free R)).fst⁻¹))).fst = _
  simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_neg, TrivSqZeroExt.fst_add,
    TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, aeval_dual_fst, div_eq_mul_inv]

theorem dual_solve_snd {F : Type*} [Field F] [Algebra K F]
    {R : MvPolynomial (Fin 8) K} (v : Fin 7 → DualNumber F)
    (hA : (aeval v (pivot7Free R)).fst ≠ 0) :
    let v₀ := fun i => (v i).fst
    let y₀ := -aeval v₀ (const7Free R) / aeval v₀ (pivot7Free R)
    (-aeval v (const7Free R) * ↑(dualUnit (aeval v (pivot7Free R)) hA)⁻¹).snd =
      ∑ i : Fin 7,
        (-(aeval v₀ (pderiv i (const7Free R)) + y₀ * aeval v₀ (pderiv i (pivot7Free R))) /
          aeval v₀ (pivot7Free R)) * (v i).snd := by
  intro v₀ y₀
  have hA0 : aeval v₀ (pivot7Free R) ≠ 0 := by rwa [aeval_dual_fst] at hA
  change (-(aeval v (const7Free R)) * (TrivSqZeroExt.inl (aeval v (pivot7Free R)).fst⁻¹ +
    TrivSqZeroExt.inr (-(aeval v (pivot7Free R)).snd * (aeval v (pivot7Free R)).fst⁻¹ *
      (aeval v (pivot7Free R)).fst⁻¹))).snd = _
  simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_neg, TrivSqZeroExt.snd_neg,
    TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
    TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, add_zero, zero_add,
    aeval_dual_fst, aeval_dual_snd, smul_eq_mul, op_smul_eq_mul]
  simp only [← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [y₀, v₀] at hA0 ⊢
  field_simp [hA0]
  ring

end UniversalCross

/-! ## Section 3: Coordinates, `M₃`/`M₁`/`L₁₂`/`L₂₃`, and `Symmetry.gen 2` transport -/

section SubspacesAndTransport

variable {K : Type*} [Field K]

/-- Univariate evaluation of `P : MvPolynomial (Fin 2) K` (independent of `X 1`) at `t`. -/
def evalUni {L : Type*} [CommRing L] [Algebra K L] (P : MvPolynomial (Fin 2) K) (t : L) : L :=
  aeval (![t, 0] : Fin 2 → L) P

/-- The exit rational function `ψ(t) = -δ₂(t) / γ₂(t)` associated to `c₀₂ : MvPolynomial (Fin 2) K`. -/
def psiVal {L : Type*} [Field L] [Algebra K L] (c₀₂ : MvPolynomial (Fin 2) K) (t : L) : L :=
  -(evalUni (aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂) t) /
    (evalUni (pderiv (1 : Fin 2) c₀₂) t)

theorem fracLiftOfInj_psiVal {n : ℕ} {F : Type*} [Field F] [Algebra K F]
    (u : Fin n → F) (hinj : Function.Injective (aeval u : MvPolynomial (Fin n) K →ₐ[K] F))
    (c₀₂ : MvPolynomial (Fin 2) K) (k : Fin n) :
    fracLiftOfInj u hinj (psiVal c₀₂ (ratEmb n K (X k))) = psiVal c₀₂ (u k) := by
  simp only [psiVal, evalUni, map_div₀, map_neg]
  have hmap : ∀ Q : MvPolynomial (Fin 2) K,
      fracLiftOfInj u hinj (aeval (![ratEmb n K (X k), 0] : Fin 2 → RatField n K) Q) =
        aeval (![u k, 0] : Fin 2 → F) Q := fun Q => by
    have hh : (fracLiftOfInj u hinj).comp
          (aeval (![ratEmb n K (X k), 0] : Fin 2 → RatField n K) :
            MvPolynomial (Fin 2) K →ₐ[K] RatField n K).toRingHom =
        (aeval (![u k, 0] : Fin 2 → F) : MvPolynomial (Fin 2) K →ₐ[K] F).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
        exact fracLiftOfInj_algebraMap_K u hinj c
      · intro j; fin_cases j <;> simp [fracLiftOfInj_algebraMap]
    exact RingHom.congr_fun hh Q
  rw [hmap, hmap]

/-- Restriction map for `L₁₂ = {X₁ = X₂}` in `MvPolynomial (Fin 7) K`. -/
def restrictL12 (K : Type*) [Field K] : Fin 7 → MvPolynomial (Fin 7) K :=
  ![X 0, X 1, X 1, X 3, X 4, X 5, X 6]

/-- Restriction map for `L₂₃ = {X₂ = X₃}` in `MvPolynomial (Fin 7) K`. -/
def restrictL23 (K : Type*) [Field K] : Fin 7 → MvPolynomial (Fin 7) K :=
  ![X 0, X 1, X 2, X 2, X 4, X 5, X 6]

/-- Generic point of `M₃ = {X₁ = X₂, X₅ = X₆}` in `RatField 5 K` (variables `(x, p, z, q, r)`). -/
def ptM3 (K : Type*) [Field K] : Fin 7 → RatField 5 K :=
  let e := ratEmb 5 K
  ![e (X 0), e (X 1), e (X 1), e (X 2), e (X 3), e (X 4), e (X 4)]

/-- Generic point of `M₁ = {X₂ = X₃, X₄ = X₅}` in `RatField 5 K` (variables `(x, p, z, q, r)` with `ptM1 = ptM3 ∘ rev7`). -/
def ptM1 (K : Type*) [Field K] : Fin 7 → RatField 5 K :=
  let e := ratEmb 5 K
  ![e (X 0), e (X 2), e (X 1), e (X 1), e (X 4), e (X 4), e (X 3)]

/-- Generic point of `M₃^φ = {X₁ = X₂, X₅ = X₆, X₄ = ψ(X₁)}` in `RatField 4 K` (variables `(x, p, z, r)`). -/
def ptM3Phi (c₀₂ : MvPolynomial (Fin 2) K) : Fin 7 → RatField 4 K :=
  let e := ratEmb 4 K
  ![e (X 0), e (X 1), e (X 1), e (X 2), psiVal c₀₂ (e (X 1)), e (X 3), e (X 3)]

/-- Generic point of `M₁^φ = {X₂ = X₃, X₄ = X₅, X₆ = ψ(X₂)}` in `RatField 4 K` (`ptM1Phi = ptM3Phi ∘ rev7`). -/
def ptM1Phi (c₀₂ : MvPolynomial (Fin 2) K) : Fin 7 → RatField 4 K :=
  let e := ratEmb 4 K
  ![e (X 0), e (X 2), e (X 1), e (X 1), e (X 3), e (X 3), psiVal c₀₂ (e (X 1))]

/-- Cleared polynomial restriction of `P` (affine in `X 4`) to `M₃^φ` in `MvPolynomial (Fin 4) K`,
clearing the denominator `γ₂(X 1)` of `X 4 = -δ₂(X 1) / γ₂(X 1)`. -/
def evalM3PhiCleared (c₀₂ : MvPolynomial (Fin 2) K) (P : MvPolynomial (Fin 7) K) :
    MvPolynomial (Fin 4) K :=
  let γ₂ := pderiv (1 : Fin 2) c₀₂
  let δ₂ := aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂
  aeval (![X 1, 0] : Fin 2 → MvPolynomial (Fin 4) K) γ₂ *
    aeval (![X 0, X 1, X 1, X 2, 0, X 3, X 3] : Fin 7 → MvPolynomial (Fin 4) K)
      (aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 4 0) P) -
  aeval (![X 1, 0] : Fin 2 → MvPolynomial (Fin 4) K) δ₂ *
    aeval (![X 0, X 1, X 1, X 2, 0, X 3, X 3] : Fin 7 → MvPolynomial (Fin 4) K) (pderiv 4 P)

/-- Cleared polynomial restriction of `P` (affine in `X 6`) to `M₁^φ` in `MvPolynomial (Fin 4) K`,
clearing the denominator `γ₂(X 1)` of `X 6 = -δ₂(X 1) / γ₂(X 1)`. -/
def evalM1PhiCleared (c₀₂ : MvPolynomial (Fin 2) K) (P : MvPolynomial (Fin 7) K) :
    MvPolynomial (Fin 4) K :=
  let γ₂ := pderiv (1 : Fin 2) c₀₂
  let δ₂ := aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂
  aeval (![X 1, 0] : Fin 2 → MvPolynomial (Fin 4) K) γ₂ *
    aeval (![X 0, X 2, X 1, X 1, X 3, X 3, 0] : Fin 7 → MvPolynomial (Fin 4) K)
      (aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 6 0) P) -
  aeval (![X 1, 0] : Fin 2 → MvPolynomial (Fin 4) K) δ₂ *
    aeval (![X 0, X 2, X 1, X 1, X 3, X 3, 0] : Fin 7 → MvPolynomial (Fin 4) K) (pderiv 6 P)

theorem ptM3_comp_rev7 : ptM3 K ∘ rev7 = ptM1 K := by
  funext i; fin_cases i <;> rfl

theorem ptM3Phi_comp_rev7 (c₀₂ : MvPolynomial (Fin 2) K) :
    ptM3Phi c₀₂ ∘ rev7 = ptM1Phi c₀₂ := by
  funext i; fin_cases i <;> rfl

theorem evalM3PhiCleared_rename_rev7 (c₀₂ : MvPolynomial (Fin 2) K) (P : MvPolynomial (Fin 7) K) :
    evalM3PhiCleared c₀₂ (rename rev7 P) = evalM1PhiCleared c₀₂ P := by
  dsimp only [evalM3PhiCleared, evalM1PhiCleared]
  have h1 : aeval (![X 0, X 1, X 1, X 2, 0, X 3, X 3] : Fin 7 → MvPolynomial (Fin 4) K)
        (aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 4 0) (rename rev7 P)) =
      aeval (![X 0, X 2, X 1, X 1, X 3, X 3, 0] : Fin 7 → MvPolynomial (Fin 4) K)
        (aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 6 0) P) := by
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => rw [map_add, map_add, map_add, map_add, map_add, hp, hq]
    | mul_X p j hp =>
      rw [map_mul, map_mul, map_mul, map_mul, map_mul, rename_X, aeval_X, aeval_X, hp]
      congr 1; fin_cases j <;> simp [rev7]
  have h2 : aeval (![X 0, X 1, X 1, X 2, 0, X 3, X 3] : Fin 7 → MvPolynomial (Fin 4) K)
        (pderiv 4 (rename rev7 P)) =
      aeval (![X 0, X 2, X 1, X 1, X 3, X 3, 0] : Fin 7 → MvPolynomial (Fin 4) K)
        (pderiv 6 P) := by
    rw [pderiv_rename_equiv, aeval_rename]
    have h4 : rev7.symm (4 : Fin 7) = 6 := rfl
    rw [h4]
    congr 2; funext i; fin_cases i <;> rfl
  rw [h1, h2]

theorem ratEmb_evalM3PhiCleared {c₀₂ : MvPolynomial (Fin 2) K}
    {P : MvPolynomial (Fin 7) K} (hP4 : P.degreeOf 4 ≤ 1)
    (hγ : evalUni (pderiv (1 : Fin 2) c₀₂) (ratEmb 4 K (X 1)) ≠ 0) :
    ratEmb 4 K (evalM3PhiCleared c₀₂ P) =
      evalUni (pderiv (1 : Fin 2) c₀₂) (ratEmb 4 K (X 1)) * aeval (ptM3Phi c₀₂) P := by
  set γ₂ := pderiv (1 : Fin 2) c₀₂
  set δ₂ := aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂
  obtain ⟨hdec, hP4_d, hP0_d⟩ := affine_decomp_var (4 : Fin 7) hP4
  conv_rhs => rw [hdec]
  simp only [map_add, map_mul, aeval_X, ptM3Phi, Matrix.cons_val]
  have h1 : aeval (ptM3Phi c₀₂) (pderiv 4 P) =
      ratEmb 4 K (aeval (![X 0, X 1, X 1, X 2, 0, X 3, X 3] : Fin 7 → MvPolynomial (Fin 4) K) (pderiv 4 P)) := by
    rw [aeval_eq_of_degreeOf_eq_zero hP4_d (f := ptM3Phi c₀₂)
      (g := ![ratEmb 4 K (X 0), ratEmb 4 K (X 1), ratEmb 4 K (X 1), ratEmb 4 K (X 2), 0,
        ratEmb 4 K (X 3), ratEmb 4 K (X 3)])
      (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj), ratEmb_aeval]
    congr 2; funext i; fin_cases i <;> simp
  have h2 : aeval (ptM3Phi c₀₂) (aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 4 0) P) =
      ratEmb 4 K (aeval (![X 0, X 1, X 1, X 2, 0, X 3, X 3] : Fin 7 → MvPolynomial (Fin 4) K)
        (aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 4 0) P)) := by
    rw [aeval_eq_of_degreeOf_eq_zero hP0_d (f := ptM3Phi c₀₂)
      (g := ![ratEmb 4 K (X 0), ratEmb 4 K (X 1), ratEmb 4 K (X 1), ratEmb 4 K (X 2), 0,
        ratEmb 4 K (X 3), ratEmb 4 K (X 3)])
      (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj), ratEmb_aeval]
    congr 2; funext i; fin_cases i <;> simp
  have hγ_emb : ratEmb 4 K (aeval (![X 1, 0] : Fin 2 → MvPolynomial (Fin 4) K) γ₂) =
      evalUni γ₂ (ratEmb 4 K (X 1)) := by
    rw [ratEmb_aeval]; dsimp only [evalUni]; congr 2; funext i; fin_cases i <;> simp
  have hδ_emb : ratEmb 4 K (aeval (![X 1, 0] : Fin 2 → MvPolynomial (Fin 4) K) δ₂) =
      evalUni δ₂ (ratEmb 4 K (X 1)) := by
    rw [ratEmb_aeval]; dsimp only [evalUni]; congr 2; funext i; fin_cases i <;> simp
  dsimp only [evalM3PhiCleared]
  rw [map_sub, map_mul, map_mul, hγ_emb, hδ_emb, ← h1, ← h2]
  change evalUni γ₂ (ratEmb 4 K (X 1)) * aeval (ptM3Phi c₀₂) _ -
      evalUni δ₂ (ratEmb 4 K (X 1)) * aeval (ptM3Phi c₀₂) _ =
    evalUni γ₂ (ratEmb 4 K (X 1)) *
      (psiVal c₀₂ (ratEmb 4 K (X 1)) * aeval (ptM3Phi c₀₂) _ + aeval (ptM3Phi c₀₂) _)
  dsimp only [psiVal, γ₂, δ₂] at hγ ⊢
  field_simp [hγ]
  ring

/-- `Symmetry.gen 2` preserves `GoodRule`. -/
theorem goodRule_rename_gen2 {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R) :
    GoodRule (rename (Symmetry.gen 2) R) :=
  ⟨polyMA_rename_gen_two hGood.1,
   (irreducible_rename_iff R).mpr hGood.2.1,
   vars_rename_eq_univ R hGood.2.2.1,
   (genericAgree_rename_iff R).mpr hGood.2.2.2⟩

/-- `Symmetry.gen 2` leaves `levelPoly` identically unchanged! -/
theorem levelPoly_rename_gen2 (R : MvPolynomial (Fin 8) K) :
    levelPoly (rename (Symmetry.gen 2) R) = levelPoly R := by
  dsimp only [levelPoly]
  rw [rename_rename]
  have hcomp : levelMap ∘ (Symmetry.gen 2) = levelMap := by funext i; fin_cases i <;> rfl
  rw [hcomp]

/-- `Symmetry.gen 2` preserves `IsD2MovingShape`. -/
theorem isD2MovingShape_rename_gen2 {R : MvPolynomial (Fin 8) K} (hMov : IsD2MovingShape R) :
    IsD2MovingShape (rename (Symmetry.gen 2) R) := by
  unfold IsD2MovingShape at hMov ⊢
  rwa [levelPoly_rename_gen2]

/-- Every `pivot7Free R` and `const7Free R` has `degreeOf v ≤ 1` for all `v : Fin 7`. -/
theorem polyMA_pivot7Free {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (v : Fin 7) :
    (pivot7Free R).degreeOf v ≤ 1 := by
  have h1 : (rename Fin.castSucc (pivot7Free R)).degreeOf v.castSucc = (pivot7Free R).degreeOf v :=
    degreeOf_rename_of_injective (Fin.castSucc_injective 7) v
  rw [← h1, rename_castSucc_pivotFree (aff_of_degreeOf_le (hR 7))]
  exact le_trans (degreeOf_pderiv_le' _ _ _) (hR v.castSucc)

theorem polyMA_const7Free {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (v : Fin 7) :
    (const7Free R).degreeOf v ≤ 1 := by
  have h1 : (rename Fin.castSucc (const7Free R)).degreeOf v.castSucc = (const7Free R).degreeOf v :=
    degreeOf_rename_of_injective (Fin.castSucc_injective 7) v
  rw [← h1, rename_castSucc_constFree R]
  change (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0) R).degreeOf v.castSucc ≤ 1
  rw [degreeOf_le_iff]
  intro m hm
  have hle : (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0) R).degreeOf v.castSucc ≤
      R.degreeOf v.castSucc := by
    have hcoeff : ∀ (Q : MvPolynomial (Fin 8) K) (n : Fin 8 →₀ ℕ),
        (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0) Q).coeff n =
          if n 7 = 0 then Q.coeff n else 0 := by
      intro Q n
      induction Q using MvPolynomial.induction_on' generalizing n with
      | monomial s a =>
        rw [aeval_monomial, MvPolynomial.algebraMap_eq]
        by_cases hs7 : s 7 = 0
        · have hprod : s.prod (fun j e => (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0 j) ^ e) =
              monomial s 1 := by
            rw [monomial_eq, map_one, one_mul]
            refine Finsupp.prod_congr fun j hj => ?_
            have hne : j ≠ 7 := fun h => by subst h; exact Finsupp.mem_support_iff.mp hj hs7
            simp [hne]
          rw [hprod, C_mul_monomial, mul_one, coeff_monomial]
          by_cases hsn : s = n
          · subst hsn; simp [hs7]
          · simp [hsn]
        · have h0 : s.prod (fun j e => (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0 j) ^ e) = 0 := by
            rw [Finsupp.prod]
            exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hs7) (by simp [zero_pow hs7])
          rw [h0, mul_zero, coeff_monomial]
          change (0 : K) = _
          by_cases hsn : s = n
          · subst hsn; simp [hs7]
          · simp [hsn]
      | add p q hp hq =>
        rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp, hq]
        split_ifs <;> simp
    rw [degreeOf_le_iff]
    intro s hs
    rw [mem_support_iff, hcoeff] at hs
    split_ifs at hs with hs7
    · exact le_degreeOf_of_mem_support _ (mem_support_iff.mpr hs)
    · exact absurd rfl hs
  exact le_trans (le_degreeOf_of_mem_support _ hm) (le_trans hle (hR v.castSucc))

/-- `c₀₂` exit Wronskian is nonzero in characteristic zero whenever `Irreducible c₀₂`,
`1 ≤ c₀₂.degreeOf 0`, and `c₀₂.degreeOf 1 = 1`. -/
theorem c02_wronskian_ne_zero [CharZero K] {c₀₂ : MvPolynomial (Fin 2) K}
    (hc₂ : Irreducible c₀₂) (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc1 : c₀₂.degreeOf 1 = 1) :
    let γ₂ := pderiv (1 : Fin 2) c₀₂
    let δ₂ := aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂
    γ₂ ≠ 0 ∧ γ₂.degreeOf 1 = 0 ∧ δ₂.degreeOf 1 = 0 ∧
    (γ₂ * pderiv 0 δ₂ - δ₂ * pderiv 0 γ₂) ≠ 0 ∧
    (γ₂ * pderiv 0 δ₂ - δ₂ * pderiv 0 γ₂).degreeOf 1 = 0 := by
  intro γ₂ δ₂
  obtain ⟨hdec, hγ1, hδ1⟩ := affine_decomp_var (1 : Fin 2) (le_of_eq hdc1)
  change c₀₂ = X 1 * γ₂ + δ₂ at hdec
  change γ₂.degreeOf 1 = 0 at hγ1
  change δ₂.degreeOf 1 = 0 at hδ1
  have hγ_ne : γ₂ ≠ 0 := by
    intro h0; rw [h0, mul_zero, zero_add] at hdec; rw [hdec] at hdc1; omega
  have hw1 : (γ₂ * pderiv 0 δ₂ - δ₂ * pderiv 0 γ₂).degreeOf 1 = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [sub_eq_add_neg]
    refine le_trans (degreeOf_add_le _ _ _) (max_le ?_ ?_)
    · exact le_trans (degreeOf_mul_le _ _ _) (by rw [hγ1, zero_add]; exact le_trans (degreeOf_pderiv_le' _ _ _) (by omega))
    · rw [degreeOf_neg]
      exact le_trans (degreeOf_mul_le _ _ _) (by rw [hδ1, zero_add]; exact le_trans (degreeOf_pderiv_le' _ _ _) (by omega))
  refine ⟨hγ_ne, hγ1, hδ1, ?_, hw1⟩
  intro hw0
  have hdvd : γ₂ ∣ δ₂ * pderiv 0 γ₂ := ⟨pderiv 0 δ₂, by linear_combination -hw0⟩
  have hrel : IsRelPrime γ₂ δ₂ := by
    intro d hd1 hd2
    have hd_c : d ∣ c₀₂ := by rw [hdec]; exact dvd_add (dvd_mul_of_dvd_right hd1 _) hd2
    obtain ⟨k, hk⟩ := hd_c
    rcases hc₂.isUnit_or_isUnit hk with hu | hk_u
    · exact hu
    · exfalso
      obtain ⟨m, hm⟩ := hd1
      have hd_d1 : d.degreeOf 1 = 0 := by
        have := degreeOf_mul_eq (n := (1 : Fin 2)) (left_ne_zero_of_mul (hm ▸ hγ_ne))
          (right_ne_zero_of_mul (hm ▸ hγ_ne))
        rw [← hm, hγ1] at this; omega
      have hk_d1 : k.degreeOf 1 = 0 := by
        obtain ⟨v, hv⟩ := hk_u.exists_right_inv
        have hv0 : v ≠ 0 := fun h => by rw [h, mul_zero] at hv; exact zero_ne_one hv
        have := degreeOf_mul_eq (n := (1 : Fin 2)) hk_u.ne_zero hv0
        rw [hv, degreeOf_one] at this; omega
      have := degreeOf_mul_eq (n := (1 : Fin 2)) (left_ne_zero_of_mul (hk ▸ hc₂.ne_zero)) hk_u.ne_zero
      rw [← hk, hdc1, hd_d1, hk_d1] at this; omega
  have hγ_dvd : γ₂ ∣ pderiv 0 γ₂ := hrel.dvd_of_dvd_mul_left hdvd
  have hpdγ : pderiv 0 γ₂ = 0 := by
    by_contra hne
    have hle := degreeOf_le_of_dvd hγ_dvd hne 0
    have hlt : (pderiv 0 γ₂).degreeOf 0 < γ₂.degreeOf 0 := by
      have hpos : 0 < γ₂.degreeOf 0 := by
        by_contra h0; exact hne (pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero (by omega)))
      rw [degreeOf_lt_iff hpos]
      intro m hm
      rw [mem_support_iff, coeff_pderiv] at hm
      have h1 := le_degreeOf_of_mem_support 0 (mem_support_iff.mpr (left_ne_zero_of_mul hm))
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at h1
      omega
    omega
  have hpdδ : pderiv 0 δ₂ = 0 := by
    rw [hpdγ, mul_zero, sub_zero] at hw0
    exact (mul_eq_zero.mp hw0).resolve_left hγ_ne
  have hγ0 : γ₂.degreeOf 0 = 0 := (pderiv_eq_zero_iff_degreeOf_eq_zero 0 γ₂).mp hpdγ
  have hδ0 : δ₂.degreeOf 0 = 0 := (pderiv_eq_zero_iff_degreeOf_eq_zero 0 δ₂).mp hpdδ
  have hc0 : c₀₂.degreeOf 0 = 0 := by
    rw [hdec]
    apply Nat.eq_zero_of_le_zero
    exact le_trans (degreeOf_add_le _ _ _) (max_le
      (le_trans (degreeOf_mul_le _ _ _) (by rw [degreeOf_X, hγ0]; simp)) (by omega))
  omega

/-- Derivative of `psiVal c₀₂ f` in `RatField m K`. -/
theorem ratPDeriv_psiVal [CharZero K] {m : ℕ} (i : Fin m) {c₀₂ : MvPolynomial (Fin 2) K}
    (_hc₂ : Irreducible c₀₂) (hdc1 : c₀₂.degreeOf 1 = 1)
    {f : RatField m K} (hγ : evalUni (pderiv (1 : Fin 2) c₀₂) f ≠ 0) :
    let γ₂ := pderiv (1 : Fin 2) c₀₂
    let δ₂ := aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂
    ratPDeriv i (psiVal c₀₂ f) =
      -(evalUni (γ₂ * pderiv 0 δ₂ - δ₂ * pderiv 0 γ₂) f / (evalUni γ₂ f * evalUni γ₂ f)) *
        ratPDeriv i f := by
  intro γ₂ δ₂
  obtain ⟨_, hγ1, hδ1⟩ := affine_decomp_var (1 : Fin 2) (le_of_eq hdc1)
  have hder_uni : ∀ P : MvPolynomial (Fin 2) K, P.degreeOf 1 = 0 →
      ratPDeriv i (evalUni P f) = evalUni (pderiv 0 P) f * ratPDeriv i f := fun P hP1 => by
    dsimp only [evalUni]
    rw [ratPDeriv_aeval, Fin.sum_univ_two]
    simp [ratPDeriv_zero]
  dsimp only [psiVal]
  rw [ratPDeriv_div i _ _ hγ, ratPDeriv_neg, hder_uni δ₂ hδ1, hder_uni γ₂ hγ1]
  simp only [evalUni, map_sub, map_mul]
  field_simp [hγ]
  ring

end SubspacesAndTransport

/-! ## Section 4: Lemma 104.2(1) and Theorems 105.1–105.2 (`¬ P₄₅`) -/

section NotP45

variable {K : Type*} [Field K]

/-- **Lemma 104.2(1)**: For an irreducible multiaffine full-support rule `R`, the cleared partial
derivative `A * ∂_v B - B * ∂_v A` is nonzero for every slot `v : Fin 7`. -/
theorem wronskian_ne_zero_of_goodRule [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hGood : GoodRule R) (v : Fin 7) :
    pivot7Free R * pderiv v (const7Free R) - const7Free R * pderiv v (pivot7Free R) ≠ 0 := by
  set A := pivot7Free R
  set B := const7Free R
  have hR := hGood.1
  have h7 : (7 : Fin 8) ∈ R.vars := hGood.2.2.1 ▸ Finset.mem_univ 7
  have hA_ne : A ≠ 0 := pivot7Free_ne_zero hR h7
  have hrel : IsRelPrime A B := isRelPrime_pivot7Free_const7Free hR hGood.2.1 h7
  intro hw0
  have hdvd : A ∣ B * pderiv v A := ⟨pderiv v B, by linear_combination -hw0⟩
  have hA_dvd : A ∣ pderiv v A := hrel.dvd_of_dvd_mul_left hdvd
  have hA_deg : A.degreeOf v ≤ 1 := polyMA_pivot7Free hR v
  have hpdA_deg : (pderiv v A).degreeOf v = 0 := (affine_decomp_var v hA_deg).2.1
  have hpdA0 : pderiv v A = 0 := by
    by_contra hne
    have hle := degreeOf_le_of_dvd hA_dvd hne v
    rw [hpdA_deg] at hle
    exact hne (pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero hle))
  have hpdB0 : pderiv v B = 0 := by
    rw [hpdA0, mul_zero, sub_zero] at hw0
    exact (mul_eq_zero.mp hw0).resolve_left hA_ne
  have hA0 : A.degreeOf v = 0 := (pderiv_eq_zero_iff_degreeOf_eq_zero v A).mp hpdA0
  have hB0 : B.degreeOf v = 0 := (pderiv_eq_zero_iff_degreeOf_eq_zero v B).mp hpdB0
  have hR0 : R.degreeOf v.castSucc = 0 := by
    rw [eq_X7_mul_pivot7Free_add_const7Free hR]
    apply Nat.eq_zero_of_le_zero
    refine le_trans (degreeOf_add_le _ _ _) (max_le ?_ ?_)
    · refine le_trans (degreeOf_mul_le _ _ _) ?_
      have hv7 : v.castSucc ≠ (7 : Fin 8) := Fin.castSucc_ne_last v
      simp only [degreeOf_X, hv7, ↓reduceIte, zero_add,
        degreeOf_rename_of_injective (Fin.castSucc_injective 7) v]
      exact le_of_eq hA0
    · rw [degreeOf_rename_of_injective (Fin.castSucc_injective 7) v, hB0]
  have hv_mem : v.castSucc ∈ R.vars := hGood.2.2.1 ▸ Finset.mem_univ _
  have hv_pos := degreeOf_pos_of_mem_vars hv_mem
  omega

/-- Generic `f` evaluation at a 7-tuple of distinct variables in `RatField m K` has nonzero pivot
and nonzero partial derivative in every coordinate. -/
theorem generic_cube_reg_and_deriv [CharZero K] {m : ℕ} {R : MvPolynomial (Fin 8) K}
    (hGood : GoodRule R) (w : Fin 7 → RatField m K) (idx : Fin 7 → Fin m)
    (hinj : Function.Injective idx) (hw : ∀ k : Fin 7, w k = ratEmb m K (X (idx k))) :
    aeval w (pivot7Free R) ≠ 0 ∧
    ∀ v : Fin 7, ratPDeriv (idx v) (-aeval w (const7Free R) / aeval w (pivot7Free R)) ≠ 0 := by
  have hw_eq : w = fun k => ratEmb m K (X (idx k)) := funext hw
  subst hw_eq
  set u : Fin 7 → RatField m K := fun k => ratEmb m K (X (idx k))
  have h7 : (7 : Fin 8) ∈ R.vars := hGood.2.2.1 ▸ Finset.mem_univ 7
  have hA_ne : pivot7Free R ≠ 0 := pivot7Free_ne_zero hGood.1 h7
  have hev_inj : Function.Injective (aeval u : MvPolynomial (Fin 7) K →ₐ[K] RatField m K) := by
    intro P Q hPQ
    have hcomp : ∀ P : MvPolynomial (Fin 7) K, aeval u P = ratEmb m K (rename idx P) := fun P => by
      rw [rename_eq_aeval_X, ratEmb_aeval]; rfl
    rw [hcomp, hcomp] at hPQ
    exact rename_injective idx hinj (ratEmb_injective m hPQ)
  have hAu : aeval u (pivot7Free R) ≠ 0 := fun h => hA_ne (hev_inj (h.trans (map_zero _).symm))
  refine ⟨hAu, fun v => ?_⟩
  rw [ne_eq, ratPDeriv_div_eq_zero_iff _ _ _ hAu, ratPDeriv_neg, ratPDeriv_aeval, ratPDeriv_aeval]
  have hsum : ∀ P : MvPolynomial (Fin 7) K,
      ∑ j : Fin 7, aeval u (pderiv j P) * ratPDeriv (idx v) (u j) = aeval u (pderiv v P) := fun P => by
    rw [Finset.sum_eq_single v]
    · simp [u, ratPDeriv_X]
    · intro j _ hjv
      have hne : idx j ≠ idx v := fun h => hjv (hinj h)
      simp [u, ratPDeriv_X, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, hsum]
  intro h0
  have hW : aeval u (pivot7Free R * pderiv v (const7Free R) - const7Free R * pderiv v (pivot7Free R)) = 0 := by
    rw [map_sub, map_mul, map_mul]; linear_combination -h0
  exact wronskian_ne_zero_of_goodRule hGood v (hev_inj (hW.trans (map_zero _).symm))

/-- Helper: a 7-tuple with a coincidence `u i = u j` that still contains `Λ` has `aeval w A ≠ 0`
whenever `A` is nonzero on `Λ`. -/
theorem aeval_pivot_ne_zero_of_contains_level {m : ℕ} {R : MvPolynomial (Fin 8) K}
    (hA_lam : aeval (lowerLevel7 (ratEmb 3 K (X 0)) (ratEmb 3 K (X 1)) (ratEmb 3 K (X 2)))
      (pivot7Free R) ≠ 0)
    (w : Fin 7 → RatField m K) (u : Fin 7 → MvPolynomial (Fin m) K)
    (hw : ∀ k : Fin 7, w k = ratEmb m K (u k))
    (s : Fin m → MvPolynomial (Fin 3) K)
    (hs : ∀ k : Fin 7, aeval s (u k) =
      (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] : Fin 7 → MvPolynomial (Fin 3) K) k) :
    aeval w (pivot7Free R) ≠ 0 := by
  have hw_eq : w = fun k => ratEmb m K (u k) := funext hw
  subst hw_eq
  intro h0
  have hpoly : aeval u (pivot7Free R) = 0 := by
    apply ratEmb_injective m
    rw [map_zero, ratEmb_aeval]
    exact h0
  have h3 := congrArg (aeval s) hpoly
  rw [map_zero, aeval_comp_aeval] at h3
  have heq : (fun k => aeval s (u k)) = ![X 0, X 1, X 1, X 1, X 2, X 2, X 2] := funext hs
  rw [heq] at h3
  apply hA_lam
  have h4 := congrArg (ratEmb 3 K) h3
  rw [map_zero, ratEmb_aeval] at h4
  have hvec : (fun i : Fin 7 => ratEmb 3 K ((![X 0, X 1, X 1, X 1, X 2, X 2, X 2] : Fin 7 → MvPolynomial (Fin 3) K) i)) =
      lowerLevel7 (ratEmb 3 K (X 0)) (ratEmb 3 K (X 1)) (ratEmb 3 K (X 2)) := by
    funext i; fin_cases i <;> rfl
  rwa [hvec] at h4

/-- Helper: vanishing of `A` and `B` on `{X_i = X_j, X_s = ψ(X_i)}` (with `s ∈ {4, 5, 6}`) forces
the corresponding level gradient entry `G (s - 1) = 0`! (5-line substitute for Lemma 104.3.) -/
theorem grad_zero_of_indet_fivefold [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R)
    {c₀₂ : MvPolynomial (Fin 2) K} (hc₂ : Irreducible c₀₂) (hdc1 : c₀₂.degreeOf 1 = 1)
    {s : Fin 7} (hs : s = 4 ∨ s = 5 ∨ s = 6)
    (v : Fin 7 → RatField 5 K)
    (hv_s : v s = psiVal c₀₂ (ratEmb 5 K (X 1)))
    (hv_lvl : ∀ k : Fin 7, k ≠ s → ∃ idx : Fin 5, v k = ratEmb 5 K (X idx))
    (hspec : ∃ (spec : Fin 5 → MvPolynomial (Fin 3) K),
      spec 1 = X 1 ∧
      ∀ k : Fin 7, k ≠ s →
        ∀ idx : Fin 5, v k = ratEmb 5 K (X idx) →
          spec idx = (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] : Fin 7 → MvPolynomial (Fin 3) K) k)
    (hA0 : aeval v (pivot7Free R) = 0) (hB0 : aeval v (const7Free R) = 0)
    (x p q y : LevelField K)
    (hx : x = ratEmb 3 K (X 0)) (hp : p = ratEmb 3 K (X 1)) (hq : q = ratEmb 3 K (X 2))
    (ha_ne : aeval (lowerLevel7 x p q) (pivot7Free R) ≠ 0)
    (hsol : aeval (lowerLevel7 x p q) (const7Free R) + y * aeval (lowerLevel7 x p q) (pivot7Free R) = 0)
    (k : Fin 6) (hks : k.succ = s) (Gk : LevelField K)
    (hgrad : aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
      y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R)) =
      -(aeval (lowerLevel7 x p q) (pivot7Free R) * Gk)) :
    Gk = 0 := by
  set A := pivot7Free R
  set B := const7Free R
  set γ₂ := pderiv (1 : Fin 2) c₀₂
  set δ₂ := aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂
  obtain ⟨hdec_c, hγ1, hδ1⟩ := affine_decomp_var (1 : Fin 2) (le_of_eq hdc1)
  change c₀₂ = X 1 * γ₂ + δ₂ at hdec_c
  change γ₂.degreeOf 1 = 0 at hγ1
  change δ₂.degreeOf 1 = 0 at hδ1
  have hγ_ne : γ₂ ≠ 0 := by
    intro h0; rw [h0, mul_zero, zero_add] at hdec_c; rw [hdec_c] at hdc1; omega
  have hγ_ev : evalUni γ₂ (ratEmb 5 K (X 1)) ≠ 0 :=
    aeval_uni_ne_zero_of_ratPDeriv_ne_zero (i := 1) (by simp [ratPDeriv_X]) hγ1 hγ_ne
  obtain ⟨hA_dec, hA1_d, hA0_d⟩ := affine_decomp_var s (polyMA_pivot7Free hR s)
  obtain ⟨hB_dec, hB1_d, hB0_d⟩ := affine_decomp_var s (polyMA_const7Free hR s)
  change A = X s * pderiv s A + aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) s 0) A at hA_dec
  change B = X s * pderiv s B + aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) s 0) B at hB_dec
  change (pderiv s A).degreeOf s = 0 at hA1_d
  change (aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) s 0) A).degreeOf s = 0 at hA0_d
  change (pderiv s B).degreeOf s = 0 at hB1_d
  change (aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) s 0) B).degreeOf s = 0 at hB0_d
  -- Express `A = X s * A₁ + A₀`, `B = X s * B₁ + B₀`; at `v s = -δ₂/γ₂`, both vanish
  have hA_rel : evalUni γ₂ (ratEmb 5 K (X 1)) * aeval v (aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) s 0) A) =
      evalUni δ₂ (ratEmb 5 K (X 1)) * aeval v (pderiv s A) := by
    rw [hA_dec, map_add, map_mul, aeval_X, hv_s] at hA0
    dsimp only [psiVal] at hA0
    have h1 := congrArg (evalUni γ₂ (ratEmb 5 K (X 1)) * ·) hA0
    rw [mul_zero, mul_add, ← mul_assoc, mul_div_cancel₀ _ hγ_ev] at h1
    linear_combination h1
  have hB_rel : evalUni γ₂ (ratEmb 5 K (X 1)) * aeval v (aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) s 0) B) =
      evalUni δ₂ (ratEmb 5 K (X 1)) * aeval v (pderiv s B) := by
    rw [hB_dec, map_add, map_mul, aeval_X, hv_s] at hB0
    dsimp only [psiVal] at hB0
    have h1 := congrArg (evalUni γ₂ (ratEmb 5 K (X 1)) * ·) hB0
    rw [mul_zero, mul_add, ← mul_assoc, mul_div_cancel₀ _ hγ_ev] at h1
    linear_combination h1
  -- Hence `A₀ * B₁ - B₀ * A₁ = 0` at `v` (independent of `v s`!)
  have hW_v : aeval v (aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) s 0) A * pderiv s B -
      aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) s 0) B * pderiv s A) = 0 := by
    rw [map_sub, map_mul, map_mul]
    have hmul : evalUni γ₂ (ratEmb 5 K (X 1)) *
        (aeval v (aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) s 0) A) * aeval v (pderiv s B) -
          aeval v (aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) s 0) B) * aeval v (pderiv s A)) = 0 := by
      linear_combination aeval v (pderiv s B) * hA_rel - aeval v (pderiv s A) * hB_rel
    exact (mul_eq_zero.mp hmul).resolve_left hγ_ev
  -- Note `W := A₀ * B₁ - B₀ * A₁ = A * pderiv s B - B * pderiv s A` has `degreeOf s = 0`!
  set W : MvPolynomial (Fin 7) K :=
    aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) s 0) A * pderiv s B -
    aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) s 0) B * pderiv s A
  have hW_d : W.degreeOf s = 0 := by
    apply Nat.eq_zero_of_le_zero
    dsimp only [W]
    rw [sub_eq_add_neg]
    exact le_trans (degreeOf_add_le _ _ _) (max_le
      (le_trans (degreeOf_mul_le _ _ _) (by rw [hA0_d, hB1_d]))
      (by rw [degreeOf_neg]; exact le_trans (degreeOf_mul_le _ _ _) (by rw [hB0_d, hA1_d])))
  have hW_eq : A * pderiv s B - B * pderiv s A = W := by
    dsimp only [W]; linear_combination pderiv s B * hA_dec - pderiv s A * hB_dec
  -- Replace `v s` by `0` since `W.degreeOf s = 0`, then specialize `MvPolynomial (Fin 5) K → MvPolynomial (Fin 3) K`
  obtain ⟨spec, _, hspec_eq⟩ := hspec
  let vPoly : Fin 7 → MvPolynomial (Fin 5) K := fun j =>
    if hj : j = s then 0 else X (hv_lvl j hj).choose
  have hW_poly : aeval vPoly W = 0 := by
    apply ratEmb_injective 5
    rw [map_zero, ratEmb_aeval]
    rw [aeval_eq_of_degreeOf_eq_zero hW_d (f := fun j => ratEmb 5 K (vPoly j)) (g := v)]
    · exact hW_v
    · intro j hj
      simp only [vPoly, dif_neg hj]
      exact (hv_lvl j hj).choose_spec.symm
  have hW_lvl3 : aeval (lowerLevel7 x p q) W = 0 := by
    have h1 := congrArg (aeval spec) hW_poly
    rw [map_zero, aeval_comp_aeval] at h1
    have h2 := congrArg (ratEmb 3 K) h1
    rw [map_zero, ratEmb_aeval] at h2
    rw [aeval_eq_of_degreeOf_eq_zero hW_d (f := lowerLevel7 x p q) (g := fun j => ratEmb 3 K (aeval spec (vPoly j)))]
    · exact h2
    · intro j hj
      simp only [vPoly, dif_neg hj, aeval_X]
      rw [hspec_eq j hj _ (hv_lvl j hj).choose_spec]
      fin_cases j <;> simp [lowerLevel7, hx, hp, hq]
  rw [← hW_eq, map_sub, map_mul, map_mul, ← hks] at hW_lvl3
  have hmul : aeval (lowerLevel7 x p q) A * (aeval (lowerLevel7 x p q) A * Gk) = 0 := by
    linear_combination aeval (lowerLevel7 x p q) A * hgrad - hW_lvl3 -
      aeval (lowerLevel7 x p q) (pderiv k.succ A) * hsol
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha_ne)).resolve_left ha_ne

/-- Row 1 of `not_P45_of_d2_moving`: `x₁₂ = x₁₃ = s` gives `G 3 = 0`. -/
private theorem not_P45_row1_hG3 [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hGood : GoodRule R)
    {S₀ c₀ : MvPolynomial (Fin 3) K} {c₀₂ ς_rem : MvPolynomial (Fin 2) K}
    (hfac : levelPoly R = rename embLeft S₀ * rename embMid (c₀₂ * ς_rem) * rename embRight c₀)
    (hS₀ : Irreducible S₀) (hS₀_d2 : S₀.degreeOf 2 = 0)
    (hc₀ : Irreducible c₀) (hc₂ : Irreducible c₀₂)
    (hc_eq : c₀ = rename midToRight c₀₂)
    (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc1 : c₀₂.degreeOf 1 = 1) (hrem_ne : ς_rem ≠ 0)
    (hP45 : ∀ (m : ℕ) (u : Fin 7 → RatField m K), u 4 = u 5 →
      evalUni (pderiv (1 : Fin 2) c₀₂) (u 4) ≠ 0 →
      aeval u (const7Free R) + psiVal c₀₂ (u 4) * aeval u (pivot7Free R) = 0) :
    (-(aeval (lowerLevel7 (ratEmb 3 K (X 0)) (ratEmb 3 K (X 1)) (ratEmb 3 K (X 2)))
      (pderiv (3 : Fin 6).succ (const7Free R)) +
      (-(aeval (![ratEmb 3 K (X 1), ratEmb 3 K (X 2), 0] : Fin 3 → LevelField K)
          (aeval (update (X : Fin 3 → MvPolynomial (Fin 3) K) 2 0) c₀)) /
        (aeval (![ratEmb 3 K (X 1), ratEmb 3 K (X 2), 0] : Fin 3 → LevelField K) (pderiv 2 c₀))) *
      aeval (lowerLevel7 (ratEmb 3 K (X 0)) (ratEmb 3 K (X 1)) (ratEmb 3 K (X 2)))
        (pderiv (3 : Fin 6).succ (pivot7Free R))) /
      aeval (lowerLevel7 (ratEmb 3 K (X 0)) (ratEmb 3 K (X 1)) (ratEmb 3 K (X 2))) (pivot7Free R)) = 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hdat := d2_moving_generic_levelDatum hGood.1 hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne
  obtain ⟨ha_ne, hsol, hgrad, _, _, _, _, _, _, _⟩ := hdat
  set A := pivot7Free R
  set B := const7Free R
  have h7 : (7 : Fin 8) ∈ R.vars := hGood.2.2.1 ▸ Finset.mem_univ 7
  obtain ⟨hγ_ne, hγ1, _, _, _⟩ := c02_wronskian_ne_zero hc₂ hdc0 hdc1
  · let e := ratEmb 10 K
    let z : Fin 11 → RatField 10 K :=
      ![e (X 0), e (X 1), e (X 2), e (X 3), e (X 4),
        e (X 5), e (X 5), e (X 6), e (X 7), e (X 8), e (X 9)]
    have hlo0 : aeval (z ∘ lowerFaceMap 0) A ≠ 0 :=
      aeval_pivot_ne_zero_of_contains_level ha_ne (z ∘ lowerFaceMap 0)
        ![X 0, X 1, X 2, X 3, X 5, X 5, X 7] (fun k => by fin_cases k <;> rfl)
        ![X 0, X 1, X 1, X 1, X 1, X 2, X 2, X 2, X 2, X 2]
        (fun k => by fin_cases k <;> simp)
    have hlo1 := generic_cube_reg_and_deriv hGood (z ∘ lowerFaceMap 1) (![0, 1, 2, 4, 5, 6, 8] : Fin 7 → Fin 10)
      (by decide) (fun k => by fin_cases k <;> rfl)
    have hlo2 := generic_cube_reg_and_deriv hGood (z ∘ lowerFaceMap 2) (![0, 1, 3, 4, 5, 6, 9] : Fin 7 → Fin 10)
      (by decide) (fun k => by fin_cases k <;> rfl)
    have hlo3 := generic_cube_reg_and_deriv hGood (z ∘ lowerFaceMap 3) (![0, 2, 3, 4, 7, 8, 9] : Fin 7 → Fin 10)
      (by decide) (fun k => by fin_cases k <;> rfl)
    have hA_all : ∀ ℓ : Fin 4, aeval (z ∘ lowerFaceMap ℓ) A ≠ 0 := fun ℓ => by
      fin_cases ℓ
      · exact hlo0
      · exact hlo1.1
      · exact hlo2.1
      · exact hlo3.1
    let y : Fin 4 → RatField 10 K := fun ℓ => -aeval (z ∘ lowerFaceMap ℓ) B / aeval (z ∘ lowerFaceMap ℓ) A
    have hγ5 : evalUni (pderiv (1 : Fin 2) c₀₂) (e (X 5)) ≠ 0 :=
      aeval_uni_ne_zero_of_ratPDeriv_ne_zero (i := 5) (by simp [e, ratPDeriv_X]) hγ1 hγ_ne
    have hy0 : y 0 = psiVal c₀₂ (e (X 5)) := by
      have hp := hP45 10 (z ∘ lowerFaceMap 0) rfl hγ5
      change aeval (z ∘ lowerFaceMap 0) B + psiVal c₀₂ (e (X 5)) * aeval (z ∘ lowerFaceMap 0) A = 0 at hp
      dsimp only [y]
      rw [div_eq_iff (hA_all 0)]
      linear_combination -hp
    -- `up-4` (`upVec z y 3`) is dominant onto `K⁷` via `(x₄, x₁₄, x₂₄, x₃₄, x₂, x₃, x₂₃)` = `![4, 6, 8, 9, 2, 3, 7]`
    have hfree_y1 : ∀ j : Fin 10, j ∉ ({0, 1, 2, 4, 5, 6, 8} : Finset (Fin 10)) → ratPDeriv j (y 1) = 0 := by
      intro j hj
      dsimp only [y]
      rw [ratPDeriv_div_eq_zero_iff _ _ _ (hA_all 1), ratPDeriv_neg, ratPDeriv_aeval, ratPDeriv_aeval]
      have h0 : ∀ P : MvPolynomial (Fin 7) K,
          ∑ k : Fin 7, aeval (z ∘ lowerFaceMap 1) (pderiv k P) * ratPDeriv j ((z ∘ lowerFaceMap 1) k) = 0 := fun P =>
        Finset.sum_eq_zero fun k _ => by
          have hne : (![0, 1, 2, 4, 5, 6, 8] : Fin 7 → Fin 10) k ≠ j := fun h => hj (h ▸ by fin_cases k <;> decide)
          have hk : (z ∘ lowerFaceMap 1) k = e (X ((![0, 1, 2, 4, 5, 6, 8] : Fin 7 → Fin 10) k)) := by fin_cases k <;> rfl
          rw [hk, ratPDeriv_X, if_neg hne, mul_zero]
      rw [h0, h0]; ring
    have hfree_y2 : ∀ j : Fin 10, j ∉ ({0, 1, 3, 4, 5, 6, 9} : Finset (Fin 10)) → ratPDeriv j (y 2) = 0 := by
      intro j hj
      dsimp only [y]
      rw [ratPDeriv_div_eq_zero_iff _ _ _ (hA_all 2), ratPDeriv_neg, ratPDeriv_aeval, ratPDeriv_aeval]
      have h0 : ∀ P : MvPolynomial (Fin 7) K,
          ∑ k : Fin 7, aeval (z ∘ lowerFaceMap 2) (pderiv k P) * ratPDeriv j ((z ∘ lowerFaceMap 2) k) = 0 := fun P =>
        Finset.sum_eq_zero fun k _ => by
          have hne : (![0, 1, 3, 4, 5, 6, 9] : Fin 7 → Fin 10) k ≠ j := fun h => hj (h ▸ by fin_cases k <;> decide)
          have hk : (z ∘ lowerFaceMap 2) k = e (X ((![0, 1, 3, 4, 5, 6, 9] : Fin 7 → Fin 10) k)) := by fin_cases k <;> rfl
          rw [hk, ratPDeriv_X, if_neg hne, mul_zero]
      rw [h0, h0]; ring
    have hup4_inj : Function.Injective (aeval (upVec z y 3) : MvPolynomial (Fin 7) K →ₐ[K] RatField 10 K) := by
      refine aeval_injective_of_jacDet_ne_zero (upVec z y 3) ![4, 6, 8, 9, 2, 3, 7] ?_
      have hy1_3 : ratPDeriv 3 (y 1) = 0 := hfree_y1 3 (by decide)
      have hy1_7 : ratPDeriv 7 (y 1) = 0 := hfree_y1 7 (by decide)
      have hy2_7 : ratPDeriv 7 (y 2) = 0 := hfree_y2 7 (by decide)
      have hdet : (Matrix.of fun k j : Fin 7 =>
          ratPDeriv ((![4, 6, 8, 9, 2, 3, 7] : Fin 7 → Fin 10) j) (upVec z y 3 k)).det =
          ratPDeriv 2 (y 1) * ratPDeriv 3 (y 2) * ratPDeriv 7 (y 3) := by
        have htri : Matrix.IsLowerTriangular
            (Matrix.of fun k j : Fin 7 =>
              ratPDeriv ((![4, 6, 8, 9, 2, 3, 7] : Fin 7 → Fin 10) j) (upVec z y 3 k)) := by
          generalize y = y' at hy1_3 hy1_7 hy2_7 ⊢
          intro k j hkj
          simp only [Matrix.of_apply]
          fin_cases k <;> fin_cases j <;>
            first | exact absurd hkj (by decide) | simp [upVec, z, e, ratPDeriv_X, hy1_3, hy1_7, hy2_7]
        rw [Matrix.det_of_isLowerTriangular _ htri, Fin.prod_univ_seven]
        simp only [Matrix.of_apply, upVec, z, e, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, ratPDeriv_X, ↓reduceIte, one_mul]
      rw [hdet]
      exact mul_ne_zero (mul_ne_zero (hlo1.2 2) (hlo2.2 2)) (hlo3.2 4)
    have hA_up4 : aeval (upVec z y 3) A ≠ 0 :=
      fun h => pivot7Free_ne_zero hGood.1 h7 (hup4_inj (h.trans (map_zero _).symm))
    have hcr := cross_identity_field hGood.1 h7 hGood.2.2.2 z hA_all 0 3
    -- Show `aeval (upVec z y 0) A = 0` by differentiating `T₁ = T₄` w.r.t. `x₂₃` (= var 7)
    have hA_up1_0 : aeval (upVec z y 0) A = 0 := by
      by_contra hA1
      have hT : -aeval (upVec z y 0) B / aeval (upVec z y 0) A =
          -aeval (upVec z y 3) B / aeval (upVec z y 3) A := by
        rw [div_eq_div_iff hA1 hA_up4]; linear_combination hcr
      have hder := congrArg (ratPDeriv 7) hT
      have hL0 : ratPDeriv 7 (-aeval (upVec z y 0) B / aeval (upVec z y 0) A) = 0 := by
        rw [ratPDeriv_div_eq_zero_iff _ _ _ hA1, ratPDeriv_neg, ratPDeriv_aeval, ratPDeriv_aeval]
        have h0 : ∀ P : MvPolynomial (Fin 7) K,
            ∑ k : Fin 7, aeval (upVec z y 0) (pderiv k P) * ratPDeriv 7 (upVec z y 0 k) = 0 := fun P =>
          Finset.sum_eq_zero fun k _ => by
            fin_cases k
            · simp [upVec, z, e, ratPDeriv_X]
            · simp [upVec, z, e, ratPDeriv_X]
            · simp [upVec, z, e, ratPDeriv_X]
            · simp [upVec, z, e, ratPDeriv_X]
            · simp only [upVec, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hy0]
              rw [ratPDeriv_psiVal 7 hc₂ hdc1 hγ5, ratPDeriv_X]; simp
            · simp [upVec, hfree_y1 7 (by decide)]
            · simp [upVec, hfree_y2 7 (by decide)]
        rw [h0, h0]; ring
      have hRne : ratPDeriv 7 (-aeval (upVec z y 3) B / aeval (upVec z y 3) A) ≠ 0 := by
        rw [ne_eq, ratPDeriv_div_eq_zero_iff _ _ _ hA_up4, ratPDeriv_neg, ratPDeriv_aeval, ratPDeriv_aeval]
        have hsum : ∀ P : MvPolynomial (Fin 7) K,
            ∑ k : Fin 7, aeval (upVec z y 3) (pderiv k P) * ratPDeriv 7 (upVec z y 3 k) =
              aeval (upVec z y 3) (pderiv 6 P) * ratPDeriv 7 (y 3) := fun P => by
          rw [Finset.sum_eq_single 6]
          · rfl
          · intro k _ hk6
            fin_cases k
            · simp [upVec, z, e, ratPDeriv_X]
            · simp [upVec, z, e, ratPDeriv_X]
            · simp [upVec, z, e, ratPDeriv_X]
            · simp [upVec, z, e, ratPDeriv_X]
            · simp [upVec, hfree_y1 7 (by decide)]
            · simp [upVec, hfree_y2 7 (by decide)]
            · exact absurd rfl hk6
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum, hsum]
        intro h0
        have hmul : aeval (upVec z y 3) (A * pderiv 6 B - B * pderiv 6 A) * ratPDeriv 7 (y 3) = 0 := by
          rw [map_sub, map_mul, map_mul]; linear_combination -h0
        have hW0 := (mul_eq_zero.mp hmul).resolve_right (hlo3.2 4)
        exact wronskian_ne_zero_of_goodRule hGood 6 (hup4_inj (hW0.trans (map_zero _).symm))
      exact hRne (hder.symm.trans hL0)
    have hB_up1_0 : aeval (upVec z y 0) B = 0 := by
      dsimp only at hcr; rw [hA_up1_0, zero_mul] at hcr
      exact (mul_eq_zero.mp hcr.symm).resolve_left hA_up4
    -- `up-1` is dominant onto `N⁽¹⁾` via 5 coords `(x₁, s, x₁₄, y₁₂₄, y₁₃₄)` w.r.t. `(x₁, s, x₁₄, x₂₄, x₃₄)` = `![1, 5, 6, 8, 9]`
    let u5 : Fin 5 → RatField 10 K := ![e (X 1), e (X 5), e (X 6), y 1, y 2]
    have hu5_inj : Function.Injective (aeval u5 : MvPolynomial (Fin 5) K →ₐ[K] RatField 10 K) := by
      refine aeval_injective_of_jacDet_ne_zero u5 ![1, 5, 6, 8, 9] ?_
      have htri : Matrix.IsLowerTriangular
          (Matrix.of fun k j : Fin 5 => ratPDeriv ((![1, 5, 6, 8, 9] : Fin 5 → Fin 10) j) (u5 k)) := by
        have hy1_9 : ratPDeriv 9 (y 1) = 0 := hfree_y1 9 (by decide)
        dsimp only [u5]; generalize y = y' at hy1_9 ⊢
        intro k j hkj
        simp only [Matrix.of_apply]
        fin_cases k <;> fin_cases j <;>
          first | exact absurd hkj (by decide) | simp [e, ratPDeriv_X, hy1_9]
      rw [Matrix.det_of_isLowerTriangular _ htri, Fin.prod_univ_five]
      simp only [Matrix.of_apply, u5, e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        ratPDeriv_X, ↓reduceIte, one_mul]
      exact mul_ne_zero (hlo1.2 6) (hlo2.2 6)
    let φ5 := fracLiftOfInj u5 hu5_inj
    let v5 : Fin 7 → RatField 5 K :=
      ![ratEmb 5 K (X 0), ratEmb 5 K (X 1), ratEmb 5 K (X 1), ratEmb 5 K (X 2),
        psiVal c₀₂ (ratEmb 5 K (X 1)), ratEmb 5 K (X 3), ratEmb 5 K (X 4)]
    have hφ5_v : ∀ P : MvPolynomial (Fin 7) K, φ5 (aeval v5 P) = aeval (upVec z y 0) P := by
      intro P
      have hhom : φ5.comp (aeval v5).toRingHom =
          (aeval (upVec z y 0) : MvPolynomial (Fin 7) K →ₐ[K] RatField 10 K).toRingHom := by
        dsimp only [φ5]
        apply MvPolynomial.ringHom_ext
        · intro c
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
          exact fracLiftOfInj_algebraMap_K _ _ c
        · intro k
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
          fin_cases k
          · simp [v5, fracLiftOfInj_algebraMap, u5, upVec, z]
          · simp [v5, fracLiftOfInj_algebraMap, u5, upVec, z]
          · simp [v5, fracLiftOfInj_algebraMap, u5, upVec, z]
          · simp [v5, fracLiftOfInj_algebraMap, u5, upVec, z]
          · simp only [v5, upVec, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val, hy0]
            exact fracLiftOfInj_psiVal u5 hu5_inj c₀₂ 1
          · simp [v5, fracLiftOfInj_algebraMap, u5, upVec]
          · simp [v5, fracLiftOfInj_algebraMap, u5, upVec]
      exact RingHom.congr_fun hhom P
    have hA5 : aeval v5 A = 0 := φ5.injective (by rw [hφ5_v, hA_up1_0, map_zero])
    have hB5 : aeval v5 B = 0 := φ5.injective (by rw [hφ5_v, hB_up1_0, map_zero])
    exact grad_zero_of_indet_fivefold hGood.1 hc₂ hdc1 (s := 4) (Or.inl rfl) v5 rfl
      (fun k hk => by fin_cases k <;> first | exact absurd rfl hk | exact ⟨_, rfl⟩)
      ⟨![X 0, X 1, X 1, X 2, X 2], rfl, fun k hk idx hidx => by
        have hidx' : ∀ a b : Fin 5, ratEmb 5 K (X a) = ratEmb 5 K (X b) → a = b := fun a b h => by
          have := ratEmb_injective 5 h
          have h1 := congrArg (MvPolynomial.eval (fun j : Fin 5 => if j = a then (1 : K) else 0)) this
          simp only [eval_X, ↓reduceIte] at h1
          by_contra hne; rw [if_neg (Ne.symm hne)] at h1; exact one_ne_zero h1
        fin_cases k
        · cases hidx' idx 0 hidx.symm; rfl
        · cases hidx' idx 1 hidx.symm; rfl
        · cases hidx' idx 1 hidx.symm; rfl
        · cases hidx' idx 2 hidx.symm; rfl
        · exact absurd rfl hk
        · cases hidx' idx 3 hidx.symm; rfl
        · cases hidx' idx 4 hidx.symm; rfl⟩
      hA5 hB5 _ _ _ _ rfl rfl rfl ha_ne hsol 3 rfl _ (hgrad 3)

/-- Row 2 of `not_P45_of_d2_moving`: `x₁₂ = x₁₄ = s` gives `G 4 = 0`. -/
private theorem not_P45_row2_hG4 [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hGood : GoodRule R)
    {S₀ c₀ : MvPolynomial (Fin 3) K} {c₀₂ ς_rem : MvPolynomial (Fin 2) K}
    (hfac : levelPoly R = rename embLeft S₀ * rename embMid (c₀₂ * ς_rem) * rename embRight c₀)
    (hS₀ : Irreducible S₀) (hS₀_d2 : S₀.degreeOf 2 = 0)
    (hc₀ : Irreducible c₀) (hc₂ : Irreducible c₀₂)
    (hc_eq : c₀ = rename midToRight c₀₂)
    (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc1 : c₀₂.degreeOf 1 = 1) (hrem_ne : ς_rem ≠ 0)
    (hP45 : ∀ (m : ℕ) (u : Fin 7 → RatField m K), u 4 = u 5 →
      evalUni (pderiv (1 : Fin 2) c₀₂) (u 4) ≠ 0 →
      aeval u (const7Free R) + psiVal c₀₂ (u 4) * aeval u (pivot7Free R) = 0) :
    (-(aeval (lowerLevel7 (ratEmb 3 K (X 0)) (ratEmb 3 K (X 1)) (ratEmb 3 K (X 2)))
      (pderiv (4 : Fin 6).succ (const7Free R)) +
      (-(aeval (![ratEmb 3 K (X 1), ratEmb 3 K (X 2), 0] : Fin 3 → LevelField K)
          (aeval (update (X : Fin 3 → MvPolynomial (Fin 3) K) 2 0) c₀)) /
        (aeval (![ratEmb 3 K (X 1), ratEmb 3 K (X 2), 0] : Fin 3 → LevelField K) (pderiv 2 c₀))) *
      aeval (lowerLevel7 (ratEmb 3 K (X 0)) (ratEmb 3 K (X 1)) (ratEmb 3 K (X 2)))
        (pderiv (4 : Fin 6).succ (pivot7Free R))) /
      aeval (lowerLevel7 (ratEmb 3 K (X 0)) (ratEmb 3 K (X 1)) (ratEmb 3 K (X 2))) (pivot7Free R)) = 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hdat := d2_moving_generic_levelDatum hGood.1 hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne
  obtain ⟨ha_ne, hsol, hgrad, _, _, _, _, _, _, _⟩ := hdat
  set A := pivot7Free R
  set B := const7Free R
  have h7 : (7 : Fin 8) ∈ R.vars := hGood.2.2.1 ▸ Finset.mem_univ 7
  obtain ⟨hγ_ne, hγ1, _, _, _⟩ := c02_wronskian_ne_zero hc₂ hdc0 hdc1
  · let e := ratEmb 10 K
    let z : Fin 11 → RatField 10 K :=
      ![e (X 0), e (X 1), e (X 2), e (X 3), e (X 4),
        e (X 5), e (X 6), e (X 5), e (X 7), e (X 8), e (X 9)]
    have hlo0 := generic_cube_reg_and_deriv hGood (z ∘ lowerFaceMap 0) (![0, 1, 2, 3, 5, 6, 7] : Fin 7 → Fin 10)
      (by decide) (fun k => by fin_cases k <;> rfl)
    have hlo1 : aeval (z ∘ lowerFaceMap 1) A ≠ 0 :=
      aeval_pivot_ne_zero_of_contains_level ha_ne (z ∘ lowerFaceMap 1)
        ![X 0, X 1, X 2, X 4, X 5, X 5, X 8] (fun k => by fin_cases k <;> rfl)
        ![X 0, X 1, X 1, X 1, X 1, X 2, X 2, X 2, X 2, X 2]
        (fun k => by fin_cases k <;> simp)
    have hlo2 := generic_cube_reg_and_deriv hGood (z ∘ lowerFaceMap 2) (![0, 1, 3, 4, 6, 5, 9] : Fin 7 → Fin 10)
      (by decide) (fun k => by fin_cases k <;> rfl)
    have hlo3 := generic_cube_reg_and_deriv hGood (z ∘ lowerFaceMap 3) (![0, 2, 3, 4, 7, 8, 9] : Fin 7 → Fin 10)
      (by decide) (fun k => by fin_cases k <;> rfl)
    have hA_all : ∀ ℓ : Fin 4, aeval (z ∘ lowerFaceMap ℓ) A ≠ 0 := fun ℓ => by
      fin_cases ℓ
      · exact hlo0.1
      · exact hlo1
      · exact hlo2.1
      · exact hlo3.1
    let y : Fin 4 → RatField 10 K := fun ℓ => -aeval (z ∘ lowerFaceMap ℓ) B / aeval (z ∘ lowerFaceMap ℓ) A
    have hγ5 : evalUni (pderiv (1 : Fin 2) c₀₂) (e (X 5)) ≠ 0 :=
      aeval_uni_ne_zero_of_ratPDeriv_ne_zero (i := 5) (by simp [e, ratPDeriv_X]) hγ1 hγ_ne
    have hy1 : y 1 = psiVal c₀₂ (e (X 5)) := by
      have hp := hP45 10 (z ∘ lowerFaceMap 1) rfl hγ5
      change aeval (z ∘ lowerFaceMap 1) B + psiVal c₀₂ (e (X 5)) * aeval (z ∘ lowerFaceMap 1) A = 0 at hp
      dsimp only [y]; rw [div_eq_iff (hA_all 1)]; linear_combination -hp
    have hfree_y0 : ∀ j : Fin 10, j ∉ ({0, 1, 2, 3, 5, 6, 7} : Finset (Fin 10)) → ratPDeriv j (y 0) = 0 := by
      intro j hj; dsimp only [y]
      rw [ratPDeriv_div_eq_zero_iff _ _ _ (hA_all 0), ratPDeriv_neg, ratPDeriv_aeval, ratPDeriv_aeval]
      have h0 : ∀ P : MvPolynomial (Fin 7) K,
          ∑ k : Fin 7, aeval (z ∘ lowerFaceMap 0) (pderiv k P) * ratPDeriv j ((z ∘ lowerFaceMap 0) k) = 0 := fun P =>
        Finset.sum_eq_zero fun k _ => by
          have hne : (![0, 1, 2, 3, 5, 6, 7] : Fin 7 → Fin 10) k ≠ j := fun h => hj (h ▸ by fin_cases k <;> decide)
          have hk : (z ∘ lowerFaceMap 0) k = e (X ((![0, 1, 2, 3, 5, 6, 7] : Fin 7 → Fin 10) k)) := by fin_cases k <;> rfl
          rw [hk, ratPDeriv_X, if_neg hne, mul_zero]
      rw [h0, h0]; ring
    have hfree_y2 : ∀ j : Fin 10, j ∉ ({0, 1, 3, 4, 6, 5, 9} : Finset (Fin 10)) → ratPDeriv j (y 2) = 0 := by
      intro j hj; dsimp only [y]
      rw [ratPDeriv_div_eq_zero_iff _ _ _ (hA_all 2), ratPDeriv_neg, ratPDeriv_aeval, ratPDeriv_aeval]
      have h0 : ∀ P : MvPolynomial (Fin 7) K,
          ∑ k : Fin 7, aeval (z ∘ lowerFaceMap 2) (pderiv k P) * ratPDeriv j ((z ∘ lowerFaceMap 2) k) = 0 := fun P =>
        Finset.sum_eq_zero fun k _ => by
          have hne : (![0, 1, 3, 4, 6, 5, 9] : Fin 7 → Fin 10) k ≠ j := fun h => hj (h ▸ by fin_cases k <;> decide)
          have hk : (z ∘ lowerFaceMap 2) k = e (X ((![0, 1, 3, 4, 6, 5, 9] : Fin 7 → Fin 10) k)) := by fin_cases k <;> rfl
          rw [hk, ratPDeriv_X, if_neg hne, mul_zero]
      rw [h0, h0]; ring
    -- `up-3` (`upVec z y 2`) is dominant onto `K⁷` via `(x₃, x₁₃, x₂₃, x₃₄, x₂, x₄, x₂₄)` = `![3, 6, 7, 9, 2, 4, 8]`
    have hup3_inj : Function.Injective (aeval (upVec z y 2) : MvPolynomial (Fin 7) K →ₐ[K] RatField 10 K) := by
      refine aeval_injective_of_jacDet_ne_zero (upVec z y 2) ![3, 6, 7, 9, 2, 4, 8] ?_
      have htri : Matrix.IsLowerTriangular
          (Matrix.of fun k j : Fin 7 =>
            ratPDeriv ((![3, 6, 7, 9, 2, 4, 8] : Fin 7 → Fin 10) j) (upVec z y 2 k)) := by
        have hy0_4 : ratPDeriv 4 (y 0) = 0 := hfree_y0 4 (by decide)
        have hy0_8 : ratPDeriv 8 (y 0) = 0 := hfree_y0 8 (by decide)
        have hy2_8 : ratPDeriv 8 (y 2) = 0 := hfree_y2 8 (by decide)
        generalize y = y' at hy0_4 hy0_8 hy2_8 ⊢
        intro k j hkj; simp only [Matrix.of_apply]
        fin_cases k <;> fin_cases j <;>
          first | exact absurd hkj (by decide) | simp [upVec, z, e, ratPDeriv_X, hy0_4, hy0_8, hy2_8]
      rw [Matrix.det_of_isLowerTriangular _ htri, Fin.prod_univ_seven]
      simp only [Matrix.of_apply, upVec, z, e, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, ratPDeriv_X, ↓reduceIte, one_mul]
      exact mul_ne_zero (mul_ne_zero (hlo0.2 2) (hlo2.2 3)) (hlo3.2 5)
    have hA_up3 : aeval (upVec z y 2) A ≠ 0 :=
      fun h => pivot7Free_ne_zero hGood.1 h7 (hup3_inj (h.trans (map_zero _).symm))
    have hcr := cross_identity_field hGood.1 h7 hGood.2.2.2 z hA_all 0 2
    have hA_up1_0 : aeval (upVec z y 0) A = 0 := by
      by_contra hA1
      have hT : -aeval (upVec z y 0) B / aeval (upVec z y 0) A =
          -aeval (upVec z y 2) B / aeval (upVec z y 2) A := by
        rw [div_eq_div_iff hA1 hA_up3]; linear_combination hcr
      have hder := congrArg (ratPDeriv 8) hT
      have hL0 : ratPDeriv 8 (-aeval (upVec z y 0) B / aeval (upVec z y 0) A) = 0 := by
        rw [ratPDeriv_div_eq_zero_iff _ _ _ hA1, ratPDeriv_neg, ratPDeriv_aeval, ratPDeriv_aeval]
        have h0 : ∀ P : MvPolynomial (Fin 7) K,
            ∑ k : Fin 7, aeval (upVec z y 0) (pderiv k P) * ratPDeriv 8 (upVec z y 0 k) = 0 := fun P =>
          Finset.sum_eq_zero fun k _ => by
            fin_cases k
            · simp [upVec, z, e, ratPDeriv_X]
            · simp [upVec, z, e, ratPDeriv_X]
            · simp [upVec, z, e, ratPDeriv_X]
            · simp [upVec, z, e, ratPDeriv_X]
            · simp [upVec, hfree_y0 8 (by decide)]
            · simp only [upVec, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hy1]
              rw [ratPDeriv_psiVal 8 hc₂ hdc1 hγ5, ratPDeriv_X]; simp
            · simp [upVec, hfree_y2 8 (by decide)]
        rw [h0, h0]; ring
      have hRne : ratPDeriv 8 (-aeval (upVec z y 2) B / aeval (upVec z y 2) A) ≠ 0 := by
        rw [ne_eq, ratPDeriv_div_eq_zero_iff _ _ _ hA_up3, ratPDeriv_neg, ratPDeriv_aeval, ratPDeriv_aeval]
        have hsum : ∀ P : MvPolynomial (Fin 7) K,
            ∑ k : Fin 7, aeval (upVec z y 2) (pderiv k P) * ratPDeriv 8 (upVec z y 2 k) =
              aeval (upVec z y 2) (pderiv 6 P) * ratPDeriv 8 (y 3) := fun P => by
          rw [Finset.sum_eq_single 6]
          · rfl
          · intro k _ hk6
            fin_cases k
            · simp [upVec, z, e, ratPDeriv_X]
            · simp [upVec, z, e, ratPDeriv_X]
            · simp [upVec, z, e, ratPDeriv_X]
            · simp [upVec, z, e, ratPDeriv_X]
            · simp [upVec, hfree_y0 8 (by decide)]
            · simp [upVec, hfree_y2 8 (by decide)]
            · exact absurd rfl hk6
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum, hsum]
        intro h0
        have hmul : aeval (upVec z y 2) (A * pderiv 6 B - B * pderiv 6 A) * ratPDeriv 8 (y 3) = 0 := by
          rw [map_sub, map_mul, map_mul]; linear_combination -h0
        have hW0 := (mul_eq_zero.mp hmul).resolve_right (hlo3.2 5)
        exact wronskian_ne_zero_of_goodRule hGood 6 (hup3_inj (hW0.trans (map_zero _).symm))
      exact hRne (hder.symm.trans hL0)
    have hB_up1_0 : aeval (upVec z y 0) B = 0 := by
      dsimp only at hcr; rw [hA_up1_0, zero_mul] at hcr
      exact (mul_eq_zero.mp hcr.symm).resolve_left hA_up3
    -- `up-1` is dominant onto `N⁽²⁾ = {X₁ = X₃, X₅ = ψ(X₁)}` via `(x₁, s, x₁₃, y₁₂₃, y₁₃₄)` w.r.t. `(x₁, s, x₁₃, x₂₃, x₃₄)` = `![1, 5, 6, 7, 9]`
    let u5 : Fin 5 → RatField 10 K := ![e (X 1), e (X 5), e (X 6), y 0, y 2]
    have hu5_inj : Function.Injective (aeval u5 : MvPolynomial (Fin 5) K →ₐ[K] RatField 10 K) := by
      refine aeval_injective_of_jacDet_ne_zero u5 ![1, 5, 6, 7, 9] ?_
      have htri : Matrix.IsLowerTriangular
          (Matrix.of fun k j : Fin 5 => ratPDeriv ((![1, 5, 6, 7, 9] : Fin 5 → Fin 10) j) (u5 k)) := by
        have hy0_9 : ratPDeriv 9 (y 0) = 0 := hfree_y0 9 (by decide)
        dsimp only [u5]; generalize y = y' at hy0_9 ⊢
        intro k j hkj; simp only [Matrix.of_apply]
        fin_cases k <;> fin_cases j <;>
          first | exact absurd hkj (by decide) | simp [e, ratPDeriv_X, hy0_9]
      rw [Matrix.det_of_isLowerTriangular _ htri, Fin.prod_univ_five]
      simp only [Matrix.of_apply, u5, e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        ratPDeriv_X, ↓reduceIte, one_mul]
      exact mul_ne_zero (hlo0.2 6) (hlo2.2 6)
    let φ5 := fracLiftOfInj u5 hu5_inj
    let v5 : Fin 7 → RatField 5 K :=
      ![ratEmb 5 K (X 0), ratEmb 5 K (X 1), ratEmb 5 K (X 2), ratEmb 5 K (X 1),
        ratEmb 5 K (X 3), psiVal c₀₂ (ratEmb 5 K (X 1)), ratEmb 5 K (X 4)]
    have hφ5_v : ∀ P : MvPolynomial (Fin 7) K, φ5 (aeval v5 P) = aeval (upVec z y 0) P := by
      intro P
      have hhom : φ5.comp (aeval v5).toRingHom =
          (aeval (upVec z y 0) : MvPolynomial (Fin 7) K →ₐ[K] RatField 10 K).toRingHom := by
        dsimp only [φ5]
        apply MvPolynomial.ringHom_ext
        · intro c
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
          exact fracLiftOfInj_algebraMap_K _ _ c
        · intro k
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
          fin_cases k
          · simp [v5, fracLiftOfInj_algebraMap, u5, upVec, z]
          · simp [v5, fracLiftOfInj_algebraMap, u5, upVec, z]
          · simp [v5, fracLiftOfInj_algebraMap, u5, upVec, z]
          · simp [v5, fracLiftOfInj_algebraMap, u5, upVec, z]
          · simp [v5, fracLiftOfInj_algebraMap, u5, upVec]
          · simp only [v5, upVec, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val, hy1]
            exact fracLiftOfInj_psiVal u5 hu5_inj c₀₂ 1
          · simp [v5, fracLiftOfInj_algebraMap, u5, upVec]
      exact RingHom.congr_fun hhom P
    have hA5 : aeval v5 A = 0 := φ5.injective (by rw [hφ5_v, hA_up1_0, map_zero])
    have hB5 : aeval v5 B = 0 := φ5.injective (by rw [hφ5_v, hB_up1_0, map_zero])
    exact grad_zero_of_indet_fivefold hGood.1 hc₂ hdc1 (s := 5) (Or.inr (Or.inl rfl)) v5 rfl
      (fun k hk => by fin_cases k <;> first | exact absurd rfl hk | exact ⟨_, rfl⟩)
      ⟨![X 0, X 1, X 1, X 2, X 2], rfl, fun k hk idx hidx => by
        have hidx' : ∀ a b : Fin 5, ratEmb 5 K (X a) = ratEmb 5 K (X b) → a = b := fun a b h => by
          have := ratEmb_injective 5 h
          have h1 := congrArg (MvPolynomial.eval (fun j : Fin 5 => if j = a then (1 : K) else 0)) this
          simp only [eval_X, ↓reduceIte] at h1
          by_contra hne; rw [if_neg (Ne.symm hne)] at h1; exact one_ne_zero h1
        fin_cases k
        · cases hidx' idx 0 hidx.symm; rfl
        · cases hidx' idx 1 hidx.symm; rfl
        · cases hidx' idx 2 hidx.symm; rfl
        · cases hidx' idx 1 hidx.symm; rfl
        · cases hidx' idx 3 hidx.symm; rfl
        · exact absurd rfl hk
        · cases hidx' idx 4 hidx.symm; rfl⟩
      hA5 hB5 _ _ _ _ rfl rfl rfl ha_ne hsol 4 rfl _ (hgrad 4)

/-- Row 3 of `not_P45_of_d2_moving`: `x₁₃ = x₁₄ = s` gives `G 5 = 0`. -/
private theorem not_P45_row3_hG5 [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hGood : GoodRule R)
    {S₀ c₀ : MvPolynomial (Fin 3) K} {c₀₂ ς_rem : MvPolynomial (Fin 2) K}
    (hfac : levelPoly R = rename embLeft S₀ * rename embMid (c₀₂ * ς_rem) * rename embRight c₀)
    (hS₀ : Irreducible S₀) (hS₀_d2 : S₀.degreeOf 2 = 0)
    (hc₀ : Irreducible c₀) (hc₂ : Irreducible c₀₂)
    (hc_eq : c₀ = rename midToRight c₀₂)
    (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc1 : c₀₂.degreeOf 1 = 1) (hrem_ne : ς_rem ≠ 0)
    (hP45 : ∀ (m : ℕ) (u : Fin 7 → RatField m K), u 4 = u 5 →
      evalUni (pderiv (1 : Fin 2) c₀₂) (u 4) ≠ 0 →
      aeval u (const7Free R) + psiVal c₀₂ (u 4) * aeval u (pivot7Free R) = 0) :
    (-(aeval (lowerLevel7 (ratEmb 3 K (X 0)) (ratEmb 3 K (X 1)) (ratEmb 3 K (X 2)))
      (pderiv (5 : Fin 6).succ (const7Free R)) +
      (-(aeval (![ratEmb 3 K (X 1), ratEmb 3 K (X 2), 0] : Fin 3 → LevelField K)
          (aeval (update (X : Fin 3 → MvPolynomial (Fin 3) K) 2 0) c₀)) /
        (aeval (![ratEmb 3 K (X 1), ratEmb 3 K (X 2), 0] : Fin 3 → LevelField K) (pderiv 2 c₀))) *
      aeval (lowerLevel7 (ratEmb 3 K (X 0)) (ratEmb 3 K (X 1)) (ratEmb 3 K (X 2)))
        (pderiv (5 : Fin 6).succ (pivot7Free R))) /
      aeval (lowerLevel7 (ratEmb 3 K (X 0)) (ratEmb 3 K (X 1)) (ratEmb 3 K (X 2))) (pivot7Free R)) = 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hdat := d2_moving_generic_levelDatum hGood.1 hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne
  obtain ⟨ha_ne, hsol, hgrad, _, _, _, _, _, _, _⟩ := hdat
  set A := pivot7Free R
  set B := const7Free R
  have h7 : (7 : Fin 8) ∈ R.vars := hGood.2.2.1 ▸ Finset.mem_univ 7
  obtain ⟨hγ_ne, hγ1, _, _, _⟩ := c02_wronskian_ne_zero hc₂ hdc0 hdc1
  · let e := ratEmb 10 K
    let z : Fin 11 → RatField 10 K :=
      ![e (X 0), e (X 1), e (X 2), e (X 3), e (X 4),
        e (X 5), e (X 6), e (X 6), e (X 7), e (X 8), e (X 9)]
    have hlo0 := generic_cube_reg_and_deriv hGood (z ∘ lowerFaceMap 0) (![0, 1, 2, 3, 5, 6, 7] : Fin 7 → Fin 10)
      (by decide) (fun k => by fin_cases k <;> rfl)
    have hlo1 := generic_cube_reg_and_deriv hGood (z ∘ lowerFaceMap 1) (![0, 1, 2, 4, 5, 6, 8] : Fin 7 → Fin 10)
      (by decide) (fun k => by fin_cases k <;> rfl)
    have hlo2 : aeval (z ∘ lowerFaceMap 2) A ≠ 0 :=
      aeval_pivot_ne_zero_of_contains_level ha_ne (z ∘ lowerFaceMap 2)
        ![X 0, X 1, X 3, X 4, X 6, X 6, X 9] (fun k => by fin_cases k <;> rfl)
        ![X 0, X 1, X 1, X 1, X 1, X 2, X 2, X 2, X 2, X 2]
        (fun k => by fin_cases k <;> simp)
    have hlo3 := generic_cube_reg_and_deriv hGood (z ∘ lowerFaceMap 3) (![0, 2, 3, 4, 7, 8, 9] : Fin 7 → Fin 10)
      (by decide) (fun k => by fin_cases k <;> rfl)
    have hA_all : ∀ ℓ : Fin 4, aeval (z ∘ lowerFaceMap ℓ) A ≠ 0 := fun ℓ => by
      fin_cases ℓ
      · exact hlo0.1
      · exact hlo1.1
      · exact hlo2
      · exact hlo3.1
    let y : Fin 4 → RatField 10 K := fun ℓ => -aeval (z ∘ lowerFaceMap ℓ) B / aeval (z ∘ lowerFaceMap ℓ) A
    have hγ6 : evalUni (pderiv (1 : Fin 2) c₀₂) (e (X 6)) ≠ 0 :=
      aeval_uni_ne_zero_of_ratPDeriv_ne_zero (i := 6) (by simp [e, ratPDeriv_X]) hγ1 hγ_ne
    have hy2 : y 2 = psiVal c₀₂ (e (X 6)) := by
      have hp := hP45 10 (z ∘ lowerFaceMap 2) rfl hγ6
      change aeval (z ∘ lowerFaceMap 2) B + psiVal c₀₂ (e (X 6)) * aeval (z ∘ lowerFaceMap 2) A = 0 at hp
      dsimp only [y]; rw [div_eq_iff (hA_all 2)]; linear_combination -hp
    have hfree_y0 : ∀ j : Fin 10, j ∉ ({0, 1, 2, 3, 5, 6, 7} : Finset (Fin 10)) → ratPDeriv j (y 0) = 0 := by
      intro j hj; dsimp only [y]
      rw [ratPDeriv_div_eq_zero_iff _ _ _ (hA_all 0), ratPDeriv_neg, ratPDeriv_aeval, ratPDeriv_aeval]
      have h0 : ∀ P : MvPolynomial (Fin 7) K,
          ∑ k : Fin 7, aeval (z ∘ lowerFaceMap 0) (pderiv k P) * ratPDeriv j ((z ∘ lowerFaceMap 0) k) = 0 := fun P =>
        Finset.sum_eq_zero fun k _ => by
          have hne : (![0, 1, 2, 3, 5, 6, 7] : Fin 7 → Fin 10) k ≠ j := fun h => hj (h ▸ by fin_cases k <;> decide)
          have hk : (z ∘ lowerFaceMap 0) k = e (X ((![0, 1, 2, 3, 5, 6, 7] : Fin 7 → Fin 10) k)) := by fin_cases k <;> rfl
          rw [hk, ratPDeriv_X, if_neg hne, mul_zero]
      rw [h0, h0]; ring
    have hfree_y1 : ∀ j : Fin 10, j ∉ ({0, 1, 2, 4, 5, 6, 8} : Finset (Fin 10)) → ratPDeriv j (y 1) = 0 := by
      intro j hj; dsimp only [y]
      rw [ratPDeriv_div_eq_zero_iff _ _ _ (hA_all 1), ratPDeriv_neg, ratPDeriv_aeval, ratPDeriv_aeval]
      have h0 : ∀ P : MvPolynomial (Fin 7) K,
          ∑ k : Fin 7, aeval (z ∘ lowerFaceMap 1) (pderiv k P) * ratPDeriv j ((z ∘ lowerFaceMap 1) k) = 0 := fun P =>
        Finset.sum_eq_zero fun k _ => by
          have hne : (![0, 1, 2, 4, 5, 6, 8] : Fin 7 → Fin 10) k ≠ j := fun h => hj (h ▸ by fin_cases k <;> decide)
          have hk : (z ∘ lowerFaceMap 1) k = e (X ((![0, 1, 2, 4, 5, 6, 8] : Fin 7 → Fin 10) k)) := by fin_cases k <;> rfl
          rw [hk, ratPDeriv_X, if_neg hne, mul_zero]
      rw [h0, h0]; ring
    -- `up-2` (`upVec z y 1`) is dominant onto `K⁷` via `(x₂, x₁₂, x₂₃, x₂₄, x₃, x₄, x₃₄)` = `![2, 5, 7, 8, 3, 4, 9]`
    have hup2_inj : Function.Injective (aeval (upVec z y 1) : MvPolynomial (Fin 7) K →ₐ[K] RatField 10 K) := by
      refine aeval_injective_of_jacDet_ne_zero (upVec z y 1) ![2, 5, 7, 8, 3, 4, 9] ?_
      have htri : Matrix.IsLowerTriangular
          (Matrix.of fun k j : Fin 7 =>
            ratPDeriv ((![2, 5, 7, 8, 3, 4, 9] : Fin 7 → Fin 10) j) (upVec z y 1 k)) := by
        have hy0_4 : ratPDeriv 4 (y 0) = 0 := hfree_y0 4 (by decide)
        have hy0_9 : ratPDeriv 9 (y 0) = 0 := hfree_y0 9 (by decide)
        have hy1_9 : ratPDeriv 9 (y 1) = 0 := hfree_y1 9 (by decide)
        generalize y = y' at hy0_4 hy0_9 hy1_9 ⊢
        intro k j hkj; simp only [Matrix.of_apply]
        fin_cases k <;> fin_cases j <;>
          first | exact absurd hkj (by decide) | simp [upVec, z, e, ratPDeriv_X, hy0_4, hy0_9, hy1_9]
      rw [Matrix.det_of_isLowerTriangular _ htri, Fin.prod_univ_seven]
      simp only [Matrix.of_apply, upVec, z, e, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, ratPDeriv_X, ↓reduceIte, one_mul]
      exact mul_ne_zero (mul_ne_zero (hlo0.2 3) (hlo1.2 3)) (hlo3.2 6)
    have hA_up2 : aeval (upVec z y 1) A ≠ 0 :=
      fun h => pivot7Free_ne_zero hGood.1 h7 (hup2_inj (h.trans (map_zero _).symm))
    have hcr := cross_identity_field hGood.1 h7 hGood.2.2.2 z hA_all 0 1
    have hA_up1_0 : aeval (upVec z y 0) A = 0 := by
      by_contra hA1
      have hT : -aeval (upVec z y 0) B / aeval (upVec z y 0) A =
          -aeval (upVec z y 1) B / aeval (upVec z y 1) A := by
        rw [div_eq_div_iff hA1 hA_up2]; linear_combination hcr
      have hder := congrArg (ratPDeriv 9) hT
      have hL0 : ratPDeriv 9 (-aeval (upVec z y 0) B / aeval (upVec z y 0) A) = 0 := by
        rw [ratPDeriv_div_eq_zero_iff _ _ _ hA1, ratPDeriv_neg, ratPDeriv_aeval, ratPDeriv_aeval]
        have h0 : ∀ P : MvPolynomial (Fin 7) K,
            ∑ k : Fin 7, aeval (upVec z y 0) (pderiv k P) * ratPDeriv 9 (upVec z y 0 k) = 0 := fun P =>
          Finset.sum_eq_zero fun k _ => by
            fin_cases k
            · simp [upVec, z, e, ratPDeriv_X]
            · simp [upVec, z, e, ratPDeriv_X]
            · simp [upVec, z, e, ratPDeriv_X]
            · simp [upVec, z, e, ratPDeriv_X]
            · simp [upVec, hfree_y0 9 (by decide)]
            · simp [upVec, hfree_y1 9 (by decide)]
            · simp only [upVec, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hy2]
              rw [ratPDeriv_psiVal 9 hc₂ hdc1 hγ6, ratPDeriv_X]; simp
        rw [h0, h0]; ring
      have hRne : ratPDeriv 9 (-aeval (upVec z y 1) B / aeval (upVec z y 1) A) ≠ 0 := by
        rw [ne_eq, ratPDeriv_div_eq_zero_iff _ _ _ hA_up2, ratPDeriv_neg, ratPDeriv_aeval, ratPDeriv_aeval]
        have hsum : ∀ P : MvPolynomial (Fin 7) K,
            ∑ k : Fin 7, aeval (upVec z y 1) (pderiv k P) * ratPDeriv 9 (upVec z y 1 k) =
              aeval (upVec z y 1) (pderiv 6 P) * ratPDeriv 9 (y 3) := fun P => by
          rw [Finset.sum_eq_single 6]
          · rfl
          · intro k _ hk6
            fin_cases k
            · simp [upVec, z, e, ratPDeriv_X]
            · simp [upVec, z, e, ratPDeriv_X]
            · simp [upVec, z, e, ratPDeriv_X]
            · simp [upVec, z, e, ratPDeriv_X]
            · simp [upVec, hfree_y0 9 (by decide)]
            · simp [upVec, hfree_y1 9 (by decide)]
            · exact absurd rfl hk6
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum, hsum]
        intro h0
        have hmul : aeval (upVec z y 1) (A * pderiv 6 B - B * pderiv 6 A) * ratPDeriv 9 (y 3) = 0 := by
          rw [map_sub, map_mul, map_mul]; linear_combination -h0
        have hW0 := (mul_eq_zero.mp hmul).resolve_right (hlo3.2 6)
        exact wronskian_ne_zero_of_goodRule hGood 6 (hup2_inj (hW0.trans (map_zero _).symm))
      exact hRne (hder.symm.trans hL0)
    have hB_up1_0 : aeval (upVec z y 0) B = 0 := by
      dsimp only at hcr; rw [hA_up1_0, zero_mul] at hcr
      exact (mul_eq_zero.mp hcr.symm).resolve_left hA_up2
    -- `up-1` is dominant onto `N⁽³⁾ = {X₂ = X₃, X₆ = ψ(X₂)}` via `(x₁, s, x₁₂, y₁₂₃, y₁₂₄)` w.r.t. `(x₁, s, x₁₂, x₂₃, x₂₄)` = `![1, 6, 5, 7, 8]`
    let u5 : Fin 5 → RatField 10 K := ![e (X 1), e (X 6), e (X 5), y 0, y 1]
    have hu5_inj : Function.Injective (aeval u5 : MvPolynomial (Fin 5) K →ₐ[K] RatField 10 K) := by
      refine aeval_injective_of_jacDet_ne_zero u5 ![1, 6, 5, 7, 8] ?_
      have htri : Matrix.IsLowerTriangular
          (Matrix.of fun k j : Fin 5 => ratPDeriv ((![1, 6, 5, 7, 8] : Fin 5 → Fin 10) j) (u5 k)) := by
        have hy0_8 : ratPDeriv 8 (y 0) = 0 := hfree_y0 8 (by decide)
        dsimp only [u5]; generalize y = y' at hy0_8 ⊢
        intro k j hkj; simp only [Matrix.of_apply]
        fin_cases k <;> fin_cases j <;>
          first | exact absurd hkj (by decide) | simp [e, ratPDeriv_X, hy0_8]
      rw [Matrix.det_of_isLowerTriangular _ htri, Fin.prod_univ_five]
      simp only [Matrix.of_apply, u5, e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        ratPDeriv_X, ↓reduceIte, one_mul]
      exact mul_ne_zero (hlo0.2 6) (hlo1.2 6)
    let φ5 := fracLiftOfInj u5 hu5_inj
    let v5 : Fin 7 → RatField 5 K :=
      ![ratEmb 5 K (X 0), ratEmb 5 K (X 2), ratEmb 5 K (X 1), ratEmb 5 K (X 1),
        ratEmb 5 K (X 3), ratEmb 5 K (X 4), psiVal c₀₂ (ratEmb 5 K (X 1))]
    have hφ5_v : ∀ P : MvPolynomial (Fin 7) K, φ5 (aeval v5 P) = aeval (upVec z y 0) P := by
      intro P
      have hhom : φ5.comp (aeval v5).toRingHom =
          (aeval (upVec z y 0) : MvPolynomial (Fin 7) K →ₐ[K] RatField 10 K).toRingHom := by
        dsimp only [φ5]
        apply MvPolynomial.ringHom_ext
        · intro c
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
          exact fracLiftOfInj_algebraMap_K _ _ c
        · intro k
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
          fin_cases k
          · simp [v5, fracLiftOfInj_algebraMap, u5, upVec, z]
          · simp [v5, fracLiftOfInj_algebraMap, u5, upVec, z]
          · simp [v5, fracLiftOfInj_algebraMap, u5, upVec, z]
          · simp [v5, fracLiftOfInj_algebraMap, u5, upVec, z]
          · simp [v5, fracLiftOfInj_algebraMap, u5, upVec]
          · simp [v5, fracLiftOfInj_algebraMap, u5, upVec]
          · simp only [v5, upVec, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val, hy2]
            exact fracLiftOfInj_psiVal u5 hu5_inj c₀₂ 1
      exact RingHom.congr_fun hhom P
    have hA5 : aeval v5 A = 0 := φ5.injective (by rw [hφ5_v, hA_up1_0, map_zero])
    have hB5 : aeval v5 B = 0 := φ5.injective (by rw [hφ5_v, hB_up1_0, map_zero])
    exact grad_zero_of_indet_fivefold hGood.1 hc₂ hdc1 (s := 6) (Or.inr (Or.inr rfl)) v5 rfl
      (fun k hk => by fin_cases k <;> first | exact absurd rfl hk | exact ⟨_, rfl⟩)
      ⟨![X 0, X 1, X 1, X 2, X 2], rfl, fun k hk idx hidx => by
        have hidx' : ∀ a b : Fin 5, ratEmb 5 K (X a) = ratEmb 5 K (X b) → a = b := fun a b h => by
          have := ratEmb_injective 5 h
          have h1 := congrArg (MvPolynomial.eval (fun j : Fin 5 => if j = a then (1 : K) else 0)) this
          simp only [eval_X, ↓reduceIte] at h1
          by_contra hne; rw [if_neg (Ne.symm hne)] at h1; exact one_ne_zero h1
        fin_cases k
        · cases hidx' idx 0 hidx.symm; rfl
        · cases hidx' idx 2 hidx.symm; rfl
        · cases hidx' idx 1 hidx.symm; rfl
        · cases hidx' idx 1 hidx.symm; rfl
        · cases hidx' idx 3 hidx.symm; rfl
        · cases hidx' idx 4 hidx.symm; rfl
        · exact absurd rfl hk⟩
      hA5 hB5 _ _ _ _ rfl rfl rfl ha_ne hsol 5 rfl _ (hgrad 5)

/-- **Theorems 105.1 + 105.2 (for `P₄₅` in nonconstant D2)**:
If `f = ψ(X₄)` on `H₄₅ = {X₄ = X₅}`, then `G 3 = G 4 = G 5 = 0`, contradicting `G 3 + G 4 + G 5 ≠ 0`! -/
theorem not_P45_of_d2_moving [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hGood : GoodRule R)
    {S₀ c₀ : MvPolynomial (Fin 3) K} {c₀₂ ς_rem : MvPolynomial (Fin 2) K}
    (hfac : levelPoly R = rename embLeft S₀ * rename embMid (c₀₂ * ς_rem) * rename embRight c₀)
    (hS₀ : Irreducible S₀) (hS₀_d2 : S₀.degreeOf 2 = 0)
    (hc₀ : Irreducible c₀) (hc₂ : Irreducible c₀₂)
    (hc_eq : c₀ = rename midToRight c₀₂)
    (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc1 : c₀₂.degreeOf 1 = 1) (hrem_ne : ς_rem ≠ 0)
    (hP45 : ∀ (m : ℕ) (u : Fin 7 → RatField m K), u 4 = u 5 →
      evalUni (pderiv (1 : Fin 2) c₀₂) (u 4) ≠ 0 →
      aeval u (const7Free R) + psiVal c₀₂ (u 4) * aeval u (pivot7Free R) = 0) :
    False := by
  have hG456 := (d2_moving_generic_levelDatum hGood.1 hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne).2.2.2.2.1
  have hG3 := not_P45_row1_hG3 hGood hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne hP45
  have hG4 := not_P45_row2_hG4 hGood hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne hP45
  have hG5 := not_P45_row3_hG5 hGood hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne hP45
  dsimp only [ratEmb] at hG3 hG4 hG5
  exact hG456 (by dsimp only; rw [hG3, hG4, hG5]; ring)

end NotP45

end

end IntegrableSystems.CubeType.O2ResidualD2Moving
