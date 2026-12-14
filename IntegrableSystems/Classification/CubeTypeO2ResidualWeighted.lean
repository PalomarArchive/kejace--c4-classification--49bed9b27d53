module

public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Divisibility.Units
public import Mathlib.Tactic

/-!
# Weighted finite Taylor obstruction for R-ds (§38)

Notes: `docs/conjectures/o2-rds-astra.md` §38 (also §§39, 41).

Let `L` be a commutative ring (typically a field), `S` a commutative `L`-algebra (e.g., a
polynomial ring or function field in independent source parameters), `w : σ → ℕ` weights on target
coordinates, and `U : ι → σ → PowerSeries S` a family of formal input maps whose coordinate `i`
has leading `ε`-term `ε^(w i) · W l i` and strictly higher `ε`-order corrections
(`HasWeightedLead w (W l) (U l)`).

* **Coefficient extraction** (`coeff_aeval_eq_zero_of_lt`,
  `coeff_aeval_eq_aeval_weightedHomogeneousComponent`): if every monomial in `P.support` has
  weight `≥ d`, then `aeval U P ∈ PowerSeries S` has vanishing coefficients below `d`, and its
  `d`-th coefficient equals `aeval W (weightedHomogeneousComponent w d P)`.
* **Lowest weighted component** (`weightedOrder`, `weightedLead`): for nonzero `P`,
  `weightedOrder w P` is the minimum weight in `P.support` and `weightedLead w P` is the
  corresponding nonzero weighted homogeneous component.
* **Proportionality from leading-term rigidity** (`exists_eq_C_mul_of_weightedCross_of_clearedRigid`
  and the fraction-field / algebraic-independence form `exists_eq_C_mul_of_weightedCross`):
  if `A, B : MvPolynomial σ L` are nonzero, their full all-orders pullbacks satisfy all pair cross
  identities `aeval (U l) A * aeval (U m) B = aeval (U m) A * aeval (U l) B`, and the leading maps
  `W` admit no nonconstant common rational invariants, then `∃ c : L, c ≠ 0 ∧ B = C c * A`.
  The proof extracts the leading cross identity to get `weightedLead w B = C c * weightedLead w A`
  (forcing `weightedOrder w B = weightedOrder w A`), then repeats the leading-term extraction on
  `B - C c * A`, whose strictly larger weighted order yields a contradiction if nonzero.
* **Closing contradiction** (`false_of_eq_C_mul_of_isRelPrime`, `not_isUnit_of_eval_zero`,
  `false_of_weightedCross_of_isRelPrime`): if `IsRelPrime A B` and `eval 0 A = 0`, then
  `B = C c * A` is impossible.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ResidualWeighted

open Function Finset MvPolynomial

noncomputable section

/-! ## Power-series coefficient extraction for products and powers -/

section PowerSeriesOrder

variable {S : Type*} [CommSemiring S]

/-- Product of power series vanishing below orders `a` and `b` vanishes below `a + b`. -/
theorem coeff_mul_eq_zero_of_lt {f g : PowerSeries S} {a b k : ℕ}
    (hf : ∀ i < a, PowerSeries.coeff i f = 0)
    (hg : ∀ j < b, PowerSeries.coeff j g = 0)
    (hk : k < a + b) :
    PowerSeries.coeff k (f * g) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hp' : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
  by_cases h1 : p.1 < a
  · rw [hf p.1 h1, zero_mul]
  · have h2 : p.2 < b := by omega
    rw [hg p.2 h2, mul_zero]

/-- Leading coefficient `(a + b)` of a product of power series vanishing below `a` and `b`. -/
theorem coeff_mul_add_eq {f g : PowerSeries S} {a b : ℕ}
    (hf : ∀ i < a, PowerSeries.coeff i f = 0)
    (hg : ∀ j < b, PowerSeries.coeff j g = 0) :
    PowerSeries.coeff (a + b) (f * g) = PowerSeries.coeff a f * PowerSeries.coeff b g := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_single (a, b) ?_ ?_
  · intro p hp hne
    have hp' : p.1 + p.2 = a + b := Finset.mem_antidiagonal.mp hp
    by_cases h1 : p.1 < a
    · rw [hf p.1 h1, zero_mul]
    · by_cases h2 : p.2 < b
      · rw [hg p.2 h2, mul_zero]
      · exfalso
        apply hne
        ext <;> omega
  · intro hnot
    simp at hnot

/-- Power of a power series vanishing below `a` vanishes below `n * a` and has `(n * a)`-th
coefficient `(coeff a f) ^ n`. -/
theorem coeff_pow_order {f : PowerSeries S} {a : ℕ}
    (hf : ∀ i < a, PowerSeries.coeff i f = 0) (n : ℕ) :
    (∀ k < n * a, PowerSeries.coeff k (f ^ n) = 0) ∧
      PowerSeries.coeff (n * a) (f ^ n) = (PowerSeries.coeff a f) ^ n := by
  induction n with
  | zero =>
    refine ⟨fun k hk ↦ by simp at hk, ?_⟩
    simp
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    refine ⟨fun k hk ↦ coeff_mul_eq_zero_of_lt ih.1 hf hk, ?_⟩
    rw [coeff_mul_add_eq ih.1 hf, ih.2, pow_succ]

/-- Finite product of power series vanishing below `a i` vanishes below `∑ i ∈ s, a i` and has
leading coefficient `∏ i ∈ s, coeff (a i) (f i)`. -/
theorem coeff_prod_order {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → PowerSeries S) (a : α → ℕ)
    (hf : ∀ i ∈ s, ∀ k < a i, PowerSeries.coeff k (f i) = 0) :
    (∀ k < ∑ i ∈ s, a i, PowerSeries.coeff k (∏ i ∈ s, f i) = 0) ∧
      PowerSeries.coeff (∑ i ∈ s, a i) (∏ i ∈ s, f i) =
        ∏ i ∈ s, PowerSeries.coeff (a i) (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun k hk ↦ by simp at hk, ?_⟩
    simp
  | @insert x s hxs ih =>
    have hxs' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hx := hf x (Finset.mem_insert_self x s)
    rw [Finset.sum_insert hxs, Finset.prod_insert hxs, Finset.prod_insert hxs]
    refine ⟨fun k hk ↦ coeff_mul_eq_zero_of_lt hx hxs'.1 hk, ?_⟩
    rw [coeff_mul_add_eq hx hxs'.1, hxs'.2]

end PowerSeriesOrder

/-! ## Weighted leading terms of formal input maps -/

section WeightedEval

variable {σ L S : Type*} [CommRing L] [CommRing S] [Algebra L S]

/-- A formal input map `U : σ → PowerSeries S` has weighted leading map `W : σ → S` with respect
to weights `w : σ → ℕ` if each coordinate `U i` vanishes below `ε^(w i)` and has `ε^(w i)`
coefficient `W i`. -/
def HasWeightedLead (w : σ → ℕ) (W : σ → S) (U : σ → PowerSeries S) : Prop :=
  ∀ i : σ, (∀ k < w i, PowerSeries.coeff k (U i) = 0) ∧ PowerSeries.coeff (w i) (U i) = W i

/-- Convenience constructor for explicit `U i = C (W i) * X^(w i) + X^(w i + 1) * R i`. -/
theorem hasWeightedLead_of_add_X_pow_mul {w : σ → ℕ} {W : σ → S} {U R : σ → PowerSeries S}
    (hU : ∀ i, U i = PowerSeries.C (W i) * PowerSeries.X ^ (w i) +
      PowerSeries.X ^ (w i + 1) * R i) :
    HasWeightedLead w W U := by
  intro i
  rw [hU i]
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [map_add, PowerSeries.coeff_C_mul_X_pow, ite_eq_right (ne_of_lt hk), zero_add,
      mul_comm (PowerSeries.X ^ (w i + 1)), PowerSeries.coeff_mul_X_pow',
      ite_eq_right (by omega)]
  · rw [map_add, PowerSeries.coeff_C_mul_X_pow, ite_eq_left rfl,
      mul_comm (PowerSeries.X ^ (w i + 1)), PowerSeries.coeff_mul_X_pow',
      ite_eq_right (by omega), add_zero]

/-- Coefficient extraction for a single monomial `monomial d c`. -/
private theorem coeff_aeval_monomial [DecidableEq σ] {w : σ → ℕ} {W : σ → S}
    {U : σ → PowerSeries S} (hU : HasWeightedLead w W U) (d : σ →₀ ℕ) (c : L) :
    (∀ k < Finsupp.weight w d, PowerSeries.coeff k (aeval U (monomial d c)) = 0) ∧
      PowerSeries.coeff (Finsupp.weight w d) (aeval U (monomial d c)) =
        aeval W (monomial d c) := by
  have hwt : Finsupp.weight w d = ∑ i ∈ d.support, d i * w i := by
    simp [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  have hprod : (∀ k < ∑ i ∈ d.support, d i * w i,
      PowerSeries.coeff k (∏ i ∈ d.support, U i ^ d i) = 0) ∧
      PowerSeries.coeff (∑ i ∈ d.support, d i * w i) (∏ i ∈ d.support, U i ^ d i) =
        ∏ i ∈ d.support, (W i) ^ d i := by
    have hp := coeff_prod_order d.support (fun i ↦ U i ^ d i) (fun i ↦ d i * w i)
      (fun i _ ↦ (coeff_pow_order (hU i).1 (d i)).1)
    refine ⟨hp.1, hp.2.trans ?_⟩
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [(coeff_pow_order (hU i).1 (d i)).2, (hU i).2]
  have haevU : aeval U (monomial d c) =
      PowerSeries.C (algebraMap L S c) * ∏ i ∈ d.support, U i ^ d i := by
    rw [aeval_monomial, Finsupp.prod, IsScalarTower.algebraMap_apply L S (PowerSeries S)]
    rfl
  have haevW : aeval W (monomial d c) = algebraMap L S c * ∏ i ∈ d.support, (W i) ^ d i := by
    rw [aeval_monomial, Finsupp.prod]
  rw [hwt, haevU, haevW]
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [PowerSeries.coeff_C_mul, hprod.1 k hk, mul_zero]
  · rw [PowerSeries.coeff_C_mul, hprod.2]

/-- If every monomial in `P.support` has weight `≥ d`, then `aeval U P` vanishes below `ε^d`. -/
theorem coeff_aeval_eq_zero_of_lt [DecidableEq σ] {w : σ → ℕ} {W : σ → S}
    {U : σ → PowerSeries S} (hU : HasWeightedLead w W U) {P : MvPolynomial σ L} {d : ℕ}
    (hP : ∀ m ∈ P.support, d ≤ Finsupp.weight w m) {k : ℕ} (hk : k < d) :
    PowerSeries.coeff k (aeval U P) = 0 := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  exact (coeff_aeval_monomial hU m (P.coeff m)).1 k (lt_of_lt_of_le hk (hP m hm))

/-- If every monomial in `P.support` has weight `≥ d`, then the `ε^d`-coefficient of `aeval U P`
equals `aeval W (weightedHomogeneousComponent w d P)`. -/
theorem coeff_aeval_eq_aeval_weightedHomogeneousComponent [DecidableEq σ]
    {w : σ → ℕ} {W : σ → S} {U : σ → PowerSeries S}
    (hU : HasWeightedLead w W U) {P : MvPolynomial σ L} {d : ℕ}
    (hP : ∀ m ∈ P.support, d ≤ Finsupp.weight w m) :
    PowerSeries.coeff d (aeval U P) =
      aeval W (weightedHomogeneousComponent w d P) := by
  rw [weightedHomogeneousComponent_apply]
  conv_lhs => rw [P.as_sum]
  rw [map_sum, map_sum, map_sum]
  rw [← Finset.sum_filter_add_sum_filter_not P.support (fun m ↦ Finsupp.weight w m = d)]
  have hrest : ∑ m ∈ P.support.filter (fun m ↦ ¬ Finsupp.weight w m = d),
      PowerSeries.coeff d (aeval U (monomial m (P.coeff m))) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    obtain ⟨hmS, hne⟩ := Finset.mem_filter.mp hm
    have hlt : d < Finsupp.weight w m := lt_of_le_of_ne (hP m hmS) (Ne.symm hne)
    exact (coeff_aeval_monomial hU m (P.coeff m)).1 d hlt
  rw [hrest, add_zero]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  obtain ⟨_, hweq⟩ := Finset.mem_filter.mp hm
  rw [← hweq]
  exact (coeff_aeval_monomial hU m (P.coeff m)).2

end WeightedEval

/-! ## Lowest weighted degree and lowest weighted homogeneous component -/

section WeightedLead

variable {σ L : Type*} [CommRing L]

/-- The lowest weighted degree among monomials in `P.support` (and `0` for `P = 0`). -/
def weightedOrder (w : σ → ℕ) (P : MvPolynomial σ L) : ℕ :=
  if h : P.support.Nonempty then (P.support.image (Finsupp.weight w)).min' (h.image _) else 0

/-- The lowest nonzero weighted homogeneous component of `P`. -/
def weightedLead (w : σ → ℕ) (P : MvPolynomial σ L) : MvPolynomial σ L :=
  weightedHomogeneousComponent w (weightedOrder w P) P

theorem weightedOrder_le_weight {w : σ → ℕ} {P : MvPolynomial σ L} {m : σ →₀ ℕ}
    (hm : m ∈ P.support) :
    weightedOrder w P ≤ Finsupp.weight w m := by
  have hne : P.support.Nonempty := ⟨m, hm⟩
  rw [weightedOrder, dite_eq_left hne]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hm)

theorem weightedLead_isWeightedHomogeneous (w : σ → ℕ) (P : MvPolynomial σ L) :
    (weightedLead w P).IsWeightedHomogeneous w (weightedOrder w P) :=
  weightedHomogeneousComponent_isWeightedHomogeneous _ _

theorem weightedLead_ne_zero {w : σ → ℕ} {P : MvPolynomial σ L} (hP : P ≠ 0) :
    weightedLead w P ≠ 0 := by
  have hne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  have hmem : weightedOrder w P ∈ P.support.image (Finsupp.weight w) := by
    rw [weightedOrder, dite_eq_left hne]
    exact Finset.min'_mem _ _
  obtain ⟨m, hmS, hmw⟩ := Finset.mem_image.mp hmem
  intro h0
  have hc := congrArg (fun Q : MvPolynomial σ L ↦ Q.coeff m) h0
  simp only [weightedLead, coeff_weightedHomogeneousComponent, ite_eq_left hmw,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
  exact MvPolynomial.mem_support_iff.mp hmS hc

/-- Two nonzero proportional weighted homogeneous polynomials have the same weighted degree. -/
theorem eq_of_isWeightedHomogeneous_eq_C_mul {w : σ → ℕ} {d e : ℕ}
    {P Q : MvPolynomial σ L} {c : L}
    (hP : P.IsWeightedHomogeneous w d) (hQ : Q.IsWeightedHomogeneous w e)
    (hQ0 : Q ≠ 0) (heq : Q = C c * P) : e = d := by
  obtain ⟨m, hmQ⟩ := MvPolynomial.support_nonempty.mpr hQ0
  have hme : Finsupp.weight w m = e := hQ (MvPolynomial.mem_support_iff.mp hmQ)
  have hmP : P.coeff m ≠ 0 := by
    intro h0
    have hQm : Q.coeff m = 0 := by rw [heq, coeff_C_mul, h0, mul_zero]
    exact MvPolynomial.mem_support_iff.mp hmQ hQm
  have hmd : Finsupp.weight w m = d := hP hmP
  exact hme.symm.trans hmd

/-- If `weightedOrder w A = d`, `weightedOrder w B = d`, and `weightedLead w B = C c * weightedLead w A`,
then any nonzero `B - C c * A` has strictly larger `weightedOrder` than `d`. -/
theorem weightedOrder_lt_of_sub_eq_zero_lead {w : σ → ℕ} {A B : MvPolynomial σ L} {c : L}
    (hord : weightedOrder w B = weightedOrder w A)
    (hlead : weightedLead w B = C c * weightedLead w A)
    (hsub : B - C c * A ≠ 0) :
    weightedOrder w A < weightedOrder w (B - C c * A) := by
  set d := weightedOrder w A
  set R := B - C c * A
  have hle : d ≤ weightedOrder w R := by
    have hne : R.support.Nonempty := MvPolynomial.support_nonempty.mpr hsub
    have hmem : weightedOrder w R ∈ R.support.image (Finsupp.weight w) := by
      rw [weightedOrder, dite_eq_left hne]
      exact Finset.min'_mem _ _
    obtain ⟨m, hmR, hmw⟩ := Finset.mem_image.mp hmem
    rw [← hmw]
    have hmc : R.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hmR
    by_cases hmB : B.coeff m ≠ 0
    · rw [← hord]
      exact weightedOrder_le_weight (MvPolynomial.mem_support_iff.mpr hmB)
    · push Not at hmB
      have hmA : A.coeff m ≠ 0 := by
        intro h0
        apply hmc
        simp [R, hmB, h0]
      exact weightedOrder_le_weight (MvPolynomial.mem_support_iff.mpr hmA)
  have hne_d : weightedOrder w R ≠ d := by
    intro heq
    have hzero : weightedLead w R = 0 := by
      rw [weightedLead, heq]
      change weightedHomogeneousComponent w d (B - C c * A) = 0
      rw [map_sub, weightedHomogeneousComponent_C_mul]
      change weightedHomogeneousComponent w d B - C c * weightedLead w A = 0
      rw [← hord]
      change weightedLead w B - C c * weightedLead w A = 0
      rw [hlead, sub_self]
    exact weightedLead_ne_zero hsub hzero
  exact lt_of_le_of_ne hle (Ne.symm hne_d)

end WeightedLead

/-! ## General weighted finite Taylor obstruction (Theorem 38.1) -/

section Obstruction

variable {σ ι L S : Type*} [CommRing L] [CommRing S] [Algebra L S]

/-- **Cleared common-rational-invariant rigidity** for weighted homogeneous polynomials on the
leading maps `W : ι → σ → S`. -/
def WeightedCommonRatInvariantRigid (w : σ → ℕ) (W : ι → σ → S) : Prop :=
  ∀ (d e : ℕ) (P Q : MvPolynomial σ L),
    P ≠ 0 → P.IsWeightedHomogeneous w d → Q.IsWeightedHomogeneous w e →
    (∀ l m : ι, aeval (W l) P * aeval (W m) Q = aeval (W m) P * aeval (W l) Q) →
    ∃ c : L, Q = C c * P

/-- **Full cleared common-rational-invariant rigidity** (without homogeneity restriction). -/
def CommonRatInvariantRigid (W : ι → σ → S) : Prop :=
  ∀ (P Q : MvPolynomial σ L), P ≠ 0 →
    (∀ l m : ι, aeval (W l) P * aeval (W m) Q = aeval (W m) P * aeval (W l) Q) →
    ∃ c : L, Q = C c * P

theorem CommonRatInvariantRigid.toWeighted {w : σ → ℕ} {W : ι → σ → S}
    (h : CommonRatInvariantRigid (L := L) W) :
    WeightedCommonRatInvariantRigid (L := L) w W :=
  fun _ _ P Q hP _ _ hcross ↦ h P Q hP hcross

/-- **Fraction-field common-rational-invariant rigidity**: the only rational functions `Q / P`
having equal pullbacks along all `W l` in `FractionRing S` are constants `c ∈ L`. -/
def CommonRatInvariantRigidFrac [IsDomain S] (W : ι → σ → S) : Prop :=
  ∀ (P Q : MvPolynomial σ L), P ≠ 0 →
    (∀ l m : ι,
      algebraMap S (FractionRing S) (aeval (W l) Q) /
          algebraMap S (FractionRing S) (aeval (W l) P) =
        algebraMap S (FractionRing S) (aeval (W m) Q) /
          algebraMap S (FractionRing S) (aeval (W m) P)) →
    ∃ c : L, Q = C c * P

/-- Dominance (algebraic independence / injectivity of `aeval (W l)`) converts fraction-field
rigidity into cleared rigidity. -/
theorem commonRatInvariantRigid_of_fracRigid [IsDomain S] {W : ι → σ → S}
    (hdom : ∀ l : ι, Function.Injective (aeval (W l) : MvPolynomial σ L →ₐ[L] S))
    (hrigid : CommonRatInvariantRigidFrac (L := L) W) :
    CommonRatInvariantRigid (L := L) W := by
  intro P Q hP hcross
  refine hrigid P Q hP fun l m ↦ ?_
  have hPl : aeval (W l) P ≠ 0 := by
    intro h0
    exact hP (hdom l (by rw [h0, map_zero]))
  have hPm : aeval (W m) P ≠ 0 := by
    intro h0
    exact hP (hdom m (by rw [h0, map_zero]))
  have hPl' : algebraMap S (FractionRing S) (aeval (W l) P) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective S (FractionRing S))).mpr hPl
  have hPm' : algebraMap S (FractionRing S) (aeval (W m) P) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective S (FractionRing S))).mpr hPm
  rw [div_eq_div_iff hPl' hPm', ← map_mul, ← map_mul]
  exact congrArg (algebraMap S (FractionRing S)) (by rw [mul_comm, ← hcross l m, mul_comm])

/-- Leading-term cross identity extracted from all-orders formal cross identities. -/
theorem leading_cross_of_formal_cross [DecidableEq σ] {w : σ → ℕ} {W : ι → σ → S}
    {U : ι → σ → PowerSeries S} (hU : ∀ l, HasWeightedLead w (W l) (U l))
    {A B : MvPolynomial σ L}
    (hcross : ∀ l m : ι, aeval (U l) A * aeval (U m) B = aeval (U m) A * aeval (U l) B)
    (l m : ι) :
    aeval (W l) (weightedLead w A) * aeval (W m) (weightedLead w B) =
      aeval (W m) (weightedLead w A) * aeval (W l) (weightedLead w B) := by
  set d := weightedOrder w A
  set e := weightedOrder w B
  have hltA : ∀ r, ∀ k < d, PowerSeries.coeff k (aeval (U r) A) = 0 := fun r k hk ↦
    coeff_aeval_eq_zero_of_lt (hU r) (fun _ hm ↦ weightedOrder_le_weight hm) hk
  have hltB : ∀ r, ∀ k < e, PowerSeries.coeff k (aeval (U r) B) = 0 := fun r k hk ↦
    coeff_aeval_eq_zero_of_lt (hU r) (fun _ hm ↦ weightedOrder_le_weight hm) hk
  have hleadA : ∀ r, PowerSeries.coeff d (aeval (U r) A) = aeval (W r) (weightedLead w A) :=
    fun r ↦ coeff_aeval_eq_aeval_weightedHomogeneousComponent (hU r)
      (fun _ hm ↦ weightedOrder_le_weight hm)
  have hleadB : ∀ r, PowerSeries.coeff e (aeval (U r) B) = aeval (W r) (weightedLead w B) :=
    fun r ↦ coeff_aeval_eq_aeval_weightedHomogeneousComponent (hU r)
      (fun _ hm ↦ weightedOrder_le_weight hm)
  have hcoeff := congrArg (PowerSeries.coeff (d + e)) (hcross l m)
  rw [coeff_mul_add_eq (hltA l) (hltB m), coeff_mul_add_eq (hltA m) (hltB l),
    hleadA l, hleadA m, hleadB l, hleadB m] at hcoeff
  exact hcoeff

/-- **General weighted finite Taylor obstruction (Theorem 38.1, cleared rigidity form)**:
if `A, B` are nonzero polynomials whose all-orders pullbacks along `U_l = ε^w W_l + O(ε^{w+1})`
satisfy all pair cross identities, and `W` satisfies `WeightedCommonRatInvariantRigid w W`,
then `∃ c : L, c ≠ 0 ∧ B = C c * A`. -/
theorem exists_eq_C_mul_of_weightedCross_of_clearedRigid [DecidableEq σ]
    {w : σ → ℕ} {W : ι → σ → S} {U : ι → σ → PowerSeries S}
    (hU : ∀ l, HasWeightedLead w (W l) (U l))
    (hrigid : WeightedCommonRatInvariantRigid (L := L) w W)
    {A B : MvPolynomial σ L} (hA : A ≠ 0) (hB : B ≠ 0)
    (hcross : ∀ l m : ι, aeval (U l) A * aeval (U m) B = aeval (U m) A * aeval (U l) B) :
    ∃ c : L, c ≠ 0 ∧ B = C c * A := by
  -- Step 1: First leading-term extraction gives `weightedLead w B = C c * weightedLead w A`
  -- and forces `weightedOrder w B = weightedOrder w A`.
  have hleadCross : ∀ l m,
      aeval (W l) (weightedLead w A) * aeval (W m) (weightedLead w B) =
        aeval (W m) (weightedLead w A) * aeval (W l) (weightedLead w B) :=
    leading_cross_of_formal_cross hU hcross
  obtain ⟨c, hc⟩ := hrigid (weightedOrder w A) (weightedOrder w B)
    (weightedLead w A) (weightedLead w B)
    (weightedLead_ne_zero hA)
    (weightedLead_isWeightedHomogeneous w A)
    (weightedLead_isWeightedHomogeneous w B)
    hleadCross
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at hc
    exact weightedLead_ne_zero hB hc
  have hord : weightedOrder w B = weightedOrder w A :=
    eq_of_isWeightedHomogeneous_eq_C_mul
      (weightedLead_isWeightedHomogeneous w A)
      (weightedLead_isWeightedHomogeneous w B)
      (weightedLead_ne_zero hB) hc
  -- Step 2: Subtract `C c * A` from `B`; cross identities persist.
  refine ⟨c, hc0, ?_⟩
  by_contra hne
  have hsub : B - C c * A ≠ 0 := sub_ne_zero.mpr hne
  have hlt : weightedOrder w A < weightedOrder w (B - C c * A) :=
    weightedOrder_lt_of_sub_eq_zero_lead hord hc hsub
  have hcross' : ∀ l m : ι,
      aeval (U l) A * aeval (U m) (B - C c * A) =
        aeval (U m) A * aeval (U l) (B - C c * A) := fun l m ↦ by
    simp only [map_sub, map_mul, algHom_C]
    have hlm := hcross l m
    linear_combination hlm
  -- Step 3: Repeat leading-term extraction on `B - C c * A`, forcing equal weighted orders.
  have hleadCross' := leading_cross_of_formal_cross hU hcross'
  obtain ⟨c', hc'⟩ := hrigid (weightedOrder w A) (weightedOrder w (B - C c * A))
    (weightedLead w A) (weightedLead w (B - C c * A))
    (weightedLead_ne_zero hA)
    (weightedLead_isWeightedHomogeneous w A)
    (weightedLead_isWeightedHomogeneous w (B - C c * A))
    hleadCross'
  have hord' : weightedOrder w (B - C c * A) = weightedOrder w A :=
    eq_of_isWeightedHomogeneous_eq_C_mul
      (weightedLead_isWeightedHomogeneous w A)
      (weightedLead_isWeightedHomogeneous w (B - C c * A))
      (weightedLead_ne_zero hsub) hc'
  exact (ne_of_gt hlt) hord'

/-- **General weighted finite Taylor obstruction (Theorem 38.1, dominance + fraction-field
rigidity form)**: if every `W l` is dominant (`aeval (W l)` injective) and `W` has no nonconstant
common rational invariants in `FractionRing S`, then nonzero `A, B` satisfying the all-orders
formal cross identities obey `B = C c * A` for a nonzero scalar `c : L`. -/
theorem exists_eq_C_mul_of_weightedCross [DecidableEq σ] [IsDomain S]
    {w : σ → ℕ} {W : ι → σ → S} {U : ι → σ → PowerSeries S}
    (hU : ∀ l, HasWeightedLead w (W l) (U l))
    (hdom : ∀ l : ι, Function.Injective (aeval (W l) : MvPolynomial σ L →ₐ[L] S))
    (hrigid : CommonRatInvariantRigidFrac (L := L) W)
    {A B : MvPolynomial σ L} (hA : A ≠ 0) (hB : B ≠ 0)
    (hcross : ∀ l m : ι, aeval (U l) A * aeval (U m) B = aeval (U m) A * aeval (U l) B) :
    ∃ c : L, c ≠ 0 ∧ B = C c * A :=
  exists_eq_C_mul_of_weightedCross_of_clearedRigid hU
    (commonRatInvariantRigid_of_fracRigid hdom hrigid).toWeighted hA hB hcross

/-! ## Closing contradiction with coprimality and vanishing at `0` (§38.2) -/

/-- Proportional polynomials cannot be relatively prime when `A` is not a unit. -/
theorem false_of_eq_C_mul_of_isRelPrime {A B : MvPolynomial σ L} {c : L}
    (hrel : IsRelPrime A B) (hnu : ¬ IsUnit A) (heq : B = C c * A) : False :=
  hnu (hrel dvd_rfl ⟨C c, by rw [heq, mul_comm]⟩)

/-- A polynomial vanishing at `0` over a nontrivial ring is not a unit. -/
theorem not_isUnit_of_eval_zero [Nontrivial L] {A : MvPolynomial σ L}
    (h0 : MvPolynomial.eval (0 : σ → L) A = 0) : ¬ IsUnit A := by
  intro hu
  have h1 : IsUnit (MvPolynomial.eval (0 : σ → L) A) := hu.map (MvPolynomial.eval 0)
  rw [h0] at h1
  exact not_isUnit_zero h1

/-- Combined §38.1 + §38.2 contradiction: relatively prime nonzero `A, B` with `eval 0 A = 0`
cannot satisfy all formal cross identities along `U_l = ε^w W_l + O(ε^{w+1})` when `W` is
dominant and common-rational-invariant rigid. -/
theorem false_of_weightedCross_of_isRelPrime [DecidableEq σ] [Nontrivial L] [IsDomain S]
    {w : σ → ℕ} {W : ι → σ → S} {U : ι → σ → PowerSeries S}
    (hU : ∀ l, HasWeightedLead w (W l) (U l))
    (hdom : ∀ l : ι, Function.Injective (aeval (W l) : MvPolynomial σ L →ₐ[L] S))
    (hrigid : CommonRatInvariantRigidFrac (L := L) W)
    {A B : MvPolynomial σ L} (hA : A ≠ 0) (hB : B ≠ 0)
    (hrel : IsRelPrime A B) (hA0 : MvPolynomial.eval (0 : σ → L) A = 0)
    (hcross : ∀ l m : ι, aeval (U l) A * aeval (U m) B = aeval (U m) A * aeval (U l) B) :
    False := by
  obtain ⟨_, -, hBA⟩ := exists_eq_C_mul_of_weightedCross hU hdom hrigid hA hB hcross
  exact false_of_eq_C_mul_of_isRelPrime hrel (not_isUnit_of_eval_zero hA0) hBA

end Obstruction

end

end IntegrableSystems.CubeType.O2ResidualWeighted
