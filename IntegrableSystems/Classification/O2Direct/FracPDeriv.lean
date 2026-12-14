module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import IntegrableSystems.Classification.CubeTypeParityPencil

/-!
# Algebraic partial derivatives on rational function fields

Purely algebraic foundation shared by the direct proofs of `(T0)` (`ZeroFirstOrderType.lean`) and
`O2-PAR2` (`ParityRank2*.lean`) over an arbitrary field `K` of characteristic zero, with zero
analytic machinery (`log`, `exp`, ODEs).

* `pderivFrac u`: quotient-rule extension of `MvPolynomial.pderiv u` to
  `FractionRing (MvPolynomial σ K)`, satisfying additivity, Leibniz rule, quotient rule,
  commutativity `pderivFrac_comm`, and chain rule for `aeval`.
* `exists_vars_subset_of_pderivFrac_eq_zero`: over `CharZero K`, if `pderivFrac u f = 0` for all
  `u ∉ S`, then `f = algebraMap p / algebraMap q` with `p.vars ⊆ S`, `q.vars ⊆ S`, `q ≠ 0`
  (pure UFD proof using coprime representatives and degree drop).
* `exists_sep_mul_of_ratio`: if `f(x, y) / g(x, z)` is independent of `x`, then `f = a(x) * b(y)`.

Scope: pure algebraic infrastructure; no O2 classification statement is claimed here.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Direct

open Function Finset MvPolynomial
open IntegrableSystems.CubeType IntegrableSystems.CubeType.ParityPencil

noncomputable section

section FracPDeriv

variable {K : Type*} [Field K] {σ : Type*}

abbrev RatF (σ : Type*) (K : Type*) [Field K] := FractionRing (MvPolynomial σ K)

/-- Embedding of `MvPolynomial σ K` into its fraction field. -/
abbrev toRat {σ : Type*} (p : MvPolynomial σ K) : RatF σ K :=
  algebraMap (MvPolynomial σ K) (RatF σ K) p

theorem toRat_injective [DecidableEq σ] : Injective (toRat (K := K) (σ := σ)) :=
  IsFractionRing.injective (MvPolynomial σ K) (RatF σ K)

theorem toRat_zero [DecidableEq σ] : toRat (K := K) (σ := σ) 0 = 0 := map_zero _
theorem toRat_one [DecidableEq σ] : toRat (K := K) (σ := σ) 1 = 1 := map_one _
theorem toRat_add [DecidableEq σ] (p q : MvPolynomial σ K) : toRat (p + q) = toRat p + toRat q := map_add _ p q
theorem toRat_sub [DecidableEq σ] (p q : MvPolynomial σ K) : toRat (p - q) = toRat p - toRat q := map_sub _ p q
theorem toRat_mul [DecidableEq σ] (p q : MvPolynomial σ K) : toRat (p * q) = toRat p * toRat q := map_mul _ p q

variable [DecidableEq σ]

theorem toRat_eq_zero_iff {p : MvPolynomial σ K} : toRat p = 0 ↔ p = 0 :=
  ⟨fun h ↦ toRat_injective (by rw [h, toRat_zero]), fun h ↦ by rw [h, toRat_zero]⟩

theorem toRat_ne_zero_iff {p : MvPolynomial σ K} : toRat p ≠ 0 ↔ p ≠ 0 :=
  not_congr toRat_eq_zero_iff

/-- Quotient-rule partial derivative on `FractionRing (MvPolynomial σ K)`. -/
def pderivFrac (u : σ) (x : RatF σ K) : RatF σ K :=
  Localization.liftOn x
    (fun (p : MvPolynomial σ K) (q : nonZeroDivisors (MvPolynomial σ K)) ↦
      (toRat (pderiv u p) * toRat (q : MvPolynomial σ K) -
        toRat p * toRat (pderiv u (q : MvPolynomial σ K))) /
        (toRat (q : MvPolynomial σ K)) ^ 2)
    (by
      intro p₁ p₂ q₁ q₂ h
      rw [Localization.r_iff_exists] at h
      obtain ⟨c, hc⟩ := h
      have hc0 : (c : MvPolynomial σ K) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp c.2
      have hq₁ : (q₁ : MvPolynomial σ K) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp q₁.2
      have hq₂ : (q₂ : MvPolynomial σ K) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp q₂.2
      have hmul : p₁ * (q₂ : MvPolynomial σ K) = p₂ * (q₁ : MvPolynomial σ K) :=
        mul_left_cancel₀ hc0 (by simpa [mul_assoc, mul_left_comm, mul_comm] using hc)
      have hd := congrArg (pderiv u) hmul
      simp only [Derivation.leibniz, smul_eq_mul] at hd
      have hq₁' : toRat (q₁ : MvPolynomial σ K) ≠ 0 := toRat_ne_zero_iff.mpr hq₁
      have hq₂' : toRat (q₂ : MvPolynomial σ K) ≠ 0 := toRat_ne_zero_iff.mpr hq₂
      rw [div_eq_div_iff (pow_ne_zero 2 hq₁') (pow_ne_zero 2 hq₂')]
      have hmul' : toRat p₁ * toRat (q₂ : MvPolynomial σ K) =
          toRat p₂ * toRat (q₁ : MvPolynomial σ K) := by
        simpa only [toRat_mul] using congrArg toRat hmul
      have hd' : toRat p₁ * toRat (pderiv u (q₂ : MvPolynomial σ K)) +
          toRat (q₂ : MvPolynomial σ K) * toRat (pderiv u p₁) =
          toRat p₂ * toRat (pderiv u (q₁ : MvPolynomial σ K)) +
          toRat (q₁ : MvPolynomial σ K) * toRat (pderiv u p₂) := by
        simpa only [toRat_add, toRat_mul] using congrArg toRat hd
      linear_combination
        toRat (q₁ : MvPolynomial σ K) * toRat (q₂ : MvPolynomial σ K) * hd' -
        (toRat (q₁ : MvPolynomial σ K) * toRat (pderiv u (q₂ : MvPolynomial σ K)) +
          toRat (q₂ : MvPolynomial σ K) * toRat (pderiv u (q₁ : MvPolynomial σ K))) * hmul')

theorem pderivFrac_mk (u : σ) (p : MvPolynomial σ K)
    (q : nonZeroDivisors (MvPolynomial σ K)) :
    pderivFrac u (Localization.mk p q : RatF σ K) =
      (toRat (pderiv u p) * toRat (q : MvPolynomial σ K) -
        toRat p * toRat (pderiv u (q : MvPolynomial σ K))) /
        (toRat (q : MvPolynomial σ K)) ^ 2 := by
  unfold pderivFrac
  apply Localization.liftOn_mk

theorem pderivFrac_div_toRat (u : σ) (p q : MvPolynomial σ K) (hq : q ≠ 0) :
    pderivFrac u (toRat p / toRat q) =
      (toRat (pderiv u p) * toRat q - toRat p * toRat (pderiv u q)) / (toRat q) ^ 2 := by
  let q' : nonZeroDivisors (MvPolynomial σ K) := ⟨q, mem_nonZeroDivisors_iff_ne_zero.mpr hq⟩
  have hmk : toRat p / toRat q = (Localization.mk p q' : RatF σ K) := by
    rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div]
  rw [hmk, pderivFrac_mk]

theorem pderivFrac_toRat (u : σ) (p : MvPolynomial σ K) :
    pderivFrac u (toRat p) = toRat (pderiv u p) := by
  have h := pderivFrac_div_toRat u p 1 one_ne_zero
  simp only [toRat_one, div_one, mul_one, pderiv_one, toRat_zero, mul_zero, sub_zero, one_pow] at h
  exact h

theorem pderivFrac_zero (u : σ) : pderivFrac (K := K) u 0 = 0 := by
  rw [← toRat_zero, pderivFrac_toRat, map_zero, toRat_zero]

theorem pderivFrac_one (u : σ) : pderivFrac (K := K) u 1 = 0 := by
  rw [← toRat_one, pderivFrac_toRat, pderiv_one, toRat_zero]

theorem pderivFrac_C (u : σ) (c : K) :
    pderivFrac u (algebraMap K (RatF σ K) c) = 0 := by
  have h : algebraMap K (RatF σ K) c = toRat (C c) := rfl
  rw [h, pderivFrac_toRat, pderiv_C, toRat_zero]

theorem pderivFrac_X (u v : σ) :
    pderivFrac u (toRat (X v : MvPolynomial σ K)) = if v = u then 1 else 0 := by
  rw [pderivFrac_toRat, pderiv_X, Pi.single_apply]
  split_ifs <;> simp [toRat_one, toRat_zero]

theorem pderivFrac_add (u : σ) (f g : RatF σ K) :
    pderivFrac u (f + g) = pderivFrac u f + pderivFrac u g := by
  obtain ⟨p₁, q₁, hq₁, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ K) f
  obtain ⟨p₂, q₂, hq₂, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ K) g
  have hq₁0 : (q₁ : MvPolynomial σ K) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq₁
  have hq₂0 : (q₂ : MvPolynomial σ K) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq₂
  have hq₁' : toRat q₁ ≠ 0 := toRat_ne_zero_iff.mpr hq₁0
  have hq₂' : toRat q₂ ≠ 0 := toRat_ne_zero_iff.mpr hq₂0
  have hadd : toRat p₁ / toRat q₁ + toRat p₂ / toRat q₂ =
      toRat (p₁ * q₂ + p₂ * q₁) / toRat (q₁ * q₂) := by
    simp only [toRat_add, toRat_mul]
    field_simp
  rw [hadd, pderivFrac_div_toRat u _ _ (mul_ne_zero hq₁0 hq₂0),
    pderivFrac_div_toRat u _ _ hq₁0, pderivFrac_div_toRat u _ _ hq₂0]
  simp only [map_add, Derivation.leibniz, smul_eq_mul, toRat_mul]
  field_simp
  ring

theorem pderivFrac_neg (u : σ) (f : RatF σ K) :
    pderivFrac u (-f) = -pderivFrac u f := by
  have h := pderivFrac_add u f (-f)
  rw [add_neg_cancel, pderivFrac_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem pderivFrac_sub (u : σ) (f g : RatF σ K) :
    pderivFrac u (f - g) = pderivFrac u f - pderivFrac u g := by
  rw [sub_eq_add_neg, pderivFrac_add, pderivFrac_neg, sub_eq_add_neg]

theorem pderivFrac_mul (u : σ) (f g : RatF σ K) :
    pderivFrac u (f * g) = pderivFrac u f * g + f * pderivFrac u g := by
  obtain ⟨p₁, q₁, hq₁, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ K) f
  obtain ⟨p₂, q₂, hq₂, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ K) g
  have hq₁0 : (q₁ : MvPolynomial σ K) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq₁
  have hq₂0 : (q₂ : MvPolynomial σ K) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq₂
  have hq₁' : toRat q₁ ≠ 0 := toRat_ne_zero_iff.mpr hq₁0
  have hq₂' : toRat q₂ ≠ 0 := toRat_ne_zero_iff.mpr hq₂0
  have hmul : (toRat p₁ / toRat q₁) * (toRat p₂ / toRat q₂) =
      toRat (p₁ * p₂) / toRat (q₁ * q₂) := by
    simp only [toRat_mul]
    field_simp
  rw [hmul, pderivFrac_div_toRat u _ _ (mul_ne_zero hq₁0 hq₂0),
    pderivFrac_div_toRat u _ _ hq₁0, pderivFrac_div_toRat u _ _ hq₂0]
  simp only [Derivation.leibniz, smul_eq_mul, toRat_add, toRat_mul]
  field_simp
  ring

theorem pderivFrac_inv (u : σ) (f : RatF σ K) :
    pderivFrac u f⁻¹ = -pderivFrac u f / f ^ 2 := by
  by_cases hf : f = 0
  · simp [hf, pderivFrac_zero]
  · have h := pderivFrac_mul u f f⁻¹
    rw [mul_inv_cancel₀ hf, pderivFrac_one] at h
    have h1 : f * pderivFrac u f⁻¹ = -(pderivFrac u f * f⁻¹) :=
      eq_neg_of_add_eq_zero_right h.symm
    have h2 : pderivFrac u f⁻¹ = -(pderivFrac u f * f⁻¹) / f :=
      (eq_div_iff_mul_eq hf).mpr (by rw [mul_comm]; exact h1)
    rw [h2]; field_simp

theorem pderivFrac_div (u : σ) (f g : RatF σ K) :
    pderivFrac u (f / g) = (pderivFrac u f * g - f * pderivFrac u g) / g ^ 2 := by
  by_cases hg : g = 0
  · simp [hg, pderivFrac_zero]
  · rw [div_eq_mul_inv, pderivFrac_mul, pderivFrac_inv]
    field_simp
    ring

theorem pderivFrac_smul (u : σ) (c : K) (f : RatF σ K) :
    pderivFrac u (algebraMap K (RatF σ K) c * f) = algebraMap K (RatF σ K) c * pderivFrac u f := by
  rw [pderivFrac_mul, pderivFrac_C, zero_mul, zero_add]

theorem pderivFrac_sum (u : σ) {ι : Type*} (s : Finset ι) (f : ι → RatF σ K) :
    pderivFrac u (∑ i ∈ s, f i) = ∑ i ∈ s, pderivFrac u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pderivFrac_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, pderivFrac_add, ih]

/-- `pderivFrac u` packaged as a `K`-derivation on `RatF σ K`. -/
def pderivFracDer (u : σ) : Derivation K (RatF σ K) (RatF σ K) where
  toFun := pderivFrac u
  map_add' := pderivFrac_add u
  map_smul' c f := by
    simp only [RingHom.id_apply, Algebra.smul_def]
    exact pderivFrac_smul u c f
  map_one_eq_zero' := pderivFrac_one u
  leibniz' f g := by
    change pderivFrac u (f * g) = f • pderivFrac u g + g • pderivFrac u f
    simp only [smul_eq_mul]
    rw [pderivFrac_mul, add_comm, mul_comm (pderivFrac u f) g]

/-- Partial derivatives on `RatF σ K` commute. -/
theorem pderivFrac_comm (u v : σ) (f : RatF σ K) :
    pderivFrac u (pderivFrac v f) = pderivFrac v (pderivFrac u f) := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ K) f
  have hq0 : (q : MvPolynomial σ K) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq
  have hq' : toRat q ≠ 0 := toRat_ne_zero_iff.mpr hq0
  simp only [pderivFrac_div_toRat _ _ _ hq0, pderivFrac_div, pderivFrac_sub, pderivFrac_mul,
    pderivFrac_toRat, pow_two]
  rw [MvPolynomial.pderiv_comm u v p, MvPolynomial.pderiv_comm u v q]
  field_simp
  ring

/-- Chain rule for `aeval` of a polynomial into `RatF σ K`. -/
theorem pderivFrac_aeval {τ : Type*} [Fintype τ] [DecidableEq τ] (u : σ)
    (g : τ → RatF σ K) (P : MvPolynomial τ K) :
    pderivFrac u (aeval g P) = ∑ t : τ, aeval g (pderiv t P) * pderivFrac u (g t) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [pderivFrac_C]
  | add p q hp hq =>
    simp only [map_add, pderivFrac_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n ih =>
    simp only [map_mul, aeval_X, pderivFrac_mul, ih, Derivation.leibniz, smul_eq_mul, pderiv_X,
      Pi.single_apply, map_add, Finset.sum_mul, add_mul, Finset.sum_add_distrib]
    have hsingle : ∑ t : τ, aeval g p * (if n = t then (1 : RatF σ K) else 0) *
        pderivFrac u (g t) = aeval g p * pderivFrac u (g n) := by
      rw [Finset.sum_eq_single n]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro hn; exact absurd (Finset.mem_univ n) hn
    have hmul : ∑ t : τ, aeval g (pderiv t p) * pderivFrac u (g t) * g n =
        ∑ t : τ, g n * aeval g (pderiv t p) * pderivFrac u (g t) :=
      Finset.sum_congr rfl fun t _ ↦ by ring
    have hite : ∀ t : τ, aeval g (if n = t then (1 : MvPolynomial τ K) else 0) =
        if n = t then (1 : RatF σ K) else 0 := fun t ↦ by split_ifs <;> simp
    simp_rw [hite]
    rw [hsingle, ← hmul, add_comm]

/-- A polynomial not involving `u` is killed by `pderiv u`. -/
theorem pderivFrac_eq_zero_of_notMem_vars {u : σ} {p q : MvPolynomial σ K}
    (hq : q ≠ 0) (hp : u ∉ p.vars) (hqv : u ∉ q.vars) :
    pderivFrac u (toRat p / toRat q) = 0 := by
  rw [pderivFrac_div_toRat u p q hq, pderiv_eq_zero_of_notMem_vars hp,
    pderiv_eq_zero_of_notMem_vars hqv]
  simp [toRat_zero]

omit [DecidableEq σ] in
/-- In characteristic zero, if `p ∣ pderiv u p`, then `pderiv u p = 0`. -/
theorem pderiv_eq_zero_of_dvd [CharZero K] {u : σ} {p : MvPolynomial σ K}
    (hd : p ∣ pderiv u p) : pderiv u p = 0 := by
  classical
  by_contra hne
  obtain ⟨r, hr⟩ := hd
  have hp0 : p ≠ 0 := fun h ↦ hne (by rw [hr, h, zero_mul])
  have hr0 : r ≠ 0 := fun h ↦ hne (by rw [hr, h, mul_zero])
  have hlt : (pderiv u p).degreeOf u < p.degreeOf u := by
    rw [degreeOf_eq_sup, degreeOf_eq_sup]
    have hsupp : (pderiv u p).support.Nonempty := MvPolynomial.support_nonempty.mpr hne
    rw [Finset.sup_lt_iff (Nat.pos_of_ne_zero fun h0 ↦ ?_)]
    · intro d hd
      have hcoeff : (pderiv u p).coeff d ≠ 0 := mem_support_iff.mp hd
      rw [coeff_pderiv] at hcoeff
      have hc0 : p.coeff (d + Finsupp.single u 1) ≠ 0 := fun h ↦ hcoeff (by simp [h])
      have hmem : d + Finsupp.single u 1 ∈ p.support := mem_support_iff.mpr hc0
      have hle := Finset.le_sup (f := fun m : σ →₀ ℕ ↦ m u) hmem
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
      omega
    · have hdeg0 : p.degreeOf u = 0 := by rw [degreeOf_eq_sup]; exact h0
      have hnot : u ∉ p.vars := fun hu ↦ by
        obtain ⟨m, hm, hmu⟩ := (mem_vars_iff_mem_support u).mp hu
        have := Finset.le_sup (f := fun m : σ →₀ ℕ ↦ m u) hm
        rw [← degreeOf_eq_sup, hdeg0] at this
        have hpos : 0 < m u := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmu)
        omega
      exact hne (pderiv_eq_zero_of_notMem_vars hnot)
  have hle : p.degreeOf u ≤ (p * r).degreeOf u := by
    set d₁ := p.degreeOf u
    set d₂ := r.degreeOf u
    let pTop : MvPolynomial σ K := ∑ m ∈ p.support.filter (fun m ↦ m u = d₁), monomial m (p.coeff m)
    let rTop : MvPolynomial σ K := ∑ m ∈ r.support.filter (fun m ↦ m u = d₂), monomial m (r.coeff m)
    have hpTop : pTop ≠ 0 := by
      have hps : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp0
      obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup p.support hps (fun m : σ →₀ ℕ ↦ m u)
      have hm' : m ∈ p.support.filter (fun m ↦ m u = d₁) :=
        Finset.mem_filter.mpr ⟨hm, by rw [← degreeOf_eq_sup] at hmax; exact hmax.symm⟩
      intro h0
      have hc : pTop.coeff m = 0 := by simp [h0]
      rw [coeff_sum] at hc
      rw [Finset.sum_eq_single m] at hc
      · rw [coeff_monomial, ite_eq_left rfl] at hc
        exact (mem_support_iff.mp hm) hc
      · intro b _ hbm; rw [coeff_monomial, ite_eq_right hbm]
      · intro hnm; exact absurd hm' hnm
    have hrTop : rTop ≠ 0 := by
      have hrs : r.support.Nonempty := MvPolynomial.support_nonempty.mpr hr0
      obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup r.support hrs (fun m : σ →₀ ℕ ↦ m u)
      have hm' : m ∈ r.support.filter (fun m ↦ m u = d₂) :=
        Finset.mem_filter.mpr ⟨hm, by rw [← degreeOf_eq_sup] at hmax; exact hmax.symm⟩
      intro h0
      have hc : rTop.coeff m = 0 := by simp [h0]
      rw [coeff_sum] at hc
      rw [Finset.sum_eq_single m] at hc
      · rw [coeff_monomial, ite_eq_left rfl] at hc
        exact (mem_support_iff.mp hm) hc
      · intro b _ hbm; rw [coeff_monomial, ite_eq_right hbm]
      · intro hnm; exact absurd hm' hnm
    have hprod : pTop * rTop ≠ 0 := mul_ne_zero hpTop hrTop
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hprod
    have hmu : m u = d₁ + d₂ := by
      rw [mem_support_iff, coeff_mul] at hm
      obtain ⟨⟨a, b⟩, hab, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      have ha : a ∈ pTop.support := mem_support_iff.mpr (left_ne_zero_of_mul hnz)
      have hb : b ∈ rTop.support := mem_support_iff.mpr (right_ne_zero_of_mul hnz)
      have hau : a u = d₁ := by
        rw [mem_support_iff, coeff_sum] at ha
        obtain ⟨a', ha', ha'nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
        rw [coeff_monomial] at ha'nz
        split_ifs at ha'nz with heq
        · subst heq; exact (Finset.mem_filter.mp ha').2
        · exact absurd rfl ha'nz
      have hbu : b u = d₂ := by
        rw [mem_support_iff, coeff_sum] at hb
        obtain ⟨b', hb', hb'nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
        rw [coeff_monomial] at hb'nz
        split_ifs at hb'nz with heq
        · subst heq; exact (Finset.mem_filter.mp hb').2
        · exact absurd rfl hb'nz
      have := congrArg (fun f : σ →₀ ℕ ↦ f u) (Finset.mem_antidiagonal.mp hab)
      simpa [hau, hbu] using this.symm
    have hcoeff_eq : (p * r).coeff m = (pTop * rTop).coeff m := by
      rw [coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_
      have hab' : a u + b u = d₁ + d₂ := by
        have := congrArg (fun f : σ →₀ ℕ ↦ f u) (Finset.mem_antidiagonal.mp hab)
        simpa [hmu] using this
      have ha_le : a ∈ p.support → a u ≤ d₁ := fun ha ↦ by
        rw [show d₁ = p.degreeOf u from rfl, degreeOf_eq_sup]
        exact Finset.le_sup (f := fun m : σ →₀ ℕ ↦ m u) ha
      have hb_le : b ∈ r.support → b u ≤ d₂ := fun hb ↦ by
        rw [show d₂ = r.degreeOf u from rfl, degreeOf_eq_sup]
        exact Finset.le_sup (f := fun m : σ →₀ ℕ ↦ m u) hb
      have hcp : pTop.coeff a = if a u = d₁ then p.coeff a else 0 := by
        rw [coeff_sum]
        by_cases ha : a ∈ p.support ∧ a u = d₁
        · rw [ite_eq_left ha.2, Finset.sum_eq_single a]
          · simp
          · intro x _ hxa; simp [hxa]
          · intro hna; exact absurd (Finset.mem_filter.mpr ha) hna
        · have : ∀ x ∈ p.support.filter (fun m ↦ m u = d₁),
              (monomial x (p.coeff x)).coeff a = 0 := by
            intro x hx
            rw [coeff_monomial, ite_eq_right]
            rintro rfl
            exact ha (Finset.mem_filter.mp hx)
          rw [Finset.sum_eq_zero this]
          split_ifs with hau
          · by_contra hnz
            exact ha ⟨mem_support_iff.mpr (Ne.symm hnz), hau⟩
          · rfl
      have hcr : rTop.coeff b = if b u = d₂ then r.coeff b else 0 := by
        rw [coeff_sum]
        by_cases hb : b ∈ r.support ∧ b u = d₂
        · rw [ite_eq_left hb.2, Finset.sum_eq_single b]
          · simp
          · intro x _ hxb; simp [hxb]
          · intro hnb; exact absurd (Finset.mem_filter.mpr hb) hnb
        · have : ∀ x ∈ r.support.filter (fun m ↦ m u = d₂),
              (monomial x (r.coeff x)).coeff b = 0 := by
            intro x hx
            rw [coeff_monomial, ite_eq_right]
            rintro rfl
            exact hb (Finset.mem_filter.mp hx)
          rw [Finset.sum_eq_zero this]
          split_ifs with hbu
          · by_contra hnz
            exact hb ⟨mem_support_iff.mpr (Ne.symm hnz), hbu⟩
          · rfl
      rw [hcp, hcr]
      by_cases ha : a ∈ p.support
      · by_cases hb : b ∈ r.support
        · have hau : a u = d₁ := by have := ha_le ha; have := hb_le hb; omega
          have hbu : b u = d₂ := by have := ha_le ha; have := hb_le hb; omega
          simp [hau, hbu]
        · have hrb : r.coeff b = 0 := notMem_support_iff.mp hb
          simp [hrb]
      · have hpa : p.coeff a = 0 := notMem_support_iff.mp ha
        simp [hpa]
    have hm' : m ∈ (p * r).support := by
      rw [mem_support_iff, hcoeff_eq]
      exact mem_support_iff.mp hm
    have hsup := Finset.le_sup (f := fun m : σ →₀ ℕ ↦ m u) hm'
    rw [← degreeOf_eq_sup] at hsup
    omega
  rw [hr] at hlt
  omega

omit [DecidableEq σ] in
/-- Over a field of characteristic zero, `pderiv u p = 0 ↔ u ∉ p.vars`. -/
theorem notMem_vars_of_pderiv_eq_zero [CharZero K] {u : σ} {p : MvPolynomial σ K}
    (h : pderiv u p = 0) : u ∉ p.vars := by
  classical
  intro hu
  obtain ⟨m, hm, hmu⟩ := (mem_vars_iff_mem_support u).mp hu
  have h1 : (pderiv u p).coeff (m - Finsupp.single u 1) = 0 := by simp [h]
  rw [coeff_pderiv] at h1
  have hadd : m - Finsupp.single u 1 + Finsupp.single u 1 = m := by
    ext v
    by_cases hv : v = u
    · rw [hv]; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
      have hpos : 0 < m u := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmu)
      omega
    · simp [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hv]
  rw [hadd] at h1
  refine mem_support_iff.mp hm ((mul_eq_zero.mp h1).resolve_right ?_)
  rw [← Nat.cast_succ]
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)

omit [DecidableEq σ] in
/-- **Reduced representative of a rational function**: every `f ∈ RatF σ K` can be written
`toRat p / toRat q` with `q ≠ 0` and `IsRelPrime p q`. -/
theorem exists_relPrime_rep (f : RatF σ K) :
    ∃ p q : MvPolynomial σ K, q ≠ 0 ∧ IsRelPrime p q ∧ f = toRat p / toRat q := by
  classical
  let : NormalizationMonoid (MvPolynomial σ K) :=
    (UniqueFactorizationMonoid.strongNormalizationMonoid (α := MvPolynomial σ K)).toNormalizationMonoid
  let : NormalizedGCDMonoid (MvPolynomial σ K) :=
    UniqueFactorizationMonoid.toNormalizedGCDMonoid (MvPolynomial σ K)
  obtain ⟨p₀, q₀, hq₀, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ K) f
  have hq₀0 : (q₀ : MvPolynomial σ K) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq₀
  set d := GCDMonoid.gcd p₀ q₀ with hd_def
  have hd0 : d ≠ 0 := fun h ↦ hq₀0 (by
    have hdiv : d ∣ q₀ := GCDMonoid.gcd_dvd_right p₀ q₀
    rw [h, zero_dvd_iff] at hdiv
    exact hdiv)
  obtain ⟨p, hp⟩ := GCDMonoid.gcd_dvd_left p₀ q₀
  obtain ⟨q, hq⟩ := GCDMonoid.gcd_dvd_right p₀ q₀
  rw [← hd_def] at hp hq
  have hq0 : q ≠ 0 := fun h ↦ hq₀0 (by rw [hq, h, mul_zero])
  have hrel : IsRelPrime p q := by
    intro r hrp hrq
    have hdr : d * r ∣ d := GCDMonoid.dvd_gcd
      (by rw [hp]; exact mul_dvd_mul_left d hrp)
      (by rw [hq]; exact mul_dvd_mul_left d hrq)
    obtain ⟨s, hs⟩ := hdr
    have hrs : r * s = 1 := mul_left_cancel₀ hd0 (by rw [← mul_assoc, ← hs, mul_one])
    exact isUnit_iff_exists_inv.mpr ⟨s, hrs⟩
  refine ⟨p, q, hq0, hrel, ?_⟩
  rw [hp, hq, map_mul, map_mul]
  have hd' : toRat d ≠ 0 := toRat_ne_zero_iff.mpr hd0
  have hq' : toRat q ≠ 0 := toRat_ne_zero_iff.mpr hq0
  field_simp

/-- **Variable-elimination lemma**: in characteristic zero, if a rational function `f ∈ RatF σ K`
satisfies `pderivFrac u f = 0` for every `u ∉ S`, then `f = toRat p / toRat q` with
`p.vars ⊆ S`, `q.vars ⊆ S`, `q ≠ 0`, and `IsRelPrime p q`. -/
theorem exists_vars_subset_of_pderivFrac_eq_zero [CharZero K] {S : Finset σ} {f : RatF σ K}
    (hf : ∀ u, u ∉ S → pderivFrac u f = 0) :
    ∃ p q : MvPolynomial σ K, q ≠ 0 ∧ IsRelPrime p q ∧ p.vars ⊆ S ∧ q.vars ⊆ S ∧
      f = toRat p / toRat q := by
  obtain ⟨p, q, hq0, hrel, rfl⟩ := exists_relPrime_rep f
  refine ⟨p, q, hq0, hrel, ?_, ?_, rfl⟩
  · intro u hu
    by_contra huS
    have h0 := hf u huS
    rw [pderivFrac_div_toRat u p q hq0, div_eq_zero_iff] at h0
    have hnum : toRat (pderiv u p) * toRat q - toRat p * toRat (pderiv u q) = 0 :=
      h0.resolve_right (pow_ne_zero 2 (toRat_ne_zero_iff.mpr hq0))
    have hpol : pderiv u p * q = p * pderiv u q := toRat_injective (by
      simpa only [toRat_mul] using sub_eq_zero.mp hnum)
    have hp_dvd : p ∣ pderiv u p := hrel.dvd_of_dvd_mul_right ⟨pderiv u q, hpol⟩
    exact notMem_vars_of_pderiv_eq_zero (pderiv_eq_zero_of_dvd hp_dvd) hu
  · intro u hu
    by_contra huS
    have h0 := hf u huS
    rw [pderivFrac_div_toRat u p q hq0, div_eq_zero_iff] at h0
    have hnum : toRat (pderiv u p) * toRat q - toRat p * toRat (pderiv u q) = 0 :=
      h0.resolve_right (pow_ne_zero 2 (toRat_ne_zero_iff.mpr hq0))
    have hpol : pderiv u p * q = p * pderiv u q := toRat_injective (by
      simpa only [toRat_mul] using sub_eq_zero.mp hnum)
    have hq_dvd : q ∣ pderiv u q :=
      hrel.symm.dvd_of_dvd_mul_left ⟨pderiv u p, by linear_combination -hpol⟩
    exact notMem_vars_of_pderiv_eq_zero (pderiv_eq_zero_of_dvd hq_dvd) hu

/-- **Separation of a 2-variable ratio**: in characteristic zero, if `f, g ∈ RatF σ K` are nonzero
with `f` depending only on `{x, y}`, `g` depending only on `{x, z}`, and `f / g` independent of `x`
(`pderivFrac x (f / g) = 0`), where `x, y, z` are distinct, then `f = a * b` where `a` depends only
on `{x}` and `b` depends only on `{y}` (both nonzero). -/
theorem exists_sep_mul_of_ratio [CharZero K] [Fintype σ] {x y z : σ} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) {f g : RatF σ K} (hf0 : f ≠ 0) (hg0 : g ≠ 0)
    (hfx : ∀ u, u ≠ x → u ≠ y → pderivFrac u f = 0)
    (hgz : ∀ u, u ≠ x → u ≠ z → pderivFrac u g = 0)
    (hrat : pderivFrac x (f / g) = 0) :
    ∃ a b : RatF σ K, a ≠ 0 ∧ b ≠ 0 ∧
      (∀ u, u ≠ x → pderivFrac u a = 0) ∧ (∀ u, u ≠ y → pderivFrac u b = 0) ∧ f = a * b := by
  have _ : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hfg : ∀ u, u ∉ ({y, z} : Finset σ) → pderivFrac u (f / g) = 0 := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    by_cases hux : u = x
    · subst hux; exact hrat
    · rw [pderivFrac_div, hfx u hux hu.1, hgz u hux hu.2]; simp
  obtain ⟨rn, rd, hrd0, -, hrnv, hrdv, hfg_eq⟩ := exists_vars_subset_of_pderivFrac_eq_zero hfg
  have hgv : ∀ u, u ∉ ({x, z} : Finset σ) → pderivFrac u g = 0 := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    exact hgz u hu.1 hu.2
  obtain ⟨gn, gd, hgd0, -, hgnv, hgdv, hg_eq⟩ := exists_vars_subset_of_pderivFrac_eq_zero hgv
  have hrn0 : rn ≠ 0 := by
    intro h0; rw [h0, toRat_zero, zero_div] at hfg_eq
    exact div_ne_zero hf0 hg0 hfg_eq
  have hgn0 : gn ≠ 0 := by
    intro h0; rw [h0, toRat_zero, zero_div] at hg_eq
    exact hg0 hg_eq
  let P0 : MvPolynomial σ K := rn * rd * gn * gd
  have hP0 : P0 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hrn0 hrd0) hgn0) hgd0
  obtain ⟨pt, hpt⟩ : ∃ pt : σ → K, eval pt P0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hP0 (MvPolynomial.funext h)
  let c : K := pt z
  let sub : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
    MvPolynomial.aeval (fun v ↦ if v = z then C c else X v)
  have hsub_eval : ∀ Q : MvPolynomial σ K, eval pt (sub Q) = eval pt Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp [sub]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p v ih =>
      simp only [map_mul, sub, aeval_X, eval_X, ih]
      split_ifs with hv
      · subst hv; simp [c]
      · simp
  have hsub_ne : ∀ Q : MvPolynomial σ K, eval pt Q ≠ 0 → sub Q ≠ 0 := fun Q hQ h0 ↦
    hQ (by rw [← hsub_eval Q, h0, map_zero])
  simp only [P0, map_mul] at hpt
  have hsub_rn : sub rn ≠ 0 := hsub_ne rn (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hpt)))
  have hsub_rd : sub rd ≠ 0 := hsub_ne rd (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hpt)))
  have hsub_gn : sub gn ≠ 0 := hsub_ne gn (right_ne_zero_of_mul (left_ne_zero_of_mul hpt))
  have hsub_gd : sub gd ≠ 0 := hsub_ne gd (right_ne_zero_of_mul hpt)
  have hfv : ∀ u, u ∉ ({x, y} : Finset σ) → pderivFrac u f = 0 := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    exact hfx u hu.1 hu.2
  obtain ⟨fn, fd, hfd0, -, hfnv, hfdv, hf_eq⟩ := exists_vars_subset_of_pderivFrac_eq_zero hfv
  have hpoly : fn * gd * rd = fd * gn * rn := by
    apply toRat_injective
    have h1 : f = (f / g) * g := by field_simp
    rw [hfg_eq, hg_eq, hf_eq] at h1
    have hfd' : toRat fd ≠ 0 := toRat_ne_zero_iff.mpr hfd0
    have hgd' : toRat gd ≠ 0 := toRat_ne_zero_iff.mpr hgd0
    have hrd' : toRat rd ≠ 0 := toRat_ne_zero_iff.mpr hrd0
    simp only [toRat_mul]
    have h2 : toRat fn * (toRat rd * toRat gd) = toRat fd * (toRat rn * toRat gn) := by
      have := h1; field_simp at this; linear_combination this
    linear_combination h2
  have hsub_id : ∀ Q : MvPolynomial σ K, z ∉ Q.vars → sub Q = Q := by
    intro Q hQ
    have hsupp : Q ∈ supported K {v | v ≠ z} := mem_supported.mpr fun v hv ↦ by
      intro h; subst h; exact hQ (by exact_mod_cast hv)
    rw [supported_eq_adjoin_X] at hsupp
    refine Algebra.adjoin_induction (p := fun Q _ ↦ sub Q = Q) ?_ ?_ ?_ ?_ hsupp
    · rintro _ ⟨v, hv, rfl⟩
      have hvz : v ≠ z := hv
      simp [sub, hvz]
    · intro r; simp [sub, MvPolynomial.algebraMap_eq]
    · intro p q _ _ hp hq; simp [map_add, hp, hq]
    · intro p q _ _ hp hq; simp [map_mul, hp, hq]
  have hz_fn : z ∉ fn.vars := fun h ↦ by
    have := hfnv h; simp [hxz.symm, hyz.symm] at this
  have hz_fd : z ∉ fd.vars := fun h ↦ by
    have := hfdv h; simp [hxz.symm, hyz.symm] at this
  have hsub_poly : fn * sub gd * sub rd = fd * sub gn * sub rn := by
    have h := congrArg sub hpoly
    simp only [map_mul, hsub_id fn hz_fn, hsub_id fd hz_fd] at h
    exact h
  have hsub_vars : ∀ (Q : MvPolynomial σ K) (U : Finset σ), Q.vars ⊆ U →
      (sub Q).vars ⊆ U.erase z := by
    intro Q U hQU
    have hQ : Q ∈ supported K (↑U : Set σ) := mem_supported.mpr (by exact_mod_cast hQU)
    rw [supported_eq_adjoin_X] at hQ
    have hmem : sub Q ∈ supported K (↑(U.erase z) : Set σ) := by
      refine Algebra.adjoin_induction (p := fun Q _ ↦ sub Q ∈ supported K (↑(U.erase z) : Set σ))
        ?_ ?_ ?_ ?_ hQ
      · rintro _ ⟨v, hv, rfl⟩
        simp only [sub, aeval_X]
        split_ifs with hvz
        · exact Subalgebra.algebraMap_mem _ c
        · rw [supported_eq_adjoin_X]
          exact Algebra.subset_adjoin ⟨v, by exact_mod_cast Finset.mem_erase.mpr ⟨hvz, by exact_mod_cast hv⟩, rfl⟩
      · intro r; simp only [sub, MvPolynomial.algebraMap_eq, aeval_C]
        exact Subalgebra.algebraMap_mem _ r
      · intro p q _ _ hp hq; rw [map_add]; exact Subalgebra.add_mem _ hp hq
      · intro p q _ _ hp hq; rw [map_mul]; exact Subalgebra.mul_mem _ hp hq
    exact_mod_cast mem_supported.mp hmem
  refine ⟨toRat (sub gn) / toRat (sub gd), toRat (sub rn) / toRat (sub rd),
    div_ne_zero (toRat_ne_zero_iff.mpr hsub_gn) (toRat_ne_zero_iff.mpr hsub_gd),
    div_ne_zero (toRat_ne_zero_iff.mpr hsub_rn) (toRat_ne_zero_iff.mpr hsub_rd), ?_, ?_, ?_⟩
  · intro u hu
    apply pderivFrac_eq_zero_of_notMem_vars hsub_gd
    · intro h; have := hsub_vars gn {x, z} hgnv h; simp [hu] at this
    · intro h; have := hsub_vars gd {x, z} hgdv h; simp [hu] at this
  · intro u hu
    apply pderivFrac_eq_zero_of_notMem_vars hsub_rd
    · intro h; have := hsub_vars rn {y, z} hrnv h; simp [hu] at this
    · intro h; have := hsub_vars rd {y, z} hrdv h; simp [hu] at this
  · rw [hf_eq]
    have h1 : toRat fn * toRat (sub gd) * toRat (sub rd) =
        toRat fd * toRat (sub gn) * toRat (sub rn) := by
      simpa only [toRat_mul] using congrArg toRat hsub_poly
    have hfd' : toRat fd ≠ 0 := toRat_ne_zero_iff.mpr hfd0
    have hgd' : toRat (sub gd) ≠ 0 := toRat_ne_zero_iff.mpr hsub_gd
    have hrd' : toRat (sub rd) ≠ 0 := toRat_ne_zero_iff.mpr hsub_rd
    field_simp
    linear_combination h1

end FracPDeriv

end

end IntegrableSystems.CubeType.O2Direct
