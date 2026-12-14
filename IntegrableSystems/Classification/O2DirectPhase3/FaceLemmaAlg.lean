/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2Direct.FourCubeRat
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# O2 Direct-Proof Phase 3 — `FaceLemmaAlg`: algebraic tools for the face lemma

Generic algebra used by the proof of the face lemma (`FaceLemma*.lean`, draft 1 of the round
`docs/research/rounds/o2-face-lemma-exact-20261129`):

* `quotDer`: a derivation that preserves an ideal descends to the quotient ring;
* `fracDer`: a derivation of a domain extends to its fraction field (quotient rule);
* `constSubring δ`: the common constants of a family of derivations of a field;
* `derivation_eval₂_consts`: the chain rule for evaluating a polynomial with constant coefficients;
* `jacobian_criterion` (Lemma 5 of draft 1): in characteristic zero, if the Jacobian of `g` with
  respect to derivations `δ` is nondegenerate on the slots `S`, no nonzero polynomial with constant
  coefficients in the slots `S` vanishes at `g`;
* divisibility tools for `MvPolynomial`: `vars_subset_of_dvd`, `not_dvd_pderiv_self`,
  `prime_rename_of_injective`, `dvd_of_rename_dvd_rename`.

Dependency discipline: ZERO import of `CubeTypeO2MainProof*`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob*`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceLemmaAux

open Function Finset MvPolynomial

noncomputable section

/-! ## §1. Derivations on quotients and fraction fields -/

section QuotDer

variable {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]

/-- A derivation of `R` preserving the ideal `I` descends to `R ⧸ I`. -/
def quotDer (D : Derivation K R R) (I : Ideal R) (hI : ∀ x ∈ I, D x ∈ I) :
    Derivation K (R ⧸ I) (R ⧸ I) where
  toFun x := Ideal.Quotient.mk I (D (Quotient.out x))
  map_add' x y := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have key : ∀ c : R, Ideal.Quotient.mk I (D (Quotient.out (Ideal.Quotient.mk I c))) =
        Ideal.Quotient.mk I (D c) := fun c ↦ by
      rw [Ideal.Quotient.eq, ← map_sub]
      exact hI _ (Ideal.Quotient.eq.mp (Ideal.Quotient.mk_out _))
    simp only [← map_add, key]
  map_smul' c x := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have key : ∀ c : R, Ideal.Quotient.mk I (D (Quotient.out (Ideal.Quotient.mk I c))) =
        Ideal.Quotient.mk I (D c) := fun c ↦ by
      rw [Ideal.Quotient.eq, ← map_sub]
      exact hI _ (Ideal.Quotient.eq.mp (Ideal.Quotient.mk_out _))
    have hs : c • Ideal.Quotient.mk I a = Ideal.Quotient.mk I (c • a) :=
      (map_smul (Ideal.Quotient.mkₐ K I) c a).symm
    change Ideal.Quotient.mk I (D (Quotient.out (c • Ideal.Quotient.mk I a))) =
      c • Ideal.Quotient.mk I (D (Quotient.out (Ideal.Quotient.mk I a)))
    rw [hs, key, key, D.map_smul]
    exact map_smul (Ideal.Quotient.mkₐ K I) c (D a)
  map_one_eq_zero' := by
    have key : ∀ c : R, Ideal.Quotient.mk I (D (Quotient.out (Ideal.Quotient.mk I c))) =
        Ideal.Quotient.mk I (D c) := fun c ↦ by
      rw [Ideal.Quotient.eq, ← map_sub]
      exact hI _ (Ideal.Quotient.eq.mp (Ideal.Quotient.mk_out _))
    change Ideal.Quotient.mk I (D (Quotient.out (1 : R ⧸ I))) = 0
    rw [← map_one (Ideal.Quotient.mk I), key, D.map_one_eq_zero, map_zero]
  leibniz' x y := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have key : ∀ c : R, Ideal.Quotient.mk I (D (Quotient.out (Ideal.Quotient.mk I c))) =
        Ideal.Quotient.mk I (D c) := fun c ↦ by
      rw [Ideal.Quotient.eq, ← map_sub]
      exact hI _ (Ideal.Quotient.eq.mp (Ideal.Quotient.mk_out _))
    change Ideal.Quotient.mk I (D (Quotient.out (Ideal.Quotient.mk I a * Ideal.Quotient.mk I b))) =
      Ideal.Quotient.mk I a • Ideal.Quotient.mk I (D (Quotient.out (Ideal.Quotient.mk I b))) +
      Ideal.Quotient.mk I b • Ideal.Quotient.mk I (D (Quotient.out (Ideal.Quotient.mk I a)))
    rw [← map_mul, key, key, key, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, map_add, map_mul, map_mul]

theorem quotDer_mk (D : Derivation K R R) (I : Ideal R) (hI : ∀ x ∈ I, D x ∈ I) (a : R) :
    quotDer D I hI (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I (D a) := by
  change Ideal.Quotient.mk I (D (Quotient.out (Ideal.Quotient.mk I a))) = _
  rw [Ideal.Quotient.eq, ← map_sub]
  exact hI _ (Ideal.Quotient.eq.mp (Ideal.Quotient.mk_out _))

/-- A derivation killing `h` (or sending it into `(h)`) preserves the principal ideal `(h)`. -/
theorem der_mem_span_of {D : Derivation K R R} {h : R} (hh : D h ∈ Ideal.span {h}) :
    ∀ x ∈ Ideal.span {h}, D x ∈ Ideal.span {h} := by
  intro x hx
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hh)
    (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self h))

end QuotDer

section FracDer

variable {K A : Type*} [CommRing K] [CommRing A] [IsDomain A] [Algebra K A]

local notation "Fr" => FractionRing A

local notation "ι" => algebraMap A (FractionRing A)

private theorem ι_ne_zero {a : A} (ha : a ≠ 0) : ι a ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective A Fr)).mpr ha

/-- The quotient-rule function of a derivation on the fraction field. -/
private def fracDerFun (D : Derivation K A A) (x : Fr) : Fr :=
  Localization.liftOn x
    (fun (p : A) (q : nonZeroDivisors A) ↦
      (ι (D p) * ι (q : A) - ι p * ι (D (q : A))) / (ι (q : A)) ^ 2)
    (by
      intro p₁ p₂ q₁ q₂ h
      rw [Localization.r_iff_exists] at h
      obtain ⟨c, hc⟩ := h
      have hc0 : (c : A) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp c.2
      have hq₁ : (q₁ : A) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp q₁.2
      have hq₂ : (q₂ : A) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp q₂.2
      have hmul : p₁ * (q₂ : A) = p₂ * (q₁ : A) :=
        mul_left_cancel₀ hc0 (by simpa [mul_assoc, mul_left_comm, mul_comm] using hc)
      have hd := congrArg D hmul
      simp only [Derivation.leibniz, smul_eq_mul] at hd
      have hq₁' : ι (q₁ : A) ≠ 0 := ι_ne_zero hq₁
      have hq₂' : ι (q₂ : A) ≠ 0 := ι_ne_zero hq₂
      rw [div_eq_div_iff (pow_ne_zero 2 hq₁') (pow_ne_zero 2 hq₂')]
      have hmul' : ι p₁ * ι (q₂ : A) = ι p₂ * ι (q₁ : A) := by
        simpa only [map_mul] using congrArg ι hmul
      have hd' : ι p₁ * ι (D (q₂ : A)) + ι (q₂ : A) * ι (D p₁) =
          ι p₂ * ι (D (q₁ : A)) + ι (q₁ : A) * ι (D p₂) := by
        simpa only [map_add, map_mul] using congrArg ι hd
      linear_combination
        ι (q₁ : A) * ι (q₂ : A) * hd' -
        (ι (q₁ : A) * ι (D (q₂ : A)) + ι (q₂ : A) * ι (D (q₁ : A))) * hmul')

private theorem fracDerFun_div (D : Derivation K A A) (p q : A) (hq : q ≠ 0) :
    fracDerFun D (ι p / ι q) = (ι (D p) * ι q - ι p * ι (D q)) / (ι q) ^ 2 := by
  let q' : nonZeroDivisors A := ⟨q, mem_nonZeroDivisors_iff_ne_zero.mpr hq⟩
  have hmk : ι p / ι q = (Localization.mk p q' : Fr) := by
    rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div]
  rw [hmk]
  unfold fracDerFun
  exact Localization.liftOn_mk _ _ _ _

private theorem fracDerFun_ι (D : Derivation K A A) (p : A) :
    fracDerFun D (ι p) = ι (D p) := by
  have h := fracDerFun_div D p 1 one_ne_zero
  simp only [map_one, div_one, mul_one, Derivation.map_one_eq_zero, map_zero, mul_zero, sub_zero,
    one_pow] at h
  exact h

private theorem exists_div (x : Fr) : ∃ p q : A, q ≠ 0 ∧ x = ι p / ι q := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  exact ⟨p, q, mem_nonZeroDivisors_iff_ne_zero.mp hq, rfl⟩

/-- **Extension of a derivation to the fraction field** (quotient rule). -/
def fracDer (D : Derivation K A A) : Derivation K Fr Fr where
  toFun := fracDerFun D
  map_add' x y := by
    obtain ⟨p₁, q₁, hq₁, rfl⟩ := exists_div x
    obtain ⟨p₂, q₂, hq₂, rfl⟩ := exists_div y
    have h1 := ι_ne_zero hq₁
    have h2 := ι_ne_zero hq₂
    have hsum : ι p₁ / ι q₁ + ι p₂ / ι q₂ = ι (p₁ * q₂ + p₂ * q₁) / ι (q₁ * q₂) := by
      simp only [map_add, map_mul]; field_simp
    rw [hsum, fracDerFun_div D _ _ (mul_ne_zero hq₁ hq₂), fracDerFun_div D _ _ hq₁,
      fracDerFun_div D _ _ hq₂]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
    field_simp
    ring
  map_smul' c x := by
    obtain ⟨p, q, hq, rfl⟩ := exists_div x
    have h1 := ι_ne_zero hq
    have hs : c • (ι p / ι q) = ι (c • p) / ι q := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply K A Fr,
        mul_div_assoc]
    simp only [RingHom.id_apply]
    rw [hs, fracDerFun_div D _ _ hq, fracDerFun_div D _ _ hq, D.map_smul]
    simp only [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply K A Fr]
    ring
  map_one_eq_zero' := by
    change fracDerFun D 1 = 0
    rw [← map_one (algebraMap A Fr), fracDerFun_ι, D.map_one_eq_zero, map_zero]
  leibniz' x y := by
    obtain ⟨p₁, q₁, hq₁, rfl⟩ := exists_div x
    obtain ⟨p₂, q₂, hq₂, rfl⟩ := exists_div y
    have h1 := ι_ne_zero hq₁
    have h2 := ι_ne_zero hq₂
    have hprod : ι p₁ / ι q₁ * (ι p₂ / ι q₂) = ι (p₁ * p₂) / ι (q₁ * q₂) := by
      simp only [map_mul]; field_simp
    change fracDerFun D (ι p₁ / ι q₁ * (ι p₂ / ι q₂)) =
      (ι p₁ / ι q₁) • fracDerFun D (ι p₂ / ι q₂) + (ι p₂ / ι q₂) • fracDerFun D (ι p₁ / ι q₁)
    rw [hprod, fracDerFun_div D _ _ (mul_ne_zero hq₁ hq₂), fracDerFun_div D _ _ hq₁,
      fracDerFun_div D _ _ hq₂]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
    field_simp
    ring

theorem fracDer_algebraMap (D : Derivation K A A) (a : A) :
    fracDer D (algebraMap A Fr a) = algebraMap A Fr (D a) :=
  fracDerFun_ι D a

end FracDer

/-! ## §2. Constants and the chain rule -/

section Consts

variable {K L : Type*} [CommRing K] [Field L] [Algebra K L] {ι : Type*}

/-- The common constants of a family of derivations of `L`. -/
def constSubring (δ : ι → Derivation K L L) : Subring L where
  carrier := {x | ∀ i, δ i x = 0}
  mul_mem' {a b} ha hb i := by
    rw [Derivation.leibniz, ha i, hb i, smul_zero, smul_zero, add_zero]
  one_mem' i := (δ i).map_one_eq_zero
  add_mem' {a b} ha hb i := by rw [map_add, ha i, hb i, add_zero]
  zero_mem' i := map_zero _
  neg_mem' {a} ha i := by rw [map_neg, ha i, neg_zero]

theorem algebraMap_mem_constSubring (δ : ι → Derivation K L L) (c : K) :
    algebraMap K L c ∈ constSubring δ := fun i ↦ (δ i).map_algebraMap c

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- **Chain rule** for a polynomial with constant coefficients. -/
theorem derivation_eval₂_consts (δ : ι → Derivation K L L) (i : ι) (g : σ → L)
    (Φ : MvPolynomial σ (constSubring δ)) :
    δ i (eval₂ (constSubring δ).subtype g Φ) =
      ∑ k : σ, eval₂ (constSubring δ).subtype g (pderiv k Φ) * δ i (g k) := by
  induction Φ using MvPolynomial.induction_on with
  | C a => simp [a.2 i]
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n ih =>
    have hp : ∀ k, pderiv k (p * X n) = pderiv k p * X n + p * (if n = k then 1 else 0) := by
      intro k; rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, Pi.single_apply]; ring
    simp_rw [hp, eval₂_add, eval₂_mul, eval₂_X, add_mul, Finset.sum_add_distrib]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih]
    have hs : ∑ k : σ, eval₂ (constSubring δ).subtype g p *
        eval₂ (constSubring δ).subtype g (if n = k then (1 : MvPolynomial σ _) else 0) *
          δ i (g k) = eval₂ (constSubring δ).subtype g p * δ i (g n) := by
      rw [Finset.sum_eq_single n (fun b _ hb ↦ by simp [Ne.symm hb]) (by simp)]
      simp
    rw [hs, Finset.mul_sum, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

end Consts

/-! ## §3. Polynomials whose partial derivatives all vanish; degree drop -/

section PDerivZero

variable {C : Type*} [CommRing C] [IsDomain C] [CharZero C] {σ : Type*} [DecidableEq σ]

/-- In characteristic zero over a domain, a polynomial all of whose partial derivatives vanish is
a constant. -/
theorem eq_C_of_pderiv_eq_zero {Φ : MvPolynomial σ C} (h : ∀ k, pderiv k Φ = 0) :
    Φ = MvPolynomial.C (Φ.coeff 0) := by
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  · obtain ⟨k, hk⟩ : ∃ k, m k ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hm (Finsupp.ext fun k ↦ by simp [hcon k])
    obtain ⟨n, hn⟩ : ∃ n, m k = n + 1 := ⟨m k - 1, by omega⟩
    have hm' : m = (m - Finsupp.single k 1) + Finsupp.single k 1 := by
      ext t
      by_cases htk : t = k
      · subst htk; simp [hn]
      · simp [Ne.symm htk]
    have hc := congrArg (fun q : MvPolynomial σ C ↦ q.coeff (m - Finsupp.single k 1)) (h k)
    rw [coeff_pderiv, ← hm',
      show (0 : MvPolynomial σ C).coeff (m - Finsupp.single k 1) = 0 by simp] at hc
    exact (mul_eq_zero.mp hc).resolve_right (Nat.cast_add_one_ne_zero _)

omit [IsDomain C] [CharZero C] in
theorem vars_pderiv_subset' (s : σ) (P : MvPolynomial σ C) : (pderiv s P).vars ⊆ P.vars := by
  classical
  intro v hv
  obtain ⟨m, hm, hmv⟩ := (mem_vars_iff_mem_support v).mp hv
  rw [mem_support_iff, coeff_pderiv] at hm
  have hnz : P.coeff (m + Finsupp.single s 1) ≠ 0 := left_ne_zero_of_mul hm
  have hv' : v ∈ (m + Finsupp.single s 1).support := by
    rw [Finsupp.mem_support_iff] at hmv ⊢
    simp only [Finsupp.add_apply]; omega
  exact (mem_vars_iff_mem_support v).mpr ⟨m + Finsupp.single s 1, mem_support_iff.mpr hnz, hv'⟩

omit [IsDomain C] [CharZero C] in
/-- `pderiv k` lowers the total degree. -/
theorem totalDegree_pderiv_lt {Φ : MvPolynomial σ C} {k : σ} (h : pderiv k Φ ≠ 0) :
    (pderiv k Φ).totalDegree < Φ.totalDegree := by
  classical
  have key : ∀ m ∈ (pderiv k Φ).support, (m.sum fun _ e ↦ e) + 1 ≤ Φ.totalDegree := by
    intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    have hnz : Φ.coeff (m + Finsupp.single k 1) ≠ 0 := left_ne_zero_of_mul hm
    have hle := le_totalDegree (mem_support_iff.mpr hnz)
    rwa [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
      at hle
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp h
  replace hm := mem_support_iff.mpr hm
  have hpos : 1 ≤ Φ.totalDegree := le_trans (Nat.le_add_left 1 _) (key m hm)
  have : (pderiv k Φ).totalDegree + 1 ≤ Φ.totalDegree := by
    rw [totalDegree]
    have := Finset.sup_le (f := fun m : σ →₀ ℕ ↦ m.sum fun _ e ↦ e)
      (s := (pderiv k Φ).support) (a := Φ.totalDegree - 1) fun m hm ↦ by
        have := key m hm; omega
    omega
  omega

end PDerivZero

/-! ## §4. The Jacobian criterion (Lemma 5 of draft 1) -/

section Jacobian

variable {K L : Type*} [CommRing K] [Field L] [CharZero L] [Algebra K L] {ι : Type*}
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- **Jacobian criterion.** Let `δ` be derivations of a field of characteristic zero and `g` a
point. If the Jacobian `(δᵢ gₖ)` restricted to the slots `S` has trivial left kernel, no nonzero
polynomial with coefficients constant for all `δᵢ` and variables in `S` vanishes at `g`. -/
theorem jacobian_criterion (δ : ι → Derivation K L L) (g : σ → L) (S : Finset σ)
    (hnd : ∀ v : σ → L, (∀ i, ∑ k ∈ S, v k * δ i (g k) = 0) → ∀ k ∈ S, v k = 0)
    (Φ : MvPolynomial σ (constSubring δ)) (hS : Φ.vars ⊆ S)
    (h0 : eval₂ (constSubring δ).subtype g Φ = 0) : Φ = 0 := by
  induction hn : Φ.totalDegree using Nat.strong_induction_on generalizing Φ with
  | _ n ih =>
    have hpd : ∀ k, pderiv k Φ = 0 := by
      intro k
      by_cases hkS : k ∈ S
      · by_contra hne
        have hvars : (pderiv k Φ).vars ⊆ S := (vars_pderiv_subset' k Φ).trans hS
        have heval : ∀ k' ∈ S, eval₂ (constSubring δ).subtype g (pderiv k' Φ) = 0 := by
          refine hnd (fun k' ↦ eval₂ (constSubring δ).subtype g (pderiv k' Φ)) fun i ↦ ?_
          have hc := derivation_eval₂_consts δ i g Φ
          rw [h0, map_zero] at hc
          rw [← Finset.sum_subset (Finset.subset_univ S) fun k' _ hk' ↦ by
            have : k' ∉ Φ.vars := fun h ↦ hk' (hS h)
            rw [pderiv_eq_zero_of_notMem_vars this, eval₂_zero, zero_mul]] at hc
          exact hc.symm
        exact hne (ih _ (hn ▸ totalDegree_pderiv_lt hne) _ hvars (heval k hkS) rfl)
      · exact pderiv_eq_zero_of_notMem_vars fun h ↦ hkS (hS h)
    have hC := eq_C_of_pderiv_eq_zero hpd
    rw [hC, eval₂_C] at h0
    have hc0 : Φ.coeff 0 = 0 := Subtype.ext h0
    rw [hC, hc0, map_zero]

end Jacobian

/-! ## §5. Divisibility tools for `MvPolynomial` -/

section Divisibility

variable {K : Type*} [Field K] {σ τ : Type*} [DecidableEq σ]

/-- The variables of a divisor of a nonzero polynomial are variables of that polynomial. -/
theorem vars_subset_of_dvd {h q : MvPolynomial σ K} (hq : q ≠ 0) (hd : h ∣ q) :
    h.vars ⊆ q.vars := by
  obtain ⟨r, rfl⟩ := hd
  have hh : h ≠ 0 := left_ne_zero_of_mul hq
  have hr : r ≠ 0 := right_ne_zero_of_mul hq
  intro v hv
  rw [mem_vars_iff_degreeOf_ne_zero] at hv ⊢
  rw [O2Direct.degreeOf_mul_eq_add hh hr v]
  omega

/-- `pderiv p` lowers the degree in `p`. -/
theorem degreeOf_pderiv_lt {f : MvPolynomial σ K} {p : σ} (h : pderiv p f ≠ 0) :
    (pderiv p f).degreeOf p < f.degreeOf p := by
  classical
  have key : ∀ m ∈ (pderiv p f).support, m p + 1 ≤ f.degreeOf p := by
    intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    have hnz : f.coeff (m + Finsupp.single p 1) ≠ 0 := left_ne_zero_of_mul hm
    have := MvPolynomial.le_degreeOf_of_mem_support p (mem_support_iff.mpr hnz)
    simpa using this
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp h
  replace hm := mem_support_iff.mpr hm
  have hpos : 1 ≤ f.degreeOf p := le_trans (Nat.le_add_left 1 _) (key m hm)
  have : (pderiv p f).degreeOf p ≤ f.degreeOf p - 1 :=
    MvPolynomial.degreeOf_le_iff.mpr fun m hm ↦ by have := key m hm; omega
  omega

/-- A polynomial does not divide its own nonzero partial derivative. -/
theorem not_dvd_pderiv_self {f : MvPolynomial σ K} {p : σ} (h : pderiv p f ≠ 0) :
    ¬ f ∣ pderiv p f := by
  intro hd
  obtain ⟨r, hr⟩ := hd
  have hf : f ≠ 0 := fun h0 ↦ h (by rw [h0, map_zero])
  have hr0 : r ≠ 0 := fun h0 ↦ h (by rw [hr, h0, mul_zero])
  have hdeg := O2Direct.degreeOf_mul_eq_add hf hr0 p
  rw [← hr] at hdeg
  have := degreeOf_pderiv_lt h
  omega

variable [DecidableEq τ]

/-- Renaming along an injective map preserves primality. -/
theorem prime_rename_of_injective {f : σ → τ} (hf : Injective f) {p : MvPolynomial σ K}
    (hp : Prime p) : Prime (rename f p) := by
  classical
  let e : σ ≃ Set.range f := Equiv.ofInjective f hf
  have hfe : rename f p = rename ((↑) : Set.range f → τ) (rename e p) := by
    rw [rename_rename]; rfl
  rw [hfe]
  refine (prime_rename_iff (σ := τ) (Set.range f)).mpr ?_
  exact (MulEquiv.prime_iff (renameEquiv K e).toMulEquiv).mpr hp

/-- Divisibility is reflected by renaming along an injective map. -/
theorem dvd_of_rename_dvd_rename {f : σ → τ} (hf : Injective f) {p q : MvPolynomial σ K}
    (h : rename f p ∣ rename f q) : p ∣ q := by
  have := map_dvd (killCompl (R := K) hf) h
  rwa [killCompl_rename_app, killCompl_rename_app] at this

end Divisibility

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceLemmaAux
