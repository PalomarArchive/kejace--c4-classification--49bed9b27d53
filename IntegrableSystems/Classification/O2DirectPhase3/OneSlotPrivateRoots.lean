/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotPrivateFactors

/-!
# Constant private-coordinate roots

The divisor part of reviewed dossier Lemma 10.3: a private prime forced to
have one-coordinate support gives a constant projective root of an affine fibre.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotPrivateRoots

open Function Finset MvPolynomial O2Direct
open OneSlotPrivateFactors

noncomputable section

variable {K : Type*} [Field K] {σ : Type*} [DecidableEq σ]

/-- A variable occurring in a nonzero polynomial occurs in an irreducible factor. -/
theorem exists_prime_with_var {R : MvPolynomial σ K} (hR : R ≠ 0) {t : σ}
    (ht : t ∈ R.vars) : ∃ p : MvPolynomial σ K, Irreducible p ∧ p ∣ R ∧ t ∈ p.vars := by
  classical
  induction R using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hR rfl).elim
  | unit u hu =>
    obtain ⟨c, _, rfl⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
    simpa using ht
  | mul a p ha hp ih =>
    rcases mem_union.mp (vars_mul p a ht) with ht | ht
    · exact ⟨p, hp, dvd_mul_right p a, ht⟩
    · obtain ⟨q, hq, hqa, hqt⟩ := ih ha ht
      exact ⟨q, hq, hqa.trans (dvd_mul_left a p), hqt⟩

/-- A primitive irreducible affine output pencil has no common prime coefficient factor. -/
theorem pencil_no_common_prime {P p : MvPolynomial σ K} (hirr : Irreducible P)
    {o : σ} (hdeg : P.degreeOf o ≤ 1) (hA : pderiv o P ≠ 0) (hp : Irreducible p)
    (hpa : p ∣ pderiv o P) : ¬ p ∣ evalVarZero o P := by
  intro hpb
  have hdiv : p ∣ P := by
    rw [eq_pderiv_mul_X_add_of_deg_le_one hdeg]
    exact dvd_add (dvd_mul_of_dvd_left hpa _) hpb
  have hass := hp.associated_of_dvd hirr hdiv
  exact FaceLemmaAux.not_dvd_pderiv_self hA (hass.dvd_iff_dvd_left.mp hpa)

/-- A nonconstant affine polynomial supported on one coordinate has scalar coefficients. -/
theorem one_coordinate_affine {p : MvPolynomial σ K} {t : σ}
    (hv : p.vars ⊆ {t}) (ht : t ∈ p.vars) (hd : p.degreeOf t ≤ 1) :
    ∃ a b : K, a ≠ 0 ∧ p = C a * X t + C b := by
  have hA : (pderiv t p).vars = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hit : i = t := mem_singleton.mp (hv (vars_pderiv_subset _ _ hi))
    subst i
    exact notMem_vars_pderiv_of_deg_le_one hd hi
  have hB : (evalVarZero t p).vars = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hit : i = t := mem_singleton.mp (hv (vars_evalVarZero_subset _ _ hi))
    subst i
    exact notMem_vars_evalVarZero t p hi
  have hAe : pderiv t p = C ((pderiv t p).coeff 0) := MvPolynomial.vars_eq_empty_iff_eq_C.mp hA
  have hBe : evalVarZero t p = C ((evalVarZero t p).coeff 0) := MvPolynomial.vars_eq_empty_iff_eq_C.mp hB
  refine ⟨(pderiv t p).coeff 0, (evalVarZero t p).coeff 0, ?_, ?_⟩
  · intro hz
    have he := eq_pderiv_mul_X_add_of_deg_le_one hd
    rw [hAe, hz, C_0, zero_mul, zero_add] at he
    exact notMem_vars_evalVarZero t p (he ▸ ht)
  · calc
      p = pderiv t p * X t + evalVarZero t p := eq_pderiv_mul_X_add_of_deg_le_one hd
      _ = _ := by rw [hAe, hBe]; simp

/-- A one-coordinate prime divisor of an affine fibre gives a finite scalar root. -/
theorem finite_root_of_private_prime {R p : MvPolynomial σ K} (hR : R ≠ 0) {t : σ}
    (hd : R.degreeOf t ≤ 1) (hpt : t ∈ p.vars) (hpv : p.vars ⊆ {t}) (hpR : p ∣ R) :
    ∃ e : K, aeval (Function.update X t (C e)) R = 0 := by
  obtain ⟨a, b, ha, he⟩ := one_coordinate_affine hpv hpt
    ((degreeOf_le_of_dvd hpR hR t).trans hd)
  refine ⟨-b / a, ?_⟩
  obtain ⟨s, rfl⟩ := hpR
  rw [map_mul, he]
  have hz : aeval (Function.update X t (C (-b / a))) (C a * X t + C b) = 0 := by
    simp only [map_add, map_mul, aeval_C, aeval_X, Function.update_self, MvPolynomial.algebraMap_eq]
    rw [← C_mul, ← C_add]
    have h : a * (-b / a) + b = 0 := by field_simp; ring
    rw [h, C_0]
  rw [hz, zero_mul]

/-- In degree at most one a private factor yields a constant finite root;
if the coordinate is absent the root is at infinity. -/
theorem projective_root_of_private_divisor [Fintype σ] [CharZero K]
    {F G R : MvPolynomial σ K} (hF : F ≠ 0) (hG : G ≠ 0) (hR : R ≠ 0)
    {H : RatF σ K} (hH : H ≠ 0) {t : σ} (hHt : pderivFrac t H = 0)
    (hs : OneSlotSeparatedProducts.Separated (toRat F / toRat G * H))
    (hRF : R ∣ F) (hcop : ∀ p : MvPolynomial σ K, Irreducible p → p ∣ R → ¬ p ∣ G)
    (hd : R.degreeOf t ≤ 1) :
    pderiv t R = 0 ∨ ∃ e : K, aeval (Function.update X t (C e)) R = 0 := by
  by_cases ht : t ∈ R.vars
  · obtain ⟨p, hp, hpR, hpt⟩ := exists_prime_with_var hR ht
    have hpv := private_prime_vars hF hG hH hHt hs hp hpt (hpR.trans hRF) (hcop p hp hpR)
    exact Or.inr (finite_root_of_private_prime hR hd hpt hpv hpR)
  · exact Or.inl (pderiv_eq_zero_of_notMem_vars ht)

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotPrivateRoots
