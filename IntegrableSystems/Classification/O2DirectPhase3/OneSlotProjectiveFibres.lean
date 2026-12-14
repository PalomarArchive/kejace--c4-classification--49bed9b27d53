/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotPrivateQuadratic

/-!
# Projective fibres of the irreducible output pencil

A nonconstant linear fractional ratio has two coprime fibres. Separability
forces constant private-coordinate preimages; irreducibility separates them.
These are parts of the reviewed zero/pole argument (dossier Lemma 10.3).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotProjectiveFibres

open Function Finset MvPolynomial O2Direct
open OneSlotPrivateRoots OneSlotSeparatedProducts

noncomputable section

variable {K : Type*} [Field K] {σ : Type*} [DecidableEq σ]

/-- A homogeneous output fibre; `(n,d)` represents the output point `[n:d]`. -/
def fibre (P : MvPolynomial σ K) (o : σ) (u : K × K) : MvPolynomial σ K :=
  C u.1 * pderiv o P + C u.2 * evalVarZero o P

/-- Two different output fibres have no common prime divisor. -/
theorem fibre_prime_coprime {P p : MvPolynomial σ K} (hirr : Irreducible P)
    {o : σ} (ho : P.degreeOf o ≤ 1) (hA : pderiv o P ≠ 0)
    {u v : K × K} (huv : u.1 * v.2 - v.1 * u.2 ≠ 0) (hp : Irreducible p)
    (hpu : p ∣ fibre P o u) : ¬ p ∣ fibre P o v := by
  intro hpv
  have hdet : IsUnit (C (u.1 * v.2 - v.1 * u.2) : MvPolynomial σ K) :=
    (isUnit_iff_ne_zero.mpr huv).map C
  have hpa : p ∣ pderiv o P := by
    have he : C (u.1 * v.2 - v.1 * u.2) * pderiv o P =
        C v.2 * fibre P o u - C u.2 * fibre P o v := by
      simp only [fibre, map_sub, map_mul]; ring
    have hd : p ∣ C (u.1 * v.2 - v.1 * u.2) * pderiv o P := by
      rw [he]; exact dvd_sub (dvd_mul_of_dvd_right hpu _) (dvd_mul_of_dvd_right hpv _)
    rcases hp.prime.dvd_mul.mp hd with hc | ha
    · exact (hp.not_isUnit (isUnit_of_dvd_unit hc hdet)).elim
    · exact ha
  have hpb : p ∣ evalVarZero o P := by
    have he : C (u.1 * v.2 - v.1 * u.2) * evalVarZero o P =
        C u.1 * fibre P o v - C v.1 * fibre P o u := by
      simp only [fibre, map_sub, map_mul]; ring
    have hd : p ∣ C (u.1 * v.2 - v.1 * u.2) * evalVarZero o P := by
      rw [he]; exact dvd_sub (dvd_mul_of_dvd_right hpv _) (dvd_mul_of_dvd_right hpu _)
    rcases hp.prime.dvd_mul.mp hd with hc | hb
    · exact (hp.not_isUnit (isUnit_of_dvd_unit hc hdet)).elim
    · exact hb
  exact pencil_no_common_prime hirr ho hA hp hpa hpb

/-- A supplied projective point is either finite or infinity. No quotient construction is needed. -/
def RootAt (R : MvPolynomial σ K) (t : σ) : Option K → Prop
  | none => pderiv t R = 0
  | some e => aeval (Function.update X t (C e)) R = 0

/-- The two private preimages for a nonconstant linear fractional ratio. -/
theorem private_fibre_pair [Fintype σ] [CharZero K] {P : MvPolynomial σ K}
    (hirr : Irreducible P) {o t : σ} (ho : P.degreeOf o ≤ 1) (hA : pderiv o P ≠ 0)
    {u v : K × K} (huv : u.1 * v.2 - v.1 * u.2 ≠ 0)
    (hU : fibre P o u ≠ 0) (hV : fibre P o v ≠ 0)
    (hdU : (fibre P o u).degreeOf t ≤ 1) (hdV : (fibre P o v).degreeOf t ≤ 1)
    {H : RatF σ K} (hH : H ≠ 0) (hHt : pderivFrac t H = 0)
    (hs : Separated (toRat (fibre P o u) / toRat (fibre P o v) * H)) :
    ∃ e f : Option K, RootAt (fibre P o u) t e ∧ RootAt (fibre P o v) t f := by
  have h1 := projective_root_of_private_divisor hU hV hU hH hHt hs dvd_rfl
    (fun p hp hpu ↦ fibre_prime_coprime hirr ho hA huv hp hpu) hdU
  have hHt' : pderivFrac t H⁻¹ = 0 := by simp [pderivFrac_inv, hHt]
  have hs' : Separated (toRat (fibre P o v) / toRat (fibre P o u) * H⁻¹) := by
    simpa only [mul_inv_rev, inv_div, mul_comm] using separated_inv hs
  have hvu : v.1 * u.2 - u.1 * v.2 ≠ 0 := by intro h; exact huv (by linear_combination -h)
  have h2 := projective_root_of_private_divisor hV hU hV (inv_ne_zero hH) hHt' hs' dvd_rfl
    (fun p hp hpv ↦ fibre_prime_coprime hirr ho hA hvu hp hpv) hdV
  have hex {R : MvPolynomial σ K}
      (h : pderiv t R = 0 ∨ ∃ e : K, aeval (Function.update X t (C e)) R = 0) :
      ∃ e : Option K, RootAt R t e := by
    rcases h with h | ⟨e, h⟩
    · exact ⟨none, h⟩
    · exact ⟨some e, h⟩
  obtain ⟨e, he⟩ := hex h1
  obtain ⟨f, hf⟩ := hex h2
  exact ⟨e, f, he, hf⟩

/-- Constant-coordinate evaluation fixes a polynomial omitting that coordinate. -/
theorem eval_update_of_free {Q : MvPolynomial σ K} {t : σ} (ht : t ∉ Q.vars) (e : K) :
    aeval (Function.update X t (C e)) Q = Q := by
  calc
    _ = aeval (X : σ → MvPolynomial σ K) Q := by
      apply aeval_congr_vars
      intro i hi
      have hit : i ≠ t := fun h ↦ ht (h ▸ hi)
      exact Function.update_of_ne hit (C e) X
    _ = Q := aeval_X_left_apply Q

/-- Evaluate an affine polynomial at a finite constant using its two coefficients. -/
theorem eval_update_affine {Q : MvPolynomial σ K} {t : σ} (hd : Q.degreeOf t ≤ 1) (e : K) :
    aeval (Function.update X t (C e)) Q = C e * pderiv t Q + evalVarZero t Q := by
  conv_lhs => rw [eq_pderiv_mul_X_add_of_deg_le_one hd]
  rw [map_add, map_mul, aeval_X, Function.update_self,
    eval_update_of_free (notMem_vars_pderiv_of_deg_le_one hd),
    eval_update_of_free (notMem_vars_evalVarZero t Q)]
  ring

/-- Full support makes every affine slope nonzero, without a characteristic assumption. -/
theorem slope_ne_zero {P : MvPolynomial σ K} {t : σ} (hd : P.degreeOf t ≤ 1)
    (ht : t ∈ P.vars) : pderiv t P ≠ 0 := by
  intro hz
  have he := eq_pderiv_mul_X_add_of_deg_le_one hd
  rw [hz, zero_mul, zero_add] at he
  exact notMem_vars_evalVarZero t P (he ▸ ht)

/-- An irreducible affine polynomial with another active coordinate cannot vanish
identically at a constant input value. -/
theorem eval_update_ne_zero {P : MvPolynomial σ K} (hirr : Irreducible P)
    {t o : σ} (ht : t ≠ o) (ho : o ∈ P.vars) (hd : P.degreeOf t ≤ 1)
    (htv : t ∈ P.vars) (e : K) : aeval (Function.update X t (C e)) P ≠ 0 := by
  intro hz
  rw [eval_update_affine hd] at hz
  have hA := slope_ne_zero hd htv
  have he : P = (X t - C e) * pderiv t P := by
    conv_lhs => rw [eq_pderiv_mul_X_add_of_deg_le_one hd]
    linear_combination hz
  have hprod : P ∣ (X t - C e) * pderiv t P := he ▸ dvd_rfl
  rcases hirr.prime.dvd_mul.mp hprod with hlin | hder
  · have hn : (X t - C e : MvPolynomial σ K) ≠ 0 := by
      intro hzero
      have h := congrArg (pderiv t) hzero
      simpa using h
    have hv := FaceLemmaAux.vars_subset_of_dvd hn hlin ho
    rcases mem_union.mp (vars_sub_subset _ hv) with hx | hc
    · have hot : o = t := by simpa using hx
      exact ht hot.symm
    · simpa using hc
  · exact FaceLemmaAux.not_dvd_pderiv_self hA hder

/-- Two distinct output points cannot have the same constant private input preimage. -/
theorem roots_distinct {P : MvPolynomial σ K} (hirr : Irreducible P)
    {t o : σ} (hto : P.degreeOf o ≤ 1) (htt : P.degreeOf t ≤ 1)
    (htv : t ∈ P.vars) (hov : o ∈ P.vars) (ht : t ≠ o)
    {u v : K × K} (huv : u.1 * v.2 - v.1 * u.2 ≠ 0)
    {e f : Option K} (he : RootAt (fibre P o u) t e) (hf : RootAt (fibre P o v) t f) : e ≠ f := by
  intro hef
  subst f
  have hdet : (C (u.1 * v.2 - v.1 * u.2) : MvPolynomial σ K) ≠ 0 := by
    intro hz
    exact huv (MvPolynomial.C_injective σ K (by simpa only [C_0] using hz))
  cases e with
  | none =>
    change pderiv t (fibre P o u) = 0 at he
    change pderiv t (fibre P o v) = 0 at hf
    simp only [fibre, map_add, pderiv_mul, pderiv_C, zero_mul, zero_add] at he hf
    have hA : pderiv t (pderiv o P) = 0 := by
      apply mul_left_cancel₀ hdet
      simp only [mul_zero, map_sub, map_mul]
      linear_combination C v.2 * he - C u.2 * hf
    have hB : pderiv t (evalVarZero o P) = 0 := by
      apply mul_left_cancel₀ hdet
      simp only [mul_zero, map_sub, map_mul]
      linear_combination C u.1 * hf - C v.1 * he
    have hz : pderiv t P = 0 := by
      conv_lhs => rw [eq_pderiv_mul_X_add_of_deg_le_one hto]
      simp [pderiv_mul, hA, hB, pderiv_X, ht, Ne.symm ht]
    exact slope_ne_zero htt htv hz
  | some e =>
    let E : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
      aeval (Function.update X t (C e))
    change E (fibre P o u) = 0 at he
    change E (fibre P o v) = 0 at hf
    have hEC (a : K) : E (C a) = C a := E.commutes a
    simp only [fibre, map_add, map_mul, hEC] at he hf
    have hA : E (pderiv o P) = 0 := by
      apply mul_left_cancel₀ hdet
      simp only [mul_zero, map_sub, map_mul]
      linear_combination C v.2 * he - C u.2 * hf
    have hB : E (evalVarZero o P) = 0 := by
      apply mul_left_cancel₀ hdet
      simp only [mul_zero, map_sub, map_mul]
      linear_combination C u.1 * hf - C v.1 * he
    have hz : E P = 0 := by
      rw [eq_pderiv_mul_X_add_of_deg_le_one hto, map_add, map_mul, hA, hB, zero_mul, zero_add]
    exact eval_update_ne_zero hirr ht hov htt htv e hz

/-- The private preimages supplied by a nonconstant linear fractional ratio are distinct. -/
theorem private_fibre_pair_distinct [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    {t : Fin 8} (ht : t ≠ 7) {u v : K × K} (huv : u.1 * v.2 - v.1 * u.2 ≠ 0)
    (hU : fibre P 7 u ≠ 0) (hV : fibre P 7 v ≠ 0)
    (hdU : (fibre P 7 u).degreeOf t ≤ 1) (hdV : (fibre P 7 v).degreeOf t ≤ 1)
    {H : RatF (Fin 8) K} (hH : H ≠ 0) (hHt : pderivFrac t H = 0)
    (hs : Separated (toRat (fibre P 7 u) / toRat (fibre P 7 v) * H)) :
    ∃ e f : Option K, e ≠ f ∧ RootAt (fibre P 7 u) t e ∧ RootAt (fibre P 7 v) t f := by
  obtain ⟨e, f, he, hf⟩ := private_fibre_pair hirr (hMA 7)
    (slope_ne_zero (hMA 7) (by rw [hvars]; exact mem_univ 7)) huv hU hV hdU hdV hH hHt hs
  exact ⟨e, f, roots_distinct hirr (hMA 7) (hMA t)
    (by rw [hvars]; exact mem_univ t) (by rw [hvars]; exact mem_univ 7) ht huv he hf, he, hf⟩

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotProjectiveFibres
