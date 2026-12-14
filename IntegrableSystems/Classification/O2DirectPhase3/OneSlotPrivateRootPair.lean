/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotProjectiveFibres
public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotQuadraticRootFactors

/-!
# Private preimages of projectively factored ratios

The linear and disjoint-quadratic cases of reviewed Lemma 10.3. All
nonvanishing and affine-degree conditions are derived from the actual pencil.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotPrivateRootPair

open Function Finset MvPolynomial O2Direct
open OneSlotPrivateRoots OneSlotProjectiveFibres OneSlotQuadraticRootFactors OneSlotSeparatedProducts

noncomputable section

variable {K : Type*} [Field K] {σ : Type*} [DecidableEq σ]

/-- The canonical projective linear factor is the corresponding homogeneous output fibre. -/
theorem linear_eq_fibre (P : MvPolynomial σ K) (o : σ) (u : Option K) :
    OneSlotQuadraticRootFactors.linear (pderiv o P) (evalVarZero o P) u = fibre P o (point u) := by
  cases u <;> simp [OneSlotQuadraticRootFactors.linear, fibre, point, add_comm]

/-- Every output fibre is nonzero when the irreducible affine pencil has another active coordinate. -/
theorem linear_ne_zero {P : MvPolynomial σ K} (hirr : Irreducible P)
    {o t : σ} (ho : P.degreeOf o ≤ 1) (hov : o ∈ P.vars) (htv : t ∈ P.vars) (hto : t ≠ o)
    (u : Option K) : OneSlotQuadraticRootFactors.linear (pderiv o P) (evalVarZero o P) u ≠ 0 := by
  cases u with
  | none => exact slope_ne_zero ho hov
  | some a =>
    have h := eval_update_ne_zero hirr hto.symm htv ho hov a
    simpa only [OneSlotProjectiveFibres.eval_update_affine ho, OneSlotQuadraticRootFactors.linear, add_comm] using h

/-- Setting a coordinate to zero does not increase any other coordinate degree. -/
theorem evalVarZero_degree_le (o t : σ) (P : MvPolynomial σ K) :
    (evalVarZero o P).degreeOf t ≤ P.degreeOf t := by
  apply MvPolynomial.degreeOf_le_iff.mpr
  intro m hm
  rw [MvPolynomial.mem_support_iff, coeff_evalVarZero] at hm
  split_ifs at hm with h0
  · exact MvPolynomial.le_degreeOf_of_mem_support t (MvPolynomial.mem_support_iff.mpr hm)
  · exact absurd rfl hm

/-- An affine private coordinate remains affine in every output fibre. -/
theorem linear_degree_le {P : MvPolynomial σ K} {o t : σ} (ht : P.degreeOf t ≤ 1) (u : Option K) :
    (OneSlotQuadraticRootFactors.linear (pderiv o P) (evalVarZero o P) u).degreeOf t ≤ 1 := by
  cases u with
  | none => exact (degreeOf_pderiv_le_self o t P).trans ht
  | some a =>
    apply (degreeOf_add_le _ _ _).trans
    apply max_le
    · exact (evalVarZero_degree_le o t P).trans ht
    · exact (degreeOf_C_mul_le _ _ _).trans ((degreeOf_pderiv_le_self o t P).trans ht)

/-- A prime in one canonical output fibre cannot divide a distinct one. -/
theorem linear_prime_coprime {P p : MvPolynomial σ K} (hirr : Irreducible P)
    {o : σ} (ho : P.degreeOf o ≤ 1) (hov : o ∈ P.vars) {u v : Option K} (huv : u ≠ v)
    (hp : Irreducible p) (hpu : p ∣ OneSlotQuadraticRootFactors.linear (pderiv o P) (evalVarZero o P) u) :
    ¬ p ∣ OneSlotQuadraticRootFactors.linear (pderiv o P) (evalVarZero o P) v := by
  simp only [linear_eq_fibre] at hpu ⊢
  exact fibre_prime_coprime hirr ho (slope_ne_zero ho hov) (point_det_ne huv) hp hpu

/-- Constant private input preimages of distinct canonical output points are distinct. -/
theorem linear_roots_distinct {P : MvPolynomial σ K} (hirr : Irreducible P)
    {o t : σ} (ho : P.degreeOf o ≤ 1) (ht : P.degreeOf t ≤ 1)
    (hov : o ∈ P.vars) (htv : t ∈ P.vars) (hto : t ≠ o)
    {u v : Option K} (huv : u ≠ v) {e f : Option K}
    (he : RootAt (OneSlotQuadraticRootFactors.linear (pderiv o P) (evalVarZero o P) u) t e)
    (hf : RootAt (OneSlotQuadraticRootFactors.linear (pderiv o P) (evalVarZero o P) v) t f) : e ≠ f := by
  rw [linear_eq_fibre] at he hf
  exact roots_distinct hirr ho ht htv hov hto (point_det_ne huv) he hf

/-- A private linear-fractional ratio has two distinct constant projective input preimages. -/
theorem linear_ratio_roots [Fintype σ] [CharZero K] {P : MvPolynomial σ K}
    (hirr : Irreducible P) {o t : σ} (ho : P.degreeOf o ≤ 1) (ht : P.degreeOf t ≤ 1)
    (hov : o ∈ P.vars) (htv : t ∈ P.vars) (hto : t ≠ o)
    {u v : Option K} (huv : u ≠ v) {H : RatF σ K} (hH : H ≠ 0) (hHt : pderivFrac t H = 0)
    (hs : Separated (toRat (OneSlotQuadraticRootFactors.linear (pderiv o P) (evalVarZero o P) u) /
      toRat (OneSlotQuadraticRootFactors.linear (pderiv o P) (evalVarZero o P) v) * H)) :
    ∃ e f : Option K, e ≠ f ∧ RootAt (OneSlotQuadraticRootFactors.linear (pderiv o P) (evalVarZero o P) u) t e ∧
      RootAt (OneSlotQuadraticRootFactors.linear (pderiv o P) (evalVarZero o P) v) t f := by
  have hn := linear_ne_zero hirr ho hov htv hto
  have hd := linear_degree_le (o := o) ht
  simp only [linear_eq_fibre] at hs hn hd ⊢
  obtain ⟨e, f, he, hf⟩ := private_fibre_pair hirr ho (slope_ne_zero ho hov)
    (point_det_ne huv) (hn u) (hn v) (hd u) (hd v) hH hHt hs
  exact ⟨e, f, roots_distinct hirr ho ht htv hov hto (point_det_ne huv) he hf, he, hf⟩

/-- Private preimages for two disjoint pairs of output roots. Repeated roots are allowed within a pair. -/
theorem disjoint_quadratic_roots [Fintype σ] [CharZero K] {P : MvPolynomial σ K}
    (hirr : Irreducible P) {o t : σ} (ho : P.degreeOf o ≤ 1) (ht : P.degreeOf t ≤ 1)
    (hov : o ∈ P.vars) (htv : t ∈ P.vars) (hto : t ≠ o)
    {u v s r : Option K} (hus : u ≠ s) (hur : u ≠ r) (hvs : v ≠ s) (hvr : v ≠ r)
    {H : RatF σ K} (hH : H ≠ 0) (hHt : pderivFrac t H = 0)
    (hs : Separated (toRat (OneSlotQuadraticRootFactors.linear (pderiv o P) (evalVarZero o P) u *
        OneSlotQuadraticRootFactors.linear (pderiv o P) (evalVarZero o P) v) /
      toRat (OneSlotQuadraticRootFactors.linear (pderiv o P) (evalVarZero o P) s *
        OneSlotQuadraticRootFactors.linear (pderiv o P) (evalVarZero o P) r) * H)) :
    ∃ e f : Option K, e ≠ f ∧ RootAt (OneSlotQuadraticRootFactors.linear (pderiv o P) (evalVarZero o P) u) t e ∧
      RootAt (OneSlotQuadraticRootFactors.linear (pderiv o P) (evalVarZero o P) s) t f := by
  let L := OneSlotQuadraticRootFactors.linear (pderiv o P) (evalVarZero o P)
  have hn := linear_ne_zero hirr ho hov htv hto
  have hp1 : ∀ p : MvPolynomial σ K, Irreducible p → p ∣ L u → ¬ p ∣ L s * L r := by
    intro p hp hpu hpd
    rcases hp.prime.dvd_mul.mp hpd with hps | hpr
    · exact linear_prime_coprime hirr ho hov hus hp hpu hps
    · exact linear_prime_coprime hirr ho hov hur hp hpu hpr
  have hp2 : ∀ p : MvPolynomial σ K, Irreducible p → p ∣ L s → ¬ p ∣ L u * L v := by
    intro p hp hps hpd
    rcases hp.prime.dvd_mul.mp hpd with hpu | hpv
    · exact linear_prime_coprime hirr ho hov hus.symm hp hps hpu
    · exact linear_prime_coprime hirr ho hov hvs.symm hp hps hpv
  have h1 := projective_root_of_private_divisor (mul_ne_zero (hn u) (hn v))
    (mul_ne_zero (hn s) (hn r)) (hn u) hH hHt hs (dvd_mul_right _ _) hp1 (linear_degree_le ht u)
  have hs' : Separated (toRat (L s * L r) / toRat (L u * L v) * H⁻¹) := by
    simpa only [mul_inv_rev, inv_div, mul_comm] using separated_inv hs
  have hHt' : pderivFrac t H⁻¹ = 0 := by simp [pderivFrac_inv, hHt]
  have h2 := projective_root_of_private_divisor (mul_ne_zero (hn s) (hn r))
    (mul_ne_zero (hn u) (hn v)) (hn s) (inv_ne_zero hH) hHt' hs'
      (dvd_mul_right _ _) hp2 (linear_degree_le ht s)
  have hex {R : MvPolynomial σ K}
      (h : pderiv t R = 0 ∨ ∃ e : K, aeval (Function.update X t (C e)) R = 0) :
      ∃ e : Option K, RootAt R t e := by
    rcases h with h | ⟨e, h⟩
    · exact ⟨none, h⟩
    · exact ⟨some e, h⟩
  obtain ⟨e, he⟩ := hex h1
  obtain ⟨f, hf⟩ := hex h2
  exact ⟨e, f, linear_roots_distinct hirr ho ht hov htv hto hus he hf, he, hf⟩

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotPrivateRootPair
