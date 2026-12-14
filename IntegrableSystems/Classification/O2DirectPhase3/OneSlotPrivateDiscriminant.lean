/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotInputRoots
public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotYPreimages

/-!
# Two private fibre roots force a multiplicative pair

The computation (star) in reviewed dossier §10.5. Factoring the two output
fibres at two input roots makes their Wronskian a product of distinct
linear factors. Its discriminant is a nonzero square, including infinity.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotPrivateDiscriminant

open Function Finset MvPolynomial O2Direct OneSlotQuadratics OneSlotPairDiscriminants
open OneSlotInputRoots OneSlotProjectiveFibres OneSlotPrivateRootPair OneSlotClearedPaths

noncomputable section

variable {K : Type*} [Field K]

/-- Coordinate Wronskian of two polynomial fibres. -/
def wr (j : Fin 8) (R S : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  R * pderiv j S - S * pderiv j R

/-- A coordinate-free multiplier contributes its square to the discriminant. -/
theorem delta_mul_free (j : Fin 8) {A : MvPolynomial (Fin 8) K} (hA : pderiv j A = 0)
    (B : MvPolynomial (Fin 8) K) : delta j (A * B) = A ^ 2 * delta j B := by
  simp only [delta, pderiv_mul, hA, zero_mul, zero_add]
  ring

/-- The discriminant of a product of two affine forms is their squared Wronskian. -/
theorem delta_product_affine (j : Fin 8) {A B : MvPolynomial (Fin 8) K}
    (hA : pderiv j (pderiv j A) = 0) (hB : pderiv j (pderiv j B) = 0) :
    delta j (A * B) = wr j A B ^ 2 := by
  simp only [delta, wr, pderiv_mul, map_add, hA, hB, zero_mul, mul_zero, zero_add, add_zero]
  ring

/-- Projective input roots give the same formula when one lies at infinity. -/
theorem delta_input_lines (j : Fin 8) (e f : Option K) :
    delta j (inputLine j e * inputLine j f) = C (inputWronskian e f) ^ 2 := by
  rw [delta_product_affine j (inputLine_second j e) (inputLine_second j f)]
  simp only [wr, input_wronskian]

/-- The Wronskian of two doubly factored fibres, with every omitted-variable condition explicit. -/
theorem wr_factored {j k : Fin 8} (hjk : j ≠ k) (e₀ e₁ f₀ f₁ : Option K)
    {H₀ H₁ : MvPolynomial (Fin 8) K} (hH₀ : j ∉ H₀.vars) (hH₁ : j ∉ H₁.vars) :
    wr j (inputLine j e₀ * inputLine k f₀ * H₀) (inputLine j e₁ * inputLine k f₁ * H₁) =
      C (inputWronskian e₀ e₁) * H₀ * H₁ * (inputLine k f₀ * inputLine k f₁) := by
  have hL₀ := pderiv_eq_zero_of_notMem_vars (inputLine_free hjk f₀)
  have hL₁ := pderiv_eq_zero_of_notMem_vars (inputLine_free hjk f₁)
  have hD₀ := pderiv_eq_zero_of_notMem_vars hH₀
  have hD₁ := pderiv_eq_zero_of_notMem_vars hH₁
  simp only [wr, pderiv_mul, hL₀, hL₁, hD₀, hD₁, zero_mul, mul_zero, zero_add, add_zero]
  linear_combination inputLine k f₀ * inputLine k f₁ * H₀ * H₁ * input_wronskian j e₀ e₁

/-- Two distinct input root pairs give a nonzero discriminant of the fibre Wronskian. -/
theorem delta_wr_factored_ne_zero {j k : Fin 8} (hjk : j ≠ k)
    {e₀ e₁ f₀ f₁ : Option K} (he : e₀ ≠ e₁) (hf : f₀ ≠ f₁)
    {H₀ H₁ : MvPolynomial (Fin 8) K} (hn₀ : H₀ ≠ 0) (hn₁ : H₁ ≠ 0)
    (hj₀ : j ∉ H₀.vars) (hj₁ : j ∉ H₁.vars) (hk₀ : k ∉ H₀.vars) (hk₁ : k ∉ H₁.vars) :
    delta k (wr j (inputLine j e₀ * inputLine k f₀ * H₀) (inputLine j e₁ * inputLine k f₁ * H₁)) ≠ 0 := by
  rw [wr_factored hjk e₀ e₁ f₀ f₁ hj₀ hj₁]
  have hD : pderiv k (C (inputWronskian e₀ e₁) * H₀ * H₁) = 0 := by
    simp only [pderiv_mul, pderiv_C, pderiv_eq_zero_of_notMem_vars hk₀,
      pderiv_eq_zero_of_notMem_vars hk₁, zero_mul, mul_zero, zero_add]
  rw [delta_mul_free k hD, delta_input_lines]
  exact mul_ne_zero
    (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr (inputWronskian_ne_zero he)) hn₀) hn₁))
    (pow_ne_zero 2 (C_ne_zero.mpr (inputWronskian_ne_zero hf)))

/-- The projective-root form of the preceding computation, before an actual split determinant is substituted. -/
theorem delta_wr_roots_ne_zero {R S : MvPolynomial (Fin 8) K} (hR : R ≠ 0) (hS : S ≠ 0)
    {j k : Fin 8} (hjk : j ≠ k) (hRj : R.degreeOf j ≤ 1) (hRk : R.degreeOf k ≤ 1)
    (hSj : S.degreeOf j ≤ 1) (hSk : S.degreeOf k ≤ 1)
    {e₀ e₁ f₀ f₁ : Option K} (he : e₀ ≠ e₁) (hf : f₀ ≠ f₁)
    (hRe : RootAt R j e₀) (hSe : RootAt S j e₁) (hRf : RootAt R k f₀) (hSf : RootAt S k f₁) :
    delta k (wr j R S) ≠ 0 := by
  obtain ⟨H₀, hn₀, hj₀, hk₀, h₀⟩ := two_root_factors hR hjk hRj hRk hRe hRf
  obtain ⟨H₁, hn₁, hj₁, hk₁, h₁⟩ := two_root_factors hS hjk hSj hSk hSe hSf
  rw [h₀, h₁]
  exact delta_wr_factored_ne_zero hjk he hf hn₀ hn₁ hj₀ hj₁ hk₀ hk₁

/-- The Wronskian of two output fibres is a scalar multiple of the actual split determinant. -/
theorem output_fibre_wronskian (P : MvPolynomial (Fin 8) K) (j : Fin 8) (a b : Option K) :
    wr j (OneSlotQuadraticRootFactors.linear (pderiv 7 P) (evalVarZero 7 P) a)
      (OneSlotQuadraticRootFactors.linear (pderiv 7 P) (evalVarZero 7 P) b) =
    C ((OneSlotQuadraticRootFactors.point a).1 * (OneSlotQuadraticRootFactors.point b).2 -
      (OneSlotQuadraticRootFactors.point b).1 * (OneSlotQuadraticRootFactors.point a).2) * splitDet P j := by
  rw [linear_eq_fibre, linear_eq_fibre]
  simp only [wr, fibre, pderiv_mul, pderiv_C, map_add, zero_mul, zero_add, map_sub, map_mul, splitDet]
  ring

/-- Computation (star): two private input pairs force the actual scalar pair discriminant to be nonzero. -/
theorem pair_discr_ne_of_private_fibres {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    {c : Fin 3 → K} {q : Fin 3 → Fin 8 → Quad K} (hF : Factored P c q)
    {j k : Fin 3} (hjk : j ≠ k) {a b e₀ e₁ f₀ f₁ : Option K}
    (he : e₀ ≠ e₁) (hf : f₀ ≠ f₁)
    (hRe : RootAt (OneSlotQuadraticRootFactors.linear (pderiv 7 P) (evalVarZero 7 P) a) (high j) e₀)
    (hSe : RootAt (OneSlotQuadraticRootFactors.linear (pderiv 7 P) (evalVarZero 7 P) b) (high j) e₁)
    (hRf : RootAt (OneSlotQuadraticRootFactors.linear (pderiv 7 P) (evalVarZero 7 P) a) (high k) f₀)
    (hSf : RootAt (OneSlotQuadraticRootFactors.linear (pderiv 7 P) (evalVarZero 7 P) b) (high k) f₁) :
    discr (q j (high k)) ≠ 0 := by
  have hhigh : high j ≠ high k := by
    intro h
    apply hjk
    apply Fin.ext
    have hh := congrArg Fin.val h
    simp only [high] at hh
    omega
  have hlin : ∀ u : Option K, OneSlotQuadraticRootFactors.linear (pderiv 7 P) (evalVarZero 7 P) u ≠ 0 :=
    linear_ne_zero hirr (hMA 7) (by rw [hvars]; exact mem_univ 7)
      (by rw [hvars]; exact mem_univ 0) (by decide : (0 : Fin 8) ≠ 7)
  have hn := delta_wr_roots_ne_zero (hlin a) (hlin b) hhigh
    (linear_degree_le (hMA (high j)) a) (linear_degree_le (hMA (high k)) a)
    (linear_degree_le (hMA (high j)) b) (linear_degree_le (hMA (high k)) b) he hf hRe hSe hRf hSf
  have hk7 : high k ≠ 7 := by fin_cases k <;> decide
  have hmem : high k ∈ active (high j) := by simp [active, hk7, Ne.symm hhigh]
  intro hz
  apply hn
  rw [output_fibre_wronskian, delta_mul_free _ pderiv_C, delta_factored hF j hmem,
    hz, C_0, mul_zero, mul_zero]

/-- Any two high slots in a nonconstant actual Y factor's private triple form a multiplicative pair. -/
theorem actual_Y_pair_multiplicative [Infinite K] [CharZero K] [IsAlgClosed K]
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (hGA : GenericAgree (evalP P)) {c : Fin 3 → K}
    {q : Fin 3 → Fin 8 → Quad K} (hF : Factored P c q) (r : Fin 3) (i : Fin 2)
    (hnc : ¬ ∃ a : K, poly (OneSlotYPreimages.num q r i) = C a * poly (OneSlotYPreimages.den q r i))
    {j k : Fin 3} (hjk : j ≠ k)
    (hj : high j ∈ OneSlotYPreimages.privateTriple r i) (hk : high k ∈ OneSlotYPreimages.privateTriple r i) :
    discr (q j (high k)) ≠ 0 := by
  obtain ⟨a, b, _, hroots⟩ := OneSlotYPreimages.actual_private_preimages hirr hMA hvars hGA hF r i hnc
  obtain ⟨e₀, e₁, he, hRe, hSe⟩ := hroots (high j) hj
  obtain ⟨f₀, f₁, hf, hRf, hSf⟩ := hroots (high k) hk
  exact pair_discr_ne_of_private_fibres hirr hMA hvars hF hjk he hf hRe hSe hRf hSf

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotPrivateDiscriminant
