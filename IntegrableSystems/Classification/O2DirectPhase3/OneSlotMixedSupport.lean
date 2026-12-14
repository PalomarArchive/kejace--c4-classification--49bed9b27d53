/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotPrivateDiscriminant
public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotQuadraticProportional

/-!
# Wronskian algebra for the reviewed mixed-case exclusion

Implementation of the private-fibre computation in dossier §10.5(a).
A Wronskian in another coordinate preserves the two input linear factors.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotMixedSupport

open Function Finset MvPolynomial O2Direct OneSlotQuadratics OneSlotPairDiscriminants
open OneSlotInputRoots OneSlotProjectiveFibres OneSlotPrivateRootPair OneSlotClearedPaths
open OneSlotPrivateDiscriminant OneSlotQuadraticProportional ParityPencil

noncomputable section

variable {K : Type*} [Field K]

/-- Differentiation in another coordinate preserves the two input factors. -/
theorem wr_input_factors {j k : Fin 8} (hjk : j ≠ k) (e f : Option K)
    (R S : MvPolynomial (Fin 8) K) :
    wr k (inputLine j e * R) (inputLine j f * S) =
      wr k R S * (inputLine j e * inputLine j f) := by
  have he := pderiv_eq_zero_of_notMem_vars (inputLine_free hjk.symm e)
  have hf := pderiv_eq_zero_of_notMem_vars (inputLine_free hjk.symm f)
  simp only [wr, pderiv_mul, he, hf, zero_mul, zero_add]
  ring

/-- A Wronskian omits a coordinate omitted by both arguments. -/
theorem wr_free {j k : Fin 8} {R S : MvPolynomial (Fin 8) K}
    (hR : pderiv j R = 0) (hS : pderiv j S = 0) : pderiv j (wr k R S) = 0 := by
  simp only [wr, map_sub, pderiv_mul, MvPolynomial.pderiv_comm j k, hR, hS, map_zero,
    zero_mul, mul_zero, zero_add, zero_sub, sub_zero]

/-- A nonzero Wronskian carrying two distinct constant input roots has nonzero discriminant. -/
theorem delta_wr_of_input_roots {R S : MvPolynomial (Fin 8) K} {j k : Fin 8}
    (hjk : j ≠ k) (hR : R.degreeOf j ≤ 1) (hS : S.degreeOf j ≤ 1)
    (hw : wr k R S ≠ 0) {e f : Option K} (hef : e ≠ f)
    (he : RootAt R j e) (hf : RootAt S j f) : delta j (wr k R S) ≠ 0 := by
  have h1 := factor_at_root hR he
  have h2 := factor_at_root hS hf
  have heq : wr k R S = wr k (remainder j R e) (remainder j S f) *
      (inputLine j e * inputLine j f) := by
    conv_lhs => rw [h1, h2]
    exact wr_input_factors hjk e f _ _
  have hn : wr k (remainder j R e) (remainder j S f) ≠ 0 := by
    intro hz
    exact hw (by rw [heq, hz, zero_mul])
  have hfree := wr_free (k := k) (pderiv_eq_zero_of_notMem_vars (remainder_free hR e))
    (pderiv_eq_zero_of_notMem_vars (remainder_free hS f))
  rw [heq, delta_mul_free j hfree, delta_input_lines]
  exact mul_ne_zero (pow_ne_zero 2 hn) (pow_ne_zero 2 (C_ne_zero.mpr (inputWronskian_ne_zero hef)))

/-- The private input pair forces a nonzero discriminant on every incident active pair. -/
theorem private_input_pair_discr {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    {c : Fin 3 → K} {q : Fin 3 → Fin 8 → Quad K} (hF : Factored P c q)
    {j k : Fin 3} (hjk : j ≠ k) {a b e f : Option K} (hab : a ≠ b) (hef : e ≠ f)
    (he : RootAt (OneSlotQuadraticRootFactors.linear (pderiv 7 P) (evalVarZero 7 P) a) (high j) e)
    (hf : RootAt (OneSlotQuadraticRootFactors.linear (pderiv 7 P) (evalVarZero 7 P) b) (high j) f) :
    discr (q k (high j)) ≠ 0 := by
  have hhigh : high j ≠ high k := by
    intro h
    apply hjk
    apply Fin.ext
    have hh := congrArg Fin.val h
    simp only [high] at hh
    omega
  have hk7 : high k ≠ 7 := by fin_cases k <;> decide
  have hj7 : high j ≠ 7 := by fin_cases j <;> decide
  have hw : wr (high k)
      (OneSlotQuadraticRootFactors.linear (pderiv 7 P) (evalVarZero 7 P) a)
      (OneSlotQuadraticRootFactors.linear (pderiv 7 P) (evalVarZero 7 P) b) ≠ 0 := by
    rw [output_fibre_wronskian]
    exact mul_ne_zero (C_ne_zero.mpr (OneSlotQuadraticRootFactors.point_det_ne hab))
      (splitDet_ne_zero_of_irrFull hirr hMA hvars hk7)
  have hn := delta_wr_of_input_roots hhigh (linear_degree_le (hMA (high j)) a)
    (linear_degree_le (hMA (high j)) b) hw hef he hf
  have hmem : high j ∈ active (high k) := by simp [active, hj7, hhigh]
  intro hz
  apply hn
  rw [output_fibre_wronskian, delta_mul_free _ pderiv_C, delta_factored hF k hmem,
    hz, C_0, mul_zero, mul_zero]

/-- A nonconstant actual Y factor forces every pair incident to a private high slot to be multiplicative. -/
theorem actual_Y_incident_multiplicative [Infinite K] [CharZero K] [IsAlgClosed K]
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (hGA : GenericAgree (evalP P)) {c : Fin 3 → K}
    {q : Fin 3 → Fin 8 → Quad K} (hF : Factored P c q) (r : Fin 3) (i : Fin 2)
    (hnc : ¬ ∃ a : K, poly (OneSlotYPreimages.num q r i) = C a * poly (OneSlotYPreimages.den q r i))
    {j k : Fin 3} (hjk : j ≠ k) (hj : high j ∈ OneSlotYPreimages.privateTriple r i) :
    discr (q k (high j)) ≠ 0 := by
  obtain ⟨a, b, hab, hroots⟩ := OneSlotYPreimages.actual_private_preimages hirr hMA hvars hGA hF r i hnc
  obtain ⟨e, f, hef, he, hf⟩ := hroots (high j) hj
  exact private_input_pair_discr hirr hMA hvars hF hjk hab hef he hf

/-- A constant nonzero polynomial ratio is coefficient proportionality. -/
theorem proportional_of_constant_ratio {q r : Quad K} (hq : poly q ≠ 0)
    (h : ∃ a : K, poly q = C a * poly r) : Proportional q r := by
  obtain ⟨a, h⟩ := h
  have ha : a ≠ 0 := by intro hz; exact hq (by rw [h, hz, C_0, zero_mul])
  exact proportional_of_poly ha h

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotMixedSupport
