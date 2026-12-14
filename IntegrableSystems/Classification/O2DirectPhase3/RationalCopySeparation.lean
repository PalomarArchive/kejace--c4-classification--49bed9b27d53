/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Field.Basic

/-!
# Separating equal rational expressions in independent copies

A coefficient argument replaces repeated rational derivative-kernel
arguments: cross equality in two independent copies forces the original
numerator and denominator to be proportional over the coefficient ring.
The coefficient ring can itself contain the common variables. The result
is a polynomial identity and works in every characteristic.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.RationalCopySeparation

open MvPolynomial

variable {R ι : Type*} [CommRing R]

/-- Extract a nonzero denominator coefficient from an identity in two copies. -/
theorem proportional_of_iterated_cross (p q : MvPolynomial ι R) (hq : q ≠ 0)
    (h : C q * map (C : R →+* MvPolynomial ι R) p =
      C p * map (C : R →+* MvPolynomial ι R) q) :
    ∃ a b : R, b ≠ 0 ∧ p * C b = q * C a := by
  obtain ⟨m, hm⟩ := exists_coeff_ne_zero hq
  refine ⟨p.coeff m, q.coeff m, hm, ?_⟩
  have he := congrArg (fun f : MvPolynomial ι (MvPolynomial ι R) ↦ f.coeff m) h
  simpa only [coeff_C_mul, coeff_map] using he.symm

/-- Cross equality on two disjoint renamed copies gives coefficient proportionality. -/
theorem proportional_of_renamed_cross (p q : MvPolynomial ι R) (hq : q ≠ 0)
    (h : rename (Sum.inl : ι → ι ⊕ ι) p * rename Sum.inr q =
      rename Sum.inl q * rename (Sum.inr : ι → ι ⊕ ι) p) :
    ∃ a b : R, b ≠ 0 ∧ p * C b = q * C a := by
  have hl : ∀ r : MvPolynomial ι R,
      sumAlgEquiv R ι ι (rename Sum.inl r) = map (C : R →+* MvPolynomial ι R) r := by
    intro r
    change ((sumAlgEquiv R ι ι).toAlgHom.comp (rename Sum.inl)) r = _
    rw [sumAlgEquiv_comp_rename_inl]
    rfl
  have hr : ∀ r : MvPolynomial ι R,
      sumAlgEquiv R ι ι (rename Sum.inr r) = C r := by
    intro r
    change ((sumAlgEquiv R ι ι).toAlgHom.comp (rename Sum.inr)) r = _
    rw [sumAlgEquiv_comp_rename_inr]
    rfl
  have he := congrArg (sumAlgEquiv R ι ι) h
  simp only [map_mul, hl, hr] at he
  exact proportional_of_iterated_cross p q hq (by simpa only [mul_comm] using he)

/-- In a field realization with injective coefficient map, the common
rational value is a quotient of coefficients. -/
theorem quotient_of_renamed_cross {L : Type*} [Field L]
    (φ : R →+* L) (hφ : Function.Injective φ) (t : ι → L)
    (p q : MvPolynomial ι R) (hq : q ≠ 0)
    (hqt : eval₂ φ t q ≠ 0)
    (h : rename (Sum.inl : ι → ι ⊕ ι) p * rename Sum.inr q =
      rename Sum.inl q * rename (Sum.inr : ι → ι ⊕ ι) p) :
    ∃ a b : R, b ≠ 0 ∧ φ b ≠ 0 ∧ eval₂ φ t p / eval₂ φ t q = φ a / φ b := by
  obtain ⟨a, b, hb, he⟩ := proportional_of_renamed_cross p q hq h
  have hfb : φ b ≠ 0 := fun hz ↦ hb (hφ (by simpa only [map_zero] using hz))
  refine ⟨a, b, hb, hfb, (div_eq_div_iff hqt hfb).mpr ?_⟩
  have ht := congrArg (eval₂ φ t) he
  simpa only [eval₂_mul, eval₂_C, mul_comm] using ht

end IntegrableSystems.CubeType.O2DirectPhase3.RationalCopySeparation
