/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotBinomial
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Factors of the full squarefree coordinate product

The final algebraic step of §10.6 uses Mathlib's divisor-of-a-monomial
theorem. No symbolic factorization oracle or coefficient search is used.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotComplementaryFactors

open Function Finset MvPolynomial O2Direct Multiaffine

noncomputable section

variable {K : Type*} [Field K]

/-- The squarefree product convention agrees with a monomial exponent. -/
theorem term_eq_monomial (a : K) (S : Finset (Fin 8)) :
    OneSlotBinomial.term a S = MvPolynomial.monomial (squarefreeExponent S) a := by
  have hm : (∏ i ∈ S, (X i : MvPolynomial (Fin 8) K)) = MvPolynomial.monomial (squarefreeExponent S) 1 := by
    simpa [squarefreeExponent] using (prod_X_pow (R := K) (fun _ : Fin 8 ↦ 1) S)
  rw [OneSlotBinomial.term, hm, C_mul_monomial, mul_one]

/-- A factorization of the full squarefree product consists of complementary monomials. -/
theorem complementary_factors {A B : MvPolynomial (Fin 8) K} {c : K} (hc : c ≠ 0)
    (h : A * B = C c * ∏ i : Fin 8, X i) :
    ∃ a b : K, ∃ S : Finset (Fin 8), a ≠ 0 ∧ b ≠ 0 ∧
      A = OneSlotBinomial.term a S ∧ B = OneSlotBinomial.term b Sᶜ := by
  have hm : A * B = MvPolynomial.monomial (squarefreeExponent univ) c := h.trans (term_eq_monomial c univ)
  obtain ⟨m, a, hma, _, hA⟩ := (dvd_monomial_iff_exists hc).mp ⟨B, hm.symm⟩
  obtain ⟨n, b, _, _, hB⟩ := (dvd_monomial_iff_exists hc).mp ⟨A, by rw [mul_comm, hm]⟩
  have he := hm
  rw [hA, hB, monomial_mul, monomial_eq_monomial_iff] at he
  obtain ⟨hmn, hab⟩ := he.resolve_right (fun hh ↦ hc hh.2)
  have ha : a ≠ 0 := by intro hz; simp [hz] at hab; exact hc hab.symm
  have hb : b ≠ 0 := by intro hz; simp [hz] at hab; exact hc hab.symm
  have hm1 : ∀ i, m i ≤ 1 := fun i ↦ by simpa [squarefreeExponent] using hma i
  have hms : squarefreeExponent m.support = m := squarefreeExponent_support_eq m hm1
  have hns : n = squarefreeExponent m.supportᶜ := by
    ext i
    have hi := congrArg (fun d : Fin 8 →₀ ℕ ↦ d i) hmn
    rw [← hms] at hi
    by_cases his : i ∈ m.support
    · simpa [squarefreeExponent, his] using hi
    · simpa [squarefreeExponent, his] using hi
  refine ⟨a, b, m.support, ha, hb, ?_, ?_⟩
  · rw [hA, term_eq_monomial, hms]
  · rw [hB, term_eq_monomial, hns]

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotComplementaryFactors
