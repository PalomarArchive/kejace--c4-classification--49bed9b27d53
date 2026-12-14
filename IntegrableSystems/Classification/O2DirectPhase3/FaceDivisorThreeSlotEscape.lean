/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorRatioElimination
public import IntegrableSystems.Classification.O2DirectPhase3.EscapeE2Step1

/-!
# The three-slot main face gives an ambient E2 witness

The actual derivative cross-products remove slots one, four and five
from D2/D6. The existing rational constants theorem supplies a reduced
fraction on the four remaining slots. Compressing its polynomials into
the literal face23LoMap gives EscapeE2_23_26, with a nonzero denominator.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

private def compress23 : Fin 8 → Fin 4 := ![0, 0, 1, 2, 0, 0, 3, 0]

private theorem rename_compress23 (Q : MvPolynomial (Fin 8) K)
    (hs : Q.vars ⊆ {0, 2, 3, 6}) :
    rename face23LoMap (rename compress23 Q) = Q := by
  rw [rename_rename, rename_eq_aeval]
  conv_rhs => rw [← aeval_X_left_apply Q]
  apply aeval_congr_vars
  intro i hi
  have hm := hs hi
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl <;> rfl

/-- Convert the three ambient derivative identities to the literal
four-variable E2 cross witness. No consistency hypothesis is needed here. -/
theorem escapeE2_23_26_of_ratio_cross_zero (P : MvPolynomial (Fin 8) K)
    (hMA : PolyMA P) (hD6 : splitDet P 6 ≠ 0)
    (hc : ∀ j ∈ ({1, 4, 5} : Finset (Fin 8)),
      splitDet P 6 * pderiv j (splitDet P 2) -
        splitDet P 2 * pderiv j (splitDet P 6) = 0) : EscapeE2_23_26 P := by
  have hfree : ∀ j, j ∉ ({0, 2, 3, 6} : Finset (Fin 8)) →
      pderivFrac j (toRat (splitDet P 2) / toRat (splitDet P 6)) = 0 := by
    intro j hj
    rw [pderivFrac_div_toRat j _ _ hD6, ← toRat_mul, ← toRat_mul, ← toRat_sub]
    have hz : pderiv j (splitDet P 2) * splitDet P 6 -
        splitDet P 2 * pderiv j (splitDet P 6) = 0 := by
      by_cases h7 : j = 7
      · subst j
        rw [pderiv_eq_zero_of_notMem_vars (notMem_vars_splitDet_seven hMA 2),
          pderiv_eq_zero_of_notMem_vars (notMem_vars_splitDet_seven hMA 6)]
        ring
      · have hm : j ∈ ({1, 4, 5} : Finset (Fin 8)) := by fin_cases j <;> simp_all
        rw [mul_comm (pderiv j (splitDet P 2))]
        exact hc j hm
    rw [hz, toRat_zero, zero_div]
  obtain ⟨p, q, hq, _, hpv, hqv, he⟩ := exists_vars_subset_of_pderivFrac_eq_zero hfree
  have hcross : splitDet P 2 * q = splitDet P 6 * p := by
    apply toRat_injective
    rw [toRat_mul, toRat_mul]
    have he' := (div_eq_div_iff (toRat_ne_zero_iff.mpr hD6) (toRat_ne_zero_iff.mpr hq)).mp he
    exact he'.trans (mul_comm _ _)
  refine ⟨rename compress23 p, rename compress23 q, ?_, ?_⟩
  · intro hz
    apply hq
    rw [← rename_compress23 q hqv, hz, map_zero]
  · rw [rename_compress23 q hqv, rename_compress23 p hpv]
    exact hcross

variable [IsAlgClosed K]

/-- **Private-graph Theorem A.** An actual main-branch face factor using
slot two yields the global EscapeE2_23_26 polynomial witness. -/
theorem escapeE2_of_main_face_two_active (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 5) (hD3 : ¬ h ∣ splitDet P 3)
    (hnot24 : ¬ h.vars ⊆ {2, 4}) (h2 : (2 : Fin 8) ∈ h.vars) :
    EscapeE2_23_26 P :=
  escapeE2_23_26_of_ratio_cross_zero P hMA
    (splitDet_ne_zero_of_irrFull hP hMA hvars (by decide))
    (main_ratio_cross_derivatives_zero P h hP hMA hvars hGA hs h4 hirr hNo hAll
      hd hD3 hnot24 h2)

/-- Under the negation of E2 the main face has precisely the two endpoint slots. -/
theorem main_face_support_eq_zero_four (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 5) (hD3 : ¬ h ∣ splitDet P 3)
    (hnot24 : ¬ h.vars ⊆ {2, 4}) (hE2 : ¬ EscapeE2 P) : h.vars = {0, 4} := by
  obtain ⟨hs', h0, h4'⟩ :=
    main_face_support_reduced P h hP hMA hvars hGA hs h4 hirr hNo hAll hd hD3 hnot24
  have h2 : (2 : Fin 8) ∉ h.vars := by
    intro hm
    apply hE2
    exact Or.inr (Or.inl (escapeE2_of_main_face_two_active P h hP hMA hvars hGA
      hs h4 hirr hNo hAll hd hD3 hnot24 hm))
  apply Finset.Subset.antisymm
  · intro j hj
    have hm := hs' hj
    simp only [mem_insert, mem_singleton] at hm ⊢
    rcases hm with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact (h2 hj).elim
    · exact Or.inr rfl
  · intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact h0
    · exact h4'

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
