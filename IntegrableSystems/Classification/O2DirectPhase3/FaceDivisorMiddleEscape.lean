/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorMiddleRatioElimination
public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorThreeSlotEscape

/-!
# The three-slot middle face gives an ambient E2 witness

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

variable [IsAlgClosed K]

/-- An actual middle nonedge face factor using
slot one yields the global EscapeE2_23_26 polynomial witness. -/
theorem escapeE2_of_middle_face_one_active (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 3, 5}) (h5 : (5 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 6) (hD2 : ¬ h ∣ splitDet P 2)
    (hnot15 : ¬ h.vars ⊆ {1, 5}) (h1 : (1 : Fin 8) ∈ h.vars) :
    EscapeE2_23_26 P :=
  escapeE2_23_26_of_ratio_cross_zero P hMA
    (splitDet_ne_zero_of_irrFull hP hMA hvars (by decide))
    (middle_ratio_cross_derivatives_zero P h hP hMA hvars hGA hs h5 hirr hNo hAll
      hd hD2 hnot15 h1)

/-- Under the negation of E2 the middle nonedge face has precisely the two endpoint slots. -/
theorem middle_face_support_eq_zero_five (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 3, 5}) (h5 : (5 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 6) (hD2 : ¬ h ∣ splitDet P 2)
    (hnot15 : ¬ h.vars ⊆ {1, 5}) (hE2 : ¬ EscapeE2 P) : h.vars = {0, 5} := by
  obtain ⟨hs', h0, h5'⟩ :=
    middle_face_support_reduced P h hP hMA hvars hGA hs h5 hirr hNo hAll hd hD2 hnot15
  have h1 : (1 : Fin 8) ∉ h.vars := by
    intro hm
    apply hE2
    exact Or.inr (Or.inl (escapeE2_of_middle_face_one_active P h hP hMA hvars hGA
      hs h5 hirr hNo hAll hd hD2 hnot15 hm))
  apply Finset.Subset.antisymm
  · intro j hj
    have hm := hs' hj
    simp only [mem_insert, mem_singleton] at hm ⊢
    rcases hm with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact (h1 hj).elim
    · exact Or.inr rfl
  · intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact h0
    · exact h5'

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
