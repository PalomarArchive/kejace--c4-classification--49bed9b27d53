/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorMoving

/-!
# Differential constants on a first-face divisor

The Jacobian contradiction in Lemma 8 of the reviewed round
`o2-face-nonconstant-descent-20261201`: once `D₅(u₄)` vanishes, every
derivation fixing the four raw entries of `u₄` kills its slot-4 lower root.
This does not yet identify the common field of differential constants.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open IntegrableSystems.CubeType.O2DirectPhase3.FaceLemmaAux
open IntegrableSystems.CubeType.O2DirectPhase3.DiagTypeAux

noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private theorem tri_of_rows_eq (δ ε : Fin 8 → Derivation K L L) (g : Fin 8 → L) :
    ∀ l : List (Fin 8), (∀ k ∈ l, δ k = ε k) → TriOK ε g l → TriOK δ g l
  | [], _, _ => trivial
  | k :: l, he, ht => by
    refine ⟨?_, ?_, tri_of_rows_eq δ ε g l (fun j hj ↦ he j (List.mem_cons_of_mem _ hj)) ht.2.2⟩
    · rw [he k List.mem_cons_self]; exact ht.1
    · rw [he k List.mem_cons_self]; exact ht.2.1

namespace Context

variable (C : Context K L) {P h : MvPolynomial (Fin 8) K}

/-- A moving slot-4 lower root, together with the existing free rows,
would give six independent entries outside slots 5 and 7. -/
theorem upperFour_tri_of_moving_lower [Infinite K]
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hs : C.h.vars ⊆ {0, 1, 2, 5}) (h5 : (5 : Fin 11) ∈ C.h.vars)
    (δ : Derivation K L L) (hδ : ∀ k : Fin 4, δ (C.ψ (X (upperRaw 3 k))) = 0)
    (hd : δ (C.root P 1) ≠ 0) :
    TriOK (update (fun k ↦ C.D (upperFourRows k)) 4 δ) (C.upN P 3) [6, 4, 3, 2, 1, 0] := by
  have ht := C.upperFour_tri hP hMA hvars hs h5
  have ht6 : TriOK (fun k ↦ C.D (upperFourRows k)) (C.upN P 3) [6, 3, 2, 1, 0] := ht.2.2
  have h8 : (8 : Fin 11) ∉ C.h.vars := fun hm ↦
    (by decide : (8 : Fin 11) ∉ ({0, 1, 2, 5} : Finset _)) (hs hm)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change C.D 8 (C.root P 3) ≠ 0
    exact ht6.1
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · change C.D 8 (C.root P 1) = 0
      exact C.D_root_out_any hMA h8 (by decide)
    · rw [update_of_ne (by decide : (6 : Fin 8) ≠ 4)]
      exact ht6.2.1 j hj
  · change δ (C.root P 1) ≠ 0
    exact hd
  · intro j hj
    rw [update_self]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact hδ 3
    · exact hδ 2
    · exact hδ 1
    · exact hδ 0
  · apply tri_of_rows_eq _ _ _ _ ?_ ht6.2.2
    intro k hk
    exact update_of_ne (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl <;> decide) _ _

/-- The differential-constant conclusion, without assuming a rational
parameterization of the divisor or a nonzero second upper vector. -/
theorem lowerOne_derivation_zero_of_upper_splitDet [Infinite K] [CharZero L]
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hs : C.h.vars ⊆ {0, 1, 2, 5}) (h5 : (5 : Fin 11) ∈ C.h.vars)
    (δ : Derivation K L L) (hδ : ∀ k : Fin 4, δ (C.ψ (X (upperRaw 3 k))) = 0)
    (hz : aeval (C.upN P 3) (splitDet P 5) = 0) : δ (C.root P 1) = 0 := by
  by_contra hd
  have ht := C.upperFour_tri_of_moving_lower hP hMA hvars hs h5 δ hδ hd
  have hv : (splitDet P 5).vars ⊆ ([6, 4, 3, 2, 1, 0] : List (Fin 8)).toFinset := by
    intro k hk
    have hk5 : k ≠ 5 := fun he ↦ notMem_vars_splitDet_self hMA 5 (he ▸ hk)
    have hk7 : k ≠ 7 := fun he ↦ notMem_vars_splitDet_seven hMA 5 (he ▸ hk)
    fin_cases k <;> simp_all
  exact aeval_ne_zero_of_tri _ _ _ (by decide) ht
    (splitDet_ne_zero_of_irrFull hP hMA hvars (by decide)) hv hz

/-- Combining the moving-entry equation with its six-entry Jacobian:
every derivation fixing the four private raw coordinates kills `y124`.
The second upper slope is still explicit, to preserve the singular branch. -/
theorem lowerOne_derivation_zero_of_upperTwo_slope [Infinite K] [CharZero L]
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) (hC : C.h = rename (faceMap 0) h)
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hd : h ∣ splitDet P 5)
    (hA : aeval (C.upN P 1) (pderiv 7 P) ≠ 0)
    (δ : Derivation K L L) (hδ : ∀ k : Fin 4, δ (C.ψ (X (upperRaw 3 k))) = 0) :
    δ (C.root P 1) = 0 := by
  apply C.lowerOne_derivation_zero_of_upper_splitDet hP hMA hvars
    (by rw [hC]; exact firstFace_vars hs) (by rw [hC]; exact firstFace_active h4) δ hδ
  exact C.splitDet5_upperFour_zero_of_upperTwo_slope hP hMA hvars hGA hC hs h4 hirr hNo hd hA

end Context

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
