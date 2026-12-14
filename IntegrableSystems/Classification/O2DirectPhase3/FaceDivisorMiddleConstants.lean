/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorMiddleMoving

/-!
# Differential constants on the literal middle face

Once D6 vanishes at the third upper cube, every derivation fixing that
cube's four raw inputs kills its slot-5 lower root. This is the Jacobian
step of other-face-placements draft1 Lemma5. Field descent remains a
separate obligation; no coefficient field or rational parametrization is assumed.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor

open Function Finset MvPolynomial O2Direct O2DirectPhase2 FaceLemmaAux DiagTypeAux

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

/-- A moving slot-5 lower root, together with the existing free rows,
would give six independent entries outside slots 6 and 7. -/
theorem middle_upperThree_tri_of_moving_lower [Infinite K]
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hs : C.h.vars ⊆ {0, 1, 4, 7}) (h7 : (7 : Fin 11) ∈ C.h.vars)
    (δ : Derivation K L L) (hδ : ∀ k : Fin 4, δ (C.ψ (X (upperRaw 2 k))) = 0)
    (hd : δ (C.root P 2) ≠ 0) :
    TriOK (update (fun k ↦ C.D (middleUpperThreeRows k)) 5 δ) (C.upN P 2) [4, 5, 2, 3, 1, 0] := by
  have ht := C.middleUpperThree_tri hP hMA hvars hs h7
  have ht4 : TriOK (fun k ↦ C.D (middleUpperThreeRows k)) (C.upN P 2) [4, 2, 3, 1, 0] := ht.2.2
  have h5free : (5 : Fin 11) ∉ C.h.vars := fun hm ↦
    (by decide : (5 : Fin 11) ∉ ({0, 1, 4, 7} : Finset _)) (hs hm)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change C.D 5 (C.root P 0) ≠ 0
    exact ht4.1
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · change C.D 5 (C.root P 2) = 0
      exact C.D_root_out_any hMA h5free (by decide)
    · rw [update_of_ne (by decide : (4 : Fin 8) ≠ 5)]
      exact ht4.2.1 j hj
  · change δ (C.root P 2) ≠ 0
    exact hd
  · intro j hj
    rw [update_self]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact hδ 2
    · exact hδ 3
    · exact hδ 1
    · exact hδ 0
  · apply tri_of_rows_eq _ _ _ _ ?_ ht4.2.2
    intro k hk
    exact update_of_ne (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl <;> decide) _ _

/-- The differential-constant conclusion, without assuming a rational
parameterization of the divisor or a nonzero first upper vector. -/
theorem middle_lowerTwo_derivation_zero_of_upper_splitDet [Infinite K] [CharZero L]
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hs : C.h.vars ⊆ {0, 1, 4, 7}) (h7 : (7 : Fin 11) ∈ C.h.vars)
    (δ : Derivation K L L) (hδ : ∀ k : Fin 4, δ (C.ψ (X (upperRaw 2 k))) = 0)
    (hz : aeval (C.upN P 2) (splitDet P 6) = 0) : δ (C.root P 2) = 0 := by
  by_contra hd
  have ht := C.middle_upperThree_tri_of_moving_lower hP hMA hvars hs h7 δ hδ hd
  have hv : (splitDet P 6).vars ⊆ ([4, 5, 2, 3, 1, 0] : List (Fin 8)).toFinset := by
    intro k hk
    have hk6 : k ≠ 6 := fun he ↦ notMem_vars_splitDet_self hMA 6 (he ▸ hk)
    have hk7 : k ≠ 7 := fun he ↦ notMem_vars_splitDet_seven hMA 6 (he ▸ hk)
    fin_cases k <;> simp_all
  exact aeval_ne_zero_of_tri _ _ _ (by decide) ht
    (splitDet_ne_zero_of_irrFull hP hMA hvars (by decide)) hv hz

/-- Combining the moving-entry equation with its six-entry Jacobian:
every derivation fixing the four private raw coordinates kills `y134`.
The first upper slope is still explicit, to preserve the singular branch. -/
theorem middle_lowerTwo_derivation_zero_of_upperOne_slope [Infinite K] [CharZero L]
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) (hC : C.h = rename (faceMap 1) h)
    (hs : h.vars ⊆ {0, 1, 3, 5}) (h5 : (5 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hd : h ∣ splitDet P 6)
    (hA : aeval (C.upN P 0) (pderiv 7 P) ≠ 0)
    (δ : Derivation K L L) (hδ : ∀ k : Fin 4, δ (C.ψ (X (upperRaw 2 k))) = 0) :
    δ (C.root P 2) = 0 := by
  apply C.middle_lowerTwo_derivation_zero_of_upper_splitDet hP hMA hvars
    (by rw [hC]; exact middleFace_vars hs) (by rw [hC]; exact middleFace_active h5) δ hδ
  exact C.middle_splitDet6_upperThree_zero_of_upperOne_slope hP hMA hvars hGA hC
    hs h5 hirr hNo hd hA

end Context

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
