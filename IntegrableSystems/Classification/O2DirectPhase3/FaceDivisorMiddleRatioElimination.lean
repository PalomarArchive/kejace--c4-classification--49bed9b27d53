/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorMiddlePrivateVelocity
public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorRatioElimination

/-!
# The three vanishing derivative cross-products for the middle-face E2 ratio

Differentiate the checked upper-to-lower ratio identity in the implicit
x1 direction and the two private directions. The lower expression is
constant in all three directions. Each direction moves a single upper
input with nonzero velocity. The fourth upper chart then contracts the
three zero cross-products to ambient polynomial identities.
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

variable {K : Type*} [Field K]

private theorem omit_cross {p q : MvPolynomial (Fin 8) K} {v : Fin 8}
    (hp : v ∉ p.vars) (hq : v ∉ q.vars) (j : Fin 8) :
    v ∉ (q * pderiv j p - p * pderiv j q).vars := by
  intro hm
  rcases mem_union.mp (vars_sub_subset _ hm) with hm | hm
  · rcases mem_union.mp (vars_mul _ _ hm) with hm | hm
    · exact hq hm
    · exact hp (vars_pderiv_subset j p hm)
  · rcases mem_union.mp (vars_mul _ _ hm) with hm | hm
    · exact hp hm
    · exact hq (vars_pderiv_subset j q hm)

private theorem pderiv_rename_face_out {w : Fin 11} {ℓ : Fin 4}
    (hout : outB ℓ w = true) {Q : MvPolynomial (Fin 8) K}
    (hQ : (7 : Fin 8) ∉ Q.vars) : pderiv w (rename (faceMap ℓ) Q) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro hw
  obtain ⟨s, hs, he⟩ := mem_image.mp (vars_rename _ _ hw)
  exact of_decide_eq_true hout s (fun e ↦ hQ (e ▸ hs)) he

variable [IsAlgClosed K] [CharZero K]

/-- If the middle nonedge factor uses X1, the D2/D6 derivative
cross-products vanish identically in each excluded slot 1,4,5. -/
theorem middle_ratio_cross_derivatives_zero (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 3, 5}) (h5 : (5 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 6) (hD2 : ¬ h ∣ splitDet P 2)
    (hnot15 : ¬ h.vars ⊆ {1, 5}) (h1 : (1 : Fin 8) ∈ h.vars) :
    ∀ j ∈ ({1, 4, 5} : Finset (Fin 8)),
      splitDet P 6 * pderiv j (splitDet P 2) -
        splitDet P 2 * pderiv j (splitDet P 6) = 0 := by
  let H := rename (faceMap 1) h
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (middleFace_prime hirr).ne_zero).mpr (middleFace_prime hirr)
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  let C := ofPrime H
  have hhs : C.h.vars ⊆ {0, 1, 4, 7} := middleFace_vars hs
  have hf (w : Fin 11) (hw : w ∉ ({0, 1, 4, 7} : Finset _)) : w ∉ C.h.vars :=
    fun hm ↦ hw (hhs hm)
  have haL := C.middle_lower_slopes_ne_of_factor hMA hvars rfl hs h5 hirr hNo (by decide) hd
  have finish (δ : Derivation K (resF (Ideal.span {H})) (resF (Ideal.span {H})))
      (j : Fin 8) (hx : ∀ k, k ≠ j → δ (C.upN P 3 k) = 0)
      (hv : δ (C.upN P 3 j) ≠ 0)
      (hc : ∀ Q : MvPolynomial (Fin 8) K, (7 : Fin 8) ∉ Q.vars →
        δ (C.ψ (rename (faceMap 3) Q)) = 0) :
      splitDet P 6 * pderiv j (splitDet P 2) -
        splitDet P 2 * pderiv j (splitDet P 6) = 0 := by
    have hda : δ (C.aL P 3) = 0 := by
      change δ (C.ψ (lowerA (evalP P) 3)) = 0
      rw [lowerA_eq_rename hMA]
      exact hc _ (notMem_vars_pderiv_of_deg_le_one (hMA 7))
    have hdb : δ (C.ψ (lowerW (evalP P) 9 3)) = 0 := by
      have he : lowerW (evalP P) 9 3 = rename (faceMap 3) (splitDet P 5) :=
        lowerW_eq_rename_splitDet hMA 3 5
      rw [he]
      exact hc _ (notMem_vars_splitDet_seven hMA 5)
    have hda2 : δ (C.aL P 3 ^ 2) = 0 := by
      rw [pow_two, Derivation.leibniz, hda]
      simp
    have hz := ratio_cross_pderiv_zero_of_single δ (C.upN P 3) j
      (splitDet P 2) (splitDet P 6) (C.aL P 3 ^ 2) (C.ψ (lowerW (evalP P) 9 3))
      hx hv (pow_ne_zero 2 (haL 3)) hda2 hdb
      (middle_upperFour_ratio_cross_residue P h hP hMA hvars hGA hs h5 hirr hNo hAll hd hD2 hnot15)
    by_contra hn
    exact (middle_upperFour_seven_ne_residue P h hP hMA hvars hGA hs h5 hirr hNo hAll
      hd hD2 hnot15 hn
      (omit_cross (notMem_vars_splitDet_seven hMA 2)
        (notMem_vars_splitDet_seven hMA 6) j)) hz
  have hfreeD (w : Fin 11) (hw : w ∉ C.h.vars) (hout : outB 3 w = true)
      (Q : MvPolynomial (Fin 8) K) (hQ : (7 : Fin 8) ∉ Q.vars) :
      C.D w (C.ψ (rename (faceMap 3) Q)) = 0 := by
    rw [C.D_psi hw, pderiv_rename_face_out hout hQ, map_zero]
  obtain ⟨hv5, hv6⟩ := middle_private_velocities_ne_of_face_one_active P h hP hMA hvars
    hGA hs h5 hirr hNo hAll hd hD2 hnot15 h1
  have hp := psi_pderiv_ne_zero H (middleFace_active h5)
  let τ := coordinateDeriv H 7 1
  have htX (j : Fin 11) (hj7 : j ≠ 7) (hj1 : j ≠ 1) : τ (C.ψ (X j)) = 0 :=
    (coordinateDeriv_X H 7 1 hp hj7).trans (ite_eq_right hj1)
  have h1H : (1 : Fin 11) ∈ H.vars := by
    rw [vars_rename_inj (faceMap_injective 1)]
    exact mem_image.mpr ⟨1, h1, rfl⟩
  have ht7 : τ (C.ψ (X 7)) ≠ 0 := by
    rw [coordinateDeriv_pivot H 7 1 hp (by decide)]
    exact div_ne_zero (neg_ne_zero.mpr (psi_pderiv_ne_zero H h1H)) hp
  have hA0 := middle_upperOne_slope_ne_residue H hP hMA hvars hGA rfl
    hs h5 hirr hNo hAll hd hD2
  obtain ⟨_, _, a, b, _, _, _, _, ⟨_, he1⟩, ⟨_, he2⟩, _⟩ :=
    middle_paired_roots_of_upperOne_slope_residue H hP hMA hvars hGA rfl hs h5 hirr hNo hd hA0
  have ht1 : τ (C.root P 1) = 0 := by
    apply DerivationAdjoin.zero_on_adjoin τ (s := Set.range C.middleLowerOnePair)
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact htX 2 (by decide) (by decide)
      · exact htX 5 (by decide) (by decide)
    · exact (IntermediateField.mem_adjoin_range_iff K _ _).mpr ⟨a, b, he1⟩
  have ht2 : τ (C.root P 2) = 0 := by
    apply DerivationAdjoin.zero_on_adjoin τ (s := Set.range C.middleLowerTwoPair)
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact htX 3 (by decide) (by decide)
      · exact htX 6 (by decide) (by decide)
    · exact (IntermediateField.mem_adjoin_range_iff K _ _).mpr ⟨a, b, he2⟩
  intro j hj
  simp only [mem_insert, mem_singleton] at hj
  rcases hj with rfl | rfl | rfl
  · refine finish τ 1 ?_ ht7 ?_
    · intro k hk
      fin_cases k
      · exact htX 4 (by decide) (by decide)
      · exact (hk rfl).elim
      · exact htX 9 (by decide) (by decide)
      · exact htX 10 (by decide) (by decide)
      · exact ht1
      · exact ht2
      · exact coordinateDeriv_root_out H 7 1 hp hMA (by decide) (by decide)
      · exact map_zero _
    · intro Q hQ
      rw [coordinateDeriv_psi H 7 1 hp,
        pderiv_rename_face_out (by decide : outB 3 1 = true) hQ,
        pderiv_rename_face_out (by decide : outB 3 7 = true) hQ,
        map_zero, mul_zero, sub_self]
  · refine finish (C.D 5) 4 ?_ hv5 (hfreeD 5 (hf 5 (by decide)) (by decide))
    intro k hk
    fin_cases k
    · exact (C.D_X (hf 5 (by decide)) 4).trans (ite_eq_right (by decide))
    · exact (C.D_X (hf 5 (by decide)) 7).trans (ite_eq_right (by decide))
    · exact (C.D_X (hf 5 (by decide)) 9).trans (ite_eq_right (by decide))
    · exact (C.D_X (hf 5 (by decide)) 10).trans (ite_eq_right (by decide))
    · exact (hk rfl).elim
    · exact C.D_root_out_any hMA (hf 5 (by decide)) (by decide)
    · exact C.D_root_out_any hMA (hf 5 (by decide)) (by decide)
    · exact map_zero _
  · refine finish (C.D 6) 5 ?_ hv6 (hfreeD 6 (hf 6 (by decide)) (by decide))
    intro k hk
    fin_cases k
    · exact (C.D_X (hf 6 (by decide)) 4).trans (ite_eq_right (by decide))
    · exact (C.D_X (hf 6 (by decide)) 7).trans (ite_eq_right (by decide))
    · exact (C.D_X (hf 6 (by decide)) 9).trans (ite_eq_right (by decide))
    · exact (C.D_X (hf 6 (by decide)) 10).trans (ite_eq_right (by decide))
    · exact C.D_root_out_any hMA (hf 6 (by decide)) (by decide)
    · exact (hk rfl).elim
    · exact C.D_root_out_any hMA (hf 6 (by decide)) (by decide)
    · exact map_zero _

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
