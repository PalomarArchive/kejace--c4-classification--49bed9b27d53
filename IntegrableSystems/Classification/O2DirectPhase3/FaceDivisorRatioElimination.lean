/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorPrivateVelocity

/-!
# The three vanishing derivative cross-products for the main E2 ratio

Differentiate the checked upper-to-lower ratio identity in the implicit
x2 direction and the two private directions. The lower expression is
constant in all three directions. Each direction moves a single upper
input with nonzero velocity. The first upper chart then contracts the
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

/-- Differentiate a cross identity whose other pair is constant. -/
theorem ratio_cross_pderiv_zero_of_single {K L : Type*} [Field K] [Field L]
    [Algebra K L] (δ : Derivation K L L) (x : Fin 8 → L) (j : Fin 8)
    (p q : MvPolynomial (Fin 8) K) (a b : L)
    (hx : ∀ k, k ≠ j → δ (x k) = 0) (hv : δ (x j) ≠ 0)
    (ha : a ≠ 0) (hda : δ a = 0) (hdb : δ b = 0)
    (he : aeval x p * a = aeval x q * b) :
    aeval x (q * pderiv j p - p * pderiv j q) = 0 := by
  have hder := congrArg δ he
  rw [Derivation.leibniz, Derivation.leibniz, hda, hdb] at hder
  simp only [smul_eq_mul, mul_zero, zero_add] at hder
  rw [derivation_aeval_of_single δ x j hx,
    derivation_aeval_of_single δ x j hx] at hder
  have hprod : aeval x (q * pderiv j p - p * pderiv j q) * δ (x j) * a = 0 := by
    simp only [map_sub, map_mul]
    linear_combination aeval x q * hder - aeval x (pderiv j q) * δ (x j) * he
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right ha)).resolve_right hv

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

/-- If the main-branch factor uses X2, the D2/D6 derivative
cross-products vanish identically in each excluded slot 1,4,5. -/
theorem main_ratio_cross_derivatives_zero (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 5) (hD3 : ¬ h ∣ splitDet P 3)
    (hnot24 : ¬ h.vars ⊆ {2, 4}) (h2 : (2 : Fin 8) ∈ h.vars) :
    ∀ j ∈ ({1, 4, 5} : Finset (Fin 8)),
      splitDet P 6 * pderiv j (splitDet P 2) -
        splitDet P 2 * pderiv j (splitDet P 6) = 0 := by
  let H := rename (faceMap 0) h
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  let C := ofPrime H
  have hhs : C.h.vars ⊆ {0, 1, 2, 5} := firstFace_vars hs
  have hf (w : Fin 11) (hw : w ∉ ({0, 1, 2, 5} : Finset _)) : w ∉ C.h.vars :=
    fun hm ↦ hw (hhs hm)
  have haL := C.lower_slopes_ne_of_factor hMA hvars rfl hs h4 hirr hNo (by decide) hd
  have finish (δ : Derivation K (resF (Ideal.span {H})) (resF (Ideal.span {H})))
      (j : Fin 8) (hx : ∀ k, k ≠ j → δ (C.upN P 0 k) = 0)
      (hv : δ (C.upN P 0 j) ≠ 0)
      (hc : ∀ Q : MvPolynomial (Fin 8) K, (7 : Fin 8) ∉ Q.vars →
        δ (C.ψ (rename (faceMap 2) Q)) = 0) :
      splitDet P 6 * pderiv j (splitDet P 2) -
        splitDet P 2 * pderiv j (splitDet P 6) = 0 := by
    have hda : δ (C.aL P 2) = 0 := by
      change δ (C.ψ (lowerA (evalP P) 2)) = 0
      rw [lowerA_eq_rename hMA]
      exact hc _ (notMem_vars_pderiv_of_deg_le_one (hMA 7))
    have hdb : δ (C.ψ (lowerW (evalP P) 6 2)) = 0 := by
      have he : lowerW (evalP P) 6 2 = rename (faceMap 2) (splitDet P 4) :=
        lowerW_eq_rename_splitDet hMA 2 4
      rw [he]
      exact hc _ (notMem_vars_splitDet_seven hMA 4)
    have hda2 : δ (C.aL P 2 ^ 2) = 0 := by
      rw [pow_two, Derivation.leibniz, hda]
      simp
    have hz := ratio_cross_pderiv_zero_of_single δ (C.upN P 0) j
      (splitDet P 2) (splitDet P 6) (C.aL P 2 ^ 2) (C.ψ (lowerW (evalP P) 6 2))
      hx hv (pow_ne_zero 2 (haL 2)) hda2 hdb
      (upperOne_ratio_cross_residue P h hP hMA hvars hGA hs h4 hirr hNo hAll hd hD3 hnot24)
    by_contra hn
    exact (upperOne_seven_ne_residue P h hP hMA hvars hGA hs h4 hirr hNo hAll
      hd hD3 hnot24 hn
      (omit_cross (notMem_vars_splitDet_seven hMA 2)
        (notMem_vars_splitDet_seven hMA 6) j)) hz
  have hfreeD (w : Fin 11) (hw : w ∉ C.h.vars) (hout : outB 2 w = true)
      (Q : MvPolynomial (Fin 8) K) (hQ : (7 : Fin 8) ∉ Q.vars) :
      C.D w (C.ψ (rename (faceMap 2) Q)) = 0 := by
    rw [C.D_psi hw, pderiv_rename_face_out hout hQ, map_zero]
  obtain ⟨hv8, hv9⟩ := private_velocities_ne_of_face_two_active P h hP hMA hvars
    hGA hs h4 hirr hNo hAll hd hD3 hnot24 h2
  let τ := coordinateDeriv H 5 2
  have hp := psi_pderiv_ne_zero H (firstFace_active h4)
  have htX (j : Fin 11) (hj5 : j ≠ 5) (hj2 : j ≠ 2) : τ (C.ψ (X j)) = 0 :=
    (coordinateDeriv_X H 5 2 hp hj5).trans (ite_eq_right hj2)
  have h2H : (2 : Fin 11) ∈ H.vars := by
    rw [vars_rename_inj (faceMap_injective 0)]
    exact mem_image.mpr ⟨2, h2, rfl⟩
  have ht5 : τ (C.ψ (X 5)) ≠ 0 := by
    rw [coordinateDeriv_pivot H 5 2 hp (by decide)]
    exact div_ne_zero (neg_ne_zero.mpr (psi_pderiv_ne_zero H h2H)) hp
  obtain ⟨a, b, _, _, _, _, _, _, hr0, hr1, _⟩ :=
    paired_private_roots_residue P h hP hMA hvars hGA hs h4 hirr hNo hd hD3 hnot24
  have ht0 : τ (C.root P 0) = 0 := by
    apply DerivationAdjoin.zero_on_adjoin τ (s := Set.range C.lowerZeroPair)
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact htX 3 (by decide) (by decide)
      · exact htX 8 (by decide) (by decide)
    · exact (IntermediateField.mem_adjoin_range_iff K _ _).mpr ⟨a, b, hr0⟩
  have ht1 : τ (C.root P 1) = 0 := by
    apply DerivationAdjoin.zero_on_adjoin τ (s := Set.range C.lowerOnePair)
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact htX 4 (by decide) (by decide)
      · exact htX 9 (by decide) (by decide)
    · exact (IntermediateField.mem_adjoin_range_iff K _ _).mpr ⟨a, b, hr1⟩
  intro j hj
  simp only [mem_insert, mem_singleton] at hj
  rcases hj with rfl | rfl | rfl
  · refine finish τ 1 ?_ ht5 ?_
    · intro k hk
      fin_cases k
      · exact htX 1 (by decide) (by decide)
      · exact (hk rfl).elim
      · exact htX 6 (by decide) (by decide)
      · exact htX 7 (by decide) (by decide)
      · exact ht0
      · exact ht1
      · exact coordinateDeriv_root_out H 5 2 hp hMA (by decide) (by decide)
      · exact map_zero _
    · intro Q hQ
      rw [coordinateDeriv_psi H 5 2 hp,
        pderiv_rename_face_out (by decide : outB 2 2 = true) hQ,
        pderiv_rename_face_out (by decide : outB 2 5 = true) hQ,
        map_zero, mul_zero, sub_self]
  · refine finish (C.D 8) 4 ?_ hv8 (hfreeD 8 (hf 8 (by decide)) (by decide))
    intro k hk
    fin_cases k
    · exact (C.D_X (hf 8 (by decide)) 1).trans (ite_eq_right (by decide))
    · exact (C.D_X (hf 8 (by decide)) 5).trans (ite_eq_right (by decide))
    · exact (C.D_X (hf 8 (by decide)) 6).trans (ite_eq_right (by decide))
    · exact (C.D_X (hf 8 (by decide)) 7).trans (ite_eq_right (by decide))
    · exact (hk rfl).elim
    · exact C.D_root_out_any hMA (hf 8 (by decide)) (by decide)
    · exact C.D_root_out_any hMA (hf 8 (by decide)) (by decide)
    · exact map_zero _
  · refine finish (C.D 9) 5 ?_ hv9 (hfreeD 9 (hf 9 (by decide)) (by decide))
    intro k hk
    fin_cases k
    · exact (C.D_X (hf 9 (by decide)) 1).trans (ite_eq_right (by decide))
    · exact (C.D_X (hf 9 (by decide)) 5).trans (ite_eq_right (by decide))
    · exact (C.D_X (hf 9 (by decide)) 6).trans (ite_eq_right (by decide))
    · exact (C.D_X (hf 9 (by decide)) 7).trans (ite_eq_right (by decide))
    · exact C.D_root_out_any hMA (hf 9 (by decide)) (by decide)
    · exact (hk rfl).elim
    · exact C.D_root_out_any hMA (hf 9 (by decide)) (by decide)
    · exact map_zero _

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
