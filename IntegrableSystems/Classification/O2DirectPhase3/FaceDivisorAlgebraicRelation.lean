/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorDescentStep

/-!
# An actual polynomial relation for the private lower root

The slice lemma extracts a nonzero relation over `K` among `x4`, `x24`
and `y124` from `D₅(u₄)=0`. The three other relevant upper entries have
a triangular Jacobian over those constants. This implements the relation
extraction in Lemma 4 of the reviewed specialization-descent proof.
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

private theorem tri_sublist {ι : Type*} (δ : ι → Derivation K L L) (g : ι → L)
    {l m : List ι} (h : l.Sublist m) (ht : TriOK δ g m) : TriOK δ g l := by
  induction h with
  | slnil => trivial
  | cons a h ih => exact ih ht.2.2
  | cons_cons a h ih => exact ⟨ht.1, fun j hj ↦ ht.2.1 j (h.subset hj), ih ht.2.2⟩

/-- A nonzero vanishing polynomial with independent remaining entries
forces a nonzero polynomial relation among the three constant entries. -/
theorem exists_relation_of_slice [CharZero L]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (δ : ι → Derivation K L L) (g : ι → L) (t : Fin 3 → ι)
    (ht : Injective t) (l : List ι) (hnd : l.Nodup)
    (htri : TriOK δ g l) (hkill : ∀ i ∈ l, ∀ j, δ i (g (t j)) = 0)
    {Q : MvPolynomial ι K} (hQ : Q ≠ 0)
    (hvars : ∀ k ∈ Q.vars, (∃ j, t j = k) ∨ k ∈ l)
    (hz : aeval g Q = 0) :
    ∃ q : MvPolynomial (Fin 3) K, q ≠ 0 ∧ aeval (g ∘ t) q = 0 := by
  by_contra hno
  have hker : ∀ q : MvPolynomial (Fin 3) K,
      aeval (g ∘ t) q = 0 → (0 : MvPolynomial (Fin 3) K) ∣ q := by
    intro q hq
    apply zero_dvd_iff.mpr
    by_contra hne
    exact hno ⟨q, hne, hq⟩
  have hd := rename_dvd_of_slice δ g ht hker l hkill hnd htri hvars hz
  exact hQ (by simpa only [map_zero, zero_dvd_iff] using hd)

namespace Context

variable (C : Context K L) {P h : MvPolynomial (Fin 8) K}

/-- The `x14` derivative kills the c124 root on the first-face D5 divisor. -/
theorem D7_lowerOne_zero [Infinite K] (hMA : PolyMA P)
    (hC : C.h = rename (faceMap 0) h) (hs : h.vars ⊆ {0, 1, 2, 4})
    (ha : C.aL P 1 ≠ 0) (hd : h ∣ splitDet P 5) :
    C.D 7 (C.root P 1) = 0 := by
  have hf : (7 : Fin 11) ∉ C.h.vars := by
    rw [hC]
    exact fun hv ↦ (by decide : (7 : Fin 11) ∉ ({0, 1, 2, 5} : Finset _))
      (firstFace_vars hs hv)
  have hc1 : C.h = rename (faceMap 1) h := hC.trans (firstFace_rename_eq hs)
  rw [C.D_root hf ha]
  have he : lowerW (evalP P) 7 1 = rename (faceMap 1) (splitDet P 5) :=
    lowerW_eq_rename_splitDet hMA 1 5
  have hz : C.ψ (rename (faceMap 1) (splitDet P 5)) = 0 := by
    apply C.psi_eq_zero.mpr
    rw [hc1]
    exact map_dvd (rename (faceMap 1)) hd
  rw [he, hz, neg_zero, zero_div]

/-- A relation over the original coefficient field for `(x4,x24,y124)`.
No rationality of the face hypersurface or upper-pivot survival is assumed. -/
theorem lowerOne_exists_relation [Infinite K] [CharZero L]
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hC : C.h = rename (faceMap 0) h) (hs : h.vars ⊆ {0, 1, 2, 4})
    (h4 : (4 : Fin 8) ∈ h.vars) (ha : C.aL P 1 ≠ 0)
    (hd : h ∣ splitDet P 5) (hz : aeval (C.upN P 3) (splitDet P 5) = 0) :
    ∃ q : MvPolynomial (Fin 3) K, q ≠ 0 ∧
      aeval ![C.ψ (X 4), C.ψ (X 9), C.root P 1] q = 0 := by
  have hhs : C.h.vars ⊆ {0, 1, 2, 5} := by rw [hC]; exact firstFace_vars hs
  have h5 : (5 : Fin 11) ∈ C.h.vars := by rw [hC]; exact firstFace_active h4
  have hf : ∀ w : Fin 11, w ∉ ({0, 1, 2, 5} : Finset (Fin 11)) → w ∉ C.h.vars :=
    fun _ hw hm ↦ hw (hhs hm)
  let δ : Fin 8 → Derivation K L L := fun k ↦ C.D (upperFourRows k)
  let t : Fin 3 → Fin 8 := ![0, 2, 4]
  have htri : TriOK δ (C.upN P 3) [6, 3, 1] :=
    tri_sublist δ _ (by decide : ([6, 3, 1] : List (Fin 8)).Sublist [5, 6, 3, 2, 1, 0])
      (C.upperFour_tri hP hMA hvars hhs h5)
  have hkill : ∀ i ∈ ([6, 3, 1] : List (Fin 8)), ∀ j,
      δ i (C.upN P 3 (t j)) = 0 := by
    intro i hi j
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    all_goals fin_cases j <;> dsimp [δ, t, upperFourRows, upN, upEnt, upperRaw, upperLow, entN]
    all_goals first
      | exact C.D7_lowerOne_zero hMA hC hs ha hd
      | exact C.D_root_out_any hMA (hf 8 (by decide)) (by decide)
      | exact C.D_root_out_any hMA (hf 10 (by decide)) (by decide)
      | exact (C.D_X (hf 8 (by decide)) _).trans (ite_eq_right (by decide))
      | exact (C.D_X (hf 10 (by decide)) _).trans (ite_eq_right (by decide))
      | exact (C.D_X (hf 7 (by decide)) _).trans (ite_eq_right (by decide))
  have hvarsD : ∀ k ∈ (splitDet P 5).vars, (∃ j, t j = k) ∨ k ∈ [6, 3, 1] := by
    intro k hk
    have hk5 : k ≠ 5 := fun he ↦ notMem_vars_splitDet_self hMA 5 (he ▸ hk)
    have hk7 : k ≠ 7 := fun he ↦ notMem_vars_splitDet_seven hMA 5 (he ▸ hk)
    fin_cases k <;> simp_all [t, Fin.exists_fin_succ]
  obtain ⟨q, hq, he⟩ := exists_relation_of_slice δ (C.upN P 3) t (by decide)
    [6, 3, 1] (by decide) htri hkill
    (splitDet_ne_zero_of_irrFull hP hMA hvars (by decide)) hvarsD hz
  have htuple : C.upN P 3 ∘ t = ![C.ψ (X 4), C.ψ (X 9), C.root P 1] := by
    funext j
    fin_cases j <;> rfl
  exact ⟨q, hq, by rwa [htuple] at he⟩

end Context

variable {K : Type*} [Field K] [CharZero K]

/-- The nonzero relation for the actual first-face residue, with every
slope and moving-entry premise discharged from the polynomial hypotheses. -/
theorem lowerOne_exists_relation_residue (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hd : h ∣ splitDet P 5)
    (hD3 : ¬ h ∣ splitDet P 3) (hnot24 : ¬ h.vars ⊆ {2, 4}) :
    let H := rename (faceMap 0) h
    haveI : (Ideal.span {H}).IsPrime :=
      (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
    let C := ofPrime H
    ∃ q : MvPolynomial (Fin 3) K, q ≠ 0 ∧
      aeval ![C.ψ (X 4), C.ψ (X 9), C.root P 1] q = 0 := by
  intro H
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  intro C
  apply C.lowerOne_exists_relation hP hMA hvars rfl hs h4
    (C.lower_slopes_ne_of_factor hMA hvars rfl hs h4 hirr hNo (by decide) hd 1) hd
  exact splitDet5_upperFour_zero_residue P h hP hMA hvars hGA hs h4 hirr hNo hd hD3 hnot24

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
