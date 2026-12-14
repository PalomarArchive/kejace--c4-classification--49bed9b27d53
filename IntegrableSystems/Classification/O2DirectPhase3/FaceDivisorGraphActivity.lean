/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorGraphTransfer

/-!
# The transferred private graph uses its first input

On the main branch, the lower root has nonzero derivative in its first
private variable because the original factor does not divide D3. The
second private coordinate and the root are therefore independent. A
nonzero graph relation must use the missing first coordinate. This proves
that the actual transferred graph has both its first and output slots active.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open IntegrableSystems.CubeType.O2DirectPhase3.FaceLemmaAux
open IntegrableSystems.CubeType.O2DirectPhase3.DiagTypeAux
open IntegrableSystems.CubeType.O2DirectPhase3.DerivationAdjoin

noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- A nonzero relation on three entries must use the first variable if
its last two entries are algebraically independent. -/
theorem first_mem_vars_of_relation {s t r : L} {η : MvPolynomial (Fin 3) K}
    (hi : AlgebraicIndependent K ![t, r]) (hη : η ≠ 0)
    (he : aeval ![s, t, r] η = 0) : (0 : Fin 3) ∈ η.vars := by
  by_contra h0
  let e : Fin 2 → Fin 3 := ![1, 2]
  have hs : (η.vars : Set (Fin 3)) ⊆ Set.range e := by
    intro i hm
    fin_cases i
    · exact (h0 hm).elim
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  obtain ⟨q, hq⟩ := exists_rename_eq_of_vars_subset_range η e (by decide) hs
  have hv : ![s, t, r] ∘ e = ![t, r] := by
    funext i
    fin_cases i <;> rfl
  rw [← hq, aeval_rename, hv] at he
  have hq0 : q = 0 := hi (by simpa only [map_zero] using he)
  exact hη (by rw [← hq, hq0, map_zero])

namespace Context

variable (C : Context K L) {P h : MvPolynomial (Fin 8) K}

/-- The first private root derivative is nonzero when h does not divide D3. -/
theorem D4_lowerOne_ne [Infinite K] (hMA : PolyMA P)
    (hC : C.h = rename (faceMap 0) h) (hs : h.vars ⊆ {0, 1, 2, 4})
    (ha : C.aL P 1 ≠ 0) (hD3 : ¬ h ∣ splitDet P 3) :
    C.D 4 (C.root P 1) ≠ 0 := by
  have hf : (4 : Fin 11) ∉ C.h.vars := by
    rw [hC]
    exact fun hm ↦ (by decide : (4 : Fin 11) ∉ ({0, 1, 2, 5} : Finset _))
      (firstFace_vars hs hm)
  apply C.D_root_ne hf ha
  have he : lowerW (evalP P) 4 1 = rename (faceMap 1) (splitDet P 3) :=
    lowerW_eq_rename_splitDet hMA 1 3
  rw [he]
  intro hz
  have hd := C.psi_eq_zero.mp hz
  rw [hC, firstFace_rename_eq hs] at hd
  exact hD3 (dvd_of_rename_dvd_rename (faceMap_injective 1) hd)

/-- The second private coordinate and root are independent on the main branch. -/
theorem lowerOne_second_root_independent [Infinite K] [CharZero L]
    (hMA : PolyMA P) (hC : C.h = rename (faceMap 0) h)
    (hs : h.vars ⊆ {0, 1, 2, 4}) (ha : C.aL P 1 ≠ 0)
    (hD3 : ¬ h ∣ splitDet P 3) :
    AlgebraicIndependent K ![C.ψ (X 9), C.root P 1] := by
  have hhs : C.h.vars ⊆ {0, 1, 2, 5} := by rw [hC]; exact firstFace_vars hs
  have hf : ∀ w : Fin 11, w ∉ ({0, 1, 2, 5} : Finset _) → w ∉ C.h.vars :=
    fun _ hw hm ↦ hw (hhs hm)
  let δ : Fin 2 → Derivation K L L := ![C.D 9, C.D 4]
  apply algebraicIndependent_of_tri δ _ [1, 0] (by decide)
    (fun i ↦ by fin_cases i <;> decide)
  simp only [triOK_cons, triOK_nil, List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨C.D4_lowerOne_ne hMA hC hs ha hD3, ?_, ?_, ?_, trivial⟩
  · rintro j rfl
    exact (C.D_X (hf 4 (by decide)) 9).trans (ite_eq_right (by decide))
  · simpa [δ, C.D_X (hf 9 (by decide))] using (one_ne_zero : (1 : L) ≠ 0)
  · intro j hj
    cases hj

/-- The actual reduced private graph uses its first variable. -/
theorem lowerOne_graph_first_active [Infinite K] [CharZero L]
    (hMA : PolyMA P) (hC : C.h = rename (faceMap 0) h)
    (hs : h.vars ⊆ {0, 1, 2, 4}) (ha : C.aL P 1 ≠ 0)
    (hD3 : ¬ h ∣ splitDet P 3)
    {a b : MvPolynomial (Fin 2) K} (hb : b ≠ 0) (hab : IsRelPrime a b)
    (he : C.root P 1 = aeval C.lowerOnePair a / aeval C.lowerOnePair b) :
    (0 : Fin 3) ∈ (RationalGraphThree.graph a b).vars := by
  have hhs : C.h.vars ⊆ {0, 1, 2, 5} := by rw [hC]; exact firstFace_vars hs
  have ht : AlgebraicIndependent K C.lowerOnePair :=
    AlgebraicIndependent.restrictScalars (algebraMap K C.pairCoefficientField).injective
      (C.lowerOnePair_algebraicIndependent hhs)
  have hz := (RationalGraphThree.aeval_vec3_div_eq_zero_iff_graph_dvd
    C.lowerOnePair ht hb hab (RationalGraphThree.graph a b)).mpr (dvd_refl _)
  change aeval ![C.ψ (X 4), C.ψ (X 9),
    aeval C.lowerOnePair a / aeval C.lowerOnePair b] (RationalGraphThree.graph a b) = 0 at hz
  rw [← he] at hz
  exact first_mem_vars_of_relation (C.lowerOne_second_root_independent hMA hC hs ha hD3)
    (RationalGraphThree.irreducible_graph hb hab).ne_zero hz

end Context

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- The actual transferred D5 graph has both its first and output variables active. -/
theorem exists_lowerOne_graph_factor_active (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hd : h ∣ splitDet P 5)
    (hD3 : ¬ h ∣ splitDet P 3) (hnot24 : ¬ h.vars ⊆ {2, 4}) :
    ∃ η : MvPolynomial (Fin 3) K, Irreducible η ∧
      (∀ i, η.degreeOf i ≤ 1) ∧ (0 : Fin 3) ∈ η.vars ∧ η.degreeOf 2 = 1 ∧
      rename ![0, 2, 4] η ∣ splitDet P 5 := by
  let H := rename (faceMap 0) h
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  let C := ofPrime H
  obtain ⟨a, b, hb, _, hcop, _, _, he, hi, hdeg, h2, hdvd⟩ :=
    lowerOne_graph_factor_residue P h hP hMA hvars hGA hs h4 hirr hNo hd hD3 hnot24
  have ha1 := C.lower_slopes_ne_of_factor hMA hvars rfl hs h4 hirr hNo (by decide) hd 1
  exact ⟨RationalGraphThree.graph a b, hi, hdeg,
    C.lowerOne_graph_first_active hMA rfl hs ha1 hD3 hb hcop he, h2, hdvd⟩

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
