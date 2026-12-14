/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.BranchBFactor
public import IntegrableSystems.Classification.O2DirectPhase3.MobiusGraphFactor
public import IntegrableSystems.Classification.O2DirectPhase3.FixedGraphDeterminants

/-!
# Diagonal factors from paired-diagonal vanishing

If a nonzero factor of D4 vanishes under X2=X1 and X6=X5, face-supported
factorization supplies an irreducible factor with the same vanishing. The
restriction is injective on the two remaining admissible faces. On the common
or private triple it instead gives X1-X2 or X5-X6 divisibility. Thus paired
vanishing of an irreducible full-support multiaffine rule with face-supported
split determinants gives an actual C4/P4 diagonal-type witness.

This is the support argument of Theorem 6 of the reviewed fixed-graph
reflection round, draft 1, applied directly to D4. No fixed normal form,
agreement or characteristic-zero assumption is needed in this final algebra.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FixedGraphDiagonal

open Function Finset MvPolynomial O2Direct
open O2MainConditional O2Thm5Statement O2ListLevelTwist ParityPencil

noncomputable section
variable {K : Type*} [Field K]

def diagMap : Fin 8 → Fin 8 := ![0,1,1,3,4,5,5,7]

theorem exists_factor_on_diagonal {Q : MvPolynomial (Fin 8) K}
    (hQ : Q ≠ 0) (hz : rename diagMap Q = 0) :
    ∃ f, Irreducible f ∧ f ∣ Q ∧ rename diagMap f = 0 := by
  induction Q using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hQ rfl).elim
  | unit u hu =>
      exact (hu.map (rename diagMap).toMonoidHom).ne_zero hz |>.elim
  | mul a i ha hi ih =>
      rw [map_mul] at hz
      rcases mul_eq_zero.mp hz with h | h
      · exact ⟨i, hi, dvd_mul_right i a, h⟩
      · obtain ⟨f, hf, hfa, hfr⟩ := ih ha h
        exact ⟨f, hf, hfa.trans (dvd_mul_left a i), hfr⟩

theorem sub_dvd_restriction_difference (i j : Fin 8) (Q : MvPolynomial (Fin 8) K) :
    X j - X i ∣ Q - rename (update id j i) Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
      simpa only [map_add, add_sub_add_comm] using dvd_add hp hq
  | mul_X p k hp =>
      have hx : (X j - X i : MvPolynomial (Fin 8) K) ∣ X k - X (update id j i k) := by
        by_cases hk : k = j
        · subst k; simp
        · simp [update_of_ne hk]
      have hd := dvd_add (dvd_mul_of_dvd_left hp (X k))
        (dvd_mul_of_dvd_right hx (rename (update id j i) p))
      convert hd using 1
      simp only [map_mul, rename_X]
      ring

theorem sub_dvd_of_restriction_zero (i j : Fin 8) {Q : MvPolynomial (Fin 8) K}
    (hz : rename (update id j i) Q = 0) : X j - X i ∣ Q := by
  simpa only [hz, sub_zero] using sub_dvd_restriction_difference i j Q

private theorem rename_eq_on_vars {Q : MvPolynomial (Fin 8) K} {s t : Fin 8 → Fin 8}
    (h : ∀ k ∈ Q.vars, s k = t k) : rename s Q = rename t Q := by
  refine hom_congr_vars (f₁ := (rename s).toRingHom) (f₂ := (rename t).toRingHom)
    (RingHom.ext fun c ↦ by simp) ?_ rfl
  intro k hk _
  simp [h k hk]

theorem diagonal_of_common {f : MvPolynomial (Fin 8) K}
    (hs : f.vars ⊆ {0,1,2}) (hz : rename diagMap f = 0) : X 1 - X 2 ∣ f := by
  have he : rename (update id 2 1) f = rename diagMap f := by
    apply rename_eq_on_vars
    exact fun k hk ↦ (by decide : ∀ k ∈ ({0,1,2} : Finset (Fin 8)),
      update id 2 1 k = diagMap k) k (hs hk)
  have hd := sub_dvd_of_restriction_zero 1 2 (he.trans hz)
  have hn : -(X 2 - X 1 : MvPolynomial (Fin 8) K) ∣ f := neg_dvd.mpr hd
  simpa only [neg_sub] using hn

theorem diagonal_of_private {f : MvPolynomial (Fin 8) K}
    (hs : f.vars ⊆ {3,5,6}) (hz : rename diagMap f = 0) : X 5 - X 6 ∣ f := by
  have he : rename (update id 6 5) f = rename diagMap f := by
    apply rename_eq_on_vars
    exact fun k hk ↦ (by decide : ∀ k ∈ ({3,5,6} : Finset (Fin 8)),
      update id 6 5 k = diagMap k) k (hs hk)
  have hd := sub_dvd_of_restriction_zero 5 6 (he.trans hz)
  have hn : -(X 6 - X 5 : MvPolynomial (Fin 8) K) ∣ f := neg_dvd.mpr hd
  simpa only [neg_sub] using hn

theorem rename_ne_of_left_face {f : MvPolynomial (Fin 8) K}
    (hf : f ≠ 0) (hs : f.vars ⊆ {0,1,3,5}) : rename diagMap f ≠ 0 := by
  have he : rename diagMap f = f := calc
    _ = rename id f := rename_eq_on_vars fun k hk ↦
      (by decide : ∀ k ∈ ({0,1,3,5} : Finset (Fin 8)), diagMap k = id k) k (hs hk)
    _ = f := by simp
  rwa [he]

theorem rename_ne_of_right_face {f : MvPolynomial (Fin 8) K}
    (hf : f ≠ 0) (hs : f.vars ⊆ {0,2,3,6}) : rename diagMap f ≠ 0 := by
  let b : Fin 8 → Fin 8 := ![0,2,2,3,4,6,6,7]
  have he : rename (b ∘ diagMap) f = f := calc
    _ = rename id f := rename_eq_on_vars fun k hk ↦
      (by decide : ∀ k ∈ ({0,2,3,6} : Finset (Fin 8)), (b ∘ diagMap) k = id k) k (hs hk)
    _ = f := by simp
  intro hz
  apply hf
  calc
    f = rename (b ∘ diagMap) f := he.symm
    _ = rename b (rename diagMap f) := (rename_rename diagMap b f).symm
    _ = 0 := by rw [hz, map_zero]

theorem diagonal_dvd_of_supported_factor {P Q : MvPolynomial (Fin 8) K}
    (hQ : Q ≠ 0) (hd : Q ∣ splitDet P 4) (hFS : FaceSupportedSplitDets P)
    (hz : rename diagMap Q = 0) :
    X 1 - X 2 ∣ splitDet P 4 ∨ X 5 - X 6 ∣ splitDet P 4 := by
  obtain ⟨f, hfi, hfQ, hfz⟩ := exists_factor_on_diagonal hQ hz
  have hfd := hfQ.trans hd
  obtain ⟨S, hS, hs⟩ := hFS 4 (by decide) f hfi hfd
  simp only [faceSets, mem_insert, mem_singleton] at hS
  rcases hS with rfl | rfl | rfl | rfl
  · exact Or.inl ((diagonal_of_common hs hfz).trans hfd)
  · exact Or.inr ((diagonal_of_private hs hfz).trans hfd)
  · exact (rename_ne_of_left_face hfi.ne_zero hs hfz).elim
  · exact (rename_ne_of_right_face hfi.ne_zero hs hfz).elim

theorem diagTypeFactor_of_diagonal_dvd {P : MvPolynomial (Fin 8) K}
    (hd : X 1 - X 2 ∣ splitDet P 4 ∨ X 5 - X 6 ∣ splitDet P 4) :
    DiagTypeFactor P := by
  let g : K × K × K × K := (1,0,0,1)
  have hg : gdet g ≠ 0 := by simp [g, gdet]
  let η : MvPolynomial (Fin 3) K := MobiusGraphFactor.mobGraphGen g 2 1
  have hi : Irreducible η := MobiusGraphFactor.irreducible_mobGraphGen hg (by decide)
  have hv : η.vars = {2,1} := MobiusGraphFactor.vars_mobGraphGen hg (by decide)
  refine ⟨η, hi, ?_, ?_, ?_⟩
  · rw [hv]; decide
  · rw [hv]; decide
  · rcases hd with hc | hp
    · apply Or.inl
      simpa [η, g, MobiusGraphFactor.mobGraphGen, tC4] using hc
    · apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl
      simpa [η, g, MobiusGraphFactor.mobGraphGen, tP4] using hp

theorem diagonal_dvd_of_paired_vanish {P : MvPolynomial (Fin 8) K}
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hFS : FaceSupportedSplitDets P) (hz : rename diagMap P = 0) :
    X 1 - X 2 ∣ splitDet P 4 ∨ X 5 - X 6 ∣ splitDet P 4 := by
  exact diagonal_dvd_of_supported_factor
    (splitDet_ne_zero_of_irrFull hP hMA hvars (by decide : (4 : Fin 8) ≠ 7))
    dvd_rfl hFS (FixedGraphDeterminants.diag_splitDet_four_eq_zero hMA hz)

theorem diagTypeFactor_of_paired_vanish {P : MvPolynomial (Fin 8) K}
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hFS : FaceSupportedSplitDets P) (hz : rename diagMap P = 0) : DiagTypeFactor P :=
  diagTypeFactor_of_diagonal_dvd (diagonal_dvd_of_paired_vanish hP hMA hvars hFS hz)

end
end IntegrableSystems.CubeType.O2DirectPhase3.FixedGraphDiagonal
