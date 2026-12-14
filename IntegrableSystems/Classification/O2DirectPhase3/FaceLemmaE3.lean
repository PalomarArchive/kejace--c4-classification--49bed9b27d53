/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceLemmaE7

/-!
# O2 Direct-Proof Phase 3 — `FaceLemmaE3`: the E3 step (Lemma 7 of draft 1)

Modulo the prime `hh = h(v₁₂₃)`, the cleared upper slope `N = A(u_c) A₁₂₃` of the upper cube `c` does
not vanish unless `E3Face4 P` holds or `h` lies on `Π_j` or on a face (`n_ne_zero`).

Proof: `N = α a₀(u_c) − β a₁(u_c)` with `A = a₀ + a₁ X₄`, `α = A₁₂₃`, `β = B₁₂₃` (not both `0`
modulo `hh`). The entries `x_{c4}, y_{m5}, y_{m6}` of `u_c` are algebraically independent over the
constants of `∂_{x_{c4}}, ∂_{w5}, ∂_{w6}` (triangular Jacobian, pivots `D_σ(v_m) ≢ 0`), so
`α a₀ = β a₁` holds as polynomials in the slots `3, 5, 6` after substituting `π` for the slots
`0, 1, 2`. Then the Wronskians `Δ_{4s}(A) = a₀ ∂_s a₁ − a₁ ∂_s a₀` (`s = 3, 5, 6`) vanish after the
substitution, and evaluating at further free coordinates shows `Δ_{4s}(A) = 0` (`h ⊄ Π_j`):
`E3Face4 P`. This replaces the coefficient extraction of the paper.

Dependency discipline: ZERO import of `CubeTypeO2MainProof*`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob*`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceLemmaAux

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open O2MainConditional O2Thm5Statement O2ListLevelTwist ParityPencil FirstOrderStarCycle

noncomputable section

variable {K : Type*} [Field K]

theorem pderiv_rename_eq_zero' {f : Fin 8 → Fin 11} {w : Fin 11} {Q : MvPolynomial (Fin 8) K}
    (hw : ∀ t ∈ Q.vars, f t ≠ w) : pderiv w (rename f Q) = 0 := by
  refine pderiv_eq_zero_of_notMem_vars fun hm ↦ ?_
  obtain ⟨t, ht, he⟩ := mem_vars_rename f Q hm
  exact hw t ht he

theorem vars_pairDet_subset {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (s : Fin 8) :
    ∀ t ∈ (pairDet 4 s (pderiv 7 P)).vars, t ≠ 4 ∧ t ≠ 7 := by
  have hA7 : (7 : Fin 8) ∉ (pderiv 7 P).vars := notMem_vars_pderiv_of_deg_le_one (hMA 7)
  have hAdeg : (pderiv 7 P).degreeOf 4 ≤ 1 := (degreeOf_pderiv_le_self 7 4 P).trans (hMA 4)
  have h0 : ∀ t ∈ (evalVarZero 4 (pderiv 7 P)).vars, t ≠ 4 ∧ t ≠ 7 := by
    intro t ht
    refine ⟨?_, ?_⟩
    · rintro rfl; exact notMem_vars_evalVarZero 4 _ ht
    · rintro rfl; exact hA7 (vars_evalVarZero_subset 4 _ ht)
  have h1 : ∀ t ∈ (pderiv 4 (pderiv 7 P)).vars, t ≠ 4 ∧ t ≠ 7 := by
    intro t ht
    refine ⟨?_, ?_⟩
    · rintro rfl; exact notMem_vars_pderiv_of_deg_le_one hAdeg ht
    · rintro rfl; exact hA7 (vars_pderiv_subset 4 _ ht)
  intro t ht
  unfold pairDet at ht
  rcases Finset.mem_union.mp (vars_sub_subset (p := _ * _) (q := _ * _) ht) with h | h
  · rcases Finset.mem_union.mp (vars_mul _ _ h) with h' | h'
    · exact h0 t h'
    · exact h1 t (vars_pderiv_subset' _ _ h')
  · rcases Finset.mem_union.mp (vars_mul _ _ h) with h' | h'
    · exact h1 t h'
    · exact h0 t (vars_pderiv_subset' _ _ h')

/-- **Lemma 7 of draft 1**: the cleared upper slope is nonzero modulo `hh`. -/
theorem n_ne_zero [CharZero K] {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
    (hMA : PolyMA P) (hvars : P.vars = Finset.univ) {h : MvPolynomial (Fin 8) K}
    [(Ideal.span {rename (faceMap 0) h}).IsPrime]
    (h7 : (7 : Fin 8) ∉ h.vars) (ic : Fin 4) (w₅ w₆ : Fin 11) (σ₅ σ₆ : Fin 8)
    (ρ : Fin 8 → Fin 11) (hρ : Injective ρ)
    (hAB : ¬ (lowerA (evalP P) 0 ∈ Ideal.span {rename (faceMap 0) h} ∧
      lowerB (evalP P) 0 ∈ Ideal.span {rename (faceMap 0) h}))
    (hxc : ∀ t : Fin 8, faceMap 0 t = upperRaw ic 3 → t = 7)
    (hw₅ : ∀ t : Fin 8, faceMap 0 t = w₅ → t = 7) (hw₆ : ∀ t : Fin 8, faceMap 0 t = w₆ → t = 7)
    (hraw : ∀ s : Fin 4, s.val < 3 →
      upperRaw ic s ≠ upperRaw ic 3 ∧ upperRaw ic s ≠ w₅ ∧ upperRaw ic s ≠ w₆)
    (hxw₅ : upperRaw ic 3 ≠ w₅) (hxw₆ : upperRaw ic 3 ≠ w₆)
    (hw₅₆ : ∀ t, faceMap (upperLow ic 2) t ≠ w₅) (hw₆₅ : ∀ t, faceMap (upperLow ic 1) t ≠ w₆)
    (hσ₅7 : σ₅ ≠ 7) (hσ₆7 : σ₆ ≠ 7) (hσ₅ : faceMap (upperLow ic 1) σ₅ = w₅) (hσ₆ : faceMap (upperLow ic 2) σ₆ = w₆)
    (hA₅ : lowerA (evalP P) (upperLow ic 1) ∉ Ideal.span {rename (faceMap 0) h})
    (hA₆ : lowerA (evalP P) (upperLow ic 2) ∉ Ideal.span {rename (faceMap 0) h})
    (hface₅ : ¬ h.vars ⊆ slotsIn (faceMap (upperLow ic 1)) ((univ.erase σ₅).erase 7))
    (hface₆ : ¬ h.vars ⊆ slotsIn (faceMap (upperLow ic 2)) ((univ.erase σ₆).erase 7))
    (hρraw : ∀ s : Fin 4, s.val < 3 → ρ ⟨s.val, by omega⟩ = upperRaw ic s)
    (hPi : ¬ h.vars ⊆ slotsIn ρ {0, 1, 2, 3, 5, 6})
    (hE3 : ¬ E3Face4 P) :
    resL _ (clearedA P (Ideal.span {rename (faceMap 0) h}) ic ⟨4 + (0 : Fin 3).val, by omega⟩ 0)
      ≠ 0 := by
  classical
  set hh := rename (faceMap 0) h with hhdef
  set I := Ideal.span {hh}
  set m₅ := upperLow ic 1
  set m₆ := upperLow ic 2
  set xc := upperRaw ic 3
  have hfree : ∀ u : Fin 11, (∀ t : Fin 8, faceMap 0 t = u → t = 7) → pderiv u hh = 0 :=
    fun u hu ↦ pderiv_eq_zero_of_notMem_vars (notMem_vars_hh hu h7)
  let δs : Fin 3 → Derivation K (resF I) (resF I) :=
    ![LD hh (pderiv xc) (hfree _ hxc), LD hh (pderiv w₅) (hfree _ hw₅),
      LD hh (pderiv w₆) (hfree _ hw₆)]
  -- derivations of lower-cube-123 polynomials vanish
  have h123 : ∀ i : Fin 3, ∀ Q : MvPolynomial (Fin 8) K, (7 : Fin 8) ∉ Q.vars →
      δs i (psi I (rename (faceMap 0) Q)) = 0 := by
    intro i Q hQ
    have hu : ∀ u : Fin 11, (∀ t : Fin 8, faceMap 0 t = u → t = 7) →
        pderiv u (rename (faceMap 0) Q) = 0 := fun u hu ↦
      pderiv_rename_eq_zero' fun t ht he ↦ hQ (hu t he ▸ ht)
    fin_cases i
    · change LD hh (pderiv xc) (hfree _ hxc) _ = 0; rw [LD_psi, hu _ hxc, map_zero]
    · change LD hh (pderiv w₅) (hfree _ hw₅) _ = 0; rw [LD_psi, hu _ hw₅, map_zero]
    · change LD hh (pderiv w₆) (hfree _ hw₆) _ = 0; rw [LD_psi, hu _ hw₆, map_zero]
  have hA7 : (7 : Fin 8) ∉ (pderiv 7 P).vars := notMem_vars_pderiv_of_deg_le_one (hMA 7)
  have hB7 : (7 : Fin 8) ∉ (evalVarZero 7 P).vars := notMem_vars_evalVarZero 7 P
  have hαc : ∀ i, δs i (psi I (lowerA (evalP P) 0)) = 0 := fun i ↦ by
    rw [lowerA_eq_rename hMA]; exact h123 i _ hA7
  have hβc : ∀ i, δs i (psi I (lowerB (evalP P) 0)) = 0 := fun i ↦ by
    rw [lowerB_eq_rename hMA]; exact h123 i _ hB7
  -- the point
  let g : Fin 8 → resF I := update (fun k ↦ resL I (upPt P I ic k)) 4 0
  set S : Finset (Fin 8) := {3, 5, 6}
  have hgr : ∀ k : Fin 8, (hk : k.val < 4) → g k = psi I (X (upperRaw ic ⟨k.val, hk⟩)) := by
    intro k hk
    have hk4 : k ≠ 4 := fun h ↦ by rw [h] at hk; simp at hk
    simp only [g, update_of_ne hk4]
    exact resL_upPt_raw (P := P) (I := I) ic ⟨k.val, hk⟩
  have hg5 : g 5 = resL I (yhat P I m₅) := by
    simp only [g, update_of_ne (show (5 : Fin 8) ≠ 4 by decide)]
    exact resL_upPt_low (P := P) (I := I) ic 1
  have hg6 : g 6 = resL I (yhat P I m₆) := by
    simp only [g, update_of_ne (show (6 : Fin 8) ≠ 4 by decide)]
    exact resL_upPt_low (P := P) (I := I) ic 2
  have hgc : ∀ s ∉ S, ∀ i, δs i (g s) = 0 := by
    intro s hs i
    by_cases hs4 : s = 4
    · subst hs4
      rw [show g 4 = 0 from update_self _ _ _, map_zero]
    by_cases hs7 : s = 7
    · subst hs7
      rw [show g 7 = resL I (upPt P I ic 7) from update_of_ne (by decide) _ _, upPt_seven,
        map_zero, map_zero]
    have hs3 : s.val < 3 := by
      have hs' : s ≠ 3 ∧ s ≠ 5 ∧ s ≠ 6 := by simpa [S] using hs
      have e3 : s.val ≠ 3 := fun e ↦ hs'.1 (Fin.ext e)
      have e5 : s.val ≠ 5 := fun e ↦ hs'.2.1 (Fin.ext e)
      have e6 : s.val ≠ 6 := fun e ↦ hs'.2.2 (Fin.ext e)
      have e4 : s.val ≠ 4 := fun e ↦ hs4 (Fin.ext e)
      have e7 : s.val ≠ 7 := fun e ↦ hs7 (Fin.ext e)
      have := s.isLt
      omega
    rw [hgr s (by omega)]
    obtain ⟨h1, h2, h3⟩ := hraw ⟨s.val, by omega⟩ hs3
    fin_cases i
    · change LD hh (pderiv xc) (hfree _ hxc) _ = 0; rw [LD_psi_X, if_neg h1]
    · change LD hh (pderiv w₅) (hfree _ hw₅) _ = 0; rw [LD_psi_X, if_neg h2]
    · change LD hh (pderiv w₆) (hfree _ hw₆) _ = 0; rw [LD_psi_X, if_neg h3]
  -- the Jacobian
  have hm5x : ∀ (w : Fin 11), (∀ t, faceMap m₆ t ≠ w) →
      (pderiv w) (lowerA (evalP P) m₆) = 0 ∧ (pderiv w) (lowerB (evalP P) m₆) = 0 := fun w hw ↦
    ⟨by rw [lowerA_eq_rename hMA]; exact pderiv_rename_eq_zero hw _,
      by rw [lowerB_eq_rename hMA]; exact pderiv_rename_eq_zero hw _⟩
  have hm6x : ∀ (w : Fin 11), (∀ t, faceMap m₅ t ≠ w) →
      (pderiv w) (lowerA (evalP P) m₅) = 0 ∧ (pderiv w) (lowerB (evalP P) m₅) = 0 := fun w hw ↦
    ⟨by rw [lowerA_eq_rename hMA]; exact pderiv_rename_eq_zero hw _,
      by rw [lowerB_eq_rename hMA]; exact pderiv_rename_eq_zero hw _⟩
  have hpiv : ∀ (m : Fin 4) (σ : Fin 8) (w : Fin 11) (hw : pderiv w hh = 0),
      σ ≠ 7 → faceMap m σ = w → lowerA (evalP P) m ∉ I →
      ¬ h.vars ⊆ slotsIn (faceMap m) ((univ.erase σ).erase 7) →
      LD hh (pderiv w) hw (resL I (yhat P I m)) ≠ 0 := by
    intro m σ w hw hσ7 hσ hA hface
    have hA' : psi I (lowerA (evalP P) m) ≠ 0 := (psi_ne_zero_iff _).mpr hA
    rw [LD_yhat _ _ hA]
    refine div_ne_zero (neg_ne_zero.mpr ?_) (pow_ne_zero 2 hA')
    have hW := lowerW_eq_rename_splitDet hMA m σ
    rw [lowerW, hσ] at hW
    rw [← map_mul, ← map_mul, ← map_sub, hW, Ne, psi_eq_zero_iff, mem_span_iff_dvd]
    intro hd
    exact hface (vars_subset_slotsIn (faceMap_injective m) h7
      (splitDet_ne_zero_of_irrFull hirr hMA hvars hσ7)
      (fun t ht ↦ Finset.mem_erase.mpr ⟨fun h ↦ notMem_vars_splitDet_seven hMA _ (h ▸ ht),
        Finset.mem_erase.mpr ⟨fun h ↦ notMem_vars_splitDet_self hMA _ (h ▸ ht), mem_univ _⟩⟩) hd)
  have hδ0 : δs 0 = LD hh (pderiv xc) (hfree _ hxc) := rfl
  have hδ1 : δs 1 = LD hh (pderiv w₅) (hfree _ hw₅) := rfl
  have hδ2 : δs 2 = LD hh (pderiv w₆) (hfree _ hw₆) := rfl
  have hg3 : g 3 = psi I (X xc) := hgr 3 (by decide)
  have hnd := tri_nondeg δs g S {3} 5 6 (fun _ ↦ 0) 1 2
    (by
      intro k hk; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl <;> simp)
    (by decide) (by decide) (by decide)
    (fun k hk hk5 ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl
      · rw [hg3, hδ1, LD_psi_X, if_neg hxw₅]
      · exact absurd rfl hk5
      · rw [hg6, hδ1]; exact LD_yhat_eq_zero _ _ (hm5x w₅ hw₅₆).1 (hm5x w₅ hw₅₆).2)
    (by rw [hg5, hδ1]; exact hpiv m₅ σ₅ w₅ _ hσ₅7 hσ₅ hA₅ hface₅)
    (fun k hk hk6 ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl
      · rw [hg3, hδ2, LD_psi_X, if_neg hxw₆]
      · rw [hg5, hδ2]; exact LD_yhat_eq_zero _ _ (hm6x w₆ hw₆₅).1 (hm6x w₆ hw₆₅).2
      · exact absurd rfl hk6)
    (by rw [hg6, hδ2]; exact hpiv m₆ σ₆ w₆ _ hσ₆7 hσ₆ hA₆ hface₆)
    (fun k hk ↦ by
      rw [Finset.mem_singleton] at hk; subst hk
      rw [hg3, hδ0, LD_psi_X, if_pos rfl]; exact one_ne_zero)
    (fun k hk k' _ hk' hkk' ↦ by
      rw [Finset.mem_singleton] at hk hk'; exact absurd (hk'.trans hk.symm) hkk')
  intro h0
  haveI : CharZero (resF I) := charZero_of_injective_algebraMap (algebraMap K (resF I)).injective
  let κ : K →+* constSubring δs :=
    (algebraMap K (resF I)).codRestrict _ (algebraMap_mem_constSubring δs)
  have hκ : (constSubring δs).subtype.comp κ = algebraMap K (resF I) := rfl
  let α₀ : constSubring δs := ⟨psi I (lowerA (evalP P) 0), hαc⟩
  let β₀ : constSubring δs := ⟨psi I (lowerB (evalP P) 0), hβc⟩
  have hαβ : α₀ ≠ 0 ∨ β₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hAB
    refine ⟨(psi_eq_zero_iff I).mp ?_, (psi_eq_zero_iff I).mp ?_⟩
    · exact congrArg Subtype.val hcon.1
    · exact congrArg Subtype.val hcon.2
  set a₀ := evalVarZero 4 (pderiv 7 P)
  set a₁ := pderiv 4 (pderiv 7 P)
  have hAdeg : (pderiv 7 P).degreeOf 4 ≤ 1 := (degreeOf_pderiv_le_self 7 4 P).trans (hMA 4)
  have hg_a : ∀ Q : MvPolynomial (Fin 8) K, (4 : Fin 8) ∉ Q.vars →
      aeval g Q = aeval (resL I ∘ upPt P I ic) Q := fun Q hQ ↦
    aeval_congr_vars fun t ht ↦ by
      have ht4 : t ≠ 4 := fun e ↦ hQ (e ▸ ht)
      simp only [g, update_of_ne ht4, comp_apply]
  let Ψ : MvPolynomial (Fin 8) (constSubring δs) := C α₀ * map κ a₀ - C β₀ * map κ a₁
  have heval : eval₂ (constSubring δs).subtype g Ψ = 0 := by
    simp only [Ψ, eval₂_sub, eval₂_mul, eval₂_C, eval₂_map, hκ]
    change psi I (lowerA (evalP P) 0) * aeval g a₀ - psi I (lowerB (evalP P) 0) * aeval g a₁ = 0
    rw [hg_a _ (notMem_vars_evalVarZero 4 _),
      hg_a _ (notMem_vars_pderiv_of_deg_le_one hAdeg)]
    rw [clearedA, map_sub, map_mul, map_mul, resL_aeval_upPt, resL_aeval_upPt, resL_algebraMap,
      resL_algebraMap] at h0
    have e4 : (⟨4 + (0 : Fin 3).val, by omega⟩ : Fin 8) = 4 := rfl
    rw [e4] at h0
    linear_combination h0
  have hΨ := constSubst_eq_zero_of_eval δs g S hgc hnd Ψ heval
  apply hE3
  intro s hs
  have hW := constSubst_wronskian_eq_zero δs g S hgc hs α₀ β₀ hαβ (map κ a₀) (map κ a₁) hΨ
  have hWe : map κ a₀ * pderiv s (map κ a₁) - map κ a₁ * pderiv s (map κ a₀) =
      map κ (pairDet 4 s (pderiv 7 P)) := by
    simp only [pairDet, map_sub, map_mul, pderiv_map, a₀, a₁]
  rw [hWe] at hW
  set W := pairDet 4 s (pderiv 7 P)
  have hev := congrArg (eval₂ (constSubring δs).subtype fun t ↦ psi I (X (ρ t))) hW
  rw [eval₂_constSubst, eval₂_zero, eval₂_map, hκ] at hev
  have hev' : psi I (rename ρ W) = 0 := by
    rw [psi_rename]
    rw [← hev]
    refine aeval_congr_vars fun t ht ↦ ?_
    obtain ⟨ht4, ht7⟩ := vars_pairDet_subset hMA s t ht
    by_cases htS : t ∈ S
    · rw [if_pos htS]
    · rw [if_neg htS]
      have hs3 : t.val < 3 := by
        have hs' : t ≠ 3 ∧ t ≠ 5 ∧ t ≠ 6 := by simpa [S] using htS
        have e3 : t.val ≠ 3 := fun e ↦ hs'.1 (Fin.ext e)
        have e5 : t.val ≠ 5 := fun e ↦ hs'.2.1 (Fin.ext e)
        have e6 : t.val ≠ 6 := fun e ↦ hs'.2.2 (Fin.ext e)
        have e4 : t.val ≠ 4 := fun e ↦ ht4 (Fin.ext e)
        have e7 : t.val ≠ 7 := fun e ↦ ht7 (Fin.ext e)
        have := t.isLt
        omega
      rw [hgr t (by omega), ← hρraw ⟨t.val, by omega⟩ hs3]
  by_contra hW0
  apply hPi
  refine vars_subset_slotsIn hρ h7 hW0 (fun t ht ↦ ?_)
    (mem_span_iff_dvd hh |>.mp ((psi_eq_zero_iff I).mp hev'))
  obtain ⟨ht4, ht7⟩ := vars_pairDet_subset hMA s t ht
  have key : ∀ t : Fin 8, t ≠ 4 → t ≠ 7 → t ∈ ({0, 1, 2, 3, 5, 6} : Finset (Fin 8)) := by decide
  exact key t ht4 ht7

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceLemmaAux
