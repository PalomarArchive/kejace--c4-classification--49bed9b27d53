/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceLemmaSteps

/-!
# O2 Direct-Proof Phase 3 — `FaceLemmaE7`: the E2 step (Corollary 6′ of draft 1)

Modulo the prime `hh = h(v₁₂₃)`, the entries `x₄, x₁₄, x₂₄, x₃₄, y_{M'}, y_{M''}` of the upper cube
`up-4` (all but the slot `t'` of `y_{L2}`) are algebraically independent over `K`, so
`D_{t'}(u₄) ≢ 0 mod hh` (`e7_ne_zero`). The Jacobian is triangular for the derivations
`∂_{x₄}, ∂_{x₁₄}, ∂_{x₂₄}, ∂_{x₃₄}` and the tangential derivations
`δ_{p,q} = h_p ∂_q − h_q ∂_p` (`p, q` the coordinates of `M` at its slots `s, 4`); its two pivots are
nonzero unless `hh` lies on a face or an E2 escape holds (`e2_of_dvd`).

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

/-- The tangential derivation `δ_{p,q} = h_p ∂_q − h_q ∂_p`; it kills `h`. -/
def tanDer (hh : MvPolynomial (Fin 11) K) (p q : Fin 11) :
    Derivation K (MvPolynomial (Fin 11) K) (MvPolynomial (Fin 11) K) :=
  pderiv p hh • pderiv q - pderiv q hh • pderiv p

theorem tanDer_apply (hh : MvPolynomial (Fin 11) K) (p q : Fin 11) (r : MvPolynomial (Fin 11) K) :
    tanDer hh p q r = pderiv p hh * pderiv q r - pderiv q hh * pderiv p r := rfl

theorem tanDer_self (hh : MvPolynomial (Fin 11) K) (p q : Fin 11) : tanDer hh p q hh = 0 := by
  rw [tanDer_apply]; ring

/-- `δ_{p,q}` of the solved vertex of `M`: the numerator is `h_p W_q − h_q W_p`. -/
theorem tanDer_wronskian (hh : MvPolynomial (Fin 11) K) (p q : Fin 11)
    (A B : MvPolynomial (Fin 11) K) :
    A * tanDer hh p q B - B * tanDer hh p q A =
      pderiv p hh * (A * pderiv q B - B * pderiv q A) -
        pderiv q hh * (A * pderiv p B - B * pderiv p A) := by
  simp only [tanDer_apply]; ring

/-- The pivot of a tangential derivation on a solved lower vertex: nonzero unless `hh` is free of
`p, q`, lies on the face `{0,1,2,4}` of `M`, or an E2 escape holds. -/
theorem tanDer_yhat_ne_zero [CharZero K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hD4 : splitDet P 4 ≠ 0) {h : MvPolynomial (Fin 8) K}
    (hpr : Prime (rename (faceMap 0) h)) [(Ideal.span {rename (faceMap 0) h}).IsPrime]
    (M : Fin 4) (s : Fin 8)
    (hA : lowerA (evalP P) M ∉ Ideal.span {rename (faceMap 0) h})
    (hfree : ∀ t ∈ ({3, 5, 6} : Finset (Fin 8)), faceMap M t ∉ (rename (faceMap 0) h).vars)
    (hE2 : ¬ ∃ nΦ dΦ : MvPolynomial (Fin 4) K, dΦ ≠ 0 ∧
      splitDet P s * rename face12LoMap dΦ = splitDet P 4 * rename face12LoMap nΦ)
    (hface : ¬ h.vars ⊆ slotsIn (faceMap M) {0, 1, 2, 4})
    (hpq : ¬ h.vars ⊆ univ.filter fun t ↦ faceMap 0 t ≠ faceMap M s ∧ faceMap 0 t ≠ faceMap M 4)
    (h7 : (7 : Fin 8) ∉ h.vars) :
    LD (rename (faceMap 0) h) (tanDer (rename (faceMap 0) h) (faceMap M s) (faceMap M 4))
        (tanDer_self _ _ _) (resL _ (yhat P (Ideal.span {rename (faceMap 0) h}) M)) ≠ 0 := by
  set hh := rename (faceMap 0) h
  have hA' : psi (Ideal.span {hh}) (lowerA (evalP P) M) ≠ 0 := (psi_ne_zero_iff _).mpr hA
  rw [LD_yhat _ _ hA]
  refine div_ne_zero (neg_ne_zero.mpr ?_) (pow_ne_zero 2 hA')
  rw [← map_mul, ← map_mul, ← map_sub, Ne, psi_eq_zero_iff, mem_span_iff_dvd, tanDer_wronskian]
  intro hd
  have hW : ∀ t : Fin 8, lowerA (evalP P) M * pderiv (faceMap M t) (lowerB (evalP P) M) -
      lowerB (evalP P) M * pderiv (faceMap M t) (lowerA (evalP P) M) =
        rename (faceMap M) (splitDet P t) := fun t ↦ lowerW_eq_rename_splitDet hMA M t
  rw [hW, hW] at hd
  rcases e2_of_dvd hMA hD4 hpr M s hfree hd with ⟨hp0, hq0⟩ | hsub | hesc
  · apply hpq
    intro t ht
    have hmem : faceMap 0 t ∈ hh.vars := by
      rw [vars_rename_inj (faceMap_injective 0)]; exact Finset.mem_image_of_mem _ ht
    refine Finset.mem_filter.mpr ⟨mem_univ _, fun he ↦ ?_, fun he ↦ ?_⟩
    · exact notMem_vars_of_pderiv_eq_zero hp0 (he ▸ hmem)
    · exact notMem_vars_of_pderiv_eq_zero hq0 (he ▸ hmem)
  · apply hface
    intro t ht
    have hmem : faceMap 0 t ∈ hh.vars := by
      rw [vars_rename_inj (faceMap_injective 0)]; exact Finset.mem_image_of_mem _ ht
    obtain ⟨t', ht', he⟩ := Finset.mem_image.mp (hsub hmem)
    exact Finset.mem_filter.mpr ⟨mem_univ _, fun e ↦ h7 (e ▸ ht), t', ht', he⟩
  · exact hE2 hesc

private theorem upPt_raw_eq {P : MvPolynomial (Fin 8) K} {I : Ideal (MvPolynomial (Fin 11) K)}
    [I.IsPrime] (i : Fin 4) (k : Fin 8) (hk : k.val < 4) :
    resL I (upPt P I i k) = psi I (X (upperRaw i ⟨k.val, hk⟩)) := by
  have := resL_upPt_raw (P := P) (I := I) i ⟨k.val, hk⟩
  exact this

private theorem upPt_low_eq {P : MvPolynomial (Fin 8) K} {I : Ideal (MvPolynomial (Fin 11) K)}
    [I.IsPrime] (i : Fin 4) (k : Fin 3) :
    resL I (upPt P I i ⟨4 + k.val, by omega⟩) = resL I (yhat P I (upperLow i k)) :=
  resL_upPt_low i k

/-- **Corollary 6′ of draft 1**: `D_{t'}(u₄) ≢ 0` modulo `hh`. -/
theorem e7_ne_zero [CharZero K] {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
    (hMA : PolyMA P) (hvars : P.vars = Finset.univ) {h : MvPolynomial (Fin 8) K}
    (hpr : Prime (rename (faceMap 0) h)) [(Ideal.span {rename (faceMap 0) h}).IsPrime]
    (h7 : (7 : Fin 8) ∉ h.vars) (k4 k₁ k₂ : Fin 3) (s₁ s₂ : Fin 8)
    (hS : ∀ k : Fin 8, k ≠ ⟨4 + k4.val, by omega⟩ → k ≠ 7 →
      k.val < 4 ∨ k = ⟨4 + k₁.val, by omega⟩ ∨ k = ⟨4 + k₂.val, by omega⟩)
    (h12 : k₁ ≠ k₂) (h14 : k₁ ≠ k4) (h24 : k₂ ≠ k4)
    (hraw : ∀ s : Fin 4, ∀ t : Fin 8, faceMap 0 t = upperRaw 3 s → t = 7)
    (hpq_raw : ∀ s : Fin 4, upperRaw 3 s ≠ faceMap (upperLow 3 k₁) s₁ ∧
      upperRaw 3 s ≠ faceMap (upperLow 3 k₁) 4 ∧ upperRaw 3 s ≠ faceMap (upperLow 3 k₂) s₂ ∧
      upperRaw 3 s ≠ faceMap (upperLow 3 k₂) 4)
    (hpq₁₂ : ∀ t, t ≠ 7 → faceMap (upperLow 3 k₂) t ≠ faceMap (upperLow 3 k₁) s₁ ∧
      faceMap (upperLow 3 k₂) t ≠ faceMap (upperLow 3 k₁) 4)
    (hpq₂₁ : ∀ t, t ≠ 7 → faceMap (upperLow 3 k₁) t ≠ faceMap (upperLow 3 k₂) s₂ ∧
      faceMap (upperLow 3 k₁) t ≠ faceMap (upperLow 3 k₂) 4)
    (hfree₁ : ∀ t ∈ ({3, 5, 6} : Finset (Fin 8)), ∀ t0 : Fin 8,
      faceMap 0 t0 = faceMap (upperLow 3 k₁) t → t0 = 7)
    (hfree₂ : ∀ t ∈ ({3, 5, 6} : Finset (Fin 8)), ∀ t0 : Fin 8,
      faceMap 0 t0 = faceMap (upperLow 3 k₂) t → t0 = 7)
    (hA₁ : lowerA (evalP P) (upperLow 3 k₁) ∉ Ideal.span {rename (faceMap 0) h})
    (hA₂ : lowerA (evalP P) (upperLow 3 k₂) ∉ Ideal.span {rename (faceMap 0) h})
    (hE2₁ : ¬ ∃ nΦ dΦ : MvPolynomial (Fin 4) K, dΦ ≠ 0 ∧
      splitDet P s₁ * rename face12LoMap dΦ = splitDet P 4 * rename face12LoMap nΦ)
    (hE2₂ : ¬ ∃ nΦ dΦ : MvPolynomial (Fin 4) K, dΦ ≠ 0 ∧
      splitDet P s₂ * rename face12LoMap dΦ = splitDet P 4 * rename face12LoMap nΦ)
    (hface₁ : ¬ h.vars ⊆ slotsIn (faceMap (upperLow 3 k₁)) {0, 1, 2, 4})
    (hface₂ : ¬ h.vars ⊆ slotsIn (faceMap (upperLow 3 k₂)) {0, 1, 2, 4})
    (hpq₁ : ¬ h.vars ⊆ univ.filter fun t ↦ faceMap 0 t ≠ faceMap (upperLow 3 k₁) s₁ ∧
      faceMap 0 t ≠ faceMap (upperLow 3 k₁) 4)
    (hpq₂ : ¬ h.vars ⊆ univ.filter fun t ↦ faceMap 0 t ≠ faceMap (upperLow 3 k₂) s₂ ∧
      faceMap 0 t ≠ faceMap (upperLow 3 k₂) 4) :
    resL _ (aeval (upPt P (Ideal.span {rename (faceMap 0) h}) 3)
      (splitDet P ⟨4 + k4.val, by omega⟩)) ≠ 0 := by
  classical
  set hh := rename (faceMap 0) h with hhdef
  set I := Ideal.span {hh}
  have hD4 : splitDet P 4 ≠ 0 := splitDet_ne_zero_of_irrFull hirr hMA hvars (by decide)
  have hw : ∀ s : Fin 4, pderiv (upperRaw 3 s) hh = 0 := fun s ↦
    pderiv_eq_zero_of_notMem_vars (notMem_vars_hh (hraw s) h7)
  have hfr₁ : ∀ t ∈ ({3, 5, 6} : Finset (Fin 8)), faceMap (upperLow 3 k₁) t ∉ hh.vars :=
    fun t ht ↦ notMem_vars_hh (hfree₁ t ht) h7
  have hfr₂ : ∀ t ∈ ({3, 5, 6} : Finset (Fin 8)), faceMap (upperLow 3 k₂) t ∉ hh.vars :=
    fun t ht ↦ notMem_vars_hh (hfree₂ t ht) h7
  set M₁ := upperLow 3 k₁
  set M₂ := upperLow 3 k₂
  set D₁ := tanDer hh (faceMap M₁ s₁) (faceMap M₁ 4)
  set D₂ := tanDer hh (faceMap M₂ s₂) (faceMap M₂ 4)
  let δs : Fin 6 → Derivation K (resF I) (resF I) := fun i ↦
    if hi : i.val < 4 then LD hh (pderiv (upperRaw 3 ⟨i.val, hi⟩)) (hw _)
    else if i.val = 4 then LD hh D₁ (tanDer_self _ _ _) else LD hh D₂ (tanDer_self _ _ _)
  have hδr : ∀ (i : Fin 6) (hi : i.val < 4),
      δs i = LD hh (pderiv (upperRaw 3 ⟨i.val, hi⟩)) (hw _) := fun i hi ↦ by
    simp only [δs, dif_pos hi]
  have hδ4 : δs 4 = LD hh D₁ (tanDer_self _ _ _) := rfl
  have hδ5 : δs 5 = LD hh D₂ (tanDer_self _ _ _) := rfl
  let g : Fin 8 → resF I := fun k ↦ resL I (upPt P I 3 k)
  set a : Fin 8 := ⟨4 + k₁.val, by omega⟩
  set b : Fin 8 := ⟨4 + k₂.val, by omega⟩
  set S : Finset (Fin 8) := (univ.erase ⟨4 + k4.val, by omega⟩).erase 7
  set Rs : Finset (Fin 8) := univ.filter fun k ↦ k.val < 4
  have hga : g a = resL I (yhat P I M₁) := upPt_low_eq 3 k₁
  have hgb : g b = resL I (yhat P I M₂) := upPt_low_eq 3 k₂
  have hgr : ∀ k (hk : k.val < 4), g k = psi I (X (upperRaw 3 ⟨k.val, hk⟩)) :=
    fun k hk ↦ upPt_raw_eq 3 k hk
  -- tangential derivations on the other cube and on raw coordinates
  have hA7 : (7 : Fin 8) ∉ (pderiv 7 P).vars := notMem_vars_pderiv_of_deg_le_one (hMA 7)
  have hB7 : (7 : Fin 8) ∉ (evalVarZero 7 P).vars := notMem_vars_evalVarZero 7 P
  have hD₁A₂ : D₁ (lowerA (evalP P) M₂) = 0 := by
    rw [tanDer_apply, lowerA_eq_rename hMA, pderiv_rename_eq_zero7 hA7 (fun t ht ↦ (hpq₁₂ t ht).1),
      pderiv_rename_eq_zero7 hA7 (fun t ht ↦ (hpq₁₂ t ht).2)]; ring
  have hD₁B₂ : D₁ (lowerB (evalP P) M₂) = 0 := by
    rw [tanDer_apply, lowerB_eq_rename hMA, pderiv_rename_eq_zero7 hB7 (fun t ht ↦ (hpq₁₂ t ht).1),
      pderiv_rename_eq_zero7 hB7 (fun t ht ↦ (hpq₁₂ t ht).2)]; ring
  have hD₂A₁ : D₂ (lowerA (evalP P) M₁) = 0 := by
    rw [tanDer_apply, lowerA_eq_rename hMA, pderiv_rename_eq_zero7 hA7 (fun t ht ↦ (hpq₂₁ t ht).1),
      pderiv_rename_eq_zero7 hA7 (fun t ht ↦ (hpq₂₁ t ht).2)]; ring
  have hD₂B₁ : D₂ (lowerB (evalP P) M₁) = 0 := by
    rw [tanDer_apply, lowerB_eq_rename hMA, pderiv_rename_eq_zero7 hB7 (fun t ht ↦ (hpq₂₁ t ht).1),
      pderiv_rename_eq_zero7 hB7 (fun t ht ↦ (hpq₂₁ t ht).2)]; ring
  have hDraw : ∀ (D : Derivation K (MvPolynomial (Fin 11) K) (MvPolynomial (Fin 11) K))
      (hD : D hh = 0) (p q : Fin 11), D = tanDer hh p q → ∀ s : Fin 4, upperRaw 3 s ≠ p →
        upperRaw 3 s ≠ q → LD hh D hD (psi I (X (upperRaw 3 s))) = 0 := by
    intro D hD p q hDe s hp hq
    rw [LD_psi, hDe, tanDer_apply, pderiv_X, pderiv_X, Pi.single_apply, Pi.single_apply,
      if_neg hp, if_neg hq]
    simp
  have hnd := tri_nondeg δs g S Rs a b (fun k ↦ ⟨k.val % 6, Nat.mod_lt _ (by norm_num)⟩) 4 5
    (fun k hk ↦ by
      have hk' := Finset.mem_erase.mp hk
      have hk'' := Finset.mem_erase.mp hk'.2
      rcases hS k hk''.1 hk'.1 with h | h | h
      · exact Or.inl (Finset.mem_filter.mpr ⟨mem_univ _, h⟩)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h))
    (by simp [Rs, a]) (by simp [Rs, b])
    (fun h ↦ h12 (Fin.ext (by have := congrArg Fin.val h; simp [a, b] at this; omega)))
    (fun k hk hka ↦ by
      have hk' := Finset.mem_erase.mp hk
      have hk'' := Finset.mem_erase.mp hk'.2
      rcases hS k hk''.1 hk'.1 with h | h | h
      · rw [hgr k h, hδ4]
        exact hDraw _ _ _ _ rfl _ (hpq_raw _).1 (hpq_raw _).2.1
      · exact absurd h hka
      · rw [h, hgb, hδ4]; exact LD_yhat_eq_zero _ _ hD₁A₂ hD₁B₂)
    (by
      rw [hga, hδ4]
      exact tanDer_yhat_ne_zero hMA hD4 hpr M₁ s₁ hA₁ hfr₁ hE2₁ hface₁ hpq₁ h7)
    (fun k hk hkb ↦ by
      have hk' := Finset.mem_erase.mp hk
      have hk'' := Finset.mem_erase.mp hk'.2
      rcases hS k hk''.1 hk'.1 with h | h | h
      · rw [hgr k h, hδ5]
        exact hDraw _ _ _ _ rfl _ (hpq_raw _).2.2.1 (hpq_raw _).2.2.2
      · rw [h, hga, hδ5]; exact LD_yhat_eq_zero _ _ hD₂A₁ hD₂B₁
      · exact absurd h hkb)
    (by
      rw [hgb, hδ5]
      exact tanDer_yhat_ne_zero hMA hD4 hpr M₂ s₂ hA₂ hfr₂ hE2₂ hface₂ hpq₂ h7)
    (fun k hk ↦ by
      have hk4 : k.val < 4 := (Finset.mem_filter.mp hk).2
      have hmod : k.val % 6 < 4 := by omega
      rw [hgr k hk4, hδr _ hmod, LD_psi_X]
      have : (⟨k.val % 6, hmod⟩ : Fin 4) = ⟨k.val, hk4⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [this, if_pos rfl]; exact one_ne_zero)
    (fun k hk k' _ hk' hkk' ↦ by
      have hk4 : k.val < 4 := (Finset.mem_filter.mp hk).2
      have hk'4 : k'.val < 4 := (Finset.mem_filter.mp hk').2
      have hmod : k.val % 6 < 4 := by omega
      rw [hgr k' hk'4, hδr _ hmod, LD_psi_X, if_neg]
      intro he
      have := upperRaw_injective 3 he
      apply hkk'
      have hv := congrArg Fin.val this
      simp only at hv
      rw [Nat.mod_eq_of_lt (by omega)] at hv
      exact Fin.ext hv)
  intro h0
  let κ : K →+* constSubring δs :=
    (algebraMap K (resF I)).codRestrict _ (algebraMap_mem_constSubring δs)
  have hκ : (constSubring δs).subtype.comp κ = algebraMap K (resF I) := rfl
  have hvarsS : (map κ (splitDet P ⟨4 + k4.val, by omega⟩)).vars ⊆ S := by
    refine (vars_map _ _).trans fun t ht ↦ ?_
    refine Finset.mem_erase.mpr ⟨fun h ↦ notMem_vars_splitDet_seven hMA _ (h ▸ ht),
      Finset.mem_erase.mpr ⟨fun h ↦ notMem_vars_splitDet_self hMA _ (h ▸ ht), mem_univ _⟩⟩
  have heval : eval₂ (constSubring δs).subtype g (map κ (splitDet P ⟨4 + k4.val, by omega⟩)) =
      0 := by
    rw [eval₂_map, hκ, ← h0, resL_aeval_upPt]
    rfl
  haveI : CharZero (resF I) := charZero_of_injective_algebraMap (algebraMap K (resF I)).injective
  have hz := jacobian_criterion δs g S hnd _ hvarsS heval
  have hinj : Injective (map (σ := Fin 8) κ) := map_injective _ κ.injective
  exact splitDet_ne_zero_of_irrFull hirr hMA hvars (j := ⟨4 + k4.val, by omega⟩)
    (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)
    (hinj (by rw [hz, map_zero]))

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceLemmaAux
