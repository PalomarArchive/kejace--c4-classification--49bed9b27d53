module

public import IntegrableSystems.Classification.CubeTypeO2Thm12PairECoef
public import IntegrableSystems.Classification.CubeTypeO2Thm12PairLevel

/-!
# Theorem 10 (e): agreement of a stage-frame pair with the candidates (ticket O2F-23)

`StageData` pairs of the class `(1, 1)` with the five `G₅` pivots of `G5PivE` zero:

* `agreeE_pos` (`β = c 33 ≠ 0`): up to size `3`, the lower part has the coefficients of `Rb β` and the
  upper part those of its `G₅`-image `cubePull (Rb β) (upLift (mobL (sE β)))`, `sE β = (0,0,0,0,−β)`;
* `agreeE_zero` (`c 129 = 0`): up to size `4`, both parts have the coefficients of `oddP cZe σ`,
  `σ² = −c 7`.

Also `stage_existsE` (the stage frame of a pair in the form (N) at `(1, 1)` with the pivots of
`G5PivE` zero) and `pair_transport4` (rigidity in the original frame from agreement up to size `4`).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm12PairEAgree

open Function Finset MvPolynomial JetCert TropicalCross
open O2MainConditional O2Thm5Segre O2Thm5Cases O2Thm5Family O2Thm5Normal O2Thm5Ident
  O2Thm5Statement O2Thm5KernelBridge O2Thm5SignCase O2Thm5ParamRig O2SepIrr O2PairTower
  O2Thm12Pair O2Thm12 O2Thm12Rigidity O2Thm12PairParam O2Thm12PairGauge O2Thm12PairRig
  O2Thm12PairA O2Thm12PairStage QuarticBinomials O2Thm12PairSign O2Thm12PairEGauge
  O2Thm12PairESub O2Thm12PairEStage O2Thm5CaseE O2Thm12Stage O2Thm12PairECoef O2Thm12PairLevel

set_option maxRecDepth 100000

noncomputable section

variable {K : Type*} [Field K]

/-! ## `G₅` images of the candidate -/

theorem cfMV_single7 (P : MvPolynomial (Fin 8) K) (t : K) (T : Finset (Fin 8)) :
    cfMV (fun v ↦ if v = 7 then t else 0) P T =
      cf P T + if 7 ∈ T then t * cf P (T.erase 7) else 0 := by
  by_cases h7 : 7 ∈ T
  · rw [if_pos h7, cfMV, Finset.sum_eq_add_of_mem T (T.erase 7) (Finset.mem_powerset.mpr le_rfl)
      (Finset.mem_powerset.mpr (Finset.erase_subset _ _)) (Finset.erase_ne_self.mpr h7).symm]
    · have e : T \ T.erase 7 = {7} := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, hx'⟩
          by_contra hne
          exact hx' ⟨hne, hx⟩
        · rintro rfl
          exact ⟨h7, fun h ↦ h.1 rfl⟩
      rw [Finset.sdiff_self, e]
      simp
    · intro S hS hne
      have hST : S ⊆ T := Finset.mem_powerset.mp hS
      obtain ⟨v, hv, hv7⟩ : ∃ v, v ∈ T \ S ∧ v ≠ 7 := by
        by_contra hcon
        simp only [not_exists, not_and, not_not] at hcon
        obtain ⟨u, hu⟩ : (T \ S).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty, Ne, Finset.sdiff_eq_empty_iff_subset]
          intro h
          exact hne.1 (Finset.Subset.antisymm hST h)
        have hu7 : u = 7 := hcon u hu
        subst hu7
        apply hne.2
        ext x
        simp only [Finset.mem_erase]
        constructor
        · intro hx
          exact ⟨fun h ↦ (Finset.mem_sdiff.mp hu).2 (h ▸ hx), hST hx⟩
        · rintro ⟨hx7, hxT⟩
          by_contra hxS
          exact hx7 (hcon x (Finset.mem_sdiff.mpr ⟨hxT, hxS⟩))
      rw [Finset.prod_eq_zero hv (by simp [hv7]), zero_mul]
  · rw [if_neg h7, add_zero, cfMV, Finset.sum_eq_single T]
    · rw [Finset.sdiff_self]; simp
    · intro S hS hne
      obtain ⟨v, hv⟩ : (T \ S).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty, Ne, Finset.sdiff_eq_empty_iff_subset]
        intro h
        exact hne (Finset.Subset.antisymm (Finset.mem_powerset.mp hS) h)
      have hv7 : v ≠ 7 := fun e ↦ h7 (e ▸ (Finset.mem_sdiff.mp hv).1)
      rw [Finset.prod_eq_zero hv (by simp [hv7]), zero_mul]
    · intro h; exact absurd (Finset.mem_powerset.mpr le_rfl) h

/-- The `G₅` parameters of the candidate `Rb β`. -/
def sE (β : K) : Fin 5 → K := ![0, 0, 0, 0, -β]

theorem cf_lo_sE [Infinite K] (β : K) (P : MvPolynomial (Fin 8) K) (T : Finset (Fin 8)) :
    cf (cubePull P (loLift (mobL (sE β)))) T = cf P T := by
  have : (fun v ↦ sE β (lvLo v)) = fun v ↦ if v = 7 then (0 : K) else 0 := by
    funext v; fin_cases v <;> simp [sE, lvLo]
  rw [loLift_mobL]
  show cf (mobV (fun v ↦ sE β (lvLo v)) P) T = _
  rw [coeff_mobV, this, cfMV_single7]
  simp

theorem cf_up_sE [Infinite K] (β : K) (P : MvPolynomial (Fin 8) K) (T : Finset (Fin 8)) :
    cf (cubePull P (upLift (mobL (sE β)))) T =
      cf P T + if 7 ∈ T then (-β) * cf P (T.erase 7) else 0 := by
  have : (fun v ↦ sE β (lvUp v)) = fun v ↦ if v = 7 then -β else 0 := by
    funext v; fin_cases v <;> simp [sE, lvUp]
  rw [upLift_mobL]
  show cf (mobV (fun v ↦ sE β (lvUp v)) P) T = _
  rw [coeff_mobV, this, cfMV_single7]

/-- The tables of stages 1 and 3. -/
theorem tab_eval {Plo Pup : MvPolynomial (Fin 8) K}
    (T1 : ∀ p ∈ M1M1M1S1.tblOut, FPoly.eval p.2 (cfOf2 Plo Pup) = cfOf2 Plo Pup p.1)
    (T3 : ∀ p ∈ M1M1M1S3.tblOut, FPoly.eval p.2 (cfOf2 Plo Pup) = cfOf2 Plo Pup p.1) :
    ∀ p ∈ Tab, FPoly.eval p.2 (cfOf2 Plo Pup) = cfOf2 Plo Pup p.1 := fun p hp ↦ by
  rcases List.mem_append.mp hp with hp | hp
  · exact T1 p hp
  · exact T3 p hp

/-- **Agreement in the branch `β ≠ 0`** (`β = c 33`). -/
theorem agreeE_pos [Infinite K] [CharZero K] {Plo Pup : MvPolynomial (Fin 8) K}
    (h : StageData M1M1M1S1.cZ Plo Pup) (hp : G5PivE Plo Pup) {β : K}
    (hb : cfOf2 Plo Pup 33 = β) (hβ : β ≠ 0)
    (T : Finset (Fin 8)) (hT : T.card ≤ 3) :
    cf Plo T = cf (cubePull (Rb β) (loLift (mobL (sE β)))) T ∧
      cf Pup T = cf (cubePull (Rb β) (upLift (mobL (sE β)))) T := by
  subst hb
  obtain ⟨T1, e5, e9, e18, e65, e33, T3, b0, b1, -⟩ :=
    chainE h.hl h.hu h.hT h.h0l h.h0u h.hgl h.hgu hp
  have gl : ∀ v, grad Plo 0 v = (cZe v : K) := h.hgl
  have gu : ∀ v, grad Pup 0 v = (cZe v : K) := h.hgu
  set c := cfOf2 Plo Pup with hc
  have hc129 : c 129 = -c 33 := by linear_combination e33
  have hc129' : c 129 ≠ 0 := by rw [hc129]; exact neg_ne_zero.mpr hβ
  have hc7 : c 7 = 0 := (mul_eq_zero.mp b0).resolve_right hc129'
  have hc19 : c 19 = 0 := (mul_eq_zero.mp b1).resolve_right hc129'
  have hρ : ∀ n, c n = FPoly.eval (ρp n) c := by
    intro n
    unfold ρp
    split_ifs with h1 h2
    · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [e5, e9, e18, e65, hc7, hc19]
    · subst h2
      simp [FPoly.eval, FMono.eval, hc129]
    · simp
  have T13 := tab_eval T1 T3
  rw [cf_lo_sE, cf_up_sE]
  interval_cases hc' : T.card
  · obtain rfl := Finset.card_eq_zero.mp hc'
    simp [cf_empty_of_zero h.hl h.h0l, cf_empty_of_zero h.hu h.h0u, cf_Rb_empty]
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc'
    refine ⟨?_, ?_⟩
    · rw [cf, ← grad_zero_eq_coeff, gl, cf_Rb_single]
    · rw [cf, ← grad_zero_eq_coeff, gu, cf_Rb_single]
      split_ifs with h7
      · rw [Finset.mem_singleton] at h7
        subst h7
        simp [cf_Rb_empty]
      · simp
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ((ksOk2.2.1 T).mpr hc')
    have hl' := List.mem_append_left ks3 hl
    obtain ⟨a1, a2⟩ := cf_eq_eval_subst T13 hl'
    refine ⟨?_, ?_⟩
    · rw [a1, eval_eq_eval_norm_sub ρp hρ, chk_lo l hl', FPoly.eval_norm, eval_candF_eq]
    · rw [a2, eval_eq_eval_norm_sub ρp hρ, chk_up l hl', FPoly.eval_norm, eval_upF]
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ((ksOk3.2.1 T).mpr hc')
    have hl' := List.mem_append_right ks2 hl
    obtain ⟨a1, a2⟩ := cf_eq_eval_subst T13 hl'
    refine ⟨?_, ?_⟩
    · rw [a1, eval_eq_eval_norm_sub ρp hρ, chk_lo l hl', FPoly.eval_norm, eval_candF_eq]
    · rw [a2, eval_eq_eval_norm_sub ρp hρ, chk_up l hl', FPoly.eval_norm, eval_upF]

/-- The coefficients of size `4` are the table entries. -/
theorem cf_eq_eval_subst4 {tbl : List (ℕ × FPoly)} {Plo Pup : MvPolynomial (Fin 8) K}
    (htbl : ∀ p ∈ tbl, FPoly.eval p.2 (cfOf2 Plo Pup) = cfOf2 Plo Pup p.1) {l : List (Fin 8)}
    (hl : l ∈ ks4) :
    cf Plo l.toFinset = FPoly.eval (subst tbl l) (cfOf2 Plo Pup) ∧
      cf Pup l.toFinset = FPoly.eval (substU tbl l) (cfOf2 Plo Pup) := by
  have hdec : decodeSet (code l) = l.toFinset := (ksOk4.2.2 l hl).2.2
  have hlt : code l < 256 := code_ks4_lt l hl
  refine ⟨?_, ?_⟩
  · rw [eval_subst htbl, cfOf2_lo _ _ hlt, cfOf, hdec]
  · rw [eval_substU htbl, cfOf2_up, cfOf, hdec]

/-- **Agreement in the branch `β = 0`**: both parts have the coefficients of `oddP cZe σ` up to
size `4`. -/
theorem agreeE_zero [Infinite K] [CharZero K] {Plo Pup : MvPolynomial (Fin 8) K}
    (h : StageData M1M1M1S1.cZ Plo Pup) (hp : G5PivE Plo Pup) (hβ : cfOf2 Plo Pup 129 = 0)
    {σ : K} (hσ : σ ^ 2 = ((cZe 0 * cZe 1 * cZe 2 : ℤ) : K) * cfOf2 Plo Pup 7)
    (T : Finset (Fin 8)) (hT : T.card ≤ 4) :
    cf Plo T = oddCoef cZe σ T ∧ cf Pup T = oddCoef cZe σ T := by
  obtain ⟨T1, e5, e9, e18, e65, e33, T3, b0, b1, z⟩ :=
    chainE h.hl h.hu h.hT h.h0l h.h0u h.hgl h.hgu hp
  obtain ⟨T5, w⟩ := z hβ
  have gl : ∀ v, grad Plo 0 v = (cZe v : K) := h.hgl
  have gu : ∀ v, grad Pup 0 v = (cZe v : K) := h.hgu
  set c := cfOf2 Plo Pup with hc
  have hc33 : c 33 = 0 := by linear_combination e33 - hβ
  have hc19 : c 19 = -c 7 := by linear_combination w
  have hρ : ∀ n, c n = FPoly.eval (ρz n) c := by
    intro n
    unfold ρz
    split_ifs with h1 h2
    · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [e5, e9, e18, e65, hc33, hβ]
    · subst h2
      simp [FPoly.eval, FMono.eval, hc19]
    · simp
  have T13 := tab_eval T1 T3
  have T135 : ∀ p ∈ Tab ++ M1M1M1S5.tblOut, FPoly.eval p.2 c = c p.1 := fun p hp ↦ by
    rcases List.mem_append.mp hp with hp | hp
    · exact T13 p hp
    · exact T5 p hp
  interval_cases hc' : T.card
  · obtain rfl := Finset.card_eq_zero.mp hc'
    rw [cf_empty_of_zero h.hl h.h0l, cf_empty_of_zero h.hu h.h0u]
    simp [oddCoef]
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc'
    rw [cf, cf, ← grad_zero_eq_coeff, ← grad_zero_eq_coeff, gl, gu]
    simp [oddCoef]
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ((ksOk2.2.1 T).mpr hc')
    have hl' := List.mem_append_left ks3 hl
    obtain ⟨a1, a2⟩ := cf_eq_eval_subst T13 hl'
    obtain ⟨s1, s2⟩ := chk_z2 l hl
    rw [a1, a2, eval_eq_eval_norm_sub ρz hρ, s1, eval_eq_eval_norm_sub ρz hρ (substU Tab l), s2]
    simp [oddCoef, hc', FPoly.eval]
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ((ksOk3.2.1 T).mpr hc')
    have hl' := List.mem_append_right ks2 hl
    obtain ⟨a1, a2⟩ := cf_eq_eval_subst T13 hl'
    obtain ⟨s1, s2⟩ := chk_z3 l hl
    obtain ⟨hnd, -, -⟩ := ksOk3.2.2 l hl
    have hpr : (((l.map cZe).prod : ℤ) : K) = ∏ v ∈ l.toFinset, (cZe v : K) := by
      rw [List.prod_toFinset _ hnd, Int.cast_list_prod, List.map_map]
      rfl
    have hval : (((l.map cZe).prod * (cZe 0 * cZe 1 * cZe 2) : ℤ) : K) * c 7 =
        σ ^ 2 * ∏ v ∈ l.toFinset, (cZe v : K) := by
      rw [hσ, Int.cast_mul, hpr]; ring
    have h3o : Odd 3 := by decide
    rw [a1, a2, eval_eq_eval_norm_sub ρz hρ, s1, FPoly.eval_norm,
      eval_eq_eval_norm_sub ρz hρ (substU Tab l), s2, FPoly.eval_norm, eval_entry3, hval, oddCoef,
      hc']
    simp [h3o]
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ((ksOk4.2.1 T).mpr hc')
    obtain ⟨a1, a2⟩ := cf_eq_eval_subst4 T135 hl
    obtain ⟨s1, s2⟩ := chk_z4 l hl
    have h4o : ¬ Odd 4 := by decide
    rw [a1, a2, s1, s2]
    simp [oddCoef, hc', FPoly.eval, h4o]

end

end IntegrableSystems.CubeType.O2Thm12PairEAgree
