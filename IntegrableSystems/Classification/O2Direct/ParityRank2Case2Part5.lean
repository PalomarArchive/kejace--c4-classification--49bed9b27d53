module

public import IntegrableSystems.Classification.O2Direct.ParityRank2Case2Part4

/-!
# PDE extraction and the pivot-rank-two exclusion

Part 5 of `ParityRank2Case2`. Helpers live in `ParityRank2Case2Proof`; the original public theorem
retains its namespace and signature.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Direct

open Function Finset MvPolynomial Matrix
open ParityPencil O2ListLevelTwist O2Thm5Statement

noncomputable section

variable {K : Type*} [Field K]

namespace ParityRank2Case2Proof

set_option maxHeartbeats 800000 in
/-- **PDE-to-`(P6)` extraction**: if a coprime multi-affine pair `(A, B)` in `{0, 4, 5, 6}` satisfies
1. `(∂₄ + ∂₅)(A/B) = 0`,
2. `∂₆(A/B) / ∂₀(A/B)` is free of `{4, 5, 6}`,
3. `((X 4 - X 5) ∂₄(A/B) + X 6 ∂₆(A/B)) / ∂₀(A/B)` is free of `{4, 5, 6}`,
then `A/B = mobRat g ((mobRat h0 (X 0) - X 6) / (X 4 - X 5))` for invertible Möbius maps `g, h0`! -/
theorem exists_mob_P6_of_pdes [CharZero K]
    {A B : MvPolynomial (Fin 8) K}
    (hA_MA : PolyMA A) (hB_MA : PolyMA B)
    (hA_vars : A.vars ⊆ evenSlots) (hB_vars : B.vars ⊆ evenSlots)
    (hAB_rp : IsRelPrime A B) (hB_ne : B ≠ 0)
    (hd0_ne : B * pderiv 0 A - A * pderiv 0 B ≠ 0)
    (hW4_ne : B * pderiv 4 A - A * pderiv 4 B ≠ 0)
    (hW6_ne : B * pderiv 6 A - A * pderiv 6 B ≠ 0)
    (h45 : pderivFrac 4 (toRat A / toRat B) + pderivFrac 5 (toRat A / toRat B) = 0)
    (h60 : ∀ j ∈ ({4, 5, 6} : Finset (Fin 8)),
      pderivFrac j (pderivFrac 6 (toRat A / toRat B) / pderivFrac 0 (toRat A / toRat B)) = 0)
    (h460 : ∀ j ∈ ({4, 5, 6} : Finset (Fin 8)),
      pderivFrac j (((toRat (X 4) - toRat (X 5)) * pderivFrac 4 (toRat A / toRat B) +
        toRat (X 6) * pderivFrac 6 (toRat A / toRat B)) / pderivFrac 0 (toRat A / toRat B)) = 0) :
    ∃ g h0 : K × K × K × K, gdet g ≠ 0 ∧ gdet h0 ≠ 0 ∧
      toRat A / toRat B = mobRat g ((mobRat h0 (toRat (X 0)) - toRat (X 6)) / (toRat (X 4) - toRat (X 5))) := by
  have hB_r : toRat B ≠ 0 := toRat_ne_zero_iff.mpr hB_ne
  have hpd_div : ∀ s : Fin 8, pderivFrac s (toRat A / toRat B) =
      toRat (B * pderiv s A - A * pderiv s B) / toRat B ^ 2 := fun s ↦ by
    rw [pderivFrac_div, pderivFrac_toRat, pderivFrac_toRat, toRat_sub, toRat_mul, toRat_mul]; ring
  -- Step 1: `(∂₄ + ∂₅)(A/B) = 0` + `IsRelPrime A B` ⇒ `pderiv 4 A + pderiv 5 A = 0` and `pderiv 4 B + pderiv 5 B = 0`!
  have h45_AB : pderiv 4 A + pderiv 5 A = 0 ∧ pderiv 4 B + pderiv 5 B = 0 := by
    rw [hpd_div 4, hpd_div 5, ← add_div, div_eq_zero_iff] at h45
    have hsum0 : (B * pderiv 4 A - A * pderiv 4 B) + (B * pderiv 5 A - A * pderiv 5 B) = 0 :=
      toRat_injective (by rw [toRat_add, toRat_zero]; exact h45.resolve_right (pow_ne_zero 2 hB_r))
    have hmul : (pderiv 4 A + pderiv 5 A) * B = A * (pderiv 4 B + pderiv 5 B) := by linear_combination hsum0
    have hA_dvd : A ∣ (pderiv 4 A + pderiv 5 A) := hAB_rp.dvd_of_dvd_mul_right ⟨pderiv 4 B + pderiv 5 B, hmul⟩
    have hB_dvd : B ∣ (pderiv 4 B + pderiv 5 B) := hAB_rp.symm.dvd_of_dvd_mul_right ⟨pderiv 4 A + pderiv 5 A, by linear_combination -hmul⟩
    have hdeg_lt : ∀ P : MvPolynomial (Fin 8) K, pderiv 4 P + pderiv 5 P ≠ 0 →
        (pderiv 4 P + pderiv 5 P).totalDegree < P.totalDegree := by
      intro P hne
      have hpd_le : ∀ (s : Fin 8) (m : Fin 8 →₀ ℕ), (pderiv s P).coeff m ≠ 0 →
          m.sum (fun _ e ↦ e) + 1 ≤ P.totalDegree := fun s m hm ↦ by
        rw [coeff_pderiv] at hm
        have hc : P.coeff (m + Finsupp.single s 1) ≠ 0 := fun h0 ↦ hm (by simp [h0])
        have hle := le_totalDegree (mem_support_iff.mpr hc)
        have hsum : (m + Finsupp.single s 1).sum (fun _ e ↦ e) = m.sum (fun _ e ↦ e) + 1 := by
          rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
        omega
      rw [totalDegree]
      have hsup_ne : (pderiv 4 P + pderiv 5 P).support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
        intro h0; exact hne (support_eq_empty.mp h0))
      have hdeg_pos : 0 < P.totalDegree := by
        obtain ⟨m, hm⟩ := hsup_ne
        have hne' := mem_support_iff.mp hm
        simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hne'
        by_cases h4 : (pderiv 4 P).coeff m ≠ 0
        · have := hpd_le 4 m h4; omega
        · push Not at h4; have h5 : (pderiv 5 P).coeff m ≠ 0 := by intro h5; exact hne' (by rw [h4, h5, add_zero])
          have := hpd_le 5 m h5; omega
      rw [Finset.sup_lt_iff hdeg_pos]
      intro m hm
      have hne' := mem_support_iff.mp hm; simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hne'
      by_cases h4 : (pderiv 4 P).coeff m ≠ 0
      · have := hpd_le 4 m h4; omega
      · push Not at h4; have h5 : (pderiv 5 P).coeff m ≠ 0 := by intro h5; exact hne' (by rw [h4, h5, add_zero])
        have := hpd_le 5 m h5; omega
    have hkill : ∀ P : MvPolynomial (Fin 8) K, P ∣ (pderiv 4 P + pderiv 5 P) → pderiv 4 P + pderiv 5 P = 0 := by
      intro P ⟨q, hq⟩
      by_contra hne
      have hP0 : P ≠ 0 := fun h ↦ hne (by rw [hq, h, zero_mul])
      have hq0 : q ≠ 0 := fun h ↦ hne (by rw [hq, h, mul_zero])
      have hlt := hdeg_lt P hne
      have hle : P.totalDegree ≤ (P * q).totalDegree := by
        have hP_top : homogeneousComponent P.totalDegree P ≠ 0 := by
          intro h0
          by_cases hPd : P.totalDegree = 0
          · have h1 := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hPd
            have hc0 : P.coeff 0 ≠ 0 := fun hc ↦ hP0 (by rw [h1, hc, map_zero])
            have hhc := congrArg (fun r : MvPolynomial (Fin 8) K ↦ r.coeff 0) h0
            rw [coeff_homogeneousComponent, ite_eq_left (by simp [hPd])] at hhc
            exact hc0 (by simpa using hhc)
          · obtain ⟨m, hm, hmd⟩ := Finset.exists_mem_eq_sup P.support (Finset.nonempty_iff_ne_empty.mpr (by
              intro he; exact hP0 (support_eq_empty.mp he))) (fun n : Fin 8 →₀ ℕ ↦ n.sum (fun _ e ↦ e))
            have hhc := congrArg (fun r : MvPolynomial (Fin 8) K ↦ r.coeff m) h0
            have hmd' : m.degree = P.totalDegree := hmd.symm
            rw [coeff_homogeneousComponent, ite_eq_left hmd'] at hhc
            exact (mem_support_iff.mp hm) (by simpa using hhc)
        have hq_top : homogeneousComponent q.totalDegree q ≠ 0 := by
          intro h0
          by_cases hqd : q.totalDegree = 0
          · have h1 := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hqd
            have hc0 : q.coeff 0 ≠ 0 := fun hc ↦ hq0 (by rw [h1, hc, map_zero])
            have hhc := congrArg (fun r : MvPolynomial (Fin 8) K ↦ r.coeff 0) h0
            rw [coeff_homogeneousComponent, ite_eq_left (by simp [hqd])] at hhc
            exact hc0 (by simpa using hhc)
          · obtain ⟨m, hm, hmd⟩ := Finset.exists_mem_eq_sup q.support (Finset.nonempty_iff_ne_empty.mpr (by
              intro he; exact hq0 (support_eq_empty.mp he))) (fun n : Fin 8 →₀ ℕ ↦ n.sum (fun _ e ↦ e))
            have hhc := congrArg (fun r : MvPolynomial (Fin 8) K ↦ r.coeff m) h0
            have hmd' : m.degree = q.totalDegree := hmd.symm
            rw [coeff_homogeneousComponent, ite_eq_left hmd'] at hhc
            exact (mem_support_iff.mp hm) (by simpa using hhc)
        have hprod_ne : homogeneousComponent (P.totalDegree + q.totalDegree) (P * q) ≠ 0 := by
          have heq : homogeneousComponent (P.totalDegree + q.totalDegree) (P * q) =
              homogeneousComponent P.totalDegree P * homogeneousComponent q.totalDegree q := by
            ext m
            rw [coeff_homogeneousComponent, coeff_mul, coeff_mul]
            split_ifs with hm
            · refine Finset.sum_congr rfl fun ab hab ↦ ?_
              rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
              have hsum := congrArg (Finsupp.sum · (fun _ e ↦ e)) (Finset.mem_antidiagonal.mp hab)
              rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)] at hsum
              change ab.1.degree + ab.2.degree = m.degree at hsum
              by_cases ha : ab.1.degree = P.totalDegree
              · have hb : ab.2.degree = q.totalDegree := by omega
                rw [ite_eq_left ha, ite_eq_left hb]
              · rw [ite_eq_right ha, zero_mul]
                by_cases h1 : P.coeff ab.1 = 0
                · rw [h1, zero_mul]
                · by_cases h2 : q.coeff ab.2 = 0
                  · rw [h2, mul_zero]
                  · have hle1 : ab.1.degree ≤ P.totalDegree := le_totalDegree (mem_support_iff.mpr h1)
                    have hle2 : ab.2.degree ≤ q.totalDegree := le_totalDegree (mem_support_iff.mpr h2)
                    omega
            · symm; refine Finset.sum_eq_zero fun ab hab ↦ ?_
              rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
              have hsum := congrArg (Finsupp.sum · (fun _ e ↦ e)) (Finset.mem_antidiagonal.mp hab)
              rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)] at hsum
              change ab.1.degree + ab.2.degree = m.degree at hsum
              split_ifs with ha hb
              · exact absurd (by omega) hm
              · ring
              · ring
              · ring
          rw [heq]; exact mul_ne_zero hP_top hq_top
        have ⟨m, hm⟩ : ∃ m, (homogeneousComponent (P.totalDegree + q.totalDegree) (P * q)).coeff m ≠ 0 := by
          by_contra hall; push Not at hall; exact hprod_ne (by ext m; simp [hall m])
        rw [coeff_homogeneousComponent] at hm
        split_ifs at hm with hmd
        · have hle : m.degree ≤ (P * q).totalDegree := le_totalDegree (mem_support_iff.mpr hm); omega
        · exact absurd rfl hm
      rw [hq] at hlt; omega
    exact ⟨hkill A hA_dvd, hkill B hB_dvd⟩
  -- Step 2: Decompose `A = A1 * (X 4 - X 5) + A0`, `B = B1 * (X 4 - X 5) + B0` with `A1, A0, B1, B0` in `{0, 6}`!
  have hdecomp : ∀ F : MvPolynomial (Fin 8) K, PolyMA F → F.vars ⊆ evenSlots → pderiv 4 F + pderiv 5 F = 0 →
      ∃ F1 F0 : MvPolynomial (Fin 8) K, PolyMA F1 ∧ PolyMA F0 ∧ F1.vars ⊆ {0, 6} ∧ F0.vars ⊆ {0, 6} ∧
        F = F1 * (X 4 - X 5) + F0 := by
    intro F hF hFv hF45
    have h44 : pderiv 4 (pderiv 4 F) = 0 := pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_deg_le_one (hF 4))
    have h55 : pderiv 5 (pderiv 5 F) = 0 := pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_deg_le_one (hF 5))
    have h45_0 : pderiv 4 (pderiv 5 F) = 0 := by
      have h := congrArg (pderiv 4) hF45
      rw [map_add, map_zero, h44, zero_add] at h; exact h
    let F1 := pderiv 4 F
    let F0 := evalVarZero 4 (evalVarZero 5 F)
    have hF1_5 : (5 : Fin 8) ∉ F1.vars := fun hm ↦ by
      have hne : pderiv 5 F1 ≠ 0 := by
        intro h0
        have := eq_pderiv_mul_X_add_of_deg_le_one ((degreeOf_pderiv_le_self 4 5 F).trans (hF 5))
        rw [h0, zero_mul, zero_add] at this
        exact notMem_vars_evalVarZero 5 F1 (this ▸ hm)
      rw [show pderiv 5 F1 = pderiv 4 (pderiv 5 F) from MvPolynomial.pderiv_comm 5 4 F] at hne
      exact hne h45_0
    have hF1_v : F1.vars ⊆ {0, 6} := by
      intro v hv
      have hvp : v ∈ (pderiv 4 F).vars := hv
      have hve := hFv (vars_pderiv_subset 4 F hvp)
      have hv4 : v ≠ 4 := fun h ↦ notMem_vars_pderiv_of_deg_le_one (hF 4) (h ▸ hvp)
      have hv5 : v ≠ 5 := fun h ↦ hF1_5 (h ▸ hv)
      have hmem : v = 0 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by simp [evenSlots] at hve; exact hve
      rcases hmem with rfl | rfl | rfl | rfl
      · exact by decide
      · exact absurd rfl hv4
      · exact absurd rfl hv5
      · exact by decide
    have hF0_v : F0.vars ⊆ {0, 6} := by
      intro v hv
      have hv0 : v ∈ (evalVarZero 4 (evalVarZero 5 F)).vars := hv
      have hv4 : v ≠ 4 := fun h ↦ notMem_vars_evalVarZero 4 (evalVarZero 5 F) (h ▸ hv0)
      have hsub0 : ∀ (s : Fin 8) (R : MvPolynomial (Fin 8) K), (evalVarZero s R).vars ⊆ R.vars := by
        intro s R u hu
        obtain ⟨m, hm, hmu⟩ := (mem_vars_iff_mem_support u).mp hu
        simp only [mem_support_iff, coeff_evalVarZero] at hm
        split_ifs at hm with hms
        · exact (mem_vars_iff_mem_support u).mpr ⟨m, mem_support_iff.mpr hm, hmu⟩
        · exact absurd rfl hm
      have hv5 : v ≠ 5 := fun h ↦ notMem_vars_evalVarZero 5 F (h ▸ hsub0 4 (evalVarZero 5 F) hv0)
      have hve := hFv (hsub0 5 F (hsub0 4 (evalVarZero 5 F) hv0))
      have hmem : v = 0 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by simp [evenSlots] at hve; exact hve
      rcases hmem with rfl | rfl | rfl | rfl
      · exact by decide
      · exact absurd rfl hv4
      · exact absurd rfl hv5
      · exact by decide
    have hF1_MA : PolyMA F1 := fun v ↦ (degreeOf_pderiv_le_self 4 v F).trans (hF v)
    have hF0_MA : PolyMA F0 := by
      have hle0 : ∀ (s : Fin 8) (R : MvPolynomial (Fin 8) K) (v : Fin 8), (evalVarZero s R).degreeOf v ≤ R.degreeOf v := by
        intro s R v; rw [degreeOf_eq_sup, degreeOf_eq_sup]
        refine Finset.sup_mono fun m hm ↦ ?_
        simp only [mem_support_iff, coeff_evalVarZero] at hm ⊢
        split_ifs at hm with hms
        · exact hm
        · exact absurd rfl hm
      exact fun v ↦ (hle0 4 _ v).trans ((hle0 5 F v).trans (hF v))
    have hF_eq : F = F1 * (X 4 - X 5) + F0 := by
      have h4 := eq_pderiv_mul_X_add_of_deg_le_one (hF 4)
      have h5 := eq_pderiv_mul_X_add_of_deg_le_one (show (evalVarZero 4 F).degreeOf 5 ≤ 1 by
        have hle0 : (evalVarZero 4 F).degreeOf 5 ≤ F.degreeOf 5 := by
          rw [degreeOf_eq_sup, degreeOf_eq_sup]; refine Finset.sup_mono fun m hm ↦ ?_
          simp only [mem_support_iff, coeff_evalVarZero] at hm ⊢; split_ifs at hm; exact hm; exact absurd rfl hm
        exact hle0.trans (hF 5))
      have hpd5_ev4 : pderiv 5 (evalVarZero 4 F) = -F1 := by
        have h5eq : pderiv 5 F = -F1 := by linear_combination hF45
        have h5_4 := congrArg (pderiv 5) h4
        simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_X,
          Pi.single_eq_of_ne (by decide : (4 : Fin 8) ≠ 5), mul_zero] at h5_4
        have h5F1 : pderiv 5 F1 = 0 := pderiv_eq_zero_of_notMem_vars hF1_5
        have h5F1' : pderiv 5 (pderiv 4 F) = 0 := h5F1
        simp only [h5F1', mul_zero, zero_add, add_zero] at h5_4
        rw [← h5_4, h5eq]
      have hF0_comm : evalVarZero 5 (evalVarZero 4 F) = F0 := by
        ext m; simp only [F0, coeff_evalVarZero]
        by_cases h4m : m 4 = 0 <;> by_cases h5m : m 5 = 0 <;> simp [h4m, h5m]
      rw [h5, hpd5_ev4, hF0_comm] at h4
      rw [h4]; ring
    exact ⟨F1, F0, hF1_MA, hF0_MA, hF1_v, hF0_v, hF_eq⟩
  obtain ⟨A1, A0, hA1_MA, hA0_MA, hA1_v, hA0_v, hA_eq⟩ := hdecomp A hA_MA hA_vars h45_AB.1
  obtain ⟨B1, B0, hB1_MA, hB0_MA, hB1_v, hB0_v, hB_eq⟩ := hdecomp B hB_MA hB_vars h45_AB.2
  -- Step 3: Show `B1 ∂₀ A1 - A1 ∂₀ B1 = 0`, `B0 ∂₀ A0 - A0 ∂₀ B0 = 0`, `B1 ∂₆ A1 - A1 ∂₆ B1 = 0`, `B0 ∂₆ A0 - A0 ∂₆ B0 = 0`!
  have hpd_free45 : ∀ (R : MvPolynomial (Fin 8) K), R.vars ⊆ {0, 6} → pderiv 4 R = 0 ∧ pderiv 5 R = 0 := fun R hR ↦
    ⟨pderiv_eq_zero_of_notMem_vars (fun hm ↦ by have := hR hm; simp at this),
     pderiv_eq_zero_of_notMem_vars (fun hm ↦ by have := hR hm; simp at this)⟩
  have hW_expand : ∀ s : Fin 8, s = 0 ∨ s = 6 →
      B * pderiv s A - A * pderiv s B =
        (B1 * pderiv s A1 - A1 * pderiv s B1) * (X 4 - X 5) ^ 2 +
        (B1 * pderiv s A0 + B0 * pderiv s A1 - A1 * pderiv s B0 - A0 * pderiv s B1) * (X 4 - X 5) +
        (B0 * pderiv s A0 - A0 * pderiv s B0) := by
    intro s hs
    have hs4 : (4 : Fin 8) ≠ s := by rcases hs with rfl | rfl <;> decide
    have hs5 : (5 : Fin 8) ≠ s := by rcases hs with rfl | rfl <;> decide
    have hdA : pderiv s A = pderiv s A1 * (X 4 - X 5) + pderiv s A0 := by
      rw [hA_eq]; simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul, pderiv_X,
        Pi.single_eq_of_ne hs4, Pi.single_eq_of_ne hs5, sub_self, mul_zero]; ring
    have hdB : pderiv s B = pderiv s B1 * (X 4 - X 5) + pderiv s B0 := by
      rw [hB_eq]; simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul, pderiv_X,
        Pi.single_eq_of_ne hs4, Pi.single_eq_of_ne hs5, sub_self, mul_zero]; ring
    rw [hdA, hdB, hA_eq, hB_eq]; ring
  have hW4_eq : B * pderiv 4 A - A * pderiv 4 B = B0 * A1 - A0 * B1 := by
    have hdA : pderiv 4 A = A1 := by
      rw [hA_eq]; simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul, pderiv_X,
        Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (5 : Fin 8) ≠ 4),
        (hpd_free45 A1 hA1_v).1, (hpd_free45 A0 hA0_v).1, sub_zero, mul_one, add_zero]; ring
    have hdB : pderiv 4 B = B1 := by
      rw [hB_eq]; simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul, pderiv_X,
        Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (5 : Fin 8) ≠ 4),
        (hpd_free45 B1 hB1_v).1, (hpd_free45 B0 hB0_v).1, sub_zero, mul_one, add_zero]; ring
    rw [hdA, hdB, hA_eq, hB_eq]; ring
  -- Write `W6 / delta0 = R6(X 0)` and `((X4-X5) W4 + X6 W6) / delta0 = R4(X 0)` as ratios of polynomials in `{0}`!
  have hR6_eq : pderivFrac 6 (toRat A / toRat B) / pderivFrac 0 (toRat A / toRat B) =
      toRat (B * pderiv 6 A - A * pderiv 6 B) / toRat (B * pderiv 0 A - A * pderiv 0 B) := by
    rw [hpd_div 6, hpd_div 0]; field_simp [hB_r]
  have hR4_eq : ((toRat (X 4) - toRat (X 5)) * pderivFrac 4 (toRat A / toRat B) +
      toRat (X 6) * pderivFrac 6 (toRat A / toRat B)) / pderivFrac 0 (toRat A / toRat B) =
      ((toRat (X 4) - toRat (X 5)) * toRat (B * pderiv 4 A - A * pderiv 4 B) +
        toRat (X 6) * toRat (B * pderiv 6 A - A * pderiv 6 B)) / toRat (B * pderiv 0 A - A * pderiv 0 B) := by
    rw [hpd_div 4, hpd_div 6, hpd_div 0]; field_simp [hB_r]
  have hodd_W : ∀ (s : Fin 8) (j : Fin 8), j ∈ oddSlots →
      j ∉ (B * pderiv s A - A * pderiv s B).vars := by
    intro s j hj hm
    classical
    have hsub : (B * pderiv s A - A * pderiv s B).vars ⊆ evenSlots :=
      (vars_sub_subset _).trans (union_subset
        ((vars_mul _ _).trans (union_subset hB_vars ((vars_pderiv_subset s A).trans hA_vars)))
        ((vars_mul _ _).trans (union_subset hA_vars ((vars_pderiv_subset s B).trans hB_vars))))
    exact Finset.disjoint_left.mp disjoint_evenSlots_oddSlots (hsub hm) hj
  obtain ⟨p6, q6, hq6_ne, _hrel6, hp6_v, hq6_v, hp6_eq⟩ := exists_vars_subset_of_pderivFrac_eq_zero (S := {0})
      (f := pderivFrac 6 (toRat A / toRat B) / pderivFrac 0 (toRat A / toRat B)) fun j hj ↦ by
    by_cases hj456 : j ∈ ({4, 5, 6} : Finset (Fin 8))
    · exact h60 j hj456
    · have hjo : j ∈ oddSlots := by revert hj hj456; fin_cases j <;> decide
      rw [hR6_eq]
      exact pderivFrac_eq_zero_of_notMem_vars hd0_ne (hodd_W 6 j hjo) (hodd_W 0 j hjo)
  obtain ⟨p4, q4, hq4_ne, _hrel4, hp4_v, hq4_v, hp4_eq⟩ := exists_vars_subset_of_pderivFrac_eq_zero (S := {0})
      (f := ((toRat (X 4) - toRat (X 5)) * pderivFrac 4 (toRat A / toRat B) +
        toRat (X 6) * pderivFrac 6 (toRat A / toRat B)) / pderivFrac 0 (toRat A / toRat B)) fun j hj ↦ by
    by_cases hj456 : j ∈ ({4, 5, 6} : Finset (Fin 8))
    · exact h460 j hj456
    · have hjo : j ∈ oddSlots := by revert hj hj456; fin_cases j <;> decide
      rw [hR4_eq]
      have hnum : ((toRat (X 4) - toRat (X 5)) * toRat (B * pderiv 4 A - A * pderiv 4 B) +
          toRat (X 6) * toRat (B * pderiv 6 A - A * pderiv 6 B)) =
          toRat ((X 4 - X 5) * (B * pderiv 4 A - A * pderiv 4 B) + X 6 * (B * pderiv 6 A - A * pderiv 6 B)) := by
        simp only [toRat_add, toRat_mul, toRat_sub]
      rw [hnum]
      refine pderivFrac_eq_zero_of_notMem_vars hd0_ne ?_ (hodd_W 0 j hjo)
      intro hm; classical
      have h45e : (X 4 - X 5 : MvPolynomial (Fin 8) K).vars ⊆ evenSlots :=
        (vars_sub_subset _).trans (fun v hv ↦ by simp only [vars_X, mem_union, mem_singleton] at hv; rcases hv with rfl | rfl <;> decide)
      have h6e : (X 6 : MvPolynomial (Fin 8) K).vars ⊆ evenSlots :=
        fun v hv ↦ by simp only [vars_X, mem_singleton] at hv; subst hv; decide
      have hsub : ((X 4 - X 5) * (B * pderiv 4 A - A * pderiv 4 B) + X 6 * (B * pderiv 6 A - A * pderiv 6 B)).vars ⊆ evenSlots := by
        refine (vars_add_subset _ _).trans (union_subset ?_ ?_)
        · refine (vars_mul _ _).trans (union_subset h45e ?_)
          exact (vars_sub_subset _).trans (union_subset
            ((vars_mul _ _).trans (union_subset hB_vars ((vars_pderiv_subset 4 A).trans hA_vars)))
            ((vars_mul _ _).trans (union_subset hA_vars ((vars_pderiv_subset 4 B).trans hB_vars))))
        · refine (vars_mul _ _).trans (union_subset h6e ?_)
          exact (vars_sub_subset _).trans (union_subset
            ((vars_mul _ _).trans (union_subset hB_vars ((vars_pderiv_subset 6 A).trans hA_vars)))
            ((vars_mul _ _).trans (union_subset hA_vars ((vars_pderiv_subset 6 B).trans hB_vars))))
      exact Finset.disjoint_left.mp disjoint_evenSlots_oddSlots (hsub hm) hjo
  -- Extract polynomial identities:
  --   `q6 * W6 = p6 * delta0`  (with `p6 ≠ 0` since `W6 ≠ 0`)
  --   `q4 * q6 * (X 4 - X 5) * W4 = (p4 * q6 - X 6 * p6 * q4) * delta0`!
  have hp6_ne : p6 ≠ 0 := fun h0 ↦ hW6_ne (toRat_injective (by
    rw [hR6_eq, h0, toRat_zero, zero_div, div_eq_zero_iff] at hp6_eq
    exact (hp6_eq.resolve_right (toRat_ne_zero_iff.mpr hd0_ne)).trans toRat_zero.symm))
  have hpol6 : q6 * (B * pderiv 6 A - A * pderiv 6 B) = p6 * (B * pderiv 0 A - A * pderiv 0 B) := by
    apply toRat_injective; simp only [toRat_mul]
    rw [hR6_eq, div_eq_div_iff (toRat_ne_zero_iff.mpr hd0_ne) (toRat_ne_zero_iff.mpr hq6_ne)] at hp6_eq
    linear_combination hp6_eq
  have hpol4 : q4 * q6 * (X 4 - X 5) * (B * pderiv 4 A - A * pderiv 4 B) =
      (p4 * q6 - X 6 * p6 * q4) * (B * pderiv 0 A - A * pderiv 0 B) := by
    apply toRat_injective
    rw [hR4_eq, div_eq_div_iff (toRat_ne_zero_iff.mpr hd0_ne) (toRat_ne_zero_iff.mpr hq4_ne)] at hp4_eq
    rw [hR6_eq, div_eq_div_iff (toRat_ne_zero_iff.mpr hd0_ne) (toRat_ne_zero_iff.mpr hq6_ne)] at hp6_eq
    simp only [toRat_mul, toRat_sub] at hp4_eq hp6_eq ⊢
    linear_combination toRat q6 * hp4_eq - toRat (X 6) * toRat q4 * hp6_eq
  have hU_ne : p4 * q6 - X 6 * p6 * q4 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hpol4
    have h45_ne : (X 4 - X 5 : MvPolynomial (Fin 8) K) ≠ 0 := fun h ↦ by
      have e := congrArg (MvPolynomial.eval (Function.update (fun _ : Fin 8 ↦ (0 : K)) 4 1)) h; simp at e
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hq4_ne hq6_ne) h45_ne) hW4_ne hpol4
  -- Evaluate `hpol4` at `X 4 ↦ X 5` and apply `pderiv 4 (pderiv 4 _)` to kill `(X4-X5)^0` and `(X4-X5)^2` of `delta0` and `W6`!
  have hkill_ends : ∀ (s : Fin 8), s = 0 ∨ s = 6 →
      B1 * pderiv s A1 - A1 * pderiv s B1 = 0 ∧ B0 * pderiv s A0 - A0 * pderiv s B0 = 0 := by
    have hev45 : ∀ R : MvPolynomial (Fin 8) K, R.vars ⊆ {0, 6} →
        aeval (Function.update (X : Fin 8 → MvPolynomial (Fin 8) K) 4 (X 5)) R = R := fun R hR ↦ by
      conv_rhs => rw [← aeval_X_left_apply R]
      refine aeval_congr_vars fun v hv ↦ ?_
      have hv4 : v ≠ 4 := fun h ↦ by subst h; have := hR hv; simp at this
      simp [hv4]
    have hX6_06 : (X 6 : MvPolynomial (Fin 8) K).vars ⊆ ({0, 6} : Finset (Fin 8)) :=
      fun v hv ↦ by simp only [vars_X, mem_singleton] at hv; subst hv; decide
    have hU_v : (p4 * q6 - X 6 * p6 * q4).vars ⊆ {0, 6} := by
      classical
      refine (vars_sub_subset _).trans (union_subset
        ((vars_mul _ _).trans (union_subset (hp4_v.trans (by decide)) (hq6_v.trans (by decide))))
        ((vars_mul _ _).trans (union_subset ((vars_mul _ _).trans (union_subset hX6_06 (hp6_v.trans (by decide))))
          (hq4_v.trans (by decide)))))
    have h0_ends : B1 * pderiv 0 A1 - A1 * pderiv 0 B1 = 0 ∧ B0 * pderiv 0 A0 - A0 * pderiv 0 B0 = 0 := by
      have h00 : B0 * pderiv 0 A0 - A0 * pderiv 0 B0 = 0 := by
        have h := congrArg (aeval (Function.update (X : Fin 8 → MvPolynomial (Fin 8) K) 4 (X 5))) hpol4
        rw [hW_expand 0 (Or.inl rfl)] at h
        have hv00 : (B0 * pderiv 0 A0 - A0 * pderiv 0 B0).vars ⊆ {0, 6} := by
          classical exact (vars_sub_subset _).trans (union_subset
            ((vars_mul _ _).trans (union_subset hB0_v ((vars_pderiv_subset 0 A0).trans hA0_v)))
            ((vars_mul _ _).trans (union_subset hA0_v ((vars_pderiv_subset 0 B0).trans hB0_v))))
        simp only [map_mul, map_sub, map_add, map_pow, aeval_X, Function.update_self,
          Function.update_of_ne (by decide : (5 : Fin 8) ≠ 4), sub_self, mul_zero, zero_mul,
          zero_pow (by decide : 2 ≠ 0), zero_add, hev45 _ hU_v, hev45 _ hv00] at h
        exact (mul_eq_zero.mp h.symm).resolve_left hU_ne
      have h11 : B1 * pderiv 0 A1 - A1 * pderiv 0 B1 = 0 := by
        have h := congrArg (fun R ↦ pderiv 4 (pderiv 4 R)) hpol4
        rw [hW4_eq, hW_expand 0 (Or.inl rfl)] at h
        have hv_l : (q4 * q6 * (B0 * A1 - A0 * B1)).vars ⊆ {0, 6} := by
          classical exact (vars_mul _ _).trans (union_subset
            ((vars_mul _ _).trans (union_subset (hq4_v.trans (by decide)) (hq6_v.trans (by decide))))
            ((vars_sub_subset _).trans (union_subset ((vars_mul _ _).trans (union_subset hB0_v hA1_v))
              ((vars_mul _ _).trans (union_subset hA0_v hB1_v)))))
        have hv11 : (B1 * pderiv 0 A1 - A1 * pderiv 0 B1).vars ⊆ {0, 6} := by
          classical exact (vars_sub_subset _).trans (union_subset
            ((vars_mul _ _).trans (union_subset hB1_v ((vars_pderiv_subset 0 A1).trans hA1_v)))
            ((vars_mul _ _).trans (union_subset hA1_v ((vars_pderiv_subset 0 B1).trans hB1_v))))
        have hv10 : (B1 * pderiv 0 A0 + B0 * pderiv 0 A1 - A1 * pderiv 0 B0 - A0 * pderiv 0 B1).vars ⊆ {0, 6} := by
          classical
          refine (vars_sub_subset _).trans (union_subset ((vars_sub_subset _).trans (union_subset
            ((vars_add_subset _ _).trans (union_subset
              ((vars_mul _ _).trans (union_subset hB1_v ((vars_pderiv_subset 0 A0).trans hA0_v)))
              ((vars_mul _ _).trans (union_subset hB0_v ((vars_pderiv_subset 0 A1).trans hA1_v)))))
            ((vars_mul _ _).trans (union_subset hA1_v ((vars_pderiv_subset 0 B0).trans hB0_v)))))
            ((vars_mul _ _).trans (union_subset hA0_v ((vars_pderiv_subset 0 B1).trans hB1_v))))
        have h40 : ∀ R : MvPolynomial (Fin 8) K, R.vars ⊆ {0, 6} → pderiv 4 R = 0 := fun R hR ↦ (hpd_free45 R hR).1
        have hlhs : q4 * q6 * (X 4 - X 5) * (B0 * A1 - A0 * B1) = (q4 * q6 * (B0 * A1 - A0 * B1)) * (X 4 - X 5) := by ring
        rw [hlhs, h00, add_zero] at h
        simp only [map_add, Derivation.leibniz, smul_eq_mul, sq, map_sub, pderiv_X,
          Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (5 : Fin 8) ≠ 4),
          h40 _ hv_l, h40 _ hU_v, h40 _ hv11, h40 _ hv10,
          sub_zero, mul_one, mul_zero, add_zero] at h
        have h2 : C (2 : K) * ((p4 * q6 - X 6 * p6 * q4) * (B1 * pderiv 0 A1 - A1 * pderiv 0 B1)) = 0 := by
          rw [map_ofNat]; linear_combination -h
        have hC2 : (C (2 : K) : MvPolynomial (Fin 8) K) ≠ 0 := by rw [ne_eq, C_eq_zero]; norm_num
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hC2)).resolve_left hU_ne
      exact ⟨h11, h00⟩
    intro s hs
    rcases hs with rfl | rfl
    · exact h0_ends
    · -- Use `q6 * W6 = p6 * delta0`! Since `delta0 = (...) * (X 4 - X 5)`, `W6` also vanishes at `(X4-X5)^0` and `(X4-X5)^2`!
      have h600 : B0 * pderiv 6 A0 - A0 * pderiv 6 B0 = 0 := by
        have h := congrArg (aeval (Function.update (X : Fin 8 → MvPolynomial (Fin 8) K) 4 (X 5))) hpol6
        rw [hW_expand 6 (Or.inr rfl), hW_expand 0 (Or.inl rfl), h0_ends.1, h0_ends.2] at h
        have hv60 : (B0 * pderiv 6 A0 - A0 * pderiv 6 B0).vars ⊆ {0, 6} := by
          classical exact (vars_sub_subset _).trans (union_subset
            ((vars_mul _ _).trans (union_subset hB0_v ((vars_pderiv_subset 6 A0).trans hA0_v)))
            ((vars_mul _ _).trans (union_subset hA0_v ((vars_pderiv_subset 6 B0).trans hB0_v))))
        simp only [map_mul, map_sub, map_add, map_pow, aeval_X, Function.update_self,
          Function.update_of_ne (by decide : (5 : Fin 8) ≠ 4), sub_self, mul_zero, zero_mul,
          zero_pow (by decide : 2 ≠ 0), zero_add, add_zero,
          hev45 _ (hq6_v.trans (by decide)), hev45 _ hv60] at h
        exact (mul_eq_zero.mp h).resolve_left hq6_ne
      have h611 : B1 * pderiv 6 A1 - A1 * pderiv 6 B1 = 0 := by
        have h := congrArg (fun R ↦ pderiv 4 (pderiv 4 R)) hpol6
        rw [hW_expand 6 (Or.inr rfl), hW_expand 0 (Or.inl rfl), h0_ends.1, h0_ends.2, h600] at h
        have hv61 : (B1 * pderiv 6 A1 - A1 * pderiv 6 B1).vars ⊆ {0, 6} := by
          classical exact (vars_sub_subset _).trans (union_subset
            ((vars_mul _ _).trans (union_subset hB1_v ((vars_pderiv_subset 6 A1).trans hA1_v)))
            ((vars_mul _ _).trans (union_subset hA1_v ((vars_pderiv_subset 6 B1).trans hB1_v))))
        have hv610 : (B1 * pderiv 6 A0 + B0 * pderiv 6 A1 - A1 * pderiv 6 B0 - A0 * pderiv 6 B1).vars ⊆ {0, 6} := by
          classical
          refine (vars_sub_subset _).trans (union_subset ((vars_sub_subset _).trans (union_subset
            ((vars_add_subset _ _).trans (union_subset
              ((vars_mul _ _).trans (union_subset hB1_v ((vars_pderiv_subset 6 A0).trans hA0_v)))
              ((vars_mul _ _).trans (union_subset hB0_v ((vars_pderiv_subset 6 A1).trans hA1_v)))))
            ((vars_mul _ _).trans (union_subset hA1_v ((vars_pderiv_subset 6 B0).trans hB0_v)))))
            ((vars_mul _ _).trans (union_subset hA0_v ((vars_pderiv_subset 6 B1).trans hB1_v))))
        have hv010 : (B1 * pderiv 0 A0 + B0 * pderiv 0 A1 - A1 * pderiv 0 B0 - A0 * pderiv 0 B1).vars ⊆ {0, 6} := by
          classical
          refine (vars_sub_subset _).trans (union_subset ((vars_sub_subset _).trans (union_subset
            ((vars_add_subset _ _).trans (union_subset
              ((vars_mul _ _).trans (union_subset hB1_v ((vars_pderiv_subset 0 A0).trans hA0_v)))
              ((vars_mul _ _).trans (union_subset hB0_v ((vars_pderiv_subset 0 A1).trans hA1_v)))))
            ((vars_mul _ _).trans (union_subset hA1_v ((vars_pderiv_subset 0 B0).trans hB0_v)))))
            ((vars_mul _ _).trans (union_subset hA0_v ((vars_pderiv_subset 0 B1).trans hB1_v))))
        have h40 : ∀ R : MvPolynomial (Fin 8) K, R.vars ⊆ {0, 6} → pderiv 4 R = 0 := fun R hR ↦ (hpd_free45 R hR).1
        simp only [zero_mul, zero_add, add_zero, map_add, Derivation.leibniz, smul_eq_mul, sq, map_sub, pderiv_X,
          Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (5 : Fin 8) ≠ 4),
          h40 _ (hq6_v.trans (by decide)), h40 _ (hp6_v.trans (by decide)),
          h40 _ hv61, h40 _ hv610, h40 _ hv010,
          sub_zero, mul_one, zero_mul, mul_zero, add_zero, zero_add] at h
        have h2 : C (2 : K) * (q6 * (B1 * pderiv 6 A1 - A1 * pderiv 6 B1)) = 0 := by
          rw [map_ofNat]; linear_combination h
        have hC2 : (C (2 : K) : MvPolynomial (Fin 8) K) ≠ 0 := by rw [ne_eq, C_eq_zero]; norm_num
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hC2)).resolve_left hq6_ne
      exact ⟨h611, h600⟩
  -- Step 4: `(A1, B1)` and `(A0, B0)` are each constant-proportional ⇒ GL2 change makes `A' = A0'`, `B' = B1' * (X 4 - X 5)`!
  have hconst_prop : ∀ P Q : MvPolynomial (Fin 8) K, P.vars ⊆ {0, 6} → Q.vars ⊆ {0, 6} →
      Q * pderiv 0 P - P * pderiv 0 Q = 0 → Q * pderiv 6 P - P * pderiv 6 Q = 0 →
      ∃ c d : K, (c ≠ 0 ∨ d ≠ 0) ∧ C c * P + C d * Q = 0 := by
    intro P Q hPv hQv h0 h6
    by_cases hQ0 : Q = 0
    · exact ⟨0, 1, Or.inr one_ne_zero, by simp [hQ0]⟩
    · obtain ⟨r, hr⟩ := exists_const_all2 (f := toRat P / toRat Q) fun j ↦ by
        by_cases hj0 : j = 0
        · subst hj0; rw [pderivFrac_div, pderivFrac_toRat, pderivFrac_toRat]
          have : toRat (pderiv 0 P) * toRat Q - toRat P * toRat (pderiv 0 Q) = 0 := by
            have := congrArg (toRat (K := K)) h0; simp only [toRat_sub, toRat_mul, toRat_zero] at this
            linear_combination this
          rw [this, zero_div]
        · by_cases hj6 : j = 6
          · subst hj6; rw [pderivFrac_div, pderivFrac_toRat, pderivFrac_toRat]
            have : toRat (pderiv 6 P) * toRat Q - toRat P * toRat (pderiv 6 Q) = 0 := by
              have := congrArg (toRat (K := K)) h6; simp only [toRat_sub, toRat_mul, toRat_zero] at this
              linear_combination this
            rw [this, zero_div]
          · refine pderivFrac_eq_zero_of_notMem_vars hQ0 ?_ ?_
            · intro hm; have := hPv hm; simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with h | h; exact hj0 h; exact hj6 h
            · intro hm; have := hQv hm; simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with h | h; exact hj0 h; exact hj6 h
      refine ⟨1, -r, Or.inl one_ne_zero, toRat_injective ?_⟩
      simp only [toRat_add, toRat_mul, map_one, map_neg, toRat_zero]
      have hQ_r := toRat_ne_zero_iff.mpr hQ0
      have h1 : toRat P = algebraMap K (RatF (Fin 8) K) r * toRat Q := (div_eq_iff hQ_r).mp hr
      change 1 * toRat P + -algebraMap K (RatF (Fin 8) K) r * toRat Q = 0
      linear_combination h1
  obtain ⟨c1, d1, hcd1, hlin1⟩ := hconst_prop A1 B1 hA1_v hB1_v (hkill_ends 0 (Or.inl rfl)).1 (hkill_ends 6 (Or.inr rfl)).1
  obtain ⟨c0, d0, hcd0, hlin0⟩ := hconst_prop A0 B0 hA0_v hB0_v (hkill_ends 0 (Or.inl rfl)).2 (hkill_ends 6 (Or.inr rfl)).2
  have hdet_cd : c1 * d0 - d1 * c0 ≠ 0 := by
    intro h0
    have hmul : C (c1 * d0 - d1 * c0) * (B0 * A1 - A0 * B1) = 0 := by rw [h0, map_zero, zero_mul]
    have hkill_W4 : (B0 * A1 - A0 * B1) = 0 := by
      -- Since `C c1 * A1 = -C d1 * B1` and `C c0 * A0 = -C d0 * B0`:
      rcases hcd1 with hc1 | hd1
      · have h2 : C c1 * (C c0 * (B0 * A1 - A0 * B1)) = B1 * B0 * C (c1 * d0 - d1 * c0) := by
          simp only [map_sub, map_mul]; linear_combination C c0 * B0 * hlin1 - C c1 * B1 * hlin0
        by_cases hc0 : c0 = 0
        · rw [hc0, mul_zero, sub_zero] at h0
          have hd0' : d0 = 0 := (mul_eq_zero.mp h0).resolve_left hc1
          rcases hcd0 with h | h; exact False.elim (h hc0); exact False.elim (h hd0')
        · rw [h0, map_zero, mul_zero] at h2
          exact (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (C_ne_zero.mpr hc1))).resolve_left (C_ne_zero.mpr hc0)
      · have h2 : C d1 * (C d0 * (B0 * A1 - A0 * B1)) = A1 * A0 * C (c1 * d0 - d1 * c0) := by
          simp only [map_sub, map_mul]; linear_combination -C d0 * A0 * hlin1 + C d1 * A1 * hlin0
        by_cases hd0' : d0 = 0
        · rw [hd0', mul_zero, zero_sub, neg_eq_zero] at h0
          have hc0 : c0 = 0 := (mul_eq_zero.mp h0).resolve_left hd1
          rcases hcd0 with h | h; exact False.elim (h hc0); exact False.elim (h hd0')
        · rw [h0, map_zero, mul_zero] at h2
          exact (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (C_ne_zero.mpr hd1))).resolve_left (C_ne_zero.mpr hd0')
    exact hW4_ne (by rw [hW4_eq, hkill_W4])
  -- Set `A' := C c1 * A + C d1 * B = A0'` (`vars ⊆ {0, 6}`) and `B' := C c0 * A + C d0 * B = B1' * (X 4 - X 5)` (`B1'.vars ⊆ {0, 6}`)!
  let A0' : MvPolynomial (Fin 8) K := C c1 * A0 + C d1 * B0
  let B1' : MvPolynomial (Fin 8) K := C c0 * A1 + C d0 * B1
  let A' : MvPolynomial (Fin 8) K := C c1 * A + C d1 * B
  let B' : MvPolynomial (Fin 8) K := C c0 * A + C d0 * B
  have hA'_eq : A' = A0' := by simp only [A', A0', hA_eq, hB_eq]; linear_combination (X 4 - X 5) * hlin1
  have hB'_eq : B' = B1' * (X 4 - X 5) := by simp only [B', B1', hA_eq, hB_eq]; linear_combination hlin0
  have hA0'_v : A0'.vars ⊆ {0, 6} := by
    classical exact (vars_add_subset _ _).trans (union_subset
      ((vars_mul _ _).trans (union_subset (by simp) hA0_v)) ((vars_mul _ _).trans (union_subset (by simp) hB0_v)))
  have hB1'_v : B1'.vars ⊆ {0, 6} := by
    classical exact (vars_add_subset _ _).trans (union_subset
      ((vars_mul _ _).trans (union_subset (by simp) hA1_v)) ((vars_mul _ _).trans (union_subset (by simp) hB1_v)))
  have hA0'_MA : PolyMA A0' := fun v ↦ (degreeOf_add_le v _ _).trans (max_le
    ((degreeOf_C_mul_le _ _ _).trans (hA0_MA v)) ((degreeOf_C_mul_le _ _ _).trans (hB0_MA v)))
  have hB1'_MA : PolyMA B1' := fun v ↦ (degreeOf_add_le v _ _).trans (max_le
    ((degreeOf_C_mul_le _ _ _).trans (hA1_MA v)) ((degreeOf_C_mul_le _ _ _).trans (hB1_MA v)))
  -- Wronskian covariance under `gl2Change`: `B' ∂_s A' - A' ∂_s B' = C (c1*d0 - d1*c0) * (B ∂_s A - A ∂_s B)`!
  have hW_cov : ∀ s : Fin 8, B' * pderiv s A' - A' * pderiv s B' =
      C (c1 * d0 - d1 * c0) * (B * pderiv s A - A * pderiv s B) := fun s ↦ by
    simp only [A', B', map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, map_sub, map_mul]
    ring
  have hCdet_ne : (C (c1 * d0 - d1 * c0) : MvPolynomial (Fin 8) K) ≠ 0 := by rw [ne_eq, C_eq_zero]; exact hdet_cd
  have hW4'_eq : B' * pderiv 4 A' - A' * pderiv 4 B' = -A0' * B1' := by
    rw [hA'_eq, hB'_eq]
    simp only [map_sub, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (5 : Fin 8) ≠ 4), (hpd_free45 A0' hA0'_v).1, (hpd_free45 B1' hB1'_v).1,
      sub_zero, mul_one, mul_zero]; ring
  have hW6'_eq : B' * pderiv 6 A' - A' * pderiv 6 B' = (B1' * pderiv 6 A0' - A0' * pderiv 6 B1') * (X 4 - X 5) := by
    rw [hA'_eq, hB'_eq]
    simp only [Derivation.leibniz, smul_eq_mul, map_sub, pderiv_X,
      Pi.single_eq_of_ne (by decide : (4 : Fin 8) ≠ 6), Pi.single_eq_of_ne (by decide : (5 : Fin 8) ≠ 6),
      sub_self, mul_zero]; ring
  have hd0'_eq : B' * pderiv 0 A' - A' * pderiv 0 B' = (B1' * pderiv 0 A0' - A0' * pderiv 0 B1') * (X 4 - X 5) := by
    rw [hA'_eq, hB'_eq]
    simp only [Derivation.leibniz, smul_eq_mul, map_sub, pderiv_X,
      Pi.single_eq_of_ne (by decide : (4 : Fin 8) ≠ 0), Pi.single_eq_of_ne (by decide : (5 : Fin 8) ≠ 0),
      sub_self, mul_zero]; ring
  have hA0'_ne : A0' ≠ 0 := fun h0 ↦ by
    have h := hW_cov 4; rw [hW4'_eq, h0, neg_zero, zero_mul] at h
    exact mul_ne_zero hCdet_ne hW4_ne h.symm
  have hB1'_ne : B1' ≠ 0 := fun h0 ↦ by
    have h := hW_cov 4; rw [hW4'_eq, h0, mul_zero] at h
    exact mul_ne_zero hCdet_ne hW4_ne h.symm
  -- Step 5: `D0' := B1' ∂₀ A0' - A0' ∂₀ B1'` is a NONZERO CONSTANT `C κ0`, and `∂₆ B1' = 0`!
  let D0' : MvPolynomial (Fin 8) K := B1' * pderiv 0 A0' - A0' * pderiv 0 B1'
  let N6' : MvPolynomial (Fin 8) K := B1' * pderiv 6 A0' - A0' * pderiv 6 B1'
  have h45_ne : (X 4 - X 5 : MvPolynomial (Fin 8) K) ≠ 0 := fun h ↦ by
    have e := congrArg (MvPolynomial.eval (Function.update (fun _ : Fin 8 ↦ (0 : K)) 4 1)) h; simp at e
  have hD0'_ne : D0' ≠ 0 := fun h0 ↦ by
    have h := hW_cov 0; rw [hd0'_eq, show B1' * pderiv 0 A0' - A0' * pderiv 0 B1' = D0' from rfl, h0, zero_mul] at h
    exact mul_ne_zero hCdet_ne hd0_ne h.symm
  have hN6'_ne : N6' ≠ 0 := fun h0 ↦ by
    have h := hW_cov 6; rw [hW6'_eq, show B1' * pderiv 6 A0' - A0' * pderiv 6 B1' = N6' from rfl, h0, zero_mul] at h
    exact mul_ne_zero hCdet_ne hW6_ne h.symm
  -- `N6'` is free of `X 6` (`PolyMA A0', B1'`), `D0'` is free of `X 0` (`PolyMA A0', B1'`), and `q6 * N6' = p6 * D0'`!
  have hN6'_no6 : (6 : Fin 8) ∉ N6'.vars := by
    have h1 := eq_pderiv_mul_X_add_of_deg_le_one (hA0'_MA 6)
    have h2 := eq_pderiv_mul_X_add_of_deg_le_one (hB1'_MA 6)
    have heq : N6' = evalVarZero 6 B1' * pderiv 6 A0' - evalVarZero 6 A0' * pderiv 6 B1' := by
      simp only [N6']; linear_combination pderiv 6 A0' * h2 - pderiv 6 B1' * h1
    rw [heq]; classical
    intro hm
    have hsub : (evalVarZero 6 B1' * pderiv 6 A0' - evalVarZero 6 A0' * pderiv 6 B1').vars ⊆
        (evalVarZero 6 B1').vars ∪ (pderiv 6 A0').vars ∪ ((evalVarZero 6 A0').vars ∪ (pderiv 6 B1').vars) :=
      (vars_sub_subset _).trans (union_subset_union (vars_mul _ _) (vars_mul _ _))
    rcases mem_union.mp (hsub hm) with h1' | h2'
    · rcases mem_union.mp h1' with ha | hb
      · exact notMem_vars_evalVarZero 6 B1' ha
      · exact notMem_vars_pderiv_of_deg_le_one (hA0'_MA 6) hb
    · rcases mem_union.mp h2' with ha | hb
      · exact notMem_vars_evalVarZero 6 A0' ha
      · exact notMem_vars_pderiv_of_deg_le_one (hB1'_MA 6) hb
  have hD0'_no0 : (0 : Fin 8) ∉ D0'.vars := by
    have h1 := eq_pderiv_mul_X_add_of_deg_le_one (hA0'_MA 0)
    have h2 := eq_pderiv_mul_X_add_of_deg_le_one (hB1'_MA 0)
    have heq : D0' = evalVarZero 0 B1' * pderiv 0 A0' - evalVarZero 0 A0' * pderiv 0 B1' := by
      simp only [D0']; linear_combination pderiv 0 A0' * h2 - pderiv 0 B1' * h1
    rw [heq]; classical
    intro hm
    have hsub : (evalVarZero 0 B1' * pderiv 0 A0' - evalVarZero 0 A0' * pderiv 0 B1').vars ⊆
        (evalVarZero 0 B1').vars ∪ (pderiv 0 A0').vars ∪ ((evalVarZero 0 A0').vars ∪ (pderiv 0 B1').vars) :=
      (vars_sub_subset _).trans (union_subset_union (vars_mul _ _) (vars_mul _ _))
    rcases mem_union.mp (hsub hm) with h1' | h2'
    · rcases mem_union.mp h1' with ha | hb
      · exact notMem_vars_evalVarZero 0 B1' ha
      · exact notMem_vars_pderiv_of_deg_le_one (hA0'_MA 0) hb
    · rcases mem_union.mp h2' with ha | hb
      · exact notMem_vars_evalVarZero 0 A0' ha
      · exact notMem_vars_pderiv_of_deg_le_one (hB1'_MA 0) hb
  have hpol6' : q6 * N6' = p6 * D0' := by
    have h1 := congrArg (C (c1 * d0 - d1 * c0) * ·) hpol6
    have hl : C (c1 * d0 - d1 * c0) * (q6 * (B * pderiv 6 A - A * pderiv 6 B)) = q6 * (N6' * (X 4 - X 5)) := by
      rw [← hW6'_eq, hW_cov 6]; ring
    have hr : C (c1 * d0 - d1 * c0) * (p6 * (B * pderiv 0 A - A * pderiv 0 B)) = p6 * (D0' * (X 4 - X 5)) := by
      rw [← hd0'_eq, hW_cov 0]; ring
    rw [hl, hr] at h1
    exact mul_right_cancel₀ h45_ne (by linear_combination h1)
  have hD0'_no6 : pderiv 6 D0' = 0 := by
    have h := congrArg (pderiv 6) hpol6'
    have hq6_6 : pderiv 6 q6 = 0 := pderiv_eq_zero_of_notMem_vars (fun hm ↦ by have := hq6_v hm; simp at this)
    have hp6_6 : pderiv 6 p6 = 0 := pderiv_eq_zero_of_notMem_vars (fun hm ↦ by have := hp6_v hm; simp at this)
    simp only [Derivation.leibniz, smul_eq_mul, hq6_6, hp6_6,
      pderiv_eq_zero_of_notMem_vars hN6'_no6, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hp6_ne
  have hD0'_const : ∃ κ0 : K, κ0 ≠ 0 ∧ D0' = C κ0 := by
    have hD0'_v : D0'.vars ⊆ {6} := by
      intro v hv; classical
      have hsub : D0'.vars ⊆ {0, 6} := (vars_sub_subset _).trans (union_subset
        ((vars_mul _ _).trans (union_subset hB1'_v ((vars_pderiv_subset 0 A0').trans hA0'_v)))
        ((vars_mul _ _).trans (union_subset hA0'_v ((vars_pderiv_subset 0 B1').trans hB1'_v))))
      have hv06 := hsub hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv06 ⊢
      exact hv06.resolve_left (fun h0 ↦ hD0'_no0 (h0 ▸ hv))
    obtain ⟨κ0, hκ0⟩ := exists_const_all2 (f := toRat D0') fun j ↦ by
      rw [pderivFrac_toRat]
      by_cases hj6 : j = 6
      · subst hj6; rw [hD0'_no6, toRat_zero]
      · rw [pderiv_eq_zero_of_notMem_vars (fun hm ↦ hj6 (mem_singleton.mp (hD0'_v hm))), toRat_zero]
    have hD0'_C : D0' = C κ0 := toRat_injective hκ0
    exact ⟨κ0, fun h0 ↦ hD0'_ne (by rw [hD0'_C, h0, map_zero]), hD0'_C⟩
  obtain ⟨κ0, hκ0_ne, hD0'_C⟩ := hD0'_const
  -- Now differentiate `q4 * (-A0' * B1' + X 6 * N6') = p4 * C κ0` wrt `6`: `-2 * q4 * A0' * pderiv 6 B1' = 0` ⇒ `pderiv 6 B1' = 0`!
  have hpol4' : q4 * (-A0' * B1' + X 6 * N6') = p4 * D0' := by
    have h1 := congrArg (C (c1 * d0 - d1 * c0) * ·) hpol4
    have h2 : q4 * ((X 4 - X 5) * (B' * pderiv 4 A' - A' * pderiv 4 B') +
        X 6 * (B' * pderiv 6 A' - A' * pderiv 6 B')) = p4 * (B' * pderiv 0 A' - A' * pderiv 0 B') := by
      have h3 : q6 * (q4 * ((X 4 - X 5) * (B' * pderiv 4 A' - A' * pderiv 4 B') +
          X 6 * (B' * pderiv 6 A' - A' * pderiv 6 B')) - p4 * (B' * pderiv 0 A' - A' * pderiv 0 B')) = 0 := by
        rw [hW_cov 4, hW_cov 6, hW_cov 0]
        linear_combination h1 + C (c1 * d0 - d1 * c0) * q4 * X 6 * hpol6
      exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hq6_ne)
    rw [hW4'_eq, hW6'_eq, hd0'_eq] at h2
    exact mul_right_cancel₀ h45_ne (by linear_combination h2)
  have hpd6_B1' : pderiv 6 B1' = 0 := by
    have h := congrArg (pderiv 6) hpol4'
    have hq4_6 : pderiv 6 q4 = 0 := pderiv_eq_zero_of_notMem_vars (fun hm ↦ by have := hq4_v hm; simp at this)
    have hp4_6 : pderiv 6 p4 = 0 := pderiv_eq_zero_of_notMem_vars (fun hm ↦ by have := hp4_v hm; simp at this)
    rw [hD0'_C, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hq4_6, hp4_6, pderiv_C,
      map_add, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      map_neg, pderiv_X, Pi.single_eq_same, pderiv_eq_zero_of_notMem_vars hN6'_no6] at h
    have h2 : C (2 : K) * (q4 * (A0' * pderiv 6 B1')) = 0 := by
      simp only [N6'] at h; rw [map_ofNat]; linear_combination -h
    have hC2 : (C (2 : K) : MvPolynomial (Fin 8) K) ≠ 0 := by rw [ne_eq, C_eq_zero]; norm_num
    exact (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hC2)).resolve_left hq4_ne)).resolve_left hA0'_ne
  -- Step 6: `B1' = C b1 * X 0 + C b0`, `A0' = a1 * X 6 + a0` with `B1' ∂₀ a1 - a1 ∂₀ B1' = 0` ⇒ `a1 = C lam * B1'`!
  have hB1'_v0 : B1'.vars ⊆ {0} := by
    intro v hv
    have hv06 := hB1'_v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv06 ⊢
    refine hv06.resolve_right fun h6 ↦ ?_
    have h1 := eq_pderiv_mul_X_add_of_deg_le_one (hB1'_MA 6)
    rw [hpd6_B1', zero_mul, zero_add] at h1
    subst h6; exact notMem_vars_evalVarZero 6 B1' (h1 ▸ hv)
  let a1 := pderiv 6 A0'
  let a0 := evalVarZero 6 A0'
  have hA0'_6 : A0' = a1 * X 6 + a0 := eq_pderiv_mul_X_add_of_deg_le_one (hA0'_MA 6)
  have ha1_v0 : a1.vars ⊆ {0} := by
    intro v hv
    have hv06 := hA0'_v (vars_pderiv_subset 6 A0' hv); simp only [Finset.mem_insert, Finset.mem_singleton] at hv06 ⊢
    exact hv06.resolve_right (fun h6 ↦ by subst h6; exact notMem_vars_pderiv_of_deg_le_one (hA0'_MA 6) hv)
  have ha0_v0 : a0.vars ⊆ {0} := by
    intro v hv
    have hsub0 : a0.vars ⊆ A0'.vars := fun u hu ↦ by
      obtain ⟨m, hm, hmu⟩ := (mem_vars_iff_mem_support u).mp hu
      simp only [a0, mem_support_iff, coeff_evalVarZero] at hm
      split_ifs at hm; exact (mem_vars_iff_mem_support u).mpr ⟨m, mem_support_iff.mpr hm, hmu⟩; exact absurd rfl hm
    have hv06 := hA0'_v (hsub0 hv); simp only [Finset.mem_insert, Finset.mem_singleton] at hv06 ⊢
    exact hv06.resolve_right (fun h6 ↦ by subst h6; exact notMem_vars_evalVarZero 6 A0' hv)
  have hD0'_split : B1' * pderiv 0 a1 - a1 * pderiv 0 B1' = 0 ∧ B1' * pderiv 0 a0 - a0 * pderiv 0 B1' = C κ0 := by
    have h := hD0'_C
    simp only [D0'] at h
    have hd0_A0' : pderiv 0 A0' = pderiv 0 a1 * X 6 + pderiv 0 a0 := by
      rw [hA0'_6]; simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_X,
        Pi.single_eq_of_ne (by decide : (6 : Fin 8) ≠ 0), mul_zero, zero_add]; ring
    rw [hd0_A0', hA0'_6] at h
    have hlin : (B1' * pderiv 0 a1 - a1 * pderiv 0 B1') * X 6 + (B1' * pderiv 0 a0 - a0 * pderiv 0 B1') = C κ0 := by
      linear_combination h
    have hno6 : ∀ R : MvPolynomial (Fin 8) K, R.vars ⊆ {0} → pderiv 6 R = 0 := fun R hR ↦
      pderiv_eq_zero_of_notMem_vars (fun hm ↦ by have := hR hm; simp at this)
    have h1 := congrArg (pderiv 6) hlin
    have hv1 : (B1' * pderiv 0 a1 - a1 * pderiv 0 B1').vars ⊆ {0} := by
      classical exact (vars_sub_subset _).trans (union_subset
        ((vars_mul _ _).trans (union_subset hB1'_v0 ((vars_pderiv_subset 0 a1).trans ha1_v0)))
        ((vars_mul _ _).trans (union_subset ha1_v0 ((vars_pderiv_subset 0 B1').trans hB1'_v0))))
    have hv2 : (B1' * pderiv 0 a0 - a0 * pderiv 0 B1').vars ⊆ {0} := by
      classical exact (vars_sub_subset _).trans (union_subset
        ((vars_mul _ _).trans (union_subset hB1'_v0 ((vars_pderiv_subset 0 a0).trans ha0_v0)))
        ((vars_mul _ _).trans (union_subset ha0_v0 ((vars_pderiv_subset 0 B1').trans hB1'_v0))))
    simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_eq_same, pderiv_C,
      hno6 _ hv1, hno6 _ hv2, mul_zero, add_zero, mul_one] at h1
    rw [h1, zero_mul, zero_add] at hlin
    exact ⟨h1, hlin⟩
  -- Hence `a1 = C lam * B1'` with `lam ≠ 0` (since `N6' = B1' * a1 ≠ 0`)!
  obtain ⟨lam, hlam_eq⟩ := exists_const_all2 (f := toRat a1 / toRat B1') fun j ↦ by
    by_cases hj0 : j = 0
    · subst hj0; rw [pderivFrac_div, pderivFrac_toRat, pderivFrac_toRat]
      have : toRat (pderiv 0 a1) * toRat B1' - toRat a1 * toRat (pderiv 0 B1') = 0 := by
        have := congrArg (toRat (K := K)) hD0'_split.1; simp only [toRat_sub, toRat_mul, toRat_zero] at this
        linear_combination this
      rw [this, zero_div]
    · exact pderivFrac_eq_zero_of_notMem_vars hB1'_ne
        (fun hm ↦ hj0 (mem_singleton.mp (ha1_v0 hm))) (fun hm ↦ hj0 (mem_singleton.mp (hB1'_v0 hm)))
  have ha1_eq : a1 = C lam * B1' := toRat_injective (by
    rw [toRat_mul]; exact (div_eq_iff (toRat_ne_zero_iff.mpr hB1'_ne)).mp hlam_eq)
  have hlam_ne : lam ≠ 0 := fun h0 ↦ hN6'_ne (by
    simp only [N6', hpd6_B1', mul_zero, sub_zero]; change B1' * a1 = 0; rw [ha1_eq, h0, map_zero, zero_mul, mul_zero])
  -- Write affine polynomials `a0 = C u1 * X 0 + C u0` and `B1' = C v1 * X 0 + C v0`!
  have haff0 : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → R.vars ⊆ {0} →
      ∃ c1 c0 : K, R = C c1 * X 0 + C c0 := fun R hR hRv ↦ by
    have hconst : ∀ Q : MvPolynomial (Fin 8) K, Q.vars ⊆ ∅ → Q = C (Q.coeff 0) := fun Q hQ ↦ by
      ext e; rw [coeff_C]; by_cases he : e = 0
      · subst he; simp
      · rw [ite_eq_right (Ne.symm he)]
        by_contra hne
        have ⟨i, hi⟩ : ∃ i : Fin 8, e i ≠ 0 := by by_contra hall; push Not at hall; exact he (Finsupp.ext hall)
        exact Finset.notMem_empty i (hQ ((mem_vars_iff_mem_support i).mpr ⟨e, mem_support_iff.mpr hne, Finsupp.mem_support_iff.mpr hi⟩))
    have h1 := eq_pderiv_mul_X_add_of_deg_le_one (hR 0)
    have hpv : (pderiv 0 R).vars ⊆ ∅ := fun v hv ↦ by
      have hv0 := mem_singleton.mp (hRv (vars_pderiv_subset 0 R hv))
      exact absurd (hv0 ▸ hv) (notMem_vars_pderiv_of_deg_le_one (hR 0))
    have hev : (evalVarZero 0 R).vars ⊆ ∅ := fun v hv ↦ by
      have hsub : (evalVarZero 0 R).vars ⊆ R.vars := fun u hu ↦ by
        obtain ⟨m, hm, hmu⟩ := (mem_vars_iff_mem_support u).mp hu
        simp only [mem_support_iff, coeff_evalVarZero] at hm
        split_ifs at hm; exact (mem_vars_iff_mem_support u).mpr ⟨m, mem_support_iff.mpr hm, hmu⟩; exact absurd rfl hm
      have hv0 := mem_singleton.mp (hRv (hsub hv))
      exact absurd (hv0 ▸ hv) (notMem_vars_evalVarZero 0 R)
    exact ⟨(pderiv 0 R).coeff 0, (evalVarZero 0 R).coeff 0, by rw [← hconst _ hpv, ← hconst _ hev]; exact h1⟩
  have ha0_MA : PolyMA a0 := fun v ↦ by
    have hle : a0.degreeOf v ≤ A0'.degreeOf v := by
      rw [degreeOf_eq_sup, degreeOf_eq_sup]; refine Finset.sup_mono fun m hm ↦ ?_
      simp only [a0, mem_support_iff, coeff_evalVarZero] at hm ⊢; split_ifs at hm; exact hm; exact absurd rfl hm
    exact hle.trans (hA0'_MA v)
  obtain ⟨u1, u0, ha0_aff⟩ := haff0 a0 ha0_MA ha0_v0
  obtain ⟨v1, v0, hB1'_aff⟩ := haff0 B1' hB1'_MA hB1'_v0
  have hdet_uv : u1 * v0 - u0 * v1 ≠ 0 := by
    have h := hD0'_split.2
    rw [ha0_aff, hB1'_aff] at h
    have hpd_aff : ∀ p q : K, pderiv 0 (C p * X 0 + C q : MvPolynomial (Fin 8) K) = C p := fun p q ↦ by
      simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X, Pi.single_eq_same,
        mul_one, mul_zero, add_zero]
    rw [hpd_aff u1 u0, hpd_aff v1 v0] at h
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (0 : K))) h
    simp only [map_sub, map_mul, map_add, eval_C, eval_X, mul_zero, zero_add] at hev
    intro h0; exact hκ0_ne (by linear_combination -hev + h0)
  -- Assemble `h0 := (-u1/lam, -u0/lam, v1, v0)` and `g := gmul (ginv (c1, d1, c0, d0)) (-lam, 0, 0, 1)`!
  let h0 : K × K × K × K := (-u1 / lam, -u0 / lam, v1, v0)
  have hh0 : gdet h0 ≠ 0 := by
    simp only [h0, gdet]
    have : -u1 / lam * v0 - -u0 / lam * v1 = -(u1 * v0 - u0 * v1) / lam := by field_simp [hlam_ne]; ring
    rw [this]; exact div_ne_zero (neg_ne_zero.mpr hdet_uv) hlam_ne
  let g1 : K × K × K × K := ginv (c1, d1, c0, d0)
  let g : K × K × K × K := (g1.1 * (-lam), g1.2.1, g1.2.2.1 * (-lam), g1.2.2.2)
  have hg : gdet g ≠ 0 := by
    have hg1 : gdet g1 ≠ 0 := gdet_ginv_ne_zero hdet_cd
    simp only [g, gdet] at hg1 ⊢
    have : g1.1 * -lam * g1.2.2.2 - g1.2.1 * (g1.2.2.1 * -lam) = -lam * gdet g1 := by simp [gdet]; ring
    rw [this]; exact mul_ne_zero (neg_ne_zero.mpr hlam_ne) hg1
  refine ⟨g, h0, hg, hh0, ?_⟩
  have hB1'_r : toRat B1' ≠ 0 := toRat_ne_zero_iff.mpr hB1'_ne
  have h45_r : toRat (X 4 : MvPolynomial (Fin 8) K) - toRat (X 5 : MvPolynomial (Fin 8) K) ≠ 0 := by
    rw [← toRat_sub]; exact toRat_ne_zero_iff.mpr h45_ne
  have hA'_div_B' : toRat A' / toRat B' =
      algebraMap K (RatF (Fin 8) K) (-lam) * ((mobRat h0 (toRat (X 0)) - toRat (X 6)) / (toRat (X 4) - toRat (X 5))) := by
    have htoC8 : ∀ c : K, toRat (C c : MvPolynomial (Fin 8) K) = algebraMap K (RatF (Fin 8) K) c := fun _ ↦ rfl
    rw [hA'_eq, hB'_eq, hA0'_6, ha1_eq, ha0_aff]
    simp only [mobRat, h0, toRat_mul, toRat_add, toRat_sub, htoC8, map_div₀, map_neg]
    have hB1'_r' : algebraMap K (RatF (Fin 8) K) v1 * toRat (X 0) + algebraMap K (RatF (Fin 8) K) v0 ≠ 0 := by
      rw [hB1'_aff] at hB1'_r; simpa only [toRat_add, toRat_mul, htoC8] using hB1'_r
    have hlam_r : algebraMap K (RatF (Fin 8) K) lam ≠ 0 := (map_ne_zero _).mpr hlam_ne
    rw [hB1'_aff]; simp only [toRat_add, toRat_mul, htoC8]
    field_simp [hB1'_r', h45_r, hlam_r]; ring
  have hB'_r : toRat B' ≠ 0 := by
    rw [hB'_eq, toRat_mul, toRat_sub]; exact mul_ne_zero hB1'_r h45_r
  have hinv_AB : toRat A / toRat B = mobRat g1 (toRat A' / toRat B') := by
    have htoC8 : ∀ c : K, toRat (C c : MvPolynomial (Fin 8) K) = algebraMap K (RatF (Fin 8) K) c := fun _ ↦ rfl
    simp only [mobRat, g1, ginv, gadj, A', B', map_neg, toRat_add, toRat_mul, htoC8]
    have hB'' : algebraMap K (RatF (Fin 8) K) c0 * toRat A + algebraMap K _ d0 * toRat B ≠ 0 := by
      simpa only [B', toRat_add, toRat_mul, htoC8] using hB'_r
    set K8 := algebraMap K (RatF (Fin 8) K)
    set num' := K8 c1 * toRat A + K8 d1 * toRat B
    set den' := K8 c0 * toRat A + K8 d0 * toRat B
    have hden' : den' ≠ 0 := hB''
    have hnum_eq : K8 d0 * (num' / den') + -K8 d1 = (K8 d0 * num' - K8 d1 * den') / den' := by
      rw [eq_div_iff hden', add_mul, mul_assoc, div_mul_cancel₀ _ hden']; ring
    have hden_eq : -K8 c0 * (num' / den') + K8 c1 = (-K8 c0 * num' + K8 c1 * den') / den' := by
      rw [eq_div_iff hden', add_mul, mul_assoc, div_mul_cancel₀ _ hden']
    rw [hnum_eq, hden_eq, div_div_div_cancel_right₀ hden']
    have hdet_r : K8 c1 * K8 d0 - K8 d1 * K8 c0 ≠ 0 := by
      rw [← map_mul, ← map_mul, ← map_sub]; exact (map_ne_zero _).mpr hdet_cd
    have hd_ne : -K8 c0 * num' + K8 c1 * den' ≠ 0 := by
      rw [show -K8 c0 * num' + K8 c1 * den' = (K8 c1 * K8 d0 - K8 d1 * K8 c0) * toRat B by
        simp only [num', den']; ring]
      exact mul_ne_zero hdet_r hB_r
    rw [div_eq_div_iff hB_r hd_ne]
    simp only [num', den']; ring
  rw [hinv_AB, hA'_div_B']
  simp only [mobRat, g, map_mul, map_neg]; ring

/-- Helper: `false_of_support_45` — Case 2C when `v 0 ≠ 0, v 1 ≠ 0, v 2 = 0`. -/
theorem false_of_support_45 [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {r₁ r₂ r₃ k₁ k₂ : Fin 3} {v : Fin 3 → RatF (Fin 8) K} {α0 β0 : K}
    (hr31 : r₃ ≠ r₁) (hr32 : r₃ ≠ r₂)
    (hmin : d.omega0 r₁ k₁ * d.omega0 r₂ k₂ - d.omega0 r₁ k₂ * d.omega0 r₂ k₁ ≠ 0)
    (hmv : ∀ r : Fin 3, (d.omega0 *ᵥ v) r = 0)
    (hv_pd : ∀ k : Fin 3, ∀ j ∉ ({4, 5, 6} : Finset (Fin 8)), pderivFrac j (v k) = 0)
    (hlk : ∀ k : Fin 3, d.omega0 r₃ k =
      algebraMap K (RatF (Fin 8) K) α0 * d.omega0 r₁ k + algebraMap K (RatF (Fin 8) K) β0 * d.omega0 r₂ k)
    (hv0 : v 0 ≠ 0) (hv1 : v 1 ≠ 0) (hv2 : v 2 = 0)
    {w V0 V1 : Fin 6 → RatF (Fin 8) K}
    (hw_ne : ∃ m : Fin 6, w m ≠ 0)
    (hw_om : ∀ ℓ : Fin 4, ∀ r : Fin 3, (omega0At d ℓ *ᵥ (fun k ↦ w (edgeSlot ℓ k))) r = 0)
    (hV0_om : ∀ ℓ : Fin 4, (omega0At d ℓ *ᵥ (fun k ↦ V0 (edgeSlot ℓ k))) r₁ = 1 ∧
                           (omega0At d ℓ *ᵥ (fun k ↦ V0 (edgeSlot ℓ k))) r₂ = 0)
    (hV1_om : ∀ ℓ : Fin 4, (omega0At d ℓ *ᵥ (fun k ↦ V1 (edgeSlot ℓ k))) r₁ = 0 ∧
                           (omega0At d ℓ *ᵥ (fun k ↦ V1 (edgeSlot ℓ k))) r₂ = 1)
    (hw_up : ∀ u : Fin 4,
      ∑ k : Fin 3, (evenJac d ⟨4 + u.val, by omega⟩ ⟨1 + (starSlot u k).val, by omega⟩ /
        evenJac d ⟨4 + u.val, by omega⟩ 7) * w (starSlot u k) =
      ∑ k : Fin 3, (evenJac d 4 ⟨1 + (starSlot 0 k).val, by omega⟩ /
        evenJac d 4 7) * w (starSlot 0 k))
    (hV0_up : ∀ u : Fin 4,
      ∑ k : Fin 3, (evenJac d ⟨4 + u.val, by omega⟩ ⟨1 + (starSlot u k).val, by omega⟩ /
        evenJac d ⟨4 + u.val, by omega⟩ 7) * V0 (starSlot u k) =
      ∑ k : Fin 3, (evenJac d 4 ⟨1 + (starSlot 0 k).val, by omega⟩ /
        evenJac d 4 7) * V0 (starSlot 0 k))
    (hV1_up : ∀ u : Fin 4,
      ∑ k : Fin 3, (evenJac d ⟨4 + u.val, by omega⟩ ⟨1 + (starSlot u k).val, by omega⟩ /
        evenJac d ⟨4 + u.val, by omega⟩ 7) * V1 (starSlot u k) =
      ∑ k : Fin 3, (evenJac d 4 ⟨1 + (starSlot 0 k).val, by omega⟩ /
        evenJac d 4 7) * V1 (starSlot 0 k)) :
    False := by
  obtain ⟨f, p0, μ, κ, a1, c1, a2, c2, hf_ne, hf_v, hkill_f', hμ_det, hp0_μ, hκ_ne, hfp0'_κ,
    hom12, hom22, hcomb1, hcomb2, hodd1, hodd2, hodd_pde3⟩ :=
    support45_pde_data d hirr hMA hvars hGA hr31 hr32 hmin hmv hv_pd hlk hv0 hv1 hv2
      hw_ne hw_om hV0_om hV1_om hw_up hV0_up hV1_up
  set s5 := ratPerm2 (K := K) (Equiv.swap 4 5)
  set s6 := ratPerm2 (K := K) (Equiv.swap 4 6)
  let fvec : Fin 3 → RatF (Fin 8) K := ![f, s5 f, 0]
  have hkill_f : ∀ r : Fin 3, (d.omega0 *ᵥ fvec) r = 0 := fun r ↦ by
    simpa only [mulVec, dotProduct, Fin.sum_univ_three, fvec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_zero, add_zero] using hkill_f' r
  let Rodd (k : Fin 3) : RatF (Fin 8) K := pderivFrac ⟨1 + k.val, by omega⟩ d.Psi / pderivFrac 7 d.Psi
  let fs (s : Fin 8) : RatF (Fin 8) K := ratPerm2 (Equiv.swap 4 s) f
  let ps (s : Fin 8) : RatF (Fin 8) K := ratPerm2 (Equiv.swap 4 s) p0
  have hodd_pde12 :
      (∀ j ∈ ({1, 2, 3} : Finset (Fin 8)), pderivFrac j (Rodd 0 * fs 1) = 0) ∧
      Rodd 1 * fs 2 + Rodd 2 * fs 3 = 0 := ⟨hodd1, hodd2⟩
  have hodd_pde3' : ∀ j ∈ ({1, 2, 3} : Finset (Fin 8)),
      pderivFrac j ((ps 2 - ps 3) * fs 2 * Rodd 1 + ps 1 * fs 1 * Rodd 0) = 0 := hodd_pde3
  -- Step 8: Pull back `P` and `d` by `g := ginv μ` (`p0(mobRat g t) = t` and `emb (f(X s)) = κ * (gdet g / den s^2)`)!
  let g : K × K × K × K := ginv μ
  have hg : gdet g ≠ 0 := gdet_ginv_ne_zero hμ_det
  let P' : MvPolynomial (Fin 8) K := cubePull P (fun _ ↦ g)
  let d' : ParityPencilData P' := d.cubePullConst g
  have hMA' : PolyMA P' := polyMA_cubePull P (fun _ ↦ g)
  have hirr' : Irreducible P' := irreducible_cubePull_const hirr hMA hvars hg
  have hvars' : P'.vars = Finset.univ := vars_cubePull_const hirr hMA hvars hg
  have hGA' : GenericAgree (evalP P') := genericAgree_cubePull_const_of_irred_full hirr hMA hvars hGA hg
  obtain ⟨hden, hemb_inj, hPhi', hPsi', hpd_Phi', hpd_Psi'⟩ := cubePullConst_Phi_Psi_pderiv d hirr hvars hg
  let emb : MvPolynomial (Fin 8) K →ₐ[K] RatF (Fin 8) K := aeval (fun s : Fin 8 ↦ mobRat g (toRat (X s)))
  let den : Fin 8 → RatF (Fin 8) K := fun s ↦ algebraMap K _ g.2.2.1 * toRat (X s) + algebraMap K _ g.2.2.2
  -- Lift `emb` to a field homomorphism `embF : RatF (Fin 8) K →+* RatF (Fin 8) K`!
  let embF : RatF (Fin 8) K →+* RatF (Fin 8) K :=
    IsFractionRing.lift (g := emb.toRingHom) (fun x y h ↦ sub_eq_zero.mp (by
      by_contra hne; exact hemb_inj (x - y) hne (by simp only [map_sub]; exact sub_eq_zero.mpr h)))
  have hembF_toRat : ∀ Q : MvPolynomial (Fin 8) K, embF (toRat Q) = emb Q :=
    fun Q ↦ IsFractionRing.lift_algebraMap _ Q
  have hembF_C : ∀ c : K, embF (algebraMap K (RatF (Fin 8) K) c) = algebraMap K (RatF (Fin 8) K) c := fun c ↦ by
    change embF (toRat (C c : MvPolynomial (Fin 8) K)) = _; rw [hembF_toRat]; simp [emb]
  have hpd_embF : ∀ (s : Fin 8) (r : RatF (Fin 8) K),
      pderivFrac s (embF r) = (algebraMap K _ (gdet g) / den s ^ 2) * embF (pderivFrac s r) := by
    intro s r
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 8) K) r
    have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
    change pderivFrac s (embF (toRat a / toRat b)) =
      (algebraMap K _ (gdet g) / den s ^ 2) * embF (pderivFrac s (toRat a / toRat b))
    simp only [map_div₀, hembF_toRat, pderivFrac_div, pderivFrac_toRat, map_sub, map_mul, map_pow]
    have hpa : ∀ F : MvPolynomial (Fin 8) K, pderivFrac s (emb F) =
        (algebraMap K _ (gdet g) / den s ^ 2) * emb (pderiv s F) := fun F ↦ by
      rw [pderivFrac_aeval_mv, Finset.sum_eq_single s]
      · have hd : pderivFrac s (mobRat g (toRat (X s))) = algebraMap K _ (gdet g) / den s ^ 2 := by
          simp only [mobRat, den, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
            pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one, zero_mul, zero_add, add_zero, mul_one,
            gdet, map_sub, map_mul]; ring
        rw [hd, mul_comm]
      · intro i _ his
        simp only [mobRat, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
          pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne his, toRat_zero,
          zero_mul, mul_zero, add_zero, sub_self, zero_div, mul_zero]
      · intro h; exact absurd (Finset.mem_univ s) h
    rw [hpa a, hpa b]; ring
  -- Key chain-rule identities: `embF (ps s) = toRat (X s)` and `embF (fs s) = κ * (gdet g / den s ^ 2)`!
  have hemb_ps : ∀ s : Fin 8, embF (ps s) = toRat (X s) := fun s ↦ by
    have hps_μ : ps s = mobRat μ (toRat (X s)) := by
      simp only [ps, hp0_μ, mobRat, map_div₀, map_add, map_mul, ratPerm2_algebraMap, ratPerm2_toRat, rename_X]
      simp
    rw [hps_μ]; simp only [mobRat, map_div₀, map_add, map_mul, hembF_C, hembF_toRat, emb, aeval_X]
    have hmu_eq : mobRat μ (mobRat g (toRat (X s))) = toRat (X s) := by
      have hgg : ginv g = μ := by rcases μ with ⟨μ1, μ2, μ3, μ4⟩; simp [g, ginv, gadj]
      have h := mobRat_inv_cancel hg (hden s)
      rwa [hgg] at h
    exact hmu_eq
  have hemb_fs : ∀ s : Fin 8, embF (fs s) = algebraMap K (RatF (Fin 8) K) κ * (algebraMap K _ (gdet g) / den s ^ 2) := fun s ↦ by
    have hfp_s : fs s * pderivFrac s (ps s) = algebraMap K (RatF (Fin 8) K) κ := by
      have h := congrArg (ratPerm2 (Equiv.swap 4 s)) hfp0'_κ
      rw [map_mul, ratPerm2_algebraMap] at h
      have hpd : ratPerm2 (Equiv.swap 4 s) (pderivFrac 4 p0) = pderivFrac s (ps s) := by
        simp only [ps, pderivFrac_ratPerm2, Equiv.symm_swap, Equiv.swap_apply_right]
      rwa [hpd] at h
    have h1 := congrArg embF hfp_s
    rw [map_mul, hembF_C] at h1
    have h2 := congrArg (pderivFrac s) (hemb_ps s)
    rw [hpd_embF s (ps s), pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one] at h2
    have hfac_ne : algebraMap K (RatF (Fin 8) K) (gdet g) / den s ^ 2 ≠ 0 :=
      div_ne_zero ((map_ne_zero _).mpr hg) (pow_ne_zero 2 (hden s))
    have hemb_ps' : embF (pderivFrac s (ps s)) = 1 / (algebraMap K _ (gdet g) / den s ^ 2) :=
      (eq_div_iff hfac_ne).mpr (by linear_combination h2)
    rw [hemb_ps', mul_one_div, div_eq_iff hfac_ne] at h1
    exact h1
  -- Transport `pderivFrac s d'.Phi = (gdet g / den s^2) * embF (pderivFrac s d.Phi)` and similarly `d'.Psi`!
  have hpd_Phi'_emb : ∀ s : Fin 8, pderivFrac s d'.Phi = (algebraMap K _ (gdet g) / den s ^ 2) * embF (pderivFrac s d.Phi) := fun s ↦ by
    rw [hpd_Phi' s, d.pderivFrac_Phi_eq s, map_div₀, map_pow, hembF_toRat, hembF_toRat]
  have hpd_Psi'_emb : ∀ s : Fin 8, pderivFrac s d'.Psi = (algebraMap K _ (gdet g) / den s ^ 2) * embF (pderivFrac s d.Psi) := fun s ↦ by
    rw [hpd_Psi' s, d.pderivFrac_Psi_eq s, map_div₀, map_pow, hembF_toRat, hembF_toRat]
  -- Verify the 3 even PDEs on `d'` and extract `d'.Phi = mobRat g_e ((mobRat h0 (X 0) - X 6) / (X 4 - X 5))`!
  have hκ_r : algebraMap K (RatF (Fin 8) K) κ ≠ 0 := (map_ne_zero _).mpr hκ_ne
  have hfac_eq : ∀ s : Fin 8, (algebraMap K _ (gdet g) / den s ^ 2) = embF (fs s) / algebraMap K _ κ := fun s ↦ by
    rw [hemb_fs s]; field_simp [hκ_r]
  have hden_free : ∀ (a b : Fin 8), a ≠ b → pderivFrac a (den b) = 0 := fun a b hab ↦ by
    simp only [den, pderivFrac_add, pderivFrac_mul, pderivFrac_C, pderivFrac_toRat, pderiv_X,
      Pi.single_eq_of_ne hab.symm, toRat_zero, zero_mul, mul_zero, add_zero]
  have hfs4_eq : fs 4 = f := by simp only [fs, Equiv.swap_self]; exact ratPerm2_refl f
  have hps4_eq : ps 4 = p0 := by simp only [ps, Equiv.swap_self]; exact ratPerm2_refl p0
  have h45_d' : pderivFrac 4 d'.Phi + pderivFrac 5 d'.Phi = 0 := by
    rw [hpd_Phi'_emb 4, hpd_Phi'_emb 5, hfac_eq 4, hfac_eq 5]
    have hPhi0 : pderivFrac 0 d.Phi ≠ 0 := d.pderivFrac_Phi_ne_zero hirr hvars (by decide)
    have hDPhi : fs 4 * pderivFrac 4 d.Phi + fs 5 * pderivFrac 5 d.Phi = 0 := by
      have h4 := d.neg_pderivFrac_Phi_div_zero hirr hvars 0
      have h5 := d.neg_pderivFrac_Phi_div_zero hirr hvars 1
      simp only [ParityPencilData.evenSlot3, Matrix.cons_val_zero, Matrix.cons_val_one] at h4 h5
      have h4' : pderivFrac 4 d.Phi = -pderivFrac 0 d.Phi * (d.omega0 0 0 + d.omega0 1 0 * toRat (X 0) + d.omega0 2 0 * toRat (X 0) ^ 2) := by
        rw [div_eq_iff hPhi0] at h4; linear_combination -h4
      have h5' : pderivFrac 5 d.Phi = -pderivFrac 0 d.Phi * (d.omega0 0 1 + d.omega0 1 1 * toRat (X 0) + d.omega0 2 1 * toRat (X 0) ^ 2) := by
        rw [div_eq_iff hPhi0] at h5; linear_combination -h5
      rw [hfs4_eq, h4', h5']
      have k0 := hkill_f 0; have k1 := hkill_f 1; have k2 := hkill_f 2
      simp only [mulVec, dotProduct, Fin.sum_univ_three, fvec, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mul_zero, add_zero] at k0 k1 k2
      linear_combination -pderivFrac 0 d.Phi * (k0 + k1 * toRat (X 0) + k2 * toRat (X 0) ^ 2)
    have h1 := congrArg embF hDPhi
    simp only [map_add, map_mul, map_zero] at h1
    field_simp [hκ_r]; linear_combination h1
  have hr12 : r₁ ≠ r₂ := fun h ↦ hmin (by subst h; ring)
  have hall_r : ∀ r : Fin 3, r = r₁ ∨ r = r₂ ∨ r = r₃ := fun r ↦ by
    have h12 : r₁.val ≠ r₂.val := fun h ↦ hr12 (Fin.ext h)
    have h31 : r₃.val ≠ r₁.val := fun h ↦ hr31 (Fin.ext h)
    have h32 : r₃.val ≠ r₂.val := fun h ↦ hr32 (Fin.ext h)
    rcases (by omega : r.val = r₁.val ∨ r.val = r₂.val ∨ r.val = r₃.val) with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  have h60_d' : ∀ j ∈ ({4, 5, 6} : Finset (Fin 8)),
      pderivFrac j (pderivFrac 6 d'.Phi / pderivFrac 0 d'.Phi) = 0 := by
    -- Show `fs 6 * (pderivFrac 6 d.Phi / pderivFrac 0 d.Phi)` is a polynomial in `X 0` alone!
    have h60_const : ∀ r : Fin 3, ∃ c_r : K, d.omega0 r 2 * s6 f = algebraMap K (RatF (Fin 8) K) c_r := fun r ↦ by
      have hf6_ne : s6 f ≠ 0 := (map_ne_zero s6).mpr hf_ne
      rcases hall_r r with rfl | rfl | rfl
      · exact ⟨c1, by rw [hom12, div_mul_cancel₀ _ hf6_ne]⟩
      · exact ⟨c2, by rw [hom22, div_mul_cancel₀ _ hf6_ne]⟩
      · refine ⟨α0 * c1 + β0 * c2, ?_⟩
        rw [hlk 2, add_mul, mul_assoc, mul_assoc, hom12, hom22, div_mul_cancel₀ _ hf6_ne, div_mul_cancel₀ _ hf6_ne,
          map_add, map_mul, map_mul]
    obtain ⟨q0, hq0⟩ := h60_const 0; obtain ⟨q1, hq1⟩ := h60_const 1; obtain ⟨q2, hq2⟩ := h60_const 2
    have hrat6 : pderivFrac 6 d'.Phi / pderivFrac 0 d'.Phi =
        -(den 0 ^ 2 / (algebraMap K _ (gdet g) * algebraMap K _ κ)) *
        (algebraMap K _ q0 + algebraMap K _ q1 * mobRat g (toRat (X 0)) +
          algebraMap K _ q2 * mobRat g (toRat (X 0)) ^ 2) := by
      rw [hpd_Phi'_emb 6, hpd_Phi'_emb 0, hfac_eq 6]
      have hPhi0 : pderivFrac 0 d.Phi ≠ 0 := d.pderivFrac_Phi_ne_zero hirr hvars (by decide)
      have h6_eq : fs 6 * (pderivFrac 6 d.Phi / pderivFrac 0 d.Phi) =
          -(algebraMap K _ q0 + algebraMap K _ q1 * toRat (X 0) + algebraMap K _ q2 * toRat (X 0) ^ 2) := by
        have h := d.neg_pderivFrac_Phi_div_zero hirr hvars 2
        simp only [ParityPencilData.evenSlot3, Matrix.cons_val] at h
        have h1 : pderivFrac 6 d.Phi / pderivFrac 0 d.Phi =
            -(d.omega0 0 2 + d.omega0 1 2 * toRat (X 0) + d.omega0 2 2 * toRat (X 0) ^ 2) := by
          linear_combination -h
        rw [h1]; change s6 f * _ = _
        calc s6 f * -(d.omega0 0 2 + d.omega0 1 2 * toRat (X 0) + d.omega0 2 2 * toRat (X 0) ^ 2)
            = -(d.omega0 0 2 * s6 f + (d.omega0 1 2 * s6 f) * toRat (X 0) + (d.omega0 2 2 * s6 f) * toRat (X 0) ^ 2) := by ring
          _ = _ := by rw [hq0, hq1, hq2]
      have h1 := congrArg embF h6_eq
      simp only [map_mul, map_div₀, map_neg, map_add, map_pow, hembF_C, hembF_toRat, emb, aeval_X] at h1
      have hPhi0_e : embF (pderivFrac 0 d.Phi) ≠ 0 := (map_ne_zero embF).mpr hPhi0
      have hg_r : algebraMap K (RatF (Fin 8) K) (gdet g) ≠ 0 := (map_ne_zero _).mpr hg
      field_simp [hPhi0_e, hκ_r, hg_r, hden 0] at h1 ⊢
      linear_combination den 0 ^ 2 * h1
    intro j hj
    have hj0 : j ≠ 0 := fun h ↦ absurd (h ▸ hj) (by decide)
    have hm0 : pderivFrac j (mobRat g (toRat (X 0))) = 0 := by
      simp only [mobRat, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
        pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne hj0.symm, toRat_zero,
        zero_mul, mul_zero, add_zero, sub_self, zero_div]
    rw [hrat6]
    simp only [pderivFrac_mul, pderivFrac_neg, pderivFrac_div, pderivFrac_add, pderivFrac_C, sq,
      hden_free j 0 hj0, hm0, zero_mul, mul_zero, add_zero, sub_self, neg_zero, zero_div]
  have h460_d' : ∀ j ∈ ({4, 5, 6} : Finset (Fin 8)),
      pderivFrac j (((toRat (X 4) - toRat (X 5)) * pderivFrac 4 d'.Phi +
        toRat (X 6) * pderivFrac 6 d'.Phi) / pderivFrac 0 d'.Phi) = 0 := by
    have h46_const : ∀ r : Fin 3, ∃ b_r : K,
        d.omega0 r 0 * f * (p0 - s5 p0) + d.omega0 r 2 * s6 f * s6 p0 = algebraMap K (RatF (Fin 8) K) b_r := fun r ↦ by
      rcases hall_r r with rfl | rfl | rfl
      · exact ⟨a1, hcomb1⟩
      · exact ⟨a2, hcomb2⟩
      · refine ⟨α0 * a1 + β0 * a2, ?_⟩
        rw [hlk 0, hlk 2, map_add, map_mul, map_mul]
        linear_combination algebraMap K _ α0 * hcomb1 + algebraMap K _ β0 * hcomb2
    obtain ⟨b0', hb0'⟩ := h46_const 0; obtain ⟨b1', hb1'⟩ := h46_const 1; obtain ⟨b2', hb2'⟩ := h46_const 2
    have hrat46 : ((toRat (X 4) - toRat (X 5)) * pderivFrac 4 d'.Phi + toRat (X 6) * pderivFrac 6 d'.Phi) /
        pderivFrac 0 d'.Phi =
        -(den 0 ^ 2 / (algebraMap K _ (gdet g) * algebraMap K _ κ)) *
        (algebraMap K _ b0' + algebraMap K _ b1' * mobRat g (toRat (X 0)) +
          algebraMap K _ b2' * mobRat g (toRat (X 0)) ^ 2) := by
      rw [hpd_Phi'_emb 4, hpd_Phi'_emb 6, hpd_Phi'_emb 0, hfac_eq 4, hfac_eq 6]
      have hPhi0 : pderivFrac 0 d.Phi ≠ 0 := d.pderivFrac_Phi_ne_zero hirr hvars (by decide)
      have h46_eq : ((ps 4 - ps 5) * fs 4 * pderivFrac 4 d.Phi + ps 6 * fs 6 * pderivFrac 6 d.Phi) / pderivFrac 0 d.Phi =
          -(algebraMap K _ b0' + algebraMap K _ b1' * toRat (X 0) + algebraMap K _ b2' * toRat (X 0) ^ 2) := by
        have h4 := d.neg_pderivFrac_Phi_div_zero hirr hvars 0
        have h6 := d.neg_pderivFrac_Phi_div_zero hirr hvars 2
        simp only [ParityPencilData.evenSlot3, Matrix.cons_val_zero, Matrix.cons_val] at h4 h6
        have h4' : pderivFrac 4 d.Phi / pderivFrac 0 d.Phi =
            -(d.omega0 0 0 + d.omega0 1 0 * toRat (X 0) + d.omega0 2 0 * toRat (X 0) ^ 2) := by linear_combination -h4
        have h6' : pderivFrac 6 d.Phi / pderivFrac 0 d.Phi =
            -(d.omega0 0 2 + d.omega0 1 2 * toRat (X 0) + d.omega0 2 2 * toRat (X 0) ^ 2) := by linear_combination -h6
        rw [add_div, mul_div_assoc, mul_div_assoc, h4', h6', hfs4_eq, hps4_eq]
        change (p0 - s5 p0) * f * _ + s6 p0 * s6 f * _ = _
        linear_combination -hb0' - hb1' * toRat (X 0) - hb2' * toRat (X 0) ^ 2
      have h1 := congrArg embF h46_eq
      simp only [map_div₀, map_add, map_mul, map_sub, map_neg, map_pow, hemb_ps, hembF_C, hembF_toRat, emb, aeval_X] at h1
      have hPhi0_e : embF (pderivFrac 0 d.Phi) ≠ 0 := (map_ne_zero embF).mpr hPhi0
      have hg_r : algebraMap K (RatF (Fin 8) K) (gdet g) ≠ 0 := (map_ne_zero _).mpr hg
      field_simp [hPhi0_e, hκ_r, hg_r, hden 0] at h1 ⊢
      linear_combination den 0 ^ 2 * h1
    intro j hj
    have hj0 : j ≠ 0 := fun h ↦ absurd (h ▸ hj) (by decide)
    have hm0 : pderivFrac j (mobRat g (toRat (X 0))) = 0 := by
      simp only [mobRat, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
        pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne hj0.symm, toRat_zero,
        zero_mul, mul_zero, add_zero, sub_self, zero_div]
    rw [hrat46]
    simp only [pderivFrac_mul, pderivFrac_neg, pderivFrac_div, pderivFrac_add, pderivFrac_C, sq,
      hden_free j 0 hj0, hm0, zero_mul, mul_zero, add_zero, sub_self, neg_zero, zero_div]
  obtain ⟨hAB_rp', hCD_rp'⟩ := isRelPrime_AB_and_CD d' hirr' hvars'
  obtain ⟨g_e, h0_m, hge_det, hh0_det, hPhi'_mob⟩ := exists_mob_P6_of_pdes d'.hA_MA d'.hB_MA d'.hA_vars d'.hB_vars
    hAB_rp' (d'.B_ne_zero hirr' hvars') (d'.wronskian_even_ne_zero hirr' hvars' (by decide))
    (d'.wronskian_even_ne_zero hirr' hvars' (by decide)) (d'.wronskian_even_ne_zero hirr' hvars' (by decide))
    h45_d' h60_d' h460_d'
  -- Step 9: Apply `exists_mob_P6_of_pdes` to `d'.revData` (using the 3 odd PDEs `hodd_pde12, hodd_pde3`)!
  let dr' := d'.revData
  let revPerm : Equiv.Perm (Fin 8) := Fin.revPerm
  have hrev_vars : (CornerReversal.revPoly P').vars = Finset.univ := by
    ext v; have h := CornerReversal.degreeOf_revPoly P' v
    rw [mem_vars_iff_degreeOf_ne_zero, h, ← mem_vars_iff_degreeOf_ne_zero, hvars']; simp
  have hrev_irr : Irreducible (CornerReversal.revPoly P') := by
    have hre : CornerReversal.revPoly P' = rename revPerm P' := rfl
    rw [hre]; exact (MulEquiv.irreducible_iff (renameEquiv K revPerm).toMulEquiv).mpr hirr'
  obtain ⟨hAB_rev_rp, _⟩ := isRelPrime_AB_and_CD dr' hrev_irr hrev_vars
  have hdr'_Phi : dr'.Phi = ratPerm2 revPerm d'.Psi := by
    simp only [dr', ParityPencilData.revData, ParityPencilData.Phi, ParityPencilData.Psi, map_div₀, ratPerm2_toRat]
    rfl
  have hpd_dr' : ∀ s : Fin 8, pderivFrac s dr'.Phi = ratPerm2 revPerm (pderivFrac (revPerm s) d'.Psi) := fun s ↦ by
    rw [hdr'_Phi, pderivFrac_ratPerm2]
    have : revPerm.symm s = revPerm s := by fin_cases s <;> rfl
    rw [this]
  have h23_d' : pderivFrac 2 d'.Psi + pderivFrac 3 d'.Psi = 0 := by
    rw [hpd_Psi'_emb 2, hpd_Psi'_emb 3, hfac_eq 2, hfac_eq 3]
    have hPsi7 : pderivFrac 7 d.Psi ≠ 0 := d.pderivFrac_Psi_ne_zero hirr hvars (by decide)
    have hD : fs 2 * pderivFrac 2 d.Psi + fs 3 * pderivFrac 3 d.Psi = 0 := by
      have h := hodd_pde12.2
      change (pderivFrac 2 d.Psi / pderivFrac 7 d.Psi) * fs 2 + (pderivFrac 3 d.Psi / pderivFrac 7 d.Psi) * fs 3 = 0 at h
      field_simp [hPsi7] at h; linear_combination h
    have h1 := congrArg embF hD; simp only [map_add, map_mul, map_zero] at h1
    field_simp [hκ_r]; rw [mul_zero]; exact h1
  have h45_dr' : pderivFrac 4 dr'.Phi + pderivFrac 5 dr'.Phi = 0 := by
    rw [hpd_dr' 4, hpd_dr' 5, ← map_add]
    have h4 : revPerm 4 = 3 := rfl; have h5 : revPerm 5 = 2 := rfl
    rw [h4, h5, add_comm, h23_d', map_zero]
  have h17_d' : ∀ j ∈ ({1, 2, 3} : Finset (Fin 8)),
      pderivFrac j (pderivFrac 1 d'.Psi / pderivFrac 7 d'.Psi) = 0 := by
    intro j hj
    have hj7 : j ≠ 7 := fun h ↦ absurd (h ▸ hj) (by decide)
    rw [hpd_Psi'_emb 1, hpd_Psi'_emb 7, hfac_eq 1]
    have hrat : embF (fs 1) / algebraMap K _ κ * embF (pderivFrac 1 d.Psi) /
        (algebraMap K _ (gdet g) / den 7 ^ 2 * embF (pderivFrac 7 d.Psi)) =
        (den 7 ^ 2 / (algebraMap K _ (gdet g) * algebraMap K _ κ)) * embF (Rodd 0 * fs 1) := by
      change _ = _ * embF ((pderivFrac 1 d.Psi / pderivFrac 7 d.Psi) * fs 1)
      simp only [map_mul, map_div₀]
      have h7 : embF (pderivFrac 7 d.Psi) ≠ 0 := (map_ne_zero embF).mpr (d.pderivFrac_Psi_ne_zero hirr hvars (by decide))
      have hg_r : algebraMap K (RatF (Fin 8) K) (gdet g) ≠ 0 := (map_ne_zero _).mpr hg
      field_simp [h7, hκ_r, hg_r, hden 7]
    rw [hrat, pderivFrac_mul, hpd_embF j (Rodd 0 * fs 1), hodd_pde12.1 j hj, map_zero, mul_zero, mul_zero, add_zero]
    simp only [pderivFrac_div, pderivFrac_C, sq, pderivFrac_mul, hden_free j 7 hj7,
      zero_mul, mul_zero, add_zero, sub_self, zero_div]
  have h60_dr' : ∀ j ∈ ({4, 5, 6} : Finset (Fin 8)),
      pderivFrac j (pderivFrac 6 dr'.Phi / pderivFrac 0 dr'.Phi) = 0 := fun j hj ↦ by
    rw [hpd_dr' 6, hpd_dr' 0, ← map_div₀, pderivFrac_ratPerm2]
    have h6 : revPerm 6 = 1 := rfl; have h0 : revPerm 0 = 7 := rfl
    rw [h6, h0, h17_d' (revPerm.symm j) (by simp at hj; rcases hj with rfl | rfl | rfl <;> decide), map_zero]
  have h217_d' : ∀ j ∈ ({1, 2, 3} : Finset (Fin 8)),
      pderivFrac j (((toRat (X 2) - toRat (X 3)) * pderivFrac 2 d'.Psi +
        toRat (X 1) * pderivFrac 1 d'.Psi) / pderivFrac 7 d'.Psi) = 0 := by
    intro j hj
    have hj7 : j ≠ 7 := fun h ↦ absurd (h ▸ hj) (by decide)
    rw [hpd_Psi'_emb 2, hpd_Psi'_emb 1, hpd_Psi'_emb 7, hfac_eq 2, hfac_eq 1]
    have hrat : ((toRat (X 2) - toRat (X 3)) * (embF (fs 2) / algebraMap K _ κ * embF (pderivFrac 2 d.Psi)) +
        toRat (X 1) * (embF (fs 1) / algebraMap K _ κ * embF (pderivFrac 1 d.Psi))) /
        (algebraMap K _ (gdet g) / den 7 ^ 2 * embF (pderivFrac 7 d.Psi)) =
        (den 7 ^ 2 / (algebraMap K _ (gdet g) * algebraMap K _ κ)) *
          embF ((ps 2 - ps 3) * fs 2 * Rodd 1 + ps 1 * fs 1 * Rodd 0) := by
      change _ = _ * embF ((ps 2 - ps 3) * fs 2 * (pderivFrac 2 d.Psi / pderivFrac 7 d.Psi) +
        ps 1 * fs 1 * (pderivFrac 1 d.Psi / pderivFrac 7 d.Psi))
      simp only [map_add, map_mul, map_sub, map_div₀, hemb_ps]
      have h7 : embF (pderivFrac 7 d.Psi) ≠ 0 := (map_ne_zero embF).mpr (d.pderivFrac_Psi_ne_zero hirr hvars (by decide))
      have hg_r : algebraMap K (RatF (Fin 8) K) (gdet g) ≠ 0 := (map_ne_zero _).mpr hg
      field_simp [h7, hκ_r, hg_r, hden 7]
    rw [hrat, pderivFrac_mul, hpd_embF j _, hodd_pde3' j hj, map_zero, mul_zero, mul_zero, add_zero]
    simp only [pderivFrac_div, pderivFrac_C, sq, pderivFrac_mul, hden_free j 7 hj7,
      zero_mul, mul_zero, add_zero, sub_self, zero_div]
  have h460_dr' : ∀ j ∈ ({4, 5, 6} : Finset (Fin 8)),
      pderivFrac j (((toRat (X 4) - toRat (X 5)) * pderivFrac 4 dr'.Phi +
        toRat (X 6) * pderivFrac 6 dr'.Phi) / pderivFrac 0 dr'.Phi) = 0 := fun j hj ↦ by
    have heq : ((toRat (X 4) - toRat (X 5)) * pderivFrac 4 dr'.Phi + toRat (X 6) * pderivFrac 6 dr'.Phi) / pderivFrac 0 dr'.Phi =
        ratPerm2 revPerm (((toRat (X 2) - toRat (X 3)) * pderivFrac 2 d'.Psi + toRat (X 1) * pderivFrac 1 d'.Psi) / pderivFrac 7 d'.Psi) := by
      rw [hpd_dr' 4, hpd_dr' 6, hpd_dr' 0]
      have h4 : revPerm 4 = 3 := rfl; have h6 : revPerm 6 = 1 := rfl; have h0 : revPerm 0 = 7 := rfl
      rw [h4, h6, h0]
      simp only [map_div₀, map_add, map_mul, map_sub, ratPerm2_toRat, rename_X]
      have h2' : revPerm 2 = 5 := rfl; have h3' : revPerm 3 = 4 := rfl; have h1' : revPerm 1 = 6 := rfl
      rw [h2', h3', h1']
      have hpd3 : pderivFrac 3 d'.Psi = -pderivFrac 2 d'.Psi := by linear_combination h23_d'
      rw [hpd3, map_neg]; ring
    rw [heq, pderivFrac_ratPerm2, h217_d' (revPerm.symm j) (by simp at hj; rcases hj with rfl | rfl | rfl <;> decide), map_zero]
  obtain ⟨g_o, h7_m, hgo_det, hh7_det, hPhi_rev_mob⟩ := exists_mob_P6_of_pdes dr'.hA_MA dr'.hB_MA dr'.hA_vars dr'.hB_vars
    hAB_rev_rp (dr'.B_ne_zero hrev_irr hrev_vars) (dr'.wronskian_even_ne_zero hrev_irr hrev_vars (by decide))
    (dr'.wronskian_even_ne_zero hrev_irr hrev_vars (by decide)) (dr'.wronskian_even_ne_zero hrev_irr hrev_vars (by decide))
    h45_dr' h60_dr' h460_dr'
  -- Transport `dr'.Phi` back via `revPerm` (`revPerm² = id`) to get `d'.Psi = mobRat g_o' ((mobRat h7_m (X 7) - X 1) / (X 2 - X 3))`!
  have hPsi'_mob : d'.Psi = mobRat (-g_o.1, g_o.2.1, -g_o.2.2.1, g_o.2.2.2)
      ((mobRat h7_m (toRat (X 7)) - toRat (X 1)) / (toRat (X 2) - toRat (X 3))) := by
    have h := congrArg (ratPerm2 revPerm) hPhi_rev_mob
    have hrev_inv : ∀ x : RatF (Fin 8) K, ratPerm2 revPerm (ratPerm2 revPerm x) = x := fun x ↦ by
      rw [ratPerm2_comp]; have : revPerm.trans revPerm = Equiv.refl (Fin 8) := by ext i; fin_cases i <;> rfl
      rw [this]; exact ratPerm2_refl x
    change ratPerm2 revPerm dr'.Phi = _ at h
    rw [hdr'_Phi, hrev_inv] at h
    simp only [mobRat, map_div₀, map_add, map_sub, map_mul, ratPerm2_algebraMap, ratPerm2_toRat, rename_X] at h ⊢
    have r0 : revPerm 0 = 7 := rfl; have r6 : revPerm 6 = 1 := rfl
    have r4 : revPerm 4 = 3 := rfl; have r5 : revPerm 5 = 2 := rfl
    rw [r0, r6, r4, r5] at h
    rw [h]; simp only [map_neg]
    have h23 : toRat (X (2 : Fin 8) : MvPolynomial (Fin 8) K) - toRat (X 3) ≠ 0 := fun h0 ↦ by
      have hp : (X 2 : MvPolynomial (Fin 8) K) = X 3 := toRat_injective (sub_eq_zero.mp h0)
      have e := congrArg (MvPolynomial.eval (Function.update (fun _ : Fin 8 ↦ (0 : K)) 2 1)) hp; simp at e
    have h32 : toRat (X (3 : Fin 8) : MvPolynomial (Fin 8) K) - toRat (X 2) = -(toRat (X 2) - toRat (X 3)) := by ring
    rw [h32, div_neg]; ring
  -- Step 10: Apply `false_of_P6_P1_mob_gl2`!
  exact false_of_P6_P1_mob_gl2 d' hirr' hMA' hvars' hGA' g_e h0_m g_o h7_m
    hge_det hh0_det hgo_det hh7_det hPhi'_mob hPsi'_mob

end ParityRank2Case2Proof

open ParityRank2Case2Proof

/-! ## 7. Master Case 2 Theorem (`not_isPivotRank2`) -/

/-- **O2-PAR2 Case 2 (`s₀ = 2` ⇒ `False`)**:
no irreducible, full-support, multi-affine GA parity-rank-2 rule with `IsLowerRank4 d` and
`IsLowerRank4 d.revData` can have pivot rank `2` (`IsPivotRank2 d`). -/
theorem not_isPivotRank2 [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    (hr4 : d.IsLowerRank4) (hr4_rev : d.revData.IsLowerRank4)
    (h2 : d.IsPivotRank2) : False := by
  obtain ⟨r₁, r₂, r₃, k₁, k₂, k₃, v, α, β, hr12, hr31, hr32, hk12, hk31, hk32, hmin,
    hmv, hv_pd, hv_supp, hlk, hpd_ab⟩ := rank2_decomp_of_isPivotRank2 d hirr hvars h2
  obtain ⟨w, V0, V1, α0, β0, hα0, hβ0, hw_ne, hw_om, hV0_om, hV1_om, hw_up, hV0_up, hV1_up⟩ :=
    exists_basis_and_const_leftKer d hirr hMA hvars hGA hr4 hr4_rev hr31 hr32 hmin hmv hv_supp hlk hpd_ab
  rw [hα0, hβ0] at hlk
  by_cases hv0 : v 0 = 0
  · -- Support `{5, 6}` (`v 0 = 0, v 1 ≠ 0, v 2 ≠ 0`): transport by `σ := Symmetry.gen 2 = ![0, 3, 2, 1, 6, 5, 4, 7]`
    -- to reduce directly to `false_of_support_45`!
    let σ : Fin 8 ≃ Fin 8 := Symmetry.gen 2
    let Pσ : MvPolynomial (Fin 8) K := rename σ P
    have hσ_even : ∀ s ∈ evenSlots, σ s ∈ evenSlots := by decide
    have hσ_odd : ∀ s ∈ oddSlots, σ s ∈ oddSlots := by decide
    have hdeg_ren : ∀ (Q : MvPolynomial (Fin 8) K) (j : Fin 8), (rename σ Q).degreeOf j = Q.degreeOf (σ.symm j) := by
      intro Q j
      have h := degreeOf_rename_of_injective (p := Q) σ.injective (σ.symm j)
      rw [σ.apply_symm_apply] at h; exact h
    let dσ : ParityPencilData Pσ :=
      { A := rename σ d.A, B := rename σ d.B, C_p := rename σ d.C_p, D := rename σ d.D,
        hA_MA := fun j ↦ by rw [hdeg_ren]; exact d.hA_MA (σ.symm j),
        hB_MA := fun j ↦ by rw [hdeg_ren]; exact d.hB_MA (σ.symm j),
        hC_MA := fun j ↦ by rw [hdeg_ren]; exact d.hC_MA (σ.symm j),
        hD_MA := fun j ↦ by rw [hdeg_ren]; exact d.hD_MA (σ.symm j),
        hA_vars := fun j hj ↦ by
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hj); exact hσ_even s (d.hA_vars hs),
        hB_vars := fun j hj ↦ by
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hj); exact hσ_even s (d.hB_vars hs),
        hC_vars := fun j hj ↦ by
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hj); exact hσ_odd s (d.hC_vars hs),
        hD_vars := fun j hj ↦ by
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hj); exact hσ_odd s (d.hD_vars hs),
        hP_eq := by simp only [Pσ, d.hP_eq, map_sub, map_mul] }
    have hirrσ : Irreducible Pσ := (ReversalTransport.irreducible_rename_iff P).mpr hirr
    have hMAσ : PolyMA Pσ := fun j ↦ by rw [hdeg_ren]; exact hMA (σ.symm j)
    have hvarsσ : Pσ.vars = Finset.univ := ReversalTransport.vars_rename_eq_univ P hvars
    have hGAσ : GenericAgree (evalP Pσ) := (ReversalTransport.genericAgree_rename_iff P).mpr hGA
    -- `dσ.omega0 r k = ratPerm2 σ (d.omega0 r (2 - k))`!
    let rev3 : Fin 3 ≃ Fin 3 :=
      { toFun := ![2, 1, 0], invFun := ![2, 1, 0],
        left_inv := by intro x; fin_cases x <;> rfl, right_inv := by intro x; fin_cases x <;> rfl }
    have hdσ_om : ∀ r k : Fin 3, dσ.omega0 r k = ratPerm2 σ (d.omega0 r (rev3 k)) := by
      intro r k
      have hσ0 : σ 0 = 0 := rfl
      have hσ_pd : ∀ (s : Fin 8) (Q : MvPolynomial (Fin 8) K), pderiv (σ s) (rename σ Q) = rename σ (pderiv s Q) :=
        fun s Q ↦ (rename_pderiv_of_injective σ.injective s Q).symm
      have hσ_ev0 : ∀ Q : MvPolynomial (Fin 8) K, evalVarZero 0 (rename σ Q) = rename σ (evalVarZero 0 Q) := fun Q ↦ by
        have hσ_symm : ∀ s : Fin 8, σ.symm (σ.symm s) = s := by decide
        ext m; rw [coeff_evalVarZero]
        have hren : ∀ (R : MvPolynomial (Fin 8) K) (e : Fin 8 →₀ ℕ),
            (rename σ R).coeff e = R.coeff (Finsupp.equivMapDomain σ e) := fun R e ↦ by
          have h1 := MvPolynomial.coeff_rename_mapDomain (R := K) σ σ.injective R (Finsupp.equivMapDomain σ e)
          have h2 : Finsupp.mapDomain σ (Finsupp.equivMapDomain σ e) = e := by
            ext i; simp [Finsupp.mapDomain_equiv_apply, hσ_symm]
          rwa [h2] at h1
        rw [hren, hren, coeff_evalVarZero]
        have he0 : (Finsupp.equivMapDomain σ m) 0 = m 0 := by
          simp [Finsupp.equivMapDomain_apply, show σ.symm 0 = 0 by decide]
        rw [he0]
      have ha1 : dσ.a1 = rename σ d.a1 := by
        simp only [ParityPencilData.a1, dσ]; rw [← hσ_pd 0 d.A, hσ0]
      have hb1 : dσ.b1 = rename σ d.b1 := by
        simp only [ParityPencilData.b1, dσ]; rw [← hσ_pd 0 d.B, hσ0]
      have ha0 : dσ.a0 = rename σ d.a0 := hσ_ev0 d.A
      have hb0 : dσ.b0 = rename σ d.b0 := hσ_ev0 d.B
      have hdel : dσ.delta0 = rename σ d.delta0 := by
        simp only [ParityPencilData.delta0, ha1, hb1, ha0, hb0, map_sub, map_mul]
      have hev3 : ParityPencilData.evenSlot3 k = σ (ParityPencilData.evenSlot3 (rev3 k)) := by
        fin_cases k <;> rfl
      have hwr : dσ.wronskCoeff r k = rename σ (d.wronskCoeff r (rev3 k)) := by
        fin_cases r <;> simp only [ParityPencilData.wronskCoeff, ha1, hb1, ha0, hb0, hev3, hσ_pd, map_sub, map_add, map_mul]
      simp only [ParityPencilData.omega0, hwr, hdel, map_div₀, map_neg, ratPerm2_toRat]
    -- Transport `(w, V0, V1)` across the induced edge permutation `perm6 : Fin 6 ≃ Fin 6` (`0↔5, 1↔4, 2↔3`? Check `loPerm2`!)
    -- Notice: swapping axes `1 ↔ 3` on `Fin 4` sends `x12 ↔ x34`? No! `Symmetry.gen 2` reverses the 4 coordinates `(0,1,2,3) ↦ (3,2,1,0)`!
    -- Under `(0,1,2,3) ↦ (3,2,1,0)`, the 6 edges `(12, 13, 14, 23, 24, 34)` map to `(34, 24, 14, 23, 13, 12)` = `![5, 4, 2, 3, 1, 0]`!
    -- WAIT: `e0 = x12` (bit 0+1), `e1 = x13` (0+2), `e2 = x14` (0+3), `e3 = x23` (1+2), `e4 = x24` (1+3), `e5 = x34` (2+3).
    -- Reversing bits `(0,1,2,3) ↦ (3,2,1,0)` sends:
    --   `e0 (01) ↔ e5 (23)`, `e1 (02) ↔ e4 (13)`, `e2 (03) ↔ e2 (03)`, `e3 (12) ↔ e3 (12)`!
    --   Triangles `edgeSlot`:
    --     `ℓ=0 (0,1,3) ↦ (5,4,3)` = reverse of `ℓ=3 (3,4,5)`!!
    --     `ℓ=1 (0,2,4) ↦ (5,2,1)` = reverse of `ℓ=2 (1,2,5)`!!
    --     `ℓ=2 (1,2,5) ↦ (4,2,0)` = reverse of `ℓ=1 (0,2,4)`!!
    --     `ℓ=3 (3,4,5) ↦ (3,1,0)` = reverse of `ℓ=0 (0,1,3)`!!
    --   Stars `starSlot`:
    --     `u=0 (0,1,2) ↦ (5,4,2)` = reverse of `u=3 (2,4,5)`!!
    --     `u=1 (0,3,4) ↦ (5,3,1)` = reverse of `u=2 (1,3,5)`!!
    --     `u=2 (1,3,5) ↦ (4,3,0)` = reverse of `u=1 (0,3,4)`!!
    --     `u=3 (2,4,5) ↦ (2,1,0)` = reverse of `u=0 (0,1,2)`!!
    -- OH!! EVERY SINGLE TRIANGLE AND STAR MAPS EXACTLY TO `3 - ℓ` / `3 - u` REVERSED!!
    let perm6 : Fin 6 ≃ Fin 6 :=
      { toFun := ![5, 4, 2, 3, 1, 0], invFun := ![5, 4, 2, 3, 1, 0],
        left_inv := by intro x; fin_cases x <;> rfl, right_inv := by intro x; fin_cases x <;> rfl }
    let perm8 : Fin 8 ≃ Fin 8 :=
      { toFun := ![0, 6, 5, 3, 4, 2, 1, 7], invFun := ![0, 6, 5, 3, 4, 2, 1, 7],
        left_inv := by intro x; fin_cases x <;> rfl, right_inv := by intro x; fin_cases x <;> rfl }
    let rev4 : Fin 4 ≃ Fin 4 :=
      { toFun := ![3, 2, 1, 0], invFun := ![3, 2, 1, 0],
        left_inv := by intro x; fin_cases x <;> rfl, right_inv := by intro x; fin_cases x <;> rfl }
    -- Check `perm8 (loPerm2 (rev4 ℓ) (σ s)) = loPerm2 ℓ s` for all `s ∈ evenSlots`!
    have hperm_lo : ∀ (ℓ : Fin 4) (s : Fin 8), s ∈ evenSlots →
        perm8 (loPerm2 (rev4 ℓ) (σ s)) = loPerm2 ℓ s := by
      intro ℓ s hs
      have hs' : s = 0 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by simp [evenSlots] at hs; tauto
      rcases hs' with rfl | rfl | rfl | rfl <;> fin_cases ℓ <;> rfl
    have hom_trans : ∀ (ℓ : Fin 4) (r k : Fin 3),
        omega0At dσ ℓ r k = ratPerm2 perm8 (omega0At d (rev4 ℓ) r (rev3 k)) := by
      intro ℓ r k
      rw [omega0At_eq_map_loPerm2 dσ ℓ, omega0At_eq_map_loPerm2 d (rev4 ℓ)]
      simp only [Matrix.map_apply, hdσ_om, ratPerm2_comp]
      have hlo : ∀ (ℓ0 : Fin 4) (j : Fin 8), j ∈ ({4, 5, 6} : Finset (Fin 8)) →
          loPerm2 ℓ0 (σ j) = perm8 (loPerm2 (rev4 ℓ0) j) := by decide
      refine ratPerm2_congr_pderiv (S := {4, 5, 6}) (fun j hj ↦ omega0_pderivFrac_eq_zero d hirr hvars r (rev3 k) hj) ?_
      intro j hj; exact hlo ℓ j hj
    have hej_trans : ∀ (u : Fin 4) (k : Fin 3),
        evenJac dσ ⟨4 + u.val, by omega⟩ ⟨1 + (starSlot u k).val, by omega⟩ /
          evenJac dσ ⟨4 + u.val, by omega⟩ 7 =
        ratPerm2 perm8 (evenJac d ⟨4 + (rev4 u).val, by omega⟩ ⟨1 + (starSlot (rev4 u) (rev3 k)).val, by omega⟩ /
          evenJac d ⟨4 + (rev4 u).val, by omega⟩ 7) := by
      intro u k
      have hfun_eq : evenCubeFun dσ ⟨4 + u.val, by omega⟩ = ratPerm2 perm8 (evenCubeFun d ⟨4 + (rev4 u).val, by omega⟩) := by
        simp only [evenCubeFun, show ¬ (4 + u.val < 4) by omega, show ¬ (4 + (rev4 u).val < 4) by omega,
          ↓reduceIte, dσ, map_div₀, ratPerm2_toRat, rename_rename]
        have hmap : ∀ (u0 : Fin 4) (s : Fin 8), s ∈ oddSlots →
            evenCubeMap ⟨4 + u0.val, by omega⟩ (σ s) = perm8 (evenCubeMap ⟨4 + (rev4 u0).val, by omega⟩ s) := by decide
        have hcongr : ∀ Q : MvPolynomial (Fin 8) K, Q.vars ⊆ oddSlots →
            rename (evenCubeMap ⟨4 + u.val, by omega⟩ ∘ σ) Q = rename (perm8 ∘ evenCubeMap ⟨4 + (rev4 u).val, by omega⟩) Q := fun Q hQ ↦ by
          rw [rename_eq_aeval, rename_eq_aeval]; refine aeval_congr_vars fun s hs ↦ ?_
          exact congrArg MvPolynomial.X (hmap u s (hQ hs))
        rw [hcongr d.D d.hD_vars, hcongr d.C_p d.hC_vars]
      have hej_u : ∀ (P0 : MvPolynomial (Fin 8) K) (d0 : ParityPencilData P0) (u0 : Fin 4) (j : Fin 8),
          evenJac d0 ⟨4 + u0.val, by omega⟩ j = pderivFrac j (evenCubeFun d0 ⟨4 + u0.val, by omega⟩) :=
        fun _ _ _ _ ↦ rfl
      rw [hej_u, hej_u, hej_u, hej_u, hfun_eq, pderivFrac_ratPerm2, pderivFrac_ratPerm2, map_div₀]
      have h1 : perm8.symm ⟨1 + (starSlot u k).val, by omega⟩ = ⟨1 + (starSlot (rev4 u) (rev3 k)).val, by omega⟩ := by
        fin_cases u <;> fin_cases k <;> rfl
      have h7 : perm8.symm 7 = 7 := rfl
      rw [h1, h7]
    let wσ : Fin 6 → RatF (Fin 8) K := fun m ↦ ratPerm2 perm8 (w (perm6 m))
    let V0σ : Fin 6 → RatF (Fin 8) K := fun m ↦ ratPerm2 perm8 (V0 (perm6 m))
    let V1σ : Fin 6 → RatF (Fin 8) K := fun m ↦ ratPerm2 perm8 (V1 (perm6 m))
    let vσ : Fin 3 → RatF (Fin 8) K := fun k ↦ ratPerm2 σ (v (rev3 k))
    have hmul_trans : ∀ (U : Fin 6 → RatF (Fin 8) K) (ℓ : Fin 4) (r : Fin 3),
        (omega0At dσ ℓ *ᵥ (fun k ↦ ratPerm2 perm8 (U (perm6 (edgeSlot ℓ k))))) r =
        ratPerm2 perm8 ((omega0At d (rev4 ℓ) *ᵥ (fun k ↦ U (edgeSlot (rev4 ℓ) k))) r) := by
      intro U ℓ r
      have hslot : ∀ k : Fin 3, perm6 (edgeSlot ℓ k) = edgeSlot (rev4 ℓ) (rev3 k) := fun k ↦ by
        fin_cases ℓ <;> fin_cases k <;> rfl
      simp only [mulVec, dotProduct, Fin.sum_univ_three, hom_trans, hslot, map_add, map_mul,
        show rev3 0 = 2 from rfl, show rev3 1 = 1 from rfl, show rev3 2 = 0 from rfl]
      ring
    have hup_trans : ∀ (U : Fin 6 → RatF (Fin 8) K),
        (∀ u : Fin 4,
          ∑ k : Fin 3, (evenJac d ⟨4 + u.val, by omega⟩ ⟨1 + (starSlot u k).val, by omega⟩ /
            evenJac d ⟨4 + u.val, by omega⟩ 7) * U (starSlot u k) =
          ∑ k : Fin 3, (evenJac d 4 ⟨1 + (starSlot 0 k).val, by omega⟩ /
            evenJac d 4 7) * U (starSlot 0 k)) →
        ∀ u : Fin 4,
          ∑ k : Fin 3, (evenJac dσ ⟨4 + u.val, by omega⟩ ⟨1 + (starSlot u k).val, by omega⟩ /
            evenJac dσ ⟨4 + u.val, by omega⟩ 7) * ratPerm2 perm8 (U (perm6 (starSlot u k))) =
          ∑ k : Fin 3, (evenJac dσ 4 ⟨1 + (starSlot 0 k).val, by omega⟩ /
            evenJac dσ 4 7) * ratPerm2 perm8 (U (perm6 (starSlot 0 k))) := by
      intro U hU u
      have hslot : ∀ (u0 : Fin 4) (k : Fin 3), perm6 (starSlot u0 k) = starSlot (rev4 u0) (rev3 k) := fun u0 k ↦ by
        fin_cases u0 <;> fin_cases k <;> rfl
      have hsum : ∀ u0 : Fin 4,
          ∑ k : Fin 3, (evenJac dσ ⟨4 + u0.val, by omega⟩ ⟨1 + (starSlot u0 k).val, by omega⟩ /
            evenJac dσ ⟨4 + u0.val, by omega⟩ 7) * ratPerm2 perm8 (U (perm6 (starSlot u0 k))) =
          ratPerm2 perm8 (∑ k : Fin 3, (evenJac d ⟨4 + (rev4 u0).val, by omega⟩ ⟨1 + (starSlot (rev4 u0) k).val, by omega⟩ /
            evenJac d ⟨4 + (rev4 u0).val, by omega⟩ 7) * U (starSlot (rev4 u0) k)) := fun u0 ↦ by
        simp only [Fin.sum_univ_three, hej_trans, hslot, map_add, map_mul,
          show rev3 0 = 2 from rfl, show rev3 1 = 1 from rfl, show rev3 2 = 0 from rfl]
        ring
      have h0eq : (4 : Fin 8) = ⟨4 + (0 : Fin 4).val, by omega⟩ := rfl
      rw [hsum u, h0eq, hsum 0, hU (rev4 u), hU (rev4 0)]
    have hv1_ne : v 1 ≠ 0 := by rcases hv_supp with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩; exact absurd hv0 h; exact absurd hv0 h; exact h
    have hv2_ne : v 2 ≠ 0 := by rcases hv_supp with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩; exact absurd hv0 h; exact absurd hv0 h; exact h
    refine false_of_support_45 dσ hirrσ hMAσ hvarsσ hGAσ (r₁ := r₁) (r₂ := r₂) (r₃ := r₃)
      (k₁ := rev3 k₁) (k₂ := rev3 k₂) (v := vσ) (α0 := α0) (β0 := β0) hr31 hr32 ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (w := wσ) (V0 := V0σ) (V1 := V1σ) ?_ ?_ ?_ ?_ (hup_trans w hw_up) (hup_trans V0 hV0_up) (hup_trans V1 hV1_up)
    · simp only [hdσ_om, show ∀ x, rev3 (rev3 x) = x from fun x ↦ by fin_cases x <;> rfl, ← map_mul, ← map_sub]
      exact (map_ne_zero _).mpr hmin
    · intro r; simp only [mulVec, dotProduct, Fin.sum_univ_three, hdσ_om, vσ,
        show rev3 0 = 2 from rfl, show rev3 1 = 1 from rfl, show rev3 2 = 0 from rfl]
      have h := congrArg (ratPerm2 σ) (hmv r)
      simp only [mulVec, dotProduct, Fin.sum_univ_three, map_add, map_mul, map_zero] at h
      linear_combination h
    · intro k j hj; simp only [vσ, pderivFrac_ratPerm2]
      have hj' : σ.symm j ∉ ({4, 5, 6} : Finset (Fin 8)) := fun hm ↦ hj (by
        have h : σ.symm j = 4 ∨ σ.symm j = 5 ∨ σ.symm j = 6 := by simp at hm; exact hm
        rcases h with h4 | h5 | h6
        · have : j = σ 4 := by rw [← h4, σ.apply_symm_apply]
          rw [this]; decide
        · have : j = σ 5 := by rw [← h5, σ.apply_symm_apply]
          rw [this]; decide
        · have : j = σ 6 := by rw [← h6, σ.apply_symm_apply]
          rw [this]; decide)
      rw [hv_pd _ _ hj', map_zero]
    · intro k; simp only [hdσ_om, hlk, map_add, map_mul, ratPerm2_algebraMap]
    · exact (map_ne_zero _).mpr hv2_ne
    · exact (map_ne_zero _).mpr hv1_ne
    · simp only [vσ]; change ratPerm2 σ (v 0) = 0; rw [hv0, map_zero]
    · obtain ⟨m, hm⟩ := hw_ne
      exact ⟨perm6.symm m, by simp only [wσ, perm6.apply_symm_apply]; exact (map_ne_zero _).mpr hm⟩
    · intro ℓ r; rw [hmul_trans w ℓ r, hw_om (rev4 ℓ) r, map_zero]
    · intro ℓ; rw [hmul_trans V0 ℓ r₁, hmul_trans V0 ℓ r₂, (hV0_om (rev4 ℓ)).1, (hV0_om (rev4 ℓ)).2, map_one, map_zero]
      exact ⟨rfl, rfl⟩
    · intro ℓ; rw [hmul_trans V1 ℓ r₁, hmul_trans V1 ℓ r₂, (hV1_om (rev4 ℓ)).1, (hV1_om (rev4 ℓ)).2, map_one, map_zero]
      exact ⟨rfl, rfl⟩
  · by_cases hv1 : v 1 = 0
    · -- Support `{4, 6}`:
      have hv2_ne : v 2 ≠ 0 := by
        rcases hv_supp with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
        · exact absurd hv1 h
        · exact h
        · exact absurd hv1 h
      exact false_of_support_46 d hmin hmv hv0 hv1 hv2_ne hw_ne hw_om
    · by_cases hv2 : v 2 = 0
      · -- Support `{4, 5}`:
        exact false_of_support_45 d hirr hMA hvars hGA hr31 hr32 hmin hmv hv_pd hlk hv0 hv1 hv2
          hw_ne hw_om hV0_om hV1_om hw_up hV0_up hV1_up
      · -- Full support `{4, 5, 6}`:
        exact false_of_support_456 d hirr hvars hmin hmv hv_pd hv0 hv1 hv2 hw_ne hw_om hV0_om hV1_om


end

end IntegrableSystems.CubeType.O2Direct
