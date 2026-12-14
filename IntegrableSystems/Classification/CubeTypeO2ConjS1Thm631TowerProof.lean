module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Thm631Tower
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Thm631Form

/-!
# Assembly of `WSlotTower` and Theorem 63.1 (`Thm63_1`, O2F-80, lane L29)

Combines the proved components of `CubeTypeO2ConjS1Thm631Tower{PS,Alg,Core}` and
`CubeTypeO2ConjS1Thm631Tower` to prove `wSlotTower : WSlotTower`, and with `wSlotForm`
(`CubeTypeO2ConjS1Thm631Form`) closes `thm63_1 : Thm63_1`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open Finset MvPolynomial
open IntegrableSystems.CubeType.O2ConjSInfra O2MainConditional O2LevelIdeal O2ConjS O2PairTower

noncomputable section

variable {K : Type*} [Field K]

private theorem rename_embS_affine {s : Fin 8} (hs : s ∈ ({4, 5, 6} : Finset (Fin 8)))
    {q : MvPolynomial (Fin 3) K} {c0 c1 : K} (hq : q = C c0 + C c1 * X 2) :
    rename (embS s) q = C c0 + C c1 * X s := by
  have he : embS s 2 = s := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> rfl
  rw [hq, map_add, map_mul, rename_C, rename_C, rename_X, he]

private theorem slotQuad_ne_zero {s : Fin 8} (hs : s ∈ ({4, 5, 6} : Finset (Fin 8))) :
    (slotQuad (K := K) s) ≠ 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  · intro h
    have e := congrArg (eval (![0, 0, 0, 0, 0, 1, 1, 0] : Fin 8 → K)) h
    simp [slotQuad] at e
  · intro h
    have e := congrArg (eval (![0, 0, 0, 0, 1, 0, 1, 0] : Fin 8 → K)) h
    simp [slotQuad] at e
  · intro h
    have e := congrArg (eval (![0, 0, 0, 0, 1, 1, 0, 0] : Fin 8 → K)) h
    simp [slotQuad] at e

private theorem notMem_vars_slotQuad {s : Fin 8} (hs : s ∈ ({4, 5, 6} : Finset (Fin 8)))
    {k : Fin 8} (hk : k ≤ 3) : k ∉ (slotQuad (K := K) s).vars := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  intro hm
  have hsub : (slotQuad (K := K) s).vars ⊆ {4, 5, 6} := by
    rcases hs with rfl | rfl | rfl <;>
    · intro v hv
      simp only [slotQuad] at hv
      rcases Finset.mem_union.mp (vars_mul _ _ hv) with h | h <;>
      · rcases Finset.mem_union.mp (vars_sub_subset _ h) with h' | h' <;>
          simp [vars_X] at h' <;> subst h' <;> decide
  have := hsub hm
  revert hk this; fin_cases k <;> decide

private theorem loSlope_poly_ne_zero {lamLo : Fin 8 → K} (h : lamLo 4 ≠ 0 ∨ lamLo 5 ≠ 0)
    (ℓ : Fin 4) :
    (C (lamLo 4) * X (loIdx ℓ 4) + C (lamLo 5) * X (loIdx ℓ 5) +
      C (lamLo 6) * X (loIdx ℓ 6) : MvPolynomial (Fin 11) K) ≠ 0 := by
  intro h0
  rcases h with h4 | h5
  · have e := congrArg (eval (Pi.single (loIdx ℓ 4) 1)) h0
    have d45 : loIdx ℓ 5 ≠ loIdx ℓ 4 := by fin_cases ℓ <;> decide
    have d46 : loIdx ℓ 6 ≠ loIdx ℓ 4 := by fin_cases ℓ <;> decide
    simp [d45, d46] at e
    exact h4 e
  · have e := congrArg (eval (Pi.single (loIdx ℓ 5) 1)) h0
    have d54 : loIdx ℓ 4 ≠ loIdx ℓ 5 := by fin_cases ℓ <;> decide
    have d56 : loIdx ℓ 6 ≠ loIdx ℓ 5 := by fin_cases ℓ <;> decide
    simp [d54, d56] at e
    exact h5 e

private theorem eval_congr_le3 {p : MvPolynomial (Fin 8) K}
    (hp : ∀ v : Fin 8, 3 < v → v ∉ p.vars) {u u' : Fin 8 → K}
    (h : ∀ k : Fin 8, k ≤ 3 → u k = u' k) : eval u p = eval u' p := by
  change (MvPolynomial.aeval u) p = (MvPolynomial.aeval u') p
  exact t631_aeval_congr_w hp h

private theorem eval_loPt_diag_of_w [CharZero K] {w : MvPolynomial (Fin 8) K}
    (hw : ∀ v : Fin 8, 3 < v → v ∉ w.vars) (a0 a1 a2 y : K) :
    eval (loPt a0 a1 a2 y) w =
      eval ![a0, a1, a2] (aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2, 0] :
        Fin 8 → MvPolynomial (Fin 3) K) w) := by
  rw [t631_eval_aeval]
  refine eval_congr_le3 hw fun k hk ↦ ?_
  fin_cases k <;> first | (exfalso; revert hk; decide) | simp [O2MainConditional.loPt, MvPolynomial.eval_X]

private theorem aeval_diag3_zero_of_shift [CharZero K] {p : MvPolynomial (Fin 8) K}
    (hp : ∀ v : Fin 8, 3 < v → v ∉ p.vars)
    (h : aeval (![X 1, X 2, X 2, X 2, 0, 0, 0, 0] : Fin 8 → MvPolynomial (Fin 3) K) p = 0) :
    aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2, 0] : Fin 8 → MvPolynomial (Fin 3) K) p = 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  refine MvPolynomial.funext fun x ↦ ?_
  have e := congrArg (MvPolynomial.eval (![0, x 0, x 1] : Fin 3 → K)) h
  rw [t631_eval_aeval, map_zero] at e
  rw [t631_eval_aeval, map_zero, ← e]
  refine eval_congr_le3 hp fun k hk ↦ ?_
  fin_cases k <;> first | (exfalso; revert hk; decide) | simp [MvPolynomial.eval_X]

/-- **The tower step of Theorem 63.1 (`WSlotTower`, O2F-80).** -/
theorem wSlotTower [CharZero K] : WSlotTower (K := K) := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  intro R hR hI hv hG h1 hC E hD s hs n0 d0 n1 d1 hWr hU hgen3 w hw hWq
  -- 1. Affine representations of `E.eD`, `E.eN` and `hW` in `t631_core` form
  obtain ⟨mobN, mobD⟩ := lemma56_5Mob R hR h1 hC E hD n0 d0 n1 d1
  obtain ⟨cd0, cd1, hDrep⟩ := t631_affine_rep d0 d1 mobD
  obtain ⟨cn0, cn1, hNrep⟩ := t631_affine_rep n0 n1 mobN
  have hDren := rename_embS_affine hs hDrep
  have hNren := rename_embS_affine hs hNrep
  have hW : (C cd0 + C cd1 * X s) * R -
      pderiv 7 R * ((C cd0 + C cd1 * X s) * X 7 + (C cn0 + C cn1 * X s)) = slotQuad s * w := by
    rw [← hDren, ← hNren]; exact hWq
  -- 2. Nonzero Wronskian `κ = cn0*cd1 - cn1*cd0 ≠ 0` and `E.lam` relations
  have hκ : cn0 * cd1 - cn1 * cd0 ≠ 0 := by
    intro h0
    apply hWr
    rw [hDrep, hNrep]
    have hdD : pderiv (2 : Fin 3) (C cd0 + C cd1 * X 2 : MvPolynomial (Fin 3) K) = C cd1 := by
      simp [Derivation.leibniz, pderiv_X]
    have hdN : pderiv (2 : Fin 3) (C cn0 + C cn1 * X 2 : MvPolynomial (Fin 3) K) = C cn1 := by
      simp [Derivation.leibniz, pderiv_X]
    rw [hdD, hdN]
    have : (C cn1 * (C cd0 + C cd1 * X 2) - (C cn0 + C cn1 * X 2) * C cd1 : MvPolynomial (Fin 3) K) =
        C (-(cn0 * cd1 - cn1 * cd0)) := by
      simp only [map_neg, map_sub, map_mul]; ring
    rw [this, h0, neg_zero, map_zero]
  obtain ⟨a₀, ha₀⟩ := exists_eval_ne_zero_iff.mpr hD
  have hl7 : E.lam 7 = 0 := lam_eq_zero_of E a₀ ha₀ (lgrad_seven h1.1)
  have hl3 : E.lam 3 = -E.lam 1 - E.lam 2 := lam_three E h1.1 a₀ ha₀
  have hl6 : E.lam 6 = -E.lam 4 - E.lam 5 := lam_six E h1.1 a₀ ha₀
  have hls : E.lam s = 0 := t631_lam_s hR E hD hs hDrep hNrep hκ hl6 hgen3
  have hlam45 : E.lam 4 ≠ 0 ∨ E.lam 5 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hC
    exact ⟨by rw [E.grad 4, hc.1, map_zero, mul_zero],
      by rw [E.grad 5, hc.2, map_zero, mul_zero]⟩
  have hUpExists : ∃ v₀ ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)), aeval E.upPt (E.lam v₀) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hU fun v hv ↦ hc v hv
  obtain ⟨v₀, hv₀_mem, hv₀⟩ := hUpExists
  -- 3. Diagonal vanishing: `eval (loPt a0 a1 a2 y) w = 0` for all `a0, a1, a2, y`
  obtain ⟨g, hg, hgen⟩ := hgen3
  set Q0 : MvPolynomial (Fin 3) K :=
    aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2, 0] : Fin 8 → MvPolynomial (Fin 3) K) w with hQ0
  have hQ0_zero : Q0 = 0 := by
    refine eq_zero_of_generic (mul_ne_zero hg hD) fun a ha ↦ ?_
    rw [map_mul] at ha
    have hga := left_ne_zero_of_mul ha
    have hDa := right_ne_zero_of_mul ha
    have hsh := shift_W_mem_slot hs hR h1.1 E d0 d1 n0 n1 a hDa (hgen a hga)
    rw [hWq] at hsh
    obtain ⟨k, l, hkl⟩ := t631_pderiv2_quad hs hw
    have hw0 := (eval_jet_of_shift_mem hsh).2.2 k l
    rw [hkl] at hw0
    have ea : a = ![a 0, a 1, a 2] := by funext i; fin_cases i <;> rfl
    rw [hQ0, ea, ← eval_loPt_diag_of_w hw (a 0) (a 1) (a 2) (E.exitAt a)]
    exact hw0
  have hw_diag : ∀ a0 a1 a2 y : K, eval (loPt a0 a1 a2 y) w = 0 := fun a0 a1 a2 y ↦ by
    rw [eval_loPt_diag_of_w hw, ← hQ0, hQ0_zero, map_zero]
  -- 4. Upper-point gradient vanishing via `t631_core` + `t631_final`
  have hUpProd : aeval E.upPt (E.eD * E.lam v₀) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero (aeval_upPt_eD_ne_zero E hD) hv₀
  obtain ⟨gU, hgU, hgenU⟩ := exists_generic_exit E hD (E.eD * E.lam v₀) hUpProd
  obtain ⟨kLo, hkLo_mem, hkLo⟩ : ∃ kLo : Fin 8, (kLo = 4 ∨ kLo = 5) ∧ E.lam kLo ≠ 0 := by
    rcases hlam45 with h4 | h5
    · exact ⟨4, Or.inl rfl, h4⟩
    · exact ⟨5, Or.inr rfl, h5⟩
  set gAll : MvPolynomial (Fin 3) K := gU * E.eD * E.lam kLo with hgAll
  have hgAll_ne : gAll ≠ 0 := mul_ne_zero (mul_ne_zero hgU hD) hkLo
  have hOm_zero : ∀ a : Fin 3 → K, eval a gAll ≠ 0 →
      t631ω w (loPt (a 1) (a 2) (E.exitAt a) 0) = 0 := by
    intro a ha
    rw [hgAll, map_mul, map_mul] at ha
    have hgu := left_ne_zero_of_mul (left_ne_zero_of_mul ha)
    have hDa := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
    have hklam := right_ne_zero_of_mul ha
    obtain ⟨_, hUpEv⟩ := hgenU a hgu
    set φ2 := E.exitAt a with hφ2
    set a' : Fin 3 → K := ![a 1, a 2, φ2] with ha'
    rw [map_mul] at hUpEv
    have hDa' : eval a' E.eD ≠ 0 := left_ne_zero_of_mul hUpEv
    have hlamUp_v0 : eval a' (E.lam v₀) ≠ 0 := right_ne_zero_of_mul hUpEv
    have hγ : cd0 + cd1 * a 2 ≠ 0 := by simpa [hDrep] using hDa
    have hφ : φ2 * (cd0 + cd1 * a 2) = -(cn0 + cn1 * a 2) := by
      rw [hφ2, ExitData.exitAt]
      simp only [hDrep, hNrep, map_add, map_mul, eval_C, eval_X]
      have hγ' : cd0 + cd1 * a 2 ≠ 0 := hγ
      rw [div_mul_cancel₀ _ hγ']
    set lamLo : Fin 8 → K := fun k ↦ eval a E.eD * eval a (E.lam k) with hlamLo
    set lamUp : Fin 8 → K := fun k ↦ eval a' E.eD * eval a' (E.lam k) with hlamUp
    have hloG := t631_grad hR E hl7 a
    have hupG := t631_grad hR E hl7 a'
    have hlo0 : eval (loPt (a 0) (a 1) (a 2) 0) (pderiv 7 R) = 0 := hloG.1 0
    have hlo1 : ∀ k, eval (loPt (a 0) (a 1) (a 2) 0) (pderiv k (pderiv 7 R)) = lamLo k := hloG.2
    have hup0 : eval (loPt (a 1) (a 2) φ2 0) (pderiv 7 R) = 0 := by simpa [ha'] using hupG.1 0
    have hup1 : ∀ k, eval (loPt (a 1) (a 2) φ2 0) (pderiv k (pderiv 7 R)) = lamUp k := by
      intro k; simpa [ha'] using hupG.2 k
    have hlamLo45 : lamLo 4 ≠ 0 ∨ lamLo 5 ≠ 0 := by
      rcases hkLo_mem with rfl | rfl
      · exact Or.inl (mul_ne_zero hDa hklam)
      · exact Or.inr (mul_ne_zero hDa hklam)
    set gξ : MvPolynomial (Fin 11) K :=
      ∏ ℓ : Fin 4, (C (lamLo 4) * X (loIdx ℓ 4) + C (lamLo 5) * X (loIdx ℓ 5) +
        C (lamLo 6) * X (loIdx ℓ 6)) with hgξ
    have hgξ_ne : gξ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦ loSlope_poly_ne_zero hlamLo45 ℓ
    set μ : K := (cn0 * cd1 - cn1 * cd0) / (cd0 + cd1 * a 2) ^ 2 with hμ
    have hμ_ne : μ ≠ 0 := div_ne_zero hκ (pow_ne_zero 2 hγ)
    have hpoly : ∀ i j : Fin 4,
        t631P s i * t631Om (t631ω w (loPt (a 1) (a 2) φ2 0)) i * t631D lamUp μ s j =
        t631P s j * t631Om (t631ω w (loPt (a 1) (a 2) φ2 0)) j * t631D lamUp μ s i := by
      intro i j
      refine sub_eq_zero.mp (eq_zero_of_generic hgξ_ne fun ξ hξg ↦ ?_)
      have hξ : ∀ ℓ : Fin 4,
          lamLo 4 * ξ (loIdx ℓ 4) + lamLo 5 * ξ (loIdx ℓ 5) + lamLo 6 * ξ (loIdx ℓ 6) ≠ 0 := by
        intro ℓ
        rw [hgξ, map_prod] at hξg
        have hℓ := Finset.prod_ne_zero_iff.mp hξg ℓ (Finset.mem_univ ℓ)
        simpa using hℓ
      have hc := t631_core hR hG hs hw hW hγ hφ hlo0 hlo1 hup0 hup1
        (hw_diag (a 0) (a 1) (a 2) 0) (hw_diag (a 1) (a 2) φ2 0) hξ i j
      rw [← hμ] at hc
      have hmul : μ ^ 2 * eval ξ
          (t631P s i * t631Om (t631ω w (loPt (a 1) (a 2) φ2 0)) i * t631D lamUp μ s j -
           t631P s j * t631Om (t631ω w (loPt (a 1) (a 2) φ2 0)) j * t631D lamUp μ s i) = 0 := by
        rw [map_sub]; linear_combination hc
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hμ_ne)
    refine t631_final (l := lamUp) hs ?_ ?_ ?_ ⟨v₀, hv₀_mem, mul_ne_zero hDa' hlamUp_v0⟩ hμ_ne hpoly
    · simp only [hlamUp, hl3, map_sub, map_neg]; ring
    · simp only [hlamUp, hl6, map_sub, map_neg]; ring
    · simp only [hlamUp, hls, map_zero, mul_zero]
  -- 5. Spread gradient vanishing to `Q2 = 0` and `Q3 = 0`
  have hQ_deriv_zero : ∀ k : Fin 8, (k = 2 ∨ k = 3) →
      aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2, 0] : Fin 8 → MvPolynomial (Fin 3) K)
        (pderiv k w) = 0 := by
    intro k hk
    have hpk : ∀ v : Fin 8, 3 < v → v ∉ (pderiv k w).vars :=
      fun v hv ↦ notMem_vars_pderiv k (hw v hv)
    refine aeval_diag3_zero_of_shift hpk (eq_zero_of_generic hgAll_ne fun a ha ↦ ?_)
    have h0 := hOm_zero a ha
    have hev : eval (loPt (a 1) (a 2) (E.exitAt a) 0) (pderiv k w) = 0 := by
      rcases hk with rfl | rfl
      · simpa [t631ω] using congrFun h0 1
      · simpa [t631ω] using congrFun h0 2
    rw [t631_eval_aeval, ← hev]
    refine eval_congr_le3 hpk fun i hi ↦ ?_
    fin_cases i <;> first | (exfalso; revert hi; decide) | simp [O2MainConditional.loPt, MvPolynomial.eval_X]
  -- 6. Degree bounds in `X₁, X₂, X₃` and `t631_diag`
  have hWdeg : ∀ k : Fin 8, k ≤ 3 → (slotQuad s * w).degreeOf k ≤ 1 := by
    intro k hk
    rw [← hW]
    have hks : k ≠ s := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> (intro h; subst h; revert hk; decide)
    have hk7 : k ≠ 7 := by intro h; subst h; revert hk; decide
    have hγk : (C cd0 + C cd1 * X s : MvPolynomial (Fin 8) K).degreeOf k = 0 := by
      refine degreeOf_eq_zero_of_notMem fun hm ↦ ?_
      rcases Finset.mem_union.mp (vars_add_subset _ _ hm) with h | h
      · simp [vars_C] at h
      · rcases Finset.mem_union.mp (vars_mul _ _ h) with h' | h'
        · simp [vars_C] at h'
        · simp [vars_X] at h'; exact hks h'
    have hδk : (C cn0 + C cn1 * X s : MvPolynomial (Fin 8) K).degreeOf k = 0 := by
      refine degreeOf_eq_zero_of_notMem fun hm ↦ ?_
      rcases Finset.mem_union.mp (vars_add_subset _ _ hm) with h | h
      · simp [vars_C] at h
      · rcases Finset.mem_union.mp (vars_mul _ _ h) with h' | h'
        · simp [vars_C] at h'
        · simp [vars_X] at h'; exact hks h'
    have hA : ∀ v, Aff v R := fun v ↦ aff_of_degreeOf_le (hR v)
    obtain ⟨hRe, -⟩ := (hA 7).eq
    have hWe : (C cd0 + C cd1 * X s) * R -
        pderiv 7 R * ((C cd0 + C cd1 * X s) * X 7 + (C cn0 + C cn1 * X s)) =
        (C cd0 + C cd1 * X s) * zs 7 R - (C cn0 + C cn1 * X s) * pderiv 7 R := by
      linear_combination (C cd0 + C cd1 * X s) * hRe
    rw [hWe]
    refine (degreeOf_sub_le k _ _).trans (max_le ?_ ?_)
    · refine (degreeOf_mul_le k _ _).trans ?_
      rw [hγk, zero_add]
      have hzk : (zs 7 R).degreeOf k ≤ R.degreeOf k := by
        rw [show zs 7 R = R - X 7 * pderiv 7 R by linear_combination -hRe]
        refine (degreeOf_sub_le k _ _).trans (max_le le_rfl ?_)
        refine (degreeOf_mul_le k _ _).trans ?_
        have hX7 : (X 7 : MvPolynomial (Fin 8) K).degreeOf k = 0 := by
          refine degreeOf_eq_zero_of_notMem fun hm ↦ ?_
          simp [vars_X] at hm; exact hk7 hm
        rw [hX7, zero_add]
        exact degreeOf_pderiv_le' k 7 R
      exact hzk.trans (hR k)
    · refine (degreeOf_mul_le k _ _).trans ?_
      rw [hδk, zero_add]
      exact (degreeOf_pderiv_le' k 7 R).trans (hR k)
  have hwdeg : ∀ k : Fin 8, k ≤ 3 → w.degreeOf k ≤ 1 := by
    intro k hk
    by_cases hw0 : w = 0
    · simp [hw0]
    · have hm := degreeOf_mul_eq (n := k) (slotQuad_ne_zero (K := K) hs) hw0
      have hsq : (slotQuad (K := K) s).degreeOf k = 0 :=
        degreeOf_eq_zero_of_notMem (notMem_vars_slotQuad hs hk)
      have hle := hWdeg k hk
      omega
  have hρ_zero : ∀ p : MvPolynomial (Fin 8) K, (∀ v : Fin 8, 3 < v → v ∉ p.vars) →
      aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2, 0] : Fin 8 → MvPolynomial (Fin 3) K) p = 0 →
      aeval (t631ρ (K := K)) p = 0 := by
    intro p hp h0
    refine MvPolynomial.funext fun x ↦ ?_
    rw [t631_eval_aeval, map_zero]
    have e := congrArg (MvPolynomial.eval (![x 0, x 1, x 4] : Fin 3 → K)) h0
    rw [t631_eval_aeval, map_zero] at e
    rw [← e]
    refine eval_congr_le3 hp fun i hi ↦ ?_
    fin_cases i <;> first | (exfalso; revert hi; decide) | simp [t631ρ, Function.update, MvPolynomial.eval_X]
  exact t631_diag (hwdeg 1 (by decide)) (hwdeg 2 (by decide)) (hwdeg 3 (by decide))
    (hρ_zero w hw hQ0_zero)
    (hρ_zero (pderiv 2 w) (fun v hv ↦ notMem_vars_pderiv 2 (hw v hv)) (hQ_deriv_zero 2 (Or.inl rfl)))
    (hρ_zero (pderiv 3 w) (fun v hv ↦ notMem_vars_pderiv 3 (hw v hv)) (hQ_deriv_zero 3 (Or.inr rfl)))

/-- **Closes Theorem 63.1 (`Thm63_1`, O2F-80).** -/
theorem thm63_1 [CharZero K] : Thm63_1 (K := K) :=
  thm63_1_of wSlotForm wSlotTower

end

end IntegrableSystems.CubeType.O2ConjS1
