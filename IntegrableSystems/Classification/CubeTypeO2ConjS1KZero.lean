module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18
public import IntegrableSystems.Classification.CubeTypeO2ConjS2L182

/-!
# `K ≡ 0` gives the factor `X₇ − y*` (O2F-86i), part 1: the derivative characterisation of order three

`Ord2 p` (`p` and all `∂_k p` vanish on the level subspace `Λ̃`) and `Ord3 p` (all `∂_k p` are in
`Ord2`) are the derivative conditions that the proof of Lemma 45.1
(`O2LevelIdeal.eq_zero_of_mem_levelIdeal_pow_three`) really uses. `eq_zero_of_ord3`: a multiaffine
`R` with `Ord3 R` is zero (the proof of Lemma 45.1 with the ideal memberships replaced by these
hypotheses).

Not claimed: anything else.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower

noncomputable section

variable {K : Type*} [Field K]

/-- `p` and all its first derivatives vanish on `Λ̃` (on the two block collapses). -/
def Ord2 (p : MvPolynomial (Fin 8) K) : Prop :=
  tauB 1 2 3 (tauB 4 5 6 p) = 0 ∧ ∀ k, tauB 1 2 3 (tauB 4 5 6 (pderiv k p)) = 0

/-- `p` and all its first and second derivatives vanish on `Λ̃`. -/
def Ord3 (p : MvPolynomial (Fin 8) K) : Prop := Ord2 p ∧ ∀ k, Ord2 (pderiv k p)

theorem level_decomp' {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (h : Ord2 R) :
    tauB 1 2 3 R = 0 ∧ tauB 4 5 6 R = 0 ∧
      R = (X 1 - X 3) * cA 1 2 3 R + (X 2 - X 3) * cB 1 2 3 R := by
  have hA : ∀ v, Aff v R := fun v => aff_of_degreeOf_le (hR v)
  have t1 := tauB_one_eq_zero hA h.1 (h.2 4) (h.2 5)
  exact ⟨t1, tauB_two_eq_zero hA h.1 (h.2 1) (h.2 2),
    block_decomp (by decide) (by decide) (by decide) (hA 1) (hA 2) (hA 3) t1⟩

/-- **Lemma 45.1 from derivative conditions**: a multiaffine `R` that vanishes to order three on
`Λ̃` in the sense `Ord3` is zero. -/
theorem eq_zero_of_ord3 {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (h : Ord3 R) : R = 0 := by
  have hA : ∀ v, Aff v R := fun v => aff_of_degreeOf_le (hR v)
  obtain ⟨-, -, hdec⟩ := level_decomp' hR h.1
  -- `tauB 1 2 3 (∂ₖ R) = 0` for `k = 1, 2`
  have hk : ∀ k, tauB 1 2 3 (pderiv k R) = 0 := by
    intro k
    exact tauB_one_eq_zero (fun v => aff_pderiv k (hA v)) (h.2 k).1 ((h.2 k).2 4) ((h.2 k).2 5)
  have a1 : (1 : Fin 8) ∉ (cA 1 2 3 R).vars := cA_i (by decide) (hA 1)
  have a3 : (3 : Fin 8) ∉ (cA 1 2 3 R).vars := cA_c (by decide) (by decide) (hA 3)
  have a2 := cA_aff_j (c := (3 : Fin 8)) (show (1 : Fin 8) ≠ 2 by decide) (hA 2)
  have b2 : (2 : Fin 8) ∉ (cB 1 2 3 R).vars := cB_j (by decide) (hA 2)
  have b3 : (3 : Fin 8) ∉ (cB 1 2 3 R).vars := cB_c (by decide) (by decide) (hA 3)
  have b1 := cB_aff_i (j := (2 : Fin 8)) (c := (3 : Fin 8)) (hA 1)
  have d1 : pderiv 1 R = cA 1 2 3 R + (X 2 - X 3) * pderiv 1 (cB 1 2 3 R) := by
    conv_lhs => rw [hdec]
    simp only [map_add, map_sub, pderiv_mul, pderiv_X_self,
      pderiv_X_of_ne (show (2 : Fin 8) ≠ 1 by decide),
      pderiv_X_of_ne (show (3 : Fin 8) ≠ 1 by decide), pderiv_eq_zero_of_notMem_vars a1]
    ring
  have d2 : pderiv 2 R = (X 1 - X 3) * pderiv 2 (cA 1 2 3 R) + cB 1 2 3 R := by
    conv_lhs => rw [hdec]
    simp only [map_add, map_sub, pderiv_mul, pderiv_X_self,
      pderiv_X_of_ne (show (1 : Fin 8) ≠ 2 by decide),
      pderiv_X_of_ne (show (3 : Fin 8) ≠ 2 by decide), pderiv_eq_zero_of_notMem_vars b2]
    ring
  have tA : tauB 1 2 3 (cA 1 2 3 R) = 0 := by
    have := hk 1
    rwa [d1, map_add, map_mul, map_sub, tauB_X_j, tauB_X_c (by decide) (by decide), sub_self,
      zero_mul, add_zero] at this
  have tB : tauB 1 2 3 (cB 1 2 3 R) = 0 := by
    have := hk 2
    rwa [d2, map_add, map_mul, map_sub, tauB_X_i (by decide), tauB_X_c (by decide) (by decide),
      sub_self, zero_mul, zero_add] at this
  have zA : cA 1 2 3 R = 0 :=
    eq_zero_of_tauB_eq_zero (u := 2)
      ⟨notMem_vars_pderiv 2 a1, a2.eq.2, notMem_vars_pderiv 2 a3⟩
      ⟨notMem_vars_zs a1, notMem_vars_zs_self 2 _, notMem_vars_zs a3⟩ tauB_X_j a2.eq.1 tA
  have zB : cB 1 2 3 R = 0 :=
    eq_zero_of_tauB_eq_zero (u := 1)
      ⟨b1.eq.2, notMem_vars_pderiv 1 b2, notMem_vars_pderiv 1 b3⟩
      ⟨notMem_vars_zs_self 1 _, notMem_vars_zs b2, notMem_vars_zs b3⟩ (tauB_X_i (by decide))
      b1.eq.1 tB
  linear_combination hdec + (X 1 - X 3) * zA + (X 2 - X 3) * zB

/-! ## Taylor data of a translate -/

private theorem pderiv_aeval_shift (x : Fin 8 → K) (u : Fin 8) (p : MvPolynomial (Fin 8) K) :
    pderiv u (aeval (fun i ↦ (X i + C (x i) : MvPolynomial (Fin 8) K)) p) =
      aeval (fun i ↦ (X i + C (x i) : MvPolynomial (Fin 8) K)) (pderiv u p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n ih =>
    simp only [map_mul, pderiv_mul, ih, aeval_X, map_add]
    by_cases hn : n = u
    · subst hn; simp
    · simp [pderiv_X_of_ne hn, Pi.single_apply, Ne.symm hn]

private theorem eval_zero_aeval_shift (x : Fin 8 → K) (p : MvPolynomial (Fin 8) K) :
    eval (0 : Fin 8 → K) (aeval (fun i ↦ (X i + C (x i) : MvPolynomial (Fin 8) K)) p) = eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n ih =>
    simp only [map_mul, aeval_X, map_add, eval_X, eval_C, Pi.zero_apply, zero_add]
    rw [ih]

private theorem coeff_zero_dd (u v : Fin 8) (T : MvPolynomial (Fin 8) K) :
    (pderiv u (pderiv v T)).coeff 0 =
      T.coeff (Finsupp.single v 1 + Finsupp.single u 1) * (((Finsupp.single u 1 : Fin 8 →₀ ℕ) v : K) + 1) := by
  rw [coeff_pderiv, coeff_pderiv]
  simp [add_comm]

private theorem eval_zero_dd_eq_comp2 (u v : Fin 8) (T : MvPolynomial (Fin 8) K) :
    eval (0 : Fin 8 → K) (pderiv u (pderiv v T)) =
      eval (0 : Fin 8 → K) (pderiv u (pderiv v (homogeneousComponent 2 T))) := by
  rw [eval_zero, constantCoeff_eq, constantCoeff_eq, coeff_zero_dd, coeff_zero_dd,
    coeff_homogeneousComponent]
  have : (Finsupp.single v 1 + Finsupp.single u 1 : Fin 8 →₀ ℕ).degree = 2 := by
    rw [map_add]; simp
  rw [if_pos this]


/-! ## The constant exit -/

open scoped Classical in
/-- The constant exit value `y*` (for `mobDet m = 0`, `(m₀, m₁) ≠ 0`). -/
def ystar (m : Fin 4 → K) : K := if m 1 ≠ 0 then -m 3 / m 1 else -m 2 / m 0

open scoped Classical in
theorem psiV_eq_ystar {m : Fin 4 → K} (hd : mobDet m = 0) (hm : m 0 ≠ 0 ∨ m 1 ≠ 0) {u : K}
    (hu : m 0 + m 1 * u ≠ 0) : psiV m u = ystar m := by
  unfold psiV ystar mobDet at *
  by_cases h1 : m 1 ≠ 0
  · rw [if_pos h1, div_eq_div_iff hu h1]
    linear_combination hd
  · push Not at h1
    have h0 : m 0 ≠ 0 := hm.resolve_right (not_not.mpr h1)
    rw [if_neg (not_not.mpr h1), div_eq_div_iff hu h0]
    have h3 : m 3 = 0 := by
      rw [h1] at hd
      have : m 0 * m 3 = 0 := by linear_combination hd
      exact (mul_eq_zero.mp this).resolve_left h0
    rw [h1, h3]; ring

private theorem loPt_eq_comp' (a₀ a₁ a₂ y : K) : loPt a₀ a₁ a₂ y = ![a₀, a₁, a₂, y] ∘ levelMap := by
  funext i; fin_cases i <;> rfl

private theorem linPsi_ne_zero {m : Fin 4 → K} (hm : m 0 ≠ 0 ∨ m 1 ≠ 0) :
    (C (m 0) + C (m 1) * X 1 : MvPolynomial (Fin 3) K) ≠ 0 := by
  intro h
  have h0 := congrArg (eval (fun _ ↦ (0 : K))) h
  have h1 := congrArg (eval (fun _ ↦ (1 : K))) h
  simp at h0 h1
  rcases hm with hm | hm
  · exact hm h0
  · rw [h0, zero_add] at h1; exact hm h1

/-- **Derivatives of a constant-exit `K ≡ 0` rule at the generic level point with top `y*`.**
At a generic level point `(a₀, a₁³, a₂³, y*)` the rule, its first derivatives and its second
derivatives not involving `X₇` vanish. -/
theorem kzero_derivs {R : MvPolynomial (Fin 8) K} {E : ExitData R} {m : Fin 4 → K}
    (S : S18Setting R E m) (hd : mobDet m = 0) (hK : KZero R E m) :
    ∃ g : MvPolynomial (Fin 3) K, g ≠ 0 ∧ ∀ a : Fin 3 → K, eval a g ≠ 0 →
      eval (loPt (a 0) (a 1) (a 2) (ystar m)) R = 0 ∧
      (∀ k, eval (loPt (a 0) (a 1) (a 2) (ystar m)) (pderiv k R) = 0) ∧
      (∀ u v : Fin 8, u ≠ 7 → v ≠ 7 →
        eval (loPt (a 0) (a 1) (a 2) (ystar m)) (pderiv u (pderiv v R)) = 0) := by
  obtain ⟨g, hg, hgen⟩ := hK
  obtain ⟨hm, c, hc, heD, heN⟩ := S.psi
  refine ⟨g * (C (m 0) + C (m 1) * X 1), mul_ne_zero hg (linPsi_ne_zero hm), fun a ha ↦ ?_⟩
  rw [eval_mul] at ha
  have hga : eval a g ≠ 0 := left_ne_zero_of_mul ha
  have hl : m 0 + m 1 * a 1 ≠ 0 := by simpa using right_ne_zero_of_mul ha
  have hpsi := psiV_eq_ystar hd hm hl
  have hjet : jet R a (psiV m (a 1)) 2 = X 7 * lamF (E.lamAt a) := hgen a hga
  rw [hpsi] at hjet
  set y := ystar m with hy
  have hα : rename levelMap R = 0 := S.ord.1
  have hev : ∀ q : MvPolynomial (Fin 8) K,
      eval (loPt (a 0) (a 1) (a 2) y) q = eval ![a 0, a 1, a 2, y] (rename levelMap q) := fun q ↦ by
    rw [eval_rename, ← loPt_eq_comp']
  refine ⟨?_, fun k ↦ ?_, fun u v hu hv ↦ ?_⟩
  · rw [hev, hα, map_zero]
  · rw [hev]
    have e := E.grad k
    have e' : rename levelMap (pderiv k R) = lgrad R k := rfl
    rw [e', e]
    have hc1 : eval ![a 0, a 1, a 2, y] (X 3 * rename Fin.castSucc E.eD + rename Fin.castSucc E.eN) = 0 := by
      have hr : ∀ q : MvPolynomial (Fin 3) K,
          eval ![a 0, a 1, a 2, y] (rename Fin.castSucc q) = eval a q := fun q ↦ by
        have hh : (![a 0, a 1, a 2, y] ∘ Fin.castSucc) = a := by
          funext i; fin_cases i <;> rfl
        rw [eval_rename, hh]
      simp only [map_add, map_mul, eval_X, hr, heD, heN, eval_C]
      have hy1 : y * (m 0 + m 1 * a 1) = -(m 2 + m 3 * a 1) := by
        rw [← hpsi]; unfold psiV; exact div_mul_cancel₀ _ hl
      have hv : (![a 0, a 1, a 2, y] : Fin 4 → K) 3 = y := rfl
      rw [hv]
      linear_combination c * hy1
    rw [map_mul, hc1, zero_mul]
  · have hR := S.ma
    have hT : trAt (loPt (a 0) (a 1) (a 2) y) R =
        aeval (fun i ↦ (X i + C (loPt (a 0) (a 1) (a 2) y i) : MvPolynomial (Fin 8) K)) R :=
      O2ConjS2.trAt_eq_aeval hR _
    have e1 : eval (loPt (a 0) (a 1) (a 2) y) (pderiv u (pderiv v R)) =
        eval (0 : Fin 8 → K) (pderiv u (pderiv v (trAt (loPt (a 0) (a 1) (a 2) y) R))) := by
      rw [hT, pderiv_aeval_shift, pderiv_aeval_shift, eval_zero_aeval_shift]
    rw [e1, eval_zero_dd_eq_comp2]
    have e2 : homogeneousComponent 2 (trAt (loPt (a 0) (a 1) (a 2) y) R) = X 7 * lamF (E.lamAt a) :=
      hjet
    have h7 : ∀ (w : Fin 8) (q : MvPolynomial (Fin 8) K), w ≠ 7 →
        pderiv w (X 7 * q) = X 7 * pderiv w q := fun w q hw ↦ by
      rw [pderiv_mul, pderiv_X_of_ne (Ne.symm hw)]; simp
    rw [e2, h7 v _ hv, h7 u _ hu]
    simp

private theorem eval_aeval' (x : Fin 8 → K) (σ : Fin 8 → MvPolynomial (Fin 8) K)
    (p : MvPolynomial (Fin 8) K) :
    eval x (aeval σ p) = eval (fun i ↦ eval x (σ i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n ih => simp only [map_mul, aeval_X, eval_X, ih]

private theorem eval_congr_of_notMem_vars {q : MvPolynomial (Fin 8) K} {k : Fin 8} (hk : k ∉ q.vars)
    (x z : Fin 8 → K) (h : ∀ i, i ≠ k → x i = z i) : eval x q = eval z q := by
  show eval₂ (RingHom.id K) x q = eval₂ (RingHom.id K) z q
  refine eval₂_congr (f := RingHom.id K) (p := q) x z ?_
  intro i c hi hc
  refine h i ?_
  rintro rfl
  exact hk ((mem_vars_iff_mem_support _).mpr ⟨c, mem_support_iff.mpr hc, hi⟩)

private theorem loPt_y_congr (a b c y y' : K) (i : Fin 8) (hi : i ≠ 7) :
    loPt a b c y i = loPt a b c y' i := by
  unfold loPt
  fin_cases i <;> simp_all

/-- A polynomial free of `X₇` that vanishes at the points `(a₀, a₁³, a₂³, y)` with `g(a) ≠ 0` has
vanishing double block collapse. -/
theorem tauBtau_eq_zero_of_eval [Infinite K] {q : MvPolynomial (Fin 8) K} (h7 : (7 : Fin 8) ∉ q.vars)
    {g : MvPolynomial (Fin 3) K} (hg : g ≠ 0) (y : K)
    (h : ∀ a : Fin 3 → K, eval a g ≠ 0 → eval (loPt (a 0) (a 1) (a 2) y) q = 0) :
    tauB 1 2 3 (tauB 4 5 6 q) = 0 := by
  set r := tauB 1 2 3 (tauB 4 5 6 q) with hr
  set G : MvPolynomial (Fin 8) K := rename (![0, 3, 6] : Fin 3 → Fin 8) g with hG
  have hG0 : G ≠ 0 := by
    intro h0
    apply hg
    have hinj : Function.Injective (![0, 3, 6] : Fin 3 → Fin 8) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hij; decide)
    exact rename_injective _ hinj (h0.trans (map_zero _).symm)
  have key : ∀ x : Fin 8 → K, eval x r = eval (loPt (x 0) (x 3) (x 6) (x 7)) q := by
    intro x
    rw [hr]
    unfold tauB
    rw [eval_aeval', eval_aeval']
    congr 2
    funext i
    fin_cases i <;> simp [loPt, Function.update]
  have hrG : r * G = 0 := by
    refine MvPolynomial.funext fun x ↦ ?_
    rw [map_mul, map_zero]
    by_cases hx : eval x G = 0
    · rw [hx, mul_zero]
    · have hx' : eval ![x 0, x 3, x 6] g ≠ 0 := by
        rw [hG, eval_rename] at hx
        have e : (x ∘ ![0, 3, 6]) = ![x 0, x 3, x 6] := by funext i; fin_cases i <;> rfl
        rwa [e] at hx
      have h0 : eval (loPt (x 0) (x 3) (x 6) y) q = 0 := h ![x 0, x 3, x 6] hx'
      rw [key, eval_congr_of_notMem_vars h7 _ (loPt (x 0) (x 3) (x 6) y)
        (fun i hi ↦ loPt_y_congr _ _ _ _ _ i hi), h0, zero_mul]
  exact (mul_eq_zero.mp hrG).resolve_right hG0

/-! ## The factor `X₇ − y*` -/

/-- **O2F-86i.** In the constant-exit setting, `K ≡ 0` gives the factor `X₇ − y*`: the polynomial
`B = R(X₇ = y*)` satisfies the derivative conditions `Ord3` (its Taylor components below order three
at the generic level point vanish), hence is zero by Lemma 45.1 (`eq_zero_of_ord3`). -/
theorem kZeroDvd [CharZero K] : KZeroDvd (K := K) := by
  intro R E m S hd hK
  haveI : Infinite K := Infinite.of_injective ((↑) : ℕ → K) Nat.cast_injective
  obtain ⟨g, hg, hder⟩ := kzero_derivs S hd hK
  refine ⟨ystar m, ?_⟩
  set y := ystar m with hy
  have hR := S.ma
  obtain ⟨hdec, h7a⟩ := (aff_of_degreeOf_le (hR 7)).eq
  set B := R - (X 7 - C y) * pderiv 7 R with hB
  have hBeq : B = C y * pderiv 7 R + zs 7 R := by
    rw [hB]; linear_combination hdec
  have hB7 : (7 : Fin 8) ∉ B.vars := by
    rw [hBeq]
    refine notMem_vars_add ?_ (notMem_vars_zs_self 7 R)
    intro hm
    have := (vars_mul (C y) (pderiv 7 R)) hm
    rw [vars_C] at this
    simpa using h7a (by simpa using this)
  have hBma : PolyMA B := by
    intro v
    by_cases hv : v = 7
    · subst hv
      rw [degreeOf_eq_zero_of_notMem hB7]; exact Nat.zero_le 1
    · rw [hBeq]
      have h1 : (pderiv 7 R).degreeOf v ≤ 1 := (aff_pderiv 7 (aff_of_degreeOf_le (hR v))).degreeOf_le
      have h2 : (zs 7 R).degreeOf v ≤ 1 :=
        (aff_zs (Ne.symm hv) (aff_of_degreeOf_le (hR v))).degreeOf_le
      exact (degreeOf_add_le v _ _).trans (max_le ((degreeOf_C_mul_le _ v _).trans h1) h2)
  -- derivatives of `B`
  have dB : ∀ u : Fin 8, u ≠ 7 → pderiv u B = pderiv u R - (X 7 - C y) * pderiv u (pderiv 7 R) := by
    intro u hu
    rw [hB, map_sub, pderiv_mul, map_sub, pderiv_X_of_ne (Ne.symm hu), pderiv_C]
    simp
  have dB2 : ∀ u v : Fin 8, u ≠ 7 → v ≠ 7 → pderiv u (pderiv v B) =
      pderiv u (pderiv v R) - (X 7 - C y) * pderiv u (pderiv v (pderiv 7 R)) := by
    intro u v hu hv
    rw [dB v hv, map_sub, pderiv_mul, map_sub, pderiv_X_of_ne (Ne.symm hu), pderiv_C]
    simp
  have ev7 : ∀ (a : Fin 3 → K) (q : MvPolynomial (Fin 8) K),
      eval (loPt (a 0) (a 1) (a 2) y) ((X 7 - C y) * q) = 0 := fun a q ↦ by
    simp [loPt]
  have tz : ∀ q : MvPolynomial (Fin 8) K, (7 : Fin 8) ∉ q.vars →
      (∀ a : Fin 3 → K, eval a g ≠ 0 → eval (loPt (a 0) (a 1) (a 2) y) q = 0) →
      tauB 1 2 3 (tauB 4 5 6 q) = 0 := fun q hq h ↦ tauBtau_eq_zero_of_eval hq hg y h
  have hB0 : tauB 1 2 3 (tauB 4 5 6 B) = 0 := tz B hB7 fun a ha ↦ by
    rw [hB, map_sub, ev7, sub_zero]; exact (hder a ha).1
  have hB1 : ∀ k, tauB 1 2 3 (tauB 4 5 6 (pderiv k B)) = 0 := fun k ↦ by
    by_cases hk : k = 7
    · rw [hk, pderiv_eq_zero_of_notMem_vars hB7]; simp
    · refine tz _ (notMem_vars_pderiv k hB7) fun a ha ↦ ?_
      rw [dB k hk, map_sub, ev7, sub_zero]; exact (hder a ha).2.1 k
  have hB2 : ∀ k l, tauB 1 2 3 (tauB 4 5 6 (pderiv l (pderiv k B))) = 0 := fun k l ↦ by
    by_cases hk : k = 7
    · rw [hk, pderiv_eq_zero_of_notMem_vars hB7]; simp
    by_cases hl : l = 7
    · rw [hl, pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv k hB7)]; simp
    · refine tz _ (notMem_vars_pderiv l (notMem_vars_pderiv k hB7)) fun a ha ↦ ?_
      rw [dB2 l k hl hk, map_sub, ev7, sub_zero]; exact (hder a ha).2.2 l k hl hk
  have hBzero : B = 0 :=
    eq_zero_of_ord3 hBma ⟨⟨hB0, hB1⟩, fun k ↦ ⟨hB1 k, fun l ↦ hB2 k l⟩⟩
  refine ⟨pderiv 7 R, ?_⟩
  have : R - (X 7 - C y) * pderiv 7 R = 0 := hBzero
  linear_combination this

end

end IntegrableSystems.CubeType.O2ConjS1
