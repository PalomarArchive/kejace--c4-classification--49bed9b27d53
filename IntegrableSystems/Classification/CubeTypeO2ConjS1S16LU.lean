module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S16
public import IntegrableSystems.Classification.CubeTypeO2ConjS1KZero

/-!
# S1.6, case (U) of Theorem 57.1 (lane L33, leaf `Thm57U` of `s1_6_of`)

Jet tower `docs/conjectures/o2-jet-tower.md` §45 (Proposition 45.2 (2), Lemma 45.1), §47
(Corollary 47.4), §57 (Theorem 57.1, case (U)).

* `eq_zero_of_aeval_exit1`: the one-variable variant of `eq_zero_of_aeval_exit2`: `F(N/D) = 0` with
  `∂₂(N/D) ≢ 0` forces `F = 0`.
* `bRule_e_eq_zero`: a rule `bRule l e κ` with `l ≠ 0` that vanishes on `{X₇ = 0}` has `e = 0`.
* **`exitGrad_upA_of_upTriv`**: in case (U) the exit gradient at the upper point vanishes
  (`ε′ = 0`) for generic `a`.
* **`exit_const_of_upTriv`** (Proposition 45.2 (2), first half; characteristic zero): in case (U)
  all partial derivatives of `eN`, `eD` vanish, i.e. `e ≡ y*` is constant.
* **`linFactor_of_kzero`** (Lemma 45.1; characteristic zero): a constant exit together with
  `R_a = X₇·q_a` at the generic level point (`K ≡ 0`) gives the factor `X₇ − y*`.
* `Thm57UK` (named, open): case (U) with a constant exit forces `K ≡ 0`
  (`K = (a₂ − y*)K̃`, the second pair of §45 and Corollary 47.4 `Cor47_4`).
* **`thm57U_of`**: `Thm57UK` gives `Thm57U`.

Not claimed: `Thm57UK`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower

noncomputable section

variable {K : Type*} [Field K]

local notation "R3" => MvPolynomial (Fin 3) K
local notation "Fr" => FractionRing (MvPolynomial (Fin 3) K)

/-! ## The exit is generic in one variable -/

/-- **One-variable variant** of `eq_zero_of_aeval_exit2`: `F(N/D) = 0` in `K(a₀, a₁, a₂)`,
`D ≠ 0`, `∂₂N·D − N·∂₂D ≠ 0` ⇒ `F = 0`. -/
theorem eq_zero_of_aeval_exit1 [CharZero K] {N D : R3} (hD : D ≠ 0)
    (hW : pderiv 2 N * D - N * pderiv 2 D ≠ 0) {F : MvPolynomial (Fin 1) K}
    (hF : aeval ![algebraMap R3 Fr N / algebraMap R3 Fr D] F = 0) : F = 0 := by
  set v : Fin 1 → Polynomial R3 := ![Polynomial.X]
  have hmem : aeval v F ∈ constCoeffSub 2 := aeval_mem_constCoeffSub 2 v (fun j ↦ by
    fin_cases j
    exact X_mem_constCoeffSub 2) F
  have hinj := IsFractionRing.injective R3 Fr
  have hD' : algebraMap R3 Fr D ≠ 0 := fun h ↦ hD (hinj (by rw [h, map_zero]))
  have hev : (aeval v F).eval₂ (algebraMap R3 Fr) (algebraMap R3 Fr N / algebraMap R3 Fr D) = 0 := by
    rw [eval₂_aeval]
    convert hF using 2
    congr 1
    funext j; fin_cases j; simp [v]
  have hc := eval_mul_pow_eq_clearHom (algebraMap R3 Fr) N D hD' (le_refl (aeval v F).natDegree)
  rw [hev, zero_mul] at hc
  have hc' : clearHom N D _ (aeval v F) = 0 := hinj (by rw [← hc, map_zero])
  have hp := eq_zero_of_clearHom_eq_zero 2 hD hW _ _ le_rfl hmem hc'
  refine eq_of_aeval_eq_zero v ![0, 0, X 0] (X 0) (fun j ↦ ?_) F hp
  fin_cases j; simp [v]

/-! ## A rule vanishing on `{X₇ = 0}` -/

/-- A rule `bRule l e κ` with `l ≠ 0` that vanishes on `{X₇ = 0}` has `e = 0`. -/
theorem bRule_e_eq_zero {l : Fin 4 → K} {e : Fin 3 → K} {κ : Fin 2 → Fin 2 → K} (hl : l ≠ 0)
    (h : ∀ y : Fin 8 → K, y 7 = 0 → eval y (bRule l e κ) = 0) : e = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, l i ≠ 0 := by
    by_contra hc; push_neg at hc; exact hl (funext hc)
  have key : ∀ p : Fin 8 → K, p 7 = 0 → (∀ j : Fin 3, e j * eval p (lamLin l) = 0) := by
    intro p hp j
    have h0 := h p hp
    have hs : ∀ u : Fin 8 → K, u 7 = 0 → eval (p + u) (bRule l e κ) = 0 := fun u hu ↦
      h _ (by simp [hp, hu])
    fin_cases j
    · show e 0 * eval p (lamLin l) = 0
      have h1 := hs (fun k ↦ if k = 0 then 1 else 0) (by simp)
      simp [bRule] at h0 h1
      simp only [lamLin, map_add, map_mul, map_sub, eval_C, eval_X]
      linear_combination h0 - h1
    · show e 1 * eval p (lamLin l) = 0
      have h1 := hs (fun k ↦ if k = 1 ∨ k = 2 ∨ k = 3 then 1 else 0) (by simp)
      simp [bRule] at h0 h1
      simp only [lamLin, map_add, map_mul, map_sub, eval_C, eval_X]
      linear_combination h0 - h1
    · show e 2 * eval p (lamLin l) = 0
      have h1 := hs (fun k ↦ if k = 4 ∨ k = 5 ∨ k = 6 then 1 else 0) (by simp)
      simp [bRule] at h0 h1
      simp only [lamLin, map_add, map_mul, map_sub, eval_C, eval_X]
      linear_combination h0 - h1
  set p : Fin 8 → K := Pi.single ((![1, 2, 4, 5] : Fin 4 → Fin 8) i) 1 with hp
  have hp7 : p 7 = 0 := by fin_cases i <;> simp [hp]
  have hlp : eval p (lamLin l) = l i := by
    fin_cases i <;> simp [hp, lamLin, Pi.single_apply]
  funext j
  have := key p hp7 j
  rw [hlp] at this
  exact (mul_eq_zero.mp this).resolve_right hi

/-! ## Case (U): the exit gradient at the upper point vanishes -/

section U

variable [CharZero K] {R : MvPolynomial (Fin 8) K}

/-- At the generic level point both exits are finite and `λ ≢ 0` at the upper point. -/
theorem generic_upper (hα : TypeAlpha R) (E : ExitData R) (hD : E.eD ≠ 0)
    (hU : ¬ ∀ v ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)), E.ZUp v) :
    Generic3 (fun a ↦ eval a E.eD ≠ 0 ∧ eval (E.upA a) E.eD ≠ 0 ∧ E.lamAt (E.upA a) ≠ 0) := by
  classical
  set S : Finset (Fin 8) := {1, 2, 3, 4, 5, 6}
  have hup := aeval_upPt_eD_ne_zero E hD
  set F : R3 := E.eD * ∏ v ∈ S.filter (fun v ↦ aeval E.upPt (E.lam v) ≠ 0), E.lam v with hFd
  have hF0 : aeval E.upPt F ≠ 0 := by
    rw [hFd, map_mul, map_prod]
    exact mul_ne_zero hup (Finset.prod_ne_zero_iff.mpr fun v hv ↦ (Finset.mem_filter.mp hv).2)
  obtain ⟨g, hg, hgen⟩ := exists_generic_exit E hD F hF0
  refine ⟨g, hg, fun a ha ↦ ?_⟩
  obtain ⟨h1, hFa⟩ := hgen a ha
  rw [hFd, map_mul, map_prod] at hFa
  have h2 : eval (E.upA a) E.eD ≠ 0 := left_ne_zero_of_mul hFa
  have hupv : ∀ v ∈ S, aeval E.upPt (E.lam v) ≠ 0 → eval (E.upA a) (E.lam v) ≠ 0 :=
    fun v hv hv0 ↦ Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hFa) v
      (Finset.mem_filter.mpr ⟨hv, hv0⟩)
  refine ⟨h1, h2, ?_⟩
  push_neg at hU
  obtain ⟨v, hv, hv0⟩ := hU
  intro h0
  have hk : ∃ k : Fin 6, (![1, 2, 3, 4, 5, 6] : Fin 6 → Fin 8) k = v := by
    simp [S] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]
  obtain ⟨k, rfl⟩ := hk
  have := lam6_lamAt E hα (E.upA a) h2 k
  rw [h0] at this
  have hz : lam6 (0 : Fin 4 → K) k = 0 := by fin_cases k <;> simp [lam6]
  rw [hz] at this
  exact mul_ne_zero h2 (hupv _ hv hv0) this.symm

/-- **Case (U) gives `ε′ = 0`**: the exit gradient vanishes at the upper point, for generic `a`. -/
theorem exitGrad_upA_of_upTriv (hR : PolyMA R) (hα : TypeAlpha R) (E : ExitData R)
    (hD : E.eD ≠ 0) (hU : ¬ ∀ v ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)), E.ZUp v)
    (hT : UpTriv R E) : Generic3 (fun a ↦ ∀ i, E.exitGrad (E.upA a) i = 0) := by
  refine generic3_imp ?_ (generic3_and (generic_upper hα E hD hU) hT)
  rintro a ⟨⟨-, h2, hl⟩, hT⟩ i
  obtain ⟨κ', hκ'⟩ := (hess_eq_bRule hR hα E (E.upA a) h2).2
  have hupp : upJet R E a = bRule (E.lamAt (E.upA a)) (E.exitGrad (E.upA a)) κ' := by
    have e : loPt (E.upA a 0) (E.upA a 1) (E.upA a 2) (E.exitAt (E.upA a)) =
        loPt (a 1) (a 2) (E.exitAt a) (E.exitAt (E.upA a)) := by simp [ExitData.upA]
    rw [upJet, ← e]; exact hκ'
  have := bRule_e_eq_zero hl (fun y hy ↦ by rw [← hupp]; exact hT y hy)
  rw [this]; rfl

/-- **Proposition 45.2 (2), first half**: in case (U) the exit is constant (all partial derivatives
of `eN`, `eD` vanish). -/
theorem exit_const_of_upTriv (hR : PolyMA R) (hα : TypeAlpha R) (E : ExitData R)
    (hD : E.eD ≠ 0) (hU : ¬ ∀ v ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)), E.ZUp v)
    (hT : UpTriv R E) : ∀ i, pderiv i E.eN = 0 ∧ pderiv i E.eD = 0 := by
  have hG := exitGrad_upA_of_upTriv hR hα E hD hU hT
  obtain ⟨n0, d0, n1, d1⟩ := lemma56_5 R E hD (generic3_imp (fun a h ↦ ⟨h 0, h 1⟩) hG)
  obtain ⟨g, hg, hgen⟩ := hG
  have w2 : pderiv 2 E.eN * E.eD - E.eN * pderiv 2 E.eD = 0 := by
    by_contra hW
    set F := (pderiv 2 E.eN * E.eD - E.eN * pderiv 2 E.eD) * E.eD with hF
    have h : aeval E.upPt F = 0 := by
      refine aeval_upPt_eq_zero_of_generic E hD hg fun a ha _ ↦ ?_
      rw [hF, map_mul]
      by_cases h0 : eval ![a 1, a 2, E.exitAt a] E.eD = 0
      · rw [h0, mul_zero]
      · rw [wr_eval_of_exitGrad E _ h0 2 (hgen a ha 2), zero_mul]
    have nN0 := notMem_vars_of_pderiv_eq_zero n0
    have nD0 := notMem_vars_of_pderiv_eq_zero d0
    have nN1 := notMem_vars_of_pderiv_eq_zero n1
    have nD1 := notMem_vars_of_pderiv_eq_zero d1
    have hFv : ∀ j : Fin 3, j ≠ 2 → j ∉ F.vars := by
      intro j hj
      have nN : j ∉ E.eN.vars := by fin_cases j <;> simp_all
      have nD : j ∉ E.eD.vars := by fin_cases j <;> simp_all
      exact notMem_vars_mul' (notMem_vars_sub (notMem_vars_mul' (notMem_vars_pderiv 2 nN) nD)
        (notMem_vars_mul' nN (notMem_vars_pderiv 2 nD))) nD
    set F' : MvPolynomial (Fin 1) K := aeval ![0, 0, X 0] F with hF'
    have back : aeval ![(X 2 : R3)] F' = F := by
      rw [hF', ← AlgHom.comp_apply, comp_aeval]
      have := hom_congr_vars
        (f₁ := (aeval fun i ↦ aeval ![(X 2 : R3)]
          ((![0, 0, X 0] : Fin 3 → MvPolynomial (Fin 1) K) i)).toRingHom)
        (f₂ := RingHom.id _) (p₁ := F) (p₂ := F) (RingHom.ext fun r ↦ by simp)
        (fun i hi _ ↦ by
          fin_cases i
          · exact absurd hi (hFv 0 (by decide))
          · exact absurd hi (hFv 1 (by decide))
          · simp) rfl
      simpa using this
    have hev : aeval ![algebraMap R3 Fr (-E.eN) / algebraMap R3 Fr E.eD] F' = 0 := by
      have e : aeval E.upPt (aeval ![(X 2 : R3)] F') =
          aeval (fun i ↦ aeval E.upPt ((![X 2] : Fin 1 → R3) i)) F' := by
        rw [← AlgHom.comp_apply, comp_aeval]
      rw [← h, ← back, e]
      refine congrArg (fun f ↦ aeval f F') (funext fun i ↦ ?_)
      fin_cases i
      simp [ExitData.upPt, ExitData.exit, neg_div]
    have hW' : pderiv 2 (-E.eN) * E.eD - (-E.eN) * pderiv 2 E.eD ≠ 0 := by
      intro h0; apply hW; rw [map_neg] at h0; linear_combination -h0
    have hz := eq_zero_of_aeval_exit1 hD hW' hev
    have : F = 0 := by rw [← back, hz, map_zero]
    exact hW ((mul_eq_zero.mp this).resolve_right hD)
  obtain ⟨n2, d2⟩ := pderiv_eq_zero_of_wr E.cop w2
  intro i
  fin_cases i
  exacts [⟨n0, d0⟩, ⟨n1, d1⟩, ⟨n2, d2⟩]

end U

/-! ## `K ≡ 0` with a constant exit gives `X₇ − y*` (Lemma 45.1) -/

section KZ

private theorem s16u_pderiv_aeval_shift (x : Fin 8 → K) (u : Fin 8) (p : MvPolynomial (Fin 8) K) :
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

private theorem s16u_eval_zero_aeval_shift (x : Fin 8 → K) (p : MvPolynomial (Fin 8) K) :
    eval (0 : Fin 8 → K) (aeval (fun i ↦ (X i + C (x i) : MvPolynomial (Fin 8) K)) p) = eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n ih =>
    simp only [map_mul, aeval_X, map_add, eval_X, eval_C, Pi.zero_apply, zero_add]
    rw [ih]

private theorem s16u_coeff_zero_dd (u v : Fin 8) (T : MvPolynomial (Fin 8) K) :
    (pderiv u (pderiv v T)).coeff 0 =
      T.coeff (Finsupp.single v 1 + Finsupp.single u 1) *
        (((Finsupp.single u 1 : Fin 8 →₀ ℕ) v : K) + 1) := by
  rw [coeff_pderiv, coeff_pderiv]
  simp [add_comm]

private theorem s16u_eval_zero_dd (u v : Fin 8) (T : MvPolynomial (Fin 8) K) :
    eval (0 : Fin 8 → K) (pderiv u (pderiv v T)) =
      eval (0 : Fin 8 → K) (pderiv u (pderiv v (homogeneousComponent 2 T))) := by
  rw [eval_zero, constantCoeff_eq, constantCoeff_eq, s16u_coeff_zero_dd, s16u_coeff_zero_dd,
    coeff_homogeneousComponent]
  have : (Finsupp.single v 1 + Finsupp.single u 1 : Fin 8 →₀ ℕ).degree = 2 := by
    rw [map_add]; simp
  rw [if_pos this]

private theorem s16u_loPt_eq_comp (a₀ a₁ a₂ y : K) :
    loPt a₀ a₁ a₂ y = ![a₀, a₁, a₂, y] ∘ levelMap := by
  funext i; fin_cases i <;> rfl

/-- **Lemma 45.1 at a level point**: if at the generic level point `(a₀, a₁³, a₂³, y)` the rule,
its first derivatives and its second derivatives not involving `X₇` vanish, then `X₇ − y ∣ R`. -/
theorem x7_sub_dvd_of_derivs [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {g : R3} (hg : g ≠ 0) (y : K)
    (hder : ∀ a : Fin 3 → K, eval a g ≠ 0 →
      eval (loPt (a 0) (a 1) (a 2) y) R = 0 ∧
      (∀ k, eval (loPt (a 0) (a 1) (a 2) y) (pderiv k R) = 0) ∧
      (∀ u v : Fin 8, u ≠ 7 → v ≠ 7 → eval (loPt (a 0) (a 1) (a 2) y) (pderiv u (pderiv v R)) = 0)) :
    (X 7 - C y) ∣ R := by
  haveI : Infinite K := Infinite.of_injective ((↑) : ℕ → K) Nat.cast_injective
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

/-- A polynomial without variables takes the same value everywhere. -/
theorem eval_eq_of_pderiv_eq_zero [CharZero K] {p : R3} (h : ∀ i, pderiv i p = 0)
    (a b : Fin 3 → K) : eval a p = eval b p := by
  show eval₂ (RingHom.id K) a p = eval₂ (RingHom.id K) b p
  refine eval₂_congr (f := RingHom.id K) (p := p) a b ?_
  intro i c hi hc
  exact absurd ((mem_vars_iff_mem_support _).mpr ⟨c, mem_support_iff.mpr hc, hi⟩)
    (notMem_vars_of_pderiv_eq_zero (h i))

/-- **`K ≡ 0` with a constant exit gives the factor `X₇ − y*`** (Lemma 45.1; the proof of
Proposition 45.2 (1)). -/
theorem linFactor_of_kzero [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hα : TypeAlpha R) (E : ExitData R) (hD : E.eD ≠ 0)
    (hc : ∀ i, pderiv i E.eN = 0 ∧ pderiv i E.eD = 0)
    (hK : Generic3 (fun a ↦ ∃ q : MvPolynomial (Fin 8) K, lowJet R E a = X 7 * q)) :
    LinFactor R ∅ := by
  haveI : Infinite K := Infinite.of_injective ((↑) : ℕ → K) Nat.cast_injective
  have hN := eval_eq_of_pderiv_eq_zero (fun i ↦ (hc i).1)
  have hDc := eval_eq_of_pderiv_eq_zero (fun i ↦ (hc i).2)
  have hD0 : eval 0 E.eD ≠ 0 := by
    intro h0
    apply hD
    refine MvPolynomial.funext fun a ↦ ?_
    rw [hDc a 0, h0, map_zero]
  set y : K := -(eval 0 E.eN) / eval 0 E.eD with hy
  have hex : ∀ a, E.exitAt a = y := fun a ↦ by
    rw [ExitData.exitAt, hN a 0, hDc a 0]
  have hyl : y * eval 0 E.eD + eval 0 E.eN = 0 := by
    rw [hy]; field_simp; ring
  obtain ⟨g, hg, hgen⟩ := hK
  refine linFactor_of_X7 (y := y) (x7_sub_dvd_of_derivs hR hg y fun a ha ↦ ?_)
  obtain ⟨q, hq⟩ := hgen a ha
  have hev : ∀ p : MvPolynomial (Fin 8) K,
      eval (loPt (a 0) (a 1) (a 2) y) p = eval ![a 0, a 1, a 2, y] (rename levelMap p) := fun p ↦ by
    rw [eval_rename, ← s16u_loPt_eq_comp]
  refine ⟨?_, fun k ↦ ?_, fun u v hu hv ↦ ?_⟩
  · rw [hev, hα, map_zero]
  · rw [hev]
    have e' : rename levelMap (pderiv k R) = lgrad R k := rfl
    rw [e', E.grad k]
    have hr : ∀ p : R3, eval ![a 0, a 1, a 2, y] (rename Fin.castSucc p) = eval a p := fun p ↦ by
      have hh : (![a 0, a 1, a 2, y] ∘ Fin.castSucc) = a := by
        funext i; fin_cases i <;> rfl
      rw [eval_rename, hh]
    have hc1 : eval ![a 0, a 1, a 2, y]
        (X 3 * rename Fin.castSucc E.eD + rename Fin.castSucc E.eN) = 0 := by
      simp only [map_add, map_mul, eval_X, hr, hN a 0, hDc a 0]
      exact hyl
    rw [map_mul, hc1, zero_mul]
  · have hT : trAt (loPt (a 0) (a 1) (a 2) y) R =
        aeval (fun i ↦ (X i + C (loPt (a 0) (a 1) (a 2) y i) : MvPolynomial (Fin 8) K)) R :=
      O2ConjS2.trAt_eq_aeval hR _
    have e1 : eval (loPt (a 0) (a 1) (a 2) y) (pderiv u (pderiv v R)) =
        eval (0 : Fin 8 → K) (pderiv u (pderiv v (trAt (loPt (a 0) (a 1) (a 2) y) R))) := by
      rw [hT, s16u_pderiv_aeval_shift, s16u_pderiv_aeval_shift, s16u_eval_zero_aeval_shift]
    rw [e1, s16u_eval_zero_dd]
    have e2 : homogeneousComponent 2 (trAt (loPt (a 0) (a 1) (a 2) y) R) = X 7 * q := by
      rw [← hq, lowJet, hex a]
    have h7 : ∀ (w : Fin 8) (p : MvPolynomial (Fin 8) K), w ≠ 7 →
        pderiv w (X 7 * p) = X 7 * pderiv w p := fun w p hw ↦ by
      rw [pderiv_mul, pderiv_X_of_ne (Ne.symm hw)]; simp
    rw [e2, h7 v _ hv, h7 u _ hu]
    simp

end KZ

/-! ## Theorem 57.1, case (U) -/

/-- **Case (U) forces `K ≡ 0`** (Proposition 45.2 (2), second half: `K = (a₂ − y*)K̃`; the second
pair of §45 at `a′ ∈ M` with `λ′ = λ(a′) ≠ 0` and `(λ₁, λ₂) ≠ 0` (`¬ E₄`); Corollary 47.4
(`Cor47_4`): `C₀ ≡ 0` or `K = 0`; Remark 47.1: `C₀ ≡ 0` iff `K̃ = 0`). Stated with the constant exit
already derived (`exit_const_of_upTriv`). -/
def Thm57UK : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R), S16Setting R E → ¬ E.E4 →
  UpTriv R E → (∀ i, pderiv i E.eN = 0 ∧ pderiv i E.eD = 0) →
  Generic3 (fun a ↦ lowJet R E a = X 7 * lamLin (E.lamAt a))

/-- **`Thm57U` from `Thm57UK`** (characteristic zero): the constant exit is
`exit_const_of_upTriv`, the factor is `linFactor_of_kzero`. -/
theorem thm57U_of [CharZero K] (hK : Thm57UK (K := K)) : Thm57U (K := K) := by
  intro R E hS hE4 hT
  have hc := exit_const_of_upTriv hS.ma hS.ord.1 E hS.eD hS.zup hT
  exact linFactor_of_kzero hS.ma hS.ord.1 E hS.eD hc
    (generic3_imp (fun a h ↦ ⟨_, h⟩) (hK R E hS hE4 hT hc))

end

end IntegrableSystems.CubeType.O2ConjS1
