module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S16
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Lin562
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18R2Bridge
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Lin2

/-!
# S1.6, case (L): the linear rules at the lower and the upper point (O2F-81, lane L50)

Jet tower `docs/conjectures/o2-jet-tower.md` §§56–57 (Lemma 56.1 at the rule, the first pair for all
pairs of upper faces).

* **`pairConsAll_at`**: at a level point with finite lower and upper exit, the two 2-jets of the first
  pair satisfy all six cleared top equalities (`PairConsAll`), from `pairTower_of_frame_all`.
* `cvec v s ε₁ ε₂`: the coefficient vector with `ε₁` in the level-one slot `v + 1` and `ε₂` in the
  level-two slot `s + 4`; `LinAt R E v s a`: the 2-jet at `a` is
  `linRule λ_a ε₀(a) (cvec v s ε₁(a) ε₂(a))`, i.e. `R_a = λ_a·(X₇ − ε₀X₀ − ε₁X_{v+1} − ε₂X_{s+4})`.
* **`linAt_of_lowLin`** (Lemma 56.1 at the rule): in case (L), if `λ_w ≢ 0` for the level-one
  indices `w ≠ v + 1` and the level-two indices `w ≠ s + 4`, then `LinAt R E v s a` at generic `a`
  (the coefficient of `X_w²` of `λ_a·ℓ_a` is `−λ_w c_w`, and `bRule` has no squares).
* **`linAt_up`** (the specialisation half of Lemma 56.1): `LinAt` is cleared to a family of
  polynomial identities in `a`, so it also holds at the upper point `a′ = (a₁, a₂, e(a))` for generic
  `a`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower O2Thm5Segre

noncomputable section

variable {K : Type*} [Field K]

local notation "R3" => MvPolynomial (Fin 3) K

/-! ## The first pair, all pairs of upper faces -/

section PairAll

private theorem s16la_leading_all {Plo Pup : MvPolynomial (Fin 8) K}
    (hm : ∀ k < 2, homogeneousComponent k Plo = 0) (hn : ∀ k < 2, homogeneousComponent k Pup = 0)
    (hT : PairTowerAll Plo Pup) (i j : Fin 4) :
    crossPolyV2 (tab (homogeneousComponent 2 Plo)) (tab (homogeneousComponent 2 Pup)) i j = 0 := by
  obtain ⟨ql, hql, hql0⟩ := vTab_factorR2 Plo (by norm_num) hm
  obtain ⟨qu, hqu, hqu0⟩ := vTab_factorR2 Pup (by norm_num) hn
  have h := hT i j
  have e1 : vTab Plo 0 = fun S ↦ Polynomial.X ^ (2 - 1) * ql S := funext hql
  have e2 : vTab Pup 0 = fun S ↦ Polynomial.X ^ (2 - 1) * qu S := funext hqu
  rw [e1, e2, O2ConjSInfra.crossPolyV2_smul] at h
  have hne : (MvPolynomial.C (((Polynomial.X : Polynomial K) ^ (2 - 1)) ^ 6 *
      ((Polynomial.X : Polynomial K) ^ (2 - 1)) ^ 2) : MvPolynomial (Fin 11) (Polynomial K)) ≠ 0 := by
    rw [Ne, MvPolynomial.C_eq_zero]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ Polynomial.X_ne_zero))
      (pow_ne_zero _ (pow_ne_zero _ Polynomial.X_ne_zero))
  have h0 := (mul_eq_zero.mp h).resolve_left hne
  have h1 := congrArg (MvPolynomial.map (Polynomial.evalRingHom (0 : K))) h0
  rw [map_crossPolyV2, map_zero] at h1
  convert h1 using 2
  · funext S; exact (hql0 S).symm
  · funext S; exact (hqu0 S).symm

variable {R : MvPolynomial (Fin 8) K}

/-- **The first pair, all pairs of upper faces**, at a point with finite lower and upper exit. -/
theorem pairConsAll_at [CharZero K] (hR : PolyMA R) (hG : GenericAgree (evalP R))
    (hα : TypeAlpha R) (E : ExitData R) (a : Fin 3 → K) (h1 : eval a E.eD ≠ 0)
    (h2 : eval (E.upA a) E.eD ≠ 0) : PairConsAll (lowJet R E a) (upJet R E a) := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have h2' : eval ![a 1, a 2, E.exitAt a] E.eD ≠ 0 := h2
  have hlow := (hess_eq_bRule hR hα E a h1).1
  have hupp := (hess_eq_bRule hR hα E ![a 1, a 2, E.exitAt a] h2').1
  set e := E.exitAt a with he
  set e' := E.exitAt ![a 1, a 2, e] with he'
  have hlo : eval (fun v ↦ (![a 0, a 1, a 2, e, e'] : Fin 5 → K) (O2Thm12Pair.lvLo v)) R = 0 := by
    rw [← loPt_eq]; exact eval_R_exit hα a e
  have hup : eval (fun v ↦ (![a 0, a 1, a 2, e, e'] : Fin 5 → K) (O2Thm12Pair.lvUp v)) R = 0 := by
    rw [← loPt_eq_up]; exact eval_R_exit hα ![a 1, a 2, e] e'
  have hT := pairTower_of_frame_all hR hG (![a 0, a 1, a 2, e, e'] : Fin 5 → K) hlo hup
  rw [← loPt_eq, ← loPt_eq_up] at hT
  intro i j
  exact s16la_leading_all hlow hupp hT i j

end PairAll

/-! ## Lemma 56.1 at a point with a prescribed support -/

section Shape

/-- The coefficient vector with `ε₁` in the level-one slot `v + 1` and `ε₂` in the level-two slot
`s + 4` (`c k` is `c_{k+1}`, as in `linRule`). -/
def cvec (v s : Fin 3) (e1 e2 : K) : Fin 6 → K :=
  ![if v = 0 then e1 else 0, if v = 1 then e1 else 0, if v = 2 then e1 else 0,
    if s = 0 then e2 else 0, if s = 1 then e2 else 0, if s = 2 then e2 else 0]

private theorem s16la_eval_single (l : Fin 4 → K) (e0 : K) (c : Fin 8 → K) (w : Fin 8)
    (h0 : w ≠ 0) (h7 : w ≠ 7) :
    eval (Pi.single w 1) (lamLin l * (X 7 - C e0 * X 0 - ∑ v, C (c v) * X v)) =
      eval (Pi.single w 1) (lamLin l) * (-c w) := by
  simp only [map_mul, map_sub, map_sum, eval_X, eval_C]
  congr 1
  rw [Finset.sum_eq_single w]
  · simp [Ne.symm h0, Ne.symm h7]
  · intro b _ hb; simp [hb]
  · simp

private theorem s16la_bRule_single (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) (w : Fin 8) :
    eval (Pi.single w 1) (bRule l e κ) = 0 := by
  fin_cases w <;> simp [bRule] <;> ring

/-- **Lemma 56.1 with a prescribed support**: if `λ ∣ bRule` and `λ_w ≠ 0` off the slots `v + 1`,
`s + 4`, then `bRule = linRule λ ε₀ (cvec v s ε₁ ε₂)`. -/
theorem bRule_eq_linRule {l : Fin 4 → K} {e : Fin 3 → K} {κ : Fin 2 → Fin 2 → K} (hl : l ≠ 0)
    (hd : lamLin l ∣ bRule l e κ) (v s : Fin 3)
    (hv : ∀ k : Fin 3, k ≠ v → lam6 l (Fin.castLE (by norm_num) k) ≠ 0)
    (hs : ∀ k : Fin 3, k ≠ s → lam6 l (Fin.natAdd 3 k) ≠ 0) :
    bRule l e κ = linRule l (e 0) (cvec v s (e 1) (e 2)) := by
  obtain ⟨c, hc0, hc7, hs1, hs2, hb⟩ := lemma56_1 l e κ hl hd
  have hw : ∀ w : Fin 8, w ≠ 0 → w ≠ 7 → eval (Pi.single w 1) (lamLin l) * (-c w) = 0 :=
    fun w h0 h7 ↦ by rw [← s16la_eval_single l (e 0) c w h0 h7, ← hb, s16la_bRule_single]
  have w1 := hw 1 (by decide) (by decide); have w2 := hw 2 (by decide) (by decide)
  have w3 := hw 3 (by decide) (by decide); have w4 := hw 4 (by decide) (by decide)
  have w5 := hw 5 (by decide) (by decide); have w6 := hw 6 (by decide) (by decide)
  simp [lamLin] at w1 w2 w3 w4 w5 w6
  have v0 := hv 0; have v1 := hv 1; have v2 := hv 2
  have s0 := hs 0; have s1 := hs 1; have s2 := hs 2
  simp [lam6] at v0 v1 v2 s0 s1 s2
  have z1 : v ≠ 0 → c 1 = 0 := fun h ↦ w1.resolve_left (v0 (Ne.symm h))
  have z2 : v ≠ 1 → c 2 = 0 := fun h ↦ w2.resolve_left (v1 (Ne.symm h))
  have z3 : v ≠ 2 → c 3 = 0 := fun h ↦ w3.resolve_left (by
    have := v2 (Ne.symm h); intro h'; apply this; linear_combination h')
  have z4 : s ≠ 0 → c 4 = 0 := fun h ↦ w4.resolve_left (s0 (Ne.symm h))
  have z5 : s ≠ 1 → c 5 = 0 := fun h ↦ w5.resolve_left (s1 (Ne.symm h))
  have z6 : s ≠ 2 → c 6 = 0 := fun h ↦ w6.resolve_left (by
    have := s2 (Ne.symm h); intro h'; apply this; linear_combination h')
  have key : c 1 = cvec v s (e 1) (e 2) 0 ∧ c 2 = cvec v s (e 1) (e 2) 1 ∧
      c 3 = cvec v s (e 1) (e 2) 2 ∧ c 4 = cvec v s (e 1) (e 2) 3 ∧
      c 5 = cvec v s (e 1) (e 2) 4 ∧ c 6 = cvec v s (e 1) (e 2) 5 := by
    fin_cases v <;> fin_cases s <;> simp [cvec] at z1 z2 z3 z4 z5 z6 ⊢ <;>
      simp only [z1, z2, z3, z4, z5, z6, zero_add, add_zero] at hs1 hs2 <;>
      exact ⟨by assumption, by assumption, by assumption, by assumption, by assumption,
        by assumption⟩
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := key
  rw [hb, linRule, linL56]
  congr 1
  simp only [Fin.sum_univ_eight, hc0, hc7, k1, k2, k3, k4, k5, k6]
  simp

end Shape

/-! ## Lemma 56.1 at the rule -/

section Rule

variable {R : MvPolynomial (Fin 8) K}

/-- The 2-jet at `a` is `λ_a·(X₇ − ε₀X₀ − ε₁X_{v+1} − ε₂X_{s+4})` (`ε = ∇e(a)`). -/
def LinAt (R : MvPolynomial (Fin 8) K) (E : ExitData R) (v s : Fin 3) (a : Fin 3 → K) : Prop :=
  lowJet R E a = linRule (E.lamAt a) (E.exitGrad a 0) (cvec v s (E.exitGrad a 1) (E.exitGrad a 2))

open Classical in
/-- The product of `eD` and of the `λ_v ≢ 0` (`v = 1, …, 6`). -/
def ExitData.gLam (E : ExitData R) : R3 :=
  E.eD * ∏ v ∈ (({1, 2, 3, 4, 5, 6} : Finset (Fin 8)).filter (fun v ↦ E.lam v ≠ 0)), E.lam v

open Classical in
theorem ExitData.gLam_ne (E : ExitData R) (hD : E.eD ≠ 0) : E.gLam ≠ 0 := by
  exact mul_ne_zero hD (Finset.prod_ne_zero_iff.mpr fun v hv ↦ (Finset.mem_filter.mp hv).2)

open Classical in
theorem ExitData.eval_gLam (E : ExitData R) {a : Fin 3 → K} (ha : eval a E.gLam ≠ 0) :
    eval a E.eD ≠ 0 ∧ ∀ v ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)), E.lam v ≠ 0 →
      eval a (E.lam v) ≠ 0 := by
  rw [ExitData.gLam, map_mul, map_prod] at ha
  exact ⟨left_ne_zero_of_mul ha, fun v hv hv0 ↦ Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha) v
    (Finset.mem_filter.mpr ⟨hv, hv0⟩)⟩

/-- **Lemma 56.1 at the rule, with a prescribed support.** -/
theorem linAt_of_lowLin [CharZero K] (hR : PolyMA R) (hα : TypeAlpha R) (hC : ¬ SubC R)
    (E : ExitData R) (hD : E.eD ≠ 0) (hL : LowLin R E) (v s : Fin 3)
    (hv : ∀ k : Fin 3, k ≠ v → E.lam (![1, 2, 3] k) ≠ 0)
    (hs : ∀ k : Fin 3, k ≠ s → E.lam (![4, 5, 6] k) ≠ 0) :
    Generic3 (LinAt R E v s) := by
  obtain ⟨g, hg, hgL⟩ := hL
  refine ⟨g * E.gLam, mul_ne_zero hg (E.gLam_ne hD), fun a ha ↦ ?_⟩
  rw [map_mul] at ha
  obtain ⟨ℓ, -, hℓ⟩ := hgL a (left_ne_zero_of_mul ha)
  obtain ⟨h1, hlo⟩ := E.eval_gLam (right_ne_zero_of_mul ha)
  obtain ⟨κ, hκ⟩ := (hess_eq_bRule hR hα E a h1).2
  have hb : lowJet R E a = bRule (E.lamAt a) (E.exitGrad a) κ := hκ
  have hl : E.lamAt a ≠ 0 := by
    intro h0
    rcases lam45_of_notSubC E hC with h4 | h5
    · have := congrFun h0 2
      simp only [ExitData.lamAt, Pi.zero_apply] at this
      exact mul_ne_zero h1 (hlo 4 (by decide) h4) this
    · have := congrFun h0 3
      simp only [ExitData.lamAt, Pi.zero_apply] at this
      exact mul_ne_zero h1 (hlo 5 (by decide) h5) this
  have h6 := lam6_lamAt E hα a h1
  rw [LinAt, hb]
  refine bRule_eq_linRule hl ⟨ℓ, hb ▸ hℓ⟩ v s (fun k hk ↦ ?_) (fun k hk ↦ ?_)
  · have e : Fin.castLE (by norm_num : 3 ≤ 6) k = k.castLE (by norm_num) := rfl
    rw [h6]
    simp only [ExitData.lamPt]
    refine mul_ne_zero h1 (hlo _ ?_ ?_)
    · fin_cases k <;> decide
    · have := hv k hk; fin_cases k <;> simpa using this
  · rw [h6]
    simp only [ExitData.lamPt]
    refine mul_ne_zero h1 (hlo _ ?_ ?_)
    · fin_cases k <;> decide
    · have := hs k hk; fin_cases k <;> simpa using this

end Rule

/-! ## Lemma 56.1 at the upper point (closedness) -/

section Up

variable {R : MvPolynomial (Fin 8) K}

/-- `eD²·∂ᵢe` as a polynomial: `eN·∂ᵢeD − eD·∂ᵢeN`. -/
def ExitData.epsP (E : ExitData R) (i : Fin 3) : R3 := E.eN * pderiv i E.eD - E.eD * pderiv i E.eN

theorem ExitData.exitGrad_eq (E : ExitData R) (a : Fin 3 → K) (ha : eval a E.eD ≠ 0) (i : Fin 3) :
    E.exitGrad a i = eval a (E.epsP i) / eval a E.eD ^ 2 := by
  simp only [ExitData.exitGrad, ExitData.exitAt, ExitData.epsP, map_sub, map_mul]
  field_simp
  ring

theorem linVal_cvec (v s : Fin 3) (e0 e1 e2 : K) (y : Fin 8 → K) :
    linVal e0 (cvec v s e1 e2) y = e0 * y 0 + e1 * y (![1, 2, 3] v) + e2 * y (![4, 5, 6] s) := by
  fin_cases v <;> fin_cases s <;> simp [linVal, cvec]

/-- The cleared difference of the two sides of `LinAt` at the direction `y`. -/
def ExitData.linF (R : MvPolynomial (Fin 8) K) (E : ExitData R) (v s : Fin 3) (y : Fin 8 → K) : R3 :=
  (hyND R ![X 0, X 1, X 1, X 1, X 2, X 2, X 2, -E.eN] ![1, 1, 1, 1, 1, 1, 1, E.eD] y).coeff 2 -
    (C (y 1 - y 3) * E.lam 1 + C (y 2 - y 3) * E.lam 2 + C (y 4 - y 6) * E.lam 4 +
      C (y 5 - y 6) * E.lam 5) *
    (E.eD ^ 2 * C (y 7) - (E.epsP 0 * C (y 0) + E.epsP 1 * C (y (![1, 2, 3] v)) +
      E.epsP 2 * C (y (![4, 5, 6] s))))

theorem ExitData.eval_linF (E : ExitData R) (v s : Fin 3) (b : Fin 3 → K) (hb : eval b E.eD ≠ 0)
    (y : Fin 8 → K) :
    eval b (E.linF R v s y) = eval b E.eD * (eval y (lowJet R E b) -
      eval y (linRule (E.lamAt b) (E.exitGrad b 0) (cvec v s (E.exitGrad b 1) (E.exitGrad b 2)))) := by
  have hd : ∀ w, eval b ((![1, 1, 1, 1, 1, 1, 1, E.eD] : Fin 8 → R3) w) ≠ 0 := fun w ↦ by
    fin_cases w <;> simp [hb]
  have hpt : (fun w ↦ eval b ((![X 0, X 1, X 1, X 1, X 2, X 2, X 2, -E.eN] : Fin 8 → R3) w) /
      eval b ((![1, 1, 1, 1, 1, 1, 1, E.eD] : Fin 8 → R3) w)) =
      loPt (b 0) (b 1) (b 2) (E.exitAt b) := by
    funext w; fin_cases w <;> simp [loPt, ExitData.exitAt, neg_div]
  rw [ExitData.linF, map_sub, eval_hyND_coeff R _ _ b y 2 hd, hpt]
  have hprod : (∏ w, eval b ((![1, 1, 1, 1, 1, 1, 1, E.eD] : Fin 8 → R3) w)) = eval b E.eD := by
    simp [Fin.prod_univ_eight]
  have hl := evalP_linRule (E.lamAt b) (E.exitGrad b 0) (cvec v s (E.exitGrad b 1) (E.exitGrad b 2)) y
  simp only [evalP] at hl
  rw [hprod, hl, linVal_cvec, E.exitGrad_eq b hb, E.exitGrad_eq b hb,
    E.exitGrad_eq b hb]
  simp only [lowJet, t48linV, ExitData.lamAt, map_mul, map_add, map_sub, map_pow, eval_C]
  field_simp
  simp only [Matrix.cons_val, Fin.isValue]
  ring

/-- **Lemma 56.1, the specialisation**: `LinAt` at the generic `a` gives `LinAt` at the upper point. -/
theorem linAt_up [CharZero K] (E : ExitData R) (hD : E.eD ≠ 0) {v s : Fin 3}
    (h : Generic3 (LinAt R E v s)) : Generic3 (fun a ↦ LinAt R E v s (E.upA a)) := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  obtain ⟨g, hg, hgL⟩ := h
  have hF : ∀ y, E.linF R v s y = 0 := fun y ↦
    eq_zero_of_generic (mul_ne_zero hg hD) fun a ha ↦ by
      rw [map_mul] at ha
      rw [E.eval_linF v s a (right_ne_zero_of_mul ha), hgL a (left_ne_zero_of_mul ha), sub_self,
        mul_zero]
  obtain ⟨g', hg', hgen⟩ := exists_generic_exit E hD E.eD (aeval_upPt_eD_ne_zero E hD)
  refine ⟨g', hg', fun a ha ↦ ?_⟩
  have h2 : eval (E.upA a) E.eD ≠ 0 := (hgen a ha).2
  refine MvPolynomial.funext fun y ↦ ?_
  have := E.eval_linF v s (E.upA a) h2 y
  rw [hF y, map_zero] at this
  exact sub_eq_zero.mp ((mul_eq_zero.mp this.symm).resolve_left h2)

end Up

end

end IntegrableSystems.CubeType.O2ConjS1
