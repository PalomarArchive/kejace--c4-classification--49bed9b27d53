module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1ZupBridge
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Pair

/-!
# S1.8: the first pair bridge at `Z_up = {1, …, 6}` (O2F-83h)

Ticket `docs/formalization/o2-conjS-S18-tickets.md` §2 (83h). Jet tower
`docs/conjectures/o2-jet-tower.md` Lemma 59.1, "the tops `e(a′) − K′/𝒜′` agree".

At `Z_up = {1, …, 6}` the upper 2-jet `K′` has no `X₇` (its `X₇`-coefficients are
`eD(a′)·λ(a′) = 0`). So its `upperAV2` vanishes, the leading pair carries no information, and the
next `ε`-coefficient of the pair tower is the `PolarCons` identity (`pairTower_next7`).

* `exitAt_eq_psiV`: with `IsPsi`, the exit at `a` is `ψ(a₁)`.
* `eval_exit_eq_zero_of_aeval`: an identity `F(a₁, a₂, e) = 0` in `K(a)` holds at every `a` with
  `eD(a) ≠ 0`.
* **`firstPairBridge`** (characteristic zero): `FirstPairBridge`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower O2Thm5Segre

noncomputable section

variable {K : Type*} [Field K]

local notation "R3" => MvPolynomial (Fin 3) K
local notation "Fr" => FractionRing (MvPolynomial (Fin 3) K)

/-! ## Vertex tables of a translate (local copies of the O2F-25 helpers) -/

private theorem aeval_line_hom (b : Fin 8 → K) (k : ℕ) (Q : MvPolynomial (Fin 8) K)
    (hQ : Q.IsHomogeneous k) :
    aeval (fun v ↦ Polynomial.C (b v) * Polynomial.X) Q =
      Polynomial.C (eval b Q) * Polynomial.X ^ k := by
  conv_lhs => rw [Q.as_sum]
  conv_rhs => rw [Q.as_sum]
  simp only [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdeg : (∑ i ∈ d.support, d i) = k := by
    have := hQ (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [aeval_monomial, eval_monomial, Polynomial.algebraMap_eq, map_mul, map_prod, map_pow,
    Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

private theorem coeff_linePoly_zero' (P : MvPolynomial (Fin 8) K) (b : Fin 8 → K) (k : ℕ) :
    (linePoly P 0 b).coeff k = eval b (homogeneousComponent k P) := by
  have e : linePoly P 0 b = aeval (fun v ↦ Polynomial.C (b v) * Polynomial.X) P := by
    simp [linePoly]
  rw [e]
  conv_lhs => rw [← sum_homogeneousComponent P]
  simp only [map_sum, Polynomial.finsetSum_coeff]
  have h : ∀ i, (aeval (fun v ↦ Polynomial.C (b v) * Polynomial.X) (homogeneousComponent i P)).coeff k
      = if i = k then eval b (homogeneousComponent i P) else 0 := fun i ↦ by
    rw [aeval_line_hom b i _ (homogeneousComponent_isHomogeneous i P),
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hik : i = k
    · simp [hik]
    · simp [hik, Ne.symm hik]
  simp only [h]
  rw [Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · have : homogeneousComponent k P = 0 := by
      refine homogeneousComponent_eq_zero k P ?_
      simpa using hk
    simp [this]

private theorem coeff_vTab_zero' (P : MvPolynomial (Fin 8) K) (S : Finset (Fin 8)) (k : ℕ) :
    (vTab P 0 S).coeff k = eval (boolVec S) (homogeneousComponent (k + 1) P) := by
  rw [vTab, Polynomial.coeff_divX, coeff_linePoly_zero']

private theorem vTab_factor' (P : MvPolynomial (Fin 8) K) {m : ℕ} (hm1 : 1 ≤ m)
    (hm : ∀ k < m, homogeneousComponent k P = 0) :
    ∃ q : Finset (Fin 8) → Polynomial K,
      (∀ S, vTab P 0 S = Polynomial.X ^ (m - 1) * q S) ∧
      ∀ S, (q S).eval 0 = tab (homogeneousComponent m P) S := by
  have hd : ∀ S, Polynomial.X ^ (m - 1) ∣ vTab P 0 S := fun S ↦ by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd'
    rw [coeff_vTab_zero', hm (d + 1) (by omega)]
    simp
  choose q hq using hd
  refine ⟨q, hq, fun S ↦ ?_⟩
  have h := congrArg (fun p ↦ p.coeff (m - 1)) (hq S)
  simp only [Polynomial.coeff_X_pow_mul'] at h
  rw [coeff_vTab_zero', show m - 1 + 1 = m by omega] at h
  rw [← Polynomial.coeff_zero_eq_eval_zero, tab, h]
  simp

/-- With `IsPsi`, the exit at `a` is `ψ(a₁)`. -/
theorem exitAt_eq_psiV {R : MvPolynomial (Fin 8) K} (E : ExitData R) {m : Fin 4 → K}
    (hm : E.IsPsi m) (a : Fin 3 → K) : E.exitAt a = psiV m (a 1) := by
  obtain ⟨-, c, hc, hD, hN⟩ := hm
  simp only [ExitData.exitAt, hD, hN, map_mul, map_add, eval_C, eval_X, psiV]
  by_cases h : m 0 + m 1 * a 1 = 0
  · simp [h]
  · field_simp

/-- **Specialisation of an identity at the exit**: `F(a₁, a₂, e) = 0` in `K(a)` gives
`F(a₁, a₂, e(a)) = 0` at every `a` with `eD(a) ≠ 0`. -/
theorem eval_exit_eq_zero_of_aeval [CharZero K] {R : MvPolynomial (Fin 8) K} (E : ExitData R) (hD : E.eD ≠ 0)
    {F : R3} (hF : aeval E.upPt F = 0) (a : Fin 3 → K) (ha : eval a E.eD ≠ 0) :
    eval ![a 1, a 2, E.exitAt a] F = 0 := by
  set v : Fin 3 → Polynomial R3 := ![Polynomial.C (X 1), Polynomial.C (X 2), Polynomial.X] with hv
  set P : Polynomial R3 := aeval v F with hP
  set n := P.natDegree
  have hinj := IsFractionRing.injective R3 Fr
  have hD' : algebraMap R3 Fr E.eD ≠ 0 := fun h ↦ hD (hinj (by rw [h, map_zero]))
  have hc := eval_mul_pow_eq_clearHom (algebraMap R3 Fr) (-E.eN) E.eD hD' (le_refl n)
  have hev : P.eval₂ (algebraMap R3 Fr) (algebraMap R3 Fr (-E.eN) / algebraMap R3 Fr E.eD) =
      aeval E.upPt F := by
    rw [hP, eval₂_aeval]
    refine congrArg (fun f : Fin 3 → Fr ↦ (aeval f) F) (funext fun j ↦ ?_)
    fin_cases j <;> simp [hv, ExitData.upPt, ExitData.exit, neg_div]
  rw [hev, hF, zero_mul] at hc
  have h0 : clearHom (-E.eN) E.eD n P = 0 := hinj (by rw [← hc, map_zero])
  have hc' := eval_mul_pow_eq_clearHom (eval a : R3 →+* K) (-E.eN) E.eD ha (le_refl n)
  have hev' : P.eval₂ (eval a : R3 →+* K) ((eval a : R3 →+* K) (-E.eN) / (eval a : R3 →+* K) E.eD) =
      eval ![a 1, a 2, E.exitAt a] F := by
    rw [hP, eval₂_aeval_eval]
    refine congrArg (fun f : Fin 3 → K ↦ (eval f) F) (funext fun j ↦ ?_)
    fin_cases j
    · simp [hv]
    · simp [hv]
    · simp [hv, ExitData.exitAt, neg_div]
  rw [hev', h0, map_zero] at hc'
  exact (mul_eq_zero.mp hc').resolve_right (pow_ne_zero _ ha)

/-- `bRule` with `λ = 0` does not see `X₇`. -/
private theorem tab_bRule_zero_insert (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) (S : Finset (Fin 8))
    (_hS : (7 : Fin 8) ∉ S) : tab (bRule 0 e κ) (insert 7 S) = tab (bRule 0 e κ) S := by
  simp only [tab, bRule, Pi.zero_apply, map_zero, zero_mul, add_zero, mul_zero, sub_zero,
    map_add, map_mul, map_sub, eval_X, eval_C, boolVec, Finset.mem_insert]
  have h : ∀ j : Fin 8, j ≠ 7 → (j = 7 ∨ j ∈ S ↔ j ∈ S) := fun j hj ↦ by simp [hj]
  simp only [h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide),
    h 6 (by decide)]

/-- **O2F-83h. The first pair bridge** (characteristic zero). -/
theorem firstPairBridge [CharZero K] : FirstPairBridge (K := K) := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  intro R E m hS
  have hα : TypeAlpha R := hS.ord.1
  obtain ⟨-, c, hc, hD, hN⟩ := hS.psi
  have hm0 : ∀ i : Fin 3, (C (m 0) + C (m 1) * X i : MvPolynomial (Fin 3) K) ≠ 0 := by
    intro i h
    rcases hS.psi.1 with h0 | h1
    · have := congrArg (eval (fun _ ↦ (0 : K))) h
      simp at this; exact h0 this
    · have := congrArg (eval (fun _ ↦ (1 - m 0) / m 1)) h
      simp only [map_add, map_mul, eval_C, eval_X, map_zero] at this
      rw [mul_div_cancel₀ _ h1] at this
      simp at this
  refine ⟨(C (m 0) + C (m 1) * X 1) * (C (m 0) + C (m 1) * X 2), mul_ne_zero (hm0 1) (hm0 2),
    fun a ha ↦ ?_⟩
  simp only [map_mul, map_add, eval_C, eval_X, mul_ne_zero_iff] at ha
  obtain ⟨ha1, ha2⟩ := ha
  have hDa : eval a E.eD ≠ 0 := by
    rw [hD]; simp only [map_mul, map_add, eval_C, eval_X]; exact mul_ne_zero hc ha1
  set a' : Fin 3 → K := upPt3 m a with ha'
  have hDa' : eval a' E.eD ≠ 0 := by
    rw [hD]; simp only [map_mul, map_add, eval_C, eval_X, ha', upPt3]
    exact mul_ne_zero hc (by simpa using ha2)
  have hea : E.exitAt a = psiV m (a 1) := exitAt_eq_psiV E hS.psi a
  have hea' : E.exitAt a' = psiV m (a 2) := by
    rw [exitAt_eq_psiV E hS.psi]; rfl
  -- the pair tower
  have hT : PairTower (trAt (loPt (a 0) (a 1) (a 2) (psiV m (a 1))) R)
      (trAt (loPt (a 1) (a 2) (psiV m (a 1)) (psiV m (a 2))) R) := by
    have e0 : eval (fun v ↦ (![a 0, a 1, a 2, psiV m (a 1), psiV m (a 2)] : Fin 5 → K)
        (O2Thm12Pair.lvLo v)) R = 0 := by
      rw [← loPt_eq]; exact eval_loPt_of_typeAlpha hα _ _ _ _
    have e1 : eval (fun v ↦ (![a 0, a 1, a 2, psiV m (a 1), psiV m (a 2)] : Fin 5 → K)
        (O2Thm12Pair.lvUp v)) R = 0 := by
      rw [← loPt_eq_up]; exact eval_loPt_of_typeAlpha hα _ _ _ _
    have h := pairTower_of_frame hS.ma hS.ga _ e0 e1
    rwa [← loPt_eq, ← loPt_eq_up] at h
  -- vanishing low components
  have hlo := homogeneousComponent_lt_two_jet hS.ma hα E hS.psi a ha1
  have hup : ∀ k < 2, homogeneousComponent k
      (trAt (loPt (a 1) (a 2) (psiV m (a 1)) (psiV m (a 2))) R) = 0 :=
    homogeneousComponent_lt_two_jet hS.ma hα E hS.psi a' (by simpa [ha', upPt3] using ha2)
  -- the factorisations of the two vertex tables
  obtain ⟨ql, hql, hql0⟩ := vTab_factor' _ (by norm_num : 1 ≤ 2) hlo
  obtain ⟨qu, hqu, hqu0⟩ := vTab_factor' _ (by norm_num : 1 ≤ 2) hup
  have hqu1 : ∀ S, (qu S).coeff 1 =
      tab (homogeneousComponent 3 (trAt (loPt (a 1) (a 2) (psiV m (a 1)) (psiV m (a 2))) R)) S := by
    intro S
    have h := congrArg (fun p ↦ p.coeff 2) (hqu S)
    simp only [Polynomial.coeff_X_pow_mul', show (1 : ℕ) ≤ 2 by norm_num, ite_true] at h
    rw [coeff_vTab_zero'] at h
    exact h.symm
  -- the upper 2-jet does not see bit 7
  obtain ⟨-, κ', hκ'⟩ := hess_eq_bRule hS.ma hα E a' hDa'
  have hlam0 : (fun i ↦ E.lamPt a' (![1, 2, 4, 5] i)) = 0 := by
    funext i
    have hv : (![1, 2, 4, 5] : Fin 4 → Fin 8) i ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)) := by
      fin_cases i <;> decide
    have h0 := eval_exit_eq_zero_of_aeval E hS.eD (hS.zup _ hv) a hDa
    simp only [ExitData.lamPt, Pi.zero_apply]
    rw [show a' = ![a 1, a 2, E.exitAt a] by
      rw [hea, ha']; funext j; fin_cases j <;> rfl, h0, mul_zero]
  rw [hlam0, hea'] at hκ'
  have hjet2 : homogeneousComponent 2 (trAt (loPt (a 1) (a 2) (psiV m (a 1)) (psiV m (a 2))) R) =
      bRule 0 (E.exitGrad a') κ' := hκ'
  have h7 : ∀ S, (7 : Fin 8) ∉ S → (qu (insert 7 S)).coeff 0 = (qu S).coeff 0 := by
    intro S hS7
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero, hqu0, hqu0]
    show tab _ _ = tab _ _
    rw [hjet2]
    exact tab_bRule_zero_insert _ _ S hS7
  intro j
  have key := pairTower_next7 (i := 0) (j := j) (by
    have h := hT j
    rw [show vTab (trAt (loPt (a 0) (a 1) (a 2) (psiV m (a 1))) R) 0 =
        fun S ↦ Polynomial.X ^ (2 - 1) * ql S from funext hql,
      show vTab (trAt (loPt (a 1) (a 2) (psiV m (a 1)) (psiV m (a 2))) R) 0 =
        fun S ↦ Polynomial.X ^ (2 - 1) * qu S from funext hqu] at h
    exact h) h7
  have eL : (fun S ↦ (ql S).coeff 0) = tab (jet R a (psiV m (a 1)) 2) := by
    funext S; rw [Polynomial.coeff_zero_eq_eval_zero, hql0]; rfl
  have eU0 : (fun S ↦ (qu S).coeff 0) = tab (jet R a' (psiV m (a 2)) 2) := by
    funext S; rw [Polynomial.coeff_zero_eq_eval_zero, hqu0]; rfl
  have eU1 : (fun S ↦ (qu S).coeff 1) = tab (jet R a' (psiV m (a 2)) 3) := by
    funext S; rw [hqu1]; rfl
  rw [eL, eU0, eU1] at key
  exact key

end

end IntegrableSystems.CubeType.O2ConjS1
