module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1FirstBridge

/-!
# S1.8: the first pair bridge for every pair of upper faces (lane L32)

`FirstPairBridge` (O2F-83h, `firstPairBridge`) gives the cleared first pair for the pairs `(0, j)` of
upper faces. The rule-level steps "case (L) ⇒ `K′ = 0`" (Propositions 86.5, 86.8, 87.2 Step 1 of
`docs/conjectures/o2-jet-tower.md`) compare two *regular* upper cubes, and the upper cube `0` need not
be regular. A GA rule has all its cross polynomials `C_{ij}` zero (not only `C_{0j}`:
`A₀·C_{ij} = A_i·C_{0j} − A_j·C_{0i}` and `A₀ ≢ 0`), so the frame argument of O2F-09 gives the pair
tower for every `(i, j)`, and `pairTower_next7` gives the cleared first pair for every `(i, j)`.

* `crossPoly_eq_zero_of_genericAgree`: GA ⇒ `C_{ij} = 0` for all `i, j`.
* `PairTowerAll`, `pairTower_of_frame_all`: the pair tower of a level frame, all pairs.
* `PolarConsAll`: `PolarCons` for every pair `(i, j)`.
* **`firstPairBridgeAll`** (characteristic zero): `FirstPairBridgeAll`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower O2Thm5Segre
open O2Thm12Pair

noncomputable section

variable {K : Type*} [Field K]

/-! ## GA gives every cross polynomial -/

/-- **GA gives `C_{ij} = 0` for every pair of upper faces.** -/
private theorem crossPoly_eq_zero_of_genericAgree [Infinite K] {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q)
    (h : GenericAgree Q) (i j : Fin 4) : crossPoly Q i j = 0 := by
  obtain ⟨hreg, h1, h2, h3⟩ := (genericAgree_iff hQ).mp h
  have h0 : ∀ k, crossPoly Q 0 k = 0 := by
    intro k; fin_cases k
    · simp [crossPoly]
    · exact h1
    · exact h2
    · exact h3
  have hA : upperA Q 0 ≠ 0 := by
    intro hA; apply hreg
    rw [regPoly, Finset.prod_eq_zero (Finset.mem_univ 0) hA, mul_zero]
  have key : upperA Q 0 * crossPoly Q i j =
      upperA Q i * crossPoly Q 0 j - upperA Q j * crossPoly Q 0 i := by
    simp only [crossPoly]; ring
  rw [h0, h0, mul_zero, mul_zero, sub_zero] at key
  exact (mul_eq_zero.mp key).resolve_left hA

/-! ## The pair tower for every pair -/

/-- The dilation tower of a pair at `0`, for every pair `(i, j)` of upper faces. -/
def PairTowerAll (Plo Pup : MvPolynomial (Fin 8) K) : Prop :=
  ∀ i j : Fin 4, crossPolyV2 (vTab Plo 0) (vTab Pup 0) i j = 0

private theorem crossG2_frame_all [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hG : GenericAgree (evalP P)) (α β : Fin 5 → K) (z : Fin 11 → K) (i j : Fin 4) :
    crossG2 (homog (A := K) (evalP (pLo P α β))) (homog (A := K) (evalP (pUp P α β))) z 1 i j
      = 0 := by
  simp only [pLo, pUp]
  rw [crossG2_level (pairAffine_homog _) (pairAffine_homog _) (pairHomog_homog _)
    (levelRel_frame hP lvLo α β) (levelRel_frame hP lvUp α β), crossG2_self]
  have he : gE (0 : Fin 5 → K) 1 z 1 = 1 := by funext k; simp [gE]
  rw [he, ← eval_crossPoly_eq_crossG,
    crossPoly_eq_zero_of_genericAgree (multiAffine_evalP hP) hG, map_zero, mul_zero]

private theorem pairTower_frame_all [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hG : GenericAgree (evalP R)) (α β : Fin 5 → K) (c c' : K)
    (hlo : eval (fun v ↦ β (lvLo v)) R = 0) (hup : eval (fun v ↦ β (lvUp v)) R = 0) :
    PairTowerAll (C c * cubePull R (frame lvLo α β)) (C c' * cubePull R (frame lvUp α β)) := by
  intro i j
  refine eq_zero_of_forall_ne_map_eval fun ε hε ↦ ?_
  rw [map_crossPolyV2]
  have htab : ∀ (lv : Fin 8 → Fin 5) (u : K), eval (fun v ↦ β (lv v)) R = 0 →
      (Polynomial.evalRingHom ε) ∘ vTab (C u * cubePull R (frame lv α β)) 0 =
        fun S ↦ (fun x ↦ (ε⁻¹ * u) *
          evalP (cubePull R (frame lv (fun k ↦ ε * α k) β)) x) (boolVec S) := by
    intro lv u h0
    funext S
    have h0' : eval (fun _ ↦ (0 : K)) (C u * cubePull R (frame lv α β)) = 0 := by
      rw [map_mul, eval_cubePull_frame hR]; simp [h0]
    simp only [Function.comp_apply, Polynomial.coe_evalRingHom, eval_vTab h0' S hε, evalP,
      map_mul, eval_C, eval_cubePull_frame hR]
    rw [mul_assoc]
    congr 3
    exact congrArg _ (funext fun v ↦ by ring)
  rw [htab lvLo c hlo, htab lvUp c' hup]
  refine MvPolynomial.funext fun z ↦ ?_
  rw [map_zero]
  refine (eval_crossPolyV2
    (fun x ↦ (ε⁻¹ * c) * evalP (cubePull R (frame lvLo (fun k ↦ ε * α k) β)) x)
    (fun x ↦ (ε⁻¹ * c') * evalP (cubePull R (frame lvUp (fun k ↦ ε * α k) β)) x) z i j).trans ?_
  have hsm : ∀ (lv : Fin 8 → Fin 5) (u : K),
      homog (A := K) (fun x ↦ u * evalP (cubePull R (frame lv (fun k ↦ ε * α k) β)) x) =
        fun n d ↦ u * homog (A := K) (evalP (cubePull R (frame lv (fun k ↦ ε * α k) β))) n d := by
    intro lv u; funext n d; exact homog_smul _ _ n d
  rw [hsm, hsm, crossG2_coeff_smul _ _ (pairHomog_homog _)]
  have h := crossG2_frame_all hR hG (fun k ↦ ε * α k) β z i j
  simp only [pLo, pUp] at h
  rw [h, mul_zero]

/-- **Every level translation of a GA rule gives a pair whose tower vanishes for all `(i, j)`.** -/
theorem pairTower_of_frame_all [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hG : GenericAgree (evalP R)) (β : Fin 5 → K)
    (hlo : eval (fun v ↦ β (lvLo v)) R = 0) (hup : eval (fun v ↦ β (lvUp v)) R = 0) :
    PairTowerAll (trAt (fun v ↦ β (lvLo v)) R) (trAt (fun v ↦ β (lvUp v)) R) := by
  have h := pairTower_frame_all hR hG (fun _ ↦ 1) β 1 1 hlo hup
  simp only [C_1, one_mul] at h
  exact h

/-! ## Vertex tables of a translate (local copies of the O2F-25 helpers) -/

private theorem aeval_line_homA (b : Fin 8 → K) (k : ℕ) (Q : MvPolynomial (Fin 8) K)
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

private theorem coeff_linePoly_zeroA (P : MvPolynomial (Fin 8) K) (b : Fin 8 → K) (k : ℕ) :
    (linePoly P 0 b).coeff k = eval b (homogeneousComponent k P) := by
  have e : linePoly P 0 b = aeval (fun v ↦ Polynomial.C (b v) * Polynomial.X) P := by
    simp [linePoly]
  rw [e]
  conv_lhs => rw [← sum_homogeneousComponent P]
  simp only [map_sum, Polynomial.finsetSum_coeff]
  have h : ∀ i, (aeval (fun v ↦ Polynomial.C (b v) * Polynomial.X) (homogeneousComponent i P)).coeff k
      = if i = k then eval b (homogeneousComponent i P) else 0 := fun i ↦ by
    rw [aeval_line_homA b i _ (homogeneousComponent_isHomogeneous i P),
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

private theorem coeff_vTab_zeroA (P : MvPolynomial (Fin 8) K) (S : Finset (Fin 8)) (k : ℕ) :
    (vTab P 0 S).coeff k = eval (boolVec S) (homogeneousComponent (k + 1) P) := by
  rw [vTab, Polynomial.coeff_divX, coeff_linePoly_zeroA]

theorem vTab_factorR2 (P : MvPolynomial (Fin 8) K) {m : ℕ} (hm1 : 1 ≤ m)
    (hm : ∀ k < m, homogeneousComponent k P = 0) :
    ∃ q : Finset (Fin 8) → Polynomial K,
      (∀ S, vTab P 0 S = Polynomial.X ^ (m - 1) * q S) ∧
      ∀ S, (q S).eval 0 = tab (homogeneousComponent m P) S := by
  have hd : ∀ S, Polynomial.X ^ (m - 1) ∣ vTab P 0 S := fun S ↦ by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd'
    rw [coeff_vTab_zeroA, hm (d + 1) (by omega)]
    simp
  choose q hq using hd
  refine ⟨q, hq, fun S ↦ ?_⟩
  have h := congrArg (fun p ↦ p.coeff (m - 1)) (hq S)
  simp only [Polynomial.coeff_X_pow_mul'] at h
  rw [coeff_vTab_zeroA, show m - 1 + 1 = m by omega] at h
  rw [← Polynomial.coeff_zero_eq_eval_zero, tab, h]
  simp

private theorem tab_bRule_zero_insertA (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) (S : Finset (Fin 8))
    (_hS : (7 : Fin 8) ∉ S) : tab (bRule 0 e κ) (insert 7 S) = tab (bRule 0 e κ) S := by
  simp only [tab, bRule, Pi.zero_apply, map_zero, zero_mul, add_zero, mul_zero, sub_zero,
    map_add, map_mul, map_sub, eval_X, eval_C, boolVec, Finset.mem_insert]
  have h : ∀ j : Fin 8, j ≠ 7 → (j = 7 ∨ j ∈ S ↔ j ∈ S) := fun j hj ↦ by simp [hj]
  simp only [h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide),
    h 6 (by decide)]

/-! ## The bridge -/

/-- `PolarCons` for every pair `(i, j)` of upper faces. -/
def PolarConsAll (Plo U0 U1 : MvPolynomial (Fin 8) K) : Prop :=
  ∀ i j, upperBV2 (tab Plo) (tab U0) i * upperAV2 (tab Plo) (tab U1) j -
    upperBV2 (tab Plo) (tab U0) j * upperAV2 (tab Plo) (tab U1) i = 0

/-- **The first pair bridge, all pairs**: GA gives the cleared first pair for every pair `(i, j)`
at generic `a`. -/
def FirstPairBridgeAll : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R) (m : Fin 4 → K),
  S18Setting R E m → Generic3 (fun a ↦
    PolarConsAll (jet R a (psiV m (a 1)) 2) (jet R (upPt3 m a) (psiV m (a 2)) 2)
      (jet R (upPt3 m a) (psiV m (a 2)) 3))

/-- **The first pair bridge for every pair of upper faces** (characteristic zero). -/
theorem firstPairBridgeAll [CharZero K] : FirstPairBridgeAll (K := K) := by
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
  have hT : PairTowerAll (trAt (loPt (a 0) (a 1) (a 2) (psiV m (a 1))) R)
      (trAt (loPt (a 1) (a 2) (psiV m (a 1)) (psiV m (a 2))) R) := by
    have e0 : eval (fun v ↦ (![a 0, a 1, a 2, psiV m (a 1), psiV m (a 2)] : Fin 5 → K)
        (O2Thm12Pair.lvLo v)) R = 0 := by
      rw [← loPt_eq]; exact eval_loPt_of_typeAlpha hα _ _ _ _
    have e1 : eval (fun v ↦ (![a 0, a 1, a 2, psiV m (a 1), psiV m (a 2)] : Fin 5 → K)
        (O2Thm12Pair.lvUp v)) R = 0 := by
      rw [← loPt_eq_up]; exact eval_loPt_of_typeAlpha hα _ _ _ _
    have h := pairTower_of_frame_all hS.ma hS.ga _ e0 e1
    rwa [← loPt_eq, ← loPt_eq_up] at h
  have hlo := homogeneousComponent_lt_two_jet hS.ma hα E hS.psi a ha1
  have hup : ∀ k < 2, homogeneousComponent k
      (trAt (loPt (a 1) (a 2) (psiV m (a 1)) (psiV m (a 2))) R) = 0 :=
    homogeneousComponent_lt_two_jet hS.ma hα E hS.psi a' (by simpa [ha', upPt3] using ha2)
  obtain ⟨ql, hql, hql0⟩ := vTab_factorR2 _ (by norm_num : 1 ≤ 2) hlo
  obtain ⟨qu, hqu, hqu0⟩ := vTab_factorR2 _ (by norm_num : 1 ≤ 2) hup
  have hqu1 : ∀ S, (qu S).coeff 1 =
      tab (homogeneousComponent 3 (trAt (loPt (a 1) (a 2) (psiV m (a 1)) (psiV m (a 2))) R)) S := by
    intro S
    have h := congrArg (fun p ↦ p.coeff 2) (hqu S)
    simp only [Polynomial.coeff_X_pow_mul', show (1 : ℕ) ≤ 2 by norm_num, ite_true] at h
    rw [coeff_vTab_zeroA] at h
    exact h.symm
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
    exact tab_bRule_zero_insertA _ _ S hS7
  intro i j
  have key := pairTower_next7 (i := i) (j := j) (by
    have h := hT i j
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
