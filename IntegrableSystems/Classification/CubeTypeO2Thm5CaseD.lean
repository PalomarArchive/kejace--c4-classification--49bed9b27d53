module

public import IntegrableSystems.Classification.CubeTypeO2Thm5Ident
public import IntegrableSystems.Classification.CubeTypeO2Thm5LowM1P1M1S3
public import IntegrableSystems.Classification.CubeTypeO2Thm5Rigidity

/-!
# Theorem 5 (d): the sign character `(−1, 1, −1)`

Notes `docs/conjectures/o2-thm5-lean.md` §5; jet tower `docs/conjectures/o2-jet-tower.md` §6 (d).

**`thm5CaseD`** (`K` algebraically closed of characteristic `0`): every GA rule in the form (N)
with first jet `L_{−1,1,−1}` is in `IrrClass`.

Proof. Normalise by `M_s` (`s = −P_{02}/2`, a declared step with the zero datum as witness) so
that the coefficient of `X₀X₂` (the `E·L` direction) vanishes. The generated point-jet chains
`CubeTypeO2Thm5LowM1P1M1S{1,2,3}` then give, with `a = P_{07}`, `b = P_{05}`, `w = P_{012}`:
`P₂ = a·Miwa + b·R` (`R = Q_e(1) − Miwa`), `P₃ = −w·e₃(c_v X_v)` (order 1 and 2), and
`(a − b)b = 0`, `(a − b)w = 0`, `bw = 0` (orders 2 and 3). So the parts of degree `≤ 3` are those
of `L + a·Miwa` (`b = w = 0`), of `L + b·Q_e(1)` (`a = b`, `w = 0`) or of `oddP σ = M_{−σ}(B_{2σ})`
(`a = b = 0`, `σ² = −w`). Each candidate is GA and in `IrrClass` (`CubeTypeO2Thm5Ident`), and
rigidity (`O2Thm5Rigidity.eq_of_agree_m1p1m1`, zero kernels in degrees 4..8) gives equality.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm5CaseD

open Function Finset MvPolynomial JetCert TropicalCross
open O2MainConditional O2Thm5Segre O2Thm5Cases O2Thm5Family O2Thm5Normal O2Thm5Ident
  O2Thm5Statement O2Thm5KernelBridge
open CubicFamilies (sparseEquation)

/-! ## The low tables in closed form -/

def lit2 : List (List (Fin 8) × FPoly) := [([0, 1], []), ([0, 2], []), ([0, 3], []), ([0, 4], []), ([0, 5], [(1, [(33, 1)])]), ([0, 6], []), ([0, 7], [(1, [(129, 1)])]), ([1, 2], []), ([1, 3], [(-1, [(33, 1)])]), ([1, 4], []), ([1, 5], []), ([1, 6], [(-1, [(129, 1)])]), ([1, 7], []), ([2, 3], []), ([2, 4], []), ([2, 5], [(1, [(129, 1)])]), ([2, 6], []), ([2, 7], [(1, [(33, 1)])]), ([3, 4], [(-1, [(129, 1)])]), ([3, 5], []), ([3, 6], []), ([3, 7], []), ([4, 5], []), ([4, 6], [(-1, [(33, 1)])]), ([4, 7], []), ([5, 6], []), ([5, 7], []), ([6, 7], [])]

theorem lit2_eq : ks2.map (fun l ↦ (l, subst O2Thm5Low.M1P1M1S1.tblOut l)) = lit2 := by
  decide +kernel

/-- The cubic entries `−e₃`-pattern: `−(∏_{v ∈ l} c_v) · w`. -/
def entry3 (l : List (Fin 8)) : FPoly := [(-((l.map cZd).prod), [(7, 1)])]

theorem low3_eq : ∀ l ∈ ks3,
    subst (O2Thm5Low.M1P1M1S1.tblOut ++ O2Thm5Low.M1P1M1S2.tblOut) l = entry3 l := by
  decide +kernel

noncomputable section

variable {K : Type*} [Field K]

theorem cZd_eq_segre (v : Fin 8) : (cZd v : K) = segreVec (-1) 1 (-1) v := by
  fin_cases v <;> simp [cZd, segreVec]

theorem eval_lit2 (c : ℕ → K) (x : Fin 8 → K) :
    sparseEquation (famK lit2 c) x =
      c 33 * (x 0 * x 5 + x 2 * x 7 - x 1 * x 3 - x 4 * x 6) +
        c 129 * (x 0 * x 7 - x 1 * x 6 + x 2 * x 5 - x 3 * x 4) := by
  simp [lit2, sparseEquation, famK, FPoly.eval, FMono.eval, Finset.prod_insert, Finset.prod_pair]
  ring

/-! ## The truncated evaluation of a normalised rule -/

theorem truncEval_low {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (h0 : MvPolynomial.eval (fun _ ↦ (0 : K)) P = 0) (hgrad : ∀ v, grad P 0 v = (cZd v : K))
    (h1 : ∀ p ∈ O2Thm5Low.M1P1M1S1.tblOut, FPoly.eval p.2 (cfOf P) = cfOf P p.1)
    (h12 : ∀ p ∈ O2Thm5Low.M1P1M1S1.tblOut ++ O2Thm5Low.M1P1M1S2.tblOut,
      FPoly.eval p.2 (cfOf P) = cfOf P p.1) (x : Fin 8 → K) :
    truncEval 3 P x = ∑ v, (cZd v : K) * x v + sparseEquation (famK lit2 (cfOf P)) x +
      ∑ T ∈ univ.filter (fun T : Finset (Fin 8) ↦ T.card = 3),
        (-(∏ v ∈ T, (cZd v : K)) * cfOf P 7) * ∏ v ∈ T, x v := by
  rw [truncEval_three]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have e0 : ∑ T ∈ univ.filter (fun T : Finset (Fin 8) ↦ T.card = 0), cf P T * ∏ v ∈ T, x v = 0 := by
    rw [show univ.filter (fun T : Finset (Fin 8) ↦ T.card = 0) = {∅} by ext; simp]
    rw [Finset.sum_singleton, ← eval_zero_eq_cf hP, h0, zero_mul]
  have e1 : ∑ T ∈ univ.filter (fun T : Finset (Fin 8) ↦ T.card = 1), cf P T * ∏ v ∈ T, x v =
      ∑ v, (cZd v : K) * x v := by
    rw [sum_card_one]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [cf, ← grad_zero_eq_coeff, hgrad]; simp
  have e2 := sum_block ksOk2 _ h1 x
  rw [lit2_eq] at e2
  have e3 : ∑ T ∈ univ.filter (fun T : Finset (Fin 8) ↦ T.card = 3), cf P T * ∏ v ∈ T, x v =
      ∑ T ∈ univ.filter (fun T : Finset (Fin 8) ↦ T.card = 3),
        (-(∏ v ∈ T, (cZd v : K)) * cfOf P 7) * ∏ v ∈ T, x v := by
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ((ksOk3.2.1 T).mpr (Finset.mem_filter.mp hT).2)
    obtain ⟨hnd, -, hdec⟩ := ksOk3.2.2 l hl
    congr 1
    have := eval_subst h12 l
    rw [low3_eq l hl, entry3] at this
    have hp : (((l.map cZd).prod : ℤ) : K) = ∏ v ∈ l.toFinset, (cZd v : K) := by
      rw [List.prod_toFinset _ hnd, Int.cast_list_prod, List.map_map]
      rfl
    rw [show cf P l.toFinset = cfOf P (code l) by rw [cfOf, hdec], ← this]
    simp only [FPoly.eval, FMono.eval, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, List.sum_cons, List.sum_nil, pow_one, mul_one, add_zero, Int.cast_neg, hp]
  rw [e0, e1, ← e2, e3]
  ring

/-! ## The candidates in degree `≤ 2` -/

theorem totalDegree_quadCand (a b : K) :
    (linP cZd + C a * miwaP + C b * rP : MvPolynomial (Fin 8) K).totalDegree ≤ 3 := by
  have hX : ∀ i, (X i : MvPolynomial (Fin 8) K).totalDegree ≤ 2 := fun i ↦ by
    rw [totalDegree_X]; norm_num
  have hXX : ∀ i j, (X i * X j : MvPolynomial (Fin 8) K).totalDegree ≤ 2 := fun i j ↦
    (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])
  have hCm : ∀ (c : K) (p : MvPolynomial (Fin 8) K), p.totalDegree ≤ 2 →
      (C c * p).totalDegree ≤ 2 := fun c p hp ↦
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hp)
  have hadd : ∀ p q : MvPolynomial (Fin 8) K, p.totalDegree ≤ 2 → q.totalDegree ≤ 2 →
      (p + q).totalDegree ≤ 2 := fun p q hp hq ↦ (totalDegree_add _ _).trans (max_le hp hq)
  have hsub : ∀ p q : MvPolynomial (Fin 8) K, p.totalDegree ≤ 2 → q.totalDegree ≤ 2 →
      (p - q).totalDegree ≤ 2 := fun p q hp hq ↦ (totalDegree_sub _ _).trans (max_le hp hq)
  refine le_trans ?_ (by norm_num : 2 ≤ 3)
  rw [linP_cZd]
  refine hadd _ _ (hadd _ _ ?_ (hCm _ _ ?_)) (hCm _ _ ?_)
  · exact hadd _ _ (hsub _ _ (hadd _ _ (hsub _ _ (hsub _ _ (hadd _ _ (hsub _ _ (hX _) (hX _))
      (hX _)) (hX _)) (hX _)) (hX _)) (hX _)) (hX _)
  · exact hsub _ _ (hadd _ _ (hsub _ _ (hXX _ _) (hXX _ _)) (hXX _ _)) (hXX _ _)
  · exact hsub _ _ (hsub _ _ (hadd _ _ (hXX _ _) (hXX _ _)) (hXX _ _)) (hXX _ _)

theorem eval_quadCand (a b : K) (x : Fin 8 → K) :
    MvPolynomial.eval x (linP cZd + C a * miwaP + C b * rP) = ∑ v, (cZd v : K) * x v +
      (b * (x 0 * x 5 + x 2 * x 7 - x 1 * x 3 - x 4 * x 6) +
        a * (x 0 * x 7 - x 1 * x 6 + x 2 * x 5 - x 3 * x 4)) := by
  simp [eval_linP, miwaP, rP]
  ring

theorem polyMA_of_irrClass_aux {R : MvPolynomial (Fin 8) K} {k : U0Kind} (h : U0Family k R) :
    PolyMA R := h.polyMA

theorem truncEval_oddP (σ : K) (x : Fin 8 → K) :
    truncEval 3 (oddP cZd σ) x = ∑ v, (cZd v : K) * x v +
      ∑ T ∈ univ.filter (fun T : Finset (Fin 8) ↦ T.card = 3),
        (σ ^ 2 * ∏ v ∈ T, (cZd v : K)) * ∏ v ∈ T, x v := by
  rw [truncEval_three]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have ez : ∀ k, ¬ Odd k → ∑ T ∈ univ.filter (fun T : Finset (Fin 8) ↦ T.card = k),
      cf (oddP cZd σ) T * ∏ v ∈ T, x v = 0 := fun k hk ↦ Finset.sum_eq_zero fun T hT ↦ by
    rw [cf_oddP, oddCoef, if_neg (by rw [(Finset.mem_filter.mp hT).2]; exact hk), zero_mul]
  rw [ez 0 (by decide), ez 2 (by decide), sum_card_one]
  have e3 : ∑ T ∈ univ.filter (fun T : Finset (Fin 8) ↦ T.card = 3),
      cf (oddP cZd σ) T * ∏ v ∈ T, x v = ∑ T ∈ univ.filter (fun T : Finset (Fin 8) ↦ T.card = 3),
        (σ ^ 2 * ∏ v ∈ T, (cZd v : K)) * ∏ v ∈ T, x v := by
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [cf_oddP, oddCoef, (Finset.mem_filter.mp hT).2, if_pos (by decide)]
  rw [e3]
  simp [cf_oddP, oddCoef]

/-! ## Theorem 5 (d) -/

/-- The binomial `X₀X₂X₅X₇ − X₁X₃X₄X₆` has the sign pattern of `L_{−1,1,−1}`. -/
theorem signOf_cZd : SignOf cZd 7 := by decide

/-- **Theorem 5 (d)** (`K` algebraically closed of characteristic `0`): every GA rule in the
form (N) with first jet `L_{−1,1,−1}` is in `IrrClass`. -/
theorem thm5CaseD [IsAlgClosed K] [CharZero K] : Thm5CaseD (K := K) := by
  have : Infinite K := IsAlgClosed.instInfinite
  rintro P p q r hN ⟨rfl, rfl, rfl⟩
  obtain ⟨hP, hG, h0, hgrad, -, -, -⟩ := hN
  -- normalise the `E·L` direction away
  set s : K := -cf P {0, 2} / 2
  obtain ⟨hN', he⟩ := normN_mobS ⟨hP, hG, h0, hgrad, by norm_num, by norm_num, by norm_num⟩ s
  refine irrClass_of_u0DeclEquiv he ?_
  set Q := mobS s P
  obtain ⟨hQ, hGQ, h0Q, hgradQ, -, -, -⟩ := hN'
  have hgQ : ∀ v, grad Q 0 v = (cZd v : K) := fun v ↦ by rw [hgradQ, cZd_eq_segre]
  have hc02 : cfOf Q 5 = 0 := by
    have hd : decodeSet 5 = ({0, 2} : Finset (Fin 8)) := by decide
    have hP0 : cf P ∅ = 0 := by rw [← eval_zero_eq_cf hP, h0]
    have hP1 : ∀ v, cf P {v} = segreVec (-1) 1 (-1) v := fun v ↦ by
      rw [cf, ← grad_zero_eq_coeff, hgrad]
    rw [cfOf, hd, ← cf, coeff_mobS, cfM_pair s P (by decide), hP0, hP1, hP1]
    simp only [segreVec, s]
    norm_num
    ring
  -- the three stages
  have g1 : ∀ v, grad Q 0 v = (O2Thm5Low.M1P1M1S1.cZ v : K) := fun v ↦ by
    rw [hgQ]; fin_cases v <;> rfl
  have g2 : ∀ v, grad Q 0 v = (O2Thm5Low.M1P1M1S2.cZ v : K) := fun v ↦ by
    rw [hgQ]; fin_cases v <;> rfl
  have g3 : ∀ v, grad Q 0 v = (O2Thm5Low.M1P1M1S3.cZ v : K) := fun v ↦ by
    rw [hgQ]; fin_cases v <;> rfl
  have F1 := O2Thm5Low.M1P1M1S1.facts hQ hGQ h0Q g1 (by simp [O2Thm5Low.M1P1M1S1.tbl])
    (by
      intro g hg
      simp only [O2Thm5Low.M1P1M1S1.extra, List.mem_singleton] at hg
      subst hg
      simpa [FPoly.eval, FMono.eval] using hc02)
    (by simp [O2Thm5Low.M1P1M1S1.facts0])
  have T1 := eval_of_factOf_mem O2Thm5Low.M1P1M1S1.tblOut_mem F1
  have F2 := O2Thm5Low.M1P1M1S2.facts hQ hGQ h0Q g2 T1 (by simp [O2Thm5Low.M1P1M1S2.extra])
    (by simp [O2Thm5Low.M1P1M1S2.facts0])
  have T2 := eval_of_factOf_mem O2Thm5Low.M1P1M1S2.tblOut_mem F2
  have T12 : ∀ p ∈ O2Thm5Low.M1P1M1S1.tblOut ++ O2Thm5Low.M1P1M1S2.tblOut,
      FPoly.eval p.2 (cfOf Q) = cfOf Q p.1 := fun p hp ↦ by
    rcases List.mem_append.mp hp with hp | hp
    · exact T1 p hp
    · exact T2 p hp
  have hmn := F2 _ O2Thm5Low.M1P1M1S2.muNu_mem
  have F3 := O2Thm5Low.M1P1M1S3.facts hQ hGQ h0Q g3 T12 (by simp [O2Thm5Low.M1P1M1S3.extra])
    (by
      intro g hg
      simp only [O2Thm5Low.M1P1M1S3.facts0, List.mem_singleton] at hg
      subst hg; exact hmn)
  have hmw := F3 _ O2Thm5Low.M1P1M1S3.muW_mem
  have hnw := F3 _ O2Thm5Low.M1P1M1S3.nuW_mem
  simp only [O2Thm5Low.M1P1M1S2.muNu, O2Thm5Low.M1P1M1S3.muW, O2Thm5Low.M1P1M1S3.nuW,
    FPoly.eval, FMono.eval, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    List.sum_cons, List.sum_nil] at hmn hmw hnw
  have hlow := truncEval_low hQ h0Q hgQ T1 T12
  set a := cfOf Q 129 with ha_def
  set b := cfOf Q 33 with hb_def
  set w := cfOf Q 7 with hw_def
  have rab : (a - b) * b = 0 := by linear_combination hmn
  have raw : (a - b) * w = 0 := by linear_combination hmw
  have rbw : b * w = 0 := by linear_combination hnw
  have hgK : ∀ v, grad Q 0 v = (O2Thm5Kernel.M1P1M1K4.cZ v : K) := fun v ↦ by
    rw [hgQ]; fin_cases v <;> rfl
  -- the rigidity step for a candidate
  have rig : ∀ R : MvPolynomial (Fin 8) K, IrrClass R → PolyMA R →
      MvPolynomial.eval (fun _ ↦ (0 : K)) R = 0 → (∀ x, truncEval 3 R x = truncEval 3 Q x) →
      IrrClass Q := by
    intro R hR hRP hR0 htr
    have hagree := hcomp_eq_of_cf hRP hQ (cf_eq_of_truncEval htr)
    rw [← O2Thm5Rigidity.eq_of_agree_m1p1m1 hRP hQ (genericAgree_of_irrClass hR) hGQ hR0 h0Q hgK
      hagree]
    exact hR
  have quad : ∀ a' b' : K, (b' = b) → (a' = a) → w = 0 →
      IrrClass (linP cZd + C a' * miwaP + C b' * rP : MvPolynomial (Fin 8) K) →
      PolyMA (linP cZd + C a' * miwaP + C b' * rP : MvPolynomial (Fin 8) K) → IrrClass Q := by
    intro a' b' hb' ha' hw hI hM
    refine rig _ hI hM (by simp [linP, miwaP, rP]) fun x ↦ ?_
    rw [truncEval_eq_eval hM (totalDegree_quadCand a' b') x, eval_quadCand, hlow, eval_lit2, hb',
      ha', ← hb_def, ← ha_def, hw]
    simp
  by_cases hb : b = 0
  · by_cases ha : a = 0
    · -- `a = b = 0`: the odd rule with `σ² = −w`
      obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_eq_mul_self (-w)
      refine rig (oddP cZd σ) (irrClass_oddP' (by decide) signOf_cZd (p := -1) (q := 1) (r := -1)
        (by norm_num) (by norm_num) (by norm_num) (by decide) σ) (polyMA_oddP cZd σ)
        (eval_zero_oddP cZd σ) fun x ↦ ?_
      rw [truncEval_oddP, hlow, eval_lit2, ← hb_def, ← ha_def, ha, hb]
      have : σ ^ 2 = -w := by rw [hσ]; ring
      simp only [this, zero_mul, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      ring
    · -- `b = 0`, `a ≠ 0`: `w = 0`, the Miwa rule
      have hw : w = 0 := by
        have := raw; rw [hb, sub_zero] at this
        exact (mul_eq_zero.mp this).resolve_left ha
      have hI : IrrClass (linP cZd + C a * miwaP + C 0 * rP : MvPolynomial (Fin 8) K) := by
        rw [C_0, zero_mul, add_zero]; exact irrClass_miwaCand ha
      have hM : PolyMA (linP cZd + C a * miwaP + C 0 * rP : MvPolynomial (Fin 8) K) := by
        rw [C_0, zero_mul, add_zero, miwaCand_eq ha]
        exact U0Family.polyMA (k := .miwa) ⟨1 / a, a, -a, ha, neg_ne_zero.mpr ha, rfl⟩
      exact quad a 0 hb.symm rfl hw hI hM
  · -- `b ≠ 0`: `a = b`, `w = 0`, the edge quadric
    have hab : a = b := by
      have := rab; exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hb)
    have hw : w = 0 := (mul_eq_zero.mp rbw).resolve_left hb
    have e : (linP cZd + C b * miwaP + C b * rP : MvPolynomial (Fin 8) K) =
        linP cZd + C b * (miwaP + rP) := by ring
    have hI : IrrClass (linP cZd + C b * miwaP + C b * rP : MvPolynomial (Fin 8) K) := by
      rw [e]; exact irrClass_edgeCand hb
    have hM : PolyMA (linP cZd + C b * miwaP + C b * rP : MvPolynomial (Fin 8) K) := by
      rw [e, edgeCand_eq hb]
      exact U0Family.polyMA (k := .edge) ⟨b, 1, 1, 1 / b, hb, one_ne_zero, one_ne_zero, rfl⟩
    exact quad b b rfl hab.symm hw hI hM

end

end IntegrableSystems.CubeType.O2Thm5CaseD
