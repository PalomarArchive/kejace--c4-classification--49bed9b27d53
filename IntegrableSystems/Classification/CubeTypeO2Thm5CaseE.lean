module

public import IntegrableSystems.Classification.CubeTypeO2Thm5SignCase
public import IntegrableSystems.Classification.CubeTypeO2Thm5LowCBS4
public import IntegrableSystems.Classification.CubeTypeO2Thm5Rigidity

/-!
# Theorem 5 (e): the checkerboard `(−1, −1, −1)`

Notes `docs/conjectures/o2-thm5-lean.md` §5; jet tower `docs/conjectures/o2-jet-tower.md` §6 (e).

**`thm5CaseE`** (`K` algebraically closed of characteristic `0`): every GA rule in the form (N)
with first jet `L_{−1,−1,−1}` is in `IrrClass`.

Proof. Normalise by `M_s` so that the coefficient of `X₀X₄` vanishes. The generated chains
`CubeTypeO2Thm5LowCBS{1,2,3,4}` give: order 1, the parts of degree 2 in the six free
coordinates `u = (P₀₁, P₀₂, P₀₃, P₀₅, P₀₆, P₁₆)` (`T₂` has dimension 7); order 2, the squares
`u₁², u₂², u₃², u₅², (u₆ − u₄)²` (so `P₂ = ν·Q_e(−1)`, `ν = P₀₅`); order 2 again from these
linear facts, `P₃ = −w·e₃(c_v X_v)` (`w = P₀₁₂`); order 3, `νw = 0`. Candidates: `L + ν·Q_e(−1)`
(`ν ≠ 0`, `w = 0`), and `oddP σ` (`ν = 0`, `σ² = −w`); rigidity `O2Thm5Rigidity.eq_of_agree_cb`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm5CaseE

open Function Finset MvPolynomial JetCert TropicalCross
open O2MainConditional O2Thm5Segre O2Thm5Cases O2Thm5Family O2Thm5Normal O2Thm5Ident
  O2Thm5Statement O2Thm5KernelBridge O2Thm5SignCase
open CubicFamilies (sparseEquation)

/-- The first jet at the checkerboard. -/
def cZe : Fin 8 → ℤ := ![-1, 1, 1, 1, -1, -1, -1, 1]

def lit2e : List (List (Fin 8) × FPoly) := [([0, 1], [(1, [(3, 1)])]), ([0, 2], [(1, [(5, 1)])]), ([0, 3], [(1, [(9, 1)])]), ([0, 4], []), ([0, 5], [(1, [(33, 1)])]), ([0, 6], [(1, [(65, 1)])]), ([0, 7], [(8, [(3, 1)]), (2, [(5, 1)]), (2, [(9, 1)]), (2, [(33, 1)]), (-4, [(65, 1)]), (-3, [(66, 1)])]), ([1, 2], [(-2, [(3, 1)]), (-2, [(5, 1)])]), ([1, 3], [(-2, [(3, 1)]), (-2, [(9, 1)]), (-1, [(33, 1)])]), ([1, 4], [(1, [(5, 1)])]), ([1, 5], [(1, [(9, 1)])]), ([1, 6], [(1, [(66, 1)])]), ([1, 7], [(-6, [(3, 1)]), (-2, [(5, 1)]), (-2, [(9, 1)]), (-2, [(33, 1)]), (3, [(65, 1)]), (2, [(66, 1)])]), ([2, 3], [(-2, [(5, 1)]), (-2, [(9, 1)]), (-1, [(65, 1)])]), ([2, 4], [(1, [(3, 1)])]), ([2, 5], [(-2, [(3, 1)]), (2, [(5, 1)]), (-2, [(33, 1)]), (2, [(65, 1)]), (1, [(66, 1)])]), ([2, 6], [(1, [(9, 1)])]), ([2, 7], [(-6, [(3, 1)]), (-2, [(5, 1)]), (-2, [(9, 1)]), (-1, [(33, 1)]), (2, [(65, 1)]), (2, [(66, 1)])]), ([3, 4], [(-2, [(3, 1)]), (2, [(9, 1)]), (2, [(65, 1)]), (1, [(66, 1)])]), ([3, 5], [(1, [(3, 1)])]), ([3, 6], [(1, [(5, 1)])]), ([3, 7], [(-6, [(3, 1)]), (-2, [(5, 1)]), (-2, [(9, 1)]), (-2, [(33, 1)]), (2, [(65, 1)]), (2, [(66, 1)])]), ([4, 5], [(6, [(3, 1)]), (2, [(33, 1)]), (-3, [(65, 1)]), (-2, [(66, 1)])]), ([4, 6], [(4, [(3, 1)]), (2, [(5, 1)]), (1, [(33, 1)]), (-2, [(65, 1)]), (-2, [(66, 1)])]), ([4, 7], [(1, [(9, 1)])]), ([5, 6], [(4, [(3, 1)]), (2, [(9, 1)]), (2, [(33, 1)]), (-2, [(65, 1)]), (-2, [(66, 1)])]), ([5, 7], [(1, [(5, 1)])]), ([6, 7], [(1, [(3, 1)])])]

theorem lit2e_eq : ks2.map (fun l ↦ (l, subst O2Thm5Low.CBS1.tblOut l)) = lit2e := by
  decide +kernel

theorem low3e_eq : ∀ l ∈ ks3,
    subst (O2Thm5Low.CBS1.tblOut ++ O2Thm5Low.CBS3.tblOut) l = entry3 cZe l := by
  decide +kernel

noncomputable section

variable {K : Type*} [Field K]

/-- `Q_e(−1) = (−X₀ + X₂)(X₇ − X₅) − (−X₁ + X₄)(−X₃ + X₆)`. -/
def qeM : MvPolynomial (Fin 8) K :=
  -(X 0 * X 7) + X 0 * X 5 + X 2 * X 7 - X 2 * X 5 - X 1 * X 3 + X 1 * X 6 + X 3 * X 4 - X 4 * X 6

theorem eval_lit2e {c : ℕ → K} (h3 : c 3 = 0) (h5 : c 5 = 0) (h9 : c 9 = 0) (h65 : c 65 = 0)
    (h66 : c 66 = c 33) (x : Fin 8 → K) :
    sparseEquation (famK lit2e c) x = c 33 * (-(x 0 * x 7) + x 0 * x 5 + x 2 * x 7 - x 2 * x 5 -
      x 1 * x 3 + x 1 * x 6 + x 3 * x 4 - x 4 * x 6) := by
  simp [lit2e, sparseEquation, famK, FPoly.eval, FMono.eval, Finset.prod_insert, Finset.prod_pair,
    h3, h5, h9, h65, h66]
  ring

theorem linP_cZe : (linP cZe : MvPolynomial (Fin 8) K) =
    -X 0 + X 1 + X 2 + X 3 - X 4 - X 5 - X 6 + X 7 := by
  simp [linP, cZe, Fin.sum_univ_eight]; ring

theorem edgeCandE_eq {b : K} (hb : b ≠ 0) :
    linP cZe + C b * qeM = C b * u0EdgeQuad (-1) 1 (1 / b) := by
  have h : (C b : MvPolynomial (Fin 8) K) * C (1 / b) = 1 := by
    rw [← C_mul, mul_one_div_cancel hb, C_1]
  rw [linP_cZe]
  simp only [qeM, u0EdgeQuad, C_1, one_mul, map_neg]
  linear_combination (-(-X 0 + X 1 + X 2 + X 3 - X 4 - X 5 - X 6 + X 7)) * h

theorem totalDegree_edgeCandE (b : K) :
    (linP cZe + C b * qeM : MvPolynomial (Fin 8) K).totalDegree ≤ 3 := by
  have hX : ∀ i, (X i : MvPolynomial (Fin 8) K).totalDegree ≤ 2 := fun i ↦ by
    rw [totalDegree_X]; norm_num
  have hXX : ∀ i j, (X i * X j : MvPolynomial (Fin 8) K).totalDegree ≤ 2 := fun i j ↦
    (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])
  have hadd : ∀ p q : MvPolynomial (Fin 8) K, p.totalDegree ≤ 2 → q.totalDegree ≤ 2 →
      (p + q).totalDegree ≤ 2 := fun p q hp hq ↦ (totalDegree_add _ _).trans (max_le hp hq)
  have hsub : ∀ p q : MvPolynomial (Fin 8) K, p.totalDegree ≤ 2 → q.totalDegree ≤ 2 →
      (p - q).totalDegree ≤ 2 := fun p q hp hq ↦ (totalDegree_sub _ _).trans (max_le hp hq)
  have hneg : ∀ p : MvPolynomial (Fin 8) K, p.totalDegree ≤ 2 → (-p).totalDegree ≤ 2 :=
    fun p hp ↦ by rw [totalDegree_neg]; exact hp
  refine le_trans ?_ (by norm_num : 2 ≤ 3)
  rw [linP_cZe]
  refine hadd _ _ ?_ ?_
  · exact hadd _ _ (hsub _ _ (hsub _ _ (hsub _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hneg _ (hX _))
      (hX _)) (hX _)) (hX _)) (hX _)) (hX _)) (hX _)) (hX _)
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    simp only [qeM]
    exact hsub _ _ (hadd _ _ (hadd _ _ (hsub _ _ (hsub _ _ (hadd _ _ (hadd _ _ (hneg _ (hXX _ _))
      (hXX _ _)) (hXX _ _)) (hXX _ _)) (hXX _ _)) (hXX _ _)) (hXX _ _)) (hXX _ _)

theorem signOf_cZe : SignOf cZe 15 := by decide

/-- **Theorem 5 (e)** (`K` algebraically closed of characteristic `0`). -/
theorem thm5CaseE [IsAlgClosed K] [CharZero K] : Thm5CaseE (K := K) := by
  have : Infinite K := IsAlgClosed.instInfinite
  rintro P p q r hN ⟨rfl, rfl, rfl⟩
  obtain ⟨Q, hNQ, he, hc⟩ := normalise hN (b := 4) (by decide) (by norm_num [segreVec])
  refine irrClass_of_u0DeclEquiv he ?_
  obtain ⟨hQ, hGQ, h0Q, hgradQ, -, -, -⟩ := hNQ
  have hgQ : ∀ v, grad Q 0 v = (cZe v : K) := fun v ↦ by
    rw [hgradQ]; fin_cases v <;> simp [segreVec, cZe]
  have hc17 : cfOf Q 17 = 0 := by
    have hd : decodeSet 17 = ({0, 4} : Finset (Fin 8)) := by decide
    rw [cfOf, hd]; exact hc
  have F1 := O2Thm5Low.CBS1.facts hQ hGQ h0Q (fun v ↦ by rw [hgQ v]; rfl)
    (by simp [O2Thm5Low.CBS1.tbl])
    (by
      intro g hg
      simp only [O2Thm5Low.CBS1.extra, List.mem_singleton] at hg
      subst hg
      simpa [FPoly.eval, FMono.eval] using hc17)
    (by simp [O2Thm5Low.CBS1.facts0])
  have T1 := eval_of_factOf_mem O2Thm5Low.CBS1.tblOut_mem F1
  have F2 := O2Thm5Low.CBS2.facts hQ hGQ h0Q (fun v ↦ by rw [hgQ v]; rfl) T1
    (by simp [O2Thm5Low.CBS2.extra]) (by simp [O2Thm5Low.CBS2.facts0])
  have s3 := F2 _ O2Thm5Low.CBS2.sq3_mem
  have s5 := F2 _ O2Thm5Low.CBS2.sq5_mem
  have s9 := F2 _ O2Thm5Low.CBS2.sq9_mem
  have s65 := F2 _ O2Thm5Low.CBS2.sq65_mem
  have s66 := F2 _ O2Thm5Low.CBS2.sq66_mem
  simp only [O2Thm5Low.CBS2.sq3, O2Thm5Low.CBS2.sq5, O2Thm5Low.CBS2.sq9, O2Thm5Low.CBS2.sq65,
    O2Thm5Low.CBS2.sq66, FPoly.eval, FMono.eval, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, List.sum_cons, List.sum_nil] at s3 s5 s9 s65 s66
  have h3 : cfOf Q 3 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linear_combination s3)
  have h5 : cfOf Q 5 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linear_combination s5)
  have h9 : cfOf Q 9 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linear_combination s9)
  have h65 : cfOf Q 65 = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linear_combination s65)
  have h66 : cfOf Q 66 = cfOf Q 33 := sub_eq_zero.mp
    (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linear_combination s66))
  have hlin : ∀ g ∈ O2Thm5Low.CBS3.facts0, FPoly.eval g (cfOf Q) = 0 := by
    simp [O2Thm5Low.CBS3.facts0, FPoly.eval, FMono.eval, h3, h5, h9, h65, h66]
  have F3 := O2Thm5Low.CBS3.facts hQ hGQ h0Q (fun v ↦ by rw [hgQ v]; rfl) T1
    (by simp [O2Thm5Low.CBS3.extra]) hlin
  have T3 := eval_of_factOf_mem O2Thm5Low.CBS3.tblOut_mem F3
  have T13 : ∀ p ∈ O2Thm5Low.CBS1.tblOut ++ O2Thm5Low.CBS3.tblOut,
      FPoly.eval p.2 (cfOf Q) = cfOf Q p.1 := fun p hp ↦ by
    rcases List.mem_append.mp hp with hp | hp
    · exact T1 p hp
    · exact T3 p hp
  have F4 := O2Thm5Low.CBS4.facts hQ hGQ h0Q (fun v ↦ by rw [hgQ v]; rfl) T13
    (by simp [O2Thm5Low.CBS4.extra]) (by
      simp [O2Thm5Low.CBS4.facts0, FPoly.eval, FMono.eval, h3, h5, h9, h65, h66])
  have hnw := F4 _ O2Thm5Low.CBS4.nuW_mem
  simp only [O2Thm5Low.CBS4.nuW, FPoly.eval, FMono.eval, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil] at hnw
  have hlow := truncEval_low_gen lit2e_eq low3e_eq hQ h0Q hgQ T1 T13
  have hgK : ∀ v, grad Q 0 v = (O2Thm5Kernel.CBK4.cZ v : K) := fun v ↦ by
    rw [hgQ]; fin_cases v <;> rfl
  have rig : ∀ R : MvPolynomial (Fin 8) K, IrrClass R → PolyMA R →
      MvPolynomial.eval (fun _ ↦ (0 : K)) R = 0 → (∀ x, truncEval 3 R x = truncEval 3 Q x) →
      IrrClass Q := by
    intro R hR hRP hR0 htr
    have hagree := hcomp_eq_of_cf hRP hQ (cf_eq_of_truncEval htr)
    rw [← O2Thm5Rigidity.eq_of_agree_cb hRP hQ (genericAgree_of_irrClass hR) hGQ hR0 h0Q hgK
      hagree]
    exact hR
  set ν := cfOf Q 33 with hν_def
  set w := cfOf Q 7 with hw_def
  have rnw : ν * w = 0 := by linear_combination hnw
  have he012 : (((cZe 0 * cZe 1 * cZe 2 : ℤ)) : K) = -1 := by simp [cZe]
  by_cases hν : ν = 0
  · obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_eq_mul_self (-w)
    refine rig (oddP cZe σ) (irrClass_oddP' (by decide) signOf_cZe (p := -1) (q := -1) (r := -1)
      (by norm_num) (by norm_num) (by norm_num) (by decide) σ) (polyMA_oddP cZe σ)
      (eval_zero_oddP cZe σ) fun x ↦ ?_
    rw [truncEval_oddP_gen, hlow, eval_lit2e h3 h5 h9 h65 h66, ← hν_def, hν, he012]
    have : σ ^ 2 = -w := by rw [hσ]; ring
    simp only [this, zero_mul, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    ring
  · have hw : w = 0 := (mul_eq_zero.mp rnw).resolve_left hν
    have hM : PolyMA (linP cZe + C ν * qeM : MvPolynomial (Fin 8) K) := by
      rw [edgeCandE_eq hν]
      exact U0Family.polyMA (k := .edge)
        ⟨ν, -1, 1, 1 / ν, hν, neg_ne_zero.mpr one_ne_zero, one_ne_zero, rfl⟩
    have hI : IrrClass (linP cZe + C ν * qeM : MvPolynomial (Fin 8) K) := by
      rw [edgeCandE_eq hν]
      exact irrClass_of_u0Family (k := .edge)
        ⟨ν, -1, 1, 1 / ν, hν, neg_ne_zero.mpr one_ne_zero, one_ne_zero, rfl⟩
    refine rig _ hI hM (by simp [linP, qeM]) fun x ↦ ?_
    rw [truncEval_eq_eval hM (totalDegree_edgeCandE ν) x, hlow, eval_lit2e h3 h5 h9 h65 h66,
      ← hν_def, hw]
    simp [eval_linP, qeM]

end

end IntegrableSystems.CubeType.O2Thm5CaseE
