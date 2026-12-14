module

import IntegrableSystems.Classification.CubeTypeO2CandidateAgree
public import IntegrableSystems.Classification.CubeTypeO2Thm12PairKernels
public import IntegrableSystems.Classification.CubeTypeO2Thm12PairLevel
public import IntegrableSystems.Classification.CubeTypeO2Thm12StageM1P1M1S1
public import IntegrableSystems.Classification.CubeTypeO2Thm12StageM1P1M1S2
public import IntegrableSystems.Classification.CubeTypeO2Thm12StageM1P1M1S3
public import IntegrableSystems.Classification.CubeTypeO2Thm12SharedDefs

/-!
# Theorem 10 (d): the sign class `(1, −1)` for pairs (ticket O2F-22)

Notes `docs/conjectures/o2-thm12-lean.md` §6; certificates `docs/conjectures/o2-thm10-exact.md`.

**`thm12PairD`** (`K` algebraically closed of characteristic `0`): every pair in the form (N) at
`(p, q) = (1, −1)` is `(C c · irrPoly a ∘ loLift μ, C c' · irrPoly a ∘ upLift μ)` with `a` a
Theorem 10 representative.

The first jet of the stages `M1P1M1` is `cZd = [1,−1,1,−1,−1,1,−1,1]`, and `segreVec 1 (−1) 1` times the
level signs `(−1)^k` and the side scalars `−1` (lower), `+1` (upper) is `cZd`
(`PairLevel.stage_exists`).  The stage tables (`S1`, `S2`) leave three free parameters
`x = c_{05}`, `y = c_{16}`, `w = c_{012}` (lower), with `x(x + y) = 0`, `x w = 0`, `(x + y) w = 0`
(`S2`, `S3`).  The candidates, in the stage frame, are

* `x = y = 0`: the diagonal binomial pair `oddP cZd σ`, `σ² = −w`;
* `x = 0 ≠ y`, `w = 0`: `lin + μ·Miwa` with `μ = −y`;
* `x ≠ 0`, `x + y = 0`, `w = 0`: `lin + ν·Q_e(1)` with `ν = x`;

the last two after the `G₅` with `s = (0,0,0,−μ,−μ)`.  A candidate satisfies the same tables
(it is a consistent pair), so it agrees with the pair up to size `3` once `x, y, w` agree
(`PairLevel.cf_agree_of_params`); `PairLevel.pair_transport` brings the rigidity back.

Not claimed: any stage fact beyond the stage modules.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm12PairD

open O2CandidateAgree
open Function Finset MvPolynomial JetCert TropicalCross
open O2MainConditional O2Thm5Segre O2Thm5Family O2Thm5Statement O2Thm5KernelBridge O2Thm5SignCase
  O2Thm5Ident O2PairTower O2Thm12PairStage O2Thm12PairSign O2Thm12PairKernels O2Thm12PairCases
  O2Thm12PairA O2Thm12PairLevel QuarticBinomials O2Thm12 O2SepIrr O2Thm5Cases O2Thm12PairGauge
  O2Thm12PairRig O2Thm12Pair O2Thm5ParamRig O2Thm5Normal O2Thm5CaseD O2Thm12Stage

noncomputable section

variable {K : Type*} [Field K]

/-! ## The quadratic candidates -/

/-- The coefficients of `Miwa`. -/
def miwaC (T : Finset (Fin 8)) : K :=
  (if T = {0, 7} then 1 else 0) - (if T = {1, 6} then 1 else 0) + (if T = {2, 5} then 1 else 0) -
    (if T = {3, 4} then 1 else 0)

/-- The coefficients of `R = X₀X₅ + X₂X₇ − X₁X₃ − X₄X₆`. -/
def rC (T : Finset (Fin 8)) : K :=
  (if T = {0, 5} then 1 else 0) + (if T = {2, 7} then 1 else 0) - (if T = {1, 3} then 1 else 0) -
    (if T = {4, 6} then 1 else 0)

/-- The coefficients of `lin + a·Miwa + b·R`. -/
def quadC (a b : K) (T : Finset (Fin 8)) : K :=
  cfLin (fun v ↦ (cZd v : K)) T + a * miwaC T + b * rC T

/-- The quadratic candidate `lin + a·Miwa + b·R`. -/
def quadQ (a b : K) : MvPolynomial (Fin 8) K := linP cZd + C a * miwaP + C b * rP

theorem sum_miwaC (x : Fin 8 → K) :
    ∑ T : Finset (Fin 8), miwaC T * ∏ v ∈ T, x v =
      x 0 * x 7 - x 1 * x 6 + x 2 * x 5 - x 3 * x 4 := by
  simp only [miwaC, sub_mul, add_mul, ite_mul, zero_mul, one_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [Finset.prod_pair]

theorem sum_rC (x : Fin 8 → K) :
    ∑ T : Finset (Fin 8), rC T * ∏ v ∈ T, x v =
      x 0 * x 5 + x 2 * x 7 - x 1 * x 3 - x 4 * x 6 := by
  simp only [rC, sub_mul, add_mul, ite_mul, zero_mul, one_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [Finset.prod_pair]

theorem quadQ_eq [Infinite K] (a b : K) : quadQ a b = Multiaffine.polynomial (quadC a b) := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [quadQ, eval_quadCand, Multiaffine.eval_polynomial, Multiaffine.residual]
  simp only [Multiaffine.monomial, quadC, add_mul, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum, sum_cfLin, sum_miwaC, sum_rC]
  ring

theorem polyMA_quadQ [Infinite K] (a b : K) : PolyMA (quadQ a b) := by
  rw [quadQ_eq]; exact Multiaffine.degreeOf_polynomial_le_one _

theorem cf_quadQ [Infinite K] (a b : K) (T : Finset (Fin 8)) : cf (quadQ a b) T = quadC a b T := by
  rw [quadQ_eq]; exact Multiaffine.coeff_polynomial_squarefree _ _

theorem eval_zero_quadQ [Infinite K] (a b : K) :
    MvPolynomial.eval (fun _ ↦ (0 : K)) (quadQ a b) = 0 := by
  rw [eval_zero_eq_cf (polyMA_quadQ a b), cf_quadQ]
  simp (config := { decide := true }) [quadC, cfLin, miwaC, rC]

theorem grad_quadQ [Infinite K] (a b : K) : grad (quadQ a b) 0 = fun v ↦ (cZd v : K) := by
  funext v
  rw [grad_zero_eq_coeff, ← cf, cf_quadQ]
  fin_cases v <;> simp (config := { decide := true }) [quadC, cfLin, miwaC, rC, cZd]

theorem cfMV_of_zero {s : Fin 8 → K} {P : MvPolynomial (Fin 8) K} {T : Finset (Fin 8)}
    (hs : ∀ v ∈ T, s v = 0) : cfMV s P T = cf P T := by
  rw [cfMV, Finset.sum_eq_single T]
  · simp
  · intro S hS hne
    obtain ⟨v, hv⟩ : (T \ S).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, Ne, Finset.sdiff_eq_empty_iff_subset]
      intro h
      exact hne (Finset.Subset.antisymm (Finset.mem_powerset.mp hS) h)
    rw [Finset.prod_eq_zero hv (hs v (Finset.mem_sdiff.mp hv).1), zero_mul]
  · intro h; exact absurd (Finset.mem_powerset.mpr le_rfl) h

/-- The `G₅` parameters of a quadratic candidate. -/
def sc (a : K) : Fin 5 → K := ![0, 0, 0, -a, -a]

/-- The lower stage-frame candidate. -/
def Clo [Infinite K] (a b : K) : MvPolynomial (Fin 8) K :=
  cubePull (quadQ a b) (loLift (mobL (sc a)))

/-- The upper stage-frame candidate. -/
def Cup [Infinite K] (a b : K) : MvPolynomial (Fin 8) K :=
  cubePull (quadQ a b) (upLift (mobL (sc a)))

/-! ## The stage facts -/

/-- **The stage tables and targets** for stage data with the five pivots zero. -/
theorem stage_tables [Infinite K] [CharZero K] {Plo Pup : MvPolynomial (Fin 8) K}
    (h : StageData M1P1M1S1.cZ Plo Pup) (hp : G5Piv 2 Plo Pup) :
    (∀ p ∈ M1P1M1S1.tblOut ++ M1P1M1S2.tblOut,
        FPoly.eval p.2 (cfOf2 Plo Pup) = cfOf2 Plo Pup p.1) ∧
      FPoly.eval M1P1M1S2.muNu (cfOf2 Plo Pup) = 0 ∧
      FPoly.eval M1P1M1S3.v33W (cfOf2 Plo Pup) = 0 ∧
      FPoly.eval M1P1M1S3.v33v66W (cfOf2 Plo Pup) = 0 := by
  obtain ⟨hPl, hPu, h0l, h0u, hgl, hgu, hT⟩ := h
  have hex : ∀ g ∈ M1P1M1S1.extra, FPoly.eval g (cfOf2 Plo Pup) = 0 := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hp
    intro g hg
    simp only [M1P1M1S1.extra, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      simp only [FPoly.eval, FMono.eval, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, List.sum_cons, List.sum_nil, pow_one, mul_one, add_zero, one_mul,
        Int.cast_one]
    · rw [cfOf2_lo_set _ _ (by norm_num) (T := {0, 1}) (by decide)]; exact h1
    · rw [cfOf2_lo_set _ _ (by norm_num) (T := {0, 2}) (by decide)]; exact h2
    · rw [cfOf2_lo_set _ _ (by norm_num) (T := {0, 4}) (by decide)]; exact h3
    · rw [cfOf2_lo_set _ _ (by norm_num) (T := {0, 7}) (by decide)]; exact h4
    · rw [show (385 : ℕ) = 256 + 129 from rfl,
        cfOf2_up_set _ _ (T := {0, 7}) (by decide)]; exact h5
  have T1 := eval_of_factOf_mem M1P1M1S1.tblOut_mem (M1P1M1S1.facts hPl hPu hT h0l h0u hgl hgu
    (by simp [M1P1M1S1.tbl]) hex (by simp [M1P1M1S1.facts0]))
  have e2 : M1P1M1S2.tbl = M1P1M1S1.tblOut := by decide +kernel
  have F2 := M1P1M1S2.facts hPl hPu hT h0l h0u hgl hgu (by rw [e2]; exact T1)
    (by simp [M1P1M1S2.extra]) (by simp [M1P1M1S2.facts0])
  have T2 := eval_of_factOf_mem M1P1M1S2.tblOut_mem F2
  have hmu := F2 _ M1P1M1S2.muNu_mem
  have T12 : ∀ p ∈ M1P1M1S1.tblOut ++ M1P1M1S2.tblOut,
      FPoly.eval p.2 (cfOf2 Plo Pup) = cfOf2 Plo Pup p.1 := fun p hp ↦ by
    rcases List.mem_append.mp hp with hp | hp
    · exact T1 p hp
    · exact T2 p hp
  have e3 : ∀ p ∈ M1P1M1S3.tbl, p ∈ M1P1M1S1.tblOut ++ M1P1M1S2.tblOut := by decide +kernel
  have F3 := M1P1M1S3.facts hPl hPu hT h0l h0u hgl hgu (fun p hp ↦ T12 p (e3 p hp))
    (by simp [M1P1M1S3.extra]) (by
      intro g hg
      simp only [M1P1M1S3.facts0, List.mem_singleton] at hg
      subst hg
      exact hmu)
  exact ⟨T12, hmu, F3 _ M1P1M1S3.v33W_mem,
    F3 _ M1P1M1S3.v33v66W_mem⟩

/-- The three relations among the parameters `x = c_{05}`, `y = c_{16}`, `w = c_{012}`. -/
theorem params_rel {c : ℕ → K} (hmu : FPoly.eval M1P1M1S2.muNu c = 0)
    (h1 : FPoly.eval M1P1M1S3.v33W c = 0) (h2 : FPoly.eval M1P1M1S3.v33v66W c = 0) :
    c 33 * (c 33 + c 66) = 0 ∧ c 7 * c 33 = 0 ∧ c 7 * (c 33 + c 66) = 0 := by
  simp only [M1P1M1S2.muNu, M1P1M1S3.v33W, M1P1M1S3.v33v66W, FPoly.eval, FMono.eval,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil,
    pow_one, mul_one, add_zero, Int.cast_one] at hmu h1 h2
  refine ⟨by linear_combination hmu, by linear_combination h1, by linear_combination h2⟩

/-- The free variables of the tables up to size `3`. -/
theorem table_vars : ∀ l ∈ ks2 ++ ks3,
    (∀ n ∈ fvars (subst (M1P1M1S1.tblOut ++ M1P1M1S2.tblOut) l), n ∈ [33, 66, 7]) ∧
      ∀ n ∈ fvars (substU (M1P1M1S1.tblOut ++ M1P1M1S2.tblOut) l), n ∈ [33, 66, 7] := by
  decide +kernel

/-! ## The candidates in the stage frame -/

theorem cf_lo_mob_gen [Infinite K] (P : MvPolynomial (Fin 8) K) (s : Fin 5 → K)
    (T : Finset (Fin 8)) :
    cf (cubePull P (loLift (mobL s))) T = cfMV (fun v ↦ s (lvLo v)) P T := by
  have := coeff_mobV (fun v ↦ s (lvLo v)) P T
  rw [mobV] at this
  rw [loLift_mobL]; exact this

theorem cf_up_mob_gen [Infinite K] (P : MvPolynomial (Fin 8) K) (s : Fin 5 → K)
    (T : Finset (Fin 8)) :
    cf (cubePull P (upLift (mobL s))) T = cfMV (fun v ↦ s (lvUp v)) P T := by
  have := coeff_mobV (fun v ↦ s (lvUp v)) P T
  rw [mobV] at this
  rw [upLift_mobL]; exact this

/-- A generically agreeing diagonal pair has stage data. -/
theorem stageData_diag [IsAlgClosed K] [CharZero K] {Q : MvPolynomial (Fin 8) K} (hQ : PolyMA Q)
    (h0 : MvPolynomial.eval (fun _ ↦ (0 : K)) Q = 0) (hg : ∀ v, grad Q 0 v = (cZd v : K))
    (hI : GenericAgree (evalP Q)) : StageData cZd Q Q :=
  ⟨hQ, hQ, h0, h0, hg, hg, pairTower_diag hQ hI h0⟩

theorem stageData_cand_quad [IsAlgClosed K] [CharZero K] {a b : K}
    (hI : GenericAgree (evalP (quadQ a b))) :
    StageData cZd (Clo a b) (Cup a b) := by
  have : Infinite K := IsAlgClosed.instInfinite
  have := stageData_mob (stageData_diag (polyMA_quadQ a b) (eval_zero_quadQ a b)
    (fun v ↦ congrFun (grad_quadQ a b) v) hI) (sc a)
  exact this

theorem G5Piv_quad [Infinite K] (a b : K) : G5Piv 2 (Clo a b) (Cup a b) := by
  have hP := polyMA_quadQ a b
  have h0 := eval_zero_quadQ a b
  have g := fun v ↦ congrFun (grad_quadQ a b) v
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Clo, cf_lo_mob hP h0 _ (by decide), g, g, cf_quadQ]
    simp (config := { decide := true }) [quadC, cfLin, miwaC, rC, sc, lvLo, cZd]
  · rw [Clo, cf_lo_mob hP h0 _ (by decide), g, g, cf_quadQ]
    simp (config := { decide := true }) [quadC, cfLin, miwaC, rC, sc, lvLo, cZd]
  · rw [Clo, cf_lo_mob hP h0 _ (by decide), g, g, cf_quadQ]
    simp (config := { decide := true }) [quadC, cfLin, miwaC, rC, sc, lvLo, cZd]
  · rw [Clo, cf_lo_mob hP h0 _ (by decide), g, g, cf_quadQ]
    simp (config := { decide := true }) [quadC, cfLin, miwaC, rC, sc, lvLo, cZd]
  · rw [Cup, cf_up_mob hP h0 _ (by decide), g, g, cf_quadQ]
    simp (config := { decide := true }) [quadC, cfLin, miwaC, rC, sc, lvUp, cZd]

theorem params_quad [Infinite K] (a b : K) :
    cfOf2 (Clo a b) (Cup a b) 33 = b ∧ cfOf2 (Clo a b) (Cup a b) 66 = -a ∧
      cfOf2 (Clo a b) (Cup a b) 7 = 0 := by
  have hP := polyMA_quadQ a b
  have h0 := eval_zero_quadQ a b
  have g := fun v ↦ congrFun (grad_quadQ a b) v
  refine ⟨?_, ?_, ?_⟩
  · rw [cfOf2_lo_set _ _ (by norm_num) (T := {0, 5}) (by decide), Clo,
      cf_lo_mob hP h0 _ (by decide), g, g, cf_quadQ]
    simp (config := { decide := true }) [quadC, cfLin, miwaC, rC, sc, lvLo, cZd]
  · rw [cfOf2_lo_set _ _ (by norm_num) (T := {1, 6}) (by decide), Clo,
      cf_lo_mob hP h0 _ (by decide), g, g, cf_quadQ]
    simp (config := { decide := true }) [quadC, cfLin, miwaC, rC, sc, lvLo, cZd]
  · rw [cfOf2_lo_set _ _ (by norm_num) (T := {0, 1, 2}) (by decide), Clo, cf_lo_mob_gen,
      cfMV_of_zero (by intro v hv; simp (config := { decide := true }) at hv
                       rcases hv with rfl | rfl | rfl <;> rfl), cf_quadQ]
    simp (config := { decide := true }) [quadC, cfLin, miwaC, rC]

/-! ## The scaling data and the finishing lemma -/

/-- The level signs `(−1)^k`. -/
def lamD : Fin 5 → K := fun k ↦ (-1) ^ (k : ℕ)

theorem lamD_ne (k : Fin 5) : lamD k ≠ (0 : K) := by simp [lamD]

theorem scale_lo (v : Fin 8) :
    (-1 : K) * lamD (lvLo v) * segreVec 1 (-1) 1 v = ((M1P1M1S1.cZ v : ℤ) : K) := by
  fin_cases v <;> simp [lamD, lvLo, segreVec, M1P1M1S1.cZ] <;> norm_num

theorem scale_up (v : Fin 8) :
    (1 : K) * lamD (lvUp v) * segreVec 1 (-1) 1 v = ((M1P1M1S1.cZ v : ℤ) : K) := by
  fin_cases v <;> simp [lamD, lvUp, segreVec, M1P1M1S1.cZ] <;> norm_num

theorem rep_lo [Infinite K] {Q R : MvPolynomial (Fin 8) K} (hQ : PolyMA Q) (hR : PolyMA R)
    {μ0 : K × K × K × K} {c0 : K} (hrep : Q = C c0 * cubePull R fun _ ↦ μ0)
    (A B : Fin 5 → K × K × K × K) (c : K) :
    C c * cubePull (cubePull Q (loLift A)) (loLift B) =
      C (c * c0) * cubePull R (loLift fun k ↦ gmul μ0 (gmul (A k) (B k))) := by
  rw [cubePull_cubePull hQ, hrep, cubePull_C_mul, cubePull_cubePull hR, ← mul_assoc, ← C_mul]
  congr 2

theorem rep_up [Infinite K] {Q R : MvPolynomial (Fin 8) K} (hQ : PolyMA Q) (hR : PolyMA R)
    {μ0 : K × K × K × K} {c0 : K} (hrep : Q = C c0 * cubePull R fun _ ↦ μ0)
    (A B : Fin 5 → K × K × K × K) (c : K) :
    C c * cubePull (cubePull Q (upLift A)) (upLift B) =
      C (c * c0) * cubePull R (upLift fun k ↦ gmul μ0 (gmul (A k) (B k))) := by
  rw [cubePull_cubePull hQ, hrep, cubePull_C_mul, cubePull_cubePull hR, ← mul_assoc, ← C_mul]
  congr 2

/-- **The finishing lemma**: a stage-frame candidate `(Q ∘ mobL sc)` with the same table parameters as
the stage pair of `(Plo, Pup)` identifies `(Plo, Pup)`. -/
theorem finish [IsAlgClosed K] [CharZero K] {Plo Pup : MvPolynomial (Fin 8) K}
    (hN : PairNormN Plo Pup 1 (-1)) {s : Fin 5 → K}
    (hS : StageData M1P1M1S1.cZ (stageLo lamD (-1) s Plo) (stageUp lamD 1 s Pup))
    (hpiv : G5Piv 2 (stageLo lamD (-1) s Plo) (stageUp lamD 1 s Pup))
    {Q : MvPolynomial (Fin 8) K} (sc : Fin 5 → K) (hQ : PolyMA Q)
    (h0 : MvPolynomial.eval (fun _ ↦ (0 : K)) Q = 0) (hg : ∀ v, grad Q 0 v = (cZd v : K))
    (hI : GenericAgree (evalP Q))
    (hpivQ : G5Piv 2 (cubePull Q (loLift (mobL sc))) (cubePull Q (upLift (mobL sc))))
    (hpar : ∀ n ∈ [33, 66, 7], cfOf2 (stageLo lamD (-1) s Plo) (stageUp lamD 1 s Pup) n =
      cfOf2 (cubePull Q (loLift (mobL sc))) (cubePull Q (upLift (mobL sc))) n)
    (hrep : ∃ a : IrrRep K, T10Rep a ∧ ∃ μ0 : K × K × K × K, gdet μ0 ≠ 0 ∧ ∃ c0 : K, c0 ≠ 0 ∧
      Q = C c0 * cubePull (irrPoly a) fun _ ↦ μ0) :
    ∃ a : IrrRep K, T10Rep a ∧ ∃ μ : Fin 5 → K × K × K × K, (∀ k, gdet (μ k) ≠ 0) ∧
      ∃ c c' : K, c ≠ 0 ∧ c' ≠ 0 ∧ Plo = C c * cubePull (irrPoly a) (loLift μ) ∧
        Pup = C c' * cubePull (irrPoly a) (upLift μ) := by
  have hInf : Infinite K := IsAlgClosed.instInfinite
  have hC : StageData M1P1M1S1.cZ (cubePull Q (loLift (mobL sc))) (cubePull Q (upLift (mobL sc))) :=
    stageData_mob (stageData_diag hQ h0 hg hI) sc
  have t1 := stage_tables hS hpiv
  have t2 := stage_tables hC hpivQ
  have hag : ∀ T : Finset (Fin 8), T.card ≤ 3 →
      cf (stageLo lamD (-1) s Plo) T = cf (cubePull Q (loLift (mobL sc))) T ∧
      cf (stageUp lamD 1 s Pup) T = cf (cubePull Q (upLift (mobL sc))) T := fun T hT ↦
    cf_agree_of_params [33, 66, 7] table_vars hS hC t1.1 t2.1 hpar T hT
  obtain ⟨eL, eU⟩ := pair_transport pairKerHi hN lamD_ne s (c := -1) (c' := 1) (by norm_num)
    one_ne_zero hC.hl hC.hu hC.h0l hC.h0u hC.hT hag
  obtain ⟨a, ha, μ0, hμ0, c0, hc0, hrep⟩ := hrep
  have hR := polyMA_irrPoly a
  refine ⟨a, ha, fun k ↦ gmul μ0 (gmul (mobL sc k) (invL lamD s k)), fun k ↦ ?_,
    (-1)⁻¹ * c0, 1⁻¹ * c0, by simpa using hc0, by simpa using hc0, ?_, ?_⟩
  · rw [gdet_gmul, gdet_gmul]
    exact mul_ne_zero hμ0 (mul_ne_zero (gdet_mobL _ _) (gdet_invL lamD_ne _ _))
  · rw [eL]; exact rep_lo hQ hR hrep _ _ _
  · rw [eU]; exact rep_up hQ hR hrep _ _ _

/-! ## Identification of the candidates -/

theorem eval_cubePull_transl {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (t : K)
    (x : Fin 8 → K) :
    MvPolynomial.eval x (cubePull P fun _ ↦ ((1 : K), t, 0, 1)) =
      MvPolynomial.eval (fun i ↦ x i + t) P := by
  rw [eval_cubePull, homogC, eval_eq_sum_coeff hP]
  simp

theorem miwa_rep [Infinite K] {a : K} (ha : a ≠ 0) :
    quadQ a 0 = C a * cubePull (irrPoly (.hom (.miwa (-1 : K)))) fun _ ↦ ((1 : K), a⁻¹, 0, 1) := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [quadQ, map_mul, eval_C, eval_cubePull_transl (polyMA_irrPoly _), eval_quadCand]
  simp only [irrPoly, homDeclPoly, u0MiwaPoly, Fin.sum_univ_eight, map_add, map_sub, map_mul,
    eval_C, eval_X, cZd]
  simp
  field_simp
  ring

theorem edge_rep [Infinite K] [CharZero K] {b : K} (hb : b ≠ 0) :
    quadQ b b = C b * cubePull (irrPoly (.hom (.edge (1 : K)))) fun _ ↦ ((1 : K), (2 * b)⁻¹, 0, 1) := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [quadQ, map_mul, eval_C, eval_cubePull_transl (polyMA_irrPoly _), eval_quadCand]
  simp only [irrPoly, homDeclPoly, u0EdgeQuad, Fin.sum_univ_eight, map_add, map_sub, map_mul,
    eval_C, eval_X, cZd]
  simp
  field_simp
  ring

theorem odd_rep [IsAlgClosed K] [CharZero K] (σ : K) :
    ∃ a : IrrRep K, T10Rep a ∧ ∃ μ0 : K × K × K × K, gdet μ0 ≠ 0 ∧ ∃ c0 : K, c0 ≠ 0 ∧
      oddP cZd σ = C c0 * cubePull (irrPoly a) fun _ ↦ μ0 := by
  have : Infinite K := IsAlgClosed.instInfinite
  by_cases hσ : σ = 0
  · subst hσ
    have h1 : ((-1 : ℤ) : K) ≠ 0 := by norm_num
    have e := linP_eq_u0AffPoly (K := K) (cZ := cZd) (p := -1) (q := 1) (r := -1) (by norm_num)
      (by norm_num) (by norm_num) (by decide)
    refine ⟨.hom (.affine (-1) 1 (-1)), t10Rep_affine (by norm_num) one_ne_zero (by norm_num),
      (1, 0, 0, 1), by simp [gdet], 1, one_ne_zero, ?_⟩
    rw [oddP_zero, e, cubePull_id (polyMA_irrPoly _), C_1, one_mul]
    simp [irrPoly, homDeclPoly]
  · have h2σ : (2 : K) * σ ≠ 0 := mul_ne_zero two_ne_zero hσ
    refine ⟨.binom 7 1, ⟨⟨by decide, one_ne_zero⟩, fun γ h ↦ by cases h⟩, (σ, 1, -σ, 1), ?_,
      (2 * σ)⁻¹, inv_ne_zero h2σ, ?_⟩
    · simp only [gdet]; intro h; apply h2σ; linear_combination h
    · show _ = C _ * cubePull (binomialPoly 7 (1 : K)) _
      rw [← two_mul_oddP_eq_cubePull signOf_cZd σ, ← mul_assoc, ← C_mul, inv_mul_cancel₀ h2σ,
        C_1, one_mul]

theorem G5Piv_odd [Infinite K] (σ : K) :
    G5Piv 2 (cubePull (oddP cZd σ) (loLift (mobL (0 : Fin 5 → K))))
      (cubePull (oddP cZd σ) (upLift (mobL (0 : Fin 5 → K)))) := by
  have hP := polyMA_oddP cZd σ
  have h0 := eval_zero_oddP cZd σ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [cf_lo_mob hP h0 _ (by decide), cf_oddP]
    simp (config := { decide := true }) [oddCoef]
  · rw [cf_lo_mob hP h0 _ (by decide), cf_oddP]
    simp (config := { decide := true }) [oddCoef]
  · rw [cf_lo_mob hP h0 _ (by decide), cf_oddP]
    simp (config := { decide := true }) [oddCoef]
  · rw [cf_lo_mob hP h0 _ (by decide), cf_oddP]
    simp (config := { decide := true }) [oddCoef]
  · rw [cf_up_mob hP h0 _ (by decide), cf_oddP]
    simp (config := { decide := true }) [oddCoef]

theorem params_odd [Infinite K] (σ : K) :
    cfOf2 (cubePull (oddP cZd σ) (loLift (mobL (0 : Fin 5 → K))))
        (cubePull (oddP cZd σ) (upLift (mobL (0 : Fin 5 → K)))) 33 = 0 ∧
      cfOf2 (cubePull (oddP cZd σ) (loLift (mobL (0 : Fin 5 → K))))
        (cubePull (oddP cZd σ) (upLift (mobL (0 : Fin 5 → K)))) 66 = 0 ∧
      cfOf2 (cubePull (oddP cZd σ) (loLift (mobL (0 : Fin 5 → K))))
        (cubePull (oddP cZd σ) (upLift (mobL (0 : Fin 5 → K)))) 7 = -σ ^ 2 := by
  have hP := polyMA_oddP cZd σ
  have h0 := eval_zero_oddP cZd σ
  refine ⟨?_, ?_, ?_⟩
  · rw [cfOf2_lo_set _ _ (by norm_num) (T := {0, 5}) (by decide), cf_lo_mob hP h0 _ (by decide),
      cf_oddP]
    simp (config := { decide := true }) [oddCoef]
  · rw [cfOf2_lo_set _ _ (by norm_num) (T := {1, 6}) (by decide), cf_lo_mob hP h0 _ (by decide),
      cf_oddP]
    simp (config := { decide := true }) [oddCoef]
  · rw [cfOf2_lo_set _ _ (by norm_num) (T := {0, 1, 2}) (by decide), cf_lo_mob_gen,
      cfMV_of_zero (by intro v hv; simp), cf_oddP]
    simp (config := { decide := true }) [oddCoef, cZd]

theorem irr_quad_miwa [IsAlgClosed K] [CharZero K] {a : K} (ha : a ≠ 0) :
    IrrClass (quadQ a 0) := by
  have : quadQ a 0 = linP cZd + C a * miwaP := by simp [quadQ]
  rw [this]; exact irrClass_miwaCand ha

theorem irr_quad_edge [IsAlgClosed K] [CharZero K] {b : K} (hb : b ≠ 0) :
    IrrClass (quadQ b b) := by
  have : quadQ b b = linP cZd + C b * (miwaP + rP) := by simp only [quadQ]; ring
  rw [this]; exact irrClass_edgeCand hb

theorem ga_quad_miwa [Infinite K] {a : K} (ha : a ≠ 0) :
    GenericAgree (evalP (quadQ a 0)) := by
  have e : quadQ a 0 = linP cZd + C a * miwaP := by simp [quadQ]
  rw [e, miwaCand_eq ha]
  exact genericAgree_of_u0Family (k := .miwa) ⟨1 / a, a, -a, ha, neg_ne_zero.mpr ha, rfl⟩

theorem ga_quad_edge [Infinite K] {b : K} (hb : b ≠ 0) :
    GenericAgree (evalP (quadQ b b)) := by
  have e : quadQ b b = linP cZd + C b * (miwaP + rP) := by simp only [quadQ]; ring
  rw [e, edgeCand_eq hb]
  exact genericAgree_of_u0Family (k := .edge) ⟨b, 1, 1, 1 / b, hb, one_ne_zero, one_ne_zero, rfl⟩

/-! ## The cases -/

/-- `χ = (−1, 1, −1)`, i.e. `(p, q) = (1, −1)`. -/
theorem case_M1P1M1 [IsAlgClosed K] [CharZero K] {Plo Pup : MvPolynomial (Fin 8) K}
    (hN : PairNormN Plo Pup (1 : K) (-1)) :
    ∃ a : IrrRep K, T10Rep a ∧ ∃ μ : Fin 5 → K × K × K × K, (∀ k, gdet (μ k) ≠ 0) ∧
      ∃ c c' : K, c ≠ 0 ∧ c' ≠ 0 ∧ Plo = C c * cubePull (irrPoly a) (loLift μ) ∧
        Pup = C c' * cubePull (irrPoly a) (upLift μ) := by
  have hInf : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨s, hS, hpiv⟩ := stage_exists hN lamD (-1) 1 M1P1M1S1.cZ scale_lo scale_up (b := 2)
    (Or.inl rfl) (by decide) (by decide)
  obtain ⟨-, hmu, h1, h2⟩ := stage_tables hS hpiv
  set cv := cfOf2 (stageLo lamD (-1) s Plo) (stageUp lamD 1 s Pup) with hcv
  obtain ⟨r1, r2, r3⟩ := params_rel hmu h1 h2
  by_cases hxy : cv 33 = 0 ∧ cv 66 = 0
  · obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_eq_mul_self (-(cv 7))
    refine finish hN hS hpiv (Q := oddP cZd σ) 0 (polyMA_oddP _ _) (eval_zero_oddP _ _)
      (fun v ↦ by rw [grad_oddP])
      (genericAgree_oddP' (i := 7) (by decide) signOf_cZd (p := -1) (q := 1) (r := -1)
        (by norm_num) (by norm_num) (by norm_num) (by decide) σ)
      (G5Piv_odd σ) ?_ (odd_rep σ)
    obtain ⟨q1, q2, q3⟩ := params_odd (K := K) σ
    intro n hn
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
    rcases hn with rfl | rfl | rfl
    · exact hxy.1.trans q1.symm
    · exact hxy.2.trans q2.symm
    · rw [q3]
      show cv 7 = _
      linear_combination (-1 : K) * hσ
  · by_cases hx : cv 33 = 0
    · -- Miwa: `x = 0`, `y ≠ 0`, `w = 0`
      have hy : cv 66 ≠ 0 := fun hy ↦ hxy ⟨hx, hy⟩
      have hw0 : cv 7 = 0 := by
        rcases mul_eq_zero.mp r3 with h | h
        · exact h
        · rw [hx, zero_add] at h; exact absurd h hy
      have ha : -cv 66 ≠ 0 := neg_ne_zero.mpr hy
      have pq := params_quad (K := K) (-cv 66) 0
      refine finish hN hS hpiv (Q := quadQ (-cv 66) 0) (sc (-cv 66)) (polyMA_quadQ _ _)
        (eval_zero_quadQ _ _) (fun v ↦ congrFun (grad_quadQ _ _) v) (ga_quad_miwa ha)
        (G5Piv_quad _ _) ?_ ?_
      · intro n hn
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
        rcases hn with rfl | rfl | rfl
        · exact hx.trans pq.1.symm
        · exact (neg_neg (cv 66)).symm.trans pq.2.1.symm
        · exact hw0.trans pq.2.2.symm
      · exact ⟨.hom (.miwa (-1)), ⟨⟨neg_ne_zero.mpr one_ne_zero, Or.inl rfl⟩,
          fun γ h ↦ by cases h⟩, (1, (-cv 66)⁻¹, 0, 1), by simp [gdet], -cv 66, ha, miwa_rep ha⟩
    · -- edge: `x ≠ 0`, `x + y = 0`, `w = 0`
      have hxy0 : cv 33 + cv 66 = 0 := by
        rcases mul_eq_zero.mp r1 with h | h
        · exact absurd h hx
        · exact h
      have hw0 : cv 7 = 0 := by
        rcases mul_eq_zero.mp r2 with h | h
        · exact h
        · exact absurd h hx
      have pq := params_quad (K := K) (cv 33) (cv 33)
      refine finish hN hS hpiv (Q := quadQ (cv 33) (cv 33)) (sc (cv 33)) (polyMA_quadQ _ _)
        (eval_zero_quadQ _ _) (fun v ↦ congrFun (grad_quadQ _ _) v) (ga_quad_edge hx)
        (G5Piv_quad _ _) ?_ ?_
      · intro n hn
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
        rcases hn with rfl | rfl | rfl
        · exact pq.1.symm
        · exact (by linear_combination hxy0 : cv 66 = -cv 33).trans pq.2.1.symm
        · exact hw0.trans pq.2.2.symm
      · exact ⟨.hom (.edge 1), ⟨⟨one_ne_zero, Or.inr (Or.inl rfl)⟩, fun γ h ↦ by cases h⟩,
          (1, (2 * cv 33)⁻¹, 0, 1), by simp [gdet], cv 33, hx, edge_rep hx⟩

/-- **Theorem 10 (d)** (`K` algebraically closed of characteristic `0`). -/
theorem thm12PairD [IsAlgClosed K] [CharZero K] : Thm12PairD (K := K) := by
  intro Plo Pup p q hN ⟨hp, hq⟩
  subst hp; subst hq
  exact case_M1P1M1 hN

end

end IntegrableSystems.CubeType.O2Thm12PairD
