module

public import IntegrableSystems.Classification.CubeTypeO2ResidualRRegProp843
public import IntegrableSystems.Classification.CubeTypeO2ResidualRRegPairCons

/-!
# Edge type exclusion (`CubeTypeO2ResidualRRegEdge`)

Paper: `docs/conjectures/o2-jet-tower.md` §92 (Propositions 92.2, 92.3, Theorem 92.4).

Also provides the reversal symmetry `rev7` / `psRev` (`1 ↔ 3`, `4 ↔ 6` on `Fin 7`; `1 ↔ 4, 2 ↔ 3`
on the four directions) for formal pairs, reused both for `Edge6 → Edge4` here and for
`FaceR → FaceP` in `CubeTypeO2ResidualRRegFace`.

Main results:
* `formalPairCons_psRev`: reversal preserves formal pair consistency.
* `not_edge4`, `not_edge5`, `not_edge6`, `not_edge` (Theorem 92.4): an irreducible full-support
  multiaffine GA split rule with a regular level datum cannot have edge type `e ∈ {4, 5, 6}`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ResidualRReg

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2Residual
open IntegrableSystems.CubeType.O2PairTower
open IntegrableSystems.CubeType.O2ConjS1
open IntegrableSystems.CubeType.O2ConjSInfra (loIdx upIdx eval_aeval_subst)

noncomputable section

variable {K : Type*} [Field K]

/-! ## Reversal symmetry of formal pairs (`1 ↔ 3`, `4 ↔ 6`) -/

/-- Reversal permutation on `Fin 7`: swaps `1 ↔ 3` and `4 ↔ 6`, fixes `0, 2, 5`. -/
def rev7 : Fin 7 → Fin 7 := ![0, 3, 2, 1, 6, 5, 4]

/-- Reversal permutation on `Fin 11` (reversing the four directions `1 ↔ 4, 2 ↔ 3`). -/
def rev11 : Fin 11 → Fin 11 := ![0, 4, 3, 2, 1, 10, 9, 7, 8, 6, 5]

/-- Reversal permutation on `Fin 4`: `0 ↔ 3, 1 ↔ 2`. -/
def rev4 : Fin 4 → Fin 4 := ![3, 2, 1, 0]

theorem rev7_invol (i : Fin 7) : rev7 (rev7 i) = i := by fin_cases i <;> decide
theorem rev11_invol (i : Fin 11) : rev11 (rev11 i) = i := by fin_cases i <;> decide
theorem rev4_invol (i : Fin 4) : rev4 (rev4 i) = i := by fin_cases i <;> decide

theorem loIdx_rev (c : Fin 4) (i : Fin 7) :
    loIdx (rev4 c) (rev7 i) = rev11 (loIdx c i) := by
  fin_cases c <;> fin_cases i <;> decide

/-- Coefficientwise reversal of a formal power series in `PS 7 K`. -/
def psRev (f : PS 7 K) : PS 7 K :=
  PowerSeries.mk fun k => rename rev7 (PowerSeries.coeff k f)

/-- Coefficientwise `rename rev11` on `PS 11 K`. -/
private def psRev11 (g : PS 11 K) : PS 11 K :=
  PowerSeries.mk fun k => rename rev11 (PowerSeries.coeff k g)

private theorem psRev11_add (a b : PS 11 K) : psRev11 (a + b) = psRev11 a + psRev11 b := by
  refine PowerSeries.ext fun k => ?_; simp [psRev11]

private theorem psRev11_mul (a b : PS 11 K) : psRev11 (a * b) = psRev11 a * psRev11 b := by
  refine PowerSeries.ext fun k => ?_
  simp only [psRev11, PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_sum, map_mul]

private theorem psRev11_aeval (u : Fin 7 → PS 11 K) (p : MvPolynomial (Fin 7) K) :
    psRev11 (aeval u p) = aeval (fun i => psRev11 (u i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine PowerSeries.ext fun k => ?_
    simp only [psRev11, PowerSeries.coeff_mk, algHom_C]
    have hC : (algebraMap K (PS 11 K)) c = PowerSeries.C (C c) := by
      rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 11) K) (PS 11 K),
        PowerSeries.algebraMap_eq, algebraMap_eq]
    rw [hC]; cases k <;> simp
  | add p q hp hq => rw [map_add, map_add, psRev11_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, psRev11_mul, hp, aeval_X, aeval_X]

private theorem evalPS7_psRev (f : PS 7 K) (u : Fin 7 → PS 11 K) :
    evalPS7 (psRev f) (fun i => psRev11 (u (rev7 i))) = psRev11 (evalPS7 f u) := by
  refine PowerSeries.ext fun n => ?_
  simp only [evalPS7, psRev, psRev11, PowerSeries.coeff_mk, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [aeval_rename]
  have hcomp : (fun i => psRev11 (u (rev7 (rev7 i)))) = fun i => psRev11 (u i) := by
    funext i; rw [rev7_invol]
  change PowerSeries.coeff n (aeval (fun i => psRev11 (u (rev7 (rev7 i)))) (PowerSeries.coeff k f)) =
    rename rev11 (PowerSeries.coeff n (aeval u (PowerSeries.coeff k f)))
  rw [hcomp, ← psRev11_aeval]
  simp [psRev11]

theorem isFormalRule_psRev {f : PS 7 K} (hf : IsFormalRule f) : IsFormalRule (psRev f) := by
  refine ⟨?_, fun k => ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff, psRev, PowerSeries.coeff_mk,
      PowerSeries.coeff_zero_eq_constantCoeff, hf.1, map_zero]
  · rw [psRev, PowerSeries.coeff_mk]
    have hhom := hf.2 k
    rw [(PowerSeries.coeff k f).as_sum, map_sum]
    refine IsHomogeneous.sum _ _ _ fun d hd => ?_
    have hdeg : ∑ i : Fin 7, d i = k := by
      have := hhom (mem_support_iff.mp hd)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at this
      simpa using this
    rw [monomial_eq, map_mul, rename_C, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
    have hprod : (∏ i : Fin 7, rename rev7 ((X i : MvPolynomial (Fin 7) K) ^ d i)).IsHomogeneous
        (∑ i : Fin 7, d i) :=
      IsHomogeneous.prod Finset.univ _ (fun i => d i) fun i _ => by
        rw [map_pow, rename_X]
        simpa [mul_one] using (isHomogeneous_X K (rev7 i)).pow (d i)
    rw [hdeg] at hprod
    simpa [zero_add] using (isHomogeneous_C (Fin 7) ((PowerSeries.coeff k f).coeff d)).mul hprod

theorem formalPairCons_psRev {f_lo f_up : PS 7 K} (h : FormalPairCons f_lo f_up) :
    FormalPairCons (psRev f_lo) (psRev f_up) := by
  have hlow : ∀ c : Fin 4,
      lowPS (K := K) (rev4 c) = fun i => psRev11 (lowPS (K := K) c (rev7 i)) := by
    intro c; funext i
    refine PowerSeries.ext fun k => ?_
    simp only [lowPS, psRev11, PowerSeries.coeff_mk]
    cases k with
    | zero => simp
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
      cases m with
      | zero =>
        simp only [PowerSeries.coeff_zero_C, rename_X]
        congr 1; have := loIdx_rev c (rev7 i); rwa [rev7_invol] at this
      | succ m' => simp
  have hraw : ∀ (a : Fin 11),
      (PowerSeries.X * PowerSeries.C (X (rev11 a)) : PS 11 K) =
        psRev11 (PowerSeries.X * PowerSeries.C (X a)) := fun a => by
    refine PowerSeries.ext fun k => ?_
    simp only [psRev11, PowerSeries.coeff_mk]
    cases k with
    | zero => simp
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
      cases m <;> simp
  have hupIdx_rev : ∀ (l : Fin 4) (i : Fin 4),
      upIdx (rev4 l) (![0, 3, 2, 1] i) = rev11 (upIdx l i) := by
    intro l i; fin_cases l <;> fin_cases i <;> decide
  have hupLow_rev : ∀ (l : Fin 4) (s : Fin 3),
      upperLow (rev4 l) (![2, 1, 0] s) = rev4 (upperLow l s) := by
    intro l s; fin_cases l <;> fin_cases s <;> decide
  have hup : ∀ l : Fin 4,
      upPS (psRev f_lo) (rev4 l) = fun i => psRev11 (upPS f_lo l (rev7 i)) := by
    intro l; funext i
    fin_cases i
    · change PowerSeries.X * PowerSeries.C (X (upIdx (rev4 l) 0)) =
        psRev11 (PowerSeries.X * PowerSeries.C (X (upIdx l 0)))
      rw [show (0 : Fin 4) = ![0, 3, 2, 1] 0 from rfl, hupIdx_rev l 0]; exact hraw _
    · change PowerSeries.X * PowerSeries.C (X (upIdx (rev4 l) 1)) =
        psRev11 (PowerSeries.X * PowerSeries.C (X (upIdx l 3)))
      rw [show (1 : Fin 4) = ![0, 3, 2, 1] 3 from rfl, hupIdx_rev l 3]; exact hraw _
    · change PowerSeries.X * PowerSeries.C (X (upIdx (rev4 l) 2)) =
        psRev11 (PowerSeries.X * PowerSeries.C (X (upIdx l 2)))
      rw [show (2 : Fin 4) = ![0, 3, 2, 1] 2 from rfl, hupIdx_rev l 2]; exact hraw _
    · change PowerSeries.X * PowerSeries.C (X (upIdx (rev4 l) 3)) =
        psRev11 (PowerSeries.X * PowerSeries.C (X (upIdx l 1)))
      rw [show (3 : Fin 4) = ![0, 3, 2, 1] 1 from rfl, hupIdx_rev l 1]; exact hraw _
    · change evalPS7 (psRev f_lo) (lowPS (upperLow (rev4 l) 0)) =
        psRev11 (evalPS7 f_lo (lowPS (upperLow l 2)))
      rw [show (0 : Fin 3) = ![2, 1, 0] 2 from rfl, hupLow_rev l 2, hlow, evalPS7_psRev]
    · change evalPS7 (psRev f_lo) (lowPS (upperLow (rev4 l) 1)) =
        psRev11 (evalPS7 f_lo (lowPS (upperLow l 1)))
      have h1 : upperLow (rev4 l) 1 = rev4 (upperLow l 1) := hupLow_rev l 1
      rw [h1, hlow, evalPS7_psRev]
    · change evalPS7 (psRev f_lo) (lowPS (upperLow (rev4 l) 2)) =
        psRev11 (evalPS7 f_lo (lowPS (upperLow l 0)))
      rw [show (2 : Fin 3) = ![2, 1, 0] 0 from rfl, hupLow_rev l 0, hlow, evalPS7_psRev]
  have htop : ∀ l : Fin 4,
      topPS (psRev f_lo) (psRev f_up) (rev4 l) = psRev11 (topPS f_lo f_up l) := fun l => by
    unfold topPS
    rw [hup l, evalPS7_psRev]
  intro i j
  have hi := htop (rev4 i)
  have hj := htop (rev4 j)
  rw [rev4_invol] at hi hj
  rw [hi, hj, h (rev4 i) (rev4 j)]

theorem restrΛ_pderiv_psRev (v : Fin 7) (p : MvPolynomial (Fin 7) K) :
    restrΛ (pderiv (rev7 v) (rename rev7 p)) = restrΛ (pderiv v p) := by
  have hp : pderiv (rev7 v) (rename rev7 p) = rename rev7 (pderiv v p) := by
    rw [pderiv_rename_sum, Finset.sum_eq_single v]
    · simp
    · intro b _ hbv
      rw [ite_eq_right_iff]; intro h
      have := congrArg rev7 h; rw [rev7_invol, rev7_invol] at this; exact absurd this hbv
    · intro h; exact absurd (Finset.mem_univ v) h
  rw [hp]
  have hcomp : restrΛ.comp (rename rev7) = restrΛ (K := K) := by
    apply MvPolynomial.algHom_ext; intro i
    fin_cases i <;> simp [restrΛ, rev7]
  exact AlgHom.congr_fun hcomp (pderiv v p)

/-! ## Univariate shift-invariance helper (`CharZero K`) -/

/-- In characteristic zero, a polynomial `p ∈ K[X]` invariant under a nonzero shift `c ≠ 0`
(`p(t + c) = p(t)` for all `t`) is constant (`p(t) = p(0)` for all `t`). -/
theorem eval_eq_eval_zero_of_shift_invariant [CharZero K] {p : Polynomial K} {c : K} (hc : c ≠ 0)
    (hshift : ∀ t : K, p.eval (t + c) = p.eval t) : ∀ t : K, p.eval t = p.eval 0 := by
  classical
  have hroot : ∀ n : ℕ, (p - Polynomial.C (p.eval 0)).eval ((n : K) * c) = 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at ih ⊢
      rw [Nat.cast_succ, add_mul, one_mul, hshift, ih]
  have hzero : p - Polynomial.C (p.eval 0) = 0 := by
    by_contra hne
    have hcard : ∀ N : ℕ, N ≤ (p - Polynomial.C (p.eval 0)).roots.toFinset.card := by
      intro N
      have hsub : (Finset.range N).image (fun n : ℕ => (n : K) * c) ⊆
          (p - Polynomial.C (p.eval 0)).roots.toFinset := by
        intro x hx
        obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
        exact hroot n
      have hinj : Set.InjOn (fun n : ℕ => (n : K) * c) (Finset.range N : Set ℕ) := by
        intro a _ b _ hab
        exact Nat.cast_injective (mul_right_cancel₀ hc hab)
      have hle := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injOn hinj, Finset.card_range] at hle
    have := hcard ((p - Polynomial.C (p.eval 0)).roots.toFinset.card + 1)
    omega
  intro t
  have := congrArg (Polynomial.eval t) hzero
  simpa [sub_eq_zero] using this

/-! ## Consistency of edge-restricted pairs -/

/-- Every formal pair `(F_lo, F_up)` with `F_lo` depending only on `{0, 1, 2, 4}` and
`F_up` depending only on `{4}` is consistent. -/
theorem formalPairCons_edge4_restrict (f_lo f_up : PS 7 K) :
    FormalPairCons (psRestrictF {0, 1, 2, 4} f_lo) (psRestrictF {4} f_up) := by
  have hlow01 : evalPS7 (psRestrictF {0, 1, 2, 4} f_lo) (lowPS 0) =
      evalPS7 (psRestrictF {0, 1, 2, 4} f_lo) (lowPS 1) := by
    refine PowerSeries.ext fun n => ?_
    rw [evalPS7, evalPS7, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine congrArg (PowerSeries.coeff (R := MvPolynomial (Fin 11) K) n) ?_
    have hk : PowerSeries.coeff k (psRestrictF {0, 1, 2, 4} f_lo) =
        restrictF {0, 1, 2, 4} (PowerSeries.coeff k f_lo) := PowerSeries.coeff_mk _ _
    rw [hk]
    have hcomp : (aeval (lowPS (K := K) 0)).comp (restrictF (K := K) {0, 1, 2, 4}) =
        (aeval (lowPS (K := K) 1)).comp (restrictF (K := K) {0, 1, 2, 4}) := by
      apply MvPolynomial.algHom_ext; intro i
      fin_cases i <;> simp [restrictF, lowPS, loIdx]
    exact AlgHom.congr_fun hcomp (PowerSeries.coeff k f_lo)
  have htop_eq : ∀ l : Fin 4,
      topPS (psRestrictF {0, 1, 2, 4} f_lo) (psRestrictF {4} f_up) l =
        evalPS7 (psRestrictF {4} f_up)
          (fun _ => evalPS7 (psRestrictF {0, 1, 2, 4} f_lo) (lowPS 0)) := fun l => by
    refine PowerSeries.ext fun n => ?_
    dsimp only [topPS]
    rw [evalPS7, evalPS7, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine congrArg (PowerSeries.coeff (R := MvPolynomial (Fin 11) K) n) ?_
    have hk : PowerSeries.coeff k (psRestrictF {4} f_up) =
        restrictF {4} (PowerSeries.coeff k f_up) := PowerSeries.coeff_mk _ _
    rw [hk]
    have hcomp : (aeval (upPS (psRestrictF {0, 1, 2, 4} f_lo) l)).comp (restrictF (K := K) {4}) =
        (aeval (fun _ => evalPS7 (psRestrictF {0, 1, 2, 4} f_lo) (lowPS 0))).comp (restrictF (K := K) {4}) := by
      apply MvPolynomial.algHom_ext; intro i
      by_cases hi : i = 4
      · subst hi; simp only [AlgHom.comp_apply, restrictF, aeval_X, Finset.mem_singleton,
          ite_eq_left_iff.mpr (fun h => absurd rfl h)]
        fin_cases l <;> simp [upPS, upperLow, hlow01]
      · simp [restrictF, hi]
    exact AlgHom.congr_fun hcomp (PowerSeries.coeff k f_up)
  intro i j
  rw [htop_eq i, htop_eq j]

/-- Every formal pair `(F_lo, F_up)` with `F_lo` depending only on `{0, 1, 3, 5}` and
`F_up` depending only on `{5}` is consistent. -/
theorem formalPairCons_edge5_restrict (f_lo f_up : PS 7 K) :
    FormalPairCons (psRestrictF {0, 1, 3, 5} f_lo) (psRestrictF {5} f_up) := by
  have hlow12 : evalPS7 (psRestrictF {0, 1, 3, 5} f_lo) (lowPS 1) =
      evalPS7 (psRestrictF {0, 1, 3, 5} f_lo) (lowPS 2) := by
    refine PowerSeries.ext fun n => ?_
    rw [evalPS7, evalPS7, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine congrArg (PowerSeries.coeff (R := MvPolynomial (Fin 11) K) n) ?_
    have hk : PowerSeries.coeff k (psRestrictF {0, 1, 3, 5} f_lo) =
        restrictF {0, 1, 3, 5} (PowerSeries.coeff k f_lo) := PowerSeries.coeff_mk _ _
    rw [hk]
    have hcomp : (aeval (lowPS (K := K) 1)).comp (restrictF (K := K) {0, 1, 3, 5}) =
        (aeval (lowPS (K := K) 2)).comp (restrictF (K := K) {0, 1, 3, 5}) := by
      apply MvPolynomial.algHom_ext; intro i
      fin_cases i <;> simp [restrictF, lowPS, loIdx]
    exact AlgHom.congr_fun hcomp (PowerSeries.coeff k f_lo)
  have htop_eq : ∀ l : Fin 4,
      topPS (psRestrictF {0, 1, 3, 5} f_lo) (psRestrictF {5} f_up) l =
        evalPS7 (psRestrictF {5} f_up)
          (fun _ => evalPS7 (psRestrictF {0, 1, 3, 5} f_lo) (lowPS 1)) := fun l => by
    refine PowerSeries.ext fun n => ?_
    dsimp only [topPS]
    rw [evalPS7, evalPS7, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine congrArg (PowerSeries.coeff (R := MvPolynomial (Fin 11) K) n) ?_
    have hk : PowerSeries.coeff k (psRestrictF {5} f_up) =
        restrictF {5} (PowerSeries.coeff k f_up) := PowerSeries.coeff_mk _ _
    rw [hk]
    have hcomp : (aeval (upPS (psRestrictF {0, 1, 3, 5} f_lo) l)).comp (restrictF (K := K) {5}) =
        (aeval (fun _ => evalPS7 (psRestrictF {0, 1, 3, 5} f_lo) (lowPS 1))).comp (restrictF (K := K) {5}) := by
      apply MvPolynomial.algHom_ext; intro i
      by_cases hi : i = 5
      · subst hi; simp only [AlgHom.comp_apply, restrictF, aeval_X, Finset.mem_singleton,
          ite_eq_left_iff.mpr (fun h => absurd rfl h)]
        fin_cases l <;> simp [upPS, upperLow, hlow12]
      · simp [restrictF, hi]
    exact AlgHom.congr_fun hcomp (PowerSeries.coeff k f_up)
  intro i j
  rw [htop_eq i, htop_eq j]

/-! ## Helper: `IsFormalRule (psRestrictF F f)` -/

theorem isFormalRule_psRestrictF (F : Finset (Fin 7)) {f : PS 7 K} (hf : IsFormalRule f) :
    IsFormalRule (psRestrictF F f) := by
  refine ⟨?_, fun k => ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff, psRestrictF, PowerSeries.coeff_mk,
      PowerSeries.coeff_zero_eq_constantCoeff, hf.1, map_zero]
  · rw [psRestrictF, PowerSeries.coeff_mk]
    have hhom := hf.2 k
    intro d hd
    have hsupp : (restrictF F (PowerSeries.coeff k f)).support ⊆ (PowerSeries.coeff k f).support := by
      intro m hm
      rw [(PowerSeries.coeff k f).as_sum, map_sum] at hm
      obtain ⟨u, hu, hmu⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
      have hrm : restrictF F (monomial u ((PowerSeries.coeff k f).coeff u)) =
          if ∀ i ∈ u.support, i ∈ F then monomial u ((PowerSeries.coeff k f).coeff u) else 0 := by
        rw [monomial_eq, map_mul, algHom_C, algebraMap_eq,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
        by_cases hall : ∀ i ∈ u.support, i ∈ F
        · rw [ite_eq_left_iff.mpr (fun h => absurd hall h)]
          refine congrArg (C _ * ·) (Finset.prod_congr rfl fun i _ => ?_)
          by_cases hui : u i = 0
          · simp [hui]
          · have hiF : i ∈ F := hall i (Finsupp.mem_support_iff.mpr hui)
            rw [map_pow]; unfold restrictF; rw [aeval_X, ite_eq_left_iff.mpr (fun h => absurd hiF h)]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hall)]
          push Not at hall; obtain ⟨i, hi, hiF⟩ := hall
          have hui : u i ≠ 0 := Finsupp.mem_support_iff.mp hi
          have h0' : restrictF F ((X i : MvPolynomial (Fin 7) K) ^ u i) = 0 := by
            rw [map_pow]; unfold restrictF
            rw [aeval_X, ite_eq_right_iff.mpr (fun h => absurd h hiF), zero_pow hui]
          rw [Finset.prod_eq_zero (Finset.mem_univ i) h0', mul_zero]
      rw [hrm] at hmu
      split_ifs at hmu
      · rw [Finset.mem_singleton.mp (support_monomial_subset hmu)]; exact hu
      · rw [MvPolynomial.support_zero] at hmu; exact absurd hmu (Finset.notMem_empty _)
    exact hhom (mem_support_iff.mp (hsupp (mem_support_iff.mpr hd)))

/-- Helper: evaluating `aeval v p : Polynomial K` at `t : K` equals `eval (fun i => (v i).eval t) p`. -/
private theorem eval_aeval_poly {n : ℕ} (v : Fin n → Polynomial K) (p : MvPolynomial (Fin n) K) (t : K) :
    (aeval v p).eval t = eval (fun i => (v i).eval t) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => rw [map_add, Polynomial.eval_add, ha, hb, map_add]
  | mul_X a i ha => rw [map_mul, Polynomial.eval_mul, ha, map_mul, aeval_X, eval_X]

/-! ## Proposition 92.2: Edge `e = 4` kernel vanishing -/

/-- Helper: if a homogeneous polynomial `Q' ∈ K[X₀,…,X₆]` of degree `n ≥ 2` satisfies
`eval t Q' = eval ![0, (t 4 - t 5 + t 6 + β * (t 1 - t 2) - α * t 0) / β, 0, 0, t 4, t 4, 0] Q'`
(i.e. `Q' = ω(X₄, Θ)`), has `degreeOf 0 Q' ≤ 1`, `restrΛ (pderiv 0 Q') = 0`, and
`restrictF {4} Q' = 0`, with `α ≠ 0` and `β ≠ 0`, then `Q' = 0`. -/
private theorem edge4_Q'_zero_of_omega [CharZero K] {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) {Q' : MvPolynomial (Fin 7) K} (hQ'hom : Q'.IsHomogeneous n)
    (hQ'ma0 : Q'.degreeOf 0 ≤ 1)
    (hQ'axis : restrictF {4} Q' = 0)
    (hQ'Λ0 : restrΛ (pderiv 0 Q') = 0)
    (hω : ∀ t : Fin 7 → K, eval t Q' =
      eval ![0, (t 4 - t 5 + t 6 + β * (t 1 - t 2) - α * t 0) / β, 0, 0, t 4, t 4, 0] Q') :
    Q' = 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  -- Define `ω : MvPolynomial (Fin 2) K` by `ω(Y, θ) = Q'(0, θ/β, 0, 0, Y, Y, 0)`.
  let ω : MvPolynomial (Fin 2) K := aeval ![0, C β⁻¹ * X 1, 0, 0, X 0, X 0, 0] Q'
  have hω_eval : ∀ y θ : K, eval ![y, θ] ω = eval ![0, θ / β, 0, 0, y, y, 0] Q' := fun y θ => by
    dsimp only [ω]; rw [eval_aeval_subst]
    congr 2; funext i; fin_cases i <;> simp [div_eq_mul_inv, mul_comm]
  have hω_hom : ω.IsHomogeneous n := by
    have hlin : ∀ i : Fin 7, ((![0, C β⁻¹ * X 1, 0, 0, X 0, X 0, 0] : Fin 7 → MvPolynomial (Fin 2) K) i).IsHomogeneous 1 := by
      intro i; fin_cases i
      · exact isHomogeneous_zero _ _ _
      · simpa [zero_add] using (isHomogeneous_C (Fin 2) β⁻¹).mul (isHomogeneous_X K (1 : Fin 2))
      · exact isHomogeneous_zero _ _ _
      · exact isHomogeneous_zero _ _ _
      · exact isHomogeneous_X _ _
      · exact isHomogeneous_X _ _
      · exact isHomogeneous_zero _ _ _
    dsimp only [ω]
    rw [Q'.as_sum, map_sum]
    refine IsHomogeneous.sum _ _ _ fun d hd => ?_
    have hdeg : ∑ i : Fin 7, d i = n := by
      have := hQ'hom (mem_support_iff.mp hd)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at this
      simpa using this
    rw [monomial_eq, map_mul, algHom_C, algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
    have hprod : (∏ i : Fin 7, aeval (![0, C β⁻¹ * X 1, 0, 0, X 0, X 0, 0] : Fin 7 → MvPolynomial (Fin 2) K)
        ((X i : MvPolynomial (Fin 7) K) ^ d i)).IsHomogeneous (∑ i : Fin 7, d i) :=
      IsHomogeneous.prod Finset.univ _ (fun i => d i) fun i _ => by
        rw [map_pow, aeval_X]; simpa [mul_one] using (hlin i).pow (d i)
    rw [hdeg] at hprod
    simpa [zero_add] using (isHomogeneous_C (Fin 2) (Q'.coeff d)).mul hprod
  -- Show `ω.degreeOf 1 ≤ 1` using `hQ'ma0` (`Q'.degreeOf 0 ≤ 1`)!
  let Θ : MvPolynomial (Fin 7) K := X 4 - X 5 + X 6 + C β * (X 1 - X 2) - C α * X 0
  have hQ'_eq : Q' = aeval ![X 4, Θ] ω := by
    refine MvPolynomial.funext fun t => ?_
    rw [eval_aeval_subst, hω t, ← hω_eval]
    congr 2; funext i; fin_cases i <;> simp [Θ]
  have hω_deg1 : ω.degreeOf 1 ≤ 1 := by
    let p : Polynomial K := aeval ![1, Polynomial.X] ω
    let q : Polynomial K := aeval ![Polynomial.X, 0, 0, 0, 1, 0, 0] Q'
    have hq_deg : q.natDegree ≤ 1 := by
      dsimp only [q]
      rw [Q'.as_sum, map_sum]
      refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun d hd => ?_)
      dsimp only [Function.comp_apply]
      rw [monomial_eq, map_mul, algHom_C, Polynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
      have hterm : ∀ i : Fin 7,
          aeval (![Polynomial.X, 0, 0, 0, 1, 0, 0] : Fin 7 → Polynomial K) ((X i : MvPolynomial (Fin 7) K) ^ d i) =
            if i = 0 then Polynomial.X ^ d 0 else if i = 4 then 1 else (0 : Polynomial K) ^ d i := fun i => by
        rw [map_pow, aeval_X]; fin_cases i <;> simp
      simp_rw [hterm]
      by_cases hother : ∀ i : Fin 7, i ≠ 0 → i ≠ 4 → d i = 0
      · have hprod_eq : ∏ i : Fin 7, (if i = 0 then Polynomial.X ^ d 0 else if i = 4 then (1 : Polynomial K) else 0 ^ d i) =
            Polynomial.X ^ d 0 := by
          rw [Fin.prod_univ_seven]
          simp [hother 1 (by decide) (by decide), hother 2 (by decide) (by decide),
            hother 3 (by decide) (by decide), hother 5 (by decide) (by decide),
            hother 6 (by decide) (by decide)]
        rw [hprod_eq]
        have hd0 : d 0 ≤ 1 := (monomial_le_degreeOf 0 hd).trans hQ'ma0
        exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le _).trans hd0)
      · push Not at hother
        obtain ⟨i, hi0, hi4, hdi⟩ := hother
        have hz : (if i = 0 then Polynomial.X ^ d 0 else if i = 4 then (1 : Polynomial K) else (0 : Polynomial K) ^ d i) = 0 := by
          rw [ite_eq_right_iff.mpr (fun h => absurd h hi0),
            ite_eq_right_iff.mpr (fun h => absurd h hi4), zero_pow hdi]
        rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero, Polynomial.natDegree_zero]
        exact Nat.zero_le 1
    have hpq : p.comp (Polynomial.C 1 - Polynomial.C α * Polynomial.X) = q := by
      refine Polynomial.funext fun t => ?_
      rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_C, Polynomial.eval_X]
      dsimp only [p, q]
      rw [eval_aeval_poly, eval_aeval_poly]
      conv_rhs => rw [hQ'_eq, eval_aeval_subst]
      congr 2; funext i; fin_cases i <;> simp [Θ]
    have hp_deg : p.natDegree ≤ 1 := by
      have hlin_deg : (Polynomial.C 1 - Polynomial.C α * Polynomial.X).natDegree = 1 := by
        have h1 : Polynomial.C 1 - Polynomial.C α * Polynomial.X =
            Polynomial.C (-α) * Polynomial.X + Polynomial.C 1 := by rw [map_neg]; ring
        rw [h1, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_C_mul_X (-α) (neg_ne_zero.mpr hα)
        · rw [Polynomial.natDegree_C_mul_X (-α) (neg_ne_zero.mpr hα), Polynomial.natDegree_C]; omega
      have hcomp_deg := Polynomial.natDegree_comp (p := p) (q := Polynomial.C 1 - Polynomial.C α * Polynomial.X)
      rw [hpq, hlin_deg, mul_one] at hcomp_deg
      omega
    rw [degreeOf_le_iff]
    intro d hd
    have hdeg_d : d 0 + d 1 = n := by
      have := hω_hom (mem_support_iff.mp hd)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at this
      simpa [Fin.sum_univ_two] using this
    have hp_coeff : p.coeff (d 1) = ω.coeff d := by
      dsimp only [p]
      rw [ω.as_sum, map_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single d]
      · rw [monomial_eq, map_mul, algHom_C, Polynomial.algebraMap_eq,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_two, map_mul, map_pow, map_pow, aeval_X, aeval_X]
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro u hu hud
        have hdeg_u : u 0 + u 1 = n := by
          have := hω_hom (mem_support_iff.mp hu)
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at this
          simpa [Fin.sum_univ_two] using this
        have hu1_ne : u 1 ≠ d 1 := fun heq => hud (by ext i; fin_cases i <;> simp <;> omega)
        rw [monomial_eq, map_mul, algHom_C, Polynomial.algebraMap_eq,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_two, map_mul, map_pow, map_pow, aeval_X, aeval_X]
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hu1_ne.symm]
      · intro h; exact absurd hd h
    have hle : d 1 ≤ p.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hp_coeff]; exact mem_support_iff.mp hd)
    omega
  let d0 : Fin 2 →₀ ℕ := Finsupp.single 0 n
  let d1 : Fin 2 →₀ ℕ := Finsupp.single 0 (n - 1) + Finsupp.single 1 1
  have hω_form : ω = C (ω.coeff d0) * X 0 ^ n + C (ω.coeff d1) * X 0 ^ (n - 1) * X 1 := by
    ext m
    rw [MvPolynomial.coeff_add, coeff_C_mul, mul_assoc, coeff_C_mul]
    by_cases hm0 : m = d0
    · subst hm0
      have hne : d0 ≠ d1 := fun h => by
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp [d0, d1] at this
      have hc1 : (X 0 ^ n : MvPolynomial (Fin 2) K).coeff d0 = 1 := by
        rw [X_pow_eq_monomial, coeff_monomial]; simp [d0]
      have hc2 : (X 0 ^ (n - 1) * X 1 : MvPolynomial (Fin 2) K).coeff d0 = 0 := by
        rw [X_pow_eq_monomial, show (X 1 : MvPolynomial (Fin 2) K) = monomial (Finsupp.single 1 1) 1 from rfl,
          monomial_mul, mul_one, coeff_monomial, ite_eq_right_iff.mpr (fun h => absurd h.symm hne)]
      rw [hc1, hc2, mul_one, mul_zero, add_zero]
    · by_cases hm1 : m = d1
      · subst hm1
        have hne : d0 ≠ d1 := fun h => by
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp [d0, d1] at this
        have hc1 : (X 0 ^ n : MvPolynomial (Fin 2) K).coeff d1 = 0 := by
          rw [X_pow_eq_monomial, coeff_monomial, ite_eq_right_iff.mpr (fun h => absurd h hne)]
        have hc2 : (X 0 ^ (n - 1) * X 1 : MvPolynomial (Fin 2) K).coeff d1 = 1 := by
          rw [X_pow_eq_monomial, show (X 1 : MvPolynomial (Fin 2) K) = monomial (Finsupp.single 1 1) 1 from rfl,
            monomial_mul, mul_one, coeff_monomial]; simp [d1]
        rw [hc1, hc2, mul_zero, mul_one, zero_add]
      · have hc1 : (X 0 ^ n : MvPolynomial (Fin 2) K).coeff m = 0 := by
          rw [X_pow_eq_monomial, coeff_monomial, ite_eq_right_iff.mpr (fun h => absurd h.symm hm0)]
        have hc2 : (X 0 ^ (n - 1) * X 1 : MvPolynomial (Fin 2) K).coeff m = 0 := by
          rw [X_pow_eq_monomial, show (X 1 : MvPolynomial (Fin 2) K) = monomial (Finsupp.single 1 1) 1 from rfl,
            monomial_mul, mul_one, coeff_monomial, ite_eq_right_iff.mpr (fun h => absurd h.symm hm1)]
        rw [hc1, hc2, mul_zero, mul_zero, add_zero]
        by_contra hne
        have hdeg_m : m 0 + m 1 = n := by
          have := hω_hom hne
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at this
          simpa [Fin.sum_univ_two] using this
        have hm1_le : m 1 ≤ 1 := (monomial_le_degreeOf 1 (mem_support_iff.mpr hne)).trans hω_deg1
        have : m 1 = 0 ∨ m 1 = 1 := by omega
        rcases this with h0' | h1'
        · exact hm0 (by ext i; fin_cases i <;> simp [d0] <;> omega)
        · exact hm1 (by ext i; fin_cases i <;> simp [d1] <;> omega)
  -- Plug `hω_form` into `hQ'_eq`!
  rw [hω_form, map_add, map_mul, map_mul, map_mul, map_pow, map_pow, algHom_C, algHom_C,
    algebraMap_eq, aeval_X, aeval_X] at hQ'_eq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hQ'_eq
  -- Use `restrΛ (pderiv 0 Q') = 0` to kill `ω.coeff d1`!
  have hd1_zero : ω.coeff d1 = 0 := by
    have hp0 := congrArg (fun p => eval ![0, 0, 1] (restrΛ (pderiv 0 p))) hQ'_eq
    rw [hQ'Λ0, map_zero] at hp0
    have hpd : pderiv 0 (C (ω.coeff d0) * X 4 ^ n + C (ω.coeff d1) * X 4 ^ (n - 1) * Θ) =
        C (-(α * ω.coeff d1)) * X 4 ^ (n - 1) := by
      have hX4 : ∀ m : ℕ, pderiv 0 ((X 4 : MvPolynomial (Fin 7) K) ^ m) = 0 := fun m =>
        pderiv_eq_zero_of_notMem_vars (fun h => by
          have := vars_pow _ m h; rw [vars_X, Finset.mem_singleton] at this; exact absurd this (by decide))
      rw [map_add, pderiv_C_mul, hX4 n, mul_zero, zero_add, mul_assoc, pderiv_C_mul, pderiv_mul,
        hX4 (n - 1), zero_mul, zero_add]
      have hΘ0 : pderiv 0 Θ = -C α := by
        dsimp only [Θ]
        simp [map_sub, map_add, pderiv_C_mul, pderiv_X_of_ne]
      rw [hΘ0, map_neg, map_mul]; ring
    rw [hpd] at hp0
    simp only [restrΛ, eval_aeval_subst, map_mul, map_pow, eval_C, eval_X, one_pow, mul_one] at hp0
    have : -(α * ω.coeff d1) = 0 := by simpa using hp0.symm
    exact (mul_eq_zero.mp (neg_eq_zero.mp this)).resolve_left hα
  -- Now `Q' = C (ω.coeff d0) * X 4 ^ n`; use `restrictF {4} Q' = 0` to kill `ω.coeff d0`!
  rw [hd1_zero, map_zero, zero_mul, zero_mul, add_zero] at hQ'_eq
  have hd0_zero : ω.coeff d0 = 0 := by
    have hax := congrArg (fun p => eval (fun _ => (1 : K)) (restrictF {4} p)) hQ'_eq
    rw [hQ'axis, map_zero] at hax
    simp only [restrictF, map_mul, map_pow, algHom_C, algebraMap_eq, aeval_X,
      Finset.mem_singleton, ite_true, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one] at hax
    exact hax.symm
  rw [hQ'_eq, hd0_zero, map_zero, zero_mul]

private theorem pderiv_aeval_zero {K : Type*} [CommRing K] {σ τ : Type*} [DecidableEq τ]
    (j : τ) (f : σ → MvPolynomial τ K) (hf : ∀ i, pderiv j (f i) = 0)
    (q : MvPolynomial σ K) : pderiv j (aeval f q) = 0 := by
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | mul_X a i ha => rw [map_mul, pderiv_mul, ha, aeval_X, hf i, mul_zero, zero_mul, add_zero]

private theorem pderiv_aeval_fin3 {K : Type*} [CommRing K] (j : Fin 7) (k : Fin 3)
    (f : Fin 3 → MvPolynomial (Fin 7) K)
    (hfk : f k = X j) (hfne : ∀ i : Fin 3, i ≠ k → pderiv j (f i) = 0)
    (q : MvPolynomial (Fin 3) K) :
    pderiv j (aeval f q) = aeval f (pderiv k q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | mul_X a i ha =>
    rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, ha, aeval_X, pderiv_X]
    by_cases hik : i = k
    · subst hik; simp [hfk, pderiv_X_self]
    · simp [hik, hfne i hik]

set_option maxHeartbeats 600000 in
/-- **Proposition 92.2 (rigidity half, `e = 4`)**: if `(Q, Q')` of degree `n ≥ 2` lies in the
edge-4 formal pair kernel, `restrictF {0, 1, 2, 4} Q = 0`, `restrictF {4} Q' = 0`, `Q'` is
multiaffine in `v ≠ 4`, `restrΛ (pderiv 0 Q') = 0`, and when `α = 0` also
`restrΛ (pderiv 1 Q') = restrΛ (pderiv 2 Q') = 0`, then `Q = 0 ∧ Q' = 0`. -/
theorem edge4_kernel_zero [CharZero K] {α β β' : K} (hβ : β ≠ 0) (hβ' : β' ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) {Q Q' : MvPolynomial (Fin 7) K}
    (hQ'hom : Q'.IsHomogeneous n)
    (hQres : restrictF {0, 1, 2, 4} Q = 0)
    (hQ'res : restrictF {4} Q' = 0)
    (hQ'ma : ∀ v : Fin 7, v ≠ 4 → Q'.degreeOf v ≤ 1)
    (hQ'Λ0 : restrΛ (pderiv 0 Q') = 0)
    (hQ'Λ12 : α = 0 → restrΛ (pderiv 1 Q') = 0 ∧ restrΛ (pderiv 2 Q') = 0)
    (hkern : ∀ i j : Fin 4,
      pairLinOp (C α * (X 1 - X 2) + C β * X 4) (Pi.single 4 β') Q Q' i =
      pairLinOp (C α * (X 1 - X 2) + C β * X 4) (Pi.single 4 β') Q Q' j) :
    Q = 0 ∧ Q' = 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  classical
  set ℓ : MvPolynomial (Fin 7) K := C α * (X 1 - X 2) + C β * X 4
  have hQ'_01 : aeval (upLin ℓ 0) Q' = aeval (upLin ℓ 1) Q' := by
    have h := hkern 0 1
    unfold pairLinOp at h
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (5 : Fin 7) ≠ 4),
      Pi.single_eq_of_ne (by decide : (6 : Fin 7) ≠ 4), map_zero, zero_mul, add_zero,
      upperLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h
    exact add_right_cancel h
  have hQ'_02 : aeval (upLin ℓ 0) Q' = aeval (upLin ℓ 2) Q' := by
    have h := hkern 0 2
    unfold pairLinOp at h
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (5 : Fin 7) ≠ 4),
      Pi.single_eq_of_ne (by decide : (6 : Fin 7) ≠ 4), map_zero, zero_mul, add_zero,
      upperLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h
    exact add_right_cancel h
  have hE30 : aeval (upLin ℓ 3) Q' - aeval (upLin ℓ 0) Q' =
      C β' * (aeval (fun i : Fin 7 => (X (loIdx 0 i) : MvPolynomial (Fin 11) K)) Q -
        aeval (fun i : Fin 7 => (X (loIdx 1 i) : MvPolynomial (Fin 11) K)) Q) := by
    have h := hkern 3 0
    unfold pairLinOp at h
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (5 : Fin 7) ≠ 4),
      Pi.single_eq_of_ne (by decide : (6 : Fin 7) ≠ 4), map_zero, zero_mul, add_zero,
      show upperLow 3 0 = 1 from rfl, show upperLow 0 0 = 0 from rfl] at h
    linear_combination h
  -- Helper: once `Q' = 0`, `hE30` immediately forces `Q = 0`!
  have hQ_of_Q' : Q' = 0 → Q = 0 := by
    intro hQ'0
    rw [hQ'0, map_zero, map_zero, sub_self] at hE30
    have hQ01 : aeval (fun i : Fin 7 => (X (loIdx 0 i) : MvPolynomial (Fin 11) K)) Q =
        aeval (fun i : Fin 7 => (X (loIdx 1 i) : MvPolynomial (Fin 11) K)) Q :=
      sub_eq_zero.mp ((mul_eq_zero.mp hE30.symm).resolve_left (C_ne_zero.mpr hβ'))
    refine MvPolynomial.funext fun t => ?_
    rw [map_zero]
    -- Evaluate `hQ01` at `z = ![t 0, t 1, t 2, t 3, 0, t 4, t 5, 0, t 6, 0, 0]`!
    have hev := congrArg (MvPolynomial.eval ![t 0, t 1, t 2, t 3, 0, t 4, t 5, 0, t 6, 0, 0]) hQ01
    rw [eval_aeval_subst, eval_aeval_subst] at hev
    have h0 : (fun i : Fin 7 => eval ![t 0, t 1, t 2, t 3, 0, t 4, t 5, 0, t 6, 0, 0]
        (X (loIdx 0 i) : MvPolynomial (Fin 11) K)) = t := by
      funext i; fin_cases i <;> simp [loIdx]
    have h1 : (fun i : Fin 7 => eval ![t 0, t 1, t 2, t 3, 0, t 4, t 5, 0, t 6, 0, 0]
        (X (loIdx 1 i) : MvPolynomial (Fin 11) K)) =
        fun i : Fin 7 => eval t (if i ∈ ({0, 1, 2, 4} : Finset (Fin 7)) then (X i : MvPolynomial (Fin 7) K) else 0) := by
      funext i; fin_cases i <;> simp [loIdx]
    rw [h0, h1, ← eval_aeval_subst] at hev
    change eval t Q = eval t (restrictF {0, 1, 2, 4} Q) at hev
    rw [hev, hQres, map_zero]
  -- Helper: evaluate `aeval (upLin ℓ l) Q'` at `z : Fin 11 → K`
  have hev_up : ∀ (l : Fin 4) (z : Fin 11 → K),
      eval z (aeval (upLin ℓ l) Q') = eval (fun i => eval z (upLin ℓ l i)) Q' := fun l z =>
    eval_aeval_subst _ _ _
  -- Split into `α ≠ 0` and `α = 0`!
  by_cases hα : α = 0
  · -- **Subcase `α = 0`**: `ℓ = β X₄`
    have hℓ0 : ℓ = C β * X 4 := by dsimp only [ℓ]; rw [hα, map_zero, zero_mul, zero_add]
    have hQ'0 : Q' = 0 := by
      -- Step 1: from `hQ'_01` at `x₂ = x₂₃ = x₂₄ = 0`, `Q'(up_0) = Q'(0, x₁₂, 0, 0, β x₁₂, β x₁₂, 0)`!
      have hψ : ∀ z : Fin 11 → K,
          eval z (aeval (upLin ℓ 0) Q') =
            eval ![0, z 5, 0, 0, β * z 5, β * z 5, 0] Q' := by
        intro z
        let z' : Fin 11 → K := ![z 0, z 1, 0, z 3, z 4, z 5, z 6, z 7, 0, 0, z 10]
        have heq0 : eval z (aeval (upLin ℓ 0) Q') = eval z' (aeval (upLin ℓ 0) Q') := by
          rw [hev_up, hev_up]; congr 2; funext i
          fin_cases i <;> simp [upLin, linLow, hℓ0, upIdx, upperLow, loIdx, z']
        rw [heq0, hQ'_01, hev_up]
        congr 2; funext i
        fin_cases i <;> simp [upLin, linLow, hℓ0, upIdx, upperLow, loIdx, z']
      -- Step 2: from `hE30` with `x = x₁ = x₂ = x₄ = 0`, `Q(0, 0, 0, x₃, Y₁, Y₂, Y₃)` is free of `x₃`!
      have hQ_free3 : ∀ x₃ y₁ y₂ y₃ : K,
          eval ![0, 0, 0, x₃, y₁, y₂, y₃] Q = eval ![0, 0, 0, 0, y₁, y₂, y₃] Q := by
        intro x₃ y₁ y₂ y₃
        have hev : ∀ s : K,
            eval ![0, 0, 0, 0, β * y₁, β * y₂, β * y₃] Q' -
              eval ![0, y₁, 0, 0, β * y₁, β * y₁, 0] Q' =
            β' * (eval ![0, 0, 0, s, y₁, y₂, y₃] Q - eval ![0, 0, 0, 0, y₁, 0, 0] Q) := fun s => by
          have h := congrArg (MvPolynomial.eval ![0, 0, 0, s, 0, y₁, y₂, 0, y₃, 0, 0]) hE30
          rw [map_sub, hψ, hev_up, map_mul, eval_C, map_sub, eval_aeval_subst, eval_aeval_subst] at h
          have hu3 : (fun i : Fin 7 => eval ![0, 0, 0, s, 0, y₁, y₂, 0, y₃, 0, 0] (upLin ℓ 3 i)) =
              ![0, 0, 0, 0, β * y₁, β * y₂, β * y₃] := by
            funext i; fin_cases i <;> simp [upLin, linLow, hℓ0, upIdx, upperLow, loIdx]
          have hl0 : (fun i : Fin 7 => eval ![0, 0, 0, s, 0, y₁, y₂, 0, y₃, 0, 0] (X (loIdx 0 i) : MvPolynomial (Fin 11) K)) =
              ![0, 0, 0, s, y₁, y₂, y₃] := by funext i; fin_cases i <;> simp [loIdx]
          have hl1 : (fun i : Fin 7 => eval ![0, 0, 0, s, 0, y₁, y₂, 0, y₃, 0, 0] (X (loIdx 1 i) : MvPolynomial (Fin 11) K)) =
              ![0, 0, 0, 0, y₁, 0, 0] := by funext i; fin_cases i <;> simp [loIdx]
          rw [hu3, hl0, hl1] at h
          simpa using h
        have hdiff := (hev x₃).symm.trans (hev 0)
        have h1 := mul_left_cancel₀ hβ' hdiff
        linear_combination h1
      -- Step 3: express `Q'` via `H(Y₁, Y₂, Y₃) = β' * (Q(0,0,0,0,Y₁,Y₂,Y₃) - Q(0,0,0,0,Y₁,0,0))`!
      obtain ⟨H, hH_eval⟩ : ∃ H : MvPolynomial (Fin 3) K, ∀ y₁ y₂ y₃ : K,
          eval ![y₁, y₂, y₃] H =
            β' * (eval ![0, 0, 0, 0, y₁, y₂, y₃] Q - eval ![0, 0, 0, 0, y₁, 0, 0] Q) :=
        ⟨C β' * (aeval ![0, 0, 0, 0, X 0, X 1, X 2] Q - aeval ![0, 0, 0, 0, X 0, 0, 0] Q),
         fun y₁ y₂ y₃ => by
          rw [map_mul, eval_C, map_sub, eval_aeval_subst, eval_aeval_subst]
          congr 1; congr 1
          · congr 2; funext i; fin_cases i <;> simp
          · congr 2; funext i; fin_cases i <;> simp⟩
      have hQ'_H : Q' = aeval ![C β⁻¹ * X 4, C β⁻¹ * X 5, C β⁻¹ * X 6] H -
          aeval ![C β⁻¹ * X 4, X 1, X 2] H := by
        refine MvPolynomial.funext fun t => ?_
        rw [map_sub, eval_aeval_subst, eval_aeval_subst]
        have ha1 : (fun i : Fin 3 => eval t (![C β⁻¹ * X 4, C β⁻¹ * X 5, C β⁻¹ * X 6] i)) =
            ![t 4 / β, t 5 / β, t 6 / β] := by
          funext i; fin_cases i <;> simp [div_eq_mul_inv, mul_comm]
        have ha2 : (fun i : Fin 3 => eval t (![C β⁻¹ * X 4, X 1, X 2] i)) = ![t 4 / β, t 1, t 2] := by
          funext i; fin_cases i <;> simp [div_eq_mul_inv, mul_comm]
        rw [ha1, ha2, hH_eval, hH_eval]
        -- Evaluate `hE30` at `z = ![0, 0, 0, 0, t 0, t 4 / β, t 5 / β, t 1, t 6 / β, t 2, t 3]`
        have h := congrArg (MvPolynomial.eval ![0, 0, 0, 0, t 0, t 4 / β, t 5 / β, t 1, t 6 / β, t 2, t 3]) hE30
        rw [map_sub, hψ, hev_up, map_mul, eval_C, map_sub, eval_aeval_subst, eval_aeval_subst] at h
        have hu3 : (fun i : Fin 7 => eval ![0, 0, 0, 0, t 0, t 4 / β, t 5 / β, t 1, t 6 / β, t 2, t 3] (upLin ℓ 3 i)) = t := by
          funext i; fin_cases i <;> simp [upLin, linLow, hℓ0, upIdx, upperLow, loIdx, mul_div_cancel₀ _ hβ]
        have hl0 : (fun i : Fin 7 => eval ![0, 0, 0, 0, t 0, t 4 / β, t 5 / β, t 1, t 6 / β, t 2, t 3] (X (loIdx 0 i) : MvPolynomial (Fin 11) K)) =
            ![0, 0, 0, 0, t 4 / β, t 5 / β, t 6 / β] := by funext i; fin_cases i <;> simp [loIdx]
        have hl1 : (fun i : Fin 7 => eval ![0, 0, 0, 0, t 0, t 4 / β, t 5 / β, t 1, t 6 / β, t 2, t 3] (X (loIdx 1 i) : MvPolynomial (Fin 11) K)) =
            ![0, 0, 0, t 0, t 4 / β, t 1, t 2] := by funext i; fin_cases i <;> simp [loIdx]
        rw [hu3, hl0, hl1, hQ_free3 (t 0)] at h
        -- Also `eval ![0, t 4 / β, 0, 0, t 4, t 4, 0] Q'` cancels because `Q'` vanishes on the `X₄`-axis!
        -- Wait: evaluate `h` at `t = ![0, 0, 0, 0, t 4, 0, 0]` to show `ψ(t 4 / β) = 0`!
        have hψ0 : eval ![0, t 4 / β, 0, 0, β * (t 4 / β), β * (t 4 / β), 0] Q' = 0 := by
          have h0 := congrArg (MvPolynomial.eval ![0, 0, 0, 0, 0, t 4 / β, 0, 0, 0, 0, 0]) hE30
          rw [map_sub, hψ, hev_up, map_mul, eval_C, map_sub, eval_aeval_subst, eval_aeval_subst] at h0
          have hu3' : (fun i : Fin 7 => eval ![0, 0, 0, 0, 0, t 4 / β, 0, 0, 0, 0, 0] (upLin ℓ 3 i)) =
              ![0, 0, 0, 0, t 4, 0, 0] := by
            funext i; fin_cases i <;> simp [upLin, linLow, hℓ0, upIdx, upperLow, loIdx, mul_div_cancel₀ _ hβ]
          have hl0' : (fun i : Fin 7 => eval ![0, 0, 0, 0, 0, t 4 / β, 0, 0, 0, 0, 0] (X (loIdx 0 i) : MvPolynomial (Fin 11) K)) =
              ![0, 0, 0, 0, t 4 / β, 0, 0] := by funext i; fin_cases i <;> simp [loIdx]
          have hl1' : (fun i : Fin 7 => eval ![0, 0, 0, 0, 0, t 4 / β, 0, 0, 0, 0, 0] (X (loIdx 1 i) : MvPolynomial (Fin 11) K)) =
              ![0, 0, 0, 0, t 4 / β, 0, 0] := by funext i; fin_cases i <;> simp [loIdx]
          rw [hu3', hl0', hl1', sub_self, mul_zero] at h0
          have hax : eval ![0, 0, 0, 0, t 4, 0, 0] Q' = 0 := by
            have := congrArg (MvPolynomial.eval ![0, 0, 0, 0, t 4, 0, 0]) hQ'res
            rw [map_zero] at this
            unfold restrictF at this; rw [eval_aeval_subst] at this
            have hpt : (fun i : Fin 7 => eval ![0, 0, 0, 0, t 4, 0, 0]
                (if i ∈ ({4} : Finset (Fin 7)) then (X i : MvPolynomial (Fin 7) K) else 0)) =
                ![0, 0, 0, 0, t 4, 0, 0] := by funext i; fin_cases i <;> simp
            rwa [hpt] at this
          rw [hax, zero_sub, neg_eq_zero] at h0
          simpa using h0
        rw [show (![0, 0, 0, 0, t 0, t 4 / β, t 5 / β, t 1, t 6 / β, t 2, t 3] : Fin 11 → K) 5 = t 4 / β from rfl] at h
        rw [hψ0, sub_zero] at h
        linear_combination h
      -- Step 4: `H` has `degreeOf 1 ≤ 1` and `degreeOf 2 ≤ 1`, and `H(Y₁, 0, 0) = 0`,
      -- and `∂₁H(u/β, s, s) = ∂₂H(u/β, s, s) = 0` from `hQ'Λ12 hα`!
      have hH_ma1 : H.degreeOf 1 ≤ 1 := by
        -- `H(Y₁, Y₂, Y₃) = -Q'(0, Y₂, Y₃, 0, β Y₁, 0, 0)`!
        have hHq : H = -aeval ![0, X 1, X 2, 0, C β * X 0, 0, 0] Q' := by
          refine MvPolynomial.funext fun y => ?_
          rw [map_neg, eval_aeval_subst, hQ'_H, map_sub, eval_aeval_subst, eval_aeval_subst]
          have h1 : (fun i : Fin 3 => eval (fun j => eval y (![0, X 1, X 2, 0, C β * X 0, 0, 0] j))
              (![C β⁻¹ * X 4, C β⁻¹ * X 5, C β⁻¹ * X 6] i)) = ![y 0, 0, 0] := by
            funext i; fin_cases i <;> simp [inv_mul_cancel_left₀ hβ]
          have h2 : (fun i : Fin 3 => eval (fun j => eval y (![0, X 1, X 2, 0, C β * X 0, 0, 0] j))
              (![C β⁻¹ * X 4, X 1, X 2] i)) = y := by
            funext i; fin_cases i <;> simp [inv_mul_cancel_left₀ hβ]
          rw [h1, h2, hH_eval, sub_self, mul_zero, zero_sub, neg_neg]
        rw [hHq, degreeOf_neg]
        refine degreeOf_le_iff.mpr fun m hm => ?_
        rw [Q'.as_sum, map_sum] at hm
        obtain ⟨d, hd, hmd⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
        rw [monomial_eq, map_mul, algHom_C, algebraMap_eq,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod] at hmd
        have hle1 : d 1 ≤ 1 := (monomial_le_degreeOf 1 hd).trans (hQ'ma 1 (by decide))
        -- Only `i = 1` contributes `X 1`!
        have hprod : ∏ i : Fin 7, aeval (![0, X 1, X 2, 0, C β * X 0, 0, 0] : Fin 7 → MvPolynomial (Fin 3) K)
            ((X i : MvPolynomial (Fin 7) K) ^ d i) =
            (C β ^ d 4 * X 0 ^ d 4 * X 1 ^ d 1 * X 2 ^ d 2) *
              (0 ^ d 0 * 0 ^ d 3 * 0 ^ d 5 * 0 ^ d 6) := by
          rw [Fin.prod_univ_seven]; simp [map_pow, aeval_X, mul_pow]; ring
        rw [hprod] at hmd
        by_cases hz : (0 : MvPolynomial (Fin 3) K) ^ d 0 * 0 ^ d 3 * 0 ^ d 5 * 0 ^ d 6 = 0
        · rw [hz, mul_zero, mul_zero, MvPolynomial.support_zero] at hmd
          exact absurd hmd (Finset.notMem_empty _)
        · have h1 : (0 : MvPolynomial (Fin 3) K) ^ d 0 * 0 ^ d 3 * 0 ^ d 5 * 0 ^ d 6 = 1 := by
            have hd0 : d 0 = 0 := by by_contra h; exact hz (by simp [zero_pow h])
            have hd3 : d 3 = 0 := by by_contra h; exact hz (by simp [zero_pow h])
            have hd5 : d 5 = 0 := by by_contra h; exact hz (by simp [zero_pow h])
            have hd6 : d 6 = 0 := by by_contra h; exact hz (by simp [zero_pow h])
            simp [hd0, hd3, hd5, hd6]
          rw [h1, mul_one] at hmd
          have hmon : C (Q'.coeff d) * (C β ^ d 4 * X 0 ^ d 4 * X 1 ^ d 1 * X 2 ^ d 2) =
              monomial (Finsupp.single (0 : Fin 3) (d 4) + Finsupp.single 1 (d 1) + Finsupp.single 2 (d 2))
                (Q'.coeff d * β ^ d 4) := by
            rw [monomial_eq, map_mul, map_pow, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fin.prod_univ_three]
            simp [Finsupp.single_apply]; ring
          rw [hmon] at hmd
          have hmeq := Finset.mem_singleton.mp (support_monomial_subset hmd)
          rw [hmeq]; simp [Finsupp.single_apply]; exact hle1
      have hH_ma2 : H.degreeOf 2 ≤ 1 := by
        have hHq : H = -aeval ![0, X 1, X 2, 0, C β * X 0, 0, 0] Q' := by
          refine MvPolynomial.funext fun y => ?_
          rw [map_neg, eval_aeval_subst, hQ'_H, map_sub, eval_aeval_subst, eval_aeval_subst]
          have h1 : (fun i : Fin 3 => eval (fun j => eval y (![0, X 1, X 2, 0, C β * X 0, 0, 0] j))
              (![C β⁻¹ * X 4, C β⁻¹ * X 5, C β⁻¹ * X 6] i)) = ![y 0, 0, 0] := by
            funext i; fin_cases i <;> simp [inv_mul_cancel_left₀ hβ]
          have h2 : (fun i : Fin 3 => eval (fun j => eval y (![0, X 1, X 2, 0, C β * X 0, 0, 0] j))
              (![C β⁻¹ * X 4, X 1, X 2] i)) = y := by
            funext i; fin_cases i <;> simp [inv_mul_cancel_left₀ hβ]
          rw [h1, h2, hH_eval, sub_self, mul_zero, zero_sub, neg_neg]
        rw [hHq, degreeOf_neg]
        refine degreeOf_le_iff.mpr fun m hm => ?_
        rw [Q'.as_sum, map_sum] at hm
        obtain ⟨d, hd, hmd⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
        rw [monomial_eq, map_mul, algHom_C, algebraMap_eq,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod] at hmd
        have hle2 : d 2 ≤ 1 := (monomial_le_degreeOf 2 hd).trans (hQ'ma 2 (by decide))
        have hprod : ∏ i : Fin 7, aeval (![0, X 1, X 2, 0, C β * X 0, 0, 0] : Fin 7 → MvPolynomial (Fin 3) K)
            ((X i : MvPolynomial (Fin 7) K) ^ d i) =
            (C β ^ d 4 * X 0 ^ d 4 * X 1 ^ d 1 * X 2 ^ d 2) *
              (0 ^ d 0 * 0 ^ d 3 * 0 ^ d 5 * 0 ^ d 6) := by
          rw [Fin.prod_univ_seven]; simp [map_pow, aeval_X, mul_pow]; ring
        rw [hprod] at hmd
        by_cases hz : (0 : MvPolynomial (Fin 3) K) ^ d 0 * 0 ^ d 3 * 0 ^ d 5 * 0 ^ d 6 = 0
        · rw [hz, mul_zero, mul_zero, MvPolynomial.support_zero] at hmd
          exact absurd hmd (Finset.notMem_empty _)
        · have h1 : (0 : MvPolynomial (Fin 3) K) ^ d 0 * 0 ^ d 3 * 0 ^ d 5 * 0 ^ d 6 = 1 := by
            have hd0 : d 0 = 0 := by by_contra h; exact hz (by simp [zero_pow h])
            have hd3 : d 3 = 0 := by by_contra h; exact hz (by simp [zero_pow h])
            have hd5 : d 5 = 0 := by by_contra h; exact hz (by simp [zero_pow h])
            have hd6 : d 6 = 0 := by by_contra h; exact hz (by simp [zero_pow h])
            simp [hd0, hd3, hd5, hd6]
          rw [h1, mul_one] at hmd
          have hmon : C (Q'.coeff d) * (C β ^ d 4 * X 0 ^ d 4 * X 1 ^ d 1 * X 2 ^ d 2) =
              monomial (Finsupp.single (0 : Fin 3) (d 4) + Finsupp.single 1 (d 1) + Finsupp.single 2 (d 2))
                (Q'.coeff d * β ^ d 4) := by
            rw [monomial_eq, map_mul, map_pow, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fin.prod_univ_three]
            simp [Finsupp.single_apply]; ring
          rw [hmon] at hmd
          have hmeq := Finset.mem_singleton.mp (support_monomial_subset hmd)
          rw [hmeq]; simp [Finsupp.single_apply]; exact hle2
      -- Decompose `H` in `X 1` and `X 2`: `H = X 1 * h2 + X 2 * h3 + X 1 * X 2 * h23` (since `H(Y₁,0,0)=0`)!
      have hH_aff1 := (aff_of_degreeOf_le hH_ma1).eq
      have hH_aff2 := (aff_of_degreeOf_le (aff_zs (by decide : (1 : Fin 3) ≠ 2) (aff_of_degreeOf_le hH_ma2)).degreeOf_le).eq
      have hH_aff12 := (aff_of_degreeOf_le (aff_pderiv 1 (aff_of_degreeOf_le hH_ma2)).degreeOf_le).eq
      -- `pderiv 1 Q' = -aeval ![C β⁻¹ * X 4, X 1, X 2] (pderiv 1 H)` and similarly for `2`!
      have hp1 : ∀ (q : MvPolynomial (Fin 3) K),
          pderiv 1 (aeval (![C β⁻¹ * X 4, X 1, X 2] : Fin 3 → MvPolynomial (Fin 7) K) q) =
            aeval ![C β⁻¹ * X 4, X 1, X 2] (pderiv 1 q) := fun q =>
        pderiv_aeval_fin3 1 1 _ rfl (fun i hi => by fin_cases i <;> simp [pderiv_X_of_ne, pderiv_C_mul] at hi ⊢) q
      have hp2 : ∀ (q : MvPolynomial (Fin 3) K),
          pderiv 2 (aeval (![C β⁻¹ * X 4, X 1, X 2] : Fin 3 → MvPolynomial (Fin 7) K) q) =
            aeval ![C β⁻¹ * X 4, X 1, X 2] (pderiv 2 q) := fun q =>
        pderiv_aeval_fin3 2 2 _ rfl (fun i hi => by fin_cases i <;> simp [pderiv_X_of_ne, pderiv_C_mul] at hi ⊢) q
      have hp1_first : pderiv 1 (aeval (![C β⁻¹ * X 4, C β⁻¹ * X 5, C β⁻¹ * X 6] : Fin 3 → MvPolynomial (Fin 7) K) H) = 0 :=
        pderiv_aeval_zero 1 _ (fun i => by fin_cases i <;> simp [pderiv_C_mul, pderiv_X_of_ne]) H
      have hp2_first : pderiv 2 (aeval (![C β⁻¹ * X 4, C β⁻¹ * X 5, C β⁻¹ * X 6] : Fin 3 → MvPolynomial (Fin 7) K) H) = 0 :=
        pderiv_aeval_zero 2 _ (fun i => by fin_cases i <;> simp [pderiv_C_mul, pderiv_X_of_ne]) H
      obtain ⟨hΛ1, hΛ2⟩ := hQ'Λ12 hα
      have hd1H_zero : ∀ y s : K, eval ![y, s, s] (pderiv 1 H) = 0 := by
        intro y s
        have h := congrArg (MvPolynomial.eval ![0, s, β * y]) hΛ1
        rw [hQ'_H, map_sub, hp1_first, hp1, zero_sub, map_neg, map_neg, map_zero, neg_eq_zero] at h
        unfold restrΛ at h; rw [eval_aeval_subst, eval_aeval_subst] at h
        have hpt : (fun i : Fin 3 => eval (fun j : Fin 7 => eval ![0, s, β * y] (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] j))
            (![C β⁻¹ * X 4, X 1, X 2] i)) = ![y, s, s] := by
          funext i; fin_cases i <;> simp [inv_mul_cancel_left₀ hβ]
        rwa [hpt] at h
      have hd2H_zero : ∀ y s : K, eval ![y, s, s] (pderiv 2 H) = 0 := by
        intro y s
        have h := congrArg (MvPolynomial.eval ![0, s, β * y]) hΛ2
        rw [hQ'_H, map_sub, hp2_first, hp2, zero_sub, map_neg, map_neg, map_zero, neg_eq_zero] at h
        unfold restrΛ at h; rw [eval_aeval_subst, eval_aeval_subst] at h
        have hpt : (fun i : Fin 3 => eval (fun j : Fin 7 => eval ![0, s, β * y] (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] j))
            (![C β⁻¹ * X 4, X 1, X 2] i)) = ![y, s, s] := by
          funext i; fin_cases i <;> simp [inv_mul_cancel_left₀ hβ]
        rwa [hpt] at h
      -- Since `pderiv 1 H` is free of `X 1` (by `hH_ma1`), `eval ![y, s₁, s₂] (pderiv 1 H) = eval ![y, s₂, s₂] (pderiv 1 H) = 0`!
      have hd1H : pderiv 1 H = 0 := by
        refine MvPolynomial.funext fun y => ?_
        rw [map_zero]
        have hu : update y 1 (y 2) = ![y 0, y 2, y 2] := by funext i; fin_cases i <;> simp [update]
        rw [← O2ConjSInfra.eval_update_of_notMem_vars hH_aff1.2 y (y 2), hu]
        exact hd1H_zero (y 0) (y 2)
      -- Similarly `pderiv 2 H` is free of `X 2` (by `hH_ma2`), so `pderiv 2 H = 0`!
      have hd2H : pderiv 2 H = 0 := by
        refine MvPolynomial.funext fun y => ?_
        rw [map_zero]
        have hu : update y 2 (y 1) = ![y 0, y 1, y 1] := by funext i; fin_cases i <;> simp [update]
        rw [← O2ConjSInfra.eval_update_of_notMem_vars (aff_of_degreeOf_le hH_ma2).eq.2 y (y 1), hu]
        exact hd2H_zero (y 0) (y 1)
      -- Since `pderiv 1 H = 0` and `pderiv 2 H = 0` and `H(y₀, 0, 0) = 0`, `H = 0`!
      have hH0 : H = 0 := by
        refine MvPolynomial.funext fun y => ?_
        rw [map_zero]
        have h1 := congrArg (MvPolynomial.eval y) hH_aff1.1
        rw [hd1H, mul_zero, zero_add] at h1
        have h2 := congrArg (MvPolynomial.eval y) hH_aff2.1
        have hp2zs : pderiv 2 (zs 1 H) = 0 := by
          have : ∀ p : MvPolynomial (Fin 3) K, pderiv 2 (zs 1 p) = zs 1 (pderiv 2 p) := fun p => by
            induction p using MvPolynomial.induction_on with
            | C c => simp [zs]
            | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
            | mul_X a i ha =>
              rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, ha, zs, aeval_X, pderiv_X]
              fin_cases i <;> simp [update, pderiv_X_of_ne]
          rw [this H, hd2H, map_zero]
        rw [hp2zs, mul_zero, zero_add] at h2
        rw [h1, h2]
        unfold zs; rw [eval_aeval_subst, eval_aeval_subst]
        have hpt : (fun i : Fin 3 => eval (fun j : Fin 3 => eval y (update X 2 0 j)) (update X 1 0 i)) =
            ![y 0, 0, 0] := by funext i; fin_cases i <;> simp [update]
        rw [hpt, hH_eval, sub_self, mul_zero]
      rw [hQ'_H, hH0, map_zero, map_zero, sub_self]
    exact ⟨hQ_of_Q' hQ'0, hQ'0⟩
  · -- **Subcase `α ≠ 0`**: derive `Q' = ω(X₄, Θ)` by pure evaluation and apply `edge4_Q'_zero_of_omega`!
    -- Step 1: `Q'(s₁, u, v, w, Y, Y, z) = Q'(s₁, u, 0, 0, Y, Y, z - β v)` from `up_0 = up_1`!
    have hstep1 : ∀ s₁ u v w Y z : K,
        eval ![s₁, u, v, w, Y, Y, z] Q' = eval ![s₁, u, 0, 0, Y, Y, z - β * v] Q' := by
      intro s₁ u v w Y z
      -- Choose `x₁ = s₁`, `x₂ = s₁ - (Y - β u)/α`, `x₃ = s₁ - (z - β v)/α`, `x₁₂ = u`, `x₁₃ = v`, `x₁₄ = w`,
      -- `x₂₃ = 0`, `x₂₄ = 0`: then `up_1` is INDEPENDENT of `v` and `w`!
      let mkZ : K → K → Fin 11 → K := fun v' w' =>
        ![0, s₁, s₁ - (Y - β * u) / α, s₁ - (z - β * v) / α, 0, u, v', w', 0, 0, 0]
      have hu1 : eval (mkZ v w) (aeval (upLin ℓ 1) Q') = eval (mkZ 0 0) (aeval (upLin ℓ 1) Q') := by
        rw [hev_up, hev_up]; congr 2; funext i
        fin_cases i <;> simp [upLin, linLow, ℓ, upIdx, upperLow, loIdx, mkZ]
      have h0v : eval (mkZ v w) (aeval (upLin ℓ 0) Q') = eval ![s₁, u, v, w, Y, Y, z] Q' := by
        rw [hev_up]; congr 2; funext i
        fin_cases i <;> simp [upLin, linLow, ℓ, upIdx, upperLow, loIdx, mkZ] <;> field_simp [hα] <;> ring
      have h00 : eval (mkZ 0 0) (aeval (upLin ℓ 0) Q') = eval ![s₁, u, 0, 0, Y, Y, z - β * v] Q' := by
        rw [hev_up]; congr 2; funext i
        fin_cases i <;> simp [upLin, linLow, ℓ, upIdx, upperLow, loIdx, mkZ] <;> field_simp [hα] <;> ring
      rw [← h0v, hQ'_01, hu1, ← hQ'_01, h00]
    -- Step 2: `Q'(s₁, u, 0, 0, Y, Y, z) = Q'(0, u, 0, 0, Y, Y, z - α s₁)` by shift invariance!
    have hstep2 : ∀ s₁ u Y z : K,
        eval ![s₁, u, 0, 0, Y, Y, z] Q' = eval ![0, u, 0, 0, Y, Y, z - α * s₁] Q' := by
      -- First prove for `Y ≠ β * u` via `eval_eq_eval_zero_of_shift_invariant`, then extend to all `u, Y`!
      have hgen : ∀ u Y w : K, Y ≠ β * u → ∀ s : K,
          eval ![s, u, 0, 0, Y, Y, w + α * s] Q' = eval ![0, u, 0, 0, Y, Y, w] Q' := by
        intro u Y w hYu
        let p : Polynomial K :=
          aeval ![Polynomial.X, Polynomial.C u, 0, 0, Polynomial.C Y, Polynomial.C Y,
            Polynomial.C w + Polynomial.C α * Polynomial.X] Q'
        have hp_eval : ∀ s : K, p.eval s = eval ![s, u, 0, 0, Y, Y, w + α * s] Q' := fun s => by
          dsimp only [p]; rw [eval_aeval_poly]
          congr 2; funext i; fin_cases i <;> simp
        have hshift : ∀ s : K, p.eval (s + (Y - β * u) / α) = p.eval s := by
          intro s
          rw [hp_eval, hp_eval]
          -- Plug `x₁ = s + (Y - β u)/α`, `x₂ = s`, `x₃ = -w/α`, `x₁₂ = u`, rest `0` into `up_0 = up_1`!
          let z0 : Fin 11 → K := ![0, s + (Y - β * u) / α, s, -w / α, 0, u, 0, 0, 0, 0, 0]
          have h := congrArg (MvPolynomial.eval z0) hQ'_01
          rw [hev_up, hev_up] at h
          have ha0 : (fun i : Fin 7 => eval z0 (upLin ℓ 0 i)) =
              ![s + (Y - β * u) / α, u, 0, 0, Y, Y, w + α * (s + (Y - β * u) / α)] := by
            funext i; fin_cases i <;> simp [upLin, linLow, ℓ, upIdx, upperLow, loIdx, z0] <;> field_simp [hα] <;> ring
          have ha1 : (fun i : Fin 7 => eval z0 (upLin ℓ 1 i)) =
              ![s, u, 0, 0, Y, Y, w + α * s] := by
            funext i; fin_cases i <;> simp [upLin, linLow, ℓ, upIdx, upperLow, loIdx, z0] <;> field_simp [hα] <;> ring
          rwa [ha0, ha1] at h
        have hc_ne : (Y - β * u) / α ≠ 0 := div_ne_zero (sub_ne_zero.mpr hYu) hα
        intro s
        have := eval_eq_eval_zero_of_shift_invariant hc_ne hshift s
        rw [hp_eval, hp_eval, mul_zero, add_zero] at this
        exact this
      -- Extend to all `s₁, u, Y, z` (including `Y = β * u`) by polynomial identity in `Y`!
      intro s₁ u Y z
      let r : Polynomial K :=
        aeval ![Polynomial.C s₁, Polynomial.C u, 0, 0, Polynomial.X, Polynomial.X, Polynomial.C z] Q' -
        aeval ![0, Polynomial.C u, 0, 0, Polynomial.X, Polynomial.X, Polynomial.C (z - α * s₁)] Q'
      have hr_eval : ∀ y : K, r.eval y =
          eval ![s₁, u, 0, 0, y, y, z] Q' - eval ![0, u, 0, 0, y, y, z - α * s₁] Q' := fun y => by
        dsimp only [r]; rw [Polynomial.eval_sub, eval_aeval_poly, eval_aeval_poly]
        congr 1
        · congr 2; funext i; fin_cases i <;> simp
        · congr 2; funext i; fin_cases i <;> simp
      have hr0 : r = 0 := by
        have hmul : (Polynomial.X - Polynomial.C (β * u)) * r = 0 := by
          refine Polynomial.funext fun y => ?_
          rw [Polynomial.eval_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C, hr_eval]
          by_cases hy : y = β * u
          · simp [hy]
          · have hg := hgen u y (z - α * s₁) hy s₁
            rw [sub_add_cancel] at hg
            rw [hg, sub_self, mul_zero]
        exact (mul_eq_zero.mp hmul).resolve_left (Polynomial.X_sub_C_ne_zero _)
      have := congrArg (Polynomial.eval Y) hr0
      rw [hr_eval, Polynomial.eval_zero, sub_eq_zero] at this
      exact this
    -- Step 3: `up_2 = up_0` expresses `eval t Q'` as `eval ![0, (t 4 - t 5 + t 6 + β*(t 1 - t 2))/β, 0, 0, t 4, t 4, -α*t 0] Q'`!
    have hstep3 : ∀ t : Fin 7 → K,
        eval t Q' = eval ![0, (t 4 - t 5 + t 6 + β * (t 1 - t 2)) / β, 0, 0, t 4, t 4, -(α * t 0)] Q' := by
      intro t
      let z2 : Fin 11 → K :=
        ![0, t 0 + (t 5 - β * t 1) / α, t 0 + (t 6 - β * t 2) / α, t 0, 0,
          (t 4 - t 5 + t 6 + β * (t 1 - t 2)) / β, t 1, 0, t 2, 0, t 3]
      have h := congrArg (MvPolynomial.eval z2) hQ'_02
      rw [hev_up, hev_up] at h
      have ha2 : (fun i : Fin 7 => eval z2 (upLin ℓ 2 i)) = t := by
        funext i; fin_cases i <;> simp [upLin, linLow, ℓ, upIdx, upperLow, loIdx, z2] <;>
          field_simp [hα, hβ] <;> ring
      have ha0 : (fun i : Fin 7 => eval z2 (upLin ℓ 0 i)) =
          ![t 0 + (t 5 - β * t 1) / α, (t 4 - t 5 + t 6 + β * (t 1 - t 2)) / β, t 1, 0,
            t 4, t 4, t 5] := by
        funext i; fin_cases i <;> simp [upLin, linLow, ℓ, upIdx, upperLow, loIdx, z2] <;>
          field_simp [hα, hβ] <;> ring
      rw [ha2, ha0] at h
      rw [← h, hstep1, hstep2]
      congr 2; funext i; fin_cases i <;> simp <;> field_simp [hα] <;> ring
    -- Step 4: apply `hstep3` to `![0, u, 0, 0, t 4, t 4, -(α * t 0)]` to fold `-α * t 0` into `Θ / β`!
    have hω : ∀ t : Fin 7 → K, eval t Q' =
        eval ![0, (t 4 - t 5 + t 6 + β * (t 1 - t 2) - α * t 0) / β, 0, 0, t 4, t 4, 0] Q' := by
      intro t
      rw [hstep3 t, hstep3 ![0, (t 4 - t 5 + t 6 + β * (t 1 - t 2)) / β, 0, 0, t 4, t 4, -(α * t 0)]]
      congr 2; funext i; fin_cases i <;> simp <;> field_simp [hβ] <;> ring
    have hQ'0 := edge4_Q'_zero_of_omega hα hβ hn hQ'hom (hQ'ma 0 (by decide)) hQ'res hQ'Λ0 hω
    exact ⟨hQ_of_Q' hQ'0, hQ'0⟩

/-! ## Proposition 92.3: Edge `e = 5` kernel vanishing -/

/-- Helper for `e = 5, α ≠ 0`: if `Q'` of degree `n ≥ 2` is a polynomial in `(X₅, Θ)` with
`Θ = X₄ - X₆ - β(X₁ - X₃) + α X₀`, has `degreeOf 0 Q' ≤ 1`, `restrictF {5} Q' = 0`, and
`restrΛ (pderiv 0 Q') = 0`, then `Q' = 0`. -/
private theorem edge5_Q'_zero_of_omega [CharZero K] {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) {Q' : MvPolynomial (Fin 7) K} (hQ'hom : Q'.IsHomogeneous n)
    (hQ'ma0 : Q'.degreeOf 0 ≤ 1)
    (hQ'axis : restrictF {5} Q' = 0)
    (hQ'Λ0 : restrΛ (pderiv 0 Q') = 0)
    (hω : ∀ t : Fin 7 → K, eval t Q' =
      eval ![0, t 5 / β, 0, (t 5 + (t 4 - t 6 - β * (t 1 - t 3) + α * t 0)) / β, t 5, t 5, t 5] Q') :
    Q' = 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  let ω : MvPolynomial (Fin 2) K :=
    aeval ![0, C β⁻¹ * X 0, 0, C β⁻¹ * (X 0 + X 1), X 0, X 0, X 0] Q'
  have hω_eval : ∀ y θ : K, eval ![y, θ] ω =
      eval ![0, y / β, 0, (y + θ) / β, y, y, y] Q' := fun y θ => by
    dsimp only [ω]; rw [eval_aeval_subst]
    congr 2; funext i; fin_cases i <;> simp [div_eq_mul_inv, mul_comm]
  have hω_hom : ω.IsHomogeneous n := by
    have hlin : ∀ i : Fin 7,
        ((![0, C β⁻¹ * X 0, 0, C β⁻¹ * (X 0 + X 1), X 0, X 0, X 0] : Fin 7 → MvPolynomial (Fin 2) K) i).IsHomogeneous 1 := by
      intro i; fin_cases i
      · exact isHomogeneous_zero _ _ _
      · simpa [zero_add] using (isHomogeneous_C (Fin 2) β⁻¹).mul (isHomogeneous_X K (0 : Fin 2))
      · exact isHomogeneous_zero _ _ _
      · simpa [zero_add] using (isHomogeneous_C (Fin 2) β⁻¹).mul
          ((isHomogeneous_X K (0 : Fin 2)).add (isHomogeneous_X K (1 : Fin 2)))
      · exact isHomogeneous_X _ _
      · exact isHomogeneous_X _ _
      · exact isHomogeneous_X _ _
    dsimp only [ω]
    rw [Q'.as_sum, map_sum]
    refine IsHomogeneous.sum _ _ _ fun d hd => ?_
    have hdeg : ∑ i : Fin 7, d i = n := by
      have := hQ'hom (mem_support_iff.mp hd)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at this
      simpa using this
    rw [monomial_eq, map_mul, algHom_C, algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
    have hprod : (∏ i : Fin 7,
        aeval (![0, C β⁻¹ * X 0, 0, C β⁻¹ * (X 0 + X 1), X 0, X 0, X 0] : Fin 7 → MvPolynomial (Fin 2) K)
          ((X i : MvPolynomial (Fin 7) K) ^ d i)).IsHomogeneous
        (∑ i : Fin 7, d i) :=
      IsHomogeneous.prod Finset.univ _ (fun i => d i) fun i _ => by
        rw [map_pow, aeval_X]; simpa [mul_one] using (hlin i).pow (d i)
    rw [hdeg] at hprod
    simpa [zero_add] using (isHomogeneous_C (Fin 2) (Q'.coeff d)).mul hprod
  let Θ : MvPolynomial (Fin 7) K := X 4 - X 6 - C β * (X 1 - X 3) + C α * X 0
  have hQ'_eq : Q' = aeval ![X 5, Θ] ω := by
    refine MvPolynomial.funext fun t => ?_
    rw [eval_aeval_subst, hω t, ← hω_eval]
    congr 2; funext i; fin_cases i <;> simp [Θ]
  -- Show `ω.degreeOf 1 ≤ 1` using `hQ'ma0` (`Q'.degreeOf 0 ≤ 1`)!
  have hω_deg1 : ω.degreeOf 1 ≤ 1 := by
    let p : Polynomial K := aeval ![1, Polynomial.X] ω
    let q : Polynomial K := aeval ![Polynomial.X, 0, 0, 0, 0, 1, 0] Q'
    have hq_deg : q.natDegree ≤ 1 := by
      dsimp only [q]
      rw [Q'.as_sum, map_sum]
      refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun d hd => ?_)
      dsimp only [Function.comp_apply]
      rw [monomial_eq, map_mul, algHom_C, Polynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
      have hterm : ∀ i : Fin 7,
          aeval (![Polynomial.X, 0, 0, 0, 0, 1, 0] : Fin 7 → Polynomial K) ((X i : MvPolynomial (Fin 7) K) ^ d i) =
            if i = 0 then Polynomial.X ^ d 0 else if i = 5 then 1 else (0 : Polynomial K) ^ d i := fun i => by
        rw [map_pow, aeval_X]; fin_cases i <;> simp
      simp_rw [hterm]
      by_cases hother : ∀ i : Fin 7, i ≠ 0 → i ≠ 5 → d i = 0
      · have hprod_eq : ∏ i : Fin 7, (if i = 0 then Polynomial.X ^ d 0 else if i = 5 then (1 : Polynomial K) else 0 ^ d i) =
            Polynomial.X ^ d 0 := by
          rw [Fin.prod_univ_seven]
          simp [hother 1 (by decide) (by decide), hother 2 (by decide) (by decide),
            hother 3 (by decide) (by decide), hother 4 (by decide) (by decide),
            hother 6 (by decide) (by decide)]
        rw [hprod_eq]
        have hd0 : d 0 ≤ 1 := (monomial_le_degreeOf 0 hd).trans hQ'ma0
        exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le _).trans hd0)
      · push Not at hother
        obtain ⟨i, hi0, hi5, hdi⟩ := hother
        have hz : (if i = 0 then Polynomial.X ^ d 0 else if i = 5 then (1 : Polynomial K) else (0 : Polynomial K) ^ d i) = 0 := by
          rw [ite_eq_right_iff.mpr (fun h => absurd h hi0),
            ite_eq_right_iff.mpr (fun h => absurd h hi5), zero_pow hdi]
        rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero, Polynomial.natDegree_zero]
        exact Nat.zero_le 1
    have hpq : p.comp (Polynomial.C α * Polynomial.X) = q := by
      refine Polynomial.funext fun t => ?_
      rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      dsimp only [p, q]
      rw [eval_aeval_poly, eval_aeval_poly]
      conv_rhs => rw [hQ'_eq, eval_aeval_subst]
      congr 2; funext i; fin_cases i <;> simp [Θ]
    have hp_deg : p.natDegree ≤ 1 := by
      have hlin_deg : (Polynomial.C α * Polynomial.X).natDegree = 1 :=
        Polynomial.natDegree_C_mul_X α hα
      have hcomp_deg := Polynomial.natDegree_comp (p := p) (q := Polynomial.C α * Polynomial.X)
      rw [hpq, hlin_deg, mul_one] at hcomp_deg
      omega
    rw [degreeOf_le_iff]
    intro d hd
    have hdeg_d : d 0 + d 1 = n := by
      have := hω_hom (mem_support_iff.mp hd)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at this
      simpa [Fin.sum_univ_two] using this
    have hp_coeff : p.coeff (d 1) = ω.coeff d := by
      dsimp only [p]
      rw [ω.as_sum, map_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single d]
      · rw [monomial_eq, map_mul, algHom_C, Polynomial.algebraMap_eq,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_two, map_mul, map_pow, map_pow, aeval_X, aeval_X]
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro u hu hud
        have hdeg_u : u 0 + u 1 = n := by
          have := hω_hom (mem_support_iff.mp hu)
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at this
          simpa [Fin.sum_univ_two] using this
        have hu1_ne : u 1 ≠ d 1 := fun heq => hud (by ext i; fin_cases i <;> simp <;> omega)
        rw [monomial_eq, map_mul, algHom_C, Polynomial.algebraMap_eq,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_two, map_mul, map_pow, map_pow, aeval_X, aeval_X]
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hu1_ne.symm]
      · intro h; exact absurd hd h
    have hle : d 1 ≤ p.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hp_coeff]; exact mem_support_iff.mp hd)
    omega
  let d0 : Fin 2 →₀ ℕ := Finsupp.single 0 n
  let d1 : Fin 2 →₀ ℕ := Finsupp.single 0 (n - 1) + Finsupp.single 1 1
  have hω_form : ω = C (ω.coeff d0) * X 0 ^ n + C (ω.coeff d1) * X 0 ^ (n - 1) * X 1 := by
    ext m
    rw [MvPolynomial.coeff_add, coeff_C_mul, mul_assoc, coeff_C_mul]
    by_cases hm0 : m = d0
    · subst hm0
      have hne : d0 ≠ d1 := fun h => by
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp [d0, d1] at this
      have hc1 : (X 0 ^ n : MvPolynomial (Fin 2) K).coeff d0 = 1 := by
        rw [X_pow_eq_monomial, coeff_monomial]; simp [d0]
      have hc2 : (X 0 ^ (n - 1) * X 1 : MvPolynomial (Fin 2) K).coeff d0 = 0 := by
        rw [X_pow_eq_monomial, show (X 1 : MvPolynomial (Fin 2) K) = monomial (Finsupp.single 1 1) 1 from rfl,
          monomial_mul, mul_one, coeff_monomial, ite_eq_right_iff.mpr (fun h => absurd h.symm hne)]
      rw [hc1, hc2, mul_one, mul_zero, add_zero]
    · by_cases hm1 : m = d1
      · subst hm1
        have hne : d0 ≠ d1 := fun h => by
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp [d0, d1] at this
        have hc1 : (X 0 ^ n : MvPolynomial (Fin 2) K).coeff d1 = 0 := by
          rw [X_pow_eq_monomial, coeff_monomial, ite_eq_right_iff.mpr (fun h => absurd h hne)]
        have hc2 : (X 0 ^ (n - 1) * X 1 : MvPolynomial (Fin 2) K).coeff d1 = 1 := by
          rw [X_pow_eq_monomial, show (X 1 : MvPolynomial (Fin 2) K) = monomial (Finsupp.single 1 1) 1 from rfl,
            monomial_mul, mul_one, coeff_monomial]; simp [d1]
        rw [hc1, hc2, mul_zero, mul_one, zero_add]
      · have hc1 : (X 0 ^ n : MvPolynomial (Fin 2) K).coeff m = 0 := by
          rw [X_pow_eq_monomial, coeff_monomial, ite_eq_right_iff.mpr (fun h => absurd h.symm hm0)]
        have hc2 : (X 0 ^ (n - 1) * X 1 : MvPolynomial (Fin 2) K).coeff m = 0 := by
          rw [X_pow_eq_monomial, show (X 1 : MvPolynomial (Fin 2) K) = monomial (Finsupp.single 1 1) 1 from rfl,
            monomial_mul, mul_one, coeff_monomial, ite_eq_right_iff.mpr (fun h => absurd h.symm hm1)]
        rw [hc1, hc2, mul_zero, mul_zero, add_zero]
        by_contra hne
        have hdeg_m : m 0 + m 1 = n := by
          have := hω_hom hne
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at this
          simpa [Fin.sum_univ_two] using this
        have hm1_le : m 1 ≤ 1 := (monomial_le_degreeOf 1 (mem_support_iff.mpr hne)).trans hω_deg1
        have : m 1 = 0 ∨ m 1 = 1 := by omega
        rcases this with h0' | h1'
        · exact hm0 (by ext i; fin_cases i <;> simp [d0] <;> omega)
        · exact hm1 (by ext i; fin_cases i <;> simp [d1] <;> omega)
  rw [hω_form, map_add, map_mul, map_mul, map_mul, map_pow, map_pow, algHom_C, algHom_C,
    algebraMap_eq, aeval_X, aeval_X] at hQ'_eq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hQ'_eq
  have hd1_zero : ω.coeff d1 = 0 := by
    have hp0 := congrArg (fun p => eval ![0, 0, 1] (restrΛ (pderiv 0 p))) hQ'_eq
    rw [hQ'Λ0, map_zero] at hp0
    have hpd : pderiv 0 (C (ω.coeff d0) * X 5 ^ n + C (ω.coeff d1) * X 5 ^ (n - 1) * Θ) =
        C (α * ω.coeff d1) * X 5 ^ (n - 1) := by
      have hX5 : ∀ m : ℕ, pderiv 0 ((X 5 : MvPolynomial (Fin 7) K) ^ m) = 0 := fun m =>
        pderiv_eq_zero_of_notMem_vars (fun h => by
          have := vars_pow _ m h; rw [vars_X, Finset.mem_singleton] at this; exact absurd this (by decide))
      rw [map_add, pderiv_C_mul, hX5 n, mul_zero, zero_add, mul_assoc, pderiv_C_mul, pderiv_mul,
        hX5 (n - 1), zero_mul, zero_add]
      have hΘ0 : pderiv 0 Θ = C α := by
        dsimp only [Θ]
        simp [map_sub, map_add, pderiv_C_mul, pderiv_X_of_ne]
      rw [hΘ0, map_mul]; ring
    rw [hpd] at hp0
    simp only [restrΛ, eval_aeval_subst, map_mul, map_pow, eval_C, eval_X, one_pow, mul_one] at hp0
    have : α * ω.coeff d1 = 0 := by simpa using hp0.symm
    exact (mul_eq_zero.mp this).resolve_left hα
  rw [hd1_zero, map_zero, zero_mul, zero_mul, add_zero] at hQ'_eq
  have hd0_zero : ω.coeff d0 = 0 := by
    have hax := congrArg (fun p => eval (fun _ => (1 : K)) (restrictF {5} p)) hQ'_eq
    rw [hQ'axis, map_zero] at hax
    simp only [restrictF, map_mul, map_pow, algHom_C, algebraMap_eq, aeval_X,
      Finset.mem_singleton, ite_true, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one] at hax
    exact hax.symm
  rw [hQ'_eq, hd0_zero, map_zero, zero_mul]

set_option maxHeartbeats 600000 in
/-- **Proposition 92.3 (rigidity half, `e = 5`)**: if `(Q, Q')` of degree `n ≥ 2` lies in the
edge-5 formal pair kernel, `restrictF {0, 1, 3, 5} Q = 0`, `restrictF {5} Q' = 0`, `Q'` is
multiaffine in `v ≠ 5`, `restrΛ (pderiv 0 Q') = 0`, and when `α = 0` also
`restrΛ (pderiv 4 Q') = restrΛ (pderiv 6 Q') = 0`, then `Q = 0 ∧ Q' = 0`. -/
private theorem pderiv_aeval_fin2_0 {K : Type*} [CommRing K] (j k : Fin 7) (hjk : j ≠ k)
    (w : MvPolynomial (Fin 2) K) :
    pderiv j (aeval (![X j, X k] : Fin 2 → MvPolynomial (Fin 7) K) w) =
      aeval ![X j, X k] (pderiv 0 w) := by
  induction w using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | mul_X a i ha =>
    rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, ha, aeval_X, pderiv_X]
    fin_cases i
    · simp [pderiv_X_self]
    · simp [pderiv_X_of_ne hjk.symm]

private theorem pderiv_aeval_subst_fin7 {K : Type*} [CommRing K] (j : Fin 7)
    (f : Fin 7 → MvPolynomial (Fin 7) K)
    (hfj : f j = X j) (hfne : ∀ i : Fin 7, i ≠ j → pderiv j (f i) = 0)
    (q : MvPolynomial (Fin 7) K) :
    pderiv j (aeval f q) = aeval f (pderiv j q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | mul_X a i ha =>
    rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, ha, aeval_X, pderiv_X]
    by_cases hij : i = j
    · subst hij; simp [hfj, pderiv_X_self]
    · simp [hij, hfne i hij]

set_option maxHeartbeats 600000 in
theorem edge5_kernel_zero [CharZero K] {α β β' : K} (hβ : β ≠ 0) (hβ' : β' ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) {Q Q' : MvPolynomial (Fin 7) K}
    (hQ'hom : Q'.IsHomogeneous n)
    (hQres : restrictF {0, 1, 3, 5} Q = 0)
    (hQ'res : restrictF {5} Q' = 0)
    (hQ'ma : ∀ v : Fin 7, v ≠ 5 → Q'.degreeOf v ≤ 1)
    (hQ'Λ0 : restrΛ (pderiv 0 Q') = 0)
    (hQ'Λ46 : α = 0 → restrΛ (pderiv 4 Q') = 0 ∧ restrΛ (pderiv 6 Q') = 0)
    (hkern : ∀ i j : Fin 4,
      pairLinOp (C α * (X 1 - X 3) + C β * X 5) (Pi.single 5 β') Q Q' i =
      pairLinOp (C α * (X 1 - X 3) + C β * X 5) (Pi.single 5 β') Q Q' j) :
    Q = 0 ∧ Q' = 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  classical
  set ℓ : MvPolynomial (Fin 7) K := C α * (X 1 - X 3) + C β * X 5
  have hQ'_01 : aeval (upLin ℓ 0) Q' = aeval (upLin ℓ 1) Q' := by
    have h := hkern 0 1
    unfold pairLinOp at h
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (4 : Fin 7) ≠ 5),
      Pi.single_eq_of_ne (by decide : (6 : Fin 7) ≠ 5), map_zero, zero_mul, add_zero,
      upperLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h
    exact add_right_cancel h
  have hQ'_23 : aeval (upLin ℓ 2) Q' = aeval (upLin ℓ 3) Q' := by
    have h := hkern 2 3
    unfold pairLinOp at h
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (4 : Fin 7) ≠ 5),
      Pi.single_eq_of_ne (by decide : (6 : Fin 7) ≠ 5), map_zero, zero_mul, add_zero,
      upperLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h
    exact add_right_cancel h
  have hE12 : aeval (upLin ℓ 1) Q' - aeval (upLin ℓ 2) Q' =
      C β' * (aeval (fun i : Fin 7 => (X (loIdx 2 i) : MvPolynomial (Fin 11) K)) Q -
        aeval (fun i : Fin 7 => (X (loIdx 1 i) : MvPolynomial (Fin 11) K)) Q) := by
    have h := hkern 1 2
    unfold pairLinOp at h
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (4 : Fin 7) ≠ 5),
      Pi.single_eq_of_ne (by decide : (6 : Fin 7) ≠ 5), map_zero, zero_mul, add_zero,
      show upperLow 1 1 = 1 from rfl, show upperLow 2 1 = 2 from rfl] at h
    linear_combination h
  have hQ_of_Q' : Q' = 0 → Q = 0 := by
    intro hQ'0
    rw [hQ'0, map_zero, map_zero, sub_self] at hE12
    have hQ21 : aeval (fun i : Fin 7 => (X (loIdx 2 i) : MvPolynomial (Fin 11) K)) Q =
        aeval (fun i : Fin 7 => (X (loIdx 1 i) : MvPolynomial (Fin 11) K)) Q :=
      sub_eq_zero.mp ((mul_eq_zero.mp hE12.symm).resolve_left (C_ne_zero.mpr hβ'))
    refine MvPolynomial.funext fun t => ?_
    rw [map_zero]
    -- `loIdx 2` (134) is `(x; x₁, x₃, x₄; x₁₃, x₁₄, x₃₄)`, `loIdx 1` (124) is `(x; x₁, x₂, x₄; x₁₂, x₁₄, x₂₄)`
    have hev := congrArg (MvPolynomial.eval ![t 0, t 1, 0, t 2, t 3, 0, t 4, t 5, 0, 0, t 6]) hQ21
    rw [eval_aeval_subst, eval_aeval_subst] at hev
    have h2 : (fun i : Fin 7 => eval ![t 0, t 1, 0, t 2, t 3, 0, t 4, t 5, 0, 0, t 6]
        (X (loIdx 2 i) : MvPolynomial (Fin 11) K)) = t := by
      funext i; fin_cases i <;> simp [loIdx]
    have h1 : (fun i : Fin 7 => eval ![t 0, t 1, 0, t 2, t 3, 0, t 4, t 5, 0, 0, t 6]
        (X (loIdx 1 i) : MvPolynomial (Fin 11) K)) =
        fun i : Fin 7 => eval t (if i ∈ ({0, 1, 3, 5} : Finset (Fin 7)) then (X i : MvPolynomial (Fin 7) K) else 0) := by
      funext i; fin_cases i <;> simp [loIdx]
    rw [h2, h1, ← eval_aeval_subst] at hev
    change eval t Q = eval t (restrictF {0, 1, 3, 5} Q) at hev
    rw [hev, hQres, map_zero]
  have hev_up : ∀ (l : Fin 4) (z : Fin 11 → K),
      eval z (aeval (upLin ℓ l) Q') = eval (fun i => eval z (upLin ℓ l i)) Q' := fun l z =>
    eval_aeval_subst _ _ _
  by_cases hα : α = 0
  · -- **Subcase `α = 0`**: `ℓ = β X₅`
    have hℓ0 : ℓ = C β * X 5 := by dsimp only [ℓ]; rw [hα, map_zero, zero_mul, zero_add]
    have hQ'0 : Q' = 0 := by
      -- Step 1: on `{X₆ = β X₃}`, `Q'(t) = Q'(0, t 1, 0, t 3, t 4, t 5, β * t 3)` = `ψ(t 1, t 4 / β, t 5 / β)`
      -- Specifically, `Q'(t₀, t₁, t₂, t₃, t₄, t₅, β t₃)` depends only on `(t₁, t₄, t₅)`:
      have hface6 : ∀ t : Fin 7 → K,
          eval ![t 0, t 1, t 2, t 3, t 4, t 5, β * t 3] Q' =
            eval ![0, t 1, t 4 / β, t 5 / β, t 4, t 5, t 5] Q' := by
        intro t
        let z0 : Fin 11 → K := ![0, 0, t 0, 0, 0, t 1, t 4 / β, t 5 / β, t 2, t 3, 0]
        have h := congrArg (MvPolynomial.eval z0) hQ'_01
        rw [hev_up, hev_up] at h
        have ha0 : (fun i : Fin 7 => eval z0 (upLin ℓ 0 i)) =
            ![0, t 1, t 4 / β, t 5 / β, t 4, t 5, t 5] := by
          funext i; fin_cases i <;> simp [upLin, linLow, hℓ0, upIdx, upperLow, loIdx, z0, mul_div_cancel₀ _ hβ]
        have ha1 : (fun i : Fin 7 => eval z0 (upLin ℓ 1 i)) =
            ![t 0, t 1, t 2, t 3, t 4, t 5, β * t 3] := by
          funext i; fin_cases i <;> simp [upLin, linLow, hℓ0, upIdx, upperLow, loIdx, z0, mul_div_cancel₀ _ hβ]
        rw [ha0, ha1] at h; exact h.symm
      -- Similarly on `{X₄ = β X₁}` from `up_2 = up_3`:
      have hface4 : ∀ t : Fin 7 → K,
          eval ![t 0, t 1, t 2, t 3, β * t 1, t 5, t 6] Q' =
            eval ![0, t 5 / β, t 6 / β, t 3, t 5, t 5, t 6] Q' := by
        intro t
        let z0 : Fin 11 → K := ![0, 0, 0, t 0, 0, 0, t 1, t 5 / β, t 2, t 6 / β, t 3]
        have h := congrArg (MvPolynomial.eval z0) hQ'_23
        rw [hev_up, hev_up] at h
        have ha2 : (fun i : Fin 7 => eval z0 (upLin ℓ 2 i)) =
            ![t 0, t 1, t 2, t 3, β * t 1, t 5, t 6] := by
          funext i; fin_cases i <;> simp [upLin, linLow, hℓ0, upIdx, upperLow, loIdx, z0, mul_div_cancel₀ _ hβ]
        have ha3 : (fun i : Fin 7 => eval z0 (upLin ℓ 3 i)) =
            ![0, t 5 / β, t 6 / β, t 3, t 5, t 5, t 6] := by
          funext i; fin_cases i <;> simp [upLin, linLow, hℓ0, upIdx, upperLow, loIdx, z0, mul_div_cancel₀ _ hβ]
        rwa [ha2, ha3] at h
      -- Step 2: from `hE12`, express `ψ(a, b, c) = w(β b, β c) - w(β a, β c)` and `ψ'(c, d, e)`!
      -- Define `w : MvPolynomial (Fin 2) K` and `w' : MvPolynomial (Fin 2) K`:
      obtain ⟨w, hw_eval⟩ : ∃ w : MvPolynomial (Fin 2) K, ∀ A E : K, eval ![A, E] w =
          β' * (eval ![0, 0, 0, 0, A / β, E / β, 0] Q - eval ![0, 0, 0, 0, 0, E / β, 0] Q) :=
        ⟨C β' * (aeval ![0, 0, 0, 0, C β⁻¹ * X 0, C β⁻¹ * X 1, 0] Q -
                aeval ![0, 0, 0, 0, 0, C β⁻¹ * X 1, 0] Q),
         fun A E => by
          rw [map_mul, eval_C, map_sub, eval_aeval_subst, eval_aeval_subst]
          congr 1; congr 1
          · congr 2; funext i; fin_cases i <;> simp [div_eq_mul_inv, mul_comm]
          · congr 2; funext i; fin_cases i <;> simp [div_eq_mul_inv, mul_comm]⟩
      obtain ⟨w', hw'_eval⟩ : ∃ w' : MvPolynomial (Fin 2) K, ∀ A E : K, eval ![A, E] w' =
          β' * (eval ![0, 0, 0, 0, 0, E / β, A / β] Q - eval ![0, 0, 0, 0, 0, E / β, 0] Q) :=
        ⟨C β' * (aeval ![0, 0, 0, 0, 0, C β⁻¹ * X 1, C β⁻¹ * X 0] Q -
                aeval ![0, 0, 0, 0, 0, C β⁻¹ * X 1, 0] Q),
         fun A E => by
          rw [map_mul, eval_C, map_sub, eval_aeval_subst, eval_aeval_subst]
          congr 1; congr 1
          · congr 2; funext i; fin_cases i <;> simp [div_eq_mul_inv, mul_comm]
          · congr 2; funext i; fin_cases i <;> simp [div_eq_mul_inv, mul_comm]⟩
      -- From `hE12` with `x=x₁=x₂=x₃=x₄=x₂₃=0`, `x₁₄ = E/β`:
      -- `ψ(a, b, E/β) - ψ'(E/β, d, e) = β'[Q(0,0,0,0,b,E/β,e) - Q(0,0,0,0,a,E/β,d)]`
      have hE_abcde : ∀ a b E d e : K,
          eval ![0, a, b, E / β, β * b, E, E] Q' - eval ![0, E / β, d, e, E, E, β * d] Q' =
            β' * (eval ![0, 0, 0, 0, b, E / β, e] Q - eval ![0, 0, 0, 0, a, E / β, d] Q) := by
        intro a b E d e
        let z0 : Fin 11 → K := ![0, 0, 0, 0, 0, a, b, E / β, 0, d, e]
        have h := congrArg (MvPolynomial.eval z0) hE12
        rw [map_sub, hev_up, hev_up, map_mul, eval_C, map_sub, eval_aeval_subst, eval_aeval_subst] at h
        have ha1 : (fun i : Fin 7 => eval z0 (upLin ℓ 1 i)) = ![0, a, 0, d, β * b, E, β * d] := by
          funext i; fin_cases i <;> simp [upLin, linLow, hℓ0, upIdx, upperLow, loIdx, z0, mul_div_cancel₀ _ hβ]
        have ha2 : (fun i : Fin 7 => eval z0 (upLin ℓ 2 i)) = ![0, b, 0, e, β * b, E, β * d] := by
          funext i; fin_cases i <;> simp [upLin, linLow, hℓ0, upIdx, upperLow, loIdx, z0, mul_div_cancel₀ _ hβ]
        have hl2 : (fun i : Fin 7 => eval z0 (X (loIdx 2 i) : MvPolynomial (Fin 11) K)) =
            ![0, 0, 0, 0, b, E / β, e] := by funext i; fin_cases i <;> simp [loIdx, z0]
        have hl1 : (fun i : Fin 7 => eval z0 (X (loIdx 1 i) : MvPolynomial (Fin 11) K)) =
            ![0, 0, 0, 0, a, E / β, d] := by funext i; fin_cases i <;> simp [loIdx, z0]
        rw [ha1, ha2, hl2, hl1] at h
        have hf1 := hface6 ![0, a, 0, d, β * b, E, β * d]
        have hf2 := hface4 ![0, b, 0, e, β * b, E, β * d]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.cons_val, mul_div_cancel_left₀ _ hβ] at hf1 hf2
        rwa [hf1, hf2] at h
      -- On the `X₅`-axis, `Q'(0, 0, 0, 0, 0, E, 0) = 0`:
      have haxis5 : ∀ E : K, eval ![0, 0, 0, 0, 0, E, 0] Q' = 0 := fun E => by
        have := congrArg (MvPolynomial.eval ![0, 0, 0, 0, 0, E, 0]) hQ'res
        rw [map_zero] at this; unfold restrictF at this; rw [eval_aeval_subst] at this
        have hpt : (fun i : Fin 7 => eval ![0, 0, 0, 0, 0, E, 0]
            (if i ∈ ({5} : Finset (Fin 7)) then (X i : MvPolynomial (Fin 7) K) else 0)) =
            ![0, 0, 0, 0, 0, E, 0] := by funext i; fin_cases i <;> simp
        rwa [hpt] at this
      -- Setting `a = b = d = e = 0` in `hface6`/`hface4` and `haxis5`:
      have hχ0 : ∀ E : K, eval ![0, 0, 0, E / β, 0, E, E] Q' = 0 ∧
          eval ![0, E / β, 0, 0, E, E, 0] Q' = 0 := fun E => by
        have h1 := hface6 ![0, 0, 0, 0, 0, E, 0]
        have h2 := hface4 ![0, 0, 0, 0, 0, E, 0]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.cons_val, mul_zero, zero_div] at h1 h2
        exact ⟨h1.symm.trans (haxis5 E), h2.symm.trans (haxis5 E)⟩
      -- Therefore on `{X₆ = β X₃}`: `Q'(t) = w(t 4, t 5) - w(β t 1, t 5)`,
      -- and on `{X₄ = β X₁}`: `Q'(t) = w'(t 6, t 5) - w'(β t 3, t 5)`!
      have hQ'_on6 : ∀ t : Fin 7 → K,
          eval ![t 0, t 1, t 2, t 3, t 4, t 5, β * t 3] Q' =
            eval ![t 4, t 5] w - eval ![β * t 1, t 5] w := by
        intro t
        rw [hface6 t, hw_eval, hw_eval, mul_div_cancel_left₀ _ hβ]
        have h := hE_abcde (t 1) (t 4 / β) (t 5) 0 0
        rw [mul_div_cancel₀ _ hβ, mul_zero, (hχ0 (t 5)).2, sub_zero] at h
        linear_combination h
      have hQ'_on4 : ∀ t : Fin 7 → K,
          eval ![t 0, t 1, t 2, t 3, β * t 1, t 5, t 6] Q' =
            eval ![t 6, t 5] w' - eval ![β * t 3, t 5] w' := by
        intro t
        rw [hface4 t, hw'_eval, hw'_eval, mul_div_cancel_left₀ _ hβ]
        have h := hE_abcde 0 0 (t 5) (t 6 / β) (t 3)
        rw [mul_zero, mul_div_cancel₀ _ hβ, (hχ0 (t 5)).1, zero_sub] at h
        linear_combination -h
      -- Step 3: `w` has `degreeOf 0 ≤ 1` and `w(0, E) = 0`, so `w = X 0 * pderiv 0 w` with `pderiv 0 w` free of `X 0`!
      -- Evaluate `∂₄Q'|_Λ = 0` at `(0, s, β s)` (which lies on `{X₆ = β X₃}`!): `pderiv 0 w (0, β s) = 0`,
      -- so `pderiv 0 w = 0`, so `w = 0`! Similarly `w' = 0`!
      obtain ⟨hΛ4, hΛ6⟩ := hQ'Λ46 hα
      have hw_zero : w = 0 := by
        have hw_eq : w = aeval ![0, 0, 0, 0, X 0, X 1, 0] Q' := by
          refine MvPolynomial.funext fun y => ?_
          rw [eval_aeval_subst]
          have h := hQ'_on6 ![0, 0, 0, 0, y 0, y 1, 0]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.cons_val, mul_zero] at h
          have h00 : eval ![0, y 1] w = 0 := by rw [hw_eval, zero_div, sub_self, mul_zero]
          have harg : (fun i : Fin 7 => eval y (![0, 0, 0, 0, X 0, X 1, 0] i)) = ![0, 0, 0, 0, y 0, y 1, 0] := by
            funext i; fin_cases i <;> simp
          rw [harg, h, h00, sub_zero, show ![y 0, y 1] = y from by funext i; fin_cases i <;> rfl]
        have hw_ma0 : w.degreeOf 0 ≤ 1 := by
          rw [hw_eq]
          refine degreeOf_le_iff.mpr fun m hm => ?_
          rw [Q'.as_sum, map_sum] at hm
          obtain ⟨d, hd, hmd⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
          rw [monomial_eq, map_mul, algHom_C, algebraMap_eq,
            Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod] at hmd
          have hle4 : d 4 ≤ 1 := (monomial_le_degreeOf 4 hd).trans (hQ'ma 4 (by decide))
          have hprod : ∏ i : Fin 7, aeval (![0, 0, 0, 0, X 0, X 1, 0] : Fin 7 → MvPolynomial (Fin 2) K)
              ((X i : MvPolynomial (Fin 7) K) ^ d i) =
              (X 0 ^ d 4 * X 1 ^ d 5) * (0 ^ d 0 * 0 ^ d 1 * 0 ^ d 2 * 0 ^ d 3 * 0 ^ d 6) := by
            rw [Fin.prod_univ_seven]; simp [map_pow, aeval_X]; ring
          rw [hprod] at hmd
          by_cases hz : (0 : MvPolynomial (Fin 2) K) ^ d 0 * 0 ^ d 1 * 0 ^ d 2 * 0 ^ d 3 * 0 ^ d 6 = 0
          · rw [hz, mul_zero, mul_zero, MvPolynomial.support_zero] at hmd
            exact absurd hmd (Finset.notMem_empty _)
          · have h1 : (0 : MvPolynomial (Fin 2) K) ^ d 0 * 0 ^ d 1 * 0 ^ d 2 * 0 ^ d 3 * 0 ^ d 6 = 1 := by
              have hd0 : d 0 = 0 := by by_contra h; exact hz (by simp [zero_pow h])
              have hd1 : d 1 = 0 := by by_contra h; exact hz (by simp [zero_pow h])
              have hd2 : d 2 = 0 := by by_contra h; exact hz (by simp [zero_pow h])
              have hd3 : d 3 = 0 := by by_contra h; exact hz (by simp [zero_pow h])
              have hd6 : d 6 = 0 := by by_contra h; exact hz (by simp [zero_pow h])
              simp [hd0, hd1, hd2, hd3, hd6]
            rw [h1, mul_one] at hmd
            have hmon : C (Q'.coeff d) * (X 0 ^ d 4 * X 1 ^ d 5) =
                monomial (Finsupp.single (0 : Fin 2) (d 4) + Finsupp.single 1 (d 5)) (Q'.coeff d) := by
              rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
              simp [Finsupp.single_apply]
            rw [hmon] at hmd
            rw [Finset.mem_singleton.mp (support_monomial_subset hmd)]; simp [Finsupp.single_apply]; exact hle4
        -- On `{X₆ = β X₃}`, `pderiv 4` commutes with setting `X₆ ↦ β X₃`!
        have hpd4 : ∀ q : MvPolynomial (Fin 7) K,
            pderiv 4 (aeval (![X 0, X 1, X 2, X 3, X 4, X 5, C β * X 3] : Fin 7 → MvPolynomial (Fin 7) K) q) =
              aeval ![X 0, X 1, X 2, X 3, X 4, X 5, C β * X 3] (pderiv 4 q) := fun q =>
          pderiv_aeval_subst_fin7 4 ![X 0, X 1, X 2, X 3, X 4, X 5, C β * X 3] rfl
            (fun i hi => by fin_cases i; all_goals first | exact absurd rfl hi | simp [pderiv_X_of_ne, pderiv_C_mul]) q
        have hQ'6_poly : aeval (![X 0, X 1, X 2, X 3, X 4, X 5, C β * X 3] : Fin 7 → MvPolynomial (Fin 7) K) Q' =
            aeval ![X 4, X 5] w - aeval ![C β * X 1, X 5] w := by
          refine MvPolynomial.funext fun t => ?_
          rw [map_sub, eval_aeval_subst, eval_aeval_subst, eval_aeval_subst]
          have h1 : (fun i : Fin 7 => eval t (![X 0, X 1, X 2, X 3, X 4, X 5, C β * X 3] i)) =
              ![t 0, t 1, t 2, t 3, t 4, t 5, β * t 3] := by funext i; fin_cases i <;> simp
          have h2 : (fun i : Fin 2 => eval t (![X 4, X 5] i)) = ![t 4, t 5] := by funext i; fin_cases i <;> simp
          have h3 : (fun i : Fin 2 => eval t (![C β * X 1, X 5] i)) = ![β * t 1, t 5] := by funext i; fin_cases i <;> simp
          rw [h1, h2, h3, hQ'_on6 t]
        have hd4w : ∀ s : K, eval ![β * s, β * s] (pderiv 0 w) = 0 := by
          intro s
          have h := congrArg (fun p => eval ![0, s, s, s, β * s, β * s, β * s] (pderiv 4 p)) hQ'6_poly
          rw [hpd4, eval_aeval_subst] at h
          have hlhs : eval (fun i => eval ![0, s, s, s, β * s, β * s, β * s]
              (![X 0, X 1, X 2, X 3, X 4, X 5, C β * X 3] i)) (pderiv 4 Q') = 0 := by
            have hpt : (fun i : Fin 7 => eval ![0, s, s, s, β * s, β * s, β * s]
                (![X 0, X 1, X 2, X 3, X 4, X 5, C β * X 3] i)) =
                fun i => eval ![0, s, β * s] (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] i) := by
              funext i; fin_cases i <;> simp
            rw [hpt, ← eval_aeval_subst]
            change eval ![0, s, β * s] (restrΛ (pderiv 4 Q')) = 0
            rw [hΛ4, map_zero]
          have hrhs1 : pderiv 4 (aeval (![X 4, X 5] : Fin 2 → MvPolynomial (Fin 7) K) w) =
              aeval ![X 4, X 5] (pderiv 0 w) := pderiv_aeval_fin2_0 4 5 (by decide) w
          have hrhs2 : pderiv 4 (aeval (![C β * X 1, X 5] : Fin 2 → MvPolynomial (Fin 7) K) w) = 0 :=
            pderiv_aeval_zero 4 _ (fun i => by fin_cases i <;> simp [pderiv_C_mul, pderiv_X_of_ne]) w
          rw [hlhs, map_sub, hrhs1, hrhs2, sub_zero, eval_aeval_subst] at h
          have hpt : (fun i : Fin 2 => eval ![0, s, s, s, β * s, β * s, β * s] (![X 4, X 5] i)) =
              ![β * s, β * s] := by funext i; fin_cases i <;> simp
          rw [hpt] at h; exact h.symm
        have hw_aff := (aff_of_degreeOf_le hw_ma0).eq
        have hd0w : pderiv 0 w = 0 := by
          refine MvPolynomial.funext fun y => ?_
          rw [map_zero]
          have hu : update y 0 (y 1) = ![y 1, y 1] := by funext i; fin_cases i <;> simp [update]
          rw [← O2ConjSInfra.eval_update_of_notMem_vars hw_aff.2 y (y 1), hu]
          have := hd4w (y 1 / β); rwa [mul_div_cancel₀ _ hβ] at this
        refine MvPolynomial.funext fun y => ?_
        rw [map_zero]
        have h1 := congrArg (MvPolynomial.eval y) hw_aff.1
        rw [hd0w, mul_zero, zero_add] at h1
        rw [h1]; unfold zs; rw [eval_aeval_subst]
        have hpt : (fun i : Fin 2 => eval y (update X 0 0 i)) = ![0, y 1] := by
          funext i; fin_cases i <;> simp [update]
        rw [hpt, hw_eval, zero_div, sub_self, mul_zero]
      -- Identical proof for `w' = 0`!
      have hw'_zero : w' = 0 := by
        have hw'_eq : w' = aeval ![0, 0, 0, 0, 0, X 1, X 0] Q' := by
          refine MvPolynomial.funext fun y => ?_
          rw [eval_aeval_subst]
          have h := hQ'_on4 ![0, 0, 0, 0, 0, y 1, y 0]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.cons_val, mul_zero] at h
          have h00 : eval ![0, y 1] w' = 0 := by rw [hw'_eval, zero_div, sub_self, mul_zero]
          have harg : (fun i : Fin 7 => eval y (![0, 0, 0, 0, 0, X 1, X 0] i)) = ![0, 0, 0, 0, 0, y 1, y 0] := by
            funext i; fin_cases i <;> simp
          rw [harg, h, h00, sub_zero, show ![y 0, y 1] = y from by funext i; fin_cases i <;> rfl]
        have hw'_ma0 : w'.degreeOf 0 ≤ 1 := by
          rw [hw'_eq]
          refine degreeOf_le_iff.mpr fun m hm => ?_
          rw [Q'.as_sum, map_sum] at hm
          obtain ⟨d, hd, hmd⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
          rw [monomial_eq, map_mul, algHom_C, algebraMap_eq,
            Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod] at hmd
          have hle6 : d 6 ≤ 1 := (monomial_le_degreeOf 6 hd).trans (hQ'ma 6 (by decide))
          have hprod : ∏ i : Fin 7, aeval (![0, 0, 0, 0, 0, X 1, X 0] : Fin 7 → MvPolynomial (Fin 2) K)
              ((X i : MvPolynomial (Fin 7) K) ^ d i) =
              (X 0 ^ d 6 * X 1 ^ d 5) * (0 ^ d 0 * 0 ^ d 1 * 0 ^ d 2 * 0 ^ d 3 * 0 ^ d 4) := by
            rw [Fin.prod_univ_seven]; simp [map_pow, aeval_X]; ring
          rw [hprod] at hmd
          by_cases hz : (0 : MvPolynomial (Fin 2) K) ^ d 0 * 0 ^ d 1 * 0 ^ d 2 * 0 ^ d 3 * 0 ^ d 4 = 0
          · rw [hz, mul_zero, mul_zero, MvPolynomial.support_zero] at hmd
            exact absurd hmd (Finset.notMem_empty _)
          · have h1 : (0 : MvPolynomial (Fin 2) K) ^ d 0 * 0 ^ d 1 * 0 ^ d 2 * 0 ^ d 3 * 0 ^ d 4 = 1 := by
              have hd0 : d 0 = 0 := by by_contra h; exact hz (by simp [zero_pow h])
              have hd1 : d 1 = 0 := by by_contra h; exact hz (by simp [zero_pow h])
              have hd2 : d 2 = 0 := by by_contra h; exact hz (by simp [zero_pow h])
              have hd3 : d 3 = 0 := by by_contra h; exact hz (by simp [zero_pow h])
              have hd4 : d 4 = 0 := by by_contra h; exact hz (by simp [zero_pow h])
              simp [hd0, hd1, hd2, hd3, hd4]
            rw [h1, mul_one] at hmd
            have hmon : C (Q'.coeff d) * (X 0 ^ d 6 * X 1 ^ d 5) =
                monomial (Finsupp.single (0 : Fin 2) (d 6) + Finsupp.single 1 (d 5)) (Q'.coeff d) := by
              rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
              simp [Finsupp.single_apply]
            rw [hmon] at hmd
            rw [Finset.mem_singleton.mp (support_monomial_subset hmd)]; simp [Finsupp.single_apply]; exact hle6
        have hpd6 : ∀ q : MvPolynomial (Fin 7) K,
            pderiv 6 (aeval (![X 0, X 1, X 2, X 3, C β * X 1, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) q) =
              aeval ![X 0, X 1, X 2, X 3, C β * X 1, X 5, X 6] (pderiv 6 q) := fun q =>
          pderiv_aeval_subst_fin7 6 ![X 0, X 1, X 2, X 3, C β * X 1, X 5, X 6] rfl
            (fun i hi => by fin_cases i; all_goals first | exact absurd rfl hi | simp [pderiv_X_of_ne, pderiv_C_mul]) q
        have hQ'4_poly : aeval (![X 0, X 1, X 2, X 3, C β * X 1, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) Q' =
            aeval ![X 6, X 5] w' - aeval ![C β * X 3, X 5] w' := by
          refine MvPolynomial.funext fun t => ?_
          rw [map_sub, eval_aeval_subst, eval_aeval_subst, eval_aeval_subst]
          have h1 : (fun i : Fin 7 => eval t (![X 0, X 1, X 2, X 3, C β * X 1, X 5, X 6] i)) =
              ![t 0, t 1, t 2, t 3, β * t 1, t 5, t 6] := by funext i; fin_cases i <;> simp
          have h2 : (fun i : Fin 2 => eval t (![X 6, X 5] i)) = ![t 6, t 5] := by funext i; fin_cases i <;> simp
          have h3 : (fun i : Fin 2 => eval t (![C β * X 3, X 5] i)) = ![β * t 3, t 5] := by funext i; fin_cases i <;> simp
          rw [h1, h2, h3, hQ'_on4 t]
        have hd6w : ∀ s : K, eval ![β * s, β * s] (pderiv 0 w') = 0 := by
          intro s
          have h := congrArg (fun p => eval ![0, s, s, s, β * s, β * s, β * s] (pderiv 6 p)) hQ'4_poly
          rw [hpd6, eval_aeval_subst] at h
          have hlhs : eval (fun i => eval ![0, s, s, s, β * s, β * s, β * s]
              (![X 0, X 1, X 2, X 3, C β * X 1, X 5, X 6] i)) (pderiv 6 Q') = 0 := by
            have hpt : (fun i : Fin 7 => eval ![0, s, s, s, β * s, β * s, β * s]
                (![X 0, X 1, X 2, X 3, C β * X 1, X 5, X 6] i)) =
                fun i => eval ![0, s, β * s] (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] i) := by
              funext i; fin_cases i <;> simp
            rw [hpt, ← eval_aeval_subst]
            change eval ![0, s, β * s] (restrΛ (pderiv 6 Q')) = 0
            rw [hΛ6, map_zero]
          have hrhs1 : pderiv 6 (aeval (![X 6, X 5] : Fin 2 → MvPolynomial (Fin 7) K) w') =
              aeval ![X 6, X 5] (pderiv 0 w') := pderiv_aeval_fin2_0 6 5 (by decide) w'
          have hrhs2 : pderiv 6 (aeval (![C β * X 3, X 5] : Fin 2 → MvPolynomial (Fin 7) K) w') = 0 :=
            pderiv_aeval_zero 6 _ (fun i => by fin_cases i <;> simp [pderiv_C_mul, pderiv_X_of_ne]) w'
          rw [hlhs, map_sub, hrhs1, hrhs2, sub_zero, eval_aeval_subst] at h
          have hpt : (fun i : Fin 2 => eval ![0, s, s, s, β * s, β * s, β * s] (![X 6, X 5] i)) =
              ![β * s, β * s] := by funext i; fin_cases i <;> simp
          rw [hpt] at h; exact h.symm
        have hw'_aff := (aff_of_degreeOf_le hw'_ma0).eq
        have hd0w' : pderiv 0 w' = 0 := by
          refine MvPolynomial.funext fun y => ?_
          rw [map_zero]
          have hu : update y 0 (y 1) = ![y 1, y 1] := by funext i; fin_cases i <;> simp [update]
          rw [← O2ConjSInfra.eval_update_of_notMem_vars hw'_aff.2 y (y 1), hu]
          have := hd6w (y 1 / β); rwa [mul_div_cancel₀ _ hβ] at this
        refine MvPolynomial.funext fun y => ?_
        rw [map_zero]
        have h1 := congrArg (MvPolynomial.eval y) hw'_aff.1
        rw [hd0w', mul_zero, zero_add] at h1
        rw [h1]; unfold zs; rw [eval_aeval_subst]
        have hpt : (fun i : Fin 2 => eval y (update X 0 0 i)) = ![0, y 1] := by
          funext i; fin_cases i <;> simp [update]
        rw [hpt, hw'_eval, zero_div, sub_self, mul_zero]
      -- Step 4: Now `Q'` vanishes on `{X₆ = β X₃}` AND `{X₄ = β X₁}`, and is multiaffine in `X₁, X₃, X₄, X₆`!
      -- Write `Q' = (X 4 - C β * X 1) * (X 6 - C β * X 3) * M` where `M = pderiv 6 (pderiv 4 Q')`
      -- is free of `X 1, X 3, X 4, X 6`, and `∂₄Q'|_Λ = (u - β s) * M(t, 0, s, 0, 0, u, 0) = 0` gives `M = 0`!
      have hQ'_aff4 := (aff_of_degreeOf_le (hQ'ma 4 (by decide))).eq
      have hQ'_aff6 := (aff_of_degreeOf_le (aff_pderiv 4 (aff_of_degreeOf_le (hQ'ma 6 (by decide)))).degreeOf_le).eq
      have hQ'_aff46_zs := (aff_of_degreeOf_le (aff_zs (by decide : (4 : Fin 7) ≠ 6) (aff_of_degreeOf_le (hQ'ma 6 (by decide)))).degreeOf_le).eq
      set M : MvPolynomial (Fin 7) K := pderiv 6 (pderiv 4 Q')
      have hM4 : (4 : Fin 7) ∉ M.vars := notMem_vars_pderiv 6 hQ'_aff4.2
      have hM6 : (6 : Fin 7) ∉ M.vars := hQ'_aff6.2
      have hQ'_fac : Q' = (X 4 - C β * X 1) * (X 6 - C β * X 3) * M := by
        -- Evaluate `Q'` at `X 4 = β X 1` and `X 6 = β X 3`: both are `0`!
        have hz4 : ∀ t : Fin 7 → K, eval ![t 0, t 1, t 2, t 3, β * t 1, t 5, t 6] Q' = 0 := fun t => by
          rw [hQ'_on4 t, hw'_zero, map_zero, map_zero, sub_self]
        have hz6 : ∀ t : Fin 7 → K, eval ![t 0, t 1, t 2, t 3, t 4, t 5, β * t 3] Q' = 0 := fun t => by
          rw [hQ'_on6 t, hw_zero, map_zero, map_zero, sub_self]
        -- Since `Q' = X 4 * pderiv 4 Q' + zs 4 Q'` and `Q'(..., β t 1, ...) = 0`, `zs 4 Q' = -C β * X 1 * pderiv 4 Q'`!
        have hzs4 : zs 4 Q' = -(C β * X 1) * pderiv 4 Q' := by
          refine MvPolynomial.funext fun t => ?_
          have h := congrArg (MvPolynomial.eval ![t 0, t 1, t 2, t 3, β * t 1, t 5, t 6]) hQ'_aff4.1
          rw [hz4 t, map_add, map_mul, eval_X] at h
          have hpt : update t 4 (β * t 1) = ![t 0, t 1, t 2, t 3, β * t 1, t 5, t 6] := by
            funext i; fin_cases i <;> simp [update]
          rw [← hpt, O2ConjSInfra.eval_update_of_notMem_vars hQ'_aff4.2,
            O2ConjSInfra.eval_update_of_notMem_vars (notMem_vars_zs_self 4 Q')] at h
          simp only [map_mul, map_neg, eval_C, eval_X]
          simp only [update_self] at h
          linear_combination -h
        -- Similarly, `pderiv 4 Q' = X 6 * M + zs 6 (pderiv 4 Q')`, and on `{X₆ = β X₃}`, `pderiv 4 Q' = 0`!
        have hzs6 : zs 6 (pderiv 4 Q') = -(C β * X 3) * M := by
          refine MvPolynomial.funext fun t => ?_
          have hQ4 : Q' = (X 4 - C β * X 1) * pderiv 4 Q' := by
            conv_lhs => rw [hQ'_aff4.1, hzs4]
            ring
          -- Evaluate `hQ4` at `t 4 = β * t 1 + 1` and `t 6 = β * t 3`:
          have h := congrArg (MvPolynomial.eval ![t 0, t 1, t 2, t 3, β * t 1 + 1, t 5, β * t 3]) hQ4
          rw [show eval ![t 0, t 1, t 2, t 3, β * t 1 + 1, t 5, β * t 3] Q' = 0 from
            hz6 ![t 0, t 1, t 2, t 3, β * t 1 + 1, t 5, t 6],
            map_mul, map_sub, map_mul, eval_C, eval_X, eval_X] at h
          have hv1 : (![t 0, t 1, t 2, t 3, β * t 1 + 1, t 5, β * t 3] : Fin 7 → K) 4 -
              β * (![t 0, t 1, t 2, t 3, β * t 1 + 1, t 5, β * t 3] : Fin 7 → K) 1 = 1 := by simp
          rw [hv1, one_mul] at h
          have h2 := congrArg (MvPolynomial.eval ![t 0, t 1, t 2, t 3, β * t 1 + 1, t 5, β * t 3]) hQ'_aff6.1
          rw [← h, map_add, map_mul, eval_X] at h2
          have hpt1 : update (update t 4 (β * t 1 + 1)) 6 (β * t 3) =
              ![t 0, t 1, t 2, t 3, β * t 1 + 1, t 5, β * t 3] := by
            funext i; fin_cases i <;> simp [update]
          have hzs6_not4 : (4 : Fin 7) ∉ (zs 6 (pderiv 4 Q')).vars :=
            notMem_vars_aeval (σ := Fin 7) (K := K) fun i hi => by
              by_cases h6 : i = 6
              · simp [update, h6]
              · rw [update_of_ne h6]; intro h'; rw [vars_X, Finset.mem_singleton] at h'
                subst h'; exact hQ'_aff4.2 hi
          rw [← hpt1, O2ConjSInfra.eval_update_of_notMem_vars hM6,
            O2ConjSInfra.eval_update_of_notMem_vars hM4,
            O2ConjSInfra.eval_update_of_notMem_vars (notMem_vars_zs_self 6 (pderiv 4 Q')),
            O2ConjSInfra.eval_update_of_notMem_vars hzs6_not4] at h2
          simp only [map_mul, map_neg, eval_C, eval_X]
          simp only [update_self] at h2
          linear_combination -h2
        rw [hQ'_aff4.1, hzs4, hQ'_aff6.1, hzs6]; ring
      -- `M` is independent of slots `1` and `3` (from `Q'.degreeOf 1 ≤ 1` and `Q'.degreeOf 3 ≤ 1`)!
      have hM_indep1 : ∀ (t : Fin 7 → K) (s : K), eval (update t 1 s) M = eval t M := by
        let N : MvPolynomial (Fin 7) K := (X 6 - C β * X 3) * M
        have hzs4_eq : zs 4 Q' = C (-β) * (X 1 * N) := by
          rw [hQ'_fac, map_mul, map_mul, map_sub, zs_X_self, zero_sub, map_neg, map_mul, algHom_C,
            algebraMap_eq, show zs 4 (X 1 : MvPolynomial (Fin 7) K) = X 1 by simp [zs, update],
            zs_eq_self (notMem_vars_sub (by rw [vars_X]; simp)
              (fun h => (Finset.mem_union.mp (vars_mul _ _ h)).elim (by simp) (by rw [vars_X]; simp))),
            zs_eq_self hM4]
          dsimp only [N]; ring
        have hN_deg1 : N.degreeOf 1 = 0 := by
          refine Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun m hm => ?_)
          have hzs_deg1 : (zs 4 Q').degreeOf 1 ≤ 1 :=
            (aff_zs (by decide : (4 : Fin 7) ≠ 1) (aff_of_degreeOf_le (hQ'ma 1 (by decide)))).degreeOf_le
          have hsupp : m + Finsupp.single 1 1 ∈ (zs 4 Q').support := by
            rw [mem_support_iff, hzs4_eq, coeff_C_mul, mul_comm (X 1) N, coeff_mul_X]
            exact mul_ne_zero (neg_ne_zero.mpr hβ) (mem_support_iff.mp hm)
          have hle := (monomial_le_degreeOf 1 hsupp).trans hzs_deg1
          simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
          omega
        have hN1 : (1 : Fin 7) ∉ N.vars := fun h => by
          have hpos : 0 < N.degreeOf 1 := by
            rw [mem_vars_iff_mem_support] at h; obtain ⟨d, hd, hd1⟩ := h
            exact (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hd1)).trans_le (monomial_le_degreeOf 1 hd)
          omega
        intro t s
        let t' : Fin 7 → K := update t 6 (β * t 3 + 1)
        have hN_eq := O2ConjSInfra.eval_update_of_notMem_vars hN1 t' s
        have hNt : eval t' N = eval t M := by
          dsimp only [N]; rw [map_mul, map_sub, map_mul, eval_C, eval_X, eval_X]
          have hv : t' 6 - β * t' 3 = 1 := by simp [t', update]
          rw [hv, one_mul]
          exact O2ConjSInfra.eval_update_of_notMem_vars hM6 t (β * t 3 + 1)
        have hNts : eval (update t' 1 s) N = eval (update t 1 s) M := by
          dsimp only [N]; rw [map_mul, map_sub, map_mul, eval_C, eval_X, eval_X]
          have hv : update t' 1 s 6 - β * update t' 1 s 3 = 1 := by simp [t', update]
          rw [hv, one_mul]
          have hcomm : update t' 1 s = update (update t 1 s) 6 (β * t 3 + 1) := by
            funext i; fin_cases i <;> simp [t', update]
          rw [hcomm]
          exact O2ConjSInfra.eval_update_of_notMem_vars hM6 (update t 1 s) (β * t 3 + 1)
        rwa [hNt, hNts] at hN_eq
      have hM_indep3 : ∀ (t : Fin 7 → K) (s : K), eval (update t 3 s) M = eval t M := by
        have hzs6_eq : zs 6 (pderiv 4 Q') = C (-β) * (X 3 * M) := by
          have hp4 : pderiv 4 Q' = (X 6 - C β * X 3) * M := by
            rw [hQ'_fac, pderiv_mul, pderiv_mul, map_sub, pderiv_X_self, pderiv_C_mul,
              pderiv_X_of_ne (by decide : (1 : Fin 7) ≠ 4), mul_zero, sub_zero, one_mul,
              map_sub, pderiv_X_of_ne (by decide : (6 : Fin 7) ≠ 4), pderiv_C_mul,
              pderiv_X_of_ne (by decide : (3 : Fin 7) ≠ 4), mul_zero, sub_self, mul_zero,
              add_zero, pderiv_eq_zero_of_notMem_vars hM4, mul_zero, add_zero]
          rw [hp4, map_mul, map_sub, zs_X_self, zero_sub, map_neg, map_mul, algHom_C,
            algebraMap_eq, show zs 6 (X 3 : MvPolynomial (Fin 7) K) = X 3 by simp [zs, update],
            zs_eq_self hM6]
          ring
        have hM_deg3 : M.degreeOf 3 = 0 := by
          refine Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun m hm => ?_)
          have hzs_deg3 : (zs 6 (pderiv 4 Q')).degreeOf 3 ≤ 1 :=
            (aff_zs (by decide : (6 : Fin 7) ≠ 3)
              (aff_pderiv 4 (aff_of_degreeOf_le (hQ'ma 3 (by decide))))).degreeOf_le
          have hsupp : m + Finsupp.single 3 1 ∈ (zs 6 (pderiv 4 Q')).support := by
            rw [mem_support_iff, hzs6_eq, coeff_C_mul, mul_comm (X 3) M, coeff_mul_X]
            exact mul_ne_zero (neg_ne_zero.mpr hβ) (mem_support_iff.mp hm)
          have hle := (monomial_le_degreeOf 3 hsupp).trans hzs_deg3
          simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
          omega
        have hM3 : (3 : Fin 7) ∉ M.vars := fun h => by
          have hpos : 0 < M.degreeOf 3 := by
            rw [mem_vars_iff_mem_support] at h; obtain ⟨d, hd, hd3⟩ := h
            exact (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hd3)).trans_le (monomial_le_degreeOf 3 hd)
          omega
        exact fun t s => O2ConjSInfra.eval_update_of_notMem_vars hM3 t s
      -- Now `∂₄Q'|_Λ = 0` gives `(X 5 - C β * X 2) * M = 0`, hence `M = 0` and `Q' = 0`!
      have hM0 : M = 0 := by
        have hmul0 : (X 5 - C β * X 2) * M = 0 := by
          refine MvPolynomial.funext fun t => ?_
          rw [map_zero, map_mul, map_sub, map_mul, eval_C, eval_X, eval_X]
          have h := congrArg (MvPolynomial.eval ![t 0, t 2, t 5]) hΛ4
          rw [map_zero] at h
          have hp4 : pderiv 4 Q' = (X 6 - C β * X 3) * M := by
            rw [hQ'_fac, pderiv_mul, pderiv_mul, map_sub, pderiv_X_self, pderiv_C_mul,
              pderiv_X_of_ne (by decide : (1 : Fin 7) ≠ 4), mul_zero, sub_zero, one_mul,
              map_sub, pderiv_X_of_ne (by decide : (6 : Fin 7) ≠ 4), pderiv_C_mul,
              pderiv_X_of_ne (by decide : (3 : Fin 7) ≠ 4), mul_zero, sub_self, mul_zero,
              add_zero, pderiv_eq_zero_of_notMem_vars hM4, mul_zero, add_zero]
          rw [hp4] at h; unfold restrΛ at h
          rw [eval_aeval_subst, map_mul, map_sub, map_mul, eval_C, eval_X, eval_X] at h
          have hpt : (fun i : Fin 7 => eval ![t 0, t 2, t 5] (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] i)) =
              ![t 0, t 2, t 2, t 2, t 5, t 5, t 5] := by funext i; fin_cases i <;> simp
          rw [hpt] at h
          have hMeq : eval ![t 0, t 2, t 2, t 2, t 5, t 5, t 5] M = eval t M := by
            have h1 := hM_indep1 ![t 0, t 2, t 2, t 2, t 5, t 5, t 5] (t 1)
            have h2 := hM_indep3 (update ![t 0, t 2, t 2, t 2, t 5, t 5, t 5] 1 (t 1)) (t 3)
            have h3 := O2ConjSInfra.eval_update_of_notMem_vars hM4
              (update (update ![t 0, t 2, t 2, t 2, t 5, t 5, t 5] 1 (t 1)) 3 (t 3)) (t 4)
            have h4 := O2ConjSInfra.eval_update_of_notMem_vars hM6
              (update (update (update ![t 0, t 2, t 2, t 2, t 5, t 5, t 5] 1 (t 1)) 3 (t 3)) 4 (t 4)) (t 6)
            have hu : update (update (update (update ![t 0, t 2, t 2, t 2, t 5, t 5, t 5] 1 (t 1)) 3 (t 3)) 4 (t 4)) 6 (t 6) = t := by
              funext i; fin_cases i <;> simp [update]
            rw [hu] at h4
            exact (h4.trans (h3.trans (h2.trans h1))).symm
          rw [hMeq] at h
          simpa using h
        have hfac_ne : (X 5 - C β * X 2 : MvPolynomial (Fin 7) K) ≠ 0 := fun h0 => by
          have := congrArg (MvPolynomial.eval ![0, 0, 0, 0, 0, 1, 0]) h0
          simp at this
        exact (mul_eq_zero.mp hmul0).resolve_left hfac_ne
      rw [hQ'_fac, hM0, mul_zero]
    exact ⟨hQ_of_Q' hQ'0, hQ'0⟩
  · -- **Subcase `α ≠ 0`**: derive `Q' = ω(X₅, Θ)` by pure evaluation and apply `edge5_Q'_zero_of_omega`!
    -- Step 1: `up_1 = up_0` expresses `eval t Q'` as `eval ![0, t 1, 0, (t 5 - t 6 + α * t 0 + β * t 3) / β, t 4, t 5, t 5] Q'`!
    have hstep1 : ∀ t : Fin 7 → K,
        eval t Q' = eval ![0, t 1, t 4 / β, (t 5 - t 6 + α * t 0 + β * t 3) / β, t 4, t 5, t 5] Q' := by
      intro t
      let z1 : Fin 11 → K :=
        ![0, 0, t 0, 0, t 0 - (t 6 - β * t 3) / α, t 1, t 4 / β,
          (t 5 - t 6 + α * t 0 + β * t 3) / β, t 2, t 3, 0]
      have h := congrArg (MvPolynomial.eval z1) hQ'_01
      rw [hev_up, hev_up] at h
      have ha1 : (fun i : Fin 7 => eval z1 (upLin ℓ 1 i)) = t := by
        funext i; fin_cases i <;> simp [upLin, linLow, ℓ, upIdx, upperLow, loIdx, z1] <;>
          field_simp [hα, hβ] <;> ring
      have ha0 : (fun i : Fin 7 => eval z1 (upLin ℓ 0 i)) =
          ![0, t 1, t 4 / β, (t 5 - t 6 + α * t 0 + β * t 3) / β, t 4, t 5, t 5] := by
        funext i; fin_cases i <;> simp [upLin, linLow, ℓ, upIdx, upperLow, loIdx, z1] <;>
          field_simp [hα, hβ] <;> ring
      rw [ha0, ha1] at h; exact h.symm
    -- Step 2: `up_2 = up_3` expresses `eval ![0, t 1, u, s, t 4, t 5, t 5] Q'` as
    -- `eval ![0, (t 5 - t 4 + β * t 1) / β, t 5 / β, s, t 5, t 5, t 5] Q'`!
    have hstep2 : ∀ t₁ u s t₄ t₅ : K,
        eval ![0, t₁, u, s, t₄, t₅, t₅] Q' =
          eval ![0, (t₅ - t₄ + β * t₁) / β, t₅ / β, s, t₅, t₅, t₅] Q' := by
      intro t₁ u s t₄ t₅
      let z2 : Fin 11 → K :=
        ![0, (t₄ - β * t₁) / α, 0, 0, 0, 0, t₁, (t₅ - t₄ + β * t₁) / β, u, t₅ / β, s]
      have h := congrArg (MvPolynomial.eval z2) hQ'_23
      rw [hev_up, hev_up] at h
      have ha2 : (fun i : Fin 7 => eval z2 (upLin ℓ 2 i)) = ![0, t₁, u, s, t₄, t₅, t₅] := by
        funext i; fin_cases i <;> simp [upLin, linLow, ℓ, upIdx, upperLow, loIdx, z2] <;>
          field_simp [hα, hβ] <;> ring
      have ha3 : (fun i : Fin 7 => eval z2 (upLin ℓ 3 i)) =
          ![0, (t₅ - t₄ + β * t₁) / β, t₅ / β, s, t₅, t₅, t₅] := by
        funext i; fin_cases i <;> simp [upLin, linLow, ℓ, upIdx, upperLow, loIdx, z2] <;>
          field_simp [hα, hβ] <;> ring
      rwa [ha2, ha3] at h
    -- Step 3: `eval ![0, A, t₅/β, B, t₅, t₅, t₅] Q' = eval ![0, t₅/β, t₅/β, B - A + t₅/β, t₅, t₅, t₅] Q'`!
    have hstep3 : ∀ A B t₅ : K,
        eval ![0, A, t₅ / β, B, t₅, t₅, t₅] Q' =
          eval ![0, t₅ / β, t₅ / β, B - A + t₅ / β, t₅, t₅, t₅] Q' := by
      intro A B t₅
      -- Use `up_2 = up_3` at `x₃ = (β A - t₅)/α`, `x₁₃ = A`, `x₁₄ = t₅/β`, `x₂₄ = t₅/β`, `x₃₄ = B - A + t₅/β`:
      let s := (β * A - t₅) / α
      let z3 : Fin 11 → K := ![0, 0, 0, s, 0, 0, A, t₅ / β, 0, t₅ / β, B - A + t₅ / β]
      have h := congrArg (MvPolynomial.eval z3) hQ'_23
      rw [hev_up, hev_up] at h
      have ha2 : (fun i : Fin 7 => eval z3 (upLin ℓ 2 i)) =
          ![s, A, 0, B - A + t₅ / β, t₅, t₅, t₅] := by
        funext i; fin_cases i <;> simp [upLin, linLow, ℓ, upIdx, upperLow, loIdx, z3, s] <;>
          field_simp [hα, hβ] <;> ring
      have ha3 : (fun i : Fin 7 => eval z3 (upLin ℓ 3 i)) =
          ![0, t₅ / β, t₅ / β, B - A + t₅ / β, t₅, t₅, t₅] := by
        funext i; fin_cases i <;> simp [upLin, linLow, ℓ, upIdx, upperLow, loIdx, z3, s] <;>
          field_simp [hα, hβ] <;> ring
      rw [ha2, ha3] at h
      -- Now apply `hstep1` to `![s, A, 0, B - A + t₅/β, t₅, t₅, t₅]`!
      have hs1 := hstep1 ![s, A, 0, B - A + t₅ / β, t₅, t₅, t₅]
      have hs1' : eval ![s, A, 0, B - A + t₅ / β, t₅, t₅, t₅] Q' =
          eval ![0, A, t₅ / β, B, t₅, t₅, t₅] Q' := by
        rw [hs1]; congr 2; funext i; fin_cases i <;> simp [s] <;> field_simp [hα, hβ] <;> ring
      rw [← hs1', h]
    -- Combine Steps 1, 2, 3 and drop slot 2 via `hstep1` one more time:
    have hω : ∀ t : Fin 7 → K, eval t Q' =
        eval ![0, t 5 / β, 0, (t 5 + (t 4 - t 6 - β * (t 1 - t 3) + α * t 0)) / β, t 5, t 5, t 5] Q' := by
      intro t
      rw [hstep1 t, hstep2, hstep3]
      have h0 := hstep1 ![0, t 5 / β, 0, (t 5 + (t 4 - t 6 - β * (t 1 - t 3) + α * t 0)) / β, t 5, t 5, t 5]
      rw [h0]
      congr 2; funext i; fin_cases i <;> simp <;> field_simp [hβ] <;> ring
    have hQ'0 := edge5_Q'_zero_of_omega hα hβ hn hQ'hom (hQ'ma 0 (by decide)) hQ'res hQ'Λ0 hω
    exact ⟨hQ_of_Q' hQ'0, hQ'0⟩

/-! ## Theorem 92.4: exclusion of `IsEdge4`, `IsEdge5`, `IsEdge6` -/

/-- **Theorem 92.4 (`e = 4`)**: an irreducible full-support multiaffine GA split rule with a
regular level datum cannot have edge type `IsEdge4`. -/
theorem not_edge4 [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (hIrr : Irreducible R) (hvars : R.vars = Finset.univ)
    (hGA : GenericAgree (evalP R)) (hsp : SplitLevel R) (D : SplitDatum R)
    (hE : IsEdge4 R D) : False := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  classical
  obtain ⟨hup4, hup_oth, hlo4, hlo3, hlo5, hlo6, hsum12⟩ := hE
  -- Choose a generic level datum avoiding `gLoPoly 1` when `gLoPoly 1 ≠ 0` (so `α = 0 ↔ gLoPoly 1 = 0`)!
  let H : MvPolynomial (Fin 4) K := if gLoPoly R D.γ D.δ 1 = 0 then 1 else gLoPoly R D.γ D.δ 1
  have hH3 : (3 : Fin 4) ∉ H.vars := by
    dsimp only [H]; split_ifs
    · simp
    · exact notMem_vars_gLoPoly_three hR D.hγ3 D.hδ3 1
  have hHne : H ≠ 0 := by dsimp only [H]; split_ifs with h; exact one_ne_zero; exact h
  obtain ⟨a₀, a₁, a₂, hγv, hPv, hPupv, hHv, ha3, ha4, _, hloIff, hupIff⟩ :=
    exists_generic_levelDatum hR hGA D H hH3 hHne
  set a₃ := -eval ![0, a₁, a₂, 0] D.δ / eval ![0, a₁, a₂, 0] D.γ
  set a₄ := -eval ![a₁, a₂, a₃, 0] (levelConst R) / eval ![a₁, a₂, a₃, 0] (levelPivot R)
  have hloS : slope (evalP R) (loPt a₀ a₁ a₂ 0) ≠ 0 := by rwa [slope_evalP_loPt hR]
  have hupS : slope (evalP R) (loPt a₁ a₂ a₃ 0) ≠ 0 := by rwa [slope_evalP_loPt hR]
  set Plo := trAt (loPt a₀ a₁ a₂ a₃) R
  set Pup := trAt (loPt a₁ a₂ a₃ a₄) R
  have hcons := formalPairCons_of_levelDatum hR hGA hloS ha3 hupS ha4
  have hPlo0 : eval 0 Plo = 0 := by
    change eval (fun _ => (0 : K)) (trAt _ R) = 0
    rw [eval_zero_trAt hR, ha3]; exact eval_loPt_solve hR hloS
  have hPup0 : eval 0 Pup = 0 := by
    change eval (fun _ => (0 : K)) (trAt _ R) = 0
    rw [eval_zero_trAt hR, ha4]; exact eval_loPt_solve hR hupS
  have hPloA : eval 0 (pderiv 7 Plo) ≠ 0 := by
    change eval (fun _ => (0 : K)) (pderiv 7 (trAt _ R)) ≠ 0
    have := grad_trAt_zero hR (loPt a₀ a₁ a₂ a₃) 7; unfold O2Thm5Segre.grad at this; rw [this]
    have h7 : rename levelMap (pderiv 7 R) = levelPivot R := by
      rw [levelPivot, levelPoly, pderiv_rename_sum, Finset.sum_eq_single (7 : Fin 8)]
      · simp [levelMap]
      · intro b _ hb; rw [ite_eq_right_iff]; intro h; exfalso; revert hb h; fin_cases b <;> decide
      · intro h; exact absurd (Finset.mem_univ _) h
    have hl : loPt a₀ a₁ a₂ a₃ = ![a₀, a₁, a₂, a₃] ∘ levelMap := by
      funext i; fin_cases i <;> simp [loPt, levelMap]
    have he : eval (loPt a₀ a₁ a₂ a₃) (pderiv 7 R) = eval ![a₀, a₁, a₂, a₃] (levelPivot R) := by
      rw [← h7, eval_rename, hl]
    rw [he, eval_levelPivot_indep hR]; exact hPv
  have hPupA : eval 0 (pderiv 7 Pup) ≠ 0 := by
    change eval (fun _ => (0 : K)) (pderiv 7 (trAt _ R)) ≠ 0
    have := grad_trAt_zero hR (loPt a₁ a₂ a₃ a₄) 7; unfold O2Thm5Segre.grad at this; rw [this]
    have h7 : rename levelMap (pderiv 7 R) = levelPivot R := by
      rw [levelPivot, levelPoly, pderiv_rename_sum, Finset.sum_eq_single (7 : Fin 8)]
      · simp [levelMap]
      · intro b _ hb; rw [ite_eq_right_iff]; intro h; exfalso; revert hb h; fin_cases b <;> decide
      · intro h; exact absurd (Finset.mem_univ _) h
    have hl : loPt a₁ a₂ a₃ a₄ = ![a₁, a₂, a₃, a₄] ∘ levelMap := by
      funext i; fin_cases i <;> simp [loPt, levelMap]
    have he : eval (loPt a₁ a₂ a₃ a₄) (pderiv 7 R) = eval ![a₁, a₂, a₃, a₄] (levelPivot R) := by
      rw [← h7, eval_rename, hl]
    rw [he, eval_levelPivot_indep hR]; exact hPupv
  -- Extract linear jets `ℓ = α(X₁ - X₂) + β X₄` and `ℓ' = β' X₄`
  let α : K := -eval 0 (pderiv (1 : Fin 7).castSucc Plo) / eval 0 (pderiv 7 Plo)
  let β : K := -eval 0 (pderiv (4 : Fin 7).castSucc Plo) / eval 0 (pderiv 7 Plo)
  let β' : K := -eval 0 (pderiv (4 : Fin 7).castSucc Pup) / eval 0 (pderiv 7 Pup)
  have hβ : β ≠ 0 := by
    dsimp only [β]; refine div_ne_zero (neg_ne_zero.mpr ?_) hPloA
    intro h0; exact hlo4 ((hloIff 4).mp h0)
  have hβ' : β' ≠ 0 := by
    dsimp only [β']; refine div_ne_zero (neg_ne_zero.mpr ?_) hPupA
    intro h0; exact hup4 ((hupIff 4).mp h0)
  have hg_sum : eval 0 (pderiv (1 : Fin 7).castSucc Plo) + eval 0 (pderiv (2 : Fin 7).castSucc Plo) = 0 := by
    have hev := congrArg (MvPolynomial.eval ![a₀, a₁, a₂, 0]) hsum12
    simp only [map_add, map_zero, eval_gLoPoly hR D.hγ0 D.hδ0 _ a₀ a₁ a₂ hγv] at hev
    have htr : ∀ v : Fin 7, eval 0 (pderiv v.castSucc Plo) = eval (loPt a₀ a₁ a₂ a₃) (pderiv v.castSucc R) :=
      fun v => grad_trAt_zero hR (loPt a₀ a₁ a₂ a₃) v.castSucc
    rw [htr 1, htr 2]
    have hmul : eval ![0, a₁, a₂, 0] D.γ * (eval (loPt a₀ a₁ a₂ a₃) (pderiv (1 : Fin 7).castSucc R) +
        eval (loPt a₀ a₁ a₂ a₃) (pderiv (2 : Fin 7).castSucc R)) = 0 := by
      dsimp only [a₃]; linear_combination hev
    exact (mul_eq_zero.mp hmul).resolve_left hγv
  have hlo_c1 : PowerSeries.coeff 1 (solvedPS Plo) = C α * (X 1 - X 2) + C β * X 4 := by
    rw [coeff_one_solvedPS hPlo0 hPloA, Fin.sum_univ_seven]
    have hz : ∀ v : Fin 7, gLoPoly R D.γ D.δ v = 0 →
        -eval 0 (pderiv v.castSucc Plo) / eval 0 (pderiv 7 Plo) = 0 := fun v hv => by
      have : eval 0 (pderiv v.castSucc Plo) = 0 := (hloIff v).mpr hv
      rw [this, neg_zero, zero_div]
    have h0 := hz 0 (gLoPoly_zero_eq_zero hR hsp D.hγδ D.hPne)
    have h3 := hz 3 hlo3; have h5 := hz 5 hlo5; have h6 := hz 6 hlo6
    have h2 : -eval 0 (pderiv (2 : Fin 7).castSucc Plo) / eval 0 (pderiv 7 Plo) = -α := by
      dsimp only [α]; field_simp [hPloA]; linear_combination -hg_sum
    rw [h0, h3, h5, h6, h2]
    dsimp only [α, β]; simp only [map_zero, zero_mul, zero_add, add_zero, map_neg]; ring
  have hup_c1 : PowerSeries.coeff 1 (solvedPS Pup) = ∑ v : Fin 7, C (Pi.single (M := fun _ => K) (4 : Fin 7) β' v) * X v := by
    rw [coeff_one_solvedPS hPup0 hPupA]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v = 4
    · subst hv; simp [β', Pi.single_eq_same]
    · have : eval 0 (pderiv v.castSucc Pup) = 0 := (hupIff v).mpr (hup_oth v hv)
      simp [← eval_zero, this, Pi.single_eq_of_ne hv]
  -- Construct the upper `SplitDatum` `D₁` with `γ₁ = subst0 a₁ (levelPivot R)` so `γ₁(a₂, a₃) = hPupv ≠ 0`!
  have hγ₁_eval : eval ![0, a₂, a₃, 0] (subst0 a₁ (levelPivot R)) = eval ![a₁, a₂, a₃, 0] (levelPivot R) := by
    rw [eval_subst0]
  have hδ₁_eval : eval ![0, a₂, a₃, 0] (subst0 a₁ (levelConst R)) = eval ![a₁, a₂, a₃, 0] (levelConst R) := by
    rw [eval_subst0]
  have hγ₁ne : subst0 a₁ (levelPivot R) ≠ 0 := fun h0 => hPupv (by rw [← hγ₁_eval, h0, map_zero])
  have hγ₁δ₁ : subst0 a₁ (levelPivot R) * levelConst R = subst0 a₁ (levelConst R) * levelPivot R :=
    subst0_levelPivot_mul_levelConst hR hsp a₁
  have hgLo_of_D : ∀ v : Fin 7, gLoPoly R D.γ D.δ v = 0 →
      gLoPoly R (subst0 a₁ (levelPivot R)) (subst0 a₁ (levelConst R)) v = 0 := by
    intro v hv
    have hmul : D.γ * levelPivot R * gLoPoly R (subst0 a₁ (levelPivot R)) (subst0 a₁ (levelConst R)) v = 0 := by
      have h1 : D.γ * subst0 a₁ (levelConst R) * levelPivot R = D.δ * subst0 a₁ (levelPivot R) * levelPivot R := by
        linear_combination -D.γ * hγ₁δ₁ + subst0 a₁ (levelPivot R) * D.hγδ
      have h2 : D.γ * subst0 a₁ (levelConst R) = D.δ * subst0 a₁ (levelPivot R) :=
        mul_right_cancel₀ D.hPne h1
      unfold gLoPoly at hv ⊢
      linear_combination levelPivot R * subst0 a₁ (levelPivot R) * hv -
        levelPivot R * lvGradA R v * h2
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero D.hγne D.hPne)
  -- Build a `SplitDatum` `D₁` (with `upPivotPoly` dummy? No: `pderiv_solvedPS_level_eq_zero` only uses `D.γ, D.δ, D.hγ0, D.hγ3, D.hδ0, D.hδ3, D.hγδ`!)
  -- Wait: even simpler! `D₁ : SplitDatum R` needs `upPivotPoly ≠ 0`? Let's check: `pderiv_solvedPS_level_eq_zero`
  -- does NOT use `hUpne`, only `D.γ, D.δ`! Wait: `SplitDatum` bundles `hUpne`, so we can just check
  -- whether `upPivotPoly R γ₁ δ₁ ≠ 0`: since `D.γ * δ₁ = D.δ * γ₁`, `eval_clearUp` at `(a₁, a₂)` gives
  -- `γ₁(a₁, a₂)^3 * levelPivot(a₁, a₂, a₃)` which is nonzero at generic `(a₁, a₂)`!
  -- Actually, even better: `D.γ * δ₁ = D.δ * γ₁` gives `D.γ^3 * upPivotPoly R γ₁ δ₁ = γ₁^3 * upPivotPoly R D.γ D.δ ≠ 0`!
  have hUp₁ne : upPivotPoly R (subst0 a₁ (levelPivot R)) (subst0 a₁ (levelConst R)) ≠ 0 := by
    have h2 : D.γ * subst0 a₁ (levelConst R) = D.δ * subst0 a₁ (levelPivot R) :=
      mul_right_cancel₀ D.hPne (by linear_combination -D.γ * hγ₁δ₁ + subst0 a₁ (levelPivot R) * D.hγδ)
    have hmul : D.γ ^ 3 * upPivotPoly R (subst0 a₁ (levelPivot R)) (subst0 a₁ (levelConst R)) =
        subst0 a₁ (levelPivot R) ^ 3 * upPivotPoly R D.γ D.δ := by
      refine MvPolynomial.funext fun z => ?_
      simp only [map_mul, map_pow]
      by_cases hγz : eval ![0, z 1, z 2, 0] D.γ = 0
      · have h0 : eval z D.γ = 0 := by
          have h1 := O2ConjSInfra.eval_update_of_notMem_vars D.hγ0 z 0
          have h2' := O2ConjSInfra.eval_update_of_notMem_vars D.hγ3 (update z 0 0) 0
          have hu : update (update z 0 0) 3 0 = ![0, z 1, z 2, 0] := by funext i; fin_cases i <;> simp [update]
          rw [hu] at h2'; rw [← h1, ← h2', hγz]
        by_cases hγ₁z : eval ![0, z 1, z 2, 0] (subst0 a₁ (levelPivot R)) = 0
        · have h0' : eval z (subst0 a₁ (levelPivot R)) = 0 := by
            have h1 := O2ConjSInfra.eval_update_of_notMem_vars (notMem_vars_subst0_zero a₁ (levelPivot R)) z 0
            have h2' := O2ConjSInfra.eval_update_of_notMem_vars
              (notMem_vars_subst0 (c := a₁) (notMem_vars_levelPivot_three hR)) (update z 0 0) 0
            have hu : update (update z 0 0) 3 0 = ![0, z 1, z 2, 0] := by funext i; fin_cases i <;> simp [update]
            rw [hu] at h2'; rw [← h1, ← h2', hγ₁z]
          simp [h0, h0']
        · -- Wait: `D.γ(z) = 0` and `γ₁(z) ≠ 0` => `D.δ(z) = 0` => `upPivotPoly R D.γ D.δ (z) = 0`!
          have hδz : eval ![0, z 1, z 2, 0] D.δ = 0 := by
            have he := congrArg (MvPolynomial.eval ![0, z 1, z 2, 0]) h2
            simp only [map_mul, hγz, zero_mul] at he
            exact (mul_eq_zero.mp he.symm).resolve_right hγ₁z
          have hUpz : eval z (upPivotPoly R D.γ D.δ) = 0 := by
            have hU0 := notMem_vars_clearUp_of (p := levelPivot R) (d := 3) (k := 0) (by decide) (by decide) D.hγ0 D.hδ0
            have hU3 := notMem_vars_clearUp_of (p := levelPivot R) (d := 3) (k := 3) (by decide) (by decide) D.hγ3 D.hδ3
            have h1 := O2ConjSInfra.eval_update_of_notMem_vars hU0 z 0
            have h2' := O2ConjSInfra.eval_update_of_notMem_vars hU3 (update z 0 0) 0
            have hu : update (update z 0 0) 3 0 = ![0, z 1, z 2, 0] := by funext i; fin_cases i <;> simp [update]
            rw [hu] at h2'; unfold upPivotPoly; rw [← h1, ← h2']
            unfold clearUp
            rw [map_sum]
            refine Finset.sum_eq_zero fun k _ => ?_
            rw [map_mul, map_mul, map_pow, map_neg, map_pow, hδz, neg_zero, hγz]
            by_cases hk : k 2 = 0
            · rw [hk]; simp
            · rw [zero_pow hk, mul_zero, zero_mul]
          simp [h0, hUpz]
      · by_cases hγ₁z : eval ![0, z 1, z 2, 0] (subst0 a₁ (levelPivot R)) = 0
        · have h0' : eval z (subst0 a₁ (levelPivot R)) = 0 := by
            have h1 := O2ConjSInfra.eval_update_of_notMem_vars (notMem_vars_subst0_zero a₁ (levelPivot R)) z 0
            have h2' := O2ConjSInfra.eval_update_of_notMem_vars
              (notMem_vars_subst0 (c := a₁) (notMem_vars_levelPivot_three hR)) (update z 0 0) 0
            have hu : update (update z 0 0) 3 0 = ![0, z 1, z 2, 0] := by funext i; fin_cases i <;> simp [update]
            rw [hu] at h2'; rw [← h1, ← h2', hγ₁z]
          have hδ₁z : eval ![0, z 1, z 2, 0] (subst0 a₁ (levelConst R)) = 0 := by
            have he := congrArg (MvPolynomial.eval ![0, z 1, z 2, 0]) h2
            simp only [map_mul, hγ₁z, mul_zero] at he
            exact (mul_eq_zero.mp he).resolve_left hγz
          have hUp₁z : eval z (upPivotPoly R (subst0 a₁ (levelPivot R)) (subst0 a₁ (levelConst R))) = 0 := by
            have hU0 := notMem_vars_clearUp_of (p := levelPivot R) (d := 3) (k := 0) (by decide) (by decide)
              (notMem_vars_subst0_zero a₁ (levelPivot R)) (notMem_vars_subst0_zero a₁ (levelConst R))
            have hU3 := notMem_vars_clearUp_of (p := levelPivot R) (d := 3) (k := 3) (by decide) (by decide)
              (notMem_vars_subst0 (c := a₁) (notMem_vars_levelPivot_three hR))
              (notMem_vars_subst0 (c := a₁) (notMem_vars_levelConst_three hR))
            have h1 := O2ConjSInfra.eval_update_of_notMem_vars hU0 z 0
            have h2' := O2ConjSInfra.eval_update_of_notMem_vars hU3 (update z 0 0) 0
            have hu : update (update z 0 0) 3 0 = ![0, z 1, z 2, 0] := by funext i; fin_cases i <;> simp [update]
            rw [hu] at h2'; unfold upPivotPoly; rw [← h1, ← h2']
            unfold clearUp
            rw [map_sum]
            refine Finset.sum_eq_zero fun k _ => ?_
            rw [map_mul, map_mul, map_pow, map_neg, map_pow, hδ₁z, neg_zero, hγ₁z]
            by_cases hk : k 2 = 0
            · rw [hk]; simp
            · rw [zero_pow hk, mul_zero, zero_mul]
          simp [h0', hUp₁z]
        · have heq_rat : -eval ![0, z 1, z 2, 0] (subst0 a₁ (levelConst R)) /
              eval ![0, z 1, z 2, 0] (subst0 a₁ (levelPivot R)) =
              -eval ![0, z 1, z 2, 0] D.δ / eval ![0, z 1, z 2, 0] D.γ := by
            have he := congrArg (MvPolynomial.eval ![0, z 1, z 2, 0]) h2
            simp only [map_mul] at he
            field_simp [hγz, hγ₁z]; linear_combination -he
          have hind : ∀ (p : MvPolynomial (Fin 4) K), (0 : Fin 4) ∉ p.vars → (3 : Fin 4) ∉ p.vars →
              eval z p = eval ![0, z 1, z 2, 0] p := fun p hp0 hp3 => by
            have h1 := O2ConjSInfra.eval_update_of_notMem_vars hp0 z 0
            have h2' := O2ConjSInfra.eval_update_of_notMem_vars hp3 (update z 0 0) 0
            have hu : update (update z 0 0) 3 0 = ![0, z 1, z 2, 0] := by funext i; fin_cases i <;> simp [update]
            rw [hu] at h2'; exact (h2'.trans h1).symm
          rw [hind D.γ D.hγ0 D.hγ3,
            hind (subst0 a₁ (levelPivot R)) (notMem_vars_subst0_zero a₁ _)
              (notMem_vars_subst0 (notMem_vars_levelPivot_three hR)),
            hind (upPivotPoly R _ _)
              (notMem_vars_clearUp_of (by decide) (by decide) (notMem_vars_subst0_zero a₁ _) (notMem_vars_subst0_zero a₁ _))
              (notMem_vars_clearUp_of (by decide) (by decide)
                (notMem_vars_subst0 (notMem_vars_levelPivot_three hR))
                (notMem_vars_subst0 (notMem_vars_levelConst_three hR))),
            hind (upPivotPoly R D.γ D.δ)
              (notMem_vars_clearUp_of (by decide) (by decide) D.hγ0 D.hδ0)
              (notMem_vars_clearUp_of (by decide) (by decide) D.hγ3 D.hδ3)]
          unfold upPivotPoly
          rw [eval_clearUp (notMem_vars_levelPivot_three hR) (degreeOf_two_levelPivot_le hR) (z 1) (z 2) hγ₁z,
            eval_clearUp (notMem_vars_levelPivot_three hR) (degreeOf_two_levelPivot_le hR) (z 1) (z 2) hγz,
            heq_rat]
          ring
    intro h0; rw [h0, mul_zero] at hmul
    exact mul_ne_zero (pow_ne_zero 3 hγ₁ne) D.hUpne hmul.symm
  let D₁ : SplitDatum R :=
    { γ := subst0 a₁ (levelPivot R)
      δ := subst0 a₁ (levelConst R)
      hγ0 := notMem_vars_subst0_zero a₁ _
      hγ3 := notMem_vars_subst0 (notMem_vars_levelPivot_three hR)
      hδ0 := notMem_vars_subst0_zero a₁ _
      hδ3 := notMem_vars_subst0 (notMem_vars_levelConst_three hR)
      hγne := hγ₁ne
      hPne := D.hPne
      hγδ := hγ₁δ₁
      hUpne := hUp₁ne }
  have hPup_Λ : ∀ v : Fin 7, gLoPoly R D.γ D.δ v = 0 →
      ∀ k : ℕ, restrΛ (pderiv v (PowerSeries.coeff k (solvedPS Pup))) = 0 := fun v hv k =>
    pderiv_solvedPS_level_eq_zero hR D₁ (hgLo_of_D v hv)
      (by dsimp only [D₁]; rwa [hγ₁_eval])
      (by dsimp only [D₁]; rw [hγ₁_eval, hδ₁_eval]) hPupv k
  -- Now prove by strong induction on `n` that `solvedPS Plo = psRestrictF {0, 1, 2, 4} (solvedPS Plo)`
  -- and `solvedPS Pup = psRestrictF {4} (solvedPS Pup)`!
  have hrig : ∀ n : ℕ,
      PowerSeries.coeff n (solvedPS Plo) = PowerSeries.coeff n (psRestrictF {0, 1, 2, 4} (solvedPS Plo)) ∧
      PowerSeries.coeff n (solvedPS Pup) = PowerSeries.coeff n (psRestrictF {4} (solvedPS Pup)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases lt_or_ge n 2 with hlt | hn2
      · interval_cases n
        · simp [PowerSeries.coeff_zero_eq_constantCoeff, (isFormalRule_solvedPS hPlo0 hPloA).1,
            (isFormalRule_solvedPS hPup0 hPupA).1, psRestrictF]
        · constructor
          · simp only [psRestrictF, PowerSeries.coeff_mk, hlo_c1, map_add, map_mul, map_sub,
              algHom_C, algebraMap_eq]
            simp [restrictF]
          · simp only [psRestrictF, PowerSeries.coeff_mk, hup_c1, map_sum, map_mul, algHom_C,
              algebraMap_eq]
            refine Finset.sum_congr rfl fun v _ => ?_
            by_cases hv : v = 4
            · subst hv; simp [restrictF]
            · simp [Pi.single_eq_of_ne hv]
      · set Q := PowerSeries.coeff n (solvedPS Plo) -
            PowerSeries.coeff n (psRestrictF {0, 1, 2, 4} (solvedPS Plo))
        set Q' := PowerSeries.coeff n (solvedPS Pup) -
            PowerSeries.coeff n (psRestrictF {4} (solvedPS Pup))
        have hcons_F := formalPairCons_edge4_restrict (solvedPS Plo) (solvedPS Pup)
        have hkern : ∀ i j : Fin 4,
            pairLinOp (C α * (X 1 - X 2) + C β * X 4) (Pi.single 4 β') Q Q' i =
            pairLinOp (C α * (X 1 - X 2) + C β * X 4) (Pi.single 4 β') Q Q' j := by
          intro i j
          have h1 := first_deviation (isFormalRule_solvedPS hPlo0 hPloA)
            (isFormalRule_solvedPS hPup0 hPupA)
            (isFormalRule_psRestrictF _ (isFormalRule_solvedPS hPlo0 hPloA))
            (isFormalRule_psRestrictF _ (isFormalRule_solvedPS hPup0 hPupA))
            hn2 (fun k hk => (ih k hk).1) (fun k hk => (ih k hk).2) hup_c1 i
          have h2 := first_deviation (isFormalRule_solvedPS hPlo0 hPloA)
            (isFormalRule_solvedPS hPup0 hPupA)
            (isFormalRule_psRestrictF _ (isFormalRule_solvedPS hPlo0 hPloA))
            (isFormalRule_psRestrictF _ (isFormalRule_solvedPS hPup0 hPupA))
            hn2 (fun k hk => (ih k hk).1) (fun k hk => (ih k hk).2) hup_c1 j
          rw [hlo_c1] at h1 h2
          rw [← h1, ← h2, hcons i j, hcons_F i j]
        have hQ'hom : Q'.IsHomogeneous n :=
          ((isFormalRule_solvedPS hPup0 hPupA).2 n).sub
            ((isFormalRule_psRestrictF _ (isFormalRule_solvedPS hPup0 hPupA)).2 n)
        have hres_idem : ∀ (F : Finset (Fin 7)) (p : MvPolynomial (Fin 7) K),
            restrictF F (restrictF F p) = restrictF F p := fun F p => by
          have hcomp : (restrictF (K := K) F).comp (restrictF F) = restrictF F := by
            apply MvPolynomial.algHom_ext; intro i
            by_cases hi : i ∈ F <;> simp [restrictF, hi]
          exact AlgHom.congr_fun hcomp p
        have hQres : restrictF {0, 1, 2, 4} Q = 0 := by
          dsimp only [Q]; simp only [psRestrictF, PowerSeries.coeff_mk, map_sub, hres_idem, sub_self]
        have hQ'res : restrictF {4} Q' = 0 := by
          dsimp only [Q']; simp only [psRestrictF, PowerSeries.coeff_mk, map_sub, hres_idem, sub_self]
        have hQ'ma : ∀ v : Fin 7, v ≠ 4 → Q'.degreeOf v ≤ 1 := by
          have hcomp := (compat_solvedPS_sub_restrict (polyMA_trAt _ R) hPup0 hPupA {4}
            (fun k hk => by rw [map_sub, (ih k hk).2, sub_self])).1
          intro v hv
          have := hcomp v (by simp [hv])
          simpa [Q'] using this
        have hpderiv_res4 : ∀ v : Fin 7, v ≠ 4 → ∀ p : MvPolynomial (Fin 7) K,
            pderiv v (restrictF {4} p) = 0 := fun v hv p => by
          refine pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval (σ := Fin 7) (K := K) fun l _ => ?_)
          split_ifs with hl
          · rw [Finset.mem_singleton] at hl; subst hl; intro h'; rw [vars_X, Finset.mem_singleton] at h'; exact hv h'
          · simp
        have hQ'Λ0 : restrΛ (pderiv 0 Q') = 0 := by
          dsimp only [Q']; simp only [psRestrictF, PowerSeries.coeff_mk, map_sub,
            hpderiv_res4 0 (by decide), sub_zero]
          exact hPup_Λ 0 (gLoPoly_zero_eq_zero hR hsp D.hγδ D.hPne) n
        have hQ'Λ12 : α = 0 → restrΛ (pderiv 1 Q') = 0 ∧ restrΛ (pderiv 2 Q') = 0 := by
          intro hα0
          have hg1 : gLoPoly R D.γ D.δ 1 = 0 := by
            have hp1 : eval 0 (pderiv (1 : Fin 7).castSucc Plo) = 0 := by
              dsimp only [α] at hα0
              exact neg_eq_zero.mp ((div_eq_zero_iff.mp hα0).resolve_right hPloA)
            exact (hloIff 1).mp hp1
          have hg2 : gLoPoly R D.γ D.δ 2 = 0 := by rw [hg1, zero_add] at hsum12; exact hsum12
          constructor
          · dsimp only [Q']; simp only [psRestrictF, PowerSeries.coeff_mk, map_sub,
              hpderiv_res4 1 (by decide), sub_zero]
            exact hPup_Λ 1 hg1 n
          · dsimp only [Q']; simp only [psRestrictF, PowerSeries.coeff_mk, map_sub,
              hpderiv_res4 2 (by decide), sub_zero]
            exact hPup_Λ 2 hg2 n
        obtain ⟨hQ0, hQ'0⟩ := edge4_kernel_zero hβ hβ' hn2 hQ'hom hQres hQ'res hQ'ma hQ'Λ0 hQ'Λ12 hkern
        exact ⟨sub_eq_zero.mp hQ0, sub_eq_zero.mp hQ'0⟩
  -- Therefore `solvedPS Pup` is free of `X 0`, contradicting `Irreducible R ∧ R.vars = univ`!
  have hRup0 : eval (loPt a₁ a₂ a₃ a₄) R = 0 := by rw [ha4]; exact eval_loPt_solve hR hupS
  have hRupA : eval (loPt a₁ a₂ a₃ a₄) (pderiv 7 R) ≠ 0 := by
    have := grad_trAt_zero hR (loPt a₁ a₂ a₃ a₄) 7; unfold O2Thm5Segre.grad at this
    rw [← this]; exact hPupA
  refine false_of_solvedPS_missing_var hR hIrr hvars (loPt a₁ a₂ a₃ a₄) hRup0 hRupA 0 fun k => ?_
  rw [(hrig k).2]
  simp only [psRestrictF, PowerSeries.coeff_mk]
  unfold restrictF
  refine notMem_vars_aeval (σ := Fin 7) (K := K) fun l _ => ?_
  split_ifs with hl
  · rw [Finset.mem_singleton] at hl; subst hl; rw [vars_X]; simp
  · simp

/-- **Theorem 92.4 (`e = 5`)**: an irreducible full-support multiaffine GA split rule with a
regular level datum cannot have edge type `IsEdge5`. -/
theorem not_edge5 [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (hIrr : Irreducible R) (hvars : R.vars = Finset.univ)
    (hGA : GenericAgree (evalP R)) (hsp : SplitLevel R) (D : SplitDatum R)
    (hE : IsEdge5 R D) : False := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  classical
  obtain ⟨hup5, hup_oth, hlo5, hlo2, hlo4, hlo6, hsum13⟩ := hE
  let H : MvPolynomial (Fin 4) K := if gLoPoly R D.γ D.δ 1 = 0 then 1 else gLoPoly R D.γ D.δ 1
  have hH3 : (3 : Fin 4) ∉ H.vars := by
    dsimp only [H]; split_ifs
    · simp
    · exact notMem_vars_gLoPoly_three hR D.hγ3 D.hδ3 1
  have hHne : H ≠ 0 := by dsimp only [H]; split_ifs with h; exact one_ne_zero; exact h
  obtain ⟨a₀, a₁, a₂, hγv, hPv, hPupv, hHv, ha3, ha4, _, hloIff, hupIff⟩ :=
    exists_generic_levelDatum hR hGA D H hH3 hHne
  set a₃ := -eval ![0, a₁, a₂, 0] D.δ / eval ![0, a₁, a₂, 0] D.γ
  set a₄ := -eval ![a₁, a₂, a₃, 0] (levelConst R) / eval ![a₁, a₂, a₃, 0] (levelPivot R)
  have hloS : slope (evalP R) (loPt a₀ a₁ a₂ 0) ≠ 0 := by rwa [slope_evalP_loPt hR]
  have hupS : slope (evalP R) (loPt a₁ a₂ a₃ 0) ≠ 0 := by rwa [slope_evalP_loPt hR]
  set Plo := trAt (loPt a₀ a₁ a₂ a₃) R
  set Pup := trAt (loPt a₁ a₂ a₃ a₄) R
  have hcons := formalPairCons_of_levelDatum hR hGA hloS ha3 hupS ha4
  have hPlo0 : eval 0 Plo = 0 := by
    change eval (fun _ => (0 : K)) (trAt _ R) = 0
    rw [eval_zero_trAt hR, ha3]; exact eval_loPt_solve hR hloS
  have hPup0 : eval 0 Pup = 0 := by
    change eval (fun _ => (0 : K)) (trAt _ R) = 0
    rw [eval_zero_trAt hR, ha4]; exact eval_loPt_solve hR hupS
  have hPloA : eval 0 (pderiv 7 Plo) ≠ 0 := by
    change eval (fun _ => (0 : K)) (pderiv 7 (trAt _ R)) ≠ 0
    have := grad_trAt_zero hR (loPt a₀ a₁ a₂ a₃) 7; unfold O2Thm5Segre.grad at this; rw [this]
    have h7 : rename levelMap (pderiv 7 R) = levelPivot R := by
      rw [levelPivot, levelPoly, pderiv_rename_sum, Finset.sum_eq_single (7 : Fin 8)]
      · simp [levelMap]
      · intro b _ hb; rw [ite_eq_right_iff]; intro h; exfalso; revert hb h; fin_cases b <;> decide
      · intro h; exact absurd (Finset.mem_univ _) h
    have hl : loPt a₀ a₁ a₂ a₃ = ![a₀, a₁, a₂, a₃] ∘ levelMap := by
      funext i; fin_cases i <;> simp [loPt, levelMap]
    have he : eval (loPt a₀ a₁ a₂ a₃) (pderiv 7 R) = eval ![a₀, a₁, a₂, a₃] (levelPivot R) := by
      rw [← h7, eval_rename, hl]
    rw [he, eval_levelPivot_indep hR]; exact hPv
  have hPupA : eval 0 (pderiv 7 Pup) ≠ 0 := by
    change eval (fun _ => (0 : K)) (pderiv 7 (trAt _ R)) ≠ 0
    have := grad_trAt_zero hR (loPt a₁ a₂ a₃ a₄) 7; unfold O2Thm5Segre.grad at this; rw [this]
    have h7 : rename levelMap (pderiv 7 R) = levelPivot R := by
      rw [levelPivot, levelPoly, pderiv_rename_sum, Finset.sum_eq_single (7 : Fin 8)]
      · simp [levelMap]
      · intro b _ hb; rw [ite_eq_right_iff]; intro h; exfalso; revert hb h; fin_cases b <;> decide
      · intro h; exact absurd (Finset.mem_univ _) h
    have hl : loPt a₁ a₂ a₃ a₄ = ![a₁, a₂, a₃, a₄] ∘ levelMap := by
      funext i; fin_cases i <;> simp [loPt, levelMap]
    have he : eval (loPt a₁ a₂ a₃ a₄) (pderiv 7 R) = eval ![a₁, a₂, a₃, a₄] (levelPivot R) := by
      rw [← h7, eval_rename, hl]
    rw [he, eval_levelPivot_indep hR]; exact hPupv
  let α : K := -eval 0 (pderiv (1 : Fin 7).castSucc Plo) / eval 0 (pderiv 7 Plo)
  let β : K := -eval 0 (pderiv (5 : Fin 7).castSucc Plo) / eval 0 (pderiv 7 Plo)
  let β' : K := -eval 0 (pderiv (5 : Fin 7).castSucc Pup) / eval 0 (pderiv 7 Pup)
  have hβ : β ≠ 0 := by
    dsimp only [β]; refine div_ne_zero (neg_ne_zero.mpr ?_) hPloA
    intro h0; exact hlo5 ((hloIff 5).mp h0)
  have hβ' : β' ≠ 0 := by
    dsimp only [β']; refine div_ne_zero (neg_ne_zero.mpr ?_) hPupA
    intro h0; exact hup5 ((hupIff 5).mp h0)
  have hg_sum : eval 0 (pderiv (1 : Fin 7).castSucc Plo) + eval 0 (pderiv (3 : Fin 7).castSucc Plo) = 0 := by
    have hev := congrArg (MvPolynomial.eval ![a₀, a₁, a₂, 0]) hsum13
    simp only [map_add, map_zero, eval_gLoPoly hR D.hγ0 D.hδ0 _ a₀ a₁ a₂ hγv] at hev
    have htr : ∀ v : Fin 7, eval 0 (pderiv v.castSucc Plo) = eval (loPt a₀ a₁ a₂ a₃) (pderiv v.castSucc R) :=
      fun v => grad_trAt_zero hR (loPt a₀ a₁ a₂ a₃) v.castSucc
    rw [htr 1, htr 3]
    have hmul : eval ![0, a₁, a₂, 0] D.γ * (eval (loPt a₀ a₁ a₂ a₃) (pderiv (1 : Fin 7).castSucc R) +
        eval (loPt a₀ a₁ a₂ a₃) (pderiv (3 : Fin 7).castSucc R)) = 0 := by
      dsimp only [a₃]; linear_combination hev
    exact (mul_eq_zero.mp hmul).resolve_left hγv
  have hlo_c1 : PowerSeries.coeff 1 (solvedPS Plo) = C α * (X 1 - X 3) + C β * X 5 := by
    rw [coeff_one_solvedPS hPlo0 hPloA, Fin.sum_univ_seven]
    have hz : ∀ v : Fin 7, gLoPoly R D.γ D.δ v = 0 →
        -eval 0 (pderiv v.castSucc Plo) / eval 0 (pderiv 7 Plo) = 0 := fun v hv => by
      have : eval 0 (pderiv v.castSucc Plo) = 0 := (hloIff v).mpr hv
      rw [this, neg_zero, zero_div]
    have h0 := hz 0 (gLoPoly_zero_eq_zero hR hsp D.hγδ D.hPne)
    have h2 := hz 2 hlo2; have h4 := hz 4 hlo4; have h6 := hz 6 hlo6
    have h3 : -eval 0 (pderiv (3 : Fin 7).castSucc Plo) / eval 0 (pderiv 7 Plo) = -α := by
      dsimp only [α]; field_simp [hPloA]; linear_combination -hg_sum
    rw [h0, h2, h3, h4, h6]
    dsimp only [α, β]; simp only [map_zero, zero_mul, zero_add, add_zero, map_neg]; ring
  have hup_c1 : PowerSeries.coeff 1 (solvedPS Pup) = ∑ v : Fin 7, C (Pi.single (M := fun _ => K) (5 : Fin 7) β' v) * X v := by
    rw [coeff_one_solvedPS hPup0 hPupA]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v = 5
    · subst hv; simp [β', Pi.single_eq_same]
    · have : eval 0 (pderiv v.castSucc Pup) = 0 := (hupIff v).mpr (hup_oth v hv)
      simp [← eval_zero, this, Pi.single_eq_of_ne hv]
  -- Upper `SplitDatum` `D₁` with `γ₁ = subst0 a₁ (levelPivot R)`
  have hγ₁_eval : eval ![0, a₂, a₃, 0] (subst0 a₁ (levelPivot R)) = eval ![a₁, a₂, a₃, 0] (levelPivot R) := by
    rw [eval_subst0]
  have hδ₁_eval : eval ![0, a₂, a₃, 0] (subst0 a₁ (levelConst R)) = eval ![a₁, a₂, a₃, 0] (levelConst R) := by
    rw [eval_subst0]
  have hγ₁ne : subst0 a₁ (levelPivot R) ≠ 0 := fun h0 => hPupv (by rw [← hγ₁_eval, h0, map_zero])
  have hγ₁δ₁ : subst0 a₁ (levelPivot R) * levelConst R = subst0 a₁ (levelConst R) * levelPivot R :=
    subst0_levelPivot_mul_levelConst hR hsp a₁
  have hgLo_of_D : ∀ v : Fin 7, gLoPoly R D.γ D.δ v = 0 →
      gLoPoly R (subst0 a₁ (levelPivot R)) (subst0 a₁ (levelConst R)) v = 0 := by
    intro v hv
    have hmul : D.γ * levelPivot R * gLoPoly R (subst0 a₁ (levelPivot R)) (subst0 a₁ (levelConst R)) v = 0 := by
      have h2 : D.γ * subst0 a₁ (levelConst R) = D.δ * subst0 a₁ (levelPivot R) :=
        mul_right_cancel₀ D.hPne (by linear_combination -D.γ * hγ₁δ₁ + subst0 a₁ (levelPivot R) * D.hγδ)
      unfold gLoPoly at hv ⊢
      linear_combination levelPivot R * subst0 a₁ (levelPivot R) * hv -
        levelPivot R * lvGradA R v * h2
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero D.hγne D.hPne)
  have hUp₁ne : upPivotPoly R (subst0 a₁ (levelPivot R)) (subst0 a₁ (levelConst R)) ≠ 0 := by
    have h2 : D.γ * subst0 a₁ (levelConst R) = D.δ * subst0 a₁ (levelPivot R) :=
      mul_right_cancel₀ D.hPne (by linear_combination -D.γ * hγ₁δ₁ + subst0 a₁ (levelPivot R) * D.hγδ)
    have hmul : D.γ ^ 3 * upPivotPoly R (subst0 a₁ (levelPivot R)) (subst0 a₁ (levelConst R)) =
        subst0 a₁ (levelPivot R) ^ 3 * upPivotPoly R D.γ D.δ := by
      refine MvPolynomial.funext fun z => ?_
      simp only [map_mul, map_pow]
      by_cases hγz : eval ![0, z 1, z 2, 0] D.γ = 0
      · have h0 : eval z D.γ = 0 := by
          have h1 := O2ConjSInfra.eval_update_of_notMem_vars D.hγ0 z 0
          have h2' := O2ConjSInfra.eval_update_of_notMem_vars D.hγ3 (update z 0 0) 0
          have hu : update (update z 0 0) 3 0 = ![0, z 1, z 2, 0] := by funext i; fin_cases i <;> simp [update]
          rw [hu] at h2'; rw [← h1, ← h2', hγz]
        by_cases hγ₁z : eval ![0, z 1, z 2, 0] (subst0 a₁ (levelPivot R)) = 0
        · have h0' : eval z (subst0 a₁ (levelPivot R)) = 0 := by
            have h1 := O2ConjSInfra.eval_update_of_notMem_vars (notMem_vars_subst0_zero a₁ (levelPivot R)) z 0
            have h2' := O2ConjSInfra.eval_update_of_notMem_vars
              (notMem_vars_subst0 (c := a₁) (notMem_vars_levelPivot_three hR)) (update z 0 0) 0
            have hu : update (update z 0 0) 3 0 = ![0, z 1, z 2, 0] := by funext i; fin_cases i <;> simp [update]
            rw [hu] at h2'; rw [← h1, ← h2', hγ₁z]
          simp [h0, h0']
        · have hδz : eval ![0, z 1, z 2, 0] D.δ = 0 := by
            have he := congrArg (MvPolynomial.eval ![0, z 1, z 2, 0]) h2
            simp only [map_mul, hγz, zero_mul] at he
            exact (mul_eq_zero.mp he.symm).resolve_right hγ₁z
          have hUpz : eval z (upPivotPoly R D.γ D.δ) = 0 := by
            have hU0 := notMem_vars_clearUp_of (p := levelPivot R) (d := 3) (k := 0) (by decide) (by decide) D.hγ0 D.hδ0
            have hU3 := notMem_vars_clearUp_of (p := levelPivot R) (d := 3) (k := 3) (by decide) (by decide) D.hγ3 D.hδ3
            have h1 := O2ConjSInfra.eval_update_of_notMem_vars hU0 z 0
            have h2' := O2ConjSInfra.eval_update_of_notMem_vars hU3 (update z 0 0) 0
            have hu : update (update z 0 0) 3 0 = ![0, z 1, z 2, 0] := by funext i; fin_cases i <;> simp [update]
            rw [hu] at h2'; unfold upPivotPoly; rw [← h1, ← h2']
            unfold clearUp; rw [map_sum]
            refine Finset.sum_eq_zero fun k _ => ?_
            rw [map_mul, map_mul, map_pow, map_neg, map_pow, hδz, neg_zero, hγz]
            by_cases hk : k 2 = 0
            · rw [hk]; simp
            · rw [zero_pow hk, mul_zero, zero_mul]
          simp [h0, hUpz]
      · by_cases hγ₁z : eval ![0, z 1, z 2, 0] (subst0 a₁ (levelPivot R)) = 0
        · have h0' : eval z (subst0 a₁ (levelPivot R)) = 0 := by
            have h1 := O2ConjSInfra.eval_update_of_notMem_vars (notMem_vars_subst0_zero a₁ (levelPivot R)) z 0
            have h2' := O2ConjSInfra.eval_update_of_notMem_vars
              (notMem_vars_subst0 (c := a₁) (notMem_vars_levelPivot_three hR)) (update z 0 0) 0
            have hu : update (update z 0 0) 3 0 = ![0, z 1, z 2, 0] := by funext i; fin_cases i <;> simp [update]
            rw [hu] at h2'; rw [← h1, ← h2', hγ₁z]
          have hδ₁z : eval ![0, z 1, z 2, 0] (subst0 a₁ (levelConst R)) = 0 := by
            have he := congrArg (MvPolynomial.eval ![0, z 1, z 2, 0]) h2
            simp only [map_mul, hγ₁z, mul_zero] at he
            exact (mul_eq_zero.mp he).resolve_left hγz
          have hUp₁z : eval z (upPivotPoly R (subst0 a₁ (levelPivot R)) (subst0 a₁ (levelConst R))) = 0 := by
            have hU0 := notMem_vars_clearUp_of (p := levelPivot R) (d := 3) (k := 0) (by decide) (by decide)
              (notMem_vars_subst0_zero a₁ (levelPivot R)) (notMem_vars_subst0_zero a₁ (levelConst R))
            have hU3 := notMem_vars_clearUp_of (p := levelPivot R) (d := 3) (k := 3) (by decide) (by decide)
              (notMem_vars_subst0 (c := a₁) (notMem_vars_levelPivot_three hR))
              (notMem_vars_subst0 (c := a₁) (notMem_vars_levelConst_three hR))
            have h1 := O2ConjSInfra.eval_update_of_notMem_vars hU0 z 0
            have h2' := O2ConjSInfra.eval_update_of_notMem_vars hU3 (update z 0 0) 0
            have hu : update (update z 0 0) 3 0 = ![0, z 1, z 2, 0] := by funext i; fin_cases i <;> simp [update]
            rw [hu] at h2'; unfold upPivotPoly; rw [← h1, ← h2']
            unfold clearUp; rw [map_sum]
            refine Finset.sum_eq_zero fun k _ => ?_
            rw [map_mul, map_mul, map_pow, map_neg, map_pow, hδ₁z, neg_zero, hγ₁z]
            by_cases hk : k 2 = 0
            · rw [hk]; simp
            · rw [zero_pow hk, mul_zero, zero_mul]
          simp [h0', hUp₁z]
        · have heq_rat : -eval ![0, z 1, z 2, 0] (subst0 a₁ (levelConst R)) /
              eval ![0, z 1, z 2, 0] (subst0 a₁ (levelPivot R)) =
              -eval ![0, z 1, z 2, 0] D.δ / eval ![0, z 1, z 2, 0] D.γ := by
            have he := congrArg (MvPolynomial.eval ![0, z 1, z 2, 0]) h2
            simp only [map_mul] at he; field_simp [hγz, hγ₁z]; linear_combination -he
          have hind : ∀ (p : MvPolynomial (Fin 4) K), (0 : Fin 4) ∉ p.vars → (3 : Fin 4) ∉ p.vars →
              eval z p = eval ![0, z 1, z 2, 0] p := fun p hp0 hp3 => by
            have h1 := O2ConjSInfra.eval_update_of_notMem_vars hp0 z 0
            have h2' := O2ConjSInfra.eval_update_of_notMem_vars hp3 (update z 0 0) 0
            have hu : update (update z 0 0) 3 0 = ![0, z 1, z 2, 0] := by funext i; fin_cases i <;> simp [update]
            rw [hu] at h2'; exact (h2'.trans h1).symm
          rw [hind D.γ D.hγ0 D.hγ3,
            hind (subst0 a₁ (levelPivot R)) (notMem_vars_subst0_zero a₁ _)
              (notMem_vars_subst0 (notMem_vars_levelPivot_three hR)),
            hind (upPivotPoly R _ _)
              (notMem_vars_clearUp_of (by decide) (by decide) (notMem_vars_subst0_zero a₁ _) (notMem_vars_subst0_zero a₁ _))
              (notMem_vars_clearUp_of (by decide) (by decide)
                (notMem_vars_subst0 (notMem_vars_levelPivot_three hR))
                (notMem_vars_subst0 (notMem_vars_levelConst_three hR))),
            hind (upPivotPoly R D.γ D.δ)
              (notMem_vars_clearUp_of (by decide) (by decide) D.hγ0 D.hδ0)
              (notMem_vars_clearUp_of (by decide) (by decide) D.hγ3 D.hδ3)]
          unfold upPivotPoly
          rw [eval_clearUp (notMem_vars_levelPivot_three hR) (degreeOf_two_levelPivot_le hR) (z 1) (z 2) hγ₁z,
            eval_clearUp (notMem_vars_levelPivot_three hR) (degreeOf_two_levelPivot_le hR) (z 1) (z 2) hγz,
            heq_rat]; ring
    intro h0; rw [h0, mul_zero] at hmul
    exact mul_ne_zero (pow_ne_zero 3 hγ₁ne) D.hUpne hmul.symm
  let D₁ : SplitDatum R :=
    { γ := subst0 a₁ (levelPivot R), δ := subst0 a₁ (levelConst R)
      hγ0 := notMem_vars_subst0_zero a₁ _
      hγ3 := notMem_vars_subst0 (notMem_vars_levelPivot_three hR)
      hδ0 := notMem_vars_subst0_zero a₁ _
      hδ3 := notMem_vars_subst0 (notMem_vars_levelConst_three hR)
      hγne := hγ₁ne, hPne := D.hPne, hγδ := hγ₁δ₁, hUpne := hUp₁ne }
  have hPup_Λ : ∀ v : Fin 7, gLoPoly R D.γ D.δ v = 0 →
      ∀ k : ℕ, restrΛ (pderiv v (PowerSeries.coeff k (solvedPS Pup))) = 0 := fun v hv k =>
    pderiv_solvedPS_level_eq_zero hR D₁ (hgLo_of_D v hv)
      (by dsimp only [D₁]; rwa [hγ₁_eval])
      (by dsimp only [D₁]; rw [hγ₁_eval, hδ₁_eval]) hPupv k
  have hrig : ∀ n : ℕ,
      PowerSeries.coeff n (solvedPS Plo) = PowerSeries.coeff n (psRestrictF {0, 1, 3, 5} (solvedPS Plo)) ∧
      PowerSeries.coeff n (solvedPS Pup) = PowerSeries.coeff n (psRestrictF {5} (solvedPS Pup)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases lt_or_ge n 2 with hlt | hn2
      · interval_cases n
        · simp [PowerSeries.coeff_zero_eq_constantCoeff, (isFormalRule_solvedPS hPlo0 hPloA).1,
            (isFormalRule_solvedPS hPup0 hPupA).1, psRestrictF]
        · constructor
          · simp only [psRestrictF, PowerSeries.coeff_mk, hlo_c1, map_add, map_mul, map_sub,
              algHom_C, algebraMap_eq]
            simp [restrictF]
          · simp only [psRestrictF, PowerSeries.coeff_mk, hup_c1, map_sum, map_mul, algHom_C,
              algebraMap_eq]
            refine Finset.sum_congr rfl fun v _ => ?_
            by_cases hv : v = 5
            · subst hv; simp [restrictF]
            · simp [Pi.single_eq_of_ne hv]
      · set Q := PowerSeries.coeff n (solvedPS Plo) -
            PowerSeries.coeff n (psRestrictF {0, 1, 3, 5} (solvedPS Plo))
        set Q' := PowerSeries.coeff n (solvedPS Pup) -
            PowerSeries.coeff n (psRestrictF {5} (solvedPS Pup))
        have hcons_F := formalPairCons_edge5_restrict (solvedPS Plo) (solvedPS Pup)
        have hkern : ∀ i j : Fin 4,
            pairLinOp (C α * (X 1 - X 3) + C β * X 5) (Pi.single 5 β') Q Q' i =
            pairLinOp (C α * (X 1 - X 3) + C β * X 5) (Pi.single 5 β') Q Q' j := by
          intro i j
          have h1 := first_deviation (isFormalRule_solvedPS hPlo0 hPloA)
            (isFormalRule_solvedPS hPup0 hPupA)
            (isFormalRule_psRestrictF _ (isFormalRule_solvedPS hPlo0 hPloA))
            (isFormalRule_psRestrictF _ (isFormalRule_solvedPS hPup0 hPupA))
            hn2 (fun k hk => (ih k hk).1) (fun k hk => (ih k hk).2) hup_c1 i
          have h2 := first_deviation (isFormalRule_solvedPS hPlo0 hPloA)
            (isFormalRule_solvedPS hPup0 hPupA)
            (isFormalRule_psRestrictF _ (isFormalRule_solvedPS hPlo0 hPloA))
            (isFormalRule_psRestrictF _ (isFormalRule_solvedPS hPup0 hPupA))
            hn2 (fun k hk => (ih k hk).1) (fun k hk => (ih k hk).2) hup_c1 j
          rw [hlo_c1] at h1 h2
          rw [← h1, ← h2, hcons i j, hcons_F i j]
        have hQ'hom : Q'.IsHomogeneous n :=
          ((isFormalRule_solvedPS hPup0 hPupA).2 n).sub
            ((isFormalRule_psRestrictF _ (isFormalRule_solvedPS hPup0 hPupA)).2 n)
        have hres_idem : ∀ (F : Finset (Fin 7)) (p : MvPolynomial (Fin 7) K),
            restrictF F (restrictF F p) = restrictF F p := fun F p => by
          have hcomp : (restrictF (K := K) F).comp (restrictF F) = restrictF F := by
            apply MvPolynomial.algHom_ext; intro i
            by_cases hi : i ∈ F <;> simp [restrictF, hi]
          exact AlgHom.congr_fun hcomp p
        have hQres : restrictF {0, 1, 3, 5} Q = 0 := by
          dsimp only [Q]; simp only [psRestrictF, PowerSeries.coeff_mk, map_sub, hres_idem, sub_self]
        have hQ'res : restrictF {5} Q' = 0 := by
          dsimp only [Q']; simp only [psRestrictF, PowerSeries.coeff_mk, map_sub, hres_idem, sub_self]
        have hQ'ma : ∀ v : Fin 7, v ≠ 5 → Q'.degreeOf v ≤ 1 := by
          have hcomp := (compat_solvedPS_sub_restrict (polyMA_trAt _ R) hPup0 hPupA {5}
            (fun k hk => by rw [map_sub, (ih k hk).2, sub_self])).1
          intro v hv; have := hcomp v (by simp [hv]); simpa [Q'] using this
        have hpderiv_res5 : ∀ v : Fin 7, v ≠ 5 → ∀ p : MvPolynomial (Fin 7) K,
            pderiv v (restrictF {5} p) = 0 := fun v hv p => by
          refine pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval (σ := Fin 7) (K := K) fun l _ => ?_)
          split_ifs with hl
          · rw [Finset.mem_singleton] at hl; subst hl; intro h'; rw [vars_X, Finset.mem_singleton] at h'; exact hv h'
          · simp
        have hQ'Λ0 : restrΛ (pderiv 0 Q') = 0 := by
          dsimp only [Q']; simp only [psRestrictF, PowerSeries.coeff_mk, map_sub,
            hpderiv_res5 0 (by decide), sub_zero]
          exact hPup_Λ 0 (gLoPoly_zero_eq_zero hR hsp D.hγδ D.hPne) n
        have hQ'Λ46 : α = 0 → restrΛ (pderiv 4 Q') = 0 ∧ restrΛ (pderiv 6 Q') = 0 := by
          intro _
          constructor
          · dsimp only [Q']; simp only [psRestrictF, PowerSeries.coeff_mk, map_sub,
              hpderiv_res5 4 (by decide), sub_zero]
            exact hPup_Λ 4 hlo4 n
          · dsimp only [Q']; simp only [psRestrictF, PowerSeries.coeff_mk, map_sub,
              hpderiv_res5 6 (by decide), sub_zero]
            exact hPup_Λ 6 hlo6 n
        obtain ⟨hQ0, hQ'0⟩ := edge5_kernel_zero hβ hβ' hn2 hQ'hom hQres hQ'res hQ'ma hQ'Λ0 hQ'Λ46 hkern
        exact ⟨sub_eq_zero.mp hQ0, sub_eq_zero.mp hQ'0⟩
  have hRup0 : eval (loPt a₁ a₂ a₃ a₄) R = 0 := by rw [ha4]; exact eval_loPt_solve hR hupS
  have hRupA : eval (loPt a₁ a₂ a₃ a₄) (pderiv 7 R) ≠ 0 := by
    have := grad_trAt_zero hR (loPt a₁ a₂ a₃ a₄) 7; unfold O2Thm5Segre.grad at this
    rw [← this]; exact hPupA
  refine false_of_solvedPS_missing_var hR hIrr hvars (loPt a₁ a₂ a₃ a₄) hRup0 hRupA 0 fun k => ?_
  rw [(hrig k).2]
  simp only [psRestrictF, PowerSeries.coeff_mk]
  unfold restrictF
  refine notMem_vars_aeval (σ := Fin 7) (K := K) fun l _ => ?_
  split_ifs with hl
  · rw [Finset.mem_singleton] at hl; subst hl; rw [vars_X]; simp
  · simp

/-- **Theorem 92.4 (`e = 6`)**: by reversal symmetry `psRev`, reduces directly to `edge4_kernel_zero`. -/
theorem not_edge6 [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (hIrr : Irreducible R) (hvars : R.vars = Finset.univ)
    (hGA : GenericAgree (evalP R)) (hsp : SplitLevel R) (D : SplitDatum R)
    (hE : IsEdge6 R D) : False := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  classical
  obtain ⟨hup6, hup_oth, hlo6, hlo1, hlo4, hlo5, hsum23⟩ := hE
  let H : MvPolynomial (Fin 4) K := if gLoPoly R D.γ D.δ 3 = 0 then 1 else gLoPoly R D.γ D.δ 3
  have hH3 : (3 : Fin 4) ∉ H.vars := by
    dsimp only [H]; split_ifs
    · simp
    · exact notMem_vars_gLoPoly_three hR D.hγ3 D.hδ3 3
  have hHne : H ≠ 0 := by dsimp only [H]; split_ifs with h; exact one_ne_zero; exact h
  obtain ⟨a₀, a₁, a₂, hγv, hPv, hPupv, hHv, ha3, ha4, _, hloIff, hupIff⟩ :=
    exists_generic_levelDatum hR hGA D H hH3 hHne
  set a₃ := -eval ![0, a₁, a₂, 0] D.δ / eval ![0, a₁, a₂, 0] D.γ
  set a₄ := -eval ![a₁, a₂, a₃, 0] (levelConst R) / eval ![a₁, a₂, a₃, 0] (levelPivot R)
  have hloS : slope (evalP R) (loPt a₀ a₁ a₂ 0) ≠ 0 := by rwa [slope_evalP_loPt hR]
  have hupS : slope (evalP R) (loPt a₁ a₂ a₃ 0) ≠ 0 := by rwa [slope_evalP_loPt hR]
  set Plo := trAt (loPt a₀ a₁ a₂ a₃) R
  set Pup := trAt (loPt a₁ a₂ a₃ a₄) R
  have hcons := formalPairCons_psRev (formalPairCons_of_levelDatum hR hGA hloS ha3 hupS ha4)
  have hPlo0 : eval 0 Plo = 0 := by
    change eval (fun _ => (0 : K)) (trAt _ R) = 0
    rw [eval_zero_trAt hR, ha3]; exact eval_loPt_solve hR hloS
  have hPup0 : eval 0 Pup = 0 := by
    change eval (fun _ => (0 : K)) (trAt _ R) = 0
    rw [eval_zero_trAt hR, ha4]; exact eval_loPt_solve hR hupS
  have hPloA : eval 0 (pderiv 7 Plo) ≠ 0 := by
    change eval (fun _ => (0 : K)) (pderiv 7 (trAt _ R)) ≠ 0
    have := grad_trAt_zero hR (loPt a₀ a₁ a₂ a₃) 7; unfold O2Thm5Segre.grad at this; rw [this]
    have h7 : rename levelMap (pderiv 7 R) = levelPivot R := by
      rw [levelPivot, levelPoly, pderiv_rename_sum, Finset.sum_eq_single (7 : Fin 8)]
      · simp [levelMap]
      · intro b _ hb; rw [ite_eq_right_iff]; intro h; exfalso; revert hb h; fin_cases b <;> decide
      · intro h; exact absurd (Finset.mem_univ _) h
    have hl : loPt a₀ a₁ a₂ a₃ = ![a₀, a₁, a₂, a₃] ∘ levelMap := by
      funext i; fin_cases i <;> simp [loPt, levelMap]
    have he : eval (loPt a₀ a₁ a₂ a₃) (pderiv 7 R) = eval ![a₀, a₁, a₂, a₃] (levelPivot R) := by
      rw [← h7, eval_rename, hl]
    rw [he, eval_levelPivot_indep hR]; exact hPv
  have hPupA : eval 0 (pderiv 7 Pup) ≠ 0 := by
    change eval (fun _ => (0 : K)) (pderiv 7 (trAt _ R)) ≠ 0
    have := grad_trAt_zero hR (loPt a₁ a₂ a₃ a₄) 7; unfold O2Thm5Segre.grad at this; rw [this]
    have h7 : rename levelMap (pderiv 7 R) = levelPivot R := by
      rw [levelPivot, levelPoly, pderiv_rename_sum, Finset.sum_eq_single (7 : Fin 8)]
      · simp [levelMap]
      · intro b _ hb; rw [ite_eq_right_iff]; intro h; exfalso; revert hb h; fin_cases b <;> decide
      · intro h; exact absurd (Finset.mem_univ _) h
    have hl : loPt a₁ a₂ a₃ a₄ = ![a₁, a₂, a₃, a₄] ∘ levelMap := by
      funext i; fin_cases i <;> simp [loPt, levelMap]
    have he : eval (loPt a₁ a₂ a₃ a₄) (pderiv 7 R) = eval ![a₁, a₂, a₃, a₄] (levelPivot R) := by
      rw [← h7, eval_rename, hl]
    rw [he, eval_levelPivot_indep hR]; exact hPupv
  -- Reversed pair `(f_lo, f_up) = (psRev (solvedPS Plo), psRev (solvedPS Pup))` has `e = 4`!
  set f_lo := psRev (solvedPS Plo)
  set f_up := psRev (solvedPS Pup)
  let α : K := -eval 0 (pderiv (3 : Fin 7).castSucc Plo) / eval 0 (pderiv 7 Plo)
  let β : K := -eval 0 (pderiv (6 : Fin 7).castSucc Plo) / eval 0 (pderiv 7 Plo)
  let β' : K := -eval 0 (pderiv (6 : Fin 7).castSucc Pup) / eval 0 (pderiv 7 Pup)
  have hβ : β ≠ 0 := by
    dsimp only [β]; refine div_ne_zero (neg_ne_zero.mpr ?_) hPloA
    intro h0; exact hlo6 ((hloIff 6).mp h0)
  have hβ' : β' ≠ 0 := by
    dsimp only [β']; refine div_ne_zero (neg_ne_zero.mpr ?_) hPupA
    intro h0; exact hup6 ((hupIff 6).mp h0)
  have hg_sum : eval 0 (pderiv (2 : Fin 7).castSucc Plo) + eval 0 (pderiv (3 : Fin 7).castSucc Plo) = 0 := by
    have hev := congrArg (MvPolynomial.eval ![a₀, a₁, a₂, 0]) hsum23
    simp only [map_add, map_zero, eval_gLoPoly hR D.hγ0 D.hδ0 _ a₀ a₁ a₂ hγv] at hev
    have htr : ∀ v : Fin 7, eval 0 (pderiv v.castSucc Plo) = eval (loPt a₀ a₁ a₂ a₃) (pderiv v.castSucc R) :=
      fun v => grad_trAt_zero hR (loPt a₀ a₁ a₂ a₃) v.castSucc
    rw [htr 2, htr 3]
    have hmul : eval ![0, a₁, a₂, 0] D.γ * (eval (loPt a₀ a₁ a₂ a₃) (pderiv (2 : Fin 7).castSucc R) +
        eval (loPt a₀ a₁ a₂ a₃) (pderiv (3 : Fin 7).castSucc R)) = 0 := by
      dsimp only [a₃]; linear_combination hev
    exact (mul_eq_zero.mp hmul).resolve_left hγv
  have hlo_c1 : PowerSeries.coeff 1 f_lo = C α * (X 1 - X 2) + C β * X 4 := by
    dsimp only [f_lo, psRev]; rw [PowerSeries.coeff_mk, coeff_one_solvedPS hPlo0 hPloA,
      Fin.sum_univ_seven, map_add, map_add, map_add, map_add, map_add, map_add]
    have hz : ∀ v : Fin 7, gLoPoly R D.γ D.δ v = 0 →
        -eval 0 (pderiv v.castSucc Plo) / eval 0 (pderiv 7 Plo) = 0 := fun v hv => by
      have : eval 0 (pderiv v.castSucc Plo) = 0 := (hloIff v).mpr hv
      rw [this, neg_zero, zero_div]
    have h0 := hz 0 (gLoPoly_zero_eq_zero hR hsp D.hγδ D.hPne)
    have h1 := hz 1 hlo1; have h4 := hz 4 hlo4; have h5 := hz 5 hlo5
    have h2 : -eval 0 (pderiv (2 : Fin 7).castSucc Plo) / eval 0 (pderiv 7 Plo) = -α := by
      dsimp only [α]; field_simp [hPloA]; linear_combination -hg_sum
    rw [h0, h1, h2, h4, h5]
    dsimp only [α, β]
    simp only [map_mul, rename_C, rename_X, rev7, map_zero, zero_mul, zero_add, add_zero, map_neg]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.cons_val]
    ring
  have hup_c1 : PowerSeries.coeff 1 f_up = ∑ v : Fin 7, C (Pi.single (M := fun _ => K) (4 : Fin 7) β' v) * X v := by
    dsimp only [f_up, psRev]; rw [PowerSeries.coeff_mk, coeff_one_solvedPS hPup0 hPupA, map_sum]
    rw [Finset.sum_eq_single (6 : Fin 7), Finset.sum_eq_single (4 : Fin 7)]
    · simp [β', rev7]
    · intro v _ hv; simp [Pi.single_eq_of_ne hv]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro v _ hv
      have : eval 0 (pderiv v.castSucc Pup) = 0 := (hupIff v).mpr (hup_oth v hv)
      simp [← eval_zero, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Upper `SplitDatum` `D₁` with `γ₁ = subst0 a₁ (levelPivot R)`
  have hγ₁_eval : eval ![0, a₂, a₃, 0] (subst0 a₁ (levelPivot R)) = eval ![a₁, a₂, a₃, 0] (levelPivot R) := by
    rw [eval_subst0]
  have hδ₁_eval : eval ![0, a₂, a₃, 0] (subst0 a₁ (levelConst R)) = eval ![a₁, a₂, a₃, 0] (levelConst R) := by
    rw [eval_subst0]
  have hγ₁ne : subst0 a₁ (levelPivot R) ≠ 0 := fun h0 => hPupv (by rw [← hγ₁_eval, h0, map_zero])
  have hγ₁δ₁ : subst0 a₁ (levelPivot R) * levelConst R = subst0 a₁ (levelConst R) * levelPivot R :=
    subst0_levelPivot_mul_levelConst hR hsp a₁
  have hgLo_of_D : ∀ v : Fin 7, gLoPoly R D.γ D.δ v = 0 →
      gLoPoly R (subst0 a₁ (levelPivot R)) (subst0 a₁ (levelConst R)) v = 0 := by
    intro v hv
    have hmul : D.γ * levelPivot R * gLoPoly R (subst0 a₁ (levelPivot R)) (subst0 a₁ (levelConst R)) v = 0 := by
      have h2 : D.γ * subst0 a₁ (levelConst R) = D.δ * subst0 a₁ (levelPivot R) :=
        mul_right_cancel₀ D.hPne (by linear_combination -D.γ * hγ₁δ₁ + subst0 a₁ (levelPivot R) * D.hγδ)
      unfold gLoPoly at hv ⊢
      linear_combination levelPivot R * subst0 a₁ (levelPivot R) * hv -
        levelPivot R * lvGradA R v * h2
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero D.hγne D.hPne)
  have hUp₁ne : upPivotPoly R (subst0 a₁ (levelPivot R)) (subst0 a₁ (levelConst R)) ≠ 0 := by
    have h2 : D.γ * subst0 a₁ (levelConst R) = D.δ * subst0 a₁ (levelPivot R) :=
      mul_right_cancel₀ D.hPne (by linear_combination -D.γ * hγ₁δ₁ + subst0 a₁ (levelPivot R) * D.hγδ)
    have hmul : D.γ ^ 3 * upPivotPoly R (subst0 a₁ (levelPivot R)) (subst0 a₁ (levelConst R)) =
        subst0 a₁ (levelPivot R) ^ 3 * upPivotPoly R D.γ D.δ := by
      refine MvPolynomial.funext fun z => ?_
      simp only [map_mul, map_pow]
      by_cases hγz : eval ![0, z 1, z 2, 0] D.γ = 0
      · have h0 : eval z D.γ = 0 := by
          have h1 := O2ConjSInfra.eval_update_of_notMem_vars D.hγ0 z 0
          have h2' := O2ConjSInfra.eval_update_of_notMem_vars D.hγ3 (update z 0 0) 0
          have hu : update (update z 0 0) 3 0 = ![0, z 1, z 2, 0] := by funext i; fin_cases i <;> simp [update]
          rw [hu] at h2'; rw [← h1, ← h2', hγz]
        by_cases hγ₁z : eval ![0, z 1, z 2, 0] (subst0 a₁ (levelPivot R)) = 0
        · have h0' : eval z (subst0 a₁ (levelPivot R)) = 0 := by
            have h1 := O2ConjSInfra.eval_update_of_notMem_vars (notMem_vars_subst0_zero a₁ (levelPivot R)) z 0
            have h2' := O2ConjSInfra.eval_update_of_notMem_vars
              (notMem_vars_subst0 (c := a₁) (notMem_vars_levelPivot_three hR)) (update z 0 0) 0
            have hu : update (update z 0 0) 3 0 = ![0, z 1, z 2, 0] := by funext i; fin_cases i <;> simp [update]
            rw [hu] at h2'; rw [← h1, ← h2', hγ₁z]
          simp [h0, h0']
        · have hδz : eval ![0, z 1, z 2, 0] D.δ = 0 := by
            have he := congrArg (MvPolynomial.eval ![0, z 1, z 2, 0]) h2
            simp only [map_mul, hγz, zero_mul] at he
            exact (mul_eq_zero.mp he.symm).resolve_right hγ₁z
          have hUpz : eval z (upPivotPoly R D.γ D.δ) = 0 := by
            have hU0 := notMem_vars_clearUp_of (p := levelPivot R) (d := 3) (k := 0) (by decide) (by decide) D.hγ0 D.hδ0
            have hU3 := notMem_vars_clearUp_of (p := levelPivot R) (d := 3) (k := 3) (by decide) (by decide) D.hγ3 D.hδ3
            have h1 := O2ConjSInfra.eval_update_of_notMem_vars hU0 z 0
            have h2' := O2ConjSInfra.eval_update_of_notMem_vars hU3 (update z 0 0) 0
            have hu : update (update z 0 0) 3 0 = ![0, z 1, z 2, 0] := by funext i; fin_cases i <;> simp [update]
            rw [hu] at h2'; unfold upPivotPoly; rw [← h1, ← h2']
            unfold clearUp; rw [map_sum]
            refine Finset.sum_eq_zero fun k _ => ?_
            rw [map_mul, map_mul, map_pow, map_neg, map_pow, hδz, neg_zero, hγz]
            by_cases hk : k 2 = 0
            · rw [hk]; simp
            · rw [zero_pow hk, mul_zero, zero_mul]
          simp [h0, hUpz]
      · by_cases hγ₁z : eval ![0, z 1, z 2, 0] (subst0 a₁ (levelPivot R)) = 0
        · have h0' : eval z (subst0 a₁ (levelPivot R)) = 0 := by
            have h1 := O2ConjSInfra.eval_update_of_notMem_vars (notMem_vars_subst0_zero a₁ (levelPivot R)) z 0
            have h2' := O2ConjSInfra.eval_update_of_notMem_vars
              (notMem_vars_subst0 (c := a₁) (notMem_vars_levelPivot_three hR)) (update z 0 0) 0
            have hu : update (update z 0 0) 3 0 = ![0, z 1, z 2, 0] := by funext i; fin_cases i <;> simp [update]
            rw [hu] at h2'; rw [← h1, ← h2', hγ₁z]
          have hδ₁z : eval ![0, z 1, z 2, 0] (subst0 a₁ (levelConst R)) = 0 := by
            have he := congrArg (MvPolynomial.eval ![0, z 1, z 2, 0]) h2
            simp only [map_mul, hγ₁z, mul_zero] at he
            exact (mul_eq_zero.mp he).resolve_left hγz
          have hUp₁z : eval z (upPivotPoly R (subst0 a₁ (levelPivot R)) (subst0 a₁ (levelConst R))) = 0 := by
            have hU0 := notMem_vars_clearUp_of (p := levelPivot R) (d := 3) (k := 0) (by decide) (by decide)
              (notMem_vars_subst0_zero a₁ (levelPivot R)) (notMem_vars_subst0_zero a₁ (levelConst R))
            have hU3 := notMem_vars_clearUp_of (p := levelPivot R) (d := 3) (k := 3) (by decide) (by decide)
              (notMem_vars_subst0 (c := a₁) (notMem_vars_levelPivot_three hR))
              (notMem_vars_subst0 (c := a₁) (notMem_vars_levelConst_three hR))
            have h1 := O2ConjSInfra.eval_update_of_notMem_vars hU0 z 0
            have h2' := O2ConjSInfra.eval_update_of_notMem_vars hU3 (update z 0 0) 0
            have hu : update (update z 0 0) 3 0 = ![0, z 1, z 2, 0] := by funext i; fin_cases i <;> simp [update]
            rw [hu] at h2'; unfold upPivotPoly; rw [← h1, ← h2']
            unfold clearUp; rw [map_sum]
            refine Finset.sum_eq_zero fun k _ => ?_
            rw [map_mul, map_mul, map_pow, map_neg, map_pow, hδ₁z, neg_zero, hγ₁z]
            by_cases hk : k 2 = 0
            · rw [hk]; simp
            · rw [zero_pow hk, mul_zero, zero_mul]
          simp [h0', hUp₁z]
        · have heq_rat : -eval ![0, z 1, z 2, 0] (subst0 a₁ (levelConst R)) /
              eval ![0, z 1, z 2, 0] (subst0 a₁ (levelPivot R)) =
              -eval ![0, z 1, z 2, 0] D.δ / eval ![0, z 1, z 2, 0] D.γ := by
            have he := congrArg (MvPolynomial.eval ![0, z 1, z 2, 0]) h2
            simp only [map_mul] at he; field_simp [hγz, hγ₁z]; linear_combination -he
          have hind : ∀ (p : MvPolynomial (Fin 4) K), (0 : Fin 4) ∉ p.vars → (3 : Fin 4) ∉ p.vars →
              eval z p = eval ![0, z 1, z 2, 0] p := fun p hp0 hp3 => by
            have h1 := O2ConjSInfra.eval_update_of_notMem_vars hp0 z 0
            have h2' := O2ConjSInfra.eval_update_of_notMem_vars hp3 (update z 0 0) 0
            have hu : update (update z 0 0) 3 0 = ![0, z 1, z 2, 0] := by funext i; fin_cases i <;> simp [update]
            rw [hu] at h2'; exact (h2'.trans h1).symm
          rw [hind D.γ D.hγ0 D.hγ3,
            hind (subst0 a₁ (levelPivot R)) (notMem_vars_subst0_zero a₁ _)
              (notMem_vars_subst0 (notMem_vars_levelPivot_three hR)),
            hind (upPivotPoly R _ _)
              (notMem_vars_clearUp_of (by decide) (by decide) (notMem_vars_subst0_zero a₁ _) (notMem_vars_subst0_zero a₁ _))
              (notMem_vars_clearUp_of (by decide) (by decide)
                (notMem_vars_subst0 (notMem_vars_levelPivot_three hR))
                (notMem_vars_subst0 (notMem_vars_levelConst_three hR))),
            hind (upPivotPoly R D.γ D.δ)
              (notMem_vars_clearUp_of (by decide) (by decide) D.hγ0 D.hδ0)
              (notMem_vars_clearUp_of (by decide) (by decide) D.hγ3 D.hδ3)]
          unfold upPivotPoly
          rw [eval_clearUp (notMem_vars_levelPivot_three hR) (degreeOf_two_levelPivot_le hR) (z 1) (z 2) hγ₁z,
            eval_clearUp (notMem_vars_levelPivot_three hR) (degreeOf_two_levelPivot_le hR) (z 1) (z 2) hγz,
            heq_rat]; ring
    intro h0; rw [h0, mul_zero] at hmul
    exact mul_ne_zero (pow_ne_zero 3 hγ₁ne) D.hUpne hmul.symm
  let D₁ : SplitDatum R :=
    { γ := subst0 a₁ (levelPivot R), δ := subst0 a₁ (levelConst R)
      hγ0 := notMem_vars_subst0_zero a₁ _
      hγ3 := notMem_vars_subst0 (notMem_vars_levelPivot_three hR)
      hδ0 := notMem_vars_subst0_zero a₁ _
      hδ3 := notMem_vars_subst0 (notMem_vars_levelConst_three hR)
      hγne := hγ₁ne, hPne := D.hPne, hγδ := hγ₁δ₁, hUpne := hUp₁ne }
  have hPup_Λ : ∀ v : Fin 7, gLoPoly R D.γ D.δ v = 0 →
      ∀ k : ℕ, restrΛ (pderiv (rev7 v) (PowerSeries.coeff k f_up)) = 0 := fun v hv k => by
    dsimp only [f_up, psRev]; rw [PowerSeries.coeff_mk, restrΛ_pderiv_psRev]
    exact pderiv_solvedPS_level_eq_zero hR D₁ (hgLo_of_D v hv)
      (by dsimp only [D₁]; rwa [hγ₁_eval])
      (by dsimp only [D₁]; rw [hγ₁_eval, hδ₁_eval]) hPupv k
  have hrev_res4 : ∀ k : ℕ,
      restrictF {4} (PowerSeries.coeff k f_up) = rename rev7 (restrictF {6} (PowerSeries.coeff k (solvedPS Pup))) := by
    intro k; dsimp only [f_up, psRev]; rw [PowerSeries.coeff_mk]
    have hcomp : (restrictF (K := K) {4}).comp (rename rev7) = (rename rev7).comp (restrictF {6}) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [restrictF, rev7]
    exact AlgHom.congr_fun hcomp (PowerSeries.coeff k (solvedPS Pup))
  have hrig : ∀ n : ℕ,
      PowerSeries.coeff n f_lo = PowerSeries.coeff n (psRestrictF {0, 1, 2, 4} f_lo) ∧
      PowerSeries.coeff n f_up = PowerSeries.coeff n (psRestrictF {4} f_up) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases lt_or_ge n 2 with hlt | hn2
      · interval_cases n
        · constructor <;> simp [f_lo, f_up, PowerSeries.coeff_zero_eq_constantCoeff,
            (isFormalRule_psRev (isFormalRule_solvedPS hPlo0 hPloA)).1,
            (isFormalRule_psRev (isFormalRule_solvedPS hPup0 hPupA)).1, psRestrictF]
        · constructor
          · simp only [psRestrictF, PowerSeries.coeff_mk, hlo_c1, map_add, map_mul, map_sub,
              algHom_C, algebraMap_eq]
            simp [restrictF]
          · simp only [psRestrictF, PowerSeries.coeff_mk, hup_c1, map_sum, map_mul, algHom_C,
              algebraMap_eq]
            refine Finset.sum_congr rfl fun v _ => ?_
            by_cases hv : v = 4
            · subst hv; simp [restrictF]
            · simp [Pi.single_eq_of_ne hv]
      · set Q := PowerSeries.coeff n f_lo - PowerSeries.coeff n (psRestrictF {0, 1, 2, 4} f_lo)
        set Q' := PowerSeries.coeff n f_up - PowerSeries.coeff n (psRestrictF {4} f_up)
        have hcons_F := formalPairCons_edge4_restrict f_lo f_up
        have hkern : ∀ i j : Fin 4,
            pairLinOp (C α * (X 1 - X 2) + C β * X 4) (Pi.single 4 β') Q Q' i =
            pairLinOp (C α * (X 1 - X 2) + C β * X 4) (Pi.single 4 β') Q Q' j := by
          intro i j
          have h1 := first_deviation (isFormalRule_psRev (isFormalRule_solvedPS hPlo0 hPloA))
            (isFormalRule_psRev (isFormalRule_solvedPS hPup0 hPupA))
            (isFormalRule_psRestrictF _ (isFormalRule_psRev (isFormalRule_solvedPS hPlo0 hPloA)))
            (isFormalRule_psRestrictF _ (isFormalRule_psRev (isFormalRule_solvedPS hPup0 hPupA)))
            hn2 (fun k hk => (ih k hk).1) (fun k hk => (ih k hk).2) hup_c1 i
          have h2 := first_deviation (isFormalRule_psRev (isFormalRule_solvedPS hPlo0 hPloA))
            (isFormalRule_psRev (isFormalRule_solvedPS hPup0 hPupA))
            (isFormalRule_psRestrictF _ (isFormalRule_psRev (isFormalRule_solvedPS hPlo0 hPloA)))
            (isFormalRule_psRestrictF _ (isFormalRule_psRev (isFormalRule_solvedPS hPup0 hPupA)))
            hn2 (fun k hk => (ih k hk).1) (fun k hk => (ih k hk).2) hup_c1 j
          rw [hlo_c1] at h1 h2
          rw [← h1, ← h2, hcons i j, hcons_F i j]
        have hQ'hom : Q'.IsHomogeneous n :=
          ((isFormalRule_psRev (isFormalRule_solvedPS hPup0 hPupA)).2 n).sub
            ((isFormalRule_psRestrictF _ (isFormalRule_psRev (isFormalRule_solvedPS hPup0 hPupA))).2 n)
        have hres_idem : ∀ (F : Finset (Fin 7)) (p : MvPolynomial (Fin 7) K),
            restrictF F (restrictF F p) = restrictF F p := fun F p => by
          have hcomp : (restrictF (K := K) F).comp (restrictF F) = restrictF F := by
            apply MvPolynomial.algHom_ext; intro i
            by_cases hi : i ∈ F <;> simp [restrictF, hi]
          exact AlgHom.congr_fun hcomp p
        have hQres : restrictF {0, 1, 2, 4} Q = 0 := by
          dsimp only [Q]; simp only [psRestrictF, PowerSeries.coeff_mk, map_sub, hres_idem, sub_self]
        have hQ'res : restrictF {4} Q' = 0 := by
          dsimp only [Q']; simp only [psRestrictF, PowerSeries.coeff_mk, map_sub, hres_idem, sub_self]
        have hQ'ma : ∀ v : Fin 7, v ≠ 4 → Q'.degreeOf v ≤ 1 := by
          have hmin6 : ∀ k < n, PowerSeries.coeff k (solvedPS Pup - psRestrictF {6} (solvedPS Pup)) = 0 := by
            intro k hk
            rw [map_sub, sub_eq_zero]
            have hbi := (Function.Involutive.bijective rev7_invol).1
            refine rename_injective rev7 hbi ?_
            have h2 := (ih k hk).2
            have hrk := hrev_res4 k
            simp only [f_up, psRev, psRestrictF, PowerSeries.coeff_mk] at h2 hrk ⊢
            rw [← hrk]; exact h2
          have hcomp := (compat_solvedPS_sub_restrict (polyMA_trAt _ R) hPup0 hPupA {6} hmin6).1
          intro v hv
          have hv6 : rev7 v ≠ 6 := fun h => hv (by have := congrArg rev7 h; rwa [rev7_invol] at this)
          have hdeg6 := hcomp (rev7 v) (by simp [hv6])
          have hQ'_eq : Q' = rename rev7 (PowerSeries.coeff n (solvedPS Pup - psRestrictF {6} (solvedPS Pup))) := by
            have hrn := hrev_res4 n
            dsimp only [Q']; simp only [f_up, psRev, psRestrictF, PowerSeries.coeff_mk, map_sub] at hrn ⊢
            rw [← hrn]
          rw [hQ'_eq]
          rw [degreeOf_le_iff] at hdeg6 ⊢
          intro m hm
          have hbi := Function.Involutive.bijective rev7_invol
          have h1 := coeff_rename_mapDomain rev7 hbi.1
            (PowerSeries.coeff n (solvedPS Pup - psRestrictF {6} (solvedPS Pup)))
            (Finsupp.mapDomain rev7 m)
          have hinv : Finsupp.mapDomain rev7 (Finsupp.mapDomain rev7 m) = m := by
            rw [← Finsupp.mapDomain_comp, show rev7 ∘ rev7 = id from funext rev7_invol, Finsupp.mapDomain_id]
          rw [hinv] at h1
          have hmem : Finsupp.mapDomain rev7 m ∈ (PowerSeries.coeff n (solvedPS Pup - psRestrictF {6} (solvedPS Pup))).support := by
            rw [mem_support_iff, ← h1]; exact mem_support_iff.mp hm
          have hle := hdeg6 (Finsupp.mapDomain rev7 m) hmem
          rwa [Finsupp.mapDomain_apply_of_injective hbi.1] at hle
        have hpderiv_res4 : ∀ v : Fin 7, v ≠ 4 → ∀ p : MvPolynomial (Fin 7) K,
            pderiv v (restrictF {4} p) = 0 := fun v hv p => by
          refine pderiv_eq_zero_of_notMem_vars (notMem_vars_aeval (σ := Fin 7) (K := K) fun l _ => ?_)
          split_ifs with hl
          · rw [Finset.mem_singleton] at hl; subst hl; intro h'; rw [vars_X, Finset.mem_singleton] at h'; exact hv h'
          · simp
        have hQ'Λ0 : restrΛ (pderiv 0 Q') = 0 := by
          dsimp only [Q']; simp only [psRestrictF, PowerSeries.coeff_mk, map_sub,
            hpderiv_res4 0 (by decide), sub_zero]
          exact hPup_Λ 0 (gLoPoly_zero_eq_zero hR hsp D.hγδ D.hPne) n
        have hQ'Λ12 : α = 0 → restrΛ (pderiv 1 Q') = 0 ∧ restrΛ (pderiv 2 Q') = 0 := by
          intro hα0
          have hg3 : gLoPoly R D.γ D.δ 3 = 0 := by
            have hp3 : eval 0 (pderiv (3 : Fin 7).castSucc Plo) = 0 := by
              dsimp only [α] at hα0
              exact neg_eq_zero.mp ((div_eq_zero_iff.mp hα0).resolve_right hPloA)
            exact (hloIff 3).mp hp3
          have hg2 : gLoPoly R D.γ D.δ 2 = 0 := by rw [hg3, add_zero] at hsum23; exact hsum23
          constructor
          · dsimp only [Q']; simp only [psRestrictF, PowerSeries.coeff_mk, map_sub,
              hpderiv_res4 1 (by decide), sub_zero]
            exact hPup_Λ 3 hg3 n
          · dsimp only [Q']; simp only [psRestrictF, PowerSeries.coeff_mk, map_sub,
              hpderiv_res4 2 (by decide), sub_zero]
            exact hPup_Λ 2 hg2 n
        obtain ⟨hQ0, hQ'0⟩ := edge4_kernel_zero hβ hβ' hn2 hQ'hom hQres hQ'res hQ'ma hQ'Λ0 hQ'Λ12 hkern
        exact ⟨sub_eq_zero.mp hQ0, sub_eq_zero.mp hQ'0⟩
  have hRup0 : eval (loPt a₁ a₂ a₃ a₄) R = 0 := by rw [ha4]; exact eval_loPt_solve hR hupS
  have hRupA : eval (loPt a₁ a₂ a₃ a₄) (pderiv 7 R) ≠ 0 := by
    have := grad_trAt_zero hR (loPt a₁ a₂ a₃ a₄) 7; unfold O2Thm5Segre.grad at this
    rw [← this]; exact hPupA
  refine false_of_solvedPS_missing_var hR hIrr hvars (loPt a₁ a₂ a₃ a₄) hRup0 hRupA 0 fun k => ?_
  have hk := (hrig k).2
  have hrk := hrev_res4 k
  simp only [f_up, psRev, psRestrictF, PowerSeries.coeff_mk] at hk hrk
  rw [hrk] at hk
  have hbi := (Function.Involutive.bijective rev7_invol).1
  have h6 := rename_injective rev7 hbi hk
  rw [h6]; unfold restrictF
  refine notMem_vars_aeval (σ := Fin 7) (K := K) fun l _ => ?_
  split_ifs with hl
  · rw [Finset.mem_singleton] at hl; subst hl; rw [vars_X]; simp
  · simp

/-- **Theorem 92.4 (combined)**: an irreducible full-support multiaffine GA split rule with a
regular level datum cannot have any edge type `e ∈ {4, 5, 6}`. -/
theorem not_edge [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (hIrr : Irreducible R) (hvars : R.vars = Finset.univ)
    (hGA : GenericAgree (evalP R)) (hsp : SplitLevel R) (D : SplitDatum R)
    (hE : IsEdge4 R D ∨ IsEdge5 R D ∨ IsEdge6 R D) : False := by
  rcases hE with h4 | h5 | h6
  · exact not_edge4 hR hIrr hvars hGA hsp D h4
  · exact not_edge5 hR hIrr hvars hGA hsp D h5
  · exact not_edge6 hR hIrr hvars hGA hsp D h6

end

end IntegrableSystems.CubeType.O2ResidualRReg
