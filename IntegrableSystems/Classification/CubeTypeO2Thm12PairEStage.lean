module

public import IntegrableSystems.Classification.CubeTypeO2Thm12PairEGauge
public import IntegrableSystems.Classification.CubeTypeO2Thm12PairESub
public import IntegrableSystems.Classification.CubeTypeO2Thm12StageM1M1M1S1
public import IntegrableSystems.Classification.CubeTypeO2Thm12StageM1M1M1S2
public import IntegrableSystems.Classification.CubeTypeO2Thm12StageM1M1M1S3
public import IntegrableSystems.Classification.CubeTypeO2Thm12StageM1M1M1S4
public import IntegrableSystems.Classification.CubeTypeO2Thm12StageM1M1M1S5
public import IntegrableSystems.Classification.CubeTypeO2Thm12StageM1M1M1S6

/-!
# Theorem 10 (e): the stage chain `M1M1M1S1..S6` for pairs in the stage frame (ticket O2F-23)

`chainE`: for a pair in the stage frame (first jets `cZ = (−1,1,1,1,−1,−1,−1,1)` on both sides, `G₅`
pivots `G5PivE` normalised) the six stages give, with `c = cfOf2 Plo Pup`:

* `c 5 = c 9 = c 18 = c 65 = 0`, `c 33 + c 129 = 0` (stage 2 squares);
* the tables of stages 1 and 3;
* `c 7 · c 129 = c 19 · c 129 = 0` (stage 4);
* if `c 129 = 0`: the table of stage 5 (all `[]`, the degree-`4` coefficients vanish) and
  `c 7 + c 19 = 0` (stage 6).

Not claimed: the identification of the candidates (see `CubeTypeO2Thm12PairE`).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm12PairEStage

open Function Finset MvPolynomial JetCert TropicalCross
open O2MainConditional O2Thm5Segre O2Thm5Cases O2Thm5Family O2Thm5Normal O2Thm5Ident
  O2Thm5Statement O2Thm5KernelBridge O2Thm5SignCase O2Thm5ParamRig O2SepIrr O2PairTower
  O2Thm12Pair O2Thm12 O2Thm12Rigidity O2Thm12PairParam O2Thm12PairGauge O2Thm12PairRig
  O2Thm12PairA O2Thm12PairStage QuarticBinomials O2Thm12PairSign O2Thm12PairEGauge
  O2Thm12Stage

theorem mem2 : ∀ p ∈ M1M1M1S2.tbl, p ∈ M1M1M1S1.tblOut := by decide +kernel
theorem mem3 : ∀ p ∈ M1M1M1S3.tbl, p ∈ M1M1M1S1.tblOut := by decide +kernel
theorem mem4 : ∀ p ∈ M1M1M1S4.tbl, p ∈ M1M1M1S1.tblOut ++ M1M1M1S3.tblOut := by decide +kernel
theorem mem5 : ∀ p ∈ M1M1M1S5.tbl, p ∈ M1M1M1S1.tblOut ++ M1M1M1S3.tblOut := by decide +kernel
theorem mem6 : ∀ p ∈ M1M1M1S6.tbl,
    p ∈ M1M1M1S1.tblOut ++ M1M1M1S3.tblOut ++ M1M1M1S5.tblOut := by decide +kernel

noncomputable section

variable {K : Type*} [Field K]

/-- A square that vanishes. -/
theorem eq_zero_of_sq {x : K} (h : x * x = 0) : x = 0 := mul_self_eq_zero.mp h

theorem chainE [Infinite K] [CharZero K] {Plo Pup : MvPolynomial (Fin 8) K} (hPl : PolyMA Plo)
    (hPu : PolyMA Pup) (hT : PairTower Plo Pup)
    (h0l : MvPolynomial.eval (fun _ ↦ (0 : K)) Plo = 0)
    (h0u : MvPolynomial.eval (fun _ ↦ (0 : K)) Pup = 0)
    (hgl : ∀ v, grad Plo 0 v = (M1M1M1S1.cZ v : K)) (hgu : ∀ v, grad Pup 0 v = (M1M1M1S1.cZ v : K))
    (hpiv : G5PivE Plo Pup) :
    (∀ p ∈ M1M1M1S1.tblOut, FPoly.eval p.2 (cfOf2 Plo Pup) = cfOf2 Plo Pup p.1) ∧
    cfOf2 Plo Pup 5 = 0 ∧ cfOf2 Plo Pup 9 = 0 ∧ cfOf2 Plo Pup 18 = 0 ∧ cfOf2 Plo Pup 65 = 0 ∧
    cfOf2 Plo Pup 33 + cfOf2 Plo Pup 129 = 0 ∧
    (∀ p ∈ M1M1M1S3.tblOut, FPoly.eval p.2 (cfOf2 Plo Pup) = cfOf2 Plo Pup p.1) ∧
    cfOf2 Plo Pup 7 * cfOf2 Plo Pup 129 = 0 ∧ cfOf2 Plo Pup 19 * cfOf2 Plo Pup 129 = 0 ∧
    (cfOf2 Plo Pup 129 = 0 →
      (∀ p ∈ M1M1M1S5.tblOut, FPoly.eval p.2 (cfOf2 Plo Pup) = cfOf2 Plo Pup p.1) ∧
      cfOf2 Plo Pup 7 + cfOf2 Plo Pup 19 = 0) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hpiv
  have hex : ∀ g ∈ M1M1M1S1.extra, FPoly.eval g (cfOf2 Plo Pup) = 0 := by
    intro g hg
    simp only [M1M1M1S1.extra, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      simp only [FPoly.eval, FMono.eval, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, List.sum_cons, List.sum_nil, pow_one, mul_one, add_zero, one_mul, Int.cast_one]
    · rw [cfOf2_lo_set _ _ (by norm_num) (T := {0, 1}) (by decide)]; exact h1
    · rw [cfOf2_lo_set _ _ (by norm_num) (T := {0, 4}) (by decide)]; exact h2
    · rw [cfOf2_lo_set _ _ (by norm_num) (T := {1, 2}) (by decide)]; exact h3
    · rw [cfOf2_lo_set _ _ (by norm_num) (T := {1, 7}) (by decide)]; exact h4
    · rw [show (385 : ℕ) = 256 + 129 from rfl, cfOf2_up_set _ _ (T := {0, 7}) (by decide)]; exact h5
  have F1 := M1M1M1S1.facts hPl hPu hT h0l h0u hgl hgu (by simp [M1M1M1S1.tbl]) hex
    (by simp [M1M1M1S1.facts0])
  have T1 := eval_of_factOf_mem M1M1M1S1.tblOut_mem F1
  have F2 := M1M1M1S2.facts hPl hPu hT h0l h0u hgl hgu (fun p hp ↦ T1 p (mem2 p hp))
    (by simp [M1M1M1S2.extra]) (by simp [M1M1M1S2.facts0])
  have s5 := F2 _ M1M1M1S2.sq5_mem
  have s9 := F2 _ M1M1M1S2.sq9_mem
  have s18 := F2 _ M1M1M1S2.sq18_mem
  have s65 := F2 _ M1M1M1S2.sq65_mem
  have s33 := F2 _ M1M1M1S2.sq33_mem
  simp only [M1M1M1S2.sq5, M1M1M1S2.sq9, M1M1M1S2.sq18, M1M1M1S2.sq65, M1M1M1S2.sq33, FPoly.eval,
    FMono.eval, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons,
    List.sum_nil] at s5 s9 s18 s65 s33
  push_cast at s5 s9 s18 s65 s33
  have e5 : cfOf2 Plo Pup 5 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linear_combination s5)
  have e9 : cfOf2 Plo Pup 9 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linear_combination s9)
  have e18 : cfOf2 Plo Pup 18 = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linear_combination s18)
  have e65 : cfOf2 Plo Pup 65 = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linear_combination s65)
  have e33 : cfOf2 Plo Pup 33 + cfOf2 Plo Pup 129 = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linear_combination s33)
  have hlin : ∀ g ∈ M1M1M1S3.facts0, FPoly.eval g (cfOf2 Plo Pup) = 0 := by
    simp [M1M1M1S3.facts0, FPoly.eval, FMono.eval, e5, e9, e18, e65, e33]
  have F3 := M1M1M1S3.facts hPl hPu hT h0l h0u hgl hgu (fun p hp ↦ T1 p (mem3 p hp))
    (by simp [M1M1M1S3.extra]) hlin
  have T3 := eval_of_factOf_mem M1M1M1S3.tblOut_mem F3
  have T13 : ∀ p ∈ M1M1M1S1.tblOut ++ M1M1M1S3.tblOut,
      FPoly.eval p.2 (cfOf2 Plo Pup) = cfOf2 Plo Pup p.1 := fun p hp ↦ by
    rcases List.mem_append.mp hp with hp | hp
    · exact T1 p hp
    · exact T3 p hp
  have F4 := M1M1M1S4.facts hPl hPu hT h0l h0u hgl hgu (fun p hp ↦ T13 p (mem4 p hp))
    (by simp [M1M1M1S4.extra]) (by
      simp [M1M1M1S4.facts0, FPoly.eval, FMono.eval, e5, e9, e18, e65, e33])
  have b0 := F4 _ M1M1M1S4.betaW0_mem
  have b1 := F4 _ M1M1M1S4.betaW1_mem
  simp only [M1M1M1S4.betaW0, M1M1M1S4.betaW1, FPoly.eval, FMono.eval, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil] at b0 b1
  refine ⟨T1, e5, e9, e18, e65, e33, T3, by linear_combination b0, by linear_combination b1, ?_⟩
  intro hβ
  have h33 : cfOf2 Plo Pup 33 = 0 := by linear_combination e33 - hβ
  have hf0 : ∀ g ∈ M1M1M1S5.facts0, FPoly.eval g (cfOf2 Plo Pup) = 0 := by
    simp [M1M1M1S5.facts0, FPoly.eval, FMono.eval, e5, e9, e18, e65, h33, hβ]
  have F5 := M1M1M1S5.facts hPl hPu hT h0l h0u hgl hgu (fun p hp ↦ T13 p (mem5 p hp))
    (by simp [M1M1M1S5.extra]) hf0
  have T5 := eval_of_factOf_mem M1M1M1S5.tblOut_mem F5
  have T135 : ∀ p ∈ M1M1M1S1.tblOut ++ M1M1M1S3.tblOut ++ M1M1M1S5.tblOut,
      FPoly.eval p.2 (cfOf2 Plo Pup) = cfOf2 Plo Pup p.1 := fun p hp ↦ by
    rcases List.mem_append.mp hp with hp | hp
    · exact T13 p hp
    · exact T5 p hp
  have F6 := M1M1M1S6.facts hPl hPu hT h0l h0u hgl hgu (fun p hp ↦ T135 p (mem6 p hp))
    (by simp [M1M1M1S6.extra]) (by
      simp [M1M1M1S6.facts0, FPoly.eval, FMono.eval, e5, e9, e18, e65, h33, hβ])
  have w := F6 _ M1M1M1S6.wSq_mem
  simp only [M1M1M1S6.wSq, FPoly.eval, FMono.eval, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, List.sum_cons, List.sum_nil] at w
  push_cast at w
  exact ⟨T5, pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linear_combination w)⟩

end

end IntegrableSystems.CubeType.O2Thm12PairEStage
