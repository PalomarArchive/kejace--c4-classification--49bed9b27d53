module

import IntegrableSystems.Classification.CubeTypeO2CandidateAgree
public import IntegrableSystems.Classification.CubeTypeO2Thm12PairKernels
public import IntegrableSystems.Classification.CubeTypeO2Thm12PairSign
public import IntegrableSystems.Classification.CubeTypeO2Thm12StageM1P1P1S1
public import IntegrableSystems.Classification.CubeTypeO2Thm12StageM1P1P1S2
public import IntegrableSystems.Classification.CubeTypeO2Thm12StageM1M1P1S1
public import IntegrableSystems.Classification.CubeTypeO2Thm12StageM1M1P1S2

/-!
# Theorem 10 (c): the sign classes `(−1, ±1)` for pairs (ticket O2F-21)

Notes `docs/conjectures/o2-thm12-lean.md` §6; certificates `docs/conjectures/o2-thm10-exact.md` §3.

**`thm12PairC`** (`K` algebraically closed of characteristic `0`): every pair in the form (N) at
`(p, q) = (−1, 1)` or `(−1, −1)` is `(C c · irrPoly a ∘ loLift μ, C c' · irrPoly a ∘ upLift μ)` with
`a` a Theorem 10 representative.

The first jets of the stages `M1P1P1`, `M1M1P1` are `segreVec p q 1` itself, so no level scaling is
needed. After `G₅` (`PairSign.g5_normalise`, pivots lower `{0,1}, {0,b}, {0,4}, {0,7}`, upper `{0,7}`;
`b = 2, 3`) stage `S1` gives `P₂ = 0` (lower and upper), stage `S2` gives `P₃ = w·c_T c₀c₁c₂` on both
sides; the candidate is the diagonal binomial pair `(oddP cZ σ, oddP cZ σ)`, `σ² = c₀c₁c₂ w`, and
`PairKerHi` gives rigidity in degrees `4..8` (`PairSign.pair_sign_case`).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm12PairC

open O2CandidateAgree
open Function Finset MvPolynomial JetCert TropicalCross
open O2MainConditional O2Thm5Segre O2Thm5Family O2Thm5Statement O2Thm5KernelBridge O2Thm5SignCase
  O2Thm5Ident O2PairTower O2Thm12PairStage O2Thm12PairSign O2Thm12PairKernels O2Thm12PairCases
  O2Thm12PairA QuarticBinomials O2Thm12Stage O2Thm12 O2SepIrr O2Thm5Cases O2Thm12PairGauge

noncomputable section

variable {K : Type*} [Field K]

/-- `χ = (−1, 1, 1)`, i.e. `(p, q) = (−1, 1)`. -/
theorem case_M1P1P1 [IsAlgClosed K] [CharZero K] {Plo Pup : MvPolynomial (Fin 8) K}
    (hN : PairNormN Plo Pup (-1 : K) 1) :
    ∃ a : IrrRep K, T10Rep a ∧ ∃ μ : Fin 5 → K × K × K × K, (∀ k, gdet (μ k) ≠ 0) ∧
      ∃ c c' : K, c ≠ 0 ∧ c' ≠ 0 ∧ Plo = C c * cubePull (irrPoly a) (loLift μ) ∧
        Pup = C c' * cubePull (irrPoly a) (upLift μ) := by
  have : Infinite K := IsAlgClosed.instInfinite
  have hseg : ∀ v, segreVec (-1 : K) 1 1 v = ((M1P1P1S1.cZ v : ℤ) : K) := fun v ↦ by
    fin_cases v <;> simp [segreVec, M1P1P1S1.cZ]
  have hp : (-1 : K) ≠ 0 := by norm_num
  have hq : (1 : K) ≠ 0 := one_ne_zero
  have hex : ∀ (Plo Pup : MvPolynomial (Fin 8) K), G5Piv 2 Plo Pup →
      ∀ g ∈ M1P1P1S1.extra, FPoly.eval g (cfOf2 Plo Pup) = 0 := by
    rintro Plo Pup ⟨h1, h2, h3, h4, h5⟩ g hg
    simp only [M1P1P1S1.extra, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      simp only [FPoly.eval, FMono.eval, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, List.sum_cons, List.sum_nil, pow_one, mul_one, add_zero, one_mul, Int.cast_one]
    · rw [cfOf2_lo_set _ _ (by norm_num) (T := {0, 1}) (by decide)]; exact h1
    · rw [cfOf2_lo_set _ _ (by norm_num) (T := {0, 2}) (by decide)]; exact h2
    · rw [cfOf2_lo_set _ _ (by norm_num) (T := {0, 4}) (by decide)]; exact h3
    · rw [cfOf2_lo_set _ _ (by norm_num) (T := {0, 7}) (by decide)]; exact h4
    · rw [show (385 : ℕ) = 256 + 129 from rfl,
        cfOf2_up_set _ _ (T := {0, 7}) (by decide)]; exact h5
  refine pair_sign_case pairKerHi (cZ := M1P1P1S1.cZ) hseg (b := 2) (Or.inl rfl) (by decide)
    (by decide) (tbl1 := M1P1P1S1.tblOut) (tbl2 := M1P1P1S2.tblOut) ?_ ?_ ?_ ?_
    (fun σ ↦ genericAgree_oddP' (i := 22) (by decide) (by decide) (p := -1) (q := 1) (r := 1)
      (by norm_num) (by norm_num) (by norm_num) (by decide) σ)
    (fun σ ↦ oddP_rep (i := 22) (by decide) (by decide) hp hq hseg σ) hN
  · intro Plo Pup hPl hPu hT h0l h0u hgl hgu hpiv
    exact eval_of_factOf_mem M1P1P1S1.tblOut_mem (M1P1P1S1.facts hPl hPu hT h0l h0u hgl hgu
      (by simp [M1P1P1S1.tbl]) (hex Plo Pup hpiv) (by simp [M1P1P1S1.facts0]))
  · intro Plo Pup hPl hPu hT h0l h0u hgl hgu h1
    have e : M1P1P1S2.tbl = M1P1P1S1.tblOut := by decide +kernel
    exact eval_of_factOf_mem M1P1P1S2.tblOut_mem (M1P1P1S2.facts hPl hPu hT h0l h0u hgl hgu
      (by rw [e]; exact h1) (by simp [M1P1P1S2.extra]) (by simp [M1P1P1S2.facts0]))
  · decide +kernel
  · decide +kernel

/-- `χ = (−1, −1, 1)`, i.e. `(p, q) = (−1, −1)`. -/
theorem case_M1M1P1 [IsAlgClosed K] [CharZero K] {Plo Pup : MvPolynomial (Fin 8) K}
    (hN : PairNormN Plo Pup (-1 : K) (-1)) :
    ∃ a : IrrRep K, T10Rep a ∧ ∃ μ : Fin 5 → K × K × K × K, (∀ k, gdet (μ k) ≠ 0) ∧
      ∃ c c' : K, c ≠ 0 ∧ c' ≠ 0 ∧ Plo = C c * cubePull (irrPoly a) (loLift μ) ∧
        Pup = C c' * cubePull (irrPoly a) (upLift μ) := by
  have : Infinite K := IsAlgClosed.instInfinite
  have hseg : ∀ v, segreVec (-1 : K) (-1) 1 v = ((M1M1P1S1.cZ v : ℤ) : K) := fun v ↦ by
    fin_cases v <;> simp [segreVec, M1M1P1S1.cZ]
  have hp : (-1 : K) ≠ 0 := by norm_num
  have hq : (-1 : K) ≠ 0 := by norm_num
  have hex : ∀ (Plo Pup : MvPolynomial (Fin 8) K), G5Piv 3 Plo Pup →
      ∀ g ∈ M1M1P1S1.extra, FPoly.eval g (cfOf2 Plo Pup) = 0 := by
    rintro Plo Pup ⟨h1, h2, h3, h4, h5⟩ g hg
    simp only [M1M1P1S1.extra, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      simp only [FPoly.eval, FMono.eval, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, List.sum_cons, List.sum_nil, pow_one, mul_one, add_zero, one_mul, Int.cast_one]
    · rw [cfOf2_lo_set _ _ (by norm_num) (T := {0, 1}) (by decide)]; exact h1
    · rw [cfOf2_lo_set _ _ (by norm_num) (T := {0, 3}) (by decide)]; exact h2
    · rw [cfOf2_lo_set _ _ (by norm_num) (T := {0, 4}) (by decide)]; exact h3
    · rw [cfOf2_lo_set _ _ (by norm_num) (T := {0, 7}) (by decide)]; exact h4
    · rw [show (385 : ℕ) = 256 + 129 from rfl,
        cfOf2_up_set _ _ (T := {0, 7}) (by decide)]; exact h5
  refine pair_sign_case pairKerHi (cZ := M1M1P1S1.cZ) hseg (b := 3) (Or.inr rfl) (by decide)
    (by decide) (tbl1 := M1M1P1S1.tblOut) (tbl2 := M1M1P1S2.tblOut) ?_ ?_ ?_ ?_
    (fun σ ↦ genericAgree_oddP' (i := 9) (by decide) (by decide) (p := -1) (q := -1) (r := 1)
      (by norm_num) (by norm_num) (by norm_num) (by decide) σ)
    (fun σ ↦ oddP_rep (i := 9) (by decide) (by decide) hp hq hseg σ) hN
  · intro Plo Pup hPl hPu hT h0l h0u hgl hgu hpiv
    exact eval_of_factOf_mem M1M1P1S1.tblOut_mem (M1M1P1S1.facts hPl hPu hT h0l h0u hgl hgu
      (by simp [M1M1P1S1.tbl]) (hex Plo Pup hpiv) (by simp [M1M1P1S1.facts0]))
  · intro Plo Pup hPl hPu hT h0l h0u hgl hgu h1
    have e : M1M1P1S2.tbl = M1M1P1S1.tblOut := by decide +kernel
    exact eval_of_factOf_mem M1M1P1S2.tblOut_mem (M1M1P1S2.facts hPl hPu hT h0l h0u hgl hgu
      (by rw [e]; exact h1) (by simp [M1M1P1S2.extra]) (by simp [M1M1P1S2.facts0]))
  · decide +kernel
  · decide +kernel

/-- **Theorem 10 (c)** (`K` algebraically closed of characteristic `0`). -/
theorem thm12PairC [IsAlgClosed K] [CharZero K] : Thm12PairC (K := K) := by
  intro Plo Pup p q hN ⟨hp, hq⟩
  have hq' : q = 1 ∨ q = -1 := by
    have h : (q - 1) * (q + 1) = 0 := by linear_combination hq
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  subst hp
  rcases hq' with rfl | rfl
  · exact case_M1P1P1 hN
  · exact case_M1M1P1 hN

end

end IntegrableSystems.CubeType.O2Thm12PairC
