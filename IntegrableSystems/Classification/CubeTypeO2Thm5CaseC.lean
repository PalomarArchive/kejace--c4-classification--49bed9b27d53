module

public import IntegrableSystems.Classification.CubeTypeO2Thm5SignCase
public import IntegrableSystems.Classification.CubeTypeO2Thm5LowP1P1P1S2
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelP1P1P1K4
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelP1P1P1K5
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelP1P1P1K6
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelP1P1P1K7
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelP1P1P1K8
public import IntegrableSystems.Classification.CubeTypeO2Thm5LowP1P1M1S2
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelP1P1M1K4
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelP1P1M1K5
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelP1P1M1K6
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelP1P1M1K7
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelP1P1M1K8
public import IntegrableSystems.Classification.CubeTypeO2Thm5LowP1M1P1S2
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelP1M1P1K4
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelP1M1P1K5
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelP1M1P1K6
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelP1M1P1K7
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelP1M1P1K8
public import IntegrableSystems.Classification.CubeTypeO2Thm5LowP1M1M1S2
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelP1M1M1K4
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelP1M1M1K5
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelP1M1M1K6
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelP1M1M1K7
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelP1M1M1K8
public import IntegrableSystems.Classification.CubeTypeO2Thm5LowM1P1P1S2
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelM1P1P1K4
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelM1P1P1K5
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelM1P1P1K6
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelM1P1P1K7
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelM1P1P1K8
public import IntegrableSystems.Classification.CubeTypeO2Thm5LowM1M1P1S2
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelM1M1P1K4
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelM1M1P1K5
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelM1M1P1K6
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelM1M1P1K7
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelM1M1P1K8
public import IntegrableSystems.Classification.CubeTypeO2ProdMerge

/-!
# Theorem 5 (c): the six sign characters other than `(−1, 1, −1)`, `(−1, −1, −1)`

Notes `docs/conjectures/o2-thm5-lean.md` §5; jet tower `docs/conjectures/o2-jet-tower.md` §6 (c).

**`thm5CaseC`** (`K` algebraically closed of characteristic `0`): every GA rule in the form (N)
whose first jet is a sign character `χ` with `¬(p = r = −1)` is in `IrrClass`.

At each `χ`: after `M_s` (coefficient of `X₀X_b` zero, `c_0 = c_b`) the generated chains
`CubeTypeO2Thm5Low<χ>S{1,2}` give `P₂ = 0` and `P₃ = w·c_{012}·e₃(c_v X_v)`; the candidate is
`oddP σ = M_{−σ}(B_{2σ})` with `σ² = c_{012} w`, a pullback of the binomial `X_A − X_B`
(`A = {c_v = 1}`), or of `∏X − 1` at `(1, 1, 1)`; rigidity from `KernelZero` in degrees `4..8`
(`CubeTypeO2Thm5Kernel<χ>K{4..8}`, generated). Assembly: `O2Thm5SignCase.irrClass_signChar`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm5CaseC

open Function Finset MvPolynomial JetCert TropicalCross
open O2MainConditional O2Thm5Segre O2Thm5Cases O2Thm5Family O2Thm5Normal O2Thm5Ident
  O2Thm5Statement O2Thm5KernelBridge O2Thm5Tower O2Thm5SignCase QuarticBinomials

noncomputable section

variable {K : Type*} [Field K]

/-- `oddP σ ∈ IrrClass` from a rule `B ∈ IrrClass` with `C (2σ) · oddP σ = cubePull B (σ, 1, −σ, 1)`. -/
theorem irrClass_oddP_of [Infinite K] [CharZero K] {cZ : Fin 8 → ℤ} {B : MvPolynomial (Fin 8) K}
    (hB : PolyMA B) (hIB : IrrClass B) (h7 : cZ 7 = 1) {σ : K} (hσ : σ ≠ 0)
    (hQe : cubePull B (fun _ ↦ (σ, 1, -σ, 1)) = C (2 * σ) * oddP cZ σ) :
    IrrClass (oddP cZ σ) := by
  set Q := cubePull B (fun _ ↦ (σ, 1, -σ, 1))
  have hQ : PolyMA Q := polyMA_cubePull _ _
  have h2σ : (2 : K) * σ ≠ 0 := mul_ne_zero two_ne_zero hσ
  have e1 : U0DeclEquiv (evalP (oddP cZ σ)) (evalP Q) := by
    rw [hQe]; exact O2SepLevelTwist.u0DeclEquiv_C_mul (polyMA_oddP cZ σ) h2σ
  have hQ0 : MvPolynomial.eval (fun _ ↦ (0 : K)) Q = 0 := by
    rw [eval_zero_eq_cf hQ, hQe, cf, coeff_C_mul, ← cf, cf_oddP, oddCoef]
    simp
  have h7' : grad Q 0 7 ≠ 0 := by
    rw [grad_zero_eq_coeff, hQe, coeff_C_mul, ← cf, cf_oddP, oddCoef]
    simp [h7, h2σ]
  have e2 := u0DeclEquiv_cubePull_zero hQ hQ0 h7' (g := ((1 : K), -1, σ, σ))
    (by simp only [gdet]; intro h; apply h2σ; linear_combination h) one_ne_zero
  have hg : (fun _ : Fin 8 ↦ gmul ((σ : K), (1 : K), -σ, (1 : K)) (1, -1, σ, σ)) =
      fun _ ↦ (2 * σ, 0, 0, 2 * σ) := by
    funext _; simp only [gmul, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩
  have hQQ : cubePull Q (fun _ ↦ ((1 : K), -1, σ, σ)) = C ((2 * σ) ^ 8) * B := by
    rw [cubePull_cubePull hB, hg, cubePull_scalar hB]
  rw [hQQ] at e2
  have e3 := O2SepLevelTwist.u0DeclEquiv_C_mul hB (pow_ne_zero 8 h2σ)
  exact irrClass_of_u0DeclEquiv (Relation.EqvGen.trans _ _ _ e1
    (Relation.EqvGen.trans _ _ _ e2 (Relation.EqvGen.symm _ _ e3))) hIB

/-- At `(1, 1, 1)` the odd rule is a pullback of `∏ X − 1`. -/
theorem irrClass_oddP_one [Infinite K] [CharZero K] (σ : K) :
    IrrClass (oddP (O2Thm5Low.P1P1P1S1.cZ) σ) := by
  by_cases hσ : σ = 0
  · subst hσ; rw [oddP_zero]
    exact irrClass_linP (p := 1) (q := 1) (r := 1) (by norm_num) (by norm_num) (by norm_num)
      (by decide)
  refine irrClass_oddP_of (O2ProdMerge.polyMA_prodPoly 1)
    ⟨.binom 15 1, ⟨by decide, one_ne_zero⟩,
      Relation.EqvGen.symm _ _ O2ProdMerge.u0DeclEquiv_binom1237_prodPoly_one⟩ (by decide) hσ ?_
  refine MvPolynomial.funext fun x ↦ ?_
  rw [O2ProdMerge.eval_cubePull_prodPoly, map_mul, eval_C, eval_two_mul_oddP]
  have : ∀ v, (O2Thm5Low.P1P1P1S1.cZ v : K) = 1 := fun v ↦ by
    fin_cases v <;> simp [O2Thm5Low.P1P1P1S1.cZ]
  simp only [this, mul_one, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  ring

/-! ## `χ = (1, 1, 1)` -/

theorem tbl2_zero_P1P1P1 : ∀ l ∈ ks2, subst O2Thm5Low.P1P1P1S1.tblOut l = [] := by decide +kernel

theorem tbl3_P1P1P1 : ∀ l ∈ ks3, subst (O2Thm5Low.P1P1P1S1.tblOut ++ O2Thm5Low.P1P1P1S2.tblOut) l = entry3 O2Thm5Low.P1P1P1S1.cZ l := by
  decide +kernel

theorem case_P1P1P1 [IsAlgClosed K] [CharZero K] (P : MvPolynomial (Fin 8) K)
    (hN : NormN P (1 : K) (1 : K) (1 : K)) : IrrClass P := by
  have : Infinite K := IsAlgClosed.instInfinite
  refine irrClass_signChar (cZ := O2Thm5Low.P1P1P1S1.cZ) (b := 1) (tbl1 := O2Thm5Low.P1P1P1S1.tblOut)
    (tbl2 := O2Thm5Low.P1P1P1S2.tblOut) (fun v ↦ by fin_cases v <;> simp [segreVec, O2Thm5Low.P1P1P1S1.cZ])
    (by decide) (by norm_num [segreVec]) (by decide) ?_ ?_ tbl2_zero_P1P1P1 tbl3_P1P1P1 ?_ ?_ P hN
  · intro Q hQ hG h0 hg hc
    refine eval_of_factOf_mem O2Thm5Low.P1P1P1S1.tblOut_mem (O2Thm5Low.P1P1P1S1.facts hQ hG h0 hg (by simp [O2Thm5Low.P1P1P1S1.tbl]) ?_
      (by simp [O2Thm5Low.P1P1P1S1.facts0]))
    intro g hg'
    simp only [O2Thm5Low.P1P1P1S1.extra, List.mem_singleton] at hg'
    subst hg'
    have hd : decodeSet 3 = ({0, 1} : Finset (Fin 8)) := by decide
    simpa [FPoly.eval, FMono.eval, cfOf, hd] using hc
  · intro Q hQ hG h0 hg h1
    exact eval_of_factOf_mem O2Thm5Low.P1P1P1S2.tblOut_mem (O2Thm5Low.P1P1P1S2.facts hQ hG h0 (fun v ↦ by rw [hg v]; rfl) h1
      (by simp [O2Thm5Low.P1P1P1S2.extra]) (by simp [O2Thm5Low.P1P1P1S2.facts0]))
  · intro R Q hR hQ hGR hGQ hR0 hQ0 hg hagree
    refine eq_of_agree hR hQ hGR hGQ hR0 hQ0 (by norm_num) hagree fun k hk hk8 ↦ ?_
    interval_cases k
    · exact O2Thm5Kernel.P1P1P1K4.kernelZero (fun v ↦ by rw [hg v]; rfl)
    · exact O2Thm5Kernel.P1P1P1K5.kernelZero (fun v ↦ by rw [hg v]; rfl)
    · exact O2Thm5Kernel.P1P1P1K6.kernelZero (fun v ↦ by rw [hg v]; rfl)
    · exact O2Thm5Kernel.P1P1P1K7.kernelZero (fun v ↦ by rw [hg v]; rfl)
    · exact O2Thm5Kernel.P1P1P1K8.kernelZero (fun v ↦ by rw [hg v]; rfl)
  · exact irrClass_oddP_one

/-! ## `χ = (1, 1, -1)` -/

theorem tbl2_zero_P1P1M1 : ∀ l ∈ ks2, subst O2Thm5Low.P1P1M1S1.tblOut l = [] := by decide +kernel

theorem tbl3_P1P1M1 : ∀ l ∈ ks3, subst (O2Thm5Low.P1P1M1S1.tblOut ++ O2Thm5Low.P1P1M1S2.tblOut) l = entry3 O2Thm5Low.P1P1M1S1.cZ l := by
  decide +kernel

theorem case_P1P1M1 [IsAlgClosed K] [CharZero K] (P : MvPolynomial (Fin 8) K)
    (hN : NormN P (1 : K) (1 : K) (-1 : K)) : IrrClass P := by
  have : Infinite K := IsAlgClosed.instInfinite
  refine irrClass_signChar (cZ := O2Thm5Low.P1P1M1S1.cZ) (b := 1) (tbl1 := O2Thm5Low.P1P1M1S1.tblOut)
    (tbl2 := O2Thm5Low.P1P1M1S2.tblOut) (fun v ↦ by fin_cases v <;> simp [segreVec, O2Thm5Low.P1P1M1S1.cZ])
    (by decide) (by norm_num [segreVec]) (by decide) ?_ ?_ tbl2_zero_P1P1M1 tbl3_P1P1M1 ?_ ?_ P hN
  · intro Q hQ hG h0 hg hc
    refine eval_of_factOf_mem O2Thm5Low.P1P1M1S1.tblOut_mem (O2Thm5Low.P1P1M1S1.facts hQ hG h0 hg (by simp [O2Thm5Low.P1P1M1S1.tbl]) ?_
      (by simp [O2Thm5Low.P1P1M1S1.facts0]))
    intro g hg'
    simp only [O2Thm5Low.P1P1M1S1.extra, List.mem_singleton] at hg'
    subst hg'
    have hd : decodeSet 3 = ({0, 1} : Finset (Fin 8)) := by decide
    simpa [FPoly.eval, FMono.eval, cfOf, hd] using hc
  · intro Q hQ hG h0 hg h1
    exact eval_of_factOf_mem O2Thm5Low.P1P1M1S2.tblOut_mem (O2Thm5Low.P1P1M1S2.facts hQ hG h0 (fun v ↦ by rw [hg v]; rfl) h1
      (by simp [O2Thm5Low.P1P1M1S2.extra]) (by simp [O2Thm5Low.P1P1M1S2.facts0]))
  · intro R Q hR hQ hGR hGQ hR0 hQ0 hg hagree
    refine eq_of_agree hR hQ hGR hGQ hR0 hQ0 (by norm_num) hagree fun k hk hk8 ↦ ?_
    interval_cases k
    · exact O2Thm5Kernel.P1P1M1K4.kernelZero (fun v ↦ by rw [hg v]; rfl)
    · exact O2Thm5Kernel.P1P1M1K5.kernelZero (fun v ↦ by rw [hg v]; rfl)
    · exact O2Thm5Kernel.P1P1M1K6.kernelZero (fun v ↦ by rw [hg v]; rfl)
    · exact O2Thm5Kernel.P1P1M1K7.kernelZero (fun v ↦ by rw [hg v]; rfl)
    · exact O2Thm5Kernel.P1P1M1K8.kernelZero (fun v ↦ by rw [hg v]; rfl)
  · exact irrClass_oddP' (i := 33) (by decide) (by decide) (p := 1) (q := 1) (r := -1)
      (by norm_num) (by norm_num) (by norm_num) (by decide)

/-! ## `χ = (1, -1, 1)` -/

theorem tbl2_zero_P1M1P1 : ∀ l ∈ ks2, subst O2Thm5Low.P1M1P1S1.tblOut l = [] := by decide +kernel

theorem tbl3_P1M1P1 : ∀ l ∈ ks3, subst (O2Thm5Low.P1M1P1S1.tblOut ++ O2Thm5Low.P1M1P1S2.tblOut) l = entry3 O2Thm5Low.P1M1P1S1.cZ l := by
  decide +kernel

theorem case_P1M1P1 [IsAlgClosed K] [CharZero K] (P : MvPolynomial (Fin 8) K)
    (hN : NormN P (1 : K) (-1 : K) (1 : K)) : IrrClass P := by
  have : Infinite K := IsAlgClosed.instInfinite
  refine irrClass_signChar (cZ := O2Thm5Low.P1M1P1S1.cZ) (b := 1) (tbl1 := O2Thm5Low.P1M1P1S1.tblOut)
    (tbl2 := O2Thm5Low.P1M1P1S2.tblOut) (fun v ↦ by fin_cases v <;> simp [segreVec, O2Thm5Low.P1M1P1S1.cZ])
    (by decide) (by norm_num [segreVec]) (by decide) ?_ ?_ tbl2_zero_P1M1P1 tbl3_P1M1P1 ?_ ?_ P hN
  · intro Q hQ hG h0 hg hc
    refine eval_of_factOf_mem O2Thm5Low.P1M1P1S1.tblOut_mem (O2Thm5Low.P1M1P1S1.facts hQ hG h0 hg (by simp [O2Thm5Low.P1M1P1S1.tbl]) ?_
      (by simp [O2Thm5Low.P1M1P1S1.facts0]))
    intro g hg'
    simp only [O2Thm5Low.P1M1P1S1.extra, List.mem_singleton] at hg'
    subst hg'
    have hd : decodeSet 3 = ({0, 1} : Finset (Fin 8)) := by decide
    simpa [FPoly.eval, FMono.eval, cfOf, hd] using hc
  · intro Q hQ hG h0 hg h1
    exact eval_of_factOf_mem O2Thm5Low.P1M1P1S2.tblOut_mem (O2Thm5Low.P1M1P1S2.facts hQ hG h0 (fun v ↦ by rw [hg v]; rfl) h1
      (by simp [O2Thm5Low.P1M1P1S2.extra]) (by simp [O2Thm5Low.P1M1P1S2.facts0]))
  · intro R Q hR hQ hGR hGQ hR0 hQ0 hg hagree
    refine eq_of_agree hR hQ hGR hGQ hR0 hQ0 (by norm_num) hagree fun k hk hk8 ↦ ?_
    interval_cases k
    · exact O2Thm5Kernel.P1M1P1K4.kernelZero (fun v ↦ by rw [hg v]; rfl)
    · exact O2Thm5Kernel.P1M1P1K5.kernelZero (fun v ↦ by rw [hg v]; rfl)
    · exact O2Thm5Kernel.P1M1P1K6.kernelZero (fun v ↦ by rw [hg v]; rfl)
    · exact O2Thm5Kernel.P1M1P1K7.kernelZero (fun v ↦ by rw [hg v]; rfl)
    · exact O2Thm5Kernel.P1M1P1K8.kernelZero (fun v ↦ by rw [hg v]; rfl)
  · exact irrClass_oddP' (i := 29) (by decide) (by decide) (p := 1) (q := -1) (r := 1)
      (by norm_num) (by norm_num) (by norm_num) (by decide)

/-! ## `χ = (1, -1, -1)` -/

theorem tbl2_zero_P1M1M1 : ∀ l ∈ ks2, subst O2Thm5Low.P1M1M1S1.tblOut l = [] := by decide +kernel

theorem tbl3_P1M1M1 : ∀ l ∈ ks3, subst (O2Thm5Low.P1M1M1S1.tblOut ++ O2Thm5Low.P1M1M1S2.tblOut) l = entry3 O2Thm5Low.P1M1M1S1.cZ l := by
  decide +kernel

theorem case_P1M1M1 [IsAlgClosed K] [CharZero K] (P : MvPolynomial (Fin 8) K)
    (hN : NormN P (1 : K) (-1 : K) (-1 : K)) : IrrClass P := by
  have : Infinite K := IsAlgClosed.instInfinite
  refine irrClass_signChar (cZ := O2Thm5Low.P1M1M1S1.cZ) (b := 1) (tbl1 := O2Thm5Low.P1M1M1S1.tblOut)
    (tbl2 := O2Thm5Low.P1M1M1S2.tblOut) (fun v ↦ by fin_cases v <;> simp [segreVec, O2Thm5Low.P1M1M1S1.cZ])
    (by decide) (by norm_num [segreVec]) (by decide) ?_ ?_ tbl2_zero_P1M1M1 tbl3_P1M1M1 ?_ ?_ P hN
  · intro Q hQ hG h0 hg hc
    refine eval_of_factOf_mem O2Thm5Low.P1M1M1S1.tblOut_mem (O2Thm5Low.P1M1M1S1.facts hQ hG h0 hg (by simp [O2Thm5Low.P1M1M1S1.tbl]) ?_
      (by simp [O2Thm5Low.P1M1M1S1.facts0]))
    intro g hg'
    simp only [O2Thm5Low.P1M1M1S1.extra, List.mem_singleton] at hg'
    subst hg'
    have hd : decodeSet 3 = ({0, 1} : Finset (Fin 8)) := by decide
    simpa [FPoly.eval, FMono.eval, cfOf, hd] using hc
  · intro Q hQ hG h0 hg h1
    exact eval_of_factOf_mem O2Thm5Low.P1M1M1S2.tblOut_mem (O2Thm5Low.P1M1M1S2.facts hQ hG h0 (fun v ↦ by rw [hg v]; rfl) h1
      (by simp [O2Thm5Low.P1M1M1S2.extra]) (by simp [O2Thm5Low.P1M1M1S2.facts0]))
  · intro R Q hR hQ hGR hGQ hR0 hQ0 hg hagree
    refine eq_of_agree hR hQ hGR hGQ hR0 hQ0 (by norm_num) hagree fun k hk hk8 ↦ ?_
    interval_cases k
    · exact O2Thm5Kernel.P1M1M1K4.kernelZero (fun v ↦ by rw [hg v]; rfl)
    · exact O2Thm5Kernel.P1M1M1K5.kernelZero (fun v ↦ by rw [hg v]; rfl)
    · exact O2Thm5Kernel.P1M1M1K6.kernelZero (fun v ↦ by rw [hg v]; rfl)
    · exact O2Thm5Kernel.P1M1M1K7.kernelZero (fun v ↦ by rw [hg v]; rfl)
    · exact O2Thm5Kernel.P1M1M1K8.kernelZero (fun v ↦ by rw [hg v]; rfl)
  · exact irrClass_oddP' (i := 4) (by decide) (by decide) (p := 1) (q := -1) (r := -1)
      (by norm_num) (by norm_num) (by norm_num) (by decide)

/-! ## `χ = (-1, 1, 1)` -/

theorem tbl2_zero_M1P1P1 : ∀ l ∈ ks2, subst O2Thm5Low.M1P1P1S1.tblOut l = [] := by decide +kernel

theorem tbl3_M1P1P1 : ∀ l ∈ ks3, subst (O2Thm5Low.M1P1P1S1.tblOut ++ O2Thm5Low.M1P1P1S2.tblOut) l = entry3 O2Thm5Low.M1P1P1S1.cZ l := by
  decide +kernel

theorem case_M1P1P1 [IsAlgClosed K] [CharZero K] (P : MvPolynomial (Fin 8) K)
    (hN : NormN P (-1 : K) (1 : K) (1 : K)) : IrrClass P := by
  have : Infinite K := IsAlgClosed.instInfinite
  refine irrClass_signChar (cZ := O2Thm5Low.M1P1P1S1.cZ) (b := 2) (tbl1 := O2Thm5Low.M1P1P1S1.tblOut)
    (tbl2 := O2Thm5Low.M1P1P1S2.tblOut) (fun v ↦ by fin_cases v <;> simp [segreVec, O2Thm5Low.M1P1P1S1.cZ])
    (by decide) (by norm_num [segreVec]) (by decide) ?_ ?_ tbl2_zero_M1P1P1 tbl3_M1P1P1 ?_ ?_ P hN
  · intro Q hQ hG h0 hg hc
    refine eval_of_factOf_mem O2Thm5Low.M1P1P1S1.tblOut_mem (O2Thm5Low.M1P1P1S1.facts hQ hG h0 hg (by simp [O2Thm5Low.M1P1P1S1.tbl]) ?_
      (by simp [O2Thm5Low.M1P1P1S1.facts0]))
    intro g hg'
    simp only [O2Thm5Low.M1P1P1S1.extra, List.mem_singleton] at hg'
    subst hg'
    have hd : decodeSet 5 = ({0, 2} : Finset (Fin 8)) := by decide
    simpa [FPoly.eval, FMono.eval, cfOf, hd] using hc
  · intro Q hQ hG h0 hg h1
    exact eval_of_factOf_mem O2Thm5Low.M1P1P1S2.tblOut_mem (O2Thm5Low.M1P1P1S2.facts hQ hG h0 (fun v ↦ by rw [hg v]; rfl) h1
      (by simp [O2Thm5Low.M1P1P1S2.extra]) (by simp [O2Thm5Low.M1P1P1S2.facts0]))
  · intro R Q hR hQ hGR hGQ hR0 hQ0 hg hagree
    refine eq_of_agree hR hQ hGR hGQ hR0 hQ0 (by norm_num) hagree fun k hk hk8 ↦ ?_
    interval_cases k
    · exact O2Thm5Kernel.M1P1P1K4.kernelZero (fun v ↦ by rw [hg v]; rfl)
    · exact O2Thm5Kernel.M1P1P1K5.kernelZero (fun v ↦ by rw [hg v]; rfl)
    · exact O2Thm5Kernel.M1P1P1K6.kernelZero (fun v ↦ by rw [hg v]; rfl)
    · exact O2Thm5Kernel.M1P1P1K7.kernelZero (fun v ↦ by rw [hg v]; rfl)
    · exact O2Thm5Kernel.M1P1P1K8.kernelZero (fun v ↦ by rw [hg v]; rfl)
  · exact irrClass_oddP' (i := 22) (by decide) (by decide) (p := -1) (q := 1) (r := 1)
      (by norm_num) (by norm_num) (by norm_num) (by decide)

/-! ## `χ = (-1, -1, 1)` -/

theorem tbl2_zero_M1M1P1 : ∀ l ∈ ks2, subst O2Thm5Low.M1M1P1S1.tblOut l = [] := by decide +kernel

theorem tbl3_M1M1P1 : ∀ l ∈ ks3, subst (O2Thm5Low.M1M1P1S1.tblOut ++ O2Thm5Low.M1M1P1S2.tblOut) l = entry3 O2Thm5Low.M1M1P1S1.cZ l := by
  decide +kernel

theorem case_M1M1P1 [IsAlgClosed K] [CharZero K] (P : MvPolynomial (Fin 8) K)
    (hN : NormN P (-1 : K) (-1 : K) (1 : K)) : IrrClass P := by
  have : Infinite K := IsAlgClosed.instInfinite
  refine irrClass_signChar (cZ := O2Thm5Low.M1M1P1S1.cZ) (b := 3) (tbl1 := O2Thm5Low.M1M1P1S1.tblOut)
    (tbl2 := O2Thm5Low.M1M1P1S2.tblOut) (fun v ↦ by fin_cases v <;> simp [segreVec, O2Thm5Low.M1M1P1S1.cZ])
    (by decide) (by norm_num [segreVec]) (by decide) ?_ ?_ tbl2_zero_M1M1P1 tbl3_M1M1P1 ?_ ?_ P hN
  · intro Q hQ hG h0 hg hc
    refine eval_of_factOf_mem O2Thm5Low.M1M1P1S1.tblOut_mem (O2Thm5Low.M1M1P1S1.facts hQ hG h0 hg (by simp [O2Thm5Low.M1M1P1S1.tbl]) ?_
      (by simp [O2Thm5Low.M1M1P1S1.facts0]))
    intro g hg'
    simp only [O2Thm5Low.M1M1P1S1.extra, List.mem_singleton] at hg'
    subst hg'
    have hd : decodeSet 9 = ({0, 3} : Finset (Fin 8)) := by decide
    simpa [FPoly.eval, FMono.eval, cfOf, hd] using hc
  · intro Q hQ hG h0 hg h1
    exact eval_of_factOf_mem O2Thm5Low.M1M1P1S2.tblOut_mem (O2Thm5Low.M1M1P1S2.facts hQ hG h0 (fun v ↦ by rw [hg v]; rfl) h1
      (by simp [O2Thm5Low.M1M1P1S2.extra]) (by simp [O2Thm5Low.M1M1P1S2.facts0]))
  · intro R Q hR hQ hGR hGQ hR0 hQ0 hg hagree
    refine eq_of_agree hR hQ hGR hGQ hR0 hQ0 (by norm_num) hagree fun k hk hk8 ↦ ?_
    interval_cases k
    · exact O2Thm5Kernel.M1M1P1K4.kernelZero (fun v ↦ by rw [hg v]; rfl)
    · exact O2Thm5Kernel.M1M1P1K5.kernelZero (fun v ↦ by rw [hg v]; rfl)
    · exact O2Thm5Kernel.M1M1P1K6.kernelZero (fun v ↦ by rw [hg v]; rfl)
    · exact O2Thm5Kernel.M1M1P1K7.kernelZero (fun v ↦ by rw [hg v]; rfl)
    · exact O2Thm5Kernel.M1M1P1K8.kernelZero (fun v ↦ by rw [hg v]; rfl)
  · exact irrClass_oddP' (i := 9) (by decide) (by decide) (p := -1) (q := -1) (r := 1)
      (by norm_num) (by norm_num) (by norm_num) (by decide)

/-- **Theorem 5 (c)** (`K` algebraically closed of characteristic `0`). -/
theorem thm5CaseC [IsAlgClosed K] [CharZero K] : Thm5CaseC (K := K) := by
  rintro P p q r hN ⟨⟨hp | hp, hq | hq, hr | hr⟩, hl⟩ <;> subst hp hq hr
  · exact case_P1P1P1 P hN
  · exact case_P1P1M1 P hN
  · exact case_P1M1P1 P hN
  · exact case_P1M1M1 P hN
  · exact case_M1P1P1 P hN
  · exact absurd ⟨rfl, rfl⟩ hl
  · exact case_M1M1P1 P hN
  · exact absurd ⟨rfl, rfl⟩ hl

end

end IntegrableSystems.CubeType.O2Thm5CaseC
