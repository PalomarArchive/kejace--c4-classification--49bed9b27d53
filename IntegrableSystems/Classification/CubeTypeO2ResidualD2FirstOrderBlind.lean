module

public import IntegrableSystems.Classification.CubeTypeO2ResidualD2FirstOrderP45

/-!
# Lemma 12.1, Theorem 106.1, Theorem 3.1, Corollary 4.1, and Lemma 9.1 for Nonconstant-Exit D2
(`docs/conjectures/o2-rds-astra.md` §§2–4, §9.1, §12; `docs/conjectures/o2-jet-tower.md` §106)

Built on `CubeTypeO2ResidualD2FirstOrderP45.lean` (rational partial derivatives, universal GA cross
identity, `Symmetry.gen 2` transport, Wronskian nonvanishing, and Theorems 105.1–105.2).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace IntegrableSystems.CubeType.O2ResidualD2Moving

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2Thm5Statement
open IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2ConjSInfra
open IntegrableSystems.CubeType.O2ConjS2
open IntegrableSystems.CubeType.O2Residual
open IntegrableSystems.CubeType.O2ResidualFactors
open IntegrableSystems.CubeType.O2ResidualFrame
open IntegrableSystems.CubeType.O2ResidualPivot
open IntegrableSystems.CubeType.O2ResidualWeightedCube
open IntegrableSystems.CubeType.O2ResidualJacobianRational
open IntegrableSystems.CubeType.O2ResidualD1Reduction
open IntegrableSystems.CubeType.O2ResidualD1DirectBridge
open IntegrableSystems.CubeType.ReversalTransport

noncomputable section

/-! ## Section 5: Lemma 12.1 and Theorem 106.1 (`f|_{M₁} ≠ ψ(X₄)`, `f|_{M₃} ≠ ψ(X₅)`) -/

section Lemma121AndThm1061

variable {K : Type*} [Field K]

/-- Fast `RatField`-specialized version of `aeval_eq_of_degreeOf_eq_zero` avoiding `congr 2`
typeclass diamond unfolding on `FractionRing (MvPolynomial (Fin m) K)`. -/
theorem ratAeval_eq_of_deg0 {m n : ℕ} {i : Fin n} {P : MvPolynomial (Fin n) K}
    (hd : P.degreeOf i = 0) {f g : Fin n → RatField m K}
    (hfg : ∀ j, j ≠ i → f j = g j) :
    aeval f P = aeval g P := by
  rw [← aeval_update_zero_of_degreeOf_eq_zero hd, aeval_comp_aeval, aeval_comp_aeval]
  refine congrArg (fun v => aeval v P) (funext fun j => ?_)
  by_cases hji : j = i
  · subst hji; simp
  · simp [update_of_ne hji, hfg j hji]

/-- Helper for Lemma 12.1: if `U : RatField 9 K` has zero partial derivatives in variables
`1, 5, 6, 8`, then `U = ratEmb 9 K PU / ratEmb 9 K QU` with `PU, QU` free of `1, 5, 6, 8`. -/
private theorem exists_free4_of_ratPDeriv_eq_zero [CharZero K] (U : RatField 9 K)
    (h1 : ratPDeriv 1 U = 0) (h5 : ratPDeriv 5 U = 0)
    (h6 : ratPDeriv 6 U = 0) (h8 : ratPDeriv 8 U = 0) :
    ∃ PU QU : MvPolynomial (Fin 9) K, QU ≠ 0 ∧
      PU.degreeOf 1 = 0 ∧ QU.degreeOf 1 = 0 ∧
      PU.degreeOf 5 = 0 ∧ QU.degreeOf 5 = 0 ∧
      PU.degreeOf 6 = 0 ∧ QU.degreeOf 6 = 0 ∧
      PU.degreeOf 8 = 0 ∧ QU.degreeOf 8 = 0 ∧
      U = ratEmb 9 K PU / ratEmb 9 K QU := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hstep : ∀ (j : Fin 9) (p q : MvPolynomial (Fin 9) K), q ≠ 0 →
      ratPDeriv j (ratEmb 9 K p / ratEmb 9 K q) = 0 →
      ∃ c : K,
        let evc : MvPolynomial (Fin 9) K →ₐ[K] MvPolynomial (Fin 9) K :=
          aeval (update (X : Fin 9 → MvPolynomial (Fin 9) K) j (C c))
        evc q ≠ 0 ∧ (evc p).degreeOf j = 0 ∧ (evc q).degreeOf j = 0 ∧
        (∀ r : Fin 9, p.degreeOf r = 0 → (evc p).degreeOf r = 0) ∧
        (∀ r : Fin 9, q.degreeOf r = 0 → (evc q).degreeOf r = 0) ∧
        ratEmb 9 K p / ratEmb 9 K q = ratEmb 9 K (evc p) / ratEmb 9 K (evc q) := by
    intro j p q hq hder
    obtain ⟨p', q', hq', hp'j, hq'j, heq⟩ := exists_free_of_ratPDeriv_eq_zero j hder
    obtain ⟨c, hqc⟩ := exists_const_aeval_update_ne_zero j (mul_ne_zero hq hq')
    let evc : MvPolynomial (Fin 9) K →ₐ[K] MvPolynomial (Fin 9) K :=
      aeval (update (X : Fin 9 → MvPolynomial (Fin 9) K) j (C c))
    have hqc' : evc (q * q') ≠ 0 := hqc
    rw [map_mul] at hqc'
    have hq_c : evc q ≠ 0 := left_ne_zero_of_mul hqc'
    have hq'_c : evc q' ≠ 0 := right_ne_zero_of_mul hqc'
    have hdeg_evc : ∀ Q : MvPolynomial (Fin 9) K, (evc Q).degreeOf j = 0 := fun Q =>
      degreeOf_aeval_eq_zero _ Q j fun k _ => by
        by_cases hkj : k = j
        · subst hkj; simp [degreeOf_C]
        · simp [hkj, Ne.symm hkj, degreeOf_X]
    have hdeg_pres : ∀ (Q : MvPolynomial (Fin 9) K) (r : Fin 9), Q.degreeOf r = 0 → (evc Q).degreeOf r = 0 := by
      intro Q r hQr
      exact degreeOf_aeval_eq_zero _ Q r fun k hk => by
        by_cases hkj : k = j
        · subst hkj; simp [degreeOf_C]
        · have hkr : k ≠ r := fun h => by subst h; have := degreeOf_pos_of_mem_vars hk; omega
          simp [hkj, degreeOf_X, Ne.symm hkr]
    have hcross_poly : p * q' = q * p' := by
      apply ratEmb_injective 9
      rw [map_mul, map_mul]
      rw [div_eq_div_iff (fun h => hq (ratEmb_injective 9 (h.trans (map_zero _).symm)))
        (fun h => hq' (ratEmb_injective 9 (h.trans (map_zero _).symm)))] at heq
      linear_combination heq
    have hcross_c := congrArg evc hcross_poly
    simp only [map_mul] at hcross_c
    have hp'_fix : evc p' = p' := by
      dsimp only [evc]; conv_rhs => rw [← aeval_X_self p']
      exact aeval_eq_of_degreeOf_eq_zero hp'j (fun k hk => by simp [hk])
    have hq'_fix : evc q' = q' := by
      dsimp only [evc]; conv_rhs => rw [← aeval_X_self q']
      exact aeval_eq_of_degreeOf_eq_zero hq'j (fun k hk => by simp [hk])
    rw [hp'_fix, hq'_fix] at hcross_c
    refine ⟨c, hq_c, hdeg_evc p, hdeg_evc q, hdeg_pres p, hdeg_pres q, ?_⟩
    rw [heq, div_eq_div_iff (fun h => hq' (ratEmb_injective 9 (h.trans (map_zero _).symm)))
      (fun h => hq_c (ratEmb_injective 9 (h.trans (map_zero _).symm)))]
    rw [← map_mul, ← map_mul]
    exact congrArg (ratEmb 9 K) (by linear_combination -hcross_c)
  obtain ⟨p1, q1, hq1_ne, hp1_1, hq1_1, hU_eq1⟩ := exists_free_of_ratPDeriv_eq_zero 1 h1
  obtain ⟨c5, hq5, hp5_5, hq5_5, hp5_p, hq5_p, heq5⟩ := hstep 5 p1 q1 hq1_ne (hU_eq1 ▸ h5)
  set p2 := aeval (update (X : Fin 9 → MvPolynomial (Fin 9) K) 5 (C c5)) p1
  set q2 := aeval (update (X : Fin 9 → MvPolynomial (Fin 9) K) 5 (C c5)) q1
  obtain ⟨c6, hq6, hp6_6, hq6_6, hp6_p, hq6_p, heq6⟩ := hstep 6 p2 q2 hq5 (by rw [← heq5, ← hU_eq1]; exact h6)
  set p3 := aeval (update (X : Fin 9 → MvPolynomial (Fin 9) K) 6 (C c6)) p2
  set q3 := aeval (update (X : Fin 9 → MvPolynomial (Fin 9) K) 6 (C c6)) q2
  obtain ⟨c8, hq8, hp8_8, hq8_8, hp8_p, hq8_p, heq8⟩ := hstep 8 p3 q3 hq6 (by rw [← heq6, ← heq5, ← hU_eq1]; exact h8)
  set p4 := aeval (update (X : Fin 9 → MvPolynomial (Fin 9) K) 8 (C c8)) p3
  set q4 := aeval (update (X : Fin 9 → MvPolynomial (Fin 9) K) 8 (C c8)) q3
  exact ⟨p4, q4, hq8,
    hp8_p 1 (hp6_p 1 (hp5_p 1 hp1_1)), hq8_p 1 (hq6_p 1 (hq5_p 1 hq1_1)),
    hp8_p 5 (hp6_p 5 hp5_5), hq8_p 5 (hq6_p 5 hq5_5),
    hp8_p 6 hp6_6, hq8_p 6 hq6_6,
    hp8_8, hq8_8, hU_eq1.trans (heq5.trans (heq6.trans heq8))⟩

/-- Helper for Lemma 12.1: `(x, b, z, t, U)` is algebraically independent whenever `∂U/∂w ≠ 0`. -/
private theorem lemma121_u5_inj [CharZero K] (U : RatField 9 K) (hU_w : ratPDeriv 4 U ≠ 0) :
    Function.Injective
      (aeval (![ratEmb 9 K (X 0), ratEmb 9 K (X 2), ratEmb 9 K (X 3), ratEmb 9 K (X 7), U] : Fin 5 → RatField 9 K) :
        MvPolynomial (Fin 5) K →ₐ[K] RatField 9 K) := by
  refine aeval_injective_of_jacDet_ne_zero ![ratEmb 9 K (X 0), ratEmb 9 K (X 2), ratEmb 9 K (X 3), ratEmb 9 K (X 7), U]
    ![0, 2, 3, 7, 4] ?_
  have htri : Matrix.IsLowerTriangular
      (Matrix.of fun k j : Fin 5 =>
        ratPDeriv ((![0, 2, 3, 7, 4] : Fin 5 → Fin 9) j)
          ((![ratEmb 9 K (X 0), ratEmb 9 K (X 2), ratEmb 9 K (X 3), ratEmb 9 K (X 7), U] : Fin 5 → RatField 9 K) k)) := by
    intro k j hkj; simp only [Matrix.of_apply]
    fin_cases k <;> fin_cases j <;>
      first | exact absurd hkj (by decide) | simp [ratPDeriv_X]
  rw [Matrix.det_of_isLowerTriangular _ htri, Fin.prod_univ_five]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    ratPDeriv_X, ↓reduceIte, one_mul]
  exact hU_w

/-- Helper for Lemma 12.1 Case 1: `η = (x, b, z, w, t, U, v)` is dominant onto `K⁷` whenever
`U` is free of `v` (= 8) and depends on some `p ∉ {0, 2, 3, 4, 7, 8}`. -/
private theorem lemma121_eta_inj [CharZero K] (U : RatField 9 K) (hU_v : ratPDeriv 8 U = 0)
    (p : Fin 9) (hp0 : p ≠ 0) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hp4 : p ≠ 4) (hp7 : p ≠ 7)
    (hpU : ratPDeriv p U ≠ 0) :
    Function.Injective
      (aeval (![ratEmb 9 K (X 0), ratEmb 9 K (X 2), ratEmb 9 K (X 3), ratEmb 9 K (X 4),
        ratEmb 9 K (X 7), U, ratEmb 9 K (X 8)] : Fin 7 → RatField 9 K) :
        MvPolynomial (Fin 7) K →ₐ[K] RatField 9 K) := by
  refine aeval_injective_of_jacDet_ne_zero
    ![ratEmb 9 K (X 0), ratEmb 9 K (X 2), ratEmb 9 K (X 3), ratEmb 9 K (X 4),
      ratEmb 9 K (X 7), U, ratEmb 9 K (X 8)] ![0, 2, 3, 4, 7, p, 8] ?_
  have htri : Matrix.IsLowerTriangular
      (Matrix.of fun k j : Fin 7 =>
        ratPDeriv ((![0, 2, 3, 4, 7, p, 8] : Fin 7 → Fin 9) j)
          ((![ratEmb 9 K (X 0), ratEmb 9 K (X 2), ratEmb 9 K (X 3), ratEmb 9 K (X 4),
            ratEmb 9 K (X 7), U, ratEmb 9 K (X 8)] : Fin 7 → RatField 9 K) k)) := by
    intro k j hkj; simp only [Matrix.of_apply]
    fin_cases k <;> fin_cases j <;>
      first | exact absurd hkj (by decide) | simp [ratPDeriv_X, hU_v, hp0.symm, hp2.symm, hp3.symm, hp4.symm, hp7.symm]
  rw [Matrix.det_of_isLowerTriangular _ htri, Fin.prod_univ_seven]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    ratPDeriv_X, ↓reduceIte, one_mul, mul_one]
  exact hpU

/-- Pure commutative-ring identity for eliminating `(pu, qu)` in Lemma 12.1 Case 2. -/
private lemma mobius_elim_id {S : Type*} [CommRing S]
    (A B a1o a0o b1o b0o a1i a0i b1i b0i Ai Bi pu qu : S)
    (h1 : A * (pu * b1o + qu * b0o) - B * (pu * a1o + qu * a0o) = 0)
    (h2 : Ai * (pu * b1i + qu * b0i) - Bi * (pu * a1i + qu * a0i) = 0) :
    qu * (B * ((-a1o * a0i + a0o * a1i) * -Bi + (-a1o * b0i + a0o * b1i) * Ai) -
          A * ((-b1o * a0i + b0o * a1i) * -Bi + (-b1o * b0i + b0o * b1i) * Ai)) = 0 := by
  linear_combination (a1i * Bi - b1i * Ai) * h1 - (B * a1o - A * b1o) * h2

/-- Pure commutative-ring Wronskian factorization identity for Möbius composition in Lemma 12.1 Case 2. -/
private lemma mobius_wronskian_id {S : Type*} [CommRing S]
    (a1o a0o b1o b0o a1i a0i b1i b0i Ai Bi dAi dBi : S) :
    ((-a1o * a0i + a0o * a1i) * -Bi + (-a1o * b0i + a0o * b1i) * Ai) *
      ((-b1o * a0i + b0o * a1i) * -dBi + (-b1o * b0i + b0o * b1i) * dAi) -
    ((-b1o * a0i + b0o * a1i) * -Bi + (-b1o * b0i + b0o * b1i) * Ai) *
      ((-a1o * a0i + a0o * a1i) * -dBi + (-a1o * b0i + a0o * b1i) * dAi) =
    (a0o * b1o - b0o * a1o) * (a0i * b1i - b0i * a1i) * (Ai * dBi - Bi * dAi) := by
  ring

/-- Case 2 of Lemma 12.1 (`U` free of `a, c, s, v` = vars `1, 5, 6, 8`): Möbius composition and
Wronskian factorization yield `A(η) ≠ 0` and `∂_v f(η) ≠ 0`. -/
private theorem lemma121_case2 [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hGood : GoodRule R) (U : RatField 9 K)
    (hA123 : aeval (![ratEmb 9 K (X 0), ratEmb 9 K (X 1), ratEmb 9 K (X 2), ratEmb 9 K (X 3),
        ratEmb 9 K (X 5), ratEmb 9 K (X 6), ratEmb 9 K (X 7)] : Fin 7 → RatField 9 K) (pivot7Free R) ≠ 0)
    (hlo6 : ratPDeriv 7 (-aeval (![ratEmb 9 K (X 0), ratEmb 9 K (X 1), ratEmb 9 K (X 2), ratEmb 9 K (X 3),
        ratEmb 9 K (X 5), ratEmb 9 K (X 6), ratEmb 9 K (X 7)] : Fin 7 → RatField 9 K) (const7Free R) /
        aeval (![ratEmb 9 K (X 0), ratEmb 9 K (X 1), ratEmb 9 K (X 2), ratEmb 9 K (X 3),
        ratEmb 9 K (X 5), ratEmb 9 K (X 6), ratEmb 9 K (X 7)] : Fin 7 → RatField 9 K) (pivot7Free R)) ≠ 0)
    (hW₆_q : aeval (![ratEmb 9 K (X 0), ratEmb 9 K (X 1), ratEmb 9 K (X 2), ratEmb 9 K (X 4),
        ratEmb 9 K (X 5), ratEmb 9 K (X 6), 0] : Fin 7 → RatField 9 K)
        (aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 6 0) (pivot7Free R) * pderiv 6 (const7Free R) -
         aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 6 0) (const7Free R) * pderiv 6 (pivot7Free R)) ≠ 0)
    (hA124_ne : aeval (![ratEmb 9 K (X 0), ratEmb 9 K (X 1), ratEmb 9 K (X 2), ratEmb 9 K (X 4),
        ratEmb 9 K (X 5), ratEmb 9 K (X 6), U] : Fin 7 → RatField 9 K) (pivot7Free R) ≠ 0)
    (hsol124 : aeval (![ratEmb 9 K (X 0), ratEmb 9 K (X 1), ratEmb 9 K (X 2), ratEmb 9 K (X 4),
        ratEmb 9 K (X 5), ratEmb 9 K (X 6), U] : Fin 7 → RatField 9 K) (const7Free R) +
      (-aeval (![ratEmb 9 K (X 0), ratEmb 9 K (X 1), ratEmb 9 K (X 2), ratEmb 9 K (X 3),
        ratEmb 9 K (X 5), ratEmb 9 K (X 6), ratEmb 9 K (X 7)] : Fin 7 → RatField 9 K) (const7Free R) /
       aeval (![ratEmb 9 K (X 0), ratEmb 9 K (X 1), ratEmb 9 K (X 2), ratEmb 9 K (X 3),
        ratEmb 9 K (X 5), ratEmb 9 K (X 6), ratEmb 9 K (X 7)] : Fin 7 → RatField 9 K) (pivot7Free R)) *
      aeval (![ratEmb 9 K (X 0), ratEmb 9 K (X 1), ratEmb 9 K (X 2), ratEmb 9 K (X 4),
        ratEmb 9 K (X 5), ratEmb 9 K (X 6), U] : Fin 7 → RatField 9 K) (pivot7Free R) = 0)
    (hU_w : ratPDeriv 4 U ≠ 0)
    (hU1 : ratPDeriv 1 U = 0) (hU5 : ratPDeriv 5 U = 0)
    (hU6 : ratPDeriv 6 U = 0) (hU_v : ratPDeriv 8 U = 0) :
    let e := ratEmb 9 K
    let η : Fin 7 → RatField 9 K := ![e (X 0), e (X 2), e (X 3), e (X 4), e (X 7), U, e (X 8)]
    aeval η (pivot7Free R) ≠ 0 ∧
    ratPDeriv 8 (-aeval η (const7Free R) / aeval η (pivot7Free R)) ≠ 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  intro e η
  set A := pivot7Free R
  set B := const7Free R
  have hR : PolyMA R := hGood.1
  have h7 : (7 : Fin 8) ∈ R.vars := hGood.2.2.1 ▸ Finset.mem_univ 7
  obtain ⟨hA_dec, ha1_d, ha0_d⟩ := affine_decomp_var (6 : Fin 7) (polyMA_pivot7Free hR 6)
  obtain ⟨hB_dec, hb1_d, hb0_d⟩ := affine_decomp_var (6 : Fin 7) (polyMA_const7Free hR 6)
  set a₁ := pderiv (6 : Fin 7) A
  set a₀ := aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 6 0) A
  set b₁ := pderiv (6 : Fin 7) B
  set b₀ := aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 6 0) B
  set W₆ : MvPolynomial (Fin 7) K := a₀ * b₁ - b₀ * a₁
  have hW₆_eq : A * pderiv 6 B - B * pderiv 6 A = W₆ := by
    dsimp only [W₆, a₁, a₀, b₁, b₀]; linear_combination pderiv 6 B * hA_dec - pderiv 6 A * hB_dec
  have hW₆_d : W₆.degreeOf 6 = 0 := by
    dsimp only [W₆]; rw [sub_eq_add_neg]; apply Nat.eq_zero_of_le_zero
    exact le_trans (degreeOf_add_le _ _ _) (max_le
      (le_trans (degreeOf_mul_le _ _ _) (by rw [ha0_d, hb1_d]))
      (by rw [degreeOf_neg]; exact le_trans (degreeOf_mul_le _ _ _) (by rw [hb0_d, ha1_d])))
  let p123 : Fin 7 → RatField 9 K := ![e (X 0), e (X 1), e (X 2), e (X 3), e (X 5), e (X 6), e (X 7)]
  let q124 : Fin 7 → RatField 9 K := ![e (X 0), e (X 1), e (X 2), e (X 4), e (X 5), e (X 6), 0]
  let p124 : Fin 7 → RatField 9 K := ![e (X 0), e (X 1), e (X 2), e (X 4), e (X 5), e (X 6), U]
  have hp124_free : ∀ P : MvPolynomial (Fin 7) K, P.degreeOf 6 = 0 → aeval p124 P = aeval q124 P := fun P hP => by
    refine ratAeval_eq_of_deg0 hP fun j hj => ?_
    fin_cases j <;> first | exact absurd (by decide) hj | simp [p124, q124]
  obtain ⟨PU, QU, hQU_ne, hPU1, hQU1, hPU5, hQU5, hPU6, hQU6, hPU8, hQU8, hU_pq⟩ :=
    exists_free4_of_ratPDeriv_eq_zero U hU1 hU5 hU6 hU_v
  let p123P : Fin 7 → MvPolynomial (Fin 9) K := ![X 0, X 1, X 2, X 3, X 5, X 6, X 7]
  let q124P : Fin 7 → MvPolynomial (Fin 9) K := ![X 0, X 1, X 2, X 4, X 5, X 6, 0]
  have hp123_emb : ∀ P : MvPolynomial (Fin 7) K, e (aeval p123P P) = aeval p123 P := fun P => by
    dsimp only [e]; rw [ratEmb_aeval]; apply congrArg (fun v => aeval v _); funext j; fin_cases j <;> simp [p123P, p123, e]
  have hq124_emb : ∀ P : MvPolynomial (Fin 7) K, e (aeval q124P P) = aeval q124 P := fun P => by
    dsimp only [e]; rw [ratEmb_aeval]; apply congrArg (fun v => aeval v _); funext j; fin_cases j <;> simp [q124P, q124, e]
  have hA123P_ne : aeval p123P A ≠ 0 := fun h0 => hA123 (by rw [← hp123_emb, h0, map_zero])
  have hW6_123P_ne : aeval p123P W₆ ≠ 0 := by
    intro h0
    have h1 : aeval p123 W₆ = 0 := by rw [← hp123_emb, h0, map_zero]
    rw [← hW₆_eq, map_sub, map_mul, map_mul] at h1
    apply hlo6
    rw [ratPDeriv_div_eq_zero_iff _ _ _ hA123, ratPDeriv_neg, ratPDeriv_aeval, ratPDeriv_aeval]
    have hsum : ∀ P : MvPolynomial (Fin 7) K,
        ∑ k : Fin 7, aeval p123 (pderiv k P) * ratPDeriv 7 (p123 k) = aeval p123 (pderiv 6 P) := fun P => by
      rw [Finset.sum_eq_single 6]
      · simp [p123, e, ratPDeriv_X]
      · intro k _ hk6; fin_cases k <;> first | exact absurd rfl hk6 | simp [p123, e, ratPDeriv_X]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, hsum]; linear_combination -h1
  have hW6_124P_ne : aeval q124P W₆ ≠ 0 := fun h0 => hW₆_q (by rw [← hq124_emb, h0, map_zero])
  have hQU_e : e QU ≠ 0 := fun h => hQU_ne (ratEmb_injective 9 (h.trans (map_zero _).symm))
  have hA124_num_ne : PU * aeval q124P a₁ + QU * aeval q124P a₀ ≠ 0 := by
    intro h0; apply hA124_ne
    have hA_dec' : A = X 6 * a₁ + a₀ := hA_dec
    change aeval p124 A = 0
    rw [hA_dec', map_add, map_mul, aeval_X, hp124_free a₁ ha1_d, hp124_free a₀ ha0_d]
    change U * aeval q124 a₁ + aeval q124 a₀ = 0
    rw [hU_pq]
    have h1 := congrArg e h0
    rw [map_zero, map_add, map_mul, map_mul, hq124_emb, hq124_emb] at h1
    apply mul_left_cancel₀ hQU_e
    rw [mul_zero, mul_add, ← mul_assoc, mul_div_cancel₀ _ hQU_e]
    exact h1
  have hEqOut : aeval p123P A * (PU * aeval q124P b₁ + QU * aeval q124P b₀) -
      aeval p123P B * (PU * aeval q124P a₁ + QU * aeval q124P a₀) = 0 := by
    apply ratEmb_injective 9
    change e _ = e 0
    rw [map_zero, map_sub, map_mul, map_mul, map_add, map_mul, map_mul, map_add, map_mul, map_mul,
      hp123_emb, hp123_emb, hq124_emb, hq124_emb, hq124_emb, hq124_emb]
    have hA_dec' : A = X 6 * a₁ + a₀ := hA_dec
    have hB_dec' : B = X 6 * b₁ + b₀ := hB_dec
    have hA124_eq : aeval p124 A = U * aeval q124 a₁ + aeval q124 a₀ := by
      rw [hA_dec', map_add, map_mul, aeval_X, hp124_free a₁ ha1_d, hp124_free a₀ ha0_d]; rfl
    have hB124_eq : aeval p124 B = U * aeval q124 b₁ + aeval q124 b₀ := by
      rw [hB_dec', map_add, map_mul, aeval_X, hp124_free b₁ hb1_d, hp124_free b₀ hb0_d]; rfl
    have hsol' : aeval p124 B + (-aeval p123 B / aeval p123 A) * aeval p124 A = 0 := hsol124
    rw [hA124_eq, hB124_eq, hU_pq] at hsol'
    have hA123' : aeval p123 A ≠ 0 := hA123
    have hQU_b : e QU * (e PU / e QU * aeval q124 b₁ + aeval q124 b₀) = e PU * aeval q124 b₁ + e QU * aeval q124 b₀ := by
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hQU_e]
    have hQU_a : e QU * (e PU / e QU * aeval q124 a₁ + aeval q124 a₀) = e PU * aeval q124 a₁ + e QU * aeval q124 a₀ := by
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hQU_e]
    have h2 : aeval p123 A * (e QU * ((e PU / e QU * aeval q124 b₁ + aeval q124 b₀) +
        (-aeval p123 B / aeval p123 A) * (e PU / e QU * aeval q124 a₁ + aeval q124 a₀))) = 0 := by
      rw [hsol', mul_zero, mul_zero]
    rw [mul_add, hQU_b, mul_left_comm (e QU), hQU_a, mul_add, ← mul_assoc, mul_div_cancel₀ _ hA123'] at h2
    linear_combination h2
  -- Choose generic constants `(a*, c*, s*) ∈ K³`
  set Gprod1 : MvPolynomial (Fin 9) K :=
    aeval p123P A * aeval p123P W₆ * aeval q124P W₆ * (PU * aeval q124P a₁ + QU * aeval q124P a₀)
  have hGprod1_ne : Gprod1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hA123P_ne hW6_123P_ne) hW6_124P_ne) hA124_num_ne
  obtain ⟨aStar, haStar⟩ := exists_const_aeval_update_ne_zero 1 hGprod1_ne
  set Gprod1a := aeval (update (X : Fin 9 → MvPolynomial (Fin 9) K) 1 (C aStar)) Gprod1
  obtain ⟨cStar, hcStar⟩ := exists_const_aeval_update_ne_zero 5 haStar
  set Gprod1ac := aeval (update (X : Fin 9 → MvPolynomial (Fin 9) K) 5 (C cStar)) Gprod1a
  obtain ⟨sStar, hsStar⟩ := exists_const_aeval_update_ne_zero 6 hcStar
  let evStar : MvPolynomial (Fin 9) K →ₐ[K] MvPolynomial (Fin 9) K :=
    aeval (![X 0, C aStar, X 2, X 3, X 4, C cStar, C sStar, X 7, X 8] : Fin 9 → MvPolynomial (Fin 9) K)
  have hevStar_comp : ∀ P : MvPolynomial (Fin 9) K,
      aeval (update X 6 (C sStar)) (aeval (update X 5 (C cStar)) (aeval (update X 1 (C aStar)) P)) = evStar P := fun P => by
    dsimp only [evStar]
    rw [aeval_comp_aeval, aeval_comp_aeval]
    apply congrArg (fun v => aeval v _); funext j; fin_cases j <;> simp
  have hG1_star : evStar Gprod1 ≠ 0 := by rwa [← hevStar_comp]
  have hPU_star : evStar PU = PU := by
    dsimp only [evStar]; conv_rhs => rw [← aeval_X_self PU]
    refine aeval_eq_of_vars _ _ _ fun j hj => ?_
    have hdj : 0 < PU.degreeOf j := degreeOf_pos_of_mem_vars hj
    fin_cases j
    · rfl
    · exact absurd hdj (by rw [show (⟨1, by omega⟩ : Fin 9) = 1 from rfl, hPU1]; omega)
    · rfl
    · rfl
    · rfl
    · exact absurd hdj (by rw [show (⟨5, by omega⟩ : Fin 9) = 5 from rfl, hPU5]; omega)
    · exact absurd hdj (by rw [show (⟨6, by omega⟩ : Fin 9) = 6 from rfl, hPU6]; omega)
    · rfl
    · rfl
  have hQU_star : evStar QU = QU := by
    dsimp only [evStar]; conv_rhs => rw [← aeval_X_self QU]
    refine aeval_eq_of_vars _ _ _ fun j hj => ?_
    have hdj : 0 < QU.degreeOf j := degreeOf_pos_of_mem_vars hj
    fin_cases j
    · rfl
    · exact absurd hdj (by rw [show (⟨1, by omega⟩ : Fin 9) = 1 from rfl, hQU1]; omega)
    · rfl
    · rfl
    · rfl
    · exact absurd hdj (by rw [show (⟨5, by omega⟩ : Fin 9) = 5 from rfl, hQU5]; omega)
    · exact absurd hdj (by rw [show (⟨6, by omega⟩ : Fin 9) = 6 from rfl, hQU6]; omega)
    · rfl
    · rfl
  set Gprod2 : MvPolynomial (Fin 9) K :=
    QU * aeval q124P W₆ * evStar (aeval q124P W₆) *
    (PU * aeval q124P a₁ + QU * aeval q124P a₀) *
    evStar (PU * aeval q124P a₁ + QU * aeval q124P a₀)
  have hGprod2_ne : Gprod2 ≠ 0 := by
    have hG1_m : evStar (aeval p123P A) * evStar (aeval p123P W₆) * evStar (aeval q124P W₆) *
        evStar (PU * aeval q124P a₁ + QU * aeval q124P a₀) ≠ 0 := by
      simpa only [Gprod1, map_mul] using hG1_star
    have h1 : evStar (aeval q124P W₆) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hG1_m)
    have h2 : evStar (PU * aeval q124P a₁ + QU * aeval q124P a₀) ≠ 0 := right_ne_zero_of_mul hG1_m
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hQU_ne hW6_124P_ne) h1) hA124_num_ne) h2
  obtain ⟨wStar, hwStar⟩ := exists_const_aeval_update_ne_zero 4 hGprod2_ne
  let evW : MvPolynomial (Fin 9) K →ₐ[K] MvPolynomial (Fin 9) K :=
    aeval (update (X : Fin 9 → MvPolynomial (Fin 9) K) 4 (C wStar))
  let mapOuter : Fin 7 → MvPolynomial (Fin 7) K := ![X 0, X 1, X 2, C wStar, X 4, X 5, 0]
  let mapInner : Fin 7 → MvPolynomial (Fin 7) K := ![X 0, C aStar, X 2, X 3, C cStar, C sStar, X 6]
  let mapInnerW : Fin 7 → MvPolynomial (Fin 7) K := ![X 0, C aStar, X 2, C wStar, C cStar, C sStar, 0]
  set a1o := aeval mapOuter a₁
  set a0o := aeval mapOuter a₀
  set b1o := aeval mapOuter b₁
  set b0o := aeval mapOuter b₀
  set a1i := aeval mapInnerW a₁
  set a0i := aeval mapInnerW a₀
  set b1i := aeval mapInnerW b₁
  set b0i := aeval mapInnerW b₀
  set Ai := aeval mapInner A
  set Bi := aeval mapInner B
  set P_pol : MvPolynomial (Fin 7) K :=
    (-b1o * a0i + b0o * a1i) * (-Bi) + (-b1o * b0i + b0o * b1i) * Ai
  set Q_pol : MvPolynomial (Fin 7) K :=
    (-a1o * a0i + a0o * a1i) * (-Bi) + (-a1o * b0i + a0o * b1i) * Ai
  have hmo : ∀ P : MvPolynomial (Fin 7) K, evW (aeval q124P P) = aeval p123P (aeval mapOuter P) := fun P => by
    dsimp only [evW]; rw [aeval_comp_aeval, aeval_comp_aeval]
    apply congrArg (fun v => aeval v _); funext j; fin_cases j <;> simp [q124P, p123P, mapOuter]
  have hmiW : ∀ P : MvPolynomial (Fin 7) K,
      evW (evStar (aeval q124P P)) = aeval p123P (aeval mapInnerW P) := fun P => by
    dsimp only [evW, evStar]; rw [aeval_comp_aeval, aeval_comp_aeval, aeval_comp_aeval]
    apply congrArg (fun v => aeval v _); funext j; fin_cases j <;> simp [q124P, p123P, mapInnerW]
  have hmi : ∀ P : MvPolynomial (Fin 7) K,
      evW (evStar (aeval p123P P)) = aeval p123P (aeval mapInner P) := fun P => by
    dsimp only [evW, evStar]; rw [aeval_comp_aeval, aeval_comp_aeval, aeval_comp_aeval]
    apply congrArg (fun v => aeval v _); funext j; fin_cases j <;> simp [p123P, mapInner]
  have hBQ_eq_AP : B * Q_pol = A * P_pol := by
    have hp123_inj : Function.Injective (aeval p123P : MvPolynomial (Fin 7) K →ₐ[K] MvPolynomial (Fin 9) K) := by
      have hren : ∀ P : MvPolynomial (Fin 7) K, aeval p123P P = rename (![0, 1, 2, 3, 5, 6, 7] : Fin 7 → Fin 9) P := fun P => by
        rw [rename_eq_aeval_X]; apply congrArg (fun v => aeval v _); funext j; fin_cases j <;> rfl
      intro P Q hPQ; rw [hren, hren] at hPQ
      exact rename_injective _ (by decide) hPQ
    apply hp123_inj
    rw [map_mul, map_mul]
    have h1 := congrArg evW hEqOut
    have h2 := congrArg evW (congrArg evStar hEqOut)
    simp only [map_sub, map_mul, map_add, map_zero, hPU_star, hQU_star] at h1 h2
    have h123_fix : ∀ P : MvPolynomial (Fin 7) K, evW (aeval p123P P) = aeval p123P P := fun P => by
      dsimp only [evW]; rw [aeval_comp_aeval]
      apply congrArg (fun v => aeval v _); funext j; fin_cases j <;> simp [p123P]
    simp only [h123_fix, hmo] at h1
    simp only [hmi, hmiW] at h2
    set pu := evW PU
    set qu := evW QU
    have hqu_ne : qu ≠ 0 := by
      have : evW Gprod2 ≠ 0 := hwStar
      simp only [Gprod2, map_mul] at this
      exact left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul this)))
    have hring' : qu * (aeval p123P B * aeval p123P Q_pol - aeval p123P A * aeval p123P P_pol) = 0 := by
      simp only [P_pol, Q_pol, a1o, a0o, b1o, b0o, a1i, a0i, b1i, b0i, Ai, Bi,
        map_add, map_sub, map_mul, map_neg] at h1 h2 ⊢
      exact mobius_elim_id _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hring').resolve_left hqu_ne)
  have hA_dvd_Q : A ∣ Q_pol :=
    (isRelPrime_pivot7Free_const7Free hGood.1 hGood.2.1 h7).dvd_of_dvd_mul_left ⟨P_pol, hBQ_eq_AP⟩
  obtain ⟨D, hQD⟩ := hA_dvd_Q
  have hPD : P_pol = B * D := by
    have hmul : A * (P_pol - B * D) = 0 := by linear_combination -hBQ_eq_AP + B * hQD
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (pivot7Free_ne_zero hGood.1 h7))
  have hW_PQ_D : Q_pol * pderiv 6 P_pol - P_pol * pderiv 6 Q_pol = D ^ 2 * W₆ := by
    rw [hQD, hPD, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ← hW₆_eq]
    ring
  have hpd6_const : ∀ (M : Fin 7 → MvPolynomial (Fin 7) K) (P : MvPolynomial (Fin 7) K),
      (∀ j : Fin 7, (M j).degreeOf 6 = 0) → pderiv 6 (aeval M P) = 0 := by
    intro M P hM
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p k hp =>
      simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp,
        pderiv_eq_zero_of_degreeOf_eq_zero (hM k), mul_zero, add_zero]
  have hpd6_inner : ∀ P : MvPolynomial (Fin 7) K,
      pderiv 6 (aeval mapInner P) = aeval mapInner (pderiv 6 P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
    | mul_X p k hp =>
      simp only [map_mul, aeval_X, Derivation.leibniz, pderiv_X, smul_eq_mul, hp, Pi.single_apply]
      fin_cases k <;> simp [mapInner]
  have hW_PQ_fac : Q_pol * pderiv 6 P_pol - P_pol * pderiv 6 Q_pol =
      aeval mapOuter W₆ * aeval mapInnerW W₆ * aeval mapInner W₆ := by
    have hmo6 : ∀ j : Fin 7, (mapOuter j).degreeOf 6 = 0 := fun j => by
      fin_cases j <;> simp [mapOuter, degreeOf_X, degreeOf_C]
    have hmiW6 : ∀ j : Fin 7, (mapInnerW j).degreeOf 6 = 0 := fun j => by
      fin_cases j <;> simp [mapInnerW, degreeOf_X, degreeOf_C]
    have hpd_P : pderiv 6 P_pol =
        (-b1o * a0i + b0o * a1i) * (-aeval mapInner (pderiv 6 B)) +
        (-b1o * b0i + b0o * b1i) * aeval mapInner (pderiv 6 A) := by
      dsimp only [P_pol, a1o, a0o, b1o, b0o, a1i, a0i, b1i, b0i, Ai, Bi]
      simp only [map_add, map_sub, map_neg, Derivation.leibniz, smul_eq_mul,
        hpd6_const mapOuter _ hmo6, hpd6_const mapInnerW _ hmiW6, hpd6_inner,
        mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero]
    have hpd_Q : pderiv 6 Q_pol =
        (-a1o * a0i + a0o * a1i) * (-aeval mapInner (pderiv 6 B)) +
        (-a1o * b0i + a0o * b1i) * aeval mapInner (pderiv 6 A) := by
      dsimp only [Q_pol, a1o, a0o, b1o, b0o, a1i, a0i, b1i, b0i, Ai, Bi]
      simp only [map_add, map_sub, map_neg, Derivation.leibniz, smul_eq_mul,
        hpd6_const mapOuter _ hmo6, hpd6_const mapInnerW _ hmiW6, hpd6_inner,
        mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero]
    rw [hpd_P, hpd_Q]
    have hWi : aeval mapInner W₆ = Ai * aeval mapInner (pderiv 6 B) - Bi * aeval mapInner (pderiv 6 A) := by
      rw [← hW₆_eq]; simp [Ai, Bi]
    rw [hWi]
    dsimp only [P_pol, Q_pol, W₆, a1o, a0o, b1o, b0o, a1i, a0i, b1i, b0i, Ai, Bi]
    simp only [map_sub, map_mul]
    exact mobius_wronskian_id _ _ _ _ _ _ _ _ _ _ _ _
  have hfac1_η : aeval η (aeval mapOuter W₆) ≠ 0 := by
    have hW_outer_ne : aeval mapOuter W₆ ≠ 0 := by
      intro h0
      have : evW Gprod2 ≠ 0 := hwStar
      simp only [Gprod2, map_mul] at this
      have hne := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul this)))
      rw [hmo, h0, map_zero] at hne; exact hne rfl
    let W5 : MvPolynomial (Fin 5) K :=
      aeval (![X 0, X 1, X 2, 0, X 3, X 4, 0] : Fin 7 → MvPolynomial (Fin 5) K) (aeval mapOuter W₆)
    have hW_eq : aeval mapOuter W₆ = rename (![0, 1, 2, 4, 5] : Fin 5 → Fin 7) W5 := by
      dsimp only [W5]; rw [rename_eq_aeval_X, aeval_comp_aeval, aeval_comp_aeval]
      apply congrArg (fun v => aeval v _); funext j; fin_cases j <;> simp [mapOuter]
    have hW5_ne : W5 ≠ 0 := fun h => hW_outer_ne (by rw [hW_eq, h, map_zero])
    have hu5_inj := lemma121_u5_inj U hU_w
    rw [hW_eq, aeval_rename]
    have hcomp : η ∘ ![0, 1, 2, 4, 5] = ![e (X 0), e (X 2), e (X 3), e (X 7), U] := by
      funext j; fin_cases j <;> simp [η]
    rw [hcomp]
    exact fun h => hW5_ne (hu5_inj (h.trans (map_zero _).symm))
  have hfac2_η : aeval η (aeval mapInnerW W₆) ≠ 0 := by
    have hW_iW_ne : aeval mapInnerW W₆ ≠ 0 := by
      intro h0
      have : evW Gprod2 ≠ 0 := hwStar
      simp only [Gprod2, map_mul] at this
      have hne := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul this))
      rw [hmiW, h0, map_zero] at hne; exact hne rfl
    let W2 : MvPolynomial (Fin 2) K :=
      aeval (![X 0, 0, X 1, 0, 0, 0, 0] : Fin 7 → MvPolynomial (Fin 2) K) (aeval mapInnerW W₆)
    have hW_eq : aeval mapInnerW W₆ = rename (![0, 2] : Fin 2 → Fin 7) W2 := by
      dsimp only [W2]; rw [rename_eq_aeval_X, aeval_comp_aeval, aeval_comp_aeval]
      apply congrArg (fun v => aeval v _); funext j; fin_cases j <;> simp [mapInnerW]
    have hW2_ne : W2 ≠ 0 := fun h => hW_iW_ne (by rw [hW_eq, h, map_zero])
    rw [hW_eq, aeval_rename]
    have hcomp : η ∘ ![0, 2] = ![e (X 0), e (X 3)] := by funext j; fin_cases j <;> simp [η]
    rw [hcomp]
    have hren : aeval (![e (X 0), e (X 3)] : Fin 2 → RatField 9 K) W2 = e (rename (![0, 3] : Fin 2 → Fin 9) W2) := by
      dsimp only [e]; rw [rename_eq_aeval_X, ratEmb_aeval]; apply congrArg (fun v => aeval v _); funext i; fin_cases i <;> simp [e]
    rw [hren]
    exact fun h => hW2_ne (rename_injective _ (by decide) (ratEmb_injective 9 (h.trans (map_zero _).symm)))
  have hfac3_η : aeval η (aeval mapInner W₆) ≠ 0 := by
    have hW_i_ne : aeval mapInner W₆ ≠ 0 := by
      intro h0
      have hG1_m : evStar (aeval p123P A) * evStar (aeval p123P W₆) * evStar (aeval q124P W₆) *
          evStar (PU * aeval q124P a₁ + QU * aeval q124P a₀) ≠ 0 := by
        simpa only [Gprod1, map_mul] using hG1_star
      have h1 : evStar (aeval p123P W₆) ≠ 0 :=
        right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hG1_m))
      have hmi0 : evStar (aeval p123P W₆) = aeval p123P (aeval mapInner W₆) := by
        dsimp only [evStar]; rw [aeval_comp_aeval, aeval_comp_aeval]
        apply congrArg (fun v => aeval v _); funext j; fin_cases j <;> simp [p123P, mapInner]
      rw [hmi0, h0, map_zero] at h1; exact h1 rfl
    let W3 : MvPolynomial (Fin 3) K :=
      aeval (![X 0, 0, X 1, X 2, 0, 0, 0] : Fin 7 → MvPolynomial (Fin 3) K) (aeval mapInner W₆)
    have hW_eq : aeval mapInner W₆ = rename (![0, 2, 3] : Fin 3 → Fin 7) W3 := by
      dsimp only [W3]; rw [rename_eq_aeval_X, aeval_comp_aeval, aeval_comp_aeval]
      refine aeval_eq_of_degreeOf_eq_zero hW₆_d fun j hj => ?_
      fin_cases j <;> first | exact absurd (by decide) hj | simp [mapInner]
    have hW3_ne : W3 ≠ 0 := fun h => hW_i_ne (by rw [hW_eq, h, map_zero])
    rw [hW_eq, aeval_rename]
    have hcomp : η ∘ ![0, 2, 3] = ![e (X 0), e (X 3), e (X 4)] := by funext j; fin_cases j <;> simp [η]
    rw [hcomp]
    have hren : aeval (![e (X 0), e (X 3), e (X 4)] : Fin 3 → RatField 9 K) W3 =
        e (rename (![0, 3, 4] : Fin 3 → Fin 9) W3) := by
      dsimp only [e]; rw [rename_eq_aeval_X, ratEmb_aeval]; apply congrArg (fun v => aeval v _); funext i; fin_cases i <;> simp [e]
    rw [hren]
    exact fun h => hW3_ne (rename_injective _ (by decide) (ratEmb_injective 9 (h.trans (map_zero _).symm)))
  have hW_PQ_η : aeval η (Q_pol * pderiv 6 P_pol - P_pol * pderiv 6 Q_pol) ≠ 0 := by
    rw [hW_PQ_fac, map_mul, map_mul]
    exact mul_ne_zero (mul_ne_zero hfac1_η hfac2_η) hfac3_η
  have hW6_η : aeval η W₆ ≠ 0 := by
    rw [hW_PQ_D, map_mul] at hW_PQ_η
    exact right_ne_zero_of_mul hW_PQ_η
  have hA_η : aeval η A ≠ 0 := by
    intro hA0
    have hQ0 : aeval η Q_pol = 0 := by rw [hQD, map_mul, hA0, zero_mul]
    have hpdQ0 : aeval η (pderiv 6 Q_pol) = 0 := by
      have hder := congrArg (ratPDeriv 8) hQ0
      rw [ratPDeriv_zero, ratPDeriv_aeval, Finset.sum_eq_single 6] at hder
      · dsimp only [η] at hder; simpa [e, ratPDeriv_X] using hder
      · intro k _ hk6; dsimp only [η]
        fin_cases k <;> first | exact absurd rfl hk6 | simp [e, ratPDeriv_X, hU_v]
      · intro h; exact absurd (Finset.mem_univ _) h
    apply hW_PQ_η
    rw [map_sub, map_mul, map_mul, hQ0, hpdQ0, zero_mul, mul_zero, sub_self]
  refine ⟨hA_η, ?_⟩
  rw [ne_eq, ratPDeriv_div_eq_zero_iff _ _ _ hA_η, ratPDeriv_neg, ratPDeriv_aeval, ratPDeriv_aeval]
  have hsum : ∀ P : MvPolynomial (Fin 7) K,
      ∑ k : Fin 7, aeval η (pderiv k P) * ratPDeriv 8 (η k) = aeval η (pderiv 6 P) := fun P => by
    dsimp only [η]
    rw [Finset.sum_eq_single 6]
    · simp [e, ratPDeriv_X]
    · intro k _ hk6; fin_cases k <;> first | exact absurd rfl hk6 | simp [e, ratPDeriv_X, hU_v]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, hsum]
  intro h0
  apply hW6_η
  rw [← hW₆_eq, map_sub, map_mul, map_mul]; linear_combination -h0

/-- **Lemma 12.1 (`o2-rds-astra.md` §12.1)**:
For `GoodRule R` in `RatField 9 K` with variables `(x, a, b, z, w, c, s, t, v)`:
let `y = f(x, a, b, z, c, s, t)` and let `U` be the rational solve in slot 6 of
`f(x, a, b, w, c, s, U) = y`. Then:
1. `A(x, a, b, w, c, s, U) ≠ 0`, `B(x, a, b, w, c, s, U) + y * A(x, a, b, w, c, s, U) = 0`,
   `ratPDeriv 4 U ≠ 0` (`∂U/∂w ≠ 0`), and `ratPDeriv 8 U = 0` (`U` free of `v`).
2. At `η = (x, b, z, w, t, U, v)`: `A(η) ≠ 0` and `ratPDeriv 8 (-B(η) / A(η)) ≠ 0` (`f₆(η) ≠ 0`). -/
theorem lemma121_equal_output_incidence [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hGood : GoodRule R) :
    let e := ratEmb 9 K
    let p123 : Fin 7 → RatField 9 K := ![e (X 0), e (X 1), e (X 2), e (X 3), e (X 5), e (X 6), e (X 7)]
    let y : RatField 9 K := -aeval p123 (const7Free R) / aeval p123 (pivot7Free R)
    ∃ U : RatField 9 K,
      let p124 : Fin 7 → RatField 9 K := ![e (X 0), e (X 1), e (X 2), e (X 4), e (X 5), e (X 6), U]
      let η : Fin 7 → RatField 9 K := ![e (X 0), e (X 2), e (X 3), e (X 4), e (X 7), U, e (X 8)]
      aeval p124 (pivot7Free R) ≠ 0 ∧
      aeval p124 (const7Free R) + y * aeval p124 (pivot7Free R) = 0 ∧
      ratPDeriv 4 U ≠ 0 ∧
      ratPDeriv 8 U = 0 ∧
      aeval η (pivot7Free R) ≠ 0 ∧
      ratPDeriv 8 (-aeval η (const7Free R) / aeval η (pivot7Free R)) ≠ 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  intro e p123 y
  set A := pivot7Free R
  set B := const7Free R
  have hR := hGood.1
  have h7 : (7 : Fin 8) ∈ R.vars := hGood.2.2.1 ▸ Finset.mem_univ 7
  -- Write `A = X 6 * a₁ + a₀`, `B = X 6 * b₁ + b₀` (degree 0 in `X 6`)
  obtain ⟨hA_dec, ha1_d, ha0_d⟩ := affine_decomp_var (6 : Fin 7) (polyMA_pivot7Free hR 6)
  obtain ⟨hB_dec, hb1_d, hb0_d⟩ := affine_decomp_var (6 : Fin 7) (polyMA_const7Free hR 6)
  set a₁ := pderiv 6 A
  set a₀ := aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 6 0) A
  set b₁ := pderiv 6 B
  set b₀ := aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 6 0) B
  change A = X 6 * a₁ + a₀ at hA_dec
  change B = X 6 * b₁ + b₀ at hB_dec
  set W₆ : MvPolynomial (Fin 7) K := a₀ * b₁ - b₀ * a₁
  have hW₆_eq : A * pderiv 6 B - B * pderiv 6 A = W₆ := by
    change A * b₁ - B * a₁ = W₆
    rw [hA_dec, hB_dec]; dsimp only [W₆]; ring
  have hW₆_ne : W₆ ≠ 0 := hW₆_eq ▸ wronskian_ne_zero_of_goodRule hGood 6
  have hW₆_d : W₆.degreeOf 6 = 0 := by
    apply Nat.eq_zero_of_le_zero
    dsimp only [W₆]
    rw [sub_eq_add_neg]
    exact le_trans (degreeOf_add_le _ _ _) (max_le
      (le_trans (degreeOf_mul_le _ _ _) (by rw [ha0_d, hb1_d]))
      (by rw [degreeOf_neg]; exact le_trans (degreeOf_mul_le _ _ _) (by rw [hb0_d, ha1_d])))
  have hlo123 := generic_cube_reg_and_deriv hGood p123 (![0, 1, 2, 3, 5, 6, 7] : Fin 7 → Fin 9)
    (by decide) (fun k => by fin_cases k <;> rfl)
  have hA123 : aeval p123 A ≠ 0 := hlo123.1
  have hy_t : ratPDeriv 7 y ≠ 0 := hlo123.2 6
  have hy_free : ∀ j : Fin 9, j ∉ ({0, 1, 2, 3, 5, 6, 7} : Finset (Fin 9)) → ratPDeriv j y = 0 := by
    intro j hj
    dsimp only [y]
    rw [ratPDeriv_div_eq_zero_iff _ _ _ hA123, ratPDeriv_neg, ratPDeriv_aeval, ratPDeriv_aeval]
    have h0 : ∀ P : MvPolynomial (Fin 7) K,
        ∑ k : Fin 7, aeval p123 (pderiv k P) * ratPDeriv j (p123 k) = 0 := fun P =>
      Finset.sum_eq_zero fun k _ => by
        have hne : (![0, 1, 2, 3, 5, 6, 7] : Fin 7 → Fin 9) k ≠ j := fun h => hj (h ▸ by fin_cases k <;> decide)
        have hk : p123 k = e (X ((![0, 1, 2, 3, 5, 6, 7] : Fin 7 → Fin 9) k)) := by fin_cases k <;> rfl
        rw [hk, ratPDeriv_X, if_neg hne, mul_zero]
    rw [h0, h0]; ring
  -- Evaluate `a₁, a₀, b₁, b₀` at `q124 = (x, a, b, w, c, s, 0)`
  let q124 : Fin 7 → RatField 9 K := ![e (X 0), e (X 1), e (X 2), e (X 4), e (X 5), e (X 6), 0]
  have hq124_ne : ∀ P : MvPolynomial (Fin 7) K, P.degreeOf 6 = 0 → P ≠ 0 → aeval q124 P ≠ 0 := by
    intro P hP6 hPne h0
    have heq : aeval ![e (X 0), e (X 1), e (X 2), e (X 4), e (X 5), e (X 6), e (X 8)] P = 0 := by
      rwa [ratAeval_eq_of_deg0 hP6 (g := q124) (fun j hj => by fin_cases j <;> first | exact absurd (by decide) hj | simp [q124])]
    have hinj : Function.Injective (![0, 1, 2, 4, 5, 6, 8] : Fin 7 → Fin 9) := by decide
    have hcomp : aeval ![e (X 0), e (X 1), e (X 2), e (X 4), e (X 5), e (X 6), e (X 8)] P =
        e (rename (![0, 1, 2, 4, 5, 6, 8] : Fin 7 → Fin 9) P) := by
      rw [rename_eq_aeval_X, ratEmb_aeval]
      apply congrArg (fun v => aeval v _); funext j; fin_cases j <;> simp [e]
    rw [hcomp] at heq
    exact hPne (rename_injective _ hinj (ratEmb_injective 9 (heq.trans (map_zero _).symm)))
  have hW₆_q : aeval q124 W₆ ≠ 0 := hq124_ne W₆ hW₆_d hW₆_ne
  -- Denominator `D_U := y * a₁(q124) + b₁(q124)` is nonzero!
  set D_U : RatField 9 K := y * aeval q124 a₁ + aeval q124 b₁
  have hDU_ne : D_U ≠ 0 := by
    intro h0
    dsimp only [D_U] at h0
    -- Either `a₁(q124) = 0` (then `b₁(q124) = 0`, contradicting `W₆(q124) ≠ 0`), or `y = -b₁/a₁` is free of `t`!
    by_cases ha1 : aeval q124 a₁ = 0
    · rw [ha1, mul_zero, zero_add] at h0
      apply hW₆_q
      simp only [W₆, map_sub, map_mul, ha1, h0, mul_zero, sub_self]
    · have hy_eq : y = -aeval q124 b₁ / aeval q124 a₁ := by
        rw [eq_div_iff ha1]; linear_combination h0
      have hfree_q : ∀ P : MvPolynomial (Fin 7) K, ratPDeriv 7 (aeval q124 P) = 0 := fun P => by
        rw [ratPDeriv_aeval]
        exact Finset.sum_eq_zero fun k _ => by
          fin_cases k <;> simp [q124, e, ratPDeriv_X, ratPDeriv_zero]
      have hyt0 : ratPDeriv 7 y = 0 := by
        rw [hy_eq, ratPDeriv_div_eq_zero_iff _ _ _ ha1, ratPDeriv_neg, hfree_q, hfree_q]; ring
      exact hy_t hyt0
  -- Define `U := -(y * a₀(q124) + b₀(q124)) / D_U`
  let U : RatField 9 K := -(y * aeval q124 a₀ + aeval q124 b₀) / D_U
  let p124 : Fin 7 → RatField 9 K := ![e (X 0), e (X 1), e (X 2), e (X 4), e (X 5), e (X 6), U]
  have hp124_free : ∀ P : MvPolynomial (Fin 7) K, P.degreeOf 6 = 0 → aeval p124 P = aeval q124 P :=
    fun P hP6 => by
      refine ratAeval_eq_of_deg0 hP6 fun j hj => ?_
      fin_cases j <;> first | exact absurd (by decide) hj | simp [p124, q124]
  have hA124_val : aeval p124 A = aeval q124 W₆ / D_U := by
    rw [hA_dec, map_add, map_mul, aeval_X, hp124_free a₁ ha1_d, hp124_free a₀ ha0_d]
    change U * aeval q124 a₁ + aeval q124 a₀ = aeval q124 (a₀ * b₁ - b₀ * a₁) / D_U
    simp only [map_sub, map_mul]
    rw [eq_div_iff hDU_ne]
    have hmul : U * D_U = -(y * aeval q124 a₀ + aeval q124 b₀) := div_mul_cancel₀ _ hDU_ne
    have hDU_def : D_U = y * aeval q124 a₁ + aeval q124 b₁ := rfl
    linear_combination aeval q124 a₁ * hmul + aeval q124 a₀ * hDU_def
  have hA124_ne : aeval p124 A ≠ 0 := by rw [hA124_val]; exact div_ne_zero hW₆_q hDU_ne
  have hsol124 : aeval p124 B + y * aeval p124 A = 0 := by
    rw [hA_dec, hB_dec, map_add, map_mul, map_add, map_mul, aeval_X,
      hp124_free a₁ ha1_d, hp124_free a₀ ha0_d, hp124_free b₁ hb1_d, hp124_free b₀ hb0_d]
    change (U * aeval q124 b₁ + aeval q124 b₀) + y * (U * aeval q124 a₁ + aeval q124 a₀) = 0
    have hmul : U * D_U = -(y * aeval q124 a₀ + aeval q124 b₀) := div_mul_cancel₀ _ hDU_ne
    dsimp only [D_U] at hmul
    linear_combination hmul
  have hU_v : ratPDeriv 8 U = 0 := by
    dsimp only [U, D_U]
    rw [ratPDeriv_div_eq_zero_iff _ _ _ hDU_ne, ratPDeriv_neg, ratPDeriv_add, ratPDeriv_add,
      ratPDeriv_mul, ratPDeriv_mul]
    have hq8 : ∀ P : MvPolynomial (Fin 7) K, ratPDeriv 8 (aeval q124 P) = 0 := fun P => by
      rw [ratPDeriv_aeval]
      exact Finset.sum_eq_zero fun k _ => by fin_cases k <;> simp [q124, e, ratPDeriv_X, ratPDeriv_zero]
    rw [hy_free 8 (by decide), hq8, hq8, hq8, hq8]; ring
  -- `ratPDeriv 7 U ≠ 0` (`∂U/∂t ≠ 0`), so `p124` is dominant onto `K⁷`!
  have hU_t : ratPDeriv 7 U ≠ 0 := by
    have hder := congrArg (ratPDeriv 7) hsol124
    rw [ratPDeriv_zero, ratPDeriv_add, ratPDeriv_mul, ratPDeriv_aeval, ratPDeriv_aeval] at hder
    have hsum : ∀ P : MvPolynomial (Fin 7) K,
        ∑ k : Fin 7, aeval p124 (pderiv k P) * ratPDeriv 7 (p124 k) =
          aeval p124 (pderiv 6 P) * ratPDeriv 7 U := fun P => by
      rw [Finset.sum_eq_single 6]
      · rfl
      · intro k _ hk6
        dsimp only [p124]; generalize U = U'
        fin_cases k <;> first | exact absurd rfl hk6 | simp [e, ratPDeriv_X]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, hsum] at hder
    intro hUt0
    rw [hUt0, mul_zero, mul_zero, zero_add] at hder
    exact mul_ne_zero hA124_ne hy_t (by linear_combination hder)
  have hp124_inj : Function.Injective (aeval p124 : MvPolynomial (Fin 7) K →ₐ[K] RatField 9 K) := by
    refine aeval_injective_of_jacDet_ne_zero p124 ![0, 1, 2, 4, 5, 6, 7] ?_
    have htri : Matrix.IsLowerTriangular
        (Matrix.of fun k j : Fin 7 =>
          ratPDeriv ((![0, 1, 2, 4, 5, 6, 7] : Fin 7 → Fin 9) j) (p124 k)) := by
      dsimp only [p124]; generalize U = U'
      intro k j hkj; simp only [Matrix.of_apply]
      fin_cases k <;> fin_cases j <;>
        first | exact absurd hkj (by decide) | simp [e, ratPDeriv_X]
    rw [Matrix.det_of_isLowerTriangular _ htri, Fin.prod_univ_seven]
    simp only [Matrix.of_apply, p124, e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ratPDeriv_X, ↓reduceIte, one_mul]
    exact hU_t
  -- Differentiate `hsol124` w.r.t. `w` (= var 4): `ratPDeriv 4 U ≠ 0`!
  have hU_w : ratPDeriv 4 U ≠ 0 := by
    have hder := congrArg (ratPDeriv 4) hsol124
    rw [ratPDeriv_zero, ratPDeriv_add, ratPDeriv_mul, hy_free 4 (by decide), mul_zero, add_zero,
      ratPDeriv_aeval, ratPDeriv_aeval] at hder
    have hsum : ∀ P : MvPolynomial (Fin 7) K,
        ∑ k : Fin 7, aeval p124 (pderiv k P) * ratPDeriv 4 (p124 k) =
          aeval p124 (pderiv 3 P) + aeval p124 (pderiv 6 P) * ratPDeriv 4 U := fun P => by
      dsimp only [p124]; generalize U = U'
      rw [Fin.sum_univ_seven]
      simp [e, ratPDeriv_X]
    rw [hsum, hsum] at hder
    intro hUw0
    rw [hUw0, mul_zero, mul_zero, add_zero, add_zero] at hder
    have hW3 : aeval p124 (A * pderiv 3 B - B * pderiv 3 A) = 0 := by
      rw [map_sub, map_mul, map_mul]
      linear_combination aeval p124 A * hder - aeval p124 (pderiv 3 A) * hsol124
    exact wronskian_ne_zero_of_goodRule hGood 3 (hp124_inj (hW3.trans (map_zero _).symm))
  -- Abstract `U` into an opaque parameter so the kernel never unfolds `U` in Cases 1 & 2!
  suffices hmain : ∀ U' : RatField 9 K,
      let p124' : Fin 7 → RatField 9 K := ![e (X 0), e (X 1), e (X 2), e (X 4), e (X 5), e (X 6), U']
      let η' : Fin 7 → RatField 9 K := ![e (X 0), e (X 2), e (X 3), e (X 4), e (X 7), U', e (X 8)]
      aeval p124' A ≠ 0 → aeval p124' B + y * aeval p124' A = 0 →
      ratPDeriv 4 U' ≠ 0 → ratPDeriv 8 U' = 0 →
      aeval η' A ≠ 0 ∧ ratPDeriv 8 (-aeval η' B / aeval η' A) ≠ 0 by
    exact ⟨U, hA124_ne, hsol124, hU_w, hU_v, hmain U hA124_ne hsol124 hU_w hU_v⟩
  intro U' p124' η' hA124' hsol124' hU'_w hU'_v
  by_cases hpriv : ratPDeriv 1 U' ≠ 0 ∨ ratPDeriv 5 U' ≠ 0 ∨ ratPDeriv 6 U' ≠ 0
  · -- Case 1: `η'` is dominant onto `K⁷`!
    have hη_inj : Function.Injective (aeval η' : MvPolynomial (Fin 7) K →ₐ[K] RatField 9 K) := by
      rcases hpriv with h1 | h5 | h6
      · exact lemma121_eta_inj U' hU'_v 1 (by decide) (by decide) (by decide) (by decide) (by decide) h1
      · exact lemma121_eta_inj U' hU'_v 5 (by decide) (by decide) (by decide) (by decide) (by decide) h5
      · exact lemma121_eta_inj U' hU'_v 6 (by decide) (by decide) (by decide) (by decide) (by decide) h6
    have hAη : aeval η' A ≠ 0 :=
      fun h => pivot7Free_ne_zero hGood.1 h7 (hη_inj (h.trans (map_zero _).symm))
    refine ⟨hAη, ?_⟩
    rw [ne_eq, ratPDeriv_div_eq_zero_iff _ _ _ hAη, ratPDeriv_neg, ratPDeriv_aeval, ratPDeriv_aeval]
    have hsum : ∀ P : MvPolynomial (Fin 7) K,
        ∑ k : Fin 7, aeval η' (pderiv k P) * ratPDeriv 8 (η' k) = aeval η' (pderiv 6 P) := fun P => by
      dsimp only [η']
      rw [Finset.sum_eq_single 6]
      · simp [e, ratPDeriv_X]
      · intro k _ hk6
        fin_cases k <;> first | exact absurd rfl hk6 | simp [e, ratPDeriv_X, hU'_v]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, hsum]
    intro h0
    have hW : aeval η' (A * pderiv 6 B - B * pderiv 6 A) = 0 := by
      rw [map_sub, map_mul, map_mul]; linear_combination -h0
    exact wronskian_ne_zero_of_goodRule hGood 6 (hη_inj (hW.trans (map_zero _).symm))
  · -- Case 2: `U'` is free of `a, c, s, v` (= vars 1, 5, 6, 8)
    push Not at hpriv
    obtain ⟨hU1, hU5, hU6⟩ := hpriv
    exact lemma121_case2 hGood U' hA123 (hlo123.2 6) hW₆_q hA124' hsol124' hU'_w hU1 hU5 hU6 hU'_v

/-- **Theorem 106.1 + Theorem 105.2 (`o2-rds-astra.md` §12.2)**:
For a nonconstant-exit D2 `GoodRule R`, `f|_{M₁} ≠ ψ(X₄)` (in `RatField 5 K`). -/
theorem not_fM1_eq_psi_of_d2_moving [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hGood : GoodRule R)
    {S₀ c₀ : MvPolynomial (Fin 3) K} {c₀₂ ς_rem : MvPolynomial (Fin 2) K}
    (hfac : levelPoly R = rename embLeft S₀ * rename embMid (c₀₂ * ς_rem) * rename embRight c₀)
    (hS₀ : Irreducible S₀) (hS₀_d2 : S₀.degreeOf 2 = 0)
    (hc₀ : Irreducible c₀) (hc₂ : Irreducible c₀₂)
    (hc_eq : c₀ = rename midToRight c₀₂)
    (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc1 : c₀₂.degreeOf 1 = 1) (hrem_ne : ς_rem ≠ 0)
    (hfM1 : aeval (ptM1 K) (const7Free R) + psiVal c₀₂ (ratEmb 5 K (X 4)) * aeval (ptM1 K) (pivot7Free R) = 0) :
    False := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hdat := d2_moving_generic_levelDatum hGood.1 hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne
  obtain ⟨ha_ne, hsol, _, _, _, _, _, _, _, _⟩ := hdat
  set A := pivot7Free R
  set B := const7Free R
  have h7 : (7 : Fin 8) ∈ R.vars := hGood.2.2.1 ▸ Finset.mem_univ 7
  obtain ⟨hγ_ne, hγ1, hδ1, _, _⟩ := c02_wronskian_ne_zero hc₂ hdc0 hdc1
  set γ₂ := pderiv (1 : Fin 2) c₀₂
  set δ₂ := aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂
  -- Helper: prove `P₄₅` on the generic point `ptH45 = (X 0, X 1, X 2, X 3, X 4, X 4, X 5)` in `RatField 6 K`,
  -- then lift to any `u : Fin 7 → RatField m K` with `u 4 = u 5`, and apply `not_P45_of_d2_moving`!
  let ptH45 : Fin 7 → RatField 6 K :=
    ![ratEmb 6 K (X 0), ratEmb 6 K (X 1), ratEmb 6 K (X 2), ratEmb 6 K (X 3),
      ratEmb 6 K (X 4), ratEmb 6 K (X 4), ratEmb 6 K (X 5)]
  have hA_H45 : aeval ptH45 A ≠ 0 :=
    aeval_pivot_ne_zero_of_contains_level ha_ne ptH45
      ![X 0, X 1, X 2, X 3, X 4, X 4, X 5] (fun k => by fin_cases k <;> rfl)
      ![X 0, X 1, X 1, X 1, X 2, X 2]
      (fun k => by fin_cases k <;> simp)
  let fH45 : RatField 6 K := -aeval ptH45 B / aeval ptH45 A
  have hP45_gen : aeval ptH45 B + psiVal c₀₂ (ratEmb 6 K (X 4)) * aeval ptH45 A = 0 := by
    by_cases hdep : ratPDeriv 0 fH45 ≠ 0 ∨ ratPDeriv 2 fH45 ≠ 0 ∨ ratPDeriv 3 fH45 ≠ 0 ∨ ratPDeriv 5 fH45 ≠ 0
    · -- Nontrivial case: use Lemma 12.1 and family `𝔊'` in `RatField 9 K`!
      obtain ⟨U, hA124, hsol124, hU_w, hU_v, hA234, hf6_234⟩ := lemma121_equal_output_incidence hGood
      let e := ratEmb 9 K
      let z : Fin 11 → RatField 9 K :=
        ![e (X 0), e (X 1), e (X 2), e (X 3), e (X 4),
          e (X 5), e (X 6), e (X 6), e (X 7), U, e (X 8)]
      have hlo0 := generic_cube_reg_and_deriv hGood (z ∘ lowerFaceMap 0) (![0, 1, 2, 3, 5, 6, 7] : Fin 7 → Fin 9)
        (by decide) (fun k => by fin_cases k <;> rfl)
      have hlo2_A : aeval (z ∘ lowerFaceMap 2) A ≠ 0 :=
        aeval_pivot_ne_zero_of_contains_level ha_ne (z ∘ lowerFaceMap 2)
          ![X 0, X 1, X 3, X 4, X 6, X 6, X 8] (fun k => by fin_cases k <;> rfl)
          ![X 0, X 1, X 1, X 1, X 1, X 2, X 2, X 2, X 2]
          (fun k => by fin_cases k <;> simp)
      have hz0 : z ∘ lowerFaceMap 0 = ![e (X 0), e (X 1), e (X 2), e (X 3), e (X 5), e (X 6), e (X 7)] := by
        funext j; fin_cases j <;> rfl
      have hz1 : z ∘ lowerFaceMap 1 = ![e (X 0), e (X 1), e (X 2), e (X 4), e (X 5), e (X 6), U] := by
        funext j; fin_cases j <;> rfl
      have hz3 : z ∘ lowerFaceMap 3 = ![e (X 0), e (X 2), e (X 3), e (X 4), e (X 7), U, e (X 8)] := by
        funext j; fin_cases j <;> rfl
      have hA_all : ∀ ℓ : Fin 4, aeval (z ∘ lowerFaceMap ℓ) A ≠ 0 := fun ℓ => by
        fin_cases ℓ
        · exact hlo0.1
        · change aeval (z ∘ lowerFaceMap 1) A ≠ 0; rw [hz1]; exact hA124
        · exact hlo2_A
        · change aeval (z ∘ lowerFaceMap 3) A ≠ 0; rw [hz3]; exact hA234
      let y : Fin 4 → RatField 9 K := fun ℓ => -aeval (z ∘ lowerFaceMap ℓ) B / aeval (z ∘ lowerFaceMap ℓ) A
      have hy01 : y 1 = y 0 := by
        dsimp only [y]; rw [div_eq_iff (hA_all 1)]
        rw [hz1, hz0]
        change -aeval (![e (X 0), e (X 1), e (X 2), e (X 4), e (X 5), e (X 6), U] : Fin 7 → RatField 9 K) B =
          (-aeval (![e (X 0), e (X 1), e (X 2), e (X 3), e (X 5), e (X 6), e (X 7)] : Fin 7 → RatField 9 K) B /
            aeval (![e (X 0), e (X 1), e (X 2), e (X 3), e (X 5), e (X 6), e (X 7)] : Fin 7 → RatField 9 K) A) *
            aeval (![e (X 0), e (X 1), e (X 2), e (X 4), e (X 5), e (X 6), U] : Fin 7 → RatField 9 K) A
        linear_combination -hsol124
      -- Show `y 2` (= `fH45` at `(x, x₁, x₃, x₄, s, x₃₄)`) depends on one of `x, x₃, x₄, x₃₄` (= vars `0, 3, 4, 8`)!
      have hy2_dep : ∃ p : Fin 9, p ∈ ({0, 3, 4, 8} : Finset (Fin 9)) ∧ ratPDeriv p (y 2) ≠ 0 := by
        -- Identify `y 2` with the image of `fH45` under `![0, 1, 3, 4, 6, 8] : Fin 6 → Fin 9`!
        let emb69 : Fin 6 → Fin 9 := ![0, 1, 3, 4, 6, 8]
        have hemb69_inj : Function.Injective emb69 := by decide
        have hlift_inj : Function.Injective (aeval (fun j : Fin 6 => e (X (emb69 j))) :
            MvPolynomial (Fin 6) K →ₐ[K] RatField 9 K) := by
          intro P Q hPQ
          have hren : ∀ P : MvPolynomial (Fin 6) K, aeval (fun j : Fin 6 => e (X (emb69 j))) P =
              e (rename emb69 P) := fun P => by
            rw [rename_eq_aeval_X, ratEmb_aeval]; rfl
          rw [hren, hren] at hPQ
          exact rename_injective _ hemb69_inj (ratEmb_injective 9 hPQ)
        have htrans : ∀ (k : Fin 6), ratPDeriv k fH45 ≠ 0 → ratPDeriv (emb69 k) (y 2) ≠ 0 := by
          intro k hk
          dsimp only [fH45] at hk
          rw [ne_eq, ratPDeriv_div_eq_zero_iff _ _ _ hA_H45, ratPDeriv_neg, ratPDeriv_aeval, ratPDeriv_aeval] at hk
          dsimp only [y]
          rw [ne_eq, ratPDeriv_div_eq_zero_iff _ _ _ (hA_all 2), ratPDeriv_neg, ratPDeriv_aeval, ratPDeriv_aeval]
          intro h0
          apply hk
          let φ69 := fracLiftOfInj (fun j : Fin 6 => e (X (emb69 j))) hlift_inj
          have hφ_pt : ∀ P : MvPolynomial (Fin 7) K, φ69 (aeval ptH45 P) = aeval (z ∘ lowerFaceMap 2) P := fun P => by
            have hh : φ69.comp (aeval ptH45).toRingHom =
                (aeval (z ∘ lowerFaceMap 2) : MvPolynomial (Fin 7) K →ₐ[K] RatField 9 K).toRingHom := by
              dsimp only [φ69]
              apply MvPolynomial.ringHom_ext
              · intro c
                simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
                rw [← ratEmb_C 6, fracLiftOfInj_algebraMap, aeval_C]
              · intro j
                simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
                fin_cases j <;> dsimp only [ptH45, Function.comp_apply, z, lowerFaceMap] <;>
                  simp only [Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                    fracLiftOfInj_algebraMap, aeval_X, emb69, e]
            exact RingHom.congr_fun hh P
          let pIdx : Fin 7 → Fin 6 := ![0, 1, 2, 3, 4, 4, 5]
          have hpt_idx : ∀ j : Fin 7, ptH45 j = ratEmb 6 K (X (pIdx j)) := fun j => by fin_cases j <;> rfl
          have hz2_idx : ∀ j : Fin 7, (z ∘ lowerFaceMap 2) j = e (X (emb69 (pIdx j))) := fun j => by
            fin_cases j <;> rfl
          have hφ_der : ∀ P : MvPolynomial (Fin 7) K,
              φ69 (∑ j : Fin 7, aeval ptH45 (pderiv j P) * ratPDeriv k (ptH45 j)) =
                ∑ j : Fin 7, aeval (z ∘ lowerFaceMap 2) (pderiv j P) * ratPDeriv (emb69 k) ((z ∘ lowerFaceMap 2) j) := fun P => by
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_mul, hφ_pt, hpt_idx j, hz2_idx j, ratPDeriv_X, ratPDeriv_X]
            by_cases hjk : pIdx j = k
            · simp [hjk]
            · simp [hjk, hemb69_inj.ne hjk]
          apply φ69.injective
          rw [map_zero, map_sub, map_mul, map_mul, map_neg, map_neg, hφ_pt, hφ_pt, hφ_der, hφ_der]
          exact h0
        rcases hdep with h0 | h2 | h3 | h5
        · exact ⟨0, by decide, htrans 0 h0⟩
        · exact ⟨3, by decide, htrans 2 h2⟩
        · exact ⟨4, by decide, htrans 3 h3⟩
        · exact ⟨8, by decide, htrans 5 h5⟩
      obtain ⟨p, hp_mem, hp_y2⟩ := hy2_dep
      have hp_ne1 : p ≠ 1 := fun h => by subst h; simp at hp_mem
      have hp_ne5 : p ≠ 5 := fun h => by subst h; simp at hp_mem
      have hp_ne6 : p ≠ 6 := fun h => by subst h; simp at hp_mem
      have hp_ne7 : p ≠ 7 := fun h => by subst h; simp at hp_mem
      have hy2_free7 : ratPDeriv 7 (y 2) = 0 := by
        dsimp only [y]
        rw [ratPDeriv_div_eq_zero_iff _ _ _ (hA_all 2), ratPDeriv_neg, ratPDeriv_aeval, ratPDeriv_aeval]
        have h0 : ∀ P : MvPolynomial (Fin 7) K,
            ∑ k : Fin 7, aeval (z ∘ lowerFaceMap 2) (pderiv k P) * ratPDeriv 7 ((z ∘ lowerFaceMap 2) k) = 0 := fun P =>
          Finset.sum_eq_zero fun k _ => by fin_cases k <;> simp [z, lowerFaceMap, e, ratPDeriv_X]
        rw [h0, h0]; ring
      -- `up-1` (`upVec z y 0`) = `(x₁, x₁₂, s, s, y₀, y₀, y₂) ∈ M₁` is dominant onto `M₁`!
      let uM1 : Fin 5 → RatField 9 K := ![e (X 1), e (X 6), e (X 5), y 2, y 0]
      have huM1_inj : Function.Injective (aeval uM1 : MvPolynomial (Fin 5) K →ₐ[K] RatField 9 K) := by
        refine aeval_injective_of_jacDet_ne_zero uM1 ![1, 6, 5, p, 7] ?_
        have htri : Matrix.IsLowerTriangular
            (Matrix.of fun k j : Fin 5 => ratPDeriv ((![1, 6, 5, p, 7] : Fin 5 → Fin 9) j) (uM1 k)) := by
          dsimp only [uM1]; generalize y = y' at hy2_free7 ⊢
          intro k j hkj; simp only [Matrix.of_apply]
          fin_cases k <;> fin_cases j <;>
            first | exact absurd hkj (by decide) | simp [e, ratPDeriv_X, hy2_free7, hp_ne1, hp_ne5, hp_ne6, hp_ne7,
              hp_ne1.symm, hp_ne5.symm, hp_ne6.symm, hp_ne7.symm]
        rw [Matrix.det_of_isLowerTriangular _ htri, Fin.prod_univ_five]
        simp only [Matrix.of_apply, uM1, e, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, ratPDeriv_X, ↓reduceIte, one_mul]
        exact mul_ne_zero hp_y2 (hlo0.2 6)
      let φM1 := fracLiftOfInj uM1 huM1_inj
      have hφM1_pt : ∀ P : MvPolynomial (Fin 7) K, φM1 (aeval (ptM1 K) P) = aeval (upVec z y 0) P := fun P => by
        have hh : φM1.comp (aeval (ptM1 K)).toRingHom =
            (aeval (upVec z y 0) : MvPolynomial (Fin 7) K →ₐ[K] RatField 9 K).toRingHom := by
          dsimp only [φM1]
          apply MvPolynomial.ringHom_ext
          · intro c; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
            exact fracLiftOfInj_algebraMap_K _ _ c
          · intro k; fin_cases k <;> simp [ptM1, fracLiftOfInj_algebraMap, uM1, upVec, z, hy01]
        exact RingHom.congr_fun hh P
      have hA_M1 : aeval (ptM1 K) A ≠ 0 :=
        aeval_pivot_ne_zero_of_contains_level ha_ne (ptM1 K)
          ![X 0, X 2, X 1, X 1, X 4, X 4, X 3] (fun k => by fin_cases k <;> rfl)
          ![X 0, X 1, X 1, X 2, X 2]
          (fun k => by fin_cases k <;> simp)
      have hA_up1 : aeval (upVec z y 0) A ≠ 0 := by
        rw [← hφM1_pt]; exact fun h => hA_M1 (φM1.injective (h.trans (map_zero _).symm))
      have hsol_up1 : aeval (upVec z y 0) B + psiVal c₀₂ (y 0) * aeval (upVec z y 0) A = 0 := by
        have h1 := congrArg φM1 hfM1
        rw [map_zero, map_add, map_mul, hφM1_pt, hφM1_pt] at h1
        have hpsi : φM1 (psiVal c₀₂ (ratEmb 5 K (X 4))) = psiVal c₀₂ (y 0) := by
          simp only [psiVal, evalUni, map_div₀, map_neg]
          have hmap : ∀ Q : MvPolynomial (Fin 2) K,
              φM1 (aeval (![ratEmb 5 K (X 4), 0] : Fin 2 → RatField 5 K) Q) =
                aeval (![y 0, 0] : Fin 2 → RatField 9 K) Q := fun Q => by
            have hh : φM1.comp (aeval (![ratEmb 5 K (X 4), 0] : Fin 2 → RatField 5 K) : MvPolynomial (Fin 2) K →ₐ[K] RatField 5 K).toRingHom =
                (aeval (![y 0, 0] : Fin 2 → RatField 9 K) : MvPolynomial (Fin 2) K →ₐ[K] RatField 9 K).toRingHom := by
              dsimp only [φM1]
              apply MvPolynomial.ringHom_ext
              · intro c; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
                exact fracLiftOfInj_algebraMap_K _ _ c
              · intro j; fin_cases j <;> simp [fracLiftOfInj_algebraMap, uM1]
            exact RingHom.congr_fun hh Q
          rw [hmap, hmap]
        rwa [hpsi] at h1
      -- `up-2` (`upVec z y 1`) = `(x₂, x₁₂, x₂₃, U, y₀, y₀, y₃) ∈ H₄₅` is dominant onto `H₄₅`!
      have hy0_free4 : ratPDeriv 4 (y 0) = 0 := by
        dsimp only [y]
        rw [ratPDeriv_div_eq_zero_iff _ _ _ (hA_all 0), ratPDeriv_neg, ratPDeriv_aeval, ratPDeriv_aeval]
        have h0 : ∀ P : MvPolynomial (Fin 7) K,
            ∑ k : Fin 7, aeval (z ∘ lowerFaceMap 0) (pderiv k P) * ratPDeriv 4 ((z ∘ lowerFaceMap 0) k) = 0 := fun P =>
          Finset.sum_eq_zero fun k _ => by fin_cases k <;> simp [z, lowerFaceMap, e, ratPDeriv_X]
        rw [h0, h0]; ring
      have hy0_free8 : ratPDeriv 8 (y 0) = 0 := by
        dsimp only [y]
        rw [ratPDeriv_div_eq_zero_iff _ _ _ (hA_all 0), ratPDeriv_neg, ratPDeriv_aeval, ratPDeriv_aeval]
        have h0 : ∀ P : MvPolynomial (Fin 7) K,
            ∑ k : Fin 7, aeval (z ∘ lowerFaceMap 0) (pderiv k P) * ratPDeriv 8 ((z ∘ lowerFaceMap 0) k) = 0 := fun P =>
          Finset.sum_eq_zero fun k _ => by fin_cases k <;> simp [z, lowerFaceMap, e, ratPDeriv_X]
        rw [h0, h0]; ring
      -- 6 coords `(x₂, x₁₂, x₂₃, y₀, U, y₃)` w.r.t. `(x₂, x₁₂, x₂₃, x₃, x₄, x₃₄)` = `![2, 5, 7, 3, 4, 8]`!
      -- Notice ordering `(y₀, U, y₃)` w.r.t. `(x₃, x₄, x₃₄)` is LOWER TRIANGULAR!
      -- `y₀` is free of `x₄, x₃₄`; `U` is free of `x₃₄`; diagonal is `(∂y₀/∂x₃, ∂U/∂x₄, ∂y₃/∂x₃₄)`!
      let uH45 : Fin 6 → RatField 9 K := ![e (X 2), e (X 5), e (X 7), U, y 0, y 3]
      have huH45_inj : Function.Injective (aeval uH45 : MvPolynomial (Fin 6) K →ₐ[K] RatField 9 K) := by
        -- Use permutation `![2, 5, 7, 4, 3, 8]` — wait: swap rows 3 and 4 so it's lower triangular!
        -- Actually let's define `uH45_ord = ![e (X 2), e (X 5), e (X 7), y 0, U, y 3]` and transfer via `rename`!
        let uOrd : Fin 6 → RatField 9 K := ![e (X 2), e (X 5), e (X 7), y 0, U, y 3]
        have huOrd_inj : Function.Injective (aeval uOrd : MvPolynomial (Fin 6) K →ₐ[K] RatField 9 K) := by
          refine aeval_injective_of_jacDet_ne_zero uOrd ![2, 5, 7, 3, 4, 8] ?_
          have htri : Matrix.IsLowerTriangular
              (Matrix.of fun k j : Fin 6 =>
                ratPDeriv ((![2, 5, 7, 3, 4, 8] : Fin 6 → Fin 9) j) (uOrd k)) := by
            dsimp only [uOrd]; generalize y = y' at hy0_free4 hy0_free8 ⊢; generalize U = U' at hU_v ⊢
            intro k j hkj; simp only [Matrix.of_apply]
            fin_cases k <;> fin_cases j <;>
              first | exact absurd hkj (by decide) | simp [e, ratPDeriv_X, hy0_free4, hy0_free8, hU_v]
          rw [Matrix.det_of_isLowerTriangular _ htri, Fin.prod_univ_six]
          simp only [Matrix.of_apply, uOrd, e, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, ratPDeriv_X, ↓reduceIte, one_mul]
          have hy3_8 : ratPDeriv 8 (y 3) ≠ 0 := by dsimp only [y]; rw [hz3]; exact hf6_234
          exact mul_ne_zero (mul_ne_zero (hlo0.2 3) hU_w) hy3_8
        let sw : Fin 6 ≃ Fin 6 := Equiv.swap 3 4
        have hcomp : ∀ P : MvPolynomial (Fin 6) K, aeval uH45 P = aeval uOrd (rename sw P) := fun P => by
          rw [aeval_rename]; apply congrArg (fun v => aeval v _); funext j; fin_cases j <;> rfl
        intro P Q hPQ; rw [hcomp, hcomp] at hPQ
        exact rename_injective sw sw.injective (huOrd_inj hPQ)
      -- Cross identity between `up-1` and `up-2`!
      have hcr := cross_identity_field hGood.1 h7 hGood.2.2.2 z hA_all 0 1
      have hsol_up2 : aeval (upVec z y 1) B + psiVal c₀₂ (y 0) * aeval (upVec z y 1) A = 0 := by
        have hmul : aeval (upVec z y 0) A * (aeval (upVec z y 1) B + psiVal c₀₂ (y 0) * aeval (upVec z y 1) A) = 0 := by
          linear_combination hcr + aeval (upVec z y 1) A * hsol_up1
        exact (mul_eq_zero.mp hmul).resolve_left hA_up1
      let φH45 := fracLiftOfInj uH45 huH45_inj
      have hφH45_pt : ∀ P : MvPolynomial (Fin 7) K, φH45 (aeval ptH45 P) = aeval (upVec z y 1) P := fun P => by
        have hh : φH45.comp (aeval ptH45).toRingHom =
            (aeval (upVec z y 1) : MvPolynomial (Fin 7) K →ₐ[K] RatField 9 K).toRingHom := by
          dsimp only [φH45]
          apply MvPolynomial.ringHom_ext
          · intro c; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
            exact fracLiftOfInj_algebraMap_K _ _ c
          · intro k; fin_cases k <;> simp [ptH45, fracLiftOfInj_algebraMap, uH45, upVec, z, hy01]
        exact RingHom.congr_fun hh P
      apply φH45.injective
      rw [map_zero, map_add, map_mul, hφH45_pt, hφH45_pt]
      have hpsi : φH45 (psiVal c₀₂ (ratEmb 6 K (X 4))) = psiVal c₀₂ (y 0) := by
        simp only [psiVal, evalUni, map_div₀, map_neg]
        have hmap : ∀ Q : MvPolynomial (Fin 2) K,
            φH45 (aeval (![ratEmb 6 K (X 4), 0] : Fin 2 → RatField 6 K) Q) =
              aeval (![y 0, 0] : Fin 2 → RatField 9 K) Q := fun Q => by
          have hh : φH45.comp (aeval (![ratEmb 6 K (X 4), 0] : Fin 2 → RatField 6 K) : MvPolynomial (Fin 2) K →ₐ[K] RatField 6 K).toRingHom =
              (aeval (![y 0, 0] : Fin 2 → RatField 9 K) : MvPolynomial (Fin 2) K →ₐ[K] RatField 9 K).toRingHom := by
            dsimp only [φH45]
            apply MvPolynomial.ringHom_ext
            · intro c; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
              exact fracLiftOfInj_algebraMap_K _ _ c
            · intro j; fin_cases j <;> simp [fracLiftOfInj_algebraMap, uH45]
          exact RingHom.congr_fun hh Q
        rw [hmap, hmap]
      rwa [hpsi]
    · -- Trivial case: `fH45` depends only on `X 1, X 4` (`ratPDeriv k fH45 = 0` for `k ∈ {0, 2, 3, 5}`)
      push_neg at hdep
      obtain ⟨h0, h2, h3, h5⟩ := hdep
      -- Restrict `fH45` to `Λ` (`X 2, X 3 ↦ X 1`, `X 5 ↦ X 4`) using `exists_free_of_ratPDeriv_eq_zero`!
      have hstep : ∀ (j : Fin 6) (f : RatField 6 K), ratPDeriv j f = 0 →
          ∀ (p q : MvPolynomial (Fin 6) K), q ≠ 0 → f = ratEmb 6 K p / ratEmb 6 K q →
          ∀ (t : MvPolynomial (Fin 6) K),
            let ev := aeval (update (X : Fin 6 → MvPolynomial (Fin 6) K) j t)
            ev q ≠ 0 → f = ratEmb 6 K (ev p) / ratEmb 6 K (ev q) := by
        intro j f hf p q hq heq t ev hevq
        obtain ⟨p', q', hq', hp'j, hq'j, heq'⟩ := exists_free_of_ratPDeriv_eq_zero j hf
        have hcross : p * q' = q * p' := by
          apply ratEmb_injective 6; rw [map_mul, map_mul]
          have h1 : ratEmb 6 K p / ratEmb 6 K q = ratEmb 6 K p' / ratEmb 6 K q' := heq.symm.trans heq'
          rw [div_eq_div_iff (fun h => hq (ratEmb_injective 6 (by simpa using h)))
            (fun h => hq' (ratEmb_injective 6 (by simpa using h)))] at h1
          linear_combination h1
        have hcc := congrArg ev hcross
        simp only [map_mul] at hcc
        have hp'f : ev p' = p' := by
          dsimp only [ev]; conv_rhs => rw [← aeval_X_self p']
          exact aeval_eq_of_degreeOf_eq_zero hp'j (fun k hk => by simp [hk])
        have hq'f : ev q' = q' := by
          dsimp only [ev]; conv_rhs => rw [← aeval_X_self q']
          exact aeval_eq_of_degreeOf_eq_zero hq'j (fun k hk => by simp [hk])
        rw [hp'f, hq'f] at hcc
        rw [heq', div_eq_div_iff (fun h => hq' (ratEmb_injective 6 (by simpa using h)))
          (fun h => hevq (ratEmb_injective 6 (by simpa using h)))]
        rw [← map_mul, ← map_mul]
        exact congrArg (ratEmb 6 K) (by linear_combination -hcc)
      let pH45 : Fin 7 → MvPolynomial (Fin 6) K := ![X 0, X 1, X 2, X 3, X 4, X 4, X 5]
      have hpH45_emb : ∀ P : MvPolynomial (Fin 7) K, ratEmb 6 K (aeval pH45 P) = aeval ptH45 P := fun P => by
        rw [ratEmb_aeval]; apply congrArg (fun v => aeval v _); funext j; fin_cases j <;> rfl
      have hA_p0 : aeval pH45 A ≠ 0 := fun hz => hA_H45 (by rw [← hpH45_emb, hz, map_zero])
      have hfH45_eq : fH45 = ratEmb 6 K (-aeval pH45 B) / ratEmb 6 K (aeval pH45 A) := by
        dsimp only [fH45]; rw [map_neg, hpH45_emb, hpH45_emb]
      -- Step 1: set `X 2 ↦ X 1`
      let ev2 : MvPolynomial (Fin 6) K →ₐ[K] MvPolynomial (Fin 6) K :=
        aeval (update (X : Fin 6 → MvPolynomial (Fin 6) K) 2 (X 1))
      let pH45_2 : Fin 7 → MvPolynomial (Fin 6) K := ![X 0, X 1, X 1, X 3, X 4, X 4, X 5]
      have hev2_p : ∀ P : MvPolynomial (Fin 7) K, ev2 (aeval pH45 P) = aeval pH45_2 P := fun P => by
        dsimp only [ev2]; rw [aeval_comp_aeval]; apply congrArg (fun v => aeval v _); funext k; fin_cases k <;> simp [pH45, pH45_2]
      have hA2 : ev2 (aeval pH45 A) ≠ 0 := by
        rw [hev2_p]; intro hz
        have h1 := aeval_pivot_ne_zero_of_contains_level ha_ne
          (fun k => ratEmb 6 K (pH45_2 k)) pH45_2 (fun _ => rfl)
          ![X 0, X 1, X 1, X 1, X 2, X 2] (fun k => by fin_cases k <;> simp [pH45_2])
        exact h1 (by rw [← ratEmb_aeval, hz, map_zero])
      have hf2 := hstep 2 fH45 h2 _ _ hA_p0 hfH45_eq (X 1) hA2
      -- Step 2: set `X 3 ↦ X 1`
      let ev3 : MvPolynomial (Fin 6) K →ₐ[K] MvPolynomial (Fin 6) K :=
        aeval (update (X : Fin 6 → MvPolynomial (Fin 6) K) 3 (X 1))
      let pH45_3 : Fin 7 → MvPolynomial (Fin 6) K := ![X 0, X 1, X 1, X 1, X 4, X 4, X 5]
      have hev3_p : ∀ P : MvPolynomial (Fin 7) K, ev3 (ev2 (aeval pH45 P)) = aeval pH45_3 P := fun P => by
        rw [hev2_p]; dsimp only [ev3]; rw [aeval_comp_aeval]; apply congrArg (fun v => aeval v _); funext k; fin_cases k <;> simp [pH45_2, pH45_3]
      have hA3 : ev3 (ev2 (aeval pH45 A)) ≠ 0 := by
        rw [hev3_p]; intro hz
        have h1 := aeval_pivot_ne_zero_of_contains_level ha_ne
          (fun k => ratEmb 6 K (pH45_3 k)) pH45_3 (fun _ => rfl)
          ![X 0, X 1, X 1, X 1, X 2, X 2] (fun k => by fin_cases k <;> simp [pH45_3])
        exact h1 (by rw [← ratEmb_aeval, hz, map_zero])
      have hf3 := hstep 3 fH45 h3 _ _ hA2 hf2 (X 1) hA3
      -- Step 3: set `X 5 ↦ X 4`
      let ev5 : MvPolynomial (Fin 6) K →ₐ[K] MvPolynomial (Fin 6) K :=
        aeval (update (X : Fin 6 → MvPolynomial (Fin 6) K) 5 (X 4))
      let pH45_5 : Fin 7 → MvPolynomial (Fin 6) K := ![X 0, X 1, X 1, X 1, X 4, X 4, X 4]
      have hev5_p : ∀ P : MvPolynomial (Fin 7) K, ev5 (ev3 (ev2 (aeval pH45 P))) = aeval pH45_5 P := fun P => by
        rw [hev3_p]; dsimp only [ev5]; rw [aeval_comp_aeval]; apply congrArg (fun v => aeval v _); funext k; fin_cases k <;> simp [pH45_3, pH45_5]
      have hA5 : ev5 (ev3 (ev2 (aeval pH45 A))) ≠ 0 := by
        rw [hev5_p]; intro hz
        have h1 := aeval_pivot_ne_zero_of_contains_level ha_ne
          (fun k => ratEmb 6 K (pH45_5 k)) pH45_5 (fun _ => rfl)
          ![X 0, X 1, X 1, X 1, X 2, X 2] (fun k => by fin_cases k <;> simp [pH45_5])
        exact h1 (by rw [← ratEmb_aeval, hz, map_zero])
      have hf5 := hstep 5 fH45 h5 _ _ hA3 hf3 (X 4) hA5
      -- Now `ev5 (ev3 (ev2 (aeval pH45 P)))` evaluates `P` at `(X 0, X 1, X 1, X 1, X 4, X 4, X 4)` = level point!
      have hcomp_lvl : ∀ P : MvPolynomial (Fin 7) K,
          ratEmb 6 K (ev5 (ev3 (ev2 (aeval pH45 P)))) =
            aeval (lowerLevel7 (ratEmb 6 K (X 0)) (ratEmb 6 K (X 1)) (ratEmb 6 K (X 4))) P := fun P => by
        rw [hev5_p, ratEmb_aeval]; apply congrArg (fun v => aeval v _); funext i; fin_cases i <;> rfl
      -- Lift `hsol` from `LevelField K = RatField 3 K` to `RatField 6 K` via `(X 0, X 1, X 2) ↦ (X 0, X 1, X 4)`!
      have h36_inj : Function.Injective (aeval (![ratEmb 6 K (X 0), ratEmb 6 K (X 1), ratEmb 6 K (X 4)] :
          Fin 3 → RatField 6 K) : MvPolynomial (Fin 3) K →ₐ[K] RatField 6 K) := by
        intro P Q hPQ
        have hren : ∀ P : MvPolynomial (Fin 3) K,
            aeval (![ratEmb 6 K (X 0), ratEmb 6 K (X 1), ratEmb 6 K (X 4)] : Fin 3 → RatField 6 K) P =
              ratEmb 6 K (rename (![0, 1, 4] : Fin 3 → Fin 6) P) := fun P => by
          rw [rename_eq_aeval_X, ratEmb_aeval]; apply congrArg (fun v => aeval v _); funext i; fin_cases i <;> rfl
        rw [hren, hren] at hPQ
        exact rename_injective _ (by decide) (ratEmb_injective 6 hPQ)
      let φ36 := fracLiftOfInj ![ratEmb 6 K (X 0), ratEmb 6 K (X 1), ratEmb 6 K (X 4)] h36_inj
      have hsol6 := congrArg φ36 hsol
      have hφ36_lvl : ∀ P : MvPolynomial (Fin 7) K,
          φ36 (aeval (lowerLevel7 (ratEmb 3 K (X 0)) (ratEmb 3 K (X 1)) (ratEmb 3 K (X 2))) P) =
            aeval (lowerLevel7 (ratEmb 6 K (X 0)) (ratEmb 6 K (X 1)) (ratEmb 6 K (X 4))) P := fun P => by
        have hh : φ36.comp (aeval (lowerLevel7 (ratEmb 3 K (X 0)) (ratEmb 3 K (X 1)) (ratEmb 3 K (X 2)))).toRingHom =
            (aeval (lowerLevel7 (ratEmb 6 K (X 0)) (ratEmb 6 K (X 1)) (ratEmb 6 K (X 4))) :
              MvPolynomial (Fin 7) K →ₐ[K] RatField 6 K).toRingHom := by
          dsimp only [φ36]
          apply MvPolynomial.ringHom_ext
          · intro c; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
            exact fracLiftOfInj_algebraMap_K _ _ c
          · intro i; fin_cases i <;> simp [lowerLevel7, fracLiftOfInj_algebraMap]
        exact RingHom.congr_fun hh P
      have hφ36_y : φ36 (-(aeval (![ratEmb 3 K (X 1), ratEmb 3 K (X 2), 0] : Fin 3 → LevelField K)
            (aeval (update (X : Fin 3 → MvPolynomial (Fin 3) K) 2 0) c₀)) /
          (aeval (![ratEmb 3 K (X 1), ratEmb 3 K (X 2), 0] : Fin 3 → LevelField K) (pderiv 2 c₀))) =
          psiVal c₀₂ (ratEmb 6 K (X 4)) := by
        have hc₀A_eq : pderiv (2 : Fin 3) c₀ = rename midToRight γ₂ := by
          rw [hc_eq, pderiv_rename_fin, Finset.sum_eq_single (1 : Fin 2)]
          · simp [midToRight, γ₂]
          · intro i _ hi; fin_cases i <;> simp [midToRight] at hi ⊢
          · intro h; exact absurd (Finset.mem_univ _) h
        have hc₀B_eq : aeval (update (X : Fin 3 → MvPolynomial (Fin 3) K) 2 0) c₀ = rename midToRight δ₂ := by
          rw [hc_eq, aeval_rename, rename_eq_aeval_X, aeval_comp_aeval]
          apply congrArg (fun v => aeval v _); funext i; fin_cases i <;> simp [midToRight, δ₂]
        rw [hc₀A_eq, hc₀B_eq, aeval_rename, aeval_rename]
        have hcomp : (![ratEmb 3 K (X 1), ratEmb 3 K (X 2), 0] : Fin 3 → LevelField K) ∘ midToRight =
            ![ratEmb 3 K (X 2), 0] := by funext i; fin_cases i <;> rfl
        rw [hcomp]
        exact fracLiftOfInj_psiVal ![ratEmb 6 K (X 0), ratEmb 6 K (X 1), ratEmb 6 K (X 4)] h36_inj c₀₂ 2
      rw [map_zero, map_add, map_mul, hφ36_lvl, hφ36_lvl, hφ36_y] at hsol6
      have hA_lvl6 : aeval (lowerLevel7 (ratEmb 6 K (X 0)) (ratEmb 6 K (X 1)) (ratEmb 6 K (X 4))) A ≠ 0 := by
        rw [← hφ36_lvl]; exact fun h => ha_ne (φ36.injective (h.trans (map_zero _).symm))
      rw [map_neg, map_neg, map_neg, map_neg, hcomp_lvl, hcomp_lvl] at hf5
      dsimp only [fH45] at hf5
      have hf_psi : -aeval ptH45 B / aeval ptH45 A = psiVal c₀₂ (ratEmb 6 K (X 4)) := by
        rw [hf5, div_eq_iff hA_lvl6]; linear_combination -hsol6
      rw [div_eq_iff hA_H45] at hf_psi
      linear_combination -hf_psi
  -- Deduce `P₄₅` for ANY `u : Fin 7 → RatField m K` with `u 4 = u 5` by clearing `γ₂(X 4)` in `MvPolynomial (Fin 6) K`!
  have hP45_poly : aeval (![X 4, 0] : Fin 2 → MvPolynomial (Fin 6) K) γ₂ *
        aeval (![X 0, X 1, X 2, X 3, X 4, X 4, X 5] : Fin 7 → MvPolynomial (Fin 6) K) B -
      aeval (![X 4, 0] : Fin 2 → MvPolynomial (Fin 6) K) δ₂ *
        aeval (![X 0, X 1, X 2, X 3, X 4, X 4, X 5] : Fin 7 → MvPolynomial (Fin 6) K) A = 0 := by
    apply ratEmb_injective 6
    have hγ4 : evalUni γ₂ (ratEmb 6 K (X 4)) ≠ 0 :=
      aeval_uni_ne_zero_of_ratPDeriv_ne_zero (i := 4) (by simp [ratPDeriv_X]) hγ1 hγ_ne
    have hh1 : ∀ P : MvPolynomial (Fin 7) K,
        ratEmb 6 K (aeval (![X 0, X 1, X 2, X 3, X 4, X 4, X 5] : Fin 7 → MvPolynomial (Fin 6) K) P) =
          aeval ptH45 P := fun P => by
      rw [ratEmb_aeval]; apply congrArg (fun v => aeval v _); funext i; fin_cases i <;> rfl
    have hh2 : ∀ Q : MvPolynomial (Fin 2) K,
        ratEmb 6 K (aeval (![X 4, 0] : Fin 2 → MvPolynomial (Fin 6) K) Q) =
          evalUni Q (ratEmb 6 K (X 4)) := fun Q => by
      rw [ratEmb_aeval]; dsimp only [evalUni]; apply congrArg (fun v => aeval v _); funext i; fin_cases i <;> simp
    rw [map_zero, map_sub, map_mul, map_mul, hh1, hh1, hh2, hh2]
    dsimp only [psiVal] at hP45_gen
    have h1 := congrArg (evalUni γ₂ (ratEmb 6 K (X 4)) * ·) hP45_gen
    rw [mul_zero, mul_add, ← mul_assoc, mul_div_cancel₀ _ hγ4] at h1
    linear_combination h1
  refine not_P45_of_d2_moving hGood hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne ?_
  intro m u hu45 hγu
  have hev := congrArg (aeval (![u 0, u 1, u 2, u 3, u 4, u 6] : Fin 6 → RatField m K)) hP45_poly
  rw [map_zero, map_sub, map_mul, map_mul,
    aeval_comp_aeval (P := γ₂), aeval_comp_aeval (P := B),
    aeval_comp_aeval (P := δ₂), aeval_comp_aeval (P := A)] at hev
  have hvec1 : (fun i : Fin 7 => aeval (![u 0, u 1, u 2, u 3, u 4, u 6] : Fin 6 → RatField m K)
      ((![X 0, X 1, X 2, X 3, X 4, X 4, X 5] : Fin 7 → MvPolynomial (Fin 6) K) i)) = u := by
    funext i; fin_cases i <;> simp [hu45]
  have hvec2 : (fun i : Fin 2 => aeval (![u 0, u 1, u 2, u 3, u 4, u 6] : Fin 6 → RatField m K)
      ((![X 4, 0] : Fin 2 → MvPolynomial (Fin 6) K) i)) = ![u 4, 0] := by
    funext i; fin_cases i <;> simp
  rw [hvec1, hvec2] at hev
  dsimp only [psiVal, evalUni]
  have hmul : evalUni γ₂ (u 4) * (aeval u B + -(evalUni δ₂ (u 4)) / evalUni γ₂ (u 4) * aeval u A) = 0 := by
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hγu]
    dsimp only [evalUni]
    linear_combination hev
  exact (mul_eq_zero.mp hmul).resolve_left hγu

/-- **Mirrored Theorem 106.1 + 105.2 via `Symmetry.gen 2`**:
For a nonconstant-exit D2 `GoodRule R`, `f|_{M₃} ≠ ψ(X₅)` (in `RatField 5 K`). -/
theorem not_fM3_eq_psi_of_d2_moving [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hGood : GoodRule R)
    {S₀ c₀ : MvPolynomial (Fin 3) K} {c₀₂ ς_rem : MvPolynomial (Fin 2) K}
    (hfac : levelPoly R = rename embLeft S₀ * rename embMid (c₀₂ * ς_rem) * rename embRight c₀)
    (hS₀ : Irreducible S₀) (hS₀_d2 : S₀.degreeOf 2 = 0)
    (hc₀ : Irreducible c₀) (hc₂ : Irreducible c₀₂)
    (hc_eq : c₀ = rename midToRight c₀₂)
    (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc1 : c₀₂.degreeOf 1 = 1) (hrem_ne : ς_rem ≠ 0)
    (hfM3 : aeval (ptM3 K) (const7Free R) + psiVal c₀₂ (ratEmb 5 K (X 4)) * aeval (ptM3 K) (pivot7Free R) = 0) :
    False := by
  refine not_fM1_eq_psi_of_d2_moving (goodRule_rename_gen2 hGood)
    ((levelPoly_rename_gen2 R).trans hfac) hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne ?_
  rw [pivot7Free_rename_gen2 hGood.1, const7Free_rename_gen2 hGood.1, aeval_rename, aeval_rename]
  have hcomp : ptM1 K ∘ rev7 = ptM3 K := by funext i; fin_cases i <;> rfl
  rwa [hcomp]

end Lemma121AndThm1061

/-! ## Section 6: Theorem 3.1, Corollary 4.1, and Lemma 9.1 (Strict Blindness) -/

section Theorem31AndLemma91

variable {K : Type*} [Field K]

/-- The `(H3)(b1)` condition: `F₃ = f|_{M₃}` depends on `X₀` or `X₃` (vars `0` or `2` of `ptM3`). -/
def H3b1 (R : MvPolynomial (Fin 8) K) : Prop :=
  let F₃ : RatField 5 K := -aeval (ptM3 K) (const7Free R) / aeval (ptM3 K) (pivot7Free R)
  ratPDeriv 0 F₃ ≠ 0 ∨ ratPDeriv 2 F₃ ≠ 0

/-- The `(H1)(b1)` condition: `F₁ = f|_{M₁}` depends on `X₀` or `X₁` (exact `Symmetry.gen 2` mirror of `H3b1`). -/
def H1b1 (R : MvPolynomial (Fin 8) K) : Prop :=
  let F₁ : RatField 5 K := -aeval (ptM1 K) (const7Free R) / aeval (ptM1 K) (pivot7Free R)
  ratPDeriv 0 F₁ ≠ 0 ∨ ratPDeriv 2 F₁ ≠ 0

theorem h3b1_rename_gen2_iff {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) :
    H3b1 (rename (Symmetry.gen 2) R) ↔ H1b1 R := by
  dsimp only [H3b1, H1b1]
  rw [pivot7Free_rename_gen2 hR, const7Free_rename_gen2 hR, aeval_rename, aeval_rename, ptM3_comp_rev7]

/-- **Corollary 4.1 (b1 ⇒ b2)**: In D2, `(H3)(b1)` automatically implies `(H3)(b2)`, i.e.,
`A(z; r³; F₃³) ≠ 0` in `RatField 5 K`. -/
theorem h3_b2_of_h3_b1 [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R)
    {S₀ c₀ : MvPolynomial (Fin 3) K} {c₀₂ ς_rem : MvPolynomial (Fin 2) K}
    (hfac : levelPoly R = rename embLeft S₀ * rename embMid (c₀₂ * ς_rem) * rename embRight c₀)
    (hS₀ : Irreducible S₀) (hS₀_d2 : S₀.degreeOf 2 = 0)
    (hc₀ : Irreducible c₀) (hc₂ : Irreducible c₀₂)
    (hc_eq : c₀ = rename midToRight c₀₂)
    (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc1 : c₀₂.degreeOf 1 = 1) (hrem_ne : ς_rem ≠ 0)
    (hb1 : H3b1 R) :
    let e := ratEmb 5 K
    let F₃ : RatField 5 K := -aeval (ptM3 K) (const7Free R) / aeval (ptM3 K) (pivot7Free R)
    aeval (lowerLevel7 (e (X 2)) (e (X 4)) F₃) (pivot7Free R) ≠ 0 := by
  intro e F₃ h0
  set A := pivot7Free R
  -- Factor `rename levelMap7 A = rename embLeft S₀ * rename embMid (c₀₂ * ς_rem) * rename embRight c₀A`
  set γ₂ := pderiv (1 : Fin 2) c₀₂
  have hc₀A_eq : pderiv (2 : Fin 3) c₀ = rename midToRight γ₂ := by
    rw [hc_eq, pderiv_rename_fin, Finset.sum_eq_single (1 : Fin 2)]
    · simp [midToRight, γ₂]
    · intro i _ hi; fin_cases i <;> simp [midToRight] at hi ⊢
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpiv_fac : rename levelMap7 A =
      rename embLeft S₀ * rename embMid (c₀₂ * ς_rem) * rename embRight (pderiv 2 c₀) := by
    rw [← pderiv_3_levelPoly hR, hfac]
    have hpd3_L : pderiv (3 : Fin 4) (rename embLeft S₀) = 0 :=
      pderiv_eq_zero_of_notMem_vars fun hm => by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename embLeft S₀ hm); fin_cases i <;> simp [embLeft] at hi
    have hpd3_M : pderiv (3 : Fin 4) (rename embMid (c₀₂ * ς_rem)) = 0 :=
      pderiv_eq_zero_of_notMem_vars fun hm => by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename embMid (c₀₂ * ς_rem) hm); fin_cases i <;> simp [embMid] at hi
    have hpd3_R : pderiv (3 : Fin 4) (rename embRight c₀) = rename embRight (pderiv 2 c₀) := by
      rw [pderiv_rename_fin, Finset.sum_eq_single (2 : Fin 3)]
      · simp [embRight]
      · intro i _ hi; fin_cases i <;> simp [embRight] at hi ⊢
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [Derivation.leibniz, hpd3_L, hpd3_M, hpd3_R, smul_eq_mul, mul_zero, add_zero]
  have hcomp : (![e (X 2), e (X 4), F₃, 0] : Fin 4 → RatField 5 K) ∘ levelMap7 =
      lowerLevel7 (e (X 2)) (e (X 4)) F₃ := by funext i; fin_cases i <;> rfl
  have hev := congrArg (aeval (![e (X 2), e (X 4), F₃, 0] : Fin 4 → RatField 5 K)) hpiv_fac
  rw [aeval_rename, hcomp, h0, map_mul, map_mul, aeval_rename, aeval_rename, aeval_rename, hc₀A_eq, aeval_rename] at hev
  have hL : (![e (X 2), e (X 4), F₃, 0] : Fin 4 → RatField 5 K) ∘ embLeft = ![e (X 2), e (X 4), F₃] := by
    funext i; fin_cases i <;> rfl
  have hM : (![e (X 2), e (X 4), F₃, 0] : Fin 4 → RatField 5 K) ∘ embMid = ![e (X 4), F₃] := by
    funext i; fin_cases i <;> rfl
  have hR' : ((![e (X 2), e (X 4), F₃, 0] : Fin 4 → RatField 5 K) ∘ embRight) ∘ midToRight = ![F₃, 0] := by
    funext i; fin_cases i <;> rfl
  rw [hL, hM, hR'] at hev
  -- 1)))))) `S₀(z, r, F₃) = S₀(z, r, 0) ≠ 0` because `S₀.degreeOf 2 = 0` and `(z, r)` are independent!
  have hS₀_ne : aeval (![e (X 2), e (X 4), F₃] : Fin 3 → RatField 5 K) S₀ ≠ 0 := by
    rw [ratAeval_eq_of_deg0 hS₀_d2 (g := ![e (X 2), e (X 4), 0])
      (fun j hj => by fin_cases j <;> first | exact absurd (by decide) hj | rfl)]
    let S2 : MvPolynomial (Fin 2) K := aeval (![X 0, X 1, 0] : Fin 3 → MvPolynomial (Fin 2) K) S₀
    have hS_eq : S₀ = rename (![0, 1] : Fin 2 → Fin 3) S2 := by
      rw [rename_eq_aeval_X, aeval_comp_aeval]
      conv_lhs => rw [← aeval_update_zero_of_degreeOf_eq_zero hS₀_d2]
      apply congrArg (fun v => aeval v _); funext j; fin_cases j <;> simp
    have hS2_ne : S2 ≠ 0 := fun h => hS₀.ne_zero (by rw [hS_eq, h, map_zero])
    rw [hS_eq, aeval_rename]
    have hcomp2 : (![e (X 2), e (X 4), 0] : Fin 3 → RatField 5 K) ∘ ![0, 1] = ![e (X 2), e (X 4)] := by
      funext j; fin_cases j <;> rfl
    rw [hcomp2]
    have hren : aeval (![e (X 2), e (X 4)] : Fin 2 → RatField 5 K) S2 = e (rename (![2, 4] : Fin 2 → Fin 5) S2) := by
      rw [rename_eq_aeval_X, ratEmb_aeval]; apply congrArg (fun v => aeval v _); funext i; fin_cases i <;> rfl
    rw [hren]
    exact fun h => hS2_ne (rename_injective _ (by decide) (ratEmb_injective 5 (h.trans (map_zero _).symm)))
  -- 2) Therefore `(c₀₂ * ς_rem)(r, F₃) * γ₂(F₃, 0) = 0`, so `Q(r, F₃) = 0` for a nonzero `Q : MvPolynomial (Fin 2) K`!
  obtain ⟨hγ_ne, hγ1, _, _, _⟩ := c02_wronskian_ne_zero hc₂ hdc0 hdc1
  let Q : MvPolynomial (Fin 2) K := (c₀₂ * ς_rem) * rename (![1, 0] : Fin 2 → Fin 2) γ₂
  have hQ_ne : Q ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc₂.ne_zero hrem_ne)
      (fun h => hγ_ne (rename_injective (![1, 0] : Fin 2 → Fin 2) (by decide) (h.trans (map_zero _).symm)))
  have hQ_zero : aeval (![e (X 4), F₃] : Fin 2 → RatField 5 K) Q = 0 := by
    have h1 := (mul_eq_zero.mp hev.symm)
    have hrenγ : aeval (![e (X 4), F₃] : Fin 2 → RatField 5 K) (rename (![1, 0] : Fin 2 → Fin 2) γ₂) =
        aeval (![F₃, 0] : Fin 2 → RatField 5 K) γ₂ := by
      rw [aeval_rename]
      have hc : (![e (X 4), F₃] : Fin 2 → RatField 5 K) ∘ ![1, 0] = ![F₃, e (X 4)] := by
        funext i; fin_cases i <;> rfl
      rw [hc]
      refine ratAeval_eq_of_deg0 hγ1 fun j hj => ?_
      fin_cases j <;> first | exact absurd (by decide) hj | rfl
    dsimp only [Q]; rw [map_mul, hrenγ]
    rcases h1 with hL1 | hR1
    · rw [(mul_eq_zero.mp hL1).resolve_left hS₀_ne, zero_mul]
    · rw [hR1, mul_zero]
  -- Pick `P ≠ 0` of minimal `P.degreeOf 1` with `aeval ![r, F₃] P = 0`!
  have hex : ∃ d : ℕ, ∃ P : MvPolynomial (Fin 2) K, P ≠ 0 ∧ P.degreeOf 1 = d ∧
      aeval (![e (X 4), F₃] : Fin 2 → RatField 5 K) P = 0 := ⟨Q.degreeOf 1, Q, hQ_ne, rfl, hQ_zero⟩
  classical
  obtain ⟨P, hPne, hPdeg, hPev⟩ := Nat.find_spec hex
  have hPpos : 0 < P.degreeOf 1 := by
    by_contra h0
    have hd0 : P.degreeOf 1 = 0 := Nat.eq_zero_of_le_zero (by omega)
    exact aeval_uni_ne_zero_of_ratPDeriv_ne_zero (i := 4)
      (by change ratPDeriv 4 (ratEmb 5 K (X 4)) ≠ 0; rw [ratPDeriv_X]; simp) hd0 hPne (by
      rwa [ratAeval_eq_of_deg0 hd0 (f := ![e (X 4), 0]) (g := ![e (X 4), F₃])
        (fun j hj => by fin_cases j <;> first | exact absurd (by decide) hj | rfl)])
  have hpd_ne : pderiv 1 P ≠ 0 := fun h => by
    have := (pderiv_eq_zero_iff_degreeOf_eq_zero 1 P).mp h; omega
  have hpd_lt : (pderiv 1 P).degreeOf 1 < P.degreeOf 1 := by
    rw [degreeOf_lt_iff hPpos]
    intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    have h1 := le_degreeOf_of_mem_support 1 (mem_support_iff.mpr (left_ne_zero_of_mul hm))
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at h1
    omega
  have hpd_ev : aeval (![e (X 4), F₃] : Fin 2 → RatField 5 K) (pderiv 1 P) ≠ 0 :=
    fun h0 => Nat.find_min hex (hPdeg ▸ hpd_lt) ⟨pderiv 1 P, hpd_ne, rfl, h0⟩
  -- Differentiate `aeval ![e (X 4), F₃] P = 0` w.r.t. `0` and `2` (both kill `e (X 4)`)!
  have hkill : ∀ idx : Fin 5, idx ≠ 4 → ratPDeriv idx F₃ = 0 := by
    intro idx hidx
    have hder := congrArg (ratPDeriv idx) hPev
    rw [ratPDeriv_zero, ratPDeriv_aeval, Fin.sum_univ_two] at hder
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, e, ratPDeriv_X, if_neg hidx.symm, mul_zero,
      zero_add] at hder
    exact (mul_eq_zero.mp hder).resolve_left hpd_ev
  rcases hb1 with h0' | h2'
  · exact h0' (hkill 0 (by decide))
  · exact h2' (hkill 2 (by decide))

/-- Helper: `c₀(p, q, ψ(q)) = 0` gives `B(lowerLevel7 z r s) + ψ(s) * A(lowerLevel7 z r s) = 0`. -/
theorem lowerLevel7_sol_psi {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {S₀ c₀ : MvPolynomial (Fin 3) K} {c₀₂ ς_rem : MvPolynomial (Fin 2) K}
    (hfac : levelPoly R = rename embLeft S₀ * rename embMid (c₀₂ * ς_rem) * rename embRight c₀)
    (hc_eq : c₀ = rename midToRight c₀₂)
    (hdc1 : c₀₂.degreeOf 1 = 1)
    {L : Type*} [Field L] [Algebra K L] (z r s : L)
    (hγs : evalUni (pderiv (1 : Fin 2) c₀₂) s ≠ 0) :
    aeval (lowerLevel7 z r s) (const7Free R) + psiVal c₀₂ s * aeval (lowerLevel7 z r s) (pivot7Free R) = 0 := by
  set γ₂ := pderiv (1 : Fin 2) c₀₂
  set δ₂ := aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂
  obtain ⟨hdec, hγ1, hδ1⟩ := affine_decomp_var (1 : Fin 2) (le_of_eq hdc1)
  have hc₂_s : aeval (![s, psiVal c₀₂ s] : Fin 2 → L) c₀₂ = 0 := by
    conv_lhs => arg 2; rw [hdec]
    rw [map_add, map_mul, aeval_X]
    change psiVal c₀₂ s * aeval (![s, psiVal c₀₂ s] : Fin 2 → L) γ₂ +
      aeval (![s, psiVal c₀₂ s] : Fin 2 → L) δ₂ = 0
    rw [aeval_eq_of_degreeOf_eq_zero hγ1 (g := ![s, 0]) (fun j hj => by fin_cases j <;> first | exact absurd (by decide) hj | rfl),
      aeval_eq_of_degreeOf_eq_zero hδ1 (g := ![s, 0]) (fun j hj => by fin_cases j <;> first | exact absurd (by decide) hj | rfl)]
    dsimp only [psiVal, evalUni] at hγs ⊢; rw [div_mul_cancel₀ _ hγs]; ring
  have hev := congrArg (aeval (![z, r, s, psiVal c₀₂ s] : Fin 4 → L)) (levelPoly_eq_X3_mul_add hR)
  rw [hfac, hc_eq] at hev
  simp only [map_add, map_mul, aeval_X, aeval_rename, Matrix.cons_val] at hev
  have hcompL : (![z, r, s, psiVal c₀₂ s] : Fin 4 → L) ∘ levelMap7 = lowerLevel7 z r s := by
    funext i; fin_cases i <;> rfl
  have hcompR : (![z, r, s, psiVal c₀₂ s] : Fin 4 → L) ∘ (embRight ∘ midToRight) = ![s, psiVal c₀₂ s] := by
    funext i; fin_cases i <;> rfl
  rw [hcompL, Function.comp_assoc, hcompR, hc₂_s, mul_zero] at hev
  linear_combination -hev

/-- **Theorem 3.1 (isolated singular-pivot failure is impossible in nonconstant D2)**:
If `(H3)(b1)` holds, then `(H3)(a)` holds (`aeval (ptM3Phi c₀₂) (pivot7Free R) ≠ 0`, equivalently
`evalM3PhiCleared c₀₂ (pivot7Free R) ≠ 0`). -/
theorem h3_a_of_h3_b1 [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hGood : GoodRule R)
    {S₀ c₀ : MvPolynomial (Fin 3) K} {c₀₂ ς_rem : MvPolynomial (Fin 2) K}
    (hfac : levelPoly R = rename embLeft S₀ * rename embMid (c₀₂ * ς_rem) * rename embRight c₀)
    (hS₀ : Irreducible S₀) (hS₀_d2 : S₀.degreeOf 2 = 0)
    (hc₀ : Irreducible c₀) (hc₂ : Irreducible c₀₂)
    (hc_eq : c₀ = rename midToRight c₀₂)
    (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc1 : c₀₂.degreeOf 1 = 1) (hrem_ne : ς_rem ≠ 0)
    (hb1 : H3b1 R) :
    aeval (ptM3Phi c₀₂) (pivot7Free R) ≠ 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  intro hA_M3phi
  set A := pivot7Free R
  set B := const7Free R
  have h7 : (7 : Fin 8) ∈ R.vars := hGood.2.2.1 ▸ Finset.mem_univ 7
  have hdat := d2_moving_generic_levelDatum hGood.1 hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne
  obtain ⟨ha_ne, hsol, hgrad, _, hG456, _, _, _, _, _⟩ := hdat
  obtain ⟨hγ_ne, hγ1, hδ1, _, _⟩ := c02_wronskian_ne_zero hc₂ hdc0 hdc1
  set γ₂ := pderiv (1 : Fin 2) c₀₂
  set δ₂ := aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂
  let e := ratEmb 5 K
  let x : RatField 5 K := e (X 0)
  let p : RatField 5 K := e (X 1)
  let z : RatField 5 K := e (X 2)
  let q : RatField 5 K := e (X 3)
  let r : RatField 5 K := e (X 4)
  have hA_M3 : aeval (ptM3 K) A ≠ 0 :=
    aeval_pivot_ne_zero_of_contains_level ha_ne (ptM3 K)
      ![X 0, X 1, X 1, X 2, X 3, X 4, X 4] (fun k => by fin_cases k <;> rfl)
      ![X 0, X 1, X 1, X 2, X 2]
      (fun k => by fin_cases k <;> simp)
  let s : RatField 5 K := -aeval (ptM3 K) B / aeval (ptM3 K) A
  have hA_up4 : aeval (lowerLevel7 z r s) A ≠ 0 :=
    h3_b2_of_h3_b1 hGood.1 hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne hb1
  -- Lift `hsol` and `hgrad` from `LevelField K` to `RatField 5 K` via `(x, p, q) ↦ (x, p, q)` (= `![0, 1, 3]`)
  have h35_inj : Function.Injective (aeval (![x, p, q] : Fin 3 → RatField 5 K) :
      MvPolynomial (Fin 3) K →ₐ[K] RatField 5 K) := by
    refine aeval_injective_of_jacDet_ne_zero ![x, p, q] ![0, 1, 3] ?_
    have hI : (Matrix.of fun k j : Fin 3 =>
        ratPDeriv ((![0, 1, 3] : Fin 3 → Fin 5) j) ((![x, p, q] : Fin 3 → RatField 5 K) k)) = 1 := by
      ext k j; fin_cases k <;> fin_cases j <;> simp [x, p, q, e, ratPDeriv_X]
    rw [hI, Matrix.det_one]; exact one_ne_zero
  let φ35 := fracLiftOfInj ![x, p, q] h35_inj
  have hφ35_lvl : ∀ P : MvPolynomial (Fin 7) K,
      φ35 (aeval (lowerLevel7 (ratEmb 3 K (X 0)) (ratEmb 3 K (X 1)) (ratEmb 3 K (X 2))) P) =
        aeval (lowerLevel7 x p q) P := fun P => by
    have hh : φ35.comp (aeval (lowerLevel7 (ratEmb 3 K (X 0)) (ratEmb 3 K (X 1)) (ratEmb 3 K (X 2)))).toRingHom =
        (aeval (lowerLevel7 x p q) : MvPolynomial (Fin 7) K →ₐ[K] RatField 5 K).toRingHom := by
      dsimp only [φ35]
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
        rw [← ratEmb_C 3, fracLiftOfInj_algebraMap, aeval_C]
      · intro i
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
        fin_cases i <;>
          simp only [Fin.reduceFinMk, lowerLevel7, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            fracLiftOfInj_algebraMap, aeval_X]
    exact RingHom.congr_fun hh P
  have hφ35_y : φ35 (-(aeval (![ratEmb 3 K (X 1), ratEmb 3 K (X 2), 0] : Fin 3 → LevelField K)
        (aeval (update (X : Fin 3 → MvPolynomial (Fin 3) K) 2 0) c₀)) /
      (aeval (![ratEmb 3 K (X 1), ratEmb 3 K (X 2), 0] : Fin 3 → LevelField K) (pderiv 2 c₀))) =
      psiVal c₀₂ q := by
    have hc₀A_eq : pderiv (2 : Fin 3) c₀ = rename midToRight γ₂ := by
      rw [hc_eq, pderiv_rename_fin, Finset.sum_eq_single (1 : Fin 2)]
      · simp [midToRight, γ₂]
      · intro i _ hi; fin_cases i <;> simp [midToRight] at hi ⊢
      · intro h; exact absurd (Finset.mem_univ _) h
    have hc₀B_eq : aeval (update (X : Fin 3 → MvPolynomial (Fin 3) K) 2 0) c₀ = rename midToRight δ₂ := by
      rw [hc_eq, aeval_rename, rename_eq_aeval_X, aeval_comp_aeval]
      apply congrArg (fun v => aeval v _); funext i; fin_cases i <;> simp [midToRight, δ₂]
    rw [hc₀A_eq, hc₀B_eq, aeval_rename, aeval_rename]
    have hcomp : (![ratEmb 3 K (X 1), ratEmb 3 K (X 2), 0] : Fin 3 → LevelField K) ∘ midToRight =
        ![ratEmb 3 K (X 2), 0] := by funext i; fin_cases i <;> rfl
    rw [hcomp]
    simp only [psiVal, evalUni, map_div₀, map_neg]
    have hmap : ∀ Q : MvPolynomial (Fin 2) K,
        φ35 (aeval (![ratEmb 3 K (X 2), 0] : Fin 2 → LevelField K) Q) = aeval (![q, 0] : Fin 2 → RatField 5 K) Q := fun Q => by
      have hh : φ35.comp (aeval (![ratEmb 3 K (X 2), 0] : Fin 2 → LevelField K) : MvPolynomial (Fin 2) K →ₐ[K] LevelField K).toRingHom =
          (aeval (![q, 0] : Fin 2 → RatField 5 K) : MvPolynomial (Fin 2) K →ₐ[K] RatField 5 K).toRingHom := by
        dsimp only [φ35]
        apply MvPolynomial.ringHom_ext
        · intro c
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
          rw [← ratEmb_C 3, fracLiftOfInj_algebraMap, aeval_C]
        · intro j
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
          fin_cases j <;> simp only [Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            fracLiftOfInj_algebraMap, aeval_X, map_zero]
      exact RingHom.congr_fun hh Q
    rw [hmap, hmap]
  have hA_low5 : aeval (lowerLevel7 x p q) A ≠ 0 := by
    rw [← hφ35_lvl]; exact fun h => ha_ne (φ35.injective (h.trans (map_zero _).symm))
  have hsol_low5 : aeval (lowerLevel7 x p q) B + psiVal c₀₂ q * aeval (lowerLevel7 x p q) A = 0 := by
    have h1 := congrArg φ35 hsol
    rwa [map_zero, map_add, map_mul, hφ35_lvl, hφ35_lvl, hφ35_y] at h1
  -- Also prove `B(up-4) + ψ(s) * A(up-4) = 0` directly from `levelPoly R`!
  have hγs : evalUni γ₂ s ≠ 0 := by
    rcases hb1 with h0 | h2
    · exact aeval_uni_ne_zero_of_ratPDeriv_ne_zero h0 hγ1 hγ_ne
    · exact aeval_uni_ne_zero_of_ratPDeriv_ne_zero h2 hγ1 hγ_ne
  have hsol_up4 : aeval (lowerLevel7 z r s) B + psiVal c₀₂ s * aeval (lowerLevel7 z r s) A = 0 :=
    lowerLevel7_sol_psi hGood.1 hfac hc_eq hdc1 z r s hγs
  -- `ν = (p, q, q, r, ψ(q), s, s)` is dominant onto `M₃^φ` (`(p, q, r, s)` has 4×4 Jac det `∂_w s ≠ 0`)!
  let u4 : Fin 4 → RatField 5 K := ![p, q, r, s]
  have hu4_inj : Function.Injective (aeval u4 : MvPolynomial (Fin 4) K →ₐ[K] RatField 5 K) := by
    have hfrom : ∀ w : Fin 5, w ≠ 1 → w ≠ 3 → w ≠ 4 → ratPDeriv w s ≠ 0 →
        Function.Injective (aeval u4 : MvPolynomial (Fin 4) K →ₐ[K] RatField 5 K) := by
      intro w hw1 hw3 hw4 hws
      refine aeval_injective_of_jacDet_ne_zero u4 ![1, 3, 4, w] ?_
      have htri : Matrix.IsLowerTriangular
          (Matrix.of fun k j : Fin 4 => ratPDeriv ((![1, 3, 4, w] : Fin 4 → Fin 5) j) (u4 k)) := by
        dsimp only [u4]; generalize s = s'
        intro k j hkj; simp only [Matrix.of_apply]
        fin_cases k <;> fin_cases j <;>
          first | exact absurd hkj (by decide) | simp [p, q, r, e, ratPDeriv_X, hw1, hw3, hw4,
            hw1.symm, hw3.symm, hw4.symm]
      rw [Matrix.det_of_isLowerTriangular _ htri, Fin.prod_univ_four]
      simp only [Matrix.of_apply, u4, p, q, r, e, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, ratPDeriv_X, ↓reduceIte, one_mul]
      exact hws
    rcases hb1 with h0 | h2
    · exact hfrom 0 (by decide) (by decide) (by decide) h0
    · exact hfrom 2 (by decide) (by decide) (by decide) h2
  let φ45 := fracLiftOfInj u4 hu4_inj
  let ν : Fin 7 → RatField 5 K := ![p, q, q, r, psiVal c₀₂ q, s, s]
  have hφ45_ν : ∀ P : MvPolynomial (Fin 7) K, φ45 (aeval (ptM3Phi c₀₂) P) = aeval ν P := fun P => by
    have hh : φ45.comp (aeval (ptM3Phi c₀₂)).toRingHom =
        (aeval ν : MvPolynomial (Fin 7) K →ₐ[K] RatField 5 K).toRingHom := by
      dsimp only [φ45]
      apply MvPolynomial.ringHom_ext
      · intro c; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
        exact fracLiftOfInj_algebraMap_K _ _ c
      · intro k
        fin_cases k
        · simp [ptM3Phi, fracLiftOfInj_algebraMap, u4, ν]
        · simp [ptM3Phi, fracLiftOfInj_algebraMap, u4, ν]
        · simp [ptM3Phi, fracLiftOfInj_algebraMap, u4, ν]
        · simp [ptM3Phi, fracLiftOfInj_algebraMap, u4, ν]
        · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
            ptM3Phi, ν, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          exact fracLiftOfInj_psiVal u4 hu4_inj c₀₂ 1
        · simp [ptM3Phi, fracLiftOfInj_algebraMap, u4, ν]
        · simp [ptM3Phi, fracLiftOfInj_algebraMap, u4, ν]
    exact RingHom.congr_fun hh P
  -- Step 1: `A(ν) = 0`, hence by GA cross identity with regular `up-4`, `B(ν) = 0`, hence `B|_{M₃^φ} = 0`!
  have hAν : aeval ν A = 0 := by rw [← hφ45_ν, hA_M3phi, map_zero]
  have hBν : aeval ν B = 0 := by
    let z0 : Fin 11 → RatField 5 K := ![x, p, p, p, z, q, q, r, q, r, r]
    have hz0_0 : z0 ∘ lowerFaceMap 0 = lowerLevel7 x p q := by funext i; fin_cases i <;> rfl
    have hz0_1 : z0 ∘ lowerFaceMap 1 = ptM3 K := by funext i; fin_cases i <;> rfl
    have hz0_2 : z0 ∘ lowerFaceMap 2 = ptM3 K := by funext i; fin_cases i <;> rfl
    have hz0_3 : z0 ∘ lowerFaceMap 3 = ptM3 K := by funext i; fin_cases i <;> rfl
    have hA_lo : ∀ ℓ : Fin 4, aeval (z0 ∘ lowerFaceMap ℓ) A ≠ 0 := fun ℓ => by
      fin_cases ℓ
      · change aeval (z0 ∘ lowerFaceMap 0) A ≠ 0; rw [hz0_0]; exact hA_low5
      · change aeval (z0 ∘ lowerFaceMap 1) A ≠ 0; rw [hz0_1]; exact hA_M3
      · change aeval (z0 ∘ lowerFaceMap 2) A ≠ 0; rw [hz0_2]; exact hA_M3
      · change aeval (z0 ∘ lowerFaceMap 3) A ≠ 0; rw [hz0_3]; exact hA_M3
    have hcr := cross_identity_field hGood.1 h7 hGood.2.2.2 z0 hA_lo 0 3
    have hy0 : -aeval (z0 ∘ lowerFaceMap 0) B / aeval (z0 ∘ lowerFaceMap 0) A = psiVal c₀₂ q := by
      rw [hz0_0, div_eq_iff hA_low5]; linear_combination -hsol_low5
    have hy1 : -aeval (z0 ∘ lowerFaceMap 1) B / aeval (z0 ∘ lowerFaceMap 1) A = s := by rw [hz0_1]
    have hy2 : -aeval (z0 ∘ lowerFaceMap 2) B / aeval (z0 ∘ lowerFaceMap 2) A = s := by rw [hz0_2]
    have hy3 : -aeval (z0 ∘ lowerFaceMap 3) B / aeval (z0 ∘ lowerFaceMap 3) A = s := by rw [hz0_3]
    have hup0 : upVec z0 (fun ℓ => -aeval (z0 ∘ lowerFaceMap ℓ) B / aeval (z0 ∘ lowerFaceMap ℓ) A) 0 = ν := by
      funext i; fin_cases i <;> simp [upVec, z0, ν, hy0, hy1, hy2]
    have hup3 : upVec z0 (fun ℓ => -aeval (z0 ∘ lowerFaceMap ℓ) B / aeval (z0 ∘ lowerFaceMap ℓ) A) 3 =
        lowerLevel7 z r s := by
      funext i; fin_cases i <;> simp [upVec, z0, lowerLevel7, hy1, hy2, hy3]
    dsimp only at hcr; rw [hup0, hup3, hAν, zero_mul] at hcr
    exact (mul_eq_zero.mp hcr.symm).resolve_left hA_up4
  have hB_M3phi : aeval (ptM3Phi c₀₂) B = 0 := φ45.injective (by rw [hφ45_ν, hBν, map_zero])
  -- Step 2: Using `DualNumber (RatField 5 K)`, perturb ONE of `x₂₃, x₁₃, x₁₂` (`j = 0, 1, 2`) to get
  -- `(∂₄ B(ν) + ψ(s) * ∂₄ A(ν)) * φ35 (G_L k) = 0` for `k ∈ {3, 4, 5}`!
  let G_L : Fin 6 → LevelField K := fun k =>
    -(aeval (lowerLevel7 (ratEmb 3 K (X 0)) (ratEmb 3 K (X 1)) (ratEmb 3 K (X 2))) (pderiv k.succ B) +
      (-(aeval (![ratEmb 3 K (X 1), ratEmb 3 K (X 2), 0] : Fin 3 → LevelField K)
          (aeval (update (X : Fin 3 → MvPolynomial (Fin 3) K) 2 0) c₀)) /
        (aeval (![ratEmb 3 K (X 1), ratEmb 3 K (X 2), 0] : Fin 3 → LevelField K) (pderiv 2 c₀))) *
      aeval (lowerLevel7 (ratEmb 3 K (X 0)) (ratEmb 3 K (X 1)) (ratEmb 3 K (X 2))) (pderiv k.succ A)) /
      aeval (lowerLevel7 (ratEmb 3 K (X 0)) (ratEmb 3 K (X 1)) (ratEmb 3 K (X 2))) A
  let inl : RatField 5 K → DualNumber (RatField 5 K) := TrivSqZeroExt.inl
  let ε : DualNumber (RatField 5 K) := DualNumber.eps
  have hdual_step : ∀ (k : Fin 3),
      (aeval ν (pderiv 4 B) + psiVal c₀₂ s * aeval ν (pderiv 4 A)) * φ35 (G_L (k.addNat 3)) = 0 := by
    intro k
    -- Map `k = 0 ↦ x₁₂` (idx 5, up-3 = 2), `k = 1 ↦ x₁₃` (idx 6, up-2 = 1), `k = 2 ↦ x₂₃` (idx 8, up-1 = 0)
    let idx11 : Fin 11 := match k with | 0 => 5 | 1 => 6 | 2 => 8
    let upIdx : Fin 4 := match k with | 0 => 2 | 1 => 1 | 2 => 0
    let zD : Fin 11 → DualNumber (RatField 5 K) := fun j =>
      inl ((![x, p, p, p, z, q, q, r, q, r, r] : Fin 11 → RatField 5 K) j) + if j = idx11 then ε else 0
    have hzD_fst : ∀ j : Fin 11, (zD j).fst = (![x, p, p, p, z, q, q, r, q, r, r] : Fin 11 → RatField 5 K) j := fun j => by
      dsimp only [zD, inl, ε, DualNumber.eps]; split_ifs <;> simp
    have hzD_snd : ∀ j : Fin 11, (zD j).snd = if j = idx11 then 1 else 0 := fun j => by
      dsimp only [zD, inl, ε, DualNumber.eps]; split_ifs <;> simp
    have hA_fst : ∀ ℓ : Fin 4, (aeval (zD ∘ lowerFaceMap ℓ) A).fst ≠ 0 := fun ℓ => by
      rw [aeval_dual_fst]
      have hvec : (fun i => ((zD ∘ lowerFaceMap ℓ) i).fst) =
          (![x, p, p, p, z, q, q, r, q, r, r] : Fin 11 → RatField 5 K) ∘ lowerFaceMap ℓ :=
        funext fun i => hzD_fst _
      rw [hvec]
      fin_cases ℓ
      · have h0 : (![x, p, p, p, z, q, q, r, q, r, r] : Fin 11 → RatField 5 K) ∘ lowerFaceMap 0 = lowerLevel7 x p q :=
          funext fun i => by fin_cases i <;> rfl
        simpa only [Fin.reduceFinMk, h0] using hA_low5
      · have h1 : (![x, p, p, p, z, q, q, r, q, r, r] : Fin 11 → RatField 5 K) ∘ lowerFaceMap 1 = ptM3 K :=
          funext fun i => by fin_cases i <;> rfl
        simpa only [Fin.reduceFinMk, h1] using hA_M3
      · have h2 : (![x, p, p, p, z, q, q, r, q, r, r] : Fin 11 → RatField 5 K) ∘ lowerFaceMap 2 = ptM3 K :=
          funext fun i => by fin_cases i <;> rfl
        simpa only [Fin.reduceFinMk, h2] using hA_M3
      · have h3 : (![x, p, p, p, z, q, q, r, q, r, r] : Fin 11 → RatField 5 K) ∘ lowerFaceMap 3 = ptM3 K :=
          funext fun i => by fin_cases i <;> rfl
        simpa only [Fin.reduceFinMk, h3] using hA_M3
    let uD : Fin 4 → (DualNumber (RatField 5 K))ˣ := fun ℓ => dualUnit (aeval (zD ∘ lowerFaceMap ℓ) A) (hA_fst ℓ)
    have hcrD := cross_identity_of_isUnit_lowerA hGood.1 h7 hGood.2.2.2 zD uD (fun _ => rfl) upIdx 3
    let yD : Fin 4 → DualNumber (RatField 5 K) := fun ℓ => -aeval (zD ∘ lowerFaceMap ℓ) B * ↑(uD ℓ)⁻¹
    -- Check `.fst` and `.snd` of `upVec zD yD upIdx` and `upVec zD yD 3`!
    have hy0_fst : (yD 0).fst = psiVal c₀₂ q := by
      dsimp only [yD, uD]; rw [dual_solve_fst]
      have hv : (fun i => ((zD ∘ lowerFaceMap 0) i).fst) = lowerLevel7 x p q := funext fun i => by
        change (zD (lowerFaceMap 0 i)).fst = _; rw [hzD_fst]; fin_cases i <;> rfl
      rw [hv, div_eq_iff hA_low5]; linear_combination -hsol_low5
    have hy123_fst : ∀ ℓ : Fin 4, ℓ ≠ 0 → (yD ℓ).fst = s := fun ℓ hℓ => by
      dsimp only [yD, uD]; rw [dual_solve_fst]
      have hv : (fun i => ((zD ∘ lowerFaceMap ℓ) i).fst) = ptM3 K := funext fun i => by
        change (zD (lowerFaceMap ℓ i)).fst = _; rw [hzD_fst]
        fin_cases ℓ <;> first | exact absurd rfl hℓ | (fin_cases i <;> rfl)
      rw [hv]
    have hup_fst : (fun i => (upVec zD yD upIdx i).fst) = ν := by
      generalize yD = yD' at hy0_fst hy123_fst ⊢
      generalize zD = zD' at hzD_fst ⊢
      funext i
      fin_cases k <;> fin_cases i <;>
        simp [upIdx, upVec, hzD_fst, hy0_fst, hy123_fst 1 (by decide), hy123_fst 2 (by decide),
          hy123_fst 3 (by decide), ν]
    have hup3_fst : (fun i => (upVec zD yD 3 i).fst) = lowerLevel7 z r s := by
      generalize yD = yD' at hy123_fst ⊢
      generalize zD = zD' at hzD_fst ⊢
      funext i
      fin_cases i <;>
        simp [upVec, hzD_fst, hy123_fst 1 (by decide), hy123_fst 2 (by decide), hy123_fst 3 (by decide),
          lowerLevel7]
    -- Check `.snd` of `upVec zD yD upIdx`: ONLY slot 4 (`yD 0`) has nonzero `.snd`!
    have hy0_snd : (yD 0).snd = φ35 (G_L (k.addNat 3)) := by
      dsimp only [yD, uD, G_L]; rw [dual_solve_snd]
      have hv : (fun i => ((zD ∘ lowerFaceMap 0) i).fst) = lowerLevel7 x p q := funext fun i => by
        change (zD (lowerFaceMap 0 i)).fst = _; rw [hzD_fst]; fin_cases i <;> rfl
      have hy0_val : -aeval (lowerLevel7 x p q) (const7Free R) / aeval (lowerLevel7 x p q) (pivot7Free R) = psiVal c₀₂ q := by
        rw [div_eq_iff hA_low5]; linear_combination -hsol_low5
      simp only [hv]
      rw [Finset.sum_eq_single (k.addNat 3).succ]
      · have hsnd1 : ((zD ∘ lowerFaceMap 0) (k.addNat 3).succ).snd = 1 := by
          change (zD _).snd = 1; rw [hzD_snd]
          fin_cases k <;> rfl
        rw [hsnd1, mul_one, hy0_val]
        simp only [map_div₀, map_neg, map_add, map_mul, hφ35_lvl, hφ35_y, A, B]
      · intro i _ hi
        have hsnd0 : ((zD ∘ lowerFaceMap 0) i).snd = 0 := by
          change (zD _).snd = 0; rw [hzD_snd]
          fin_cases k <;> fin_cases i <;> first | exact absurd rfl hi | rfl
        rw [hsnd0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hup_snd_zero : ∀ i : Fin 7, i ≠ 4 → (upVec zD yD upIdx i).snd = 0 := by
      intro i hi4
      have hlo_free : ∀ ℓ : Fin 4, (∀ j : Fin 7, lowerFaceMap ℓ j ≠ idx11) → (yD ℓ).snd = 0 := by
        intro ℓ hfree
        dsimp only [yD, uD]; rw [dual_solve_snd]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hs0 : ((zD ∘ lowerFaceMap ℓ) j).snd = 0 := by
          change (zD _).snd = 0; rw [hzD_snd, if_neg (hfree j)]
        rw [hs0, mul_zero]
      fin_cases k <;> fin_cases i <;> first
        | exact absurd rfl hi4
        | (dsimp only [upIdx, upVec]; simp only [Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val];
           rw [hzD_snd]; rfl)
        | (dsimp only [upIdx, upVec]; exact hlo_free _ (fun j => by fin_cases j <;> decide))
    have hup_A_fst : (aeval (upVec zD yD upIdx) A).fst = 0 := by rw [aeval_dual_fst, hup_fst, hAν]
    have hup_B_fst : (aeval (upVec zD yD upIdx) B).fst = 0 := by rw [aeval_dual_fst, hup_fst, hBν]
    have hup_A_snd : (aeval (upVec zD yD upIdx) A).snd = aeval ν (pderiv 4 A) * (yD 0).snd := by
      rw [aeval_dual_snd, hup_fst, Finset.sum_eq_single 4]
      · fin_cases k <;> rfl
      · intro i _ hi4; rw [hup_snd_zero i hi4, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hup_B_snd : (aeval (upVec zD yD upIdx) B).snd = aeval ν (pderiv 4 B) * (yD 0).snd := by
      rw [aeval_dual_snd, hup_fst, Finset.sum_eq_single 4]
      · fin_cases k <;> rfl
      · intro i _ hi4; rw [hup_snd_zero i hi4, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    change aeval (upVec zD yD upIdx) A * aeval (upVec zD yD 3) B =
      aeval (upVec zD yD 3) A * aeval (upVec zD yD upIdx) B at hcrD
    have hcr_snd := congrArg TrivSqZeroExt.snd hcrD
    simp only [TrivSqZeroExt.snd_mul, smul_eq_mul, op_smul_eq_mul, hup_A_fst, hup_B_fst, mul_zero, zero_mul,
      zero_add, add_zero, hup_A_snd, hup_B_snd, aeval_dual_fst, hup3_fst] at hcr_snd
    rw [← hy0_snd]
    generalize (yD 0).snd = y0s at hcr_snd ⊢
    have hmul : aeval (lowerLevel7 z r s) A *
        ((aeval ν (pderiv 4 B) + psiVal c₀₂ s * aeval ν (pderiv 4 A)) * y0s) = 0 := by
      linear_combination -hcr_snd + aeval ν (pderiv 4 A) * y0s * hsol_up4
    exact (mul_eq_zero.mp hmul).resolve_left hA_up4
  -- Since `G 3 + G 4 + G 5 ≠ 0`, summing `hdual_step 0 + hdual_step 1 + hdual_step 2` gives `∂₄ B(ν) + ψ(s) ∂₄ A(ν) = 0`!
  have hsum_ne : φ35 (G_L 3) + φ35 (G_L 4) + φ35 (G_L 5) ≠ 0 := by
    rw [← map_add, ← map_add]
    exact fun h => hG456 (φ35.injective (h.trans (map_zero _).symm))
  have hpd4_sol_ν : aeval ν (pderiv 4 B) + psiVal c₀₂ s * aeval ν (pderiv 4 A) = 0 := by
    have h0 : (aeval ν (pderiv 4 B) + psiVal c₀₂ s * aeval ν (pderiv 4 A)) * φ35 (G_L 3) = 0 := hdual_step 0
    have h1 : (aeval ν (pderiv 4 B) + psiVal c₀₂ s * aeval ν (pderiv 4 A)) * φ35 (G_L 4) = 0 := hdual_step 1
    have h2 : (aeval ν (pderiv 4 B) + psiVal c₀₂ s * aeval ν (pderiv 4 A)) * φ35 (G_L 5) = 0 := hdual_step 2
    have hmul : (aeval ν (pderiv 4 B) + psiVal c₀₂ s * aeval ν (pderiv 4 A)) *
        (φ35 (G_L 3) + φ35 (G_L 4) + φ35 (G_L 5)) = 0 := by
      rw [mul_add, mul_add, h0, h1, h2, add_zero, add_zero]
    exact (mul_eq_zero.mp hmul).resolve_right hsum_ne
  -- Pull back to `ptM3Phi c₀₂` via `φ45`, then deduce `F₃ = ψ(r)` on `M₃` (contradicting `hb1`)!
  have hpd4_sol_4 : aeval (ptM3Phi c₀₂) (pderiv 4 B) + psiVal c₀₂ (ratEmb 4 K (X 3)) * aeval (ptM3Phi c₀₂) (pderiv 4 A) = 0 := by
    apply φ45.injective
    rw [map_zero, map_add, map_mul, hφ45_ν, hφ45_ν, fracLiftOfInj_psiVal u4 hu4_inj c₀₂ 3]
    exact hpd4_sol_ν
  -- Since `A = X 4 * A₄ + A₀`, `B = X 4 * B₄ + B₀` vanish at `X 4 = ψ(p)`, we have `A₀ = -ψ(p) * A₄` and `B₀ = -ψ(p) * B₄`!
  -- And `B₄ + ψ(r) * A₄ = 0` is independent of `X 4`, so `B|_{M₃} + ψ(r) * A|_{M₃} = (q - ψ(p)) * (B₄ + ψ(r) * A₄) = 0`!
  obtain ⟨hA_dec, hA4_d, hA0_d⟩ := affine_decomp_var (4 : Fin 7) (polyMA_pivot7Free hGood.1 4)
  obtain ⟨hB_dec, hB4_d, hB0_d⟩ := affine_decomp_var (4 : Fin 7) (polyMA_const7Free hGood.1 4)
  -- Embed `RatField 4 K →+* RatField 5 K` via `(x, p, z, r) ↦ (x, p, z, r)` (= `![0, 1, 2, 4]`)!
  let v45 : Fin 4 → RatField 5 K := ![x, p, z, r]
  have h45_id_inj : Function.Injective (aeval v45 : MvPolynomial (Fin 4) K →ₐ[K] RatField 5 K) := by
    refine aeval_injective_of_jacDet_ne_zero v45 ![0, 1, 2, 4] ?_
    have hI : (Matrix.of fun k j : Fin 4 =>
        ratPDeriv ((![0, 1, 2, 4] : Fin 4 → Fin 5) j) (v45 k)) = 1 := by
      ext k j; fin_cases k <;> fin_cases j <;> simp [v45, x, p, z, r, e, ratPDeriv_X]
    rw [hI, Matrix.det_one]; exact one_ne_zero
  let ψ45 : RatField 4 K →+* RatField 5 K := fracLiftOfInj v45 h45_id_inj
  have hψ45_free : ∀ P : MvPolynomial (Fin 7) K, P.degreeOf 4 = 0 →
      ψ45 (aeval (ptM3Phi c₀₂) P) = aeval (ptM3 K) P := fun P hP4 => by
    let p4_0 : Fin 7 → RatField 4 K :=
      ![ratEmb 4 K (X 0), ratEmb 4 K (X 1), ratEmb 4 K (X 1), ratEmb 4 K (X 2), 0,
        ratEmb 4 K (X 3), ratEmb 4 K (X 3)]
    let p5_0 : Fin 7 → RatField 5 K := ![x, p, p, z, 0, r, r]
    rw [ratAeval_eq_of_deg0 hP4 (f := ptM3Phi c₀₂) (g := p4_0)
      (fun j hj => by fin_cases j <;> first | exact absurd (by decide) hj | simp [ptM3Phi, p4_0])]
    rw [ratAeval_eq_of_deg0 hP4 (f := ptM3 K) (g := p5_0)
      (fun j hj => by fin_cases j <;> first | exact absurd (by decide) hj | simp [ptM3, p5_0, x, p, z, r, e])]
    have hh : ψ45.comp (aeval p4_0 : MvPolynomial (Fin 7) K →ₐ[K] RatField 4 K).toRingHom =
        (aeval p5_0 : MvPolynomial (Fin 7) K →ₐ[K] RatField 5 K).toRingHom := by
      dsimp only [ψ45]
      apply MvPolynomial.ringHom_ext
      · intro c; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
        exact fracLiftOfInj_algebraMap_K _ _ c
      · intro j; fin_cases j <;>
          simp [p4_0, p5_0, v45, ratEmb, fracLiftOfInj_algebraMap]
    exact RingHom.congr_fun hh P
  have hψ45_psi : ∀ k : Fin 4, ψ45 (psiVal c₀₂ (ratEmb 4 K (X k))) = psiVal c₀₂ (v45 k) := fun k =>
    fracLiftOfInj_psiVal v45 h45_id_inj c₀₂ k
  have hA_dec' : A = X 4 * pderiv 4 A + aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 4 0) A := hA_dec
  have hB_dec' : B = X 4 * pderiv 4 B + aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 4 0) B := hB_dec
  have hA0_M3 : aeval (ptM3 K) (aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 4 0) A) =
      -psiVal c₀₂ p * aeval (ptM3 K) (pderiv 4 A) := by
    have h0 : aeval (ptM3Phi c₀₂) (X 4 * pderiv 4 A + aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 4 0) A) = 0 := by
      rw [← hA_dec']; exact hA_M3phi
    rw [map_add, map_mul, aeval_X] at h0
    have h1 := congrArg ψ45 h0
    rw [map_zero, map_add, map_mul, hψ45_free _ hA4_d, hψ45_free _ hA0_d] at h1
    change ψ45 (psiVal c₀₂ (ratEmb 4 K (X 1))) * aeval (ptM3 K) (pderiv 4 A) +
      aeval (ptM3 K) (aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 4 0) A) = 0 at h1
    rw [hψ45_psi 1] at h1
    simp only [v45, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    linear_combination h1
  have hB0_M3 : aeval (ptM3 K) (aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 4 0) B) =
      -psiVal c₀₂ p * aeval (ptM3 K) (pderiv 4 B) := by
    have h0 : aeval (ptM3Phi c₀₂) (X 4 * pderiv 4 B + aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 4 0) B) = 0 := by
      rw [← hB_dec']; exact hB_M3phi
    rw [map_add, map_mul, aeval_X] at h0
    have h1 := congrArg ψ45 h0
    rw [map_zero, map_add, map_mul, hψ45_free _ hB4_d, hψ45_free _ hB0_d] at h1
    change ψ45 (psiVal c₀₂ (ratEmb 4 K (X 1))) * aeval (ptM3 K) (pderiv 4 B) +
      aeval (ptM3 K) (aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 4 0) B) = 0 at h1
    rw [hψ45_psi 1] at h1
    simp only [v45, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    linear_combination h1
  have hpd4_M3 : aeval (ptM3 K) (pderiv 4 B) + psiVal c₀₂ r * aeval (ptM3 K) (pderiv 4 A) = 0 := by
    have h1 := congrArg ψ45 hpd4_sol_4
    rw [map_zero, map_add, map_mul, hψ45_free _ hB4_d, hψ45_free _ hA4_d, hψ45_psi 3] at h1
    exact h1
  have hfM3_psi : aeval (ptM3 K) B + psiVal c₀₂ r * aeval (ptM3 K) A = 0 := by
    conv_lhs => rw [hA_dec', hB_dec']
    simp only [map_add, map_mul, aeval_X, hA0_M3, hB0_M3]
    change (q * aeval (ptM3 K) (pderiv 4 B) + -psiVal c₀₂ p * aeval (ptM3 K) (pderiv 4 B)) +
      psiVal c₀₂ r * (q * aeval (ptM3 K) (pderiv 4 A) + -psiVal c₀₂ p * aeval (ptM3 K) (pderiv 4 A)) = 0
    linear_combination (q - psiVal c₀₂ p) * hpd4_M3
  exact not_fM3_eq_psi_of_d2_moving hGood hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne hfM3_psi

/-- **Lemma 9.1 (Strict Blindness, `o2-rds-astra.md` §9)**:
If `¬ H3b1 R`, then at the generic D2 level datum `G 2 = 0 ∧ G 3 ≠ 0`. -/
theorem lemma91_of_not_h3_b1 [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hGood : GoodRule R)
    {S₀ c₀ : MvPolynomial (Fin 3) K} {c₀₂ ς_rem : MvPolynomial (Fin 2) K}
    (hfac : levelPoly R = rename embLeft S₀ * rename embMid (c₀₂ * ς_rem) * rename embRight c₀)
    (hS₀ : Irreducible S₀) (hS₀_d2 : S₀.degreeOf 2 = 0)
    (hc₀ : Irreducible c₀) (hc₂ : Irreducible c₀₂)
    (hc_eq : c₀ = rename midToRight c₀₂)
    (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc1 : c₀₂.degreeOf 1 = 1) (hrem_ne : ς_rem ≠ 0)
    (hnb1 : ¬ H3b1 R) :
    let L := LevelField K
    let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
    let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
    let c₀A : MvPolynomial (Fin 3) K := pderiv 2 c₀
    let c₀B : MvPolynomial (Fin 3) K := aeval (update (X : Fin 3 → MvPolynomial (Fin 3) K) 2 0) c₀
    let y : L := -(aeval (![p, q, 0] : Fin 3 → L) c₀B) / (aeval (![p, q, 0] : Fin 3 → L) c₀A)
    let a : L := aeval (lowerLevel7 x p q) (pivot7Free R)
    let G : Fin 6 → L := fun k =>
      -(aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
        y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R))) / a
    G 2 = 0 ∧ G 3 ≠ 0 := by
  intro L emb x p q c₀A c₀B y a G
  have hdat := d2_moving_generic_levelDatum hGood.1 hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne
  obtain ⟨ha_ne, hsol, hgrad, _, _, _, _, _, _, _⟩ := hdat
  set A := pivot7Free R
  set B := const7Free R
  have hA_M3 : aeval (ptM3 K) A ≠ 0 :=
    aeval_pivot_ne_zero_of_contains_level ha_ne (ptM3 K)
      ![X 0, X 1, X 1, X 2, X 3, X 4, X 4] (fun k => by fin_cases k <;> rfl)
      ![X 0, X 1, X 1, X 2, X 2]
      (fun k => by fin_cases k <;> simp)
  dsimp only [H3b1] at hnb1
  push Not at hnb1
  obtain ⟨hF0, hF2⟩ := hnb1
  -- 1))) `G 2 = 0` from `ratPDeriv 2 F₃ = 0` specialized to `Λ ⊂ M₃`!
  have hG2 : G 2 = 0 := by
    rw [ratPDeriv_div_eq_zero_iff _ _ _ hA_M3, ratPDeriv_neg, ratPDeriv_aeval, ratPDeriv_aeval] at hF2
    have hsum : ∀ P : MvPolynomial (Fin 7) K,
        ∑ k : Fin 7, aeval (ptM3 K) (pderiv k P) * ratPDeriv 2 (ptM3 K k) = aeval (ptM3 K) (pderiv 3 P) := fun P => by
      rw [Finset.sum_eq_single 3]
      · simp [ptM3, ratPDeriv_X]
      · intro k _ hk3
        fin_cases k <;> first | exact absurd rfl hk3 | simp [ptM3, ratPDeriv_X]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, hsum] at hF2
    let pM3 : Fin 7 → MvPolynomial (Fin 5) K := ![X 0, X 1, X 1, X 2, X 3, X 4, X 4]
    have hW_poly : aeval pM3 (A * pderiv 3 B - B * pderiv 3 A) = 0 := by
      apply ratEmb_injective 5
      rw [map_zero, ratEmb_aeval]
      have hpt : (fun i => ratEmb 5 K (pM3 i)) = ptM3 K := by funext i; fin_cases i <;> rfl
      rw [hpt, map_sub, map_mul, map_mul]
      linear_combination -hF2
    have hspec := congrArg (fun Q => ratEmb 3 K (aeval (![X 0, X 1, X 1, X 2, X 2] : Fin 5 → MvPolynomial (Fin 3) K) Q)) hW_poly
    rw [map_zero, map_zero, aeval_comp_aeval, ratEmb_aeval] at hspec
    have hv3 : (fun i => ratEmb 3 K (aeval (![X 0, X 1, X 1, X 2, X 2] : Fin 5 → MvPolynomial (Fin 3) K) (pM3 i))) =
        lowerLevel7 x p q := by funext i; dsimp only [pM3, lowerLevel7, x, p, q, emb, L, LevelField, ratEmb]; fin_cases i <;> simp
    rw [hv3, map_sub, map_mul, map_mul] at hspec
    dsimp only [G]; rw [div_eq_zero_iff]; left
    have hmul : a * (-(aeval (lowerLevel7 x p q) (pderiv 3 B) + y * aeval (lowerLevel7 x p q) (pderiv 3 A))) = 0 := by
      linear_combination -hspec - aeval (lowerLevel7 x p q) (pderiv 3 A) * hsol
    exact (mul_eq_zero.mp hmul).resolve_left ha_ne
  -- 2) `G 3 ≠ 0`: if `G 3 = 0`, specialize `z ↦ p` (using `hF2`), observe Wronskian in `q` is free of `q`
  --    and vanishes at `q = r` (`G 3 = 0`), then specialize `q ↦ r` to get `F₃ = ψ(r)`, contradicting `not_fM3_eq_psi_of_d2_moving`!
  refine ⟨hG2, fun hG3 => ?_⟩
  let pM3 : Fin 7 → MvPolynomial (Fin 5) K := ![X 0, X 1, X 1, X 2, X 3, X 4, X 4]
  let ev_zp : MvPolynomial (Fin 5) K →ₐ[K] MvPolynomial (Fin 5) K :=
    aeval (update (X : Fin 5 → MvPolynomial (Fin 5) K) 2 (X 1))
  let pM3_p : Fin 7 → MvPolynomial (Fin 5) K := ![X 0, X 1, X 1, X 1, X 3, X 4, X 4]
  have hev_zp_comp : ∀ P : MvPolynomial (Fin 7) K, ev_zp (aeval pM3 P) = aeval pM3_p P := fun P => by
    dsimp only [ev_zp]; rw [aeval_comp_aeval]; apply congrArg (fun v => aeval v _); funext j; fin_cases j <;> simp [pM3, pM3_p]
  have hAp_ne : aeval pM3_p A ≠ 0 := by
    intro hz
    have h1 := aeval_pivot_ne_zero_of_contains_level ha_ne
      (fun k => ratEmb 5 K (pM3_p k)) pM3_p (fun _ => rfl) ![X 0, X 1, X 1, X 2, X 2]
      (fun k => by fin_cases k <;> simp [pM3_p])
    exact h1 (by rw [← ratEmb_aeval, hz, map_zero])
  -- By `exists_free_of_ratPDeriv_eq_zero 2 hF2`, `F₃ = -B_p / A_p`!
  obtain ⟨P1, Q1, hQ1_ne, hP1_2, hQ1_2, hF3_eq1⟩ := exists_free_of_ratPDeriv_eq_zero 2 hF2
  have hcross1 : (-aeval pM3 B) * Q1 = aeval pM3 A * P1 := by
    apply ratEmb_injective 5
    rw [map_mul, map_mul, map_neg, ratEmb_aeval, ratEmb_aeval]
    have hpt : (fun i => ratEmb 5 K (pM3 i)) = ptM3 K := by funext i; fin_cases i <;> rfl
    rw [hpt]
    rw [div_eq_div_iff hA_M3 (fun h => hQ1_ne (ratEmb_injective 5 (by simpa using h)))] at hF3_eq1
    linear_combination hF3_eq1
  have hcross1_p := congrArg ev_zp hcross1
  have hP1_fix : ev_zp P1 = P1 := by
    dsimp only [ev_zp]; conv_rhs => rw [← aeval_X_self P1]
    exact aeval_eq_of_degreeOf_eq_zero hP1_2 (fun j hj => by simp [hj])
  have hQ1_fix : ev_zp Q1 = Q1 := by
    dsimp only [ev_zp]; conv_rhs => rw [← aeval_X_self Q1]
    exact aeval_eq_of_degreeOf_eq_zero hQ1_2 (fun j hj => by simp [hj])
  rw [map_mul, map_mul, map_neg, hev_zp_comp, hev_zp_comp, hP1_fix, hQ1_fix] at hcross1_p
  -- `W_q := A_p * ∂_q B_p - B_p * ∂_q A_p` is independent of `q = X 3` and vanishes at `q = r` (`G 3 = 0`)!
  set Ap := aeval pM3_p A
  set Bp := aeval pM3_p B
  have hAp_deg : Ap.degreeOf 3 ≤ 1 := by
    obtain ⟨hdec, hA4_d, hA0_d⟩ := affine_decomp_var (4 : Fin 7) (polyMA_pivot7Free hGood.1 4)
    have hfree : ∀ P : MvPolynomial (Fin 7) K, P.degreeOf 4 = 0 → (aeval pM3_p P).degreeOf 3 = 0 := fun P hP4 =>
      degreeOf_aeval_eq_zero pM3_p P 3 fun k hk => by
        fin_cases k
        · simp [pM3_p, degreeOf_X]
        · simp [pM3_p, degreeOf_X]
        · simp [pM3_p, degreeOf_X]
        · simp [pM3_p, degreeOf_X]
        · exact absurd (degreeOf_pos_of_mem_vars hk) (by dsimp only; rw [show (⟨4, by omega⟩ : Fin 7) = 4 from rfl, hP4]; omega)
        · simp [pM3_p, degreeOf_X]
        · simp [pM3_p, degreeOf_X]
    dsimp only [Ap, A]; conv_lhs => rw [hdec]
    rw [map_add, map_mul, aeval_X]
    exact le_trans (degreeOf_add_le _ _ _) (max_le
      (le_trans (degreeOf_mul_le _ _ _) (by rw [hfree _ hA4_d, add_zero]; simp [pM3_p]))
      (by rw [hfree _ hA0_d]; omega))
  have hBp_deg : Bp.degreeOf 3 ≤ 1 := by
    obtain ⟨hdec, hB4_d, hB0_d⟩ := affine_decomp_var (4 : Fin 7) (polyMA_const7Free hGood.1 4)
    have hfree : ∀ P : MvPolynomial (Fin 7) K, P.degreeOf 4 = 0 → (aeval pM3_p P).degreeOf 3 = 0 := fun P hP4 =>
      degreeOf_aeval_eq_zero pM3_p P 3 fun k hk => by
        fin_cases k
        · simp [pM3_p, degreeOf_X]
        · simp [pM3_p, degreeOf_X]
        · simp [pM3_p, degreeOf_X]
        · simp [pM3_p, degreeOf_X]
        · exact absurd (degreeOf_pos_of_mem_vars hk) (by dsimp only; rw [show (⟨4, by omega⟩ : Fin 7) = 4 from rfl, hP4]; omega)
        · simp [pM3_p, degreeOf_X]
        · simp [pM3_p, degreeOf_X]
    dsimp only [Bp, B]; conv_lhs => rw [hdec]
    rw [map_add, map_mul, aeval_X]
    exact le_trans (degreeOf_add_le _ _ _) (max_le
      (le_trans (degreeOf_mul_le _ _ _) (by rw [hfree _ hB4_d, add_zero]; simp [pM3_p]))
      (by rw [hfree _ hB0_d]; omega))
  have hpd3_pM3p : ∀ P : MvPolynomial (Fin 7) K, pderiv 3 (aeval pM3_p P) = aeval pM3_p (pderiv 4 P) := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | mul_X a k ha =>
      simp only [map_mul, aeval_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ha, Pi.single_apply]
      fin_cases k <;> simp [pM3_p]
  set Wq : MvPolynomial (Fin 5) K := Ap * pderiv 3 Bp - Bp * pderiv 3 Ap
  have hWq_d3 : Wq.degreeOf 3 = 0 := by
    obtain ⟨hAd, hA1d, hA0d⟩ := affine_decomp_var (3 : Fin 5) hAp_deg
    obtain ⟨hBd, hB1d, hB0d⟩ := affine_decomp_var (3 : Fin 5) hBp_deg
    have hWq_eq : Wq = aeval (update X 3 0) Ap * pderiv 3 Bp - aeval (update X 3 0) Bp * pderiv 3 Ap := by
      dsimp only [Wq]; linear_combination pderiv 3 Bp * hAd - pderiv 3 Ap * hBd
    rw [hWq_eq, sub_eq_add_neg]
    apply Nat.eq_zero_of_le_zero
    exact le_trans (degreeOf_add_le _ _ _) (max_le
      (le_trans (degreeOf_mul_le _ _ _) (by rw [hA0d, hB1d]))
      (by rw [degreeOf_neg]; exact le_trans (degreeOf_mul_le _ _ _) (by rw [hB0d, hA1d])))
  have hWq_d2 : Wq.degreeOf 2 = 0 := by
    have hfree2 : ∀ P : MvPolynomial (Fin 7) K, (aeval pM3_p P).degreeOf 2 = 0 := fun P =>
      degreeOf_aeval_eq_zero pM3_p P 2 fun k _ => by fin_cases k <;> simp [pM3_p, degreeOf_X]
    dsimp only [Wq]; rw [hpd3_pM3p, hpd3_pM3p, sub_eq_add_neg]
    apply Nat.eq_zero_of_le_zero
    exact le_trans (degreeOf_add_le _ _ _) (max_le
      (le_trans (degreeOf_mul_le _ _ _) (by rw [hfree2, hfree2]))
      (by rw [degreeOf_neg]; exact le_trans (degreeOf_mul_le _ _ _) (by rw [hfree2, hfree2])))
  -- Restrict `Wq` to `(X 0, X 1, X 2)` via `![X 0, X 1, 0, X 2, X 2] : Fin 5 → MvPolynomial (Fin 3) K`: it vanishes by `hG3`!
  have hWq_zero : Wq = 0 := by
    let spec53 : Fin 5 → MvPolynomial (Fin 3) K := ![X 0, X 1, 0, X 2, X 2]
    have hWq_ev3 : aeval spec53 Wq = 0 := by
      apply ratEmb_injective 3
      rw [map_zero]
      have hh : ∀ P : MvPolynomial (Fin 7) K,
          ratEmb 3 K (aeval spec53 (aeval pM3_p P)) = aeval (lowerLevel7 x p q) P := fun P => by
        rw [aeval_comp_aeval, ratEmb_aeval]
        apply congrArg (fun v => aeval v _); funext i; dsimp only [pM3_p, spec53, lowerLevel7, x, p, q, emb, L, LevelField, ratEmb]; fin_cases i <;> simp
      dsimp only [Wq, Ap, Bp]
      rw [hpd3_pM3p, hpd3_pM3p, map_sub, map_mul, map_mul, map_sub, map_mul, map_mul, hh, hh, hh, hh]
      have hnum3 : aeval (lowerLevel7 x p q) (pderiv 4 B) + y * aeval (lowerLevel7 x p q) (pderiv 4 A) = 0 := by
        dsimp only [G] at hG3
        have h1 := (div_eq_zero_iff.mp hG3).resolve_right ha_ne
        change -(aeval (lowerLevel7 x p q) (pderiv 4 B) + y * aeval (lowerLevel7 x p q) (pderiv 4 A)) = 0 at h1
        linear_combination -h1
      linear_combination a * hnum3 - aeval (lowerLevel7 x p q) (pderiv 4 A) * hsol
    -- Since `Wq.degreeOf 2 = 0` and `Wq.degreeOf 3 = 0`, `Wq = rename ![0, 1, 4] W3`, and `aeval spec53 Wq = W3 = 0`!
    let W3 : MvPolynomial (Fin 3) K := aeval spec53 Wq
    have hWq_eq : Wq = rename (![0, 1, 4] : Fin 3 → Fin 5) W3 := by
      dsimp only [W3]; rw [rename_eq_aeval_X, aeval_comp_aeval]
      conv_lhs => rw [← aeval_X_self Wq]
      refine aeval_eq_of_vars _ _ _ fun j hj => ?_
      have hpos := degreeOf_pos_of_mem_vars hj
      fin_cases j
      · simp [spec53]
      · simp [spec53]
      · exact absurd hpos (by dsimp only; rw [show (⟨2, by omega⟩ : Fin 5) = 2 from rfl, hWq_d2]; omega)
      · exact absurd hpos (by dsimp only; rw [show (⟨3, by omega⟩ : Fin 5) = 3 from rfl, hWq_d3]; omega)
      · simp [spec53]
    rw [hWq_eq]; dsimp only [W3]; rw [hWq_ev3, map_zero]
  -- Hence `ratPDeriv 3 (-Bp / Ap) = 0`, so setting `X 3 ↦ X 4` (`q ↦ r`) gives `F₃ = ψ(r)`!
  have hF3_p : -aeval (ptM3 K) B / aeval (ptM3 K) A = ratEmb 5 K (-Bp) / ratEmb 5 K Ap := by
    rw [hF3_eq1, div_eq_div_iff (fun h => hQ1_ne (ratEmb_injective 5 (by simpa using h)))
      (fun h => hAp_ne (ratEmb_injective 5 (by simpa using h)))]
    rw [← map_mul, ← map_mul]
    exact congrArg (ratEmb 5 K) (by linear_combination -hcross1_p)
  have hF3_d3 : ratPDeriv 3 (ratEmb 5 K (-Bp) / ratEmb 5 K Ap) = 0 := by
    have hpd_neg : pderiv (3 : Fin 5) (-Bp) = -pderiv 3 Bp := map_neg (pderiv (3 : Fin 5)).toLinearMap Bp
    rw [ratPDeriv_div_eq_zero_iff _ _ _ (fun h => hAp_ne (ratEmb_injective 5 (by simpa using h))),
      ratPDeriv_algebraMap, ratPDeriv_algebraMap, hpd_neg, map_neg, map_neg,
      mul_neg, neg_mul, ← map_mul, ← map_mul, ← map_neg, ← map_neg, ← map_sub]
    have : -(Ap * pderiv 3 Bp) - -(Bp * pderiv 3 Ap) = -Wq := by dsimp only [Wq]; ring
    rw [this, hWq_zero, neg_zero, map_zero]
  obtain ⟨P2, Q2, hQ2_ne, hP2_3, hQ2_3, hF3_eq2⟩ := exists_free_of_ratPDeriv_eq_zero 3 hF3_d3
  have hcross2 : (-Bp) * Q2 = Ap * P2 := by
    apply ratEmb_injective 5
    rw [map_mul, map_mul]
    rw [div_eq_div_iff (fun h => hAp_ne (ratEmb_injective 5 (by simpa using h)))
      (fun h => hQ2_ne (ratEmb_injective 5 (by simpa using h)))] at hF3_eq2
    linear_combination hF3_eq2
  let ev_qr : MvPolynomial (Fin 5) K →ₐ[K] MvPolynomial (Fin 5) K :=
    aeval (update (X : Fin 5 → MvPolynomial (Fin 5) K) 3 (X 4))
  have hcross2_r := congrArg ev_qr hcross2
  have hP2_fix : ev_qr P2 = P2 := by
    dsimp only [ev_qr]; conv_rhs => rw [← aeval_X_self P2]
    exact aeval_eq_of_degreeOf_eq_zero hP2_3 (fun j hj => by simp [hj])
  have hQ2_fix : ev_qr Q2 = Q2 := by
    dsimp only [ev_qr]; conv_rhs => rw [← aeval_X_self Q2]
    exact aeval_eq_of_degreeOf_eq_zero hQ2_3 (fun j hj => by simp [hj])
  rw [map_mul, map_mul, map_neg, hP2_fix, hQ2_fix] at hcross2_r
  -- Evaluate `ev_qr Ap` and `ev_qr Bp` in `RatField 5 K`: they are `A(lowerLevel7 x p r)` and `B(lowerLevel7 x p r)`!
  have hcomp_lvl : ∀ P : MvPolynomial (Fin 7) K,
      ratEmb 5 K (ev_qr (aeval pM3_p P)) =
        aeval (lowerLevel7 (ratEmb 5 K (X 0)) (ratEmb 5 K (X 1)) (ratEmb 5 K (X 4))) P := fun P => by
    dsimp only [ev_qr]; rw [aeval_comp_aeval, ratEmb_aeval]
    apply congrArg (fun v => aeval v _); funext i; fin_cases i <;> simp [pM3_p, lowerLevel7]
  have h35r_inj : Function.Injective (aeval (![ratEmb 5 K (X 0), ratEmb 5 K (X 1), ratEmb 5 K (X 4)] :
      Fin 3 → RatField 5 K) : MvPolynomial (Fin 3) K →ₐ[K] RatField 5 K) := by
    refine aeval_injective_of_jacDet_ne_zero ![ratEmb 5 K (X 0), ratEmb 5 K (X 1), ratEmb 5 K (X 4)] ![0, 1, 4] ?_
    have hI : (Matrix.of fun k j : Fin 3 =>
        ratPDeriv ((![0, 1, 4] : Fin 3 → Fin 5) j) ((![ratEmb 5 K (X 0), ratEmb 5 K (X 1), ratEmb 5 K (X 4)] : Fin 3 → RatField 5 K) k)) = 1 := by
      ext k j; fin_cases k <;> fin_cases j <;> simp [ratPDeriv_X]
    rw [hI, Matrix.det_one]; exact one_ne_zero
  let φ35r := fracLiftOfInj ![ratEmb 5 K (X 0), ratEmb 5 K (X 1), ratEmb 5 K (X 4)] h35r_inj
  have hφ35r_lvl : ∀ P : MvPolynomial (Fin 7) K,
      φ35r (aeval (lowerLevel7 x p q) P) =
        aeval (lowerLevel7 (ratEmb 5 K (X 0)) (ratEmb 5 K (X 1)) (ratEmb 5 K (X 4))) P := fun P => by
    have hh : φ35r.comp (aeval (lowerLevel7 x p q)).toRingHom =
        (aeval (lowerLevel7 (ratEmb 5 K (X 0)) (ratEmb 5 K (X 1)) (ratEmb 5 K (X 4))) :
          MvPolynomial (Fin 7) K →ₐ[K] RatField 5 K).toRingHom := by
      dsimp only [φ35r]
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
        exact fracLiftOfInj_algebraMap_K _ _ c
      · intro i
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
        fin_cases i <;>
          (dsimp only [lowerLevel7, x, p, q, emb, L, LevelField]
           simp only [Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
           rw [show algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) = ratEmb 3 K from rfl,
             fracLiftOfInj_algebraMap]; simp)
    exact RingHom.congr_fun hh P
  have hφ35r_y : φ35r y = psiVal c₀₂ (ratEmb 5 K (X 4)) := by
    set γ₂ := pderiv (1 : Fin 2) c₀₂
    set δ₂ := aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂
    have hc₀A_eq : c₀A = rename midToRight γ₂ := by
      dsimp only [c₀A]; rw [hc_eq, pderiv_rename_fin, Finset.sum_eq_single (1 : Fin 2)]
      · simp [midToRight, γ₂]
      · intro i _ hi; fin_cases i <;> simp [midToRight] at hi ⊢
      · intro h; exact absurd (Finset.mem_univ _) h
    have hc₀B_eq : c₀B = rename midToRight δ₂ := by
      dsimp only [c₀B]; rw [hc_eq, aeval_rename, rename_eq_aeval_X, aeval_comp_aeval]
      apply congrArg (fun v => aeval v _); funext i; fin_cases i <;> simp [midToRight]
    dsimp only [y]; rw [hc₀A_eq, hc₀B_eq, aeval_rename, aeval_rename]
    have hcomp : (![p, q, 0] : Fin 3 → L) ∘ midToRight = ![q, 0] := by funext i; fin_cases i <;> rfl
    rw [hcomp]
    exact fracLiftOfInj_psiVal ![ratEmb 5 K (X 0), ratEmb 5 K (X 1), ratEmb 5 K (X 4)] h35r_inj c₀₂ 2
  have hsol_r := congrArg φ35r hsol
  rw [map_zero, map_add, map_mul, hφ35r_lvl, hφ35r_lvl, hφ35r_y] at hsol_r
  have hA_r : aeval (lowerLevel7 (ratEmb 5 K (X 0)) (ratEmb 5 K (X 1)) (ratEmb 5 K (X 4))) A ≠ 0 := by
    rw [← hφ35r_lvl]; exact fun h => ha_ne (φ35r.injective (h.trans (map_zero _).symm))
  have hPQ_psi : ratEmb 5 K P2 / ratEmb 5 K Q2 = psiVal c₀₂ (ratEmb 5 K (X 4)) := by
    have h1 := congrArg (ratEmb 5 K) hcross2_r
    rw [map_mul, map_mul, map_neg, hcomp_lvl, hcomp_lvl] at h1
    rw [div_eq_iff (fun h => hQ2_ne (ratEmb_injective 5 (by simpa using h)))]
    have hmul : aeval (lowerLevel7 (ratEmb 5 K (X 0)) (ratEmb 5 K (X 1)) (ratEmb 5 K (X 4))) A *
        (ratEmb 5 K P2 - psiVal c₀₂ (ratEmb 5 K (X 4)) * ratEmb 5 K Q2) = 0 := by
      linear_combination -h1 - ratEmb 5 K Q2 * hsol_r
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hA_r)
  have hfM3_psi : aeval (ptM3 K) B + psiVal c₀₂ (ratEmb 5 K (X 4)) * aeval (ptM3 K) A = 0 := by
    have h1 : -aeval (ptM3 K) B / aeval (ptM3 K) A = psiVal c₀₂ (ratEmb 5 K (X 4)) :=
      hF3_p.trans (hF3_eq2.trans hPQ_psi)
    rw [div_eq_iff hA_M3] at h1
    linear_combination -h1
  exact not_fM3_eq_psi_of_d2_moving hGood hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne hfM3_psi

/-- **Mirrored Lemma 9.1 via `Symmetry.gen 2`**:
If `¬ H1b1 R`, then at the generic D2 level datum `G 0 = 0 ∧ G 5 ≠ 0`. -/
theorem lemma91_of_not_h1_b1 [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hGood : GoodRule R)
    {S₀ c₀ : MvPolynomial (Fin 3) K} {c₀₂ ς_rem : MvPolynomial (Fin 2) K}
    (hfac : levelPoly R = rename embLeft S₀ * rename embMid (c₀₂ * ς_rem) * rename embRight c₀)
    (hS₀ : Irreducible S₀) (hS₀_d2 : S₀.degreeOf 2 = 0)
    (hc₀ : Irreducible c₀) (hc₂ : Irreducible c₀₂)
    (hc_eq : c₀ = rename midToRight c₀₂)
    (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc1 : c₀₂.degreeOf 1 = 1) (hrem_ne : ς_rem ≠ 0)
    (hnb1 : ¬ H1b1 R) :
    let L := LevelField K
    let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
    let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
    let c₀A : MvPolynomial (Fin 3) K := pderiv 2 c₀
    let c₀B : MvPolynomial (Fin 3) K := aeval (update (X : Fin 3 → MvPolynomial (Fin 3) K) 2 0) c₀
    let y : L := -(aeval (![p, q, 0] : Fin 3 → L) c₀B) / (aeval (![p, q, 0] : Fin 3 → L) c₀A)
    let a : L := aeval (lowerLevel7 x p q) (pivot7Free R)
    let G : Fin 6 → L := fun k =>
      -(aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
        y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R))) / a
    G 0 = 0 ∧ G 5 ≠ 0 := by
  intro L emb x p q c₀A c₀B y a G
  have hnb1' : ¬ H3b1 (rename (Symmetry.gen 2) R) := by rwa [h3b1_rename_gen2_iff hGood.1]
  have hres := lemma91_of_not_h3_b1 (goodRule_rename_gen2 hGood)
    ((levelPoly_rename_gen2 R).trans hfac) hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne hnb1'
  -- Transport `G' 2 = G 0` and `G' 3 = G 5` via `pivot7Free_rename_gen2` & `const7Free_rename_gen2`!
  have hpiv : aeval (lowerLevel7 x p q) (pivot7Free (rename (Symmetry.gen 2) R)) = a := by
    rw [pivot7Free_rename_gen2 hGood.1, aeval_rename, lowerLevel7_comp_rev7]
  have hpd : ∀ (P : MvPolynomial (Fin 7) K) (k : Fin 6),
      aeval (lowerLevel7 x p q) (pderiv k.succ (rename rev7 P)) =
        aeval (lowerLevel7 x p q) (pderiv (rev7.symm k.succ) P) := fun P k => by
    rw [pderiv_rename_equiv, aeval_rename, lowerLevel7_comp_rev7]
  dsimp only at hres
  rw [pivot7Free_rename_gen2 hGood.1, const7Free_rename_gen2 hGood.1,
    aeval_rename, lowerLevel7_comp_rev7, hpd, hpd, hpd, hpd] at hres
  exact hres

end Theorem31AndLemma91

end

end IntegrableSystems.CubeType.O2ResidualD2Moving
