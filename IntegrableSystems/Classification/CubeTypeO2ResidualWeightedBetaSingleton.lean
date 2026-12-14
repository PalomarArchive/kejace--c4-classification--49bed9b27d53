module

public import IntegrableSystems.Classification.CubeTypeO2ResidualWeightedBetaMixed

/-!
# Unconditional exclusion of pure singleton lower gradients (§33.1 + §42.2) and beta gradient reduction

Notes: `docs/conjectures/o2-rds-astra.md` §§33.1, 42.2 and `docs/conjectures/o2-jet-tower.md`
Proposition 100.1.

For a field `K` of characteristic zero and a multiaffine generically agreeing cube rule
`R : MvPolynomial (Fin 8) K` with constant exit `y₀ : K` (`rename levelMap (evalAtExit R y₀) = 0`)
and nonzero lower level pivot (`HasLowerPivotNonzero R`):

1. **Unconditional dominance of the `M₃` slice (`p', q', r'` and `p, q, q', r'`)**:
   At the 5-variable `M₃` slice `(x, p, p', q, q')` in `L₅ = RatFn (Fin 5) K` with
   `r' = -B_M3 / A_M3`, whenever `lowerGrad R y₀ 2 ≠ 0` (`G 2 ≠ 0`), we have both
   `∂_{p'} r'|_{Λ} = G 2 ≠ 0` and `∂_p r'|_{Λ} = G 0 + G 1 = -G 2 ≠ 0`.
   Via `O2ResidualJacobianRational.ringHom_flat_ratLocMapHom` and `injective_of_flat`, this
   unconditionally proves injectivity of both `(p, q, q', r')` and `(p', q', r')` over `K`,
   hence `A(p'; q'³; r'³) ≠ 0` without any level-shape `(0,0)` assumption.
2. **Unconditional regularity of `up-1,2,3` (`A(p; q, q, q'; y₀, r', r') ≠ 0`, Lemma 33.1)**:
   If `A(p; q, q, q'; y₀, r', r') = 0`, then `B(p; q, q, q'; y₀, r', r') = 0` from `GenericAgree`
   against `up-4`, so `(X 4 - C y₀)` divides `R|_{M₃}`. Perturbing `x₃` by `ε` keeps `up-3` inside
   `M₃` while `y₁₂₃ - y₀ = ε · G 2 + O(ε²) ≠ 0`, forcing the cofactor to vanish at `(p, q, q', r', y₀)`,
   which forces `r' = y₀` identically, contradicting `∂_{p'} r' ≠ 0`.
3. **Unconditional pure-singleton exclusion (`false_of_pure_singleton_lowerGrad`, Lemma 42.2)**:
   Differentiating `T₁ = T₂ = T₃ = T₄` at `z₀ = (x; p, p, p, p'; q, q, q, q', q', q')` in the four
   coordinates `x₄, x₁₄, x₂₄, x₃₄` gives `n₅ + n₆ = 0`, `h₁ = n₅ m₅`, `h₂ = n₅ m₆ = n₆ m₅`,
   `h₃ = n₆ m₆`. With `h₁ + h₂ + h₃ = 0` this forces `h₂ = h₃ = 0`, contradicting `G 2 ≠ 0`.
   Order reversal `Symmetry.gen 2` handles `G 0 ≠ 0`.
4. **Unconditional beta gradient reduction (`zeroGrad_or_purePair_of_constantExit`)**:
   Combined with `O2ResidualWeightedBetaMixed.false_of_mixed_lowerGrad`, every irreducible
   multiaffine GA rule with `7 ∈ R.vars`, constant exit `y₀`, `HasLowerPivotNonzero R`, and
   `HasDoublySingularUpperPivot R y₀` either satisfies `HasConstantExitZeroGrad R y₀` OR has a
   nonzero pure-pair lower gradient `(0, 0, 0; u, w, v)` (the remaining §34 leaf).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ResidualWeightedBetaSingleton

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2ResidualPivot
open IntegrableSystems.CubeType.O2ResidualJacobianRational
open IntegrableSystems.CubeType.O2ResidualWeightedDivisor
open IntegrableSystems.CubeType.O2ResidualWeightedCube
open IntegrableSystems.CubeType.O2ResidualWeightedNormal
open IntegrableSystems.CubeType.O2ResidualWeightedBetaLead
open IntegrableSystems.CubeType.O2ResidualWeightedBetaMixed
open IntegrableSystems.CubeType.O2ConjSInfra
open IntegrableSystems.CubeType.ReversalTransport

noncomputable section

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- Pure singleton lower gradient: pair layer vanishes, singleton layer is nonzero. -/
def IsPureSingletonGrad {L : Type*} [Zero L] (G : Fin 6 → L) : Prop :=
  (G 0 ≠ 0 ∨ G 1 ≠ 0 ∨ G 2 ≠ 0) ∧ G 3 = 0 ∧ G 4 = 0 ∧ G 5 = 0

/-- Pure pair lower gradient: singleton layer vanishes, pair layer is nonzero. -/
def IsPurePairGrad {L : Type*} [Zero L] (G : Fin 6 → L) : Prop :=
  G 0 = 0 ∧ G 1 = 0 ∧ G 2 = 0 ∧ (G 3 ≠ 0 ∨ G 4 ≠ 0 ∨ G 5 ≠ 0)

/-! ## 1. The 5-variable `M₃` slice and unconditional dominance of `(p, q, q', r')` and `(p', q', r')` -/

section M3Slice

variable {K : Type*} [Field K]

/-- Coordinate map `Fin 7 → MvPolynomial (Fin 5) K` for the `M₃` slice `(x; p, p, p'; q, q', q')`
in variables `(x, p, p', q, q') : Fin 5`. -/
def m3Vec : Fin 7 → MvPolynomial (Fin 5) K :=
  ![X 0, X 1, X 1, X 2, X 3, X 4, X 4]

/-- Specialization map `MvPolynomial (Fin 5) K →ₐ[K] MvPolynomial (Fin 3) K` sending
`(x, p, p', q, q') ↦ (x, p, p, q, q)`. -/
def m3ToLvl : MvPolynomial (Fin 5) K →ₐ[K] MvPolynomial (Fin 3) K :=
  aeval (![X 0, X 1, X 1, X 2, X 2] : Fin 5 → MvPolynomial (Fin 3) K)

/-- `M₃`-restricted lower pivot `A_M3(x, p, p', q, q')`. -/
def m3A (R : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 5) K :=
  aeval m3Vec (pivot7Free R)

/-- `M₃`-restricted lower constant term `B_M3(x, p, p', q, q')`. -/
def m3B (R : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 5) K :=
  aeval m3Vec (const7Free R)

/-- `M₃`-restricted exit residual `F_M3 = B_M3 + y₀ A_M3 = (evalAtExit R y₀)|_{M₃}`. -/
def m3Exit (R : MvPolynomial (Fin 8) K) (y₀ : K) : MvPolynomial (Fin 5) K :=
  m3B R + C y₀ * m3A R

/-- Level-restricted lower pivot `A_lvl(x, p, q) = pivot7Free R (x; p, p, p; q, q, q)`. -/
def lvlA (R : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 3) K :=
  aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] : Fin 7 → MvPolynomial (Fin 3) K) (pivot7Free R)

/-- Generic 5-variable coordinates `(x, p, p', q, q')` in `RatFn (Fin 5) K`. -/
def g5 (i : Fin 5) : RatFn (Fin 5) K :=
  algebraMap (MvPolynomial (Fin 5) K) (RatFn (Fin 5) K) (X i)

/-- The solved `M₃` value `r' = -B_M3 / A_M3` in `RatFn (Fin 5) K`. -/
def m3Solve (R : MvPolynomial (Fin 8) K) : RatFn (Fin 5) K :=
  -algebraMap (MvPolynomial (Fin 5) K) (RatFn (Fin 5) K) (m3B R) /
    algebraMap (MvPolynomial (Fin 5) K) (RatFn (Fin 5) K) (m3A R)

theorem m3ToLvl_m3A (R : MvPolynomial (Fin 8) K) : m3ToLvl (m3A R) = lvlA R := by
  unfold m3ToLvl m3A lvlA
  have hcomp : (aeval (![X 0, X 1, X 1, X 2, X 2] : Fin 5 → MvPolynomial (Fin 3) K)).comp
      (aeval (m3Vec (K := K))) =
      aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] : Fin 7 → MvPolynomial (Fin 3) K) := by
    apply MvPolynomial.algHom_ext
    intro i; fin_cases i <;> simp [m3Vec]
  exact AlgHom.congr_fun hcomp (pivot7Free R)

theorem lvlA_ne_zero {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (hLP : HasLowerPivotNonzero R) :
    lvlA R ≠ 0 := by
  intro h0
  have hpiv := eval_lowerLevel7_pivot7Free_ne_zero hR hLP
  have hev : MvPolynomial.eval (lowerLevel7 (genX (K := K)) genP genQ)
      (MvPolynomial.map (algebraMap K (RatFn (Fin 3) K)) (pivot7Free R)) =
      genCoeff (lvlA R) := by
    have hhom : (MvPolynomial.eval (lowerLevel7 (genX (K := K)) genP genQ)).comp
        (MvPolynomial.map (algebraMap K (RatFn (Fin 3) K))) =
        (algebraMap (MvPolynomial (Fin 3) K) (RatFn (Fin 3) K)).comp
          (aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] : Fin 7 → MvPolynomial (Fin 3) K)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.map_C, eval_C, aeval_C]
        exact IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 3) K) (RatFn (Fin 3) K) c
      · intro i; fin_cases i <;> simp [lowerLevel7, genX, genP, genQ]
    exact RingHom.congr_fun hhom (pivot7Free R)
  rw [hev, h0, genCoeff, map_zero] at hpiv
  exact hpiv rfl

theorem m3A_ne_zero {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (hLP : HasLowerPivotNonzero R) :
    m3A R ≠ 0 := fun h0 ↦
  lvlA_ne_zero hR hLP (by rw [← m3ToLvl_m3A, h0, map_zero])

/-- 8-coordinate `M₃` slice `(x; p, p, p'; q, q', q'; 0)` in `MvPolynomial (Fin 5) K`. -/
def m3Vec8 : Fin 8 → MvPolynomial (Fin 5) K :=
  ![X 0, X 1, X 1, X 2, X 3, X 4, X 4, 0]

theorem m3Exit_eq_aeval_evalAtExit {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (y₀ : K) :
    m3Exit R y₀ = aeval (m3Vec8 (K := K)) (evalAtExit R y₀) := by
  unfold m3Exit m3B m3A
  rw [evalAtExit_eq_linear hR y₀, map_add, map_mul, aeval_C, MvPolynomial.algebraMap_eq,
    aeval_rename, aeval_rename]
  have hcomp : m3Vec8 (K := K) ∘ Fin.castSucc = m3Vec := by
    funext i; fin_cases i <;> rfl
  rw [hcomp]
  ring

theorem m3ToLvl_m3Exit {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) {y₀ : K}
    (hCE : rename levelMap (evalAtExit R y₀) = 0) :
    m3ToLvl (m3Exit R y₀) = 0 := by
  rw [m3Exit_eq_aeval_evalAtExit hR y₀]
  have h3 : m3ToLvl (aeval (m3Vec8 (K := K)) (evalAtExit R y₀)) =
      aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2, 0] : Fin 8 → MvPolynomial (Fin 3) K)
        (evalAtExit R y₀) := by
    have hcomp : (m3ToLvl (K := K)).comp (aeval m3Vec8) =
        aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2, 0] : Fin 8 → MvPolynomial (Fin 3) K) := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i <;> simp [m3ToLvl, m3Vec8]
    exact AlgHom.congr_fun hcomp (evalAtExit R y₀)
  rw [h3]
  have hev := (eval_genLower8_eq_zero_iff (notMem_vars_evalAtExit R y₀)).mpr hCE
  have hgen : MvPolynomial.eval (genLower8 (K := K))
      (MvPolynomial.map (algebraMap K (RatFn (Fin 3) K)) (evalAtExit R y₀)) =
      genCoeff (aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2, 0] : Fin 8 → MvPolynomial (Fin 3) K)
        (evalAtExit R y₀)) := by
    have hhom : (MvPolynomial.eval (genLower8 (K := K))).comp
        (MvPolynomial.map (algebraMap K (RatFn (Fin 3) K))) =
        (algebraMap (MvPolynomial (Fin 3) K) (RatFn (Fin 3) K)).comp
          (aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2, 0] : Fin 8 → MvPolynomial (Fin 3) K)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.map_C, eval_C, aeval_C]
        exact IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 3) K) (RatFn (Fin 3) K) c
      · intro i; fin_cases i <;> simp [genLower8, lowerLevel7, genX, genP, genQ]
    exact RingHom.congr_fun hhom (evalAtExit R y₀)
  rw [hgen] at hev
  exact (IsFractionRing.injective (MvPolynomial (Fin 3) K) (RatFn (Fin 3) K))
    (by simpa [genCoeff] using hev)

/-- Chain rule for `pderiv 2` (`p'`) and `pderiv 1` (`p`) on `aeval m3Vec8 Q`. -/
private theorem pderiv_two_m3 (Q : MvPolynomial (Fin 8) K) :
    pderiv 2 (aeval (m3Vec8 (K := K)) Q) =
      aeval (m3Vec8 (K := K)) (pderiv 3 Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, pderiv_mul, hp, pderiv_X]
    fin_cases j <;> simp [m3Vec8]

private theorem pderiv_one_m3 (Q : MvPolynomial (Fin 8) K) :
    pderiv 1 (aeval (m3Vec8 (K := K)) Q) =
      aeval (m3Vec8 (K := K)) (pderiv 1 Q + pderiv 2 Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, pderiv_mul, hp, pderiv_X]
    fin_cases j <;> simp [m3Vec8] <;> ring

private theorem genCoeff_m3ToLvl_aeval (Q : MvPolynomial (Fin 8) K) :
    algebraMap (MvPolynomial (Fin 3) K) (RatFn (Fin 3) K) (m3ToLvl (aeval (m3Vec8 (K := K)) Q)) =
      MvPolynomial.eval (genLower8 (K := K))
        (MvPolynomial.map (algebraMap K (RatFn (Fin 3) K)) Q) := by
  have hhom : (algebraMap (MvPolynomial (Fin 3) K) (RatFn (Fin 3) K)).comp
      ((m3ToLvl (K := K)).comp (aeval m3Vec8)).toRingHom =
      (MvPolynomial.eval (genLower8 (K := K))).comp
        (MvPolynomial.map (algebraMap K (RatFn (Fin 3) K))) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.comp_apply, aeval_C, AlgHom.commutes, MvPolynomial.map_C, eval_C]
      exact (IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 3) K) (RatFn (Fin 3) K) c).symm
    · intro i
      fin_cases i <;> simp [m3ToLvl, m3Vec8, genLower8, lowerLevel7, genX, genP, genQ]
  exact RingHom.congr_fun hhom Q

/-- Cleared `p'`-derivative of `r' = -B_M3 / A_M3` is nonzero whenever `lowerGrad R y₀ 2 ≠ 0`. -/
theorem m3_pderiv2_num_ne_zero {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) {y₀ : K}
    (hLP : HasLowerPivotNonzero R) (hCE : rename levelMap (evalAtExit R y₀) = 0)
    (hc : lowerGrad R y₀ 2 ≠ 0) :
    m3A R * pderiv 2 (-m3B R) - (-m3B R) * pderiv 2 (m3A R) ≠ 0 := by
  intro h0
  have hid : m3A R * pderiv 2 (-m3B R) - (-m3B R) * pderiv 2 (m3A R) =
      -m3A R * pderiv 2 (m3Exit R y₀) + m3Exit R y₀ * pderiv 2 (m3A R) := by
    simp only [m3Exit, map_add, map_neg, pderiv_C_mul]; ring
  rw [hid] at h0
  have h1 := congrArg (fun P ↦ algebraMap (MvPolynomial (Fin 3) K) (RatFn (Fin 3) K) (m3ToLvl P)) h0
  simp only [map_add, map_neg, map_mul, map_zero, m3ToLvl_m3A, m3ToLvl_m3Exit hR hCE,
    zero_mul, add_zero] at h1
  rw [m3Exit_eq_aeval_evalAtExit hR y₀, pderiv_two_m3, genCoeff_m3ToLvl_aeval] at h1
  have hA_ne : algebraMap (MvPolynomial (Fin 3) K) (RatFn (Fin 3) K) (lvlA R) ≠ 0 := fun hz ↦
    lvlA_ne_zero hR hLP ((IsFractionRing.injective (MvPolynomial (Fin 3) K) (RatFn (Fin 3) K))
      (by simpa [genCoeff] using hz))
  have hpd3_0 : MvPolynomial.eval (genLower8 (K := K))
      (MvPolynomial.map (algebraMap K (RatFn (Fin 3) K)) (pderiv 3 (evalAtExit R y₀))) = 0 :=
    (mul_eq_zero.mp (neg_eq_zero.mp (by simpa using h1))).resolve_left hA_ne
  apply hc
  unfold lowerGrad
  change -MvPolynomial.eval (genLower8 (K := K))
      (MvPolynomial.map (algebraMap K (RatFn (Fin 3) K)) (pderiv 3 (evalAtExit R y₀))) /
    genLowerPivot R = 0
  rw [hpd3_0, neg_zero, zero_div]

/-- Cleared `p`-derivative of `r' = -B_M3 / A_M3` is nonzero whenever `lowerGrad R y₀ 2 ≠ 0`
(since `G 0 + G 1 = -G 2 ≠ 0`). -/
theorem m3_pderiv1_num_ne_zero {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) {y₀ : K}
    (hLP : HasLowerPivotNonzero R) (hCE : rename levelMap (evalAtExit R y₀) = 0)
    (hc : lowerGrad R y₀ 2 ≠ 0) :
    m3A R * pderiv 1 (-m3B R) - (-m3B R) * pderiv 1 (m3A R) ≠ 0 := by
  intro h0
  have hid : m3A R * pderiv 1 (-m3B R) - (-m3B R) * pderiv 1 (m3A R) =
      -m3A R * pderiv 1 (m3Exit R y₀) + m3Exit R y₀ * pderiv 1 (m3A R) := by
    simp only [m3Exit, map_add, map_neg, pderiv_C_mul]; ring
  rw [hid] at h0
  have h1 := congrArg (fun P ↦ algebraMap (MvPolynomial (Fin 3) K) (RatFn (Fin 3) K) (m3ToLvl P)) h0
  simp only [map_add, map_neg, map_mul, map_zero, m3ToLvl_m3A, m3ToLvl_m3Exit hR hCE,
    zero_mul, add_zero] at h1
  rw [m3Exit_eq_aeval_evalAtExit hR y₀, pderiv_one_m3, genCoeff_m3ToLvl_aeval, map_add, map_add] at h1
  have hA_ne : algebraMap (MvPolynomial (Fin 3) K) (RatFn (Fin 3) K) (lvlA R) ≠ 0 := fun hz ↦
    lvlA_ne_zero hR hLP ((IsFractionRing.injective (MvPolynomial (Fin 3) K) (RatFn (Fin 3) K))
      (by simpa [genCoeff] using hz))
  have hpd12_0 : MvPolynomial.eval (genLower8 (K := K))
        (MvPolynomial.map (algebraMap K (RatFn (Fin 3) K)) (pderiv 1 (evalAtExit R y₀))) +
      MvPolynomial.eval (genLower8 (K := K))
        (MvPolynomial.map (algebraMap K (RatFn (Fin 3) K)) (pderiv 2 (evalAtExit R y₀))) = 0 :=
    (mul_eq_zero.mp (neg_eq_zero.mp (by simpa using h1))).resolve_left hA_ne
  have hs1 := lowerGrad_singleton_sum hCE
  have hg01 : lowerGrad R y₀ 0 + lowerGrad R y₀ 1 = 0 := by
    unfold lowerGrad
    change -MvPolynomial.eval genLower8 (MvPolynomial.map _ (pderiv 1 (evalAtExit R y₀))) /
          genLowerPivot R +
        -MvPolynomial.eval genLower8 (MvPolynomial.map _ (pderiv 2 (evalAtExit R y₀))) /
          genLowerPivot R = 0
    rw [← add_div]
    have hnum : -(MvPolynomial.eval (genLower8 (K := K))
          (MvPolynomial.map (algebraMap K (RatFn (Fin 3) K)) (pderiv 1 (evalAtExit R y₀)))) +
        -(MvPolynomial.eval (genLower8 (K := K))
          (MvPolynomial.map (algebraMap K (RatFn (Fin 3) K)) (pderiv 2 (evalAtExit R y₀)))) = 0 := by
      linear_combination -hpd12_0
    rw [hnum, zero_div]
  exact hc (by linear_combination hs1 - hg01)

/-- Helper: if `ratJacobianDet N q e ≠ 0` and `q ≠ 0` over a field `K`, then `aeval (fun i ↦ N i / q)`
into `RatFn (Fin m) K` is injective. -/
private theorem aeval_rat_injective_of_det_ne_zero {n m : ℕ}
    (N : Fin n → MvPolynomial (Fin m) K) (q : MvPolynomial (Fin m) K)
    (e : Fin n → Fin m) (he : Function.Injective e)
    (hq : q ≠ 0) (hD : ratJacobianDet N q e ≠ 0) :
    Function.Injective
      (aeval (fun i : Fin n ↦
        algebraMap (MvPolynomial (Fin m) K) (RatFn (Fin m) K) (N i) /
          algebraMap (MvPolynomial (Fin m) K) (RatFn (Fin m) K) q) :
        MvPolynomial (Fin n) K →ₐ[K] RatFn (Fin m) K) := by
  set D := ratJacobianDet N q e
  have hqD : q * D ≠ 0 := mul_ne_zero hq hD
  have hflat : (ratLocMapHom N (dvd_mul_right q D)).Flat :=
    ringHom_flat_ratLocMapHom N q e he
  have hnt : Nontrivial (Localization.Away (q * D)) := by
    refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := IsLocalization.exists_of_eq
      (M := Submonoid.powers (q * D)) (by simpa using h10 :
        algebraMap (MvPolynomial (Fin m) K) (Localization.Away (q * D)) 1 =
          algebraMap (MvPolynomial (Fin m) K) (Localization.Away (q * D)) 0)
    exact pow_ne_zero k hqD (by simpa using hk)
  have hinj_loc : Function.Injective (ratLocMapHom N (dvd_mul_right q D)) :=
    injective_of_flat _ hflat
  have hu_qD : IsUnit (algebraMap (MvPolynomial (Fin m) K) (RatFn (Fin m) K) (q * D)) :=
    isUnit_iff_ne_zero.mpr (fun h0 ↦ hqD
      ((IsFractionRing.injective (MvPolynomial (Fin m) K) (RatFn (Fin m) K)) (by simpa using h0)))
  let ι : Localization.Away (q * D) →+* RatFn (Fin m) K :=
    IsLocalization.Away.lift (q * D) hu_qD
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, hax⟩ := IsLocalization.surj (Submonoid.powers (q * D)) x
    have ha0 : a = 0 := by
      have h1 := congrArg ι hax
      rw [map_mul, hx, zero_mul, IsLocalization.Away.lift_eq] at h1
      exact (IsFractionRing.injective (MvPolynomial (Fin m) K) (RatFn (Fin m) K))
        (by simpa using h1.symm)
    rw [ha0, map_zero] at hax
    have hu : IsUnit (algebraMap (MvPolynomial (Fin m) K) (Localization.Away (q * D)) ((q * D) ^ k)) :=
      IsLocalization.map_units (Localization.Away (q * D))
        (⟨(q * D) ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers (q * D))
    exact hu.mul_left_eq_zero.mp hax
  have hcomp : ι.comp (ratLocMapHom N (dvd_mul_right q D)) =
      (aeval (fun i : Fin n ↦
        algebraMap (MvPolynomial (Fin m) K) (RatFn (Fin m) K) (N i) /
          algebraMap (MvPolynomial (Fin m) K) (RatFn (Fin m) K) q)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        ratLocMapHom, ratLocHom_C, aeval_C]
      rw [IsLocalization.Away.lift_eq]
      exact (IsScalarTower.algebraMap_apply K (MvPolynomial (Fin m) K) (RatFn (Fin m) K) c).symm
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
      have hqF : algebraMap (MvPolynomial (Fin m) K) (RatFn (Fin m) K) q ≠ 0 := fun h0 ↦
        hq ((IsFractionRing.injective (MvPolynomial (Fin m) K) (RatFn (Fin m) K)) (by simpa using h0))
      rw [eq_div_iff hqF]
      have h1 := congrArg ι (ratLocHom_X_mul_q N (dvd_mul_right q D) (Localization.Away (q * D)) i)
      rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at h1
      exact h1
  have hcomp_inj : Function.Injective (ι.comp (ratLocMapHom N (dvd_mul_right q D))) :=
    hι_inj.comp hinj_loc
  rw [hcomp] at hcomp_inj
  exact hcomp_inj

/-- **Unconditional dominance of `(p, q, q', r')`**: `aeval ![g5 1, g5 3, g5 4, m3Solve R]` is
injective whenever `lowerGrad R y₀ 2 ≠ 0`. -/
theorem aeval_p_q_q'_r'_injective {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) {y₀ : K}
    (hLP : HasLowerPivotNonzero R) (hCE : rename levelMap (evalAtExit R y₀) = 0)
    (hc : lowerGrad R y₀ 2 ≠ 0) :
    Function.Injective
      (aeval (![g5 1, g5 3, g5 4, m3Solve R] : Fin 4 → RatFn (Fin 5) K) :
        MvPolynomial (Fin 4) K →ₐ[K] RatFn (Fin 5) K) := by
  let q := m3A R
  let N : Fin 4 → MvPolynomial (Fin 5) K := ![q * X 1, q * X 3, q * X 4, -m3B R]
  let e : Fin 4 → Fin 5 := ![1, 3, 4, 2]
  have he : Function.Injective e := by decide
  have hq : q ≠ 0 := m3A_ne_zero hR hLP
  have hD : ratJacobianDet N q e ≠ 0 := by
    have hdet : ratJacobianDet N q e =
        q ^ 6 * (q * pderiv 2 (-m3B R) - (-m3B R) * pderiv 2 q) := by
      unfold ratJacobianDet
      have h0 : ∀ v : Fin 5, q * pderiv v (q * X 1) - q * X 1 * pderiv v q =
          if v = 1 then q ^ 2 else 0 := fun v ↦ by
        rw [pderiv_mul, pderiv_X]; fin_cases v <;> simp <;> ring
      have h1 : ∀ v : Fin 5, q * pderiv v (q * X 3) - q * X 3 * pderiv v q =
          if v = 3 then q ^ 2 else 0 := fun v ↦ by
        rw [pderiv_mul, pderiv_X]; fin_cases v <;> simp <;> ring
      have h2 : ∀ v : Fin 5, q * pderiv v (q * X 4) - q * X 4 * pderiv v q =
          if v = 4 then q ^ 2 else 0 := fun v ↦ by
        rw [pderiv_mul, pderiv_X]; fin_cases v <;> simp <;> ring
      have hlow_tri : (Matrix.of (fun i j : Fin 4 ↦
          q * pderiv (e j) (N i) - N i * pderiv (e j) q)).transpose.BlockTriangular id := by
        intro i j hij
        simp only [Matrix.transpose_apply, Matrix.of_apply]
        match j with
        | 0 =>
          have hi : i ≠ 0 := ne_of_gt hij
          have hei : e i ≠ 1 := fun eq ↦ hi (he (by simpa [e] using eq))
          change q * pderiv (e i) (q * X 1) - q * X 1 * pderiv (e i) q = 0
          rw [h0, ite_eq_right hei]
        | 1 =>
          have hi : i ≠ 1 := ne_of_gt hij
          have hei : e i ≠ 3 := fun eq ↦ hi (he (by simpa [e] using eq))
          change q * pderiv (e i) (q * X 3) - q * X 3 * pderiv (e i) q = 0
          rw [h1, ite_eq_right hei]
        | 2 =>
          have hi : i ≠ 2 := ne_of_gt hij
          have hei : e i ≠ 4 := fun eq ↦ hi (he (by simpa [e] using eq))
          change q * pderiv (e i) (q * X 4) - q * X 4 * pderiv (e i) q = 0
          rw [h2, ite_eq_right hei]
        | 3 => exact absurd hij (not_lt.mpr (Fin.le_last i))
      rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hlow_tri, Fin.prod_univ_four]
      simp only [Matrix.transpose_apply, Matrix.of_apply, N, e, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, h0, h1, h2, ↓reduceIte]
      ring
    rw [hdet]
    exact mul_ne_zero (pow_ne_zero 6 hq) (m3_pderiv2_num_ne_zero hR hLP hCE hc)
  have hinj := aeval_rat_injective_of_det_ne_zero N q e he hq hD
  have hvec : (fun i : Fin 4 ↦
      algebraMap (MvPolynomial (Fin 5) K) (RatFn (Fin 5) K) (N i) /
        algebraMap (MvPolynomial (Fin 5) K) (RatFn (Fin 5) K) q) =
      ![g5 1, g5 3, g5 4, m3Solve R] := by
    have hqF : algebraMap (MvPolynomial (Fin 5) K) (RatFn (Fin 5) K) q ≠ 0 := fun h0 ↦
      hq ((IsFractionRing.injective (MvPolynomial (Fin 5) K) (RatFn (Fin 5) K)) (by simpa using h0))
    funext i
    fin_cases i
    · simp [N, g5, map_mul, mul_div_cancel_left₀ _ hqF]
    · simp [N, g5, map_mul, mul_div_cancel_left₀ _ hqF]
    · simp [N, g5, map_mul, mul_div_cancel_left₀ _ hqF]
    · simp [N, m3Solve, q, map_neg]
  rwa [hvec] at hinj

/-- **Unconditional dominance of `(p', q', r')`**: `aeval ![g5 2, g5 4, m3Solve R]` is injective
whenever `lowerGrad R y₀ 2 ≠ 0` (via `∂_p r'|_Λ = G 0 + G 1 = -G 2 ≠ 0`). -/
theorem aeval_p'_q'_r'_injective {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) {y₀ : K}
    (hLP : HasLowerPivotNonzero R) (hCE : rename levelMap (evalAtExit R y₀) = 0)
    (hc : lowerGrad R y₀ 2 ≠ 0) :
    Function.Injective
      (aeval (![g5 2, g5 4, m3Solve R] : Fin 3 → RatFn (Fin 5) K) :
        MvPolynomial (Fin 3) K →ₐ[K] RatFn (Fin 5) K) := by
  let q := m3A R
  let N : Fin 3 → MvPolynomial (Fin 5) K := ![q * X 2, q * X 4, -m3B R]
  let e : Fin 3 → Fin 5 := ![2, 4, 1]
  have he : Function.Injective e := by decide
  have hq : q ≠ 0 := m3A_ne_zero hR hLP
  have hD : ratJacobianDet N q e ≠ 0 := by
    have hdet : ratJacobianDet N q e =
        q ^ 4 * (q * pderiv 1 (-m3B R) - (-m3B R) * pderiv 1 q) := by
      unfold ratJacobianDet
      rw [Matrix.det_fin_three]
      have h0 : ∀ v : Fin 5, q * pderiv v (q * X 2) - q * X 2 * pderiv v q =
          if v = 2 then q ^ 2 else 0 := fun v ↦ by
        rw [pderiv_mul, pderiv_X]; fin_cases v <;> simp <;> ring
      have h1 : ∀ v : Fin 5, q * pderiv v (q * X 4) - q * X 4 * pderiv v q =
          if v = 4 then q ^ 2 else 0 := fun v ↦ by
        rw [pderiv_mul, pderiv_X]; fin_cases v <;> simp <;> ring
      simp only [Matrix.of_apply, N, e, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, h0, h1]
      simp only [Fin.reduceEq, ↓reduceIte]
      ring
    rw [hdet]
    exact mul_ne_zero (pow_ne_zero 4 hq) (m3_pderiv1_num_ne_zero hR hLP hCE hc)
  have hinj := aeval_rat_injective_of_det_ne_zero N q e he hq hD
  have hvec : (fun i : Fin 3 ↦
      algebraMap (MvPolynomial (Fin 5) K) (RatFn (Fin 5) K) (N i) /
        algebraMap (MvPolynomial (Fin 5) K) (RatFn (Fin 5) K) q) =
      ![g5 2, g5 4, m3Solve R] := by
    have hqF : algebraMap (MvPolynomial (Fin 5) K) (RatFn (Fin 5) K) q ≠ 0 := fun h0 ↦
      hq ((IsFractionRing.injective (MvPolynomial (Fin 5) K) (RatFn (Fin 5) K)) (by simpa using h0))
    funext i
    fin_cases i
    · simp [N, g5, map_mul, mul_div_cancel_left₀ _ hqF]
    · simp [N, g5, map_mul, mul_div_cancel_left₀ _ hqF]
    · simp [N, m3Solve, q, map_neg]
  rwa [hvec] at hinj

/-- **Unconditional `(b2)`**: `A(p'; q', q', q'; r', r', r') ≠ 0` in `RatFn (Fin 5) K`. -/
theorem up4_pivot_ne_zero {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) {y₀ : K}
    (hLP : HasLowerPivotNonzero R) (hCE : rename levelMap (evalAtExit R y₀) = 0)
    (hc : lowerGrad R y₀ 2 ≠ 0) :
    aeval (![g5 2, g5 4, g5 4, g5 4, m3Solve R, m3Solve R, m3Solve R] : Fin 7 → RatFn (Fin 5) K)
      (pivot7Free R) ≠ 0 := by
  have hcomp : aeval (![g5 2, g5 4, g5 4, g5 4, m3Solve R, m3Solve R, m3Solve R] :
        Fin 7 → RatFn (Fin 5) K) (pivot7Free R) =
      aeval (![g5 2, g5 4, m3Solve R] : Fin 3 → RatFn (Fin 5) K) (lvlA R) := by
    unfold lvlA
    have h1 : (aeval (![g5 2, g5 4, m3Solve R] : Fin 3 → RatFn (Fin 5) K)).comp
        (aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] : Fin 7 → MvPolynomial (Fin 3) K)) =
        aeval (![g5 2, g5 4, g5 4, g5 4, m3Solve R, m3Solve R, m3Solve R] : Fin 7 → RatFn (Fin 5) K) := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i <;> simp
    exact (AlgHom.congr_fun h1 (pivot7Free R)).symm
  rw [hcomp]
  intro h0
  exact lvlA_ne_zero hR hLP (aeval_p'_q'_r'_injective hR hLP hCE hc (by simpa using h0))

end M3Slice

/-! ## 2. Unconditional regularity of `up-1,2,3` (Lemma 33.1) and first-order exclusion (Lemma 42.2) -/

section SingletonExclusion

variable {K : Type*} [Field K] [CharZero K]

/-- The 11-coordinate base point `z₀ = (x; p, p, p, p'; q, q, q, q', q', q')` in `RatFn (Fin 5) K`. -/
def z0Vec : Fin 11 → RatFn (Fin 5) K :=
  ![g5 0, g5 1, g5 1, g5 1, g5 2, g5 3, g5 3, g5 4, g5 3, g5 4, g5 4]

/-- One-variable formal perturbation `z₀ + ε · e_k` in `PowerSeries (RatFn (Fin 5) K)`. -/
def z0Pert (k : Fin 11) : Fin 11 → PowerSeries (RatFn (Fin 5) K) :=
  fun j ↦ PowerSeries.C (z0Vec j) + if j = k then PowerSeries.X else 0

omit [CharZero K] in
/-- Helper: constant term of `aeval (z0Pert k) P` is `aeval z0Vec P`. -/
private theorem coeff0_aeval_z0Pert (k : Fin 11) (P : MvPolynomial (Fin 11) K) :
    PowerSeries.coeff 0 (aeval (z0Pert (K := K) k) P) = aeval (z0Vec (K := K)) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, aeval_C, IsScalarTower.algebraMap_apply K (RatFn (Fin 5) K) (PowerSeries _)]
    exact PowerSeries.coeff_zero_C _
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, aeval_X, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, hp, map_mul, aeval_X]
    congr 1
    unfold z0Pert
    by_cases h : j = k <;> simp [h]

omit [CharZero K] in
/-- Helper: order-1 coefficient of `aeval (z0Pert k) P` is `aeval z0Vec (pderiv k P)`. -/
private theorem coeff1_aeval_z0Pert (k : Fin 11) (P : MvPolynomial (Fin 11) K) :
    PowerSeries.coeff 1 (aeval (z0Pert (K := K) k) P) = aeval (z0Vec (K := K)) (pderiv k P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, pderiv_C, map_zero,
      IsScalarTower.algebraMap_apply K (RatFn (Fin 5) K) (PowerSeries _)]
    change PowerSeries.coeff 1 (PowerSeries.C (algebraMap K (RatFn (Fin 5) K) c)) = 0
    rw [PowerSeries.coeff_C, ite_eq_right one_ne_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul (aeval (z0Pert k)), aeval_X, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, coeff0_aeval_z0Pert, hp, pderiv_mul, pderiv_X,
      map_add (aeval z0Vec), map_mul (aeval z0Vec), map_mul (aeval z0Vec), aeval_X]
    have hj0 : PowerSeries.coeff 0 (z0Pert (K := K) k j) = z0Vec j := by
      unfold z0Pert; by_cases h : j = k <;> simp [h]
    have hj1 : PowerSeries.coeff 1 (z0Pert (K := K) k j) = if j = k then 1 else 0 := by
      unfold z0Pert; by_cases h : j = k <;> simp [h]
    rw [hj0, hj1]
    by_cases h : j = k
    · subst h; simp [add_comm]
    · simp [h]

/-- Helper: evaluation of `lowerA ℓ` at `z0Vec` is nonzero for all `ℓ : Fin 4`. -/
private theorem eval_z0Vec_lowerA_ne_zero {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hLP : HasLowerPivotNonzero R) (ℓ : Fin 4) :
    aeval (z0Vec (K := K)) (lowerA (evalP R) ℓ) ≠ 0 := by
  rw [lowerA_eq_rename hR ℓ, aeval_rename]
  have hpos : ∀ ℓ : Fin 4, ℓ ≠ 0 →
      aeval (z0Vec (K := K) ∘ lowerFaceMap ℓ) (pivot7Free R) ≠ 0 := fun ℓ hℓ ↦ by
    have hcomp_vec : z0Vec (K := K) ∘ lowerFaceMap ℓ =
        ![g5 0, g5 1, g5 1, g5 2, g5 3, g5 4, g5 4] := by
      funext i
      fin_cases ℓ
      · exact absurd rfl hℓ
      all_goals fin_cases i <;> rfl
    rw [hcomp_vec]
    have hcomp : aeval (![g5 0, g5 1, g5 1, g5 2, g5 3, g5 4, g5 4] : Fin 7 → RatFn (Fin 5) K)
        (pivot7Free R) = algebraMap (MvPolynomial (Fin 5) K) (RatFn (Fin 5) K) (m3A R) := by
      unfold m3A
      have h1 : (algebraMap (MvPolynomial (Fin 5) K) (RatFn (Fin 5) K)).comp
          (aeval (R := K) (m3Vec (K := K))).toRingHom =
          (aeval (![g5 0, g5 1, g5 1, g5 2, g5 3, g5 4, g5 4] : Fin 7 → RatFn (Fin 5) K)).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
          exact (IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 5) K) (RatFn (Fin 5) K) c).symm
        · intro i; fin_cases i <;> simp [m3Vec, g5]
      exact (RingHom.congr_fun h1 (pivot7Free R)).symm
    rw [hcomp]
    intro h0
    exact m3A_ne_zero hR hLP
      ((IsFractionRing.injective (MvPolynomial (Fin 5) K) (RatFn (Fin 5) K)) (by simpa using h0))
  by_cases hℓ : ℓ = 0
  · subst hℓ
    have hcomp : aeval (z0Vec (K := K) ∘ lowerFaceMap 0) (pivot7Free R) =
        algebraMap (MvPolynomial (Fin 5) K) (RatFn (Fin 5) K)
          (rename (![0, 1, 3] : Fin 3 → Fin 5) (lvlA R)) := by
      unfold lvlA
      have h1 : (algebraMap (MvPolynomial (Fin 5) K) (RatFn (Fin 5) K)).comp
          ((rename (![0, 1, 3] : Fin 3 → Fin 5)).comp
            (aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] : Fin 7 → MvPolynomial (Fin 3) K))).toRingHom =
          (aeval (z0Vec (K := K) ∘ lowerFaceMap 0)).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            AlgHom.comp_apply, aeval_C, AlgHom.commutes]
          exact (IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 5) K) (RatFn (Fin 5) K) c).symm
        · intro i; fin_cases i <;> simp [z0Vec, lowerFaceMap, g5]
      exact (RingHom.congr_fun h1 (pivot7Free R)).symm
    rw [hcomp]
    intro h0
    have hren0 : rename (![0, 1, 3] : Fin 3 → Fin 5) (lvlA R) = 0 :=
      (IsFractionRing.injective (MvPolynomial (Fin 5) K) (RatFn (Fin 5) K)) (by simpa using h0)
    exact lvlA_ne_zero hR hLP (rename_injective (![0, 1, 3] : Fin 3 → Fin 5) (by decide)
      (by simpa using hren0))
  · exact hpos ℓ hℓ

/-- Helper: solved lower values at `z0Vec` are `y₀` for `ℓ = 0` and `m3Solve R` for `ℓ = 1, 2, 3`. -/
private theorem eval_z0Vec_lowSolve {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) {y₀ : K}
    (hLP : HasLowerPivotNonzero R) (hCE : rename levelMap (evalAtExit R y₀) = 0) :
    -aeval (z0Vec (K := K)) (lowerB (evalP R) 0) /
        aeval (z0Vec (K := K)) (lowerA (evalP R) 0) = algebraMap K (RatFn (Fin 5) K) y₀ ∧
    (∀ ℓ : Fin 4, ℓ ≠ 0 →
      -aeval (z0Vec (K := K)) (lowerB (evalP R) ℓ) /
          aeval (z0Vec (K := K)) (lowerA (evalP R) ℓ) = m3Solve R) := by
  constructor
  · have hA0 := eval_z0Vec_lowerA_ne_zero hR hLP 0
    rw [div_eq_iff hA0]
    have hsum : aeval (z0Vec (K := K)) (lowerB (evalP R) 0 + C y₀ * lowerA (evalP R) 0) = 0 := by
      rw [lowerB_add_y0_mul_lowerA_eq hR y₀ 0, aeval_rename]
      have h0 : aeval (z0Vec (K := K) ∘ lowerFaceMap 0) (dropLast 7 (evalAtExit R y₀)) =
          algebraMap (MvPolynomial (Fin 5) K) (RatFn (Fin 5) K)
            (rename (![0, 1, 3] : Fin 3 → Fin 5) (m3ToLvl (m3Exit R y₀))) := by
        rw [m3Exit_eq_aeval_evalAtExit hR y₀]
        have hhom : (aeval (z0Vec (K := K) ∘ lowerFaceMap 0)).toRingHom.comp
            (dropLast 7).toRingHom =
            (algebraMap (MvPolynomial (Fin 5) K) (RatFn (Fin 5) K)).comp
              ((rename (![0, 1, 3] : Fin 3 → Fin 5)).comp
                ((m3ToLvl (K := K)).comp (aeval m3Vec8))).toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro c
            simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              AlgHom.comp_apply, dropLast, aeval_C, AlgHom.commutes]
            exact IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 5) K) (RatFn (Fin 5) K) c
          · intro i
            fin_cases i <;> (simp [dropLast, z0Vec, lowerFaceMap, m3ToLvl, m3Vec8, g5, Fin.snoc]; try rfl)
        exact RingHom.congr_fun hhom (evalAtExit R y₀)
      rw [h0, m3ToLvl_m3Exit hR hCE, map_zero, map_zero]
    rw [map_add, map_mul, aeval_C] at hsum
    linear_combination -hsum
  · intro ℓ hℓ
    have hB : aeval (z0Vec (K := K)) (lowerB (evalP R) ℓ) =
        algebraMap (MvPolynomial (Fin 5) K) (RatFn (Fin 5) K) (m3B R) := by
      rw [lowerB_eq_rename hR ℓ, aeval_rename, m3B]
      have h1 : (algebraMap (MvPolynomial (Fin 5) K) (RatFn (Fin 5) K)).comp
          (aeval (R := K) (m3Vec (K := K))).toRingHom =
          (aeval (z0Vec (K := K) ∘ lowerFaceMap ℓ)).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
          exact (IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 5) K) (RatFn (Fin 5) K) c).symm
        · intro i
          fin_cases ℓ
          · exact absurd rfl hℓ
          all_goals fin_cases i <;> simp [z0Vec, lowerFaceMap, m3Vec, g5]
      exact (RingHom.congr_fun h1 (const7Free R)).symm
    have hA : aeval (z0Vec (K := K)) (lowerA (evalP R) ℓ) =
        algebraMap (MvPolynomial (Fin 5) K) (RatFn (Fin 5) K) (m3A R) := by
      rw [lowerA_eq_rename hR ℓ, aeval_rename, m3A]
      have h1 : (algebraMap (MvPolynomial (Fin 5) K) (RatFn (Fin 5) K)).comp
          (aeval (R := K) (m3Vec (K := K))).toRingHom =
          (aeval (z0Vec (K := K) ∘ lowerFaceMap ℓ)).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
          exact (IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 5) K) (RatFn (Fin 5) K) c).symm
        · intro i
          fin_cases ℓ
          · exact absurd rfl hℓ
          all_goals fin_cases i <;> simp [z0Vec, lowerFaceMap, m3Vec, g5]
      exact (RingHom.congr_fun h1 (pivot7Free R)).symm
    rw [hB, hA, m3Solve]

omit [CharZero K] in
/-- Helper: `pivot7Free R` and `const7Free R` have degree `≤ 1` in coordinate `4`. -/
private theorem degreeOf4_pivot_const_le_one {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) :
    (pivot7Free R).degreeOf 4 ≤ 1 ∧ (const7Free R).degreeOf 4 ≤ 1 := by
  have h7c : (7 : Fin 8) ∉ (rename Fin.castSucc (const7Free R)).vars := fun hm ↦ by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
    exact Fin.castSucc_ne_last i hi
  constructor
  · have h7 : pderiv 7 R = rename Fin.castSucc (pivot7Free R) := by
      conv_lhs => rw [eq_X7_mul_pivot7Free_add_const7Free hR]
      have h7p : (7 : Fin 8) ∉ (rename Fin.castSucc (pivot7Free R)).vars := fun hm ↦ by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
        exact Fin.castSucc_ne_last i hi
      rw [map_add, pderiv_mul, pderiv_X_self, pderiv_eq_zero_of_notMem_vars h7p,
        pderiv_eq_zero_of_notMem_vars h7c]
      ring
    have hd := degreeOf_rename_of_injective (Fin.castSucc_injective 7) (4 : Fin 7) (p := pivot7Free R)
    rw [← h7] at hd
    rw [← hd]
    exact (aff_pderiv (7 : Fin 8) (aff_of_degreeOf_le (hR 4))).degreeOf_le
  · have hzs : zs 7 R = rename Fin.castSucc (const7Free R) := by
      conv_lhs => rw [eq_X7_mul_pivot7Free_add_const7Free hR]
      rw [map_add, map_mul, show zs (7 : Fin 8) (X 7 : MvPolynomial (Fin 8) K) = 0 by simp [zs],
        zero_mul, zero_add, zs_eq_self h7c]
    have hd := degreeOf_rename_of_injective (Fin.castSucc_injective 7) (4 : Fin 7) (p := const7Free R)
    rw [← hzs] at hd
    rw [← hd]
    exact (aff_zs (k := (4 : Fin 8)) (i := (7 : Fin 8)) (by decide)
      (aff_of_degreeOf_le (hR 4))).degreeOf_le

omit [CharZero K] in
/-- Helper: factorization of `pivot7Free R` and `const7Free R` along `m3In` when they vanish at `y₀`. -/
private theorem m3In_factor_of_vanish {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (y₀ : K)
    (hA_M3y0 : aeval (![X 0, X 1, X 1, X 2, C y₀, X 3, X 3] : Fin 7 → MvPolynomial (Fin 4) K)
      (pivot7Free R) = 0)
    (hB_M3y0 : aeval (![X 0, X 1, X 1, X 2, C y₀, X 3, X 3] : Fin 7 → MvPolynomial (Fin 4) K)
      (const7Free R) = 0) :
    let m3In : Fin 7 → MvPolynomial (Fin 5) K := ![X 0, X 1, X 1, X 2, X 4, X 3, X 3]
    (aeval m3In (pivot7Free R)).degreeOf 4 ≤ 1 ∧
    (aeval m3In (const7Free R)).degreeOf 4 ≤ 1 ∧
    aeval m3In (pivot7Free R) = (X 4 - C y₀) * pderiv 4 (aeval m3In (pivot7Free R)) ∧
    aeval m3In (const7Free R) = (X 4 - C y₀) * pderiv 4 (aeval m3In (const7Free R)) := by
  intro m3In
  have hdeg_m3In : ∀ P : MvPolynomial (Fin 7) K, P.degreeOf 4 ≤ 1 → (aeval m3In P).degreeOf 4 ≤ 1 := by
    intro P hP
    have haff := (aff_of_degreeOf_le hP).eq
    have hnot4 : ∀ Q : MvPolynomial (Fin 7) K, (4 : Fin 7) ∉ Q.vars →
        (4 : Fin 5) ∉ (aeval m3In Q).vars := fun Q h4Q ↦ by
      have h1 : (aeval m3In Q).degreeOf 4 = 0 := by
        rw [Q.as_sum, map_sum]
        refine Nat.eq_zero_of_le_zero (le_trans (degreeOf_sum_le 4 _ _) (Finset.sup_le fun m hm ↦ ?_))
        rw [aeval_monomial]
        refine le_trans (degreeOf_mul_le 4 _ _) ?_
        rw [MvPolynomial.algebraMap_eq, degreeOf_C, zero_add]
        unfold Finsupp.prod
        refine le_trans (degreeOf_prod_le 4 _ _) ?_
        refine le_of_eq (Finset.sum_eq_zero fun i hi ↦ ?_)
        have hi4 : i ≠ 4 := fun h ↦ h4Q (by
          subst h
          exact mem_vars_iff_degreeOf_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le
            (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)) (monomial_le_degreeOf 4 hm))))
        refine Nat.eq_zero_of_le_zero (le_trans (degreeOf_pow_le 4 _ _) ?_)
        have hmi : (m3In i).degreeOf 4 = 0 := by fin_cases i <;> simp [m3In, degreeOf_X] at hi4 ⊢
        rw [hmi, mul_zero]
      exact fun hm ↦ mem_vars_iff_degreeOf_ne_zero.mp hm h1
    have hQ1 : (aeval m3In (pderiv 4 P)).degreeOf 4 = 0 :=
      not_ne_iff.mp fun hne ↦ hnot4 _ haff.2 (mem_vars_iff_degreeOf_ne_zero.mpr hne)
    have hQ2 : (aeval m3In (zs 4 P)).degreeOf 4 = 0 :=
      not_ne_iff.mp fun hne ↦ hnot4 _ (notMem_vars_zs_self 4 P) (mem_vars_iff_degreeOf_ne_zero.mpr hne)
    rw [haff.1, map_add, map_mul, aeval_X]
    refine le_trans (degreeOf_add_le 4 _ _) (max_le ?_ (by rw [hQ2]; exact Nat.zero_le 1))
    refine le_trans (degreeOf_mul_le 4 _ _) ?_
    rw [hQ1, add_zero]
    simp [m3In]
  obtain ⟨hA4, hB4⟩ := degreeOf4_pivot_const_le_one hR
  have hAff_A4 : (aeval m3In (pivot7Free R)).degreeOf 4 ≤ 1 := hdeg_m3In _ hA4
  have hAff_B4 : (aeval m3In (const7Free R)).degreeOf 4 ≤ 1 := hdeg_m3In _ hB4
  have hfac : ∀ P : MvPolynomial (Fin 5) K, P.degreeOf 4 ≤ 1 →
      aeval (update (X : Fin 5 → MvPolynomial (Fin 5) K) 4 (C y₀)) P = 0 →
      P = (X 4 - C y₀) * pderiv 4 P := fun P hdeg h0 ↦ by
    have haff := (aff_of_degreeOf_le hdeg).eq
    have hP : P = X 4 * pderiv 4 P + zs 4 P := haff.1
    have h4p : (4 : Fin 5) ∉ (pderiv 4 P).vars := haff.2
    have h4z : (4 : Fin 5) ∉ (zs 4 P).vars := notMem_vars_zs_self 4 P
    have hev_not4 : ∀ Q : MvPolynomial (Fin 5) K, (4 : Fin 5) ∉ Q.vars →
        aeval (update (X : Fin 5 → MvPolynomial (Fin 5) K) 4 (C y₀)) Q = Q := fun Q h4Q ↦ by
      conv_rhs => rw [← aeval_X_left_apply Q]
      rw [Q.as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [aeval_monomial, aeval_monomial]
      congr 1
      refine Finsupp.prod_congr fun i hi ↦ ?_
      have hi4 : i ≠ 4 := fun h ↦ h4Q (by
        subst h
        exact mem_vars_iff_degreeOf_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le
          (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)) (monomial_le_degreeOf 4 hm))))
      rw [update_of_ne hi4]
    rw [hP, map_add, map_mul, aeval_X, update_self, hev_not4 _ h4p, hev_not4 _ h4z] at h0
    have hzs_eq : zs 4 P = -(C y₀ * pderiv 4 P) := eq_neg_of_add_eq_zero_right h0
    conv_lhs => rw [hP, hzs_eq]
    ring
  have hcomp : (aeval (update (X : Fin 5 → MvPolynomial (Fin 5) K) 4 (C y₀))).comp (aeval m3In) =
      (rename (Fin.castSucc : Fin 4 → Fin 5)).comp
        (aeval (![X 0, X 1, X 1, X 2, C y₀, X 3, X 3] : Fin 7 → MvPolynomial (Fin 4) K)) := by
    apply MvPolynomial.algHom_ext
    intro i; fin_cases i <;> simp [m3In]
  refine ⟨hAff_A4, hAff_B4, ?_, ?_⟩
  · refine hfac _ hAff_A4 ?_
    rw [show aeval _ (aeval m3In (pivot7Free R)) =
        ((aeval _).comp (aeval m3In)) (pivot7Free R) from rfl, hcomp, AlgHom.comp_apply, hA_M3y0,
      map_zero]
  · refine hfac _ hAff_B4 ?_
    rw [show aeval _ (aeval m3In (const7Free R)) =
        ((aeval _).comp (aeval m3In)) (const7Free R) from rfl, hcomp, AlgHom.comp_apply, hB_M3y0,
      map_zero]

/-- Helper: if `A(ν) = 0`, then both `pivot7Free R` and `const7Free R` vanish on
`(X 0, X 1, X 1, X 2, C y₀, X 3, X 3)`. -/
private theorem m3_vanish_of_up1_pivot_zero {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hGA : GenericAgree (evalP R)) {y₀ : K} (hLP : HasLowerPivotNonzero R)
    (hCE : rename levelMap (evalAtExit R y₀) = 0) (hc : lowerGrad R y₀ 2 ≠ 0)
    (hAν0 : aeval (![g5 1, g5 3, g5 3, g5 4, algebraMap K (RatFn (Fin 5) K) y₀, m3Solve R, m3Solve R] :
        Fin 7 → RatFn (Fin 5) K) (pivot7Free R) = 0) :
    aeval (![X 0, X 1, X 1, X 2, C y₀, X 3, X 3] : Fin 7 → MvPolynomial (Fin 4) K)
      (pivot7Free R) = 0 ∧
    aeval (![X 0, X 1, X 1, X 2, C y₀, X 3, X 3] : Fin 7 → MvPolynomial (Fin 4) K)
      (const7Free R) = 0 := by
  set L₅ := RatFn (Fin 5) K
  set y₀5 : L₅ := algebraMap K L₅ y₀
  set r' : L₅ := m3Solve R
  set ν : Fin 7 → L₅ := ![g5 1, g5 3, g5 3, g5 4, y₀5, r', r']
  set lam' : Fin 7 → L₅ := ![g5 2, g5 4, g5 4, g5 4, r', r', r']
  have hAlam'_ne : aeval lam' (pivot7Free R) ≠ 0 := up4_pivot_ne_zero hR hLP hCE hc
  have hlowDen_z0 : aeval (z0Vec (K := K)) (lowDen R) ≠ 0 := by
    simp only [lowDen, map_mul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (eval_z0Vec_lowerA_ne_zero hR hLP 0) (eval_z0Vec_lowerA_ne_zero hR hLP 1))
      (eval_z0Vec_lowerA_ne_zero hR hLP 2)) (eval_z0Vec_lowerA_ne_zero hR hLP 3)
  have hq0 : lowDen R ≠ 0 := fun h0 ↦ hlowDen_z0 (by rw [h0, map_zero])
  have hlow := eval_z0Vec_lowSolve hR hLP hCE
  let ev0 : Localization.Away (lowDen R) →+* L₅ :=
    IsLocalization.Away.lift (lowDen R) (isUnit_iff_ne_zero.mpr hlowDen_z0)
  have hev0_rat : ∀ (k : Fin 4) (P : MvPolynomial (Fin 7) K),
      ev0 (ratLocMapHom (upNum R k) (dvd_refl (lowDen R)) P) =
        aeval (if k = 3 then lam' else ν) P := fun k P ↦ by
    have hhom : ev0.comp (ratLocMapHom (upNum R k) (dvd_refl (lowDen R))) =
        (aeval (if k = 3 then lam' else ν)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          ratLocMapHom, ratLocHom_C, aeval_C]
        rw [IsLocalization.Away.lift_eq]; simp; rfl
      · intro i
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
        have h1 := congrArg ev0 (ratLocHom_X_mul_q (upNum R k) (dvd_refl (lowDen R))
          (Localization.Away (lowDen R)) i)
        rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at h1
        have hA0 := eval_z0Vec_lowerA_ne_zero hR hLP 0
        have hA1 := eval_z0Vec_lowerA_ne_zero hR hLP 1
        have hA2 := eval_z0Vec_lowerA_ne_zero hR hLP 2
        have hA3 := eval_z0Vec_lowerA_ne_zero hR hLP 3
        have hB0 : -aeval (z0Vec (K := K)) (lowerB (evalP R) 0) =
            y₀5 * aeval (z0Vec (K := K)) (lowerA (evalP R) 0) := (div_eq_iff hA0).mp hlow.1
        have hB1 : -aeval (z0Vec (K := K)) (lowerB (evalP R) 1) =
            r' * aeval (z0Vec (K := K)) (lowerA (evalP R) 1) :=
          (div_eq_iff hA1).mp (hlow.2 1 (by decide))
        have hB2 : -aeval (z0Vec (K := K)) (lowerB (evalP R) 2) =
            r' * aeval (z0Vec (K := K)) (lowerA (evalP R) 2) :=
          (div_eq_iff hA2).mp (hlow.2 2 (by decide))
        have hB3 : -aeval (z0Vec (K := K)) (lowerB (evalP R) 3) =
            r' * aeval (z0Vec (K := K)) (lowerA (evalP R) 3) :=
          (div_eq_iff hA3).mp (hlow.2 3 (by decide))
        apply mul_right_cancel₀ hlowDen_z0
        change ev0 (ratLocHom (upNum R k) (dvd_refl (lowDen R)) (Localization.Away (lowDen R)) (X i)) *
            (aeval (z0Vec (K := K))).toRingHom (lowDen R) = _
        rw [h1]
        change aeval (z0Vec (K := K)) (upNum R k i) = _
        have hB0_mul : aeval (z0Vec (K := K)) (-lowerB (evalP R) 0 *
              (lowerA (evalP R) 1 * lowerA (evalP R) 2 * lowerA (evalP R) 3)) =
            y₀5 * aeval (z0Vec (K := K)) (lowDen R) := by
          simp only [lowDen, map_mul, map_neg]
          linear_combination hB0 * (aeval z0Vec (lowerA (evalP R) 1) *
            aeval z0Vec (lowerA (evalP R) 2) * aeval z0Vec (lowerA (evalP R) 3))
        have hB1_mul : aeval (z0Vec (K := K)) (-lowerB (evalP R) 1 *
              (lowerA (evalP R) 0 * lowerA (evalP R) 2 * lowerA (evalP R) 3)) =
            r' * aeval (z0Vec (K := K)) (lowDen R) := by
          simp only [lowDen, map_mul, map_neg]
          linear_combination hB1 * (aeval z0Vec (lowerA (evalP R) 0) *
            aeval z0Vec (lowerA (evalP R) 2) * aeval z0Vec (lowerA (evalP R) 3))
        have hB2_mul : aeval (z0Vec (K := K)) (-lowerB (evalP R) 2 *
              (lowerA (evalP R) 0 * lowerA (evalP R) 1 * lowerA (evalP R) 3)) =
            r' * aeval (z0Vec (K := K)) (lowDen R) := by
          simp only [lowDen, map_mul, map_neg]
          linear_combination hB2 * (aeval z0Vec (lowerA (evalP R) 0) *
            aeval z0Vec (lowerA (evalP R) 1) * aeval z0Vec (lowerA (evalP R) 3))
        have hB3_mul : aeval (z0Vec (K := K)) (-lowerB (evalP R) 3 *
              (lowerA (evalP R) 0 * lowerA (evalP R) 1 * lowerA (evalP R) 2)) =
            r' * aeval (z0Vec (K := K)) (lowDen R) := by
          simp only [lowDen, map_mul, map_neg]
          linear_combination hB3 * (aeval z0Vec (lowerA (evalP R) 0) *
            aeval z0Vec (lowerA (evalP R) 1) * aeval z0Vec (lowerA (evalP R) 2))
        match k, i with
        | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
        | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
          simp only [upNum, ν, lam', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Fin.reduceEq, ↓reduceIte, map_mul, aeval_X, z0Vec]
          ring
        | 0, 4 | 1, 4 | 2, 4 => exact hB0_mul
        | 0, 5 | 1, 5 | 3, 4 => exact hB1_mul
        | 0, 6 | 2, 5 | 3, 5 => exact hB2_mul
        | 1, 6 | 2, 6 | 3, 6 => exact hB3_mul
    exact RingHom.congr_fun hhom P
  have hBν0 : aeval ν (const7Free R) = 0 := by
    have hcr := congrArg ev0 (cross_identity_away_all hR hGA hq0 0 3)
    simp only [map_mul, hev0_rat, Fin.reduceEq, ↓reduceIte] at hcr
    rw [hAν0, zero_mul] at hcr
    exact (mul_eq_zero.mp hcr.symm).resolve_left hAlam'_ne
  have hcomp : (aeval (![g5 1, g5 3, g5 4, r'] : Fin 4 → L₅)).comp
      (aeval (![X 0, X 1, X 1, X 2, C y₀, X 3, X 3] : Fin 7 → MvPolynomial (Fin 4) K)) =
      aeval ν := by
    apply MvPolynomial.algHom_ext
    intro i; fin_cases i <;> simp [ν, y₀5]
  constructor
  · apply aeval_p_q_q'_r'_injective hR hLP hCE hc
    rw [map_zero]
    exact (AlgHom.congr_fun hcomp (pivot7Free R)).trans hAν0
  · apply aeval_p_q_q'_r'_injective hR hLP hCE hc
    rw [map_zero]
    exact (AlgHom.congr_fun hcomp (const7Free R)).trans hBν0

/-- Helper: under the `x₃`-perturbation `z0Pert 3`, `Y 0 - C y₀5 ≠ 0` when `lowerGrad R y₀ 2 ≠ 0`. -/
private theorem y0_pert3_ne_zero {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) {y₀ : K}
    (hc : lowerGrad R y₀ 2 ≠ 0)
    (Y0 : PowerSeries (RatFn (Fin 5) K))
    (hY0_mul : aeval (z0Pert (K := K) 3) (lowerA (evalP R) 0) * Y0 =
      -aeval (z0Pert (K := K) 3) (lowerB (evalP R) 0)) :
    Y0 - PowerSeries.C (algebraMap K (RatFn (Fin 5) K) y₀) ≠ 0 := by
  let L₅ := RatFn (Fin 5) K
  let y₀5 : L₅ := algebraMap K L₅ y₀
  intro h0
  have hY0_eq : Y0 = PowerSeries.C y₀5 := sub_eq_zero.mp h0
  have hΔ : aeval (z0Pert (K := K) 3) (lowerB (evalP R) 0 + C y₀ * lowerA (evalP R) 0) = 0 := by
    rw [map_add, map_mul, aeval_C, IsScalarTower.algebraMap_apply K L₅ (PowerSeries L₅)]
    rw [hY0_eq] at hY0_mul
    change aeval (z0Pert 3) (lowerB (evalP R) 0) +
      PowerSeries.C y₀5 * aeval (z0Pert 3) (lowerA (evalP R) 0) = 0
    linear_combination hY0_mul
  have hc1 := congrArg (PowerSeries.coeff 1) hΔ
  rw [map_zero, coeff1_aeval_z0Pert, lowerB_add_y0_mul_lowerA_eq hR y₀ 0] at hc1
  have hpd3 : pderiv 3 (rename (lowerFaceMap 0) (dropLast 7 (evalAtExit R y₀))) =
      rename (lowerFaceMap 0) (dropLast 7 (pderiv 3 (evalAtExit R y₀))) := by
    have h1 : ∀ P : MvPolynomial (Fin 7) K,
        pderiv 3 (rename (lowerFaceMap 0) P) = rename (lowerFaceMap 0) (pderiv 3 P) := fun P ↦ by
      induction P using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p j hp =>
        simp only [map_mul, rename_X, pderiv_mul, hp, pderiv_X]
        fin_cases j <;> simp [lowerFaceMap]
    have h2 : ∀ Q : MvPolynomial (Fin 8) K,
        pderiv 3 (dropLast 7 Q) = dropLast 7 (pderiv 3 Q) := fun Q ↦ by
      induction Q using MvPolynomial.induction_on with
      | C c => simp [dropLast]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p j hp =>
        simp only [dropLast, map_mul, aeval_X, pderiv_mul, pderiv_X] at hp ⊢
        rw [hp]
        cases j using Fin.lastCases with
        | last =>
          have h7 : Fin.snoc (α := fun _ ↦ MvPolynomial (Fin 7) K) X 0 (Fin.last 7) = 0 :=
            Fin.snoc_last (α := fun _ ↦ MvPolynomial (Fin 7) K) 0 X
          have hne : (Fin.last 7 : Fin 8) ≠ 3 := by decide
          rw [h7, Pi.single_eq_of_ne hne, map_add, map_mul, aeval_X, h7]
          simp
        | cast u =>
          rw [Fin.snoc_castSucc, pderiv_X]
          by_cases hu : u = 3
          · subst hu
            have h3s : Fin.snoc (α := fun _ ↦ MvPolynomial (Fin 7) K) X 0 (3 : Fin 7).castSucc = X 3 :=
              Fin.snoc_castSucc (α := fun _ ↦ MvPolynomial (Fin 7) K) 0 X 3
            rw [Pi.single_eq_same, show (3 : Fin 7).castSucc = (3 : Fin 8) from rfl,
              Pi.single_eq_same, map_add, map_mul, aeval_X, map_mul, map_one,
              show (3 : Fin 8) = (3 : Fin 7).castSucc from rfl, h3s]
          · have hu' : u.castSucc ≠ (3 : Fin 8) := fun eq ↦ hu (Fin.castSucc_injective 7 eq)
            simp [hu, hu', Fin.snoc_castSucc]
    rw [h1, h2]
  rw [hpd3, aeval_rename] at hc1
  have h3 : aeval (z0Vec (K := K) ∘ lowerFaceMap 0) (dropLast 7 (pderiv 3 (evalAtExit R y₀))) =
      algebraMap (MvPolynomial (Fin 5) K) L₅
        (rename (![0, 1, 3] : Fin 3 → Fin 5)
          (aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2, 0] : Fin 8 → MvPolynomial (Fin 3) K)
            (pderiv 3 (evalAtExit R y₀)))) := by
    have hhom : (aeval (z0Vec (K := K) ∘ lowerFaceMap 0)).toRingHom.comp (dropLast 7).toRingHom =
        (algebraMap (MvPolynomial (Fin 5) K) L₅).comp
          ((rename (![0, 1, 3] : Fin 3 → Fin 5)).comp
            (aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2, 0] : Fin 8 → MvPolynomial (Fin 3) K))).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgHom.comp_apply, dropLast, aeval_C, AlgHom.commutes]
        exact IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 5) K) L₅ c
      · intro i
        cases i using Fin.lastCases with
        | last =>
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            AlgHom.comp_apply, dropLast, aeval_X, Fin.snoc_last, map_zero]
          change 0 = algebraMap (MvPolynomial (Fin 5) K) L₅
            (rename (![0, 1, 3] : Fin 3 → Fin 5)
              (![X 0, X 1, X 1, X 1, X 2, X 2, X 2, 0] (7 : Fin 8)))
          simp
        | cast u =>
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            AlgHom.comp_apply, dropLast, aeval_X, Fin.snoc_castSucc]
          fin_cases u <;> simp [z0Vec, lowerFaceMap, g5, L₅]
    exact RingHom.congr_fun hhom _
  rw [h3] at hc1
  have hpoly0 : aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2, 0] : Fin 8 → MvPolynomial (Fin 3) K)
      (pderiv 3 (evalAtExit R y₀)) = 0 := by
    have hren0 : rename (![0, 1, 3] : Fin 3 → Fin 5)
        (aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2, 0] : Fin 8 → MvPolynomial (Fin 3) K)
          (pderiv 3 (evalAtExit R y₀))) = 0 :=
      (IsFractionRing.injective (MvPolynomial (Fin 5) K) L₅) (by rw [map_zero]; exact hc1)
    exact rename_injective (![0, 1, 3] : Fin 3 → Fin 5) (by decide) (by rw [map_zero]; exact hren0)
  apply hc
  unfold lowerGrad
  have hev3 : MvPolynomial.eval (genLower8 (K := K))
      (MvPolynomial.map (algebraMap K (RatFn (Fin 3) K)) (pderiv 3 (evalAtExit R y₀))) = 0 := by
    have hhom : (MvPolynomial.eval (genLower8 (K := K))).comp
        (MvPolynomial.map (algebraMap K (RatFn (Fin 3) K))) =
        (algebraMap (MvPolynomial (Fin 3) K) (RatFn (Fin 3) K)).comp
          (aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2, 0] : Fin 8 → MvPolynomial (Fin 3) K)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.map_C, eval_C, aeval_C]
        exact IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 3) K) (RatFn (Fin 3) K) c
      · intro i; fin_cases i <;> simp [genLower8, lowerLevel7, genX, genP, genQ]
    rw [← RingHom.comp_apply, hhom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      hpoly0, map_zero]
  change -MvPolynomial.eval (genLower8 (K := K))
      (MvPolynomial.map (algebraMap K (RatFn (Fin 3) K)) (pderiv 3 (evalAtExit R y₀))) /
    genLowerPivot R = 0
  rw [hev3, neg_zero, zero_div]

/-- **Unconditional `(a)` (Lemma 33.1)**: `A(p; q, q, q'; y₀, r', r') ≠ 0` in `RatFn (Fin 5) K`. -/
theorem up1_pivot_ne_zero {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hGA : GenericAgree (evalP R)) {y₀ : K} (hLP : HasLowerPivotNonzero R)
    (hCE : rename levelMap (evalAtExit R y₀) = 0) (hc : lowerGrad R y₀ 2 ≠ 0) :
    aeval (![g5 1, g5 3, g5 3, g5 4, algebraMap K (RatFn (Fin 5) K) y₀, m3Solve R, m3Solve R] :
        Fin 7 → RatFn (Fin 5) K) (pivot7Free R) ≠ 0 := by
  set L₅ := RatFn (Fin 5) K
  set y₀5 : L₅ := algebraMap K L₅ y₀
  set r' : L₅ := m3Solve R
  set lam' : Fin 7 → L₅ := ![g5 2, g5 4, g5 4, g5 4, r', r', r']
  intro hAν0
  have hAlam'_ne : aeval lam' (pivot7Free R) ≠ 0 := up4_pivot_ne_zero hR hLP hCE hc
  have hlowDen_z0 : aeval (z0Vec (K := K)) (lowDen R) ≠ 0 := by
    simp only [lowDen, map_mul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (eval_z0Vec_lowerA_ne_zero hR hLP 0) (eval_z0Vec_lowerA_ne_zero hR hLP 1))
      (eval_z0Vec_lowerA_ne_zero hR hLP 2)) (eval_z0Vec_lowerA_ne_zero hR hLP 3)
  have hq0 : lowDen R ≠ 0 := fun h0 ↦ hlowDen_z0 (by rw [h0, map_zero])
  have hlow := eval_z0Vec_lowSolve hR hLP hCE
  obtain ⟨hA_M3y0, hB_M3y0⟩ := m3_vanish_of_up1_pivot_zero hR hGA hLP hCE hc hAν0
  let m3In : Fin 7 → MvPolynomial (Fin 5) K := ![X 0, X 1, X 1, X 2, X 4, X 3, X 3]
  obtain ⟨hAff_A4, hAff_B4, hA_fac, hB_fac⟩ := m3In_factor_of_vanish hR y₀ hA_M3y0 hB_M3y0
  have hunit_q : IsUnit (aeval (z0Pert (K := K) 3) (lowDen R)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
      coeff0_aeval_z0Pert]
    exact isUnit_iff_ne_zero.mpr hlowDen_z0
  let ψ : Localization.Away (lowDen R) →+* PowerSeries L₅ :=
    IsLocalization.Away.lift (lowDen R) hunit_q
  have hψ_alg : ∀ f : MvPolynomial (Fin 11) K,
      ψ (algebraMap _ (Localization.Away (lowDen R)) f) = aeval (z0Pert 3) f := fun f ↦
    IsLocalization.Away.lift_eq (lowDen R) hunit_q f
  have hunit_lowA : ∀ ℓ : Fin 4, IsUnit (aeval (z0Pert (K := K) 3) (lowerA (evalP R) ℓ)) := fun ℓ ↦ by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
      coeff0_aeval_z0Pert]
    exact isUnit_iff_ne_zero.mpr (eval_z0Vec_lowerA_ne_zero hR hLP ℓ)
  let Y : Fin 4 → PowerSeries L₅ := fun ℓ ↦
    -aeval (z0Pert 3) (lowerB (evalP R) ℓ) * (((hunit_lowA ℓ).unit⁻¹ : (PowerSeries L₅)ˣ) : PowerSeries L₅)
  have hY_mul : ∀ ℓ : Fin 4,
      aeval (z0Pert 3) (lowerA (evalP R) ℓ) * Y ℓ = -aeval (z0Pert 3) (lowerB (evalP R) ℓ) := fun ℓ ↦ by
    dsimp [Y]
    have hu : aeval (z0Pert 3) (lowerA (evalP R) ℓ) *
        (((hunit_lowA ℓ).unit⁻¹ : (PowerSeries L₅)ˣ) : PowerSeries L₅) = 1 :=
      (hunit_lowA ℓ).mul_val_inv
    calc
      aeval (z0Pert 3) (lowerA (evalP R) ℓ) *
          (-aeval (z0Pert 3) (lowerB (evalP R) ℓ) *
            (((hunit_lowA ℓ).unit⁻¹ : (PowerSeries L₅)ˣ) : PowerSeries L₅))
        = -aeval (z0Pert 3) (lowerB (evalP R) ℓ) *
            (aeval (z0Pert 3) (lowerA (evalP R) ℓ) *
              (((hunit_lowA ℓ).unit⁻¹ : (PowerSeries L₅)ˣ) : PowerSeries L₅)) := by ring
      _ = -aeval (z0Pert 3) (lowerB (evalP R) ℓ) * 1 := by rw [hu]
      _ = -aeval (z0Pert 3) (lowerB (evalP R) ℓ) := mul_one _
  have hY23 : Y 2 = Y 3 := by
    have hvec23 : z0Pert (K := K) 3 ∘ lowerFaceMap 2 = z0Pert (K := K) 3 ∘ lowerFaceMap 3 := by
      funext i; fin_cases i <;> simp [z0Pert, z0Vec, lowerFaceMap]
    have hA23 : aeval (z0Pert (K := K) 3) (lowerA (evalP R) 2) =
        aeval (z0Pert (K := K) 3) (lowerA (evalP R) 3) := by
      rw [lowerA_eq_rename hR 2, lowerA_eq_rename hR 3, aeval_rename, aeval_rename, hvec23]
    have hB23 : aeval (z0Pert (K := K) 3) (lowerB (evalP R) 2) =
        aeval (z0Pert (K := K) 3) (lowerB (evalP R) 3) := by
      rw [lowerB_eq_rename hR 2, lowerB_eq_rename hR 3, aeval_rename, aeval_rename, hvec23]
    apply (hunit_lowA 2).mul_left_cancel
    rw [hY_mul 2, hA23, hY_mul 3, hB23]
  have hY0_ne : Y 0 - PowerSeries.C y₀5 ≠ 0 := y0_pert3_ne_zero hR hc (Y 0) (hY_mul 0)
  let up2_s : Fin 7 → PowerSeries L₅ :=
    ![z0Pert 3 3, PowerSeries.C (g5 3), PowerSeries.C (g5 3), PowerSeries.C (g5 4),
      Y 0, Y 2, Y 2]
  let up3_s : Fin 7 → PowerSeries L₅ :=
    ![PowerSeries.C (g5 2), PowerSeries.C (g5 4), PowerSeries.C (g5 4), PowerSeries.C (g5 4),
      Y 1, Y 2, Y 2]
  have hψ_up2 : ∀ P : MvPolynomial (Fin 7) K,
      ψ (ratLocMapHom (upNum R 2) (dvd_refl (lowDen R)) P) = aeval up2_s P := fun P ↦ by
    have hhom : ψ.comp (ratLocMapHom (upNum R 2) (dvd_refl (lowDen R))) = (aeval up2_s).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          ratLocMapHom, ratLocHom_C, aeval_C]
        rw [hψ_alg, aeval_C]
      · intro i
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
        apply hunit_q.mul_right_cancel
        have h1 := congrArg ψ (ratLocHom_X_mul_q (upNum R 2) (dvd_refl (lowDen R))
          (Localization.Away (lowDen R)) i)
        rw [map_mul, hψ_alg, hψ_alg] at h1
        change ψ (ratLocHom (upNum R 2) (dvd_refl (lowDen R)) (Localization.Away (lowDen R)) (X i)) *
            aeval (z0Pert 3) (lowDen R) = _
        rw [h1]
        have hA0 := hY_mul 0; have hA2 := hY_mul 2; have hA3 := hY_mul 3
        match i with
        | 0 => simp [upNum, up2_s]; ring
        | 1 | 2 | 3 => simp [upNum, up2_s, z0Pert, z0Vec]; ring
        | 4 =>
          simp only [upNum, lowDen, up2_s, Matrix.cons_val, map_mul, map_neg]
          linear_combination -hA0 * (aeval (z0Pert 3) (lowerA (evalP R) 1) *
            aeval (z0Pert 3) (lowerA (evalP R) 2) * aeval (z0Pert 3) (lowerA (evalP R) 3))
        | 5 =>
          simp only [upNum, lowDen, up2_s, Matrix.cons_val, map_mul, map_neg]
          linear_combination -hA2 * (aeval (z0Pert 3) (lowerA (evalP R) 0) *
            aeval (z0Pert 3) (lowerA (evalP R) 1) * aeval (z0Pert 3) (lowerA (evalP R) 3))
        | 6 =>
          simp only [upNum, lowDen, up2_s, Matrix.cons_val, map_mul, map_neg]
          rw [hY23]
          linear_combination -hA3 * (aeval (z0Pert 3) (lowerA (evalP R) 0) *
            aeval (z0Pert 3) (lowerA (evalP R) 1) * aeval (z0Pert 3) (lowerA (evalP R) 2))
    exact RingHom.congr_fun hhom P
  have hψ_up3 : ∀ P : MvPolynomial (Fin 7) K,
      ψ (ratLocMapHom (upNum R 3) (dvd_refl (lowDen R)) P) = aeval up3_s P := fun P ↦ by
    have hhom : ψ.comp (ratLocMapHom (upNum R 3) (dvd_refl (lowDen R))) = (aeval up3_s).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          ratLocMapHom, ratLocHom_C, aeval_C]
        rw [hψ_alg, aeval_C]
      · intro i
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
        apply hunit_q.mul_right_cancel
        have h1 := congrArg ψ (ratLocHom_X_mul_q (upNum R 3) (dvd_refl (lowDen R))
          (Localization.Away (lowDen R)) i)
        rw [map_mul, hψ_alg, hψ_alg] at h1
        change ψ (ratLocHom (upNum R 3) (dvd_refl (lowDen R)) (Localization.Away (lowDen R)) (X i)) *
            aeval (z0Pert 3) (lowDen R) = _
        rw [h1]
        have hA1 := hY_mul 1; have hA2 := hY_mul 2; have hA3 := hY_mul 3
        match i with
        | 0 | 1 | 2 | 3 => simp [upNum, up3_s, z0Pert, z0Vec]; ring
        | 4 =>
          simp only [upNum, lowDen, up3_s, Matrix.cons_val, map_mul, map_neg]
          linear_combination -hA1 * (aeval (z0Pert 3) (lowerA (evalP R) 0) *
            aeval (z0Pert 3) (lowerA (evalP R) 2) * aeval (z0Pert 3) (lowerA (evalP R) 3))
        | 5 =>
          simp only [upNum, lowDen, up3_s, Matrix.cons_val, map_mul, map_neg]
          linear_combination -hA2 * (aeval (z0Pert 3) (lowerA (evalP R) 0) *
            aeval (z0Pert 3) (lowerA (evalP R) 1) * aeval (z0Pert 3) (lowerA (evalP R) 3))
        | 6 =>
          simp only [upNum, lowDen, up3_s, Matrix.cons_val, map_mul, map_neg]
          rw [hY23]
          linear_combination -hA3 * (aeval (z0Pert 3) (lowerA (evalP R) 0) *
            aeval (z0Pert 3) (lowerA (evalP R) 1) * aeval (z0Pert 3) (lowerA (evalP R) 2))
    exact RingHom.congr_fun hhom P
  have hcr := congrArg ψ (cross_identity_away_all hR hGA hq0 2 3)
  simp only [map_mul, hψ_up2, hψ_up3] at hcr
  let s5 : Fin 5 → PowerSeries L₅ :=
    ![z0Pert 3 3, PowerSeries.C (g5 3), PowerSeries.C (g5 4), Y 2, Y 0]
  have hs5_comp : ∀ P : MvPolynomial (Fin 7) K, aeval up2_s P = aeval s5 (aeval m3In P) := fun P ↦ by
    have hhom : (aeval s5).comp (aeval m3In) = aeval up2_s := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i <;> simp [s5, m3In, up2_s]
    exact (AlgHom.congr_fun hhom P).symm
  rw [hs5_comp (pivot7Free R), hs5_comp (const7Free R), hA_fac, hB_fac] at hcr
  simp only [map_mul, map_sub, aeval_X, aeval_C, s5, Matrix.cons_val] at hcr
  have hfac_cr : (Y 0 - PowerSeries.C y₀5) *
      (aeval s5 (pderiv 4 (aeval m3In (pivot7Free R))) * aeval up3_s (const7Free R) -
        aeval up3_s (pivot7Free R) * aeval s5 (pderiv 4 (aeval m3In (const7Free R)))) = 0 := by
    have hy0_eq : algebraMap K (PowerSeries L₅) y₀ = PowerSeries.C y₀5 :=
      IsScalarTower.algebraMap_apply K L₅ (PowerSeries L₅) y₀
    rw [hy0_eq] at hcr
    linear_combination hcr
  have hco0 := (mul_eq_zero.mp hfac_cr).resolve_left hY0_ne
  have hY0_c0 : PowerSeries.coeff 0 (Y 0) = y₀5 := by
    have hmul := congrArg (PowerSeries.coeff 0) (hY_mul 0)
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, map_neg,
      coeff0_aeval_z0Pert, coeff0_aeval_z0Pert] at hmul
    have hA0 := eval_z0Vec_lowerA_ne_zero hR hLP 0
    dsimp [y₀5]; rw [← hlow.1, eq_div_iff hA0]
    linear_combination hmul
  have hY_c0 : ∀ ℓ : Fin 4, ℓ ≠ 0 → PowerSeries.coeff 0 (Y ℓ) = r' := fun ℓ hℓ ↦ by
    have hmul := congrArg (PowerSeries.coeff 0) (hY_mul ℓ)
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, map_neg,
      coeff0_aeval_z0Pert, coeff0_aeval_z0Pert] at hmul
    have hAℓ := eval_z0Vec_lowerA_ne_zero hR hLP ℓ
    dsimp [r']; rw [← hlow.2 ℓ hℓ, eq_div_iff hAℓ]
    linear_combination hmul
  have hcoeff0_aeval : ∀ {n : ℕ} (u : Fin n → PowerSeries L₅) (P : MvPolynomial (Fin n) K),
      PowerSeries.coeff 0 (aeval u P) = aeval (fun i ↦ PowerSeries.coeff 0 (u i)) P := fun u P ↦ by
    induction P using MvPolynomial.induction_on with
    | C c =>
      rw [aeval_C, aeval_C, IsScalarTower.algebraMap_apply K L₅ (PowerSeries L₅)]
      exact PowerSeries.coeff_zero_C _
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul (aeval u), aeval_X, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff, hp, map_mul (aeval _), aeval_X]
  have hup3_c0 : (fun i : Fin 7 ↦ PowerSeries.coeff 0 (up3_s i)) = lam' := by
    funext i; fin_cases i <;> simp [up3_s, lam', hY_c0]
  have hs5_c0 : (fun i : Fin 5 ↦ PowerSeries.coeff 0 (s5 i)) = ![g5 1, g5 3, g5 4, r', y₀5] := by
    funext i; fin_cases i <;> simp [s5, z0Pert, z0Vec, hY0_c0, hY_c0]
  have hc0 := congrArg (PowerSeries.coeff 0) hco0
  rw [map_zero, map_sub, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff,
    hcoeff0_aeval, hcoeff0_aeval, hcoeff0_aeval, hcoeff0_aeval, hup3_c0, hs5_c0] at hc0
  -- On lam', B(lam') = -y₀5 * A(lam') (constant exit!)!
  have hBlam' : aeval lam' (const7Free R) = -y₀5 * aeval lam' (pivot7Free R) := by
    have hsum : aeval lam' (C y₀ * pivot7Free R + const7Free R) = 0 := by
      have hcomp : aeval lam' (C y₀ * pivot7Free R + const7Free R) =
          aeval (![g5 2, g5 4, r'] : Fin 3 → L₅) (m3ToLvl (m3Exit R y₀)) := by
        rw [m3Exit_eq_aeval_evalAtExit hR y₀, evalAtExit_eq_linear hR y₀]
        have hhom : (aeval (![g5 2, g5 4, r'] : Fin 3 → L₅)).comp
            ((m3ToLvl (K := K)).comp (aeval m3Vec8)) =
            (aeval lam').comp (dropLast 7) := by
          apply MvPolynomial.algHom_ext
          intro i; fin_cases i <;> (simp [m3ToLvl, m3Vec8, lam', dropLast, Fin.snoc]; try rfl)
        have hdrop : dropLast 7 (C y₀ * rename Fin.castSucc (pivot7Free R) +
            rename Fin.castSucc (const7Free R)) = C y₀ * pivot7Free R + const7Free R := by
          have hdr : ∀ P : MvPolynomial (Fin 7) K, dropLast 7 (rename Fin.castSucc P) = P := fun P ↦ by
            unfold dropLast; rw [aeval_rename]
            have hc : (Fin.snoc (X : Fin 7 → MvPolynomial (Fin 7) K) 0) ∘ Fin.castSucc = X := by
              funext j; exact Fin.snoc_castSucc _ _ _
            rw [hc, aeval_X_left]; rfl
          rw [map_add, map_mul, hdr, hdr]; simp [dropLast, MvPolynomial.algebraMap_eq]
        rw [← hdrop]
        exact (AlgHom.congr_fun hhom _).symm
      rw [hcomp, m3ToLvl_m3Exit hR hCE, map_zero]
    rw [map_add, map_mul, aeval_C] at hsum
    linear_combination hsum
  rw [hBlam'] at hc0
  have hQ0 : aeval (![g5 1, g5 3, g5 4, r', y₀5] : Fin 5 → L₅)
      (C y₀ * pderiv 4 (aeval m3In (pivot7Free R)) + pderiv 4 (aeval m3In (const7Free R))) = 0 := by
    have hmul : aeval lam' (pivot7Free R) *
        (y₀5 * aeval (![g5 1, g5 3, g5 4, r', y₀5] : Fin 5 → L₅)
            (pderiv 4 (aeval m3In (pivot7Free R))) +
          aeval (![g5 1, g5 3, g5 4, r', y₀5] : Fin 5 → L₅)
            (pderiv 4 (aeval m3In (const7Free R)))) = 0 := by
      linear_combination -hc0
    have hres := (mul_eq_zero.mp hmul).resolve_left hAlam'_ne
    simpa [map_add, map_mul, aeval_C, y₀5] using hres
  set Q4 := C y₀ * pderiv 4 (aeval m3In (pivot7Free R)) + pderiv 4 (aeval m3In (const7Free R))
  have hQ4_not4 : (4 : Fin 5) ∉ Q4.vars := by
    intro hm
    have h4A : (4 : Fin 5) ∉ (pderiv 4 (aeval m3In (pivot7Free R))).vars :=
      (aff_of_degreeOf_le hAff_A4).eq.2
    have h4B : (4 : Fin 5) ∉ (pderiv 4 (aeval m3In (const7Free R))).vars :=
      (aff_of_degreeOf_le hAff_B4).eq.2
    have hsub := Finset.mem_of_subset (vars_add_subset _ _) hm
    rcases Finset.mem_union.mp hsub with hA | hB
    · rcases Finset.mem_union.mp (vars_mul _ _ hA) with hC | hA'
      · simp [vars_C] at hC
      · exact h4A hA'
    · exact h4B hB
  have hQ4_eq0 : Q4 = 0 := by
    have hdrop : Q4 = rename (Fin.castSucc : Fin 4 → Fin 5) (dropLast 4 Q4) := by
      unfold dropLast
      rw [rename_eq_aeval]
      conv_lhs => rw [Q4.as_sum]
      conv_rhs => rw [Q4.as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      conv_lhs => rw [monomial_eq]
      rw [aeval_monomial, map_mul, AlgHom.commutes, MvPolynomial.algebraMap_eq]
      congr 1
      unfold Finsupp.prod
      rw [map_prod]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hi4 : i ≠ 4 := fun h ↦ hQ4_not4 (by
        subst h
        exact mem_vars_iff_degreeOf_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le
          (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)) (monomial_le_degreeOf 4 hm))))
      rw [map_pow]
      cases i using Fin.lastCases with
      | last => exact absurd rfl hi4
      | cast u => simp [Fin.snoc_castSucc]
    rw [hdrop] at hQ0 ⊢
    rw [aeval_rename] at hQ0
    have hcomp : (![g5 1, g5 3, g5 4, r', y₀5] : Fin 5 → L₅) ∘ Fin.castSucc =
        ![g5 1, g5 3, g5 4, r'] := by
      funext i; fin_cases i <;> rfl
    rw [hcomp] at hQ0
    have hd0 : dropLast 4 Q4 = 0 :=
      aeval_p_q_q'_r'_injective hR hLP hCE hc (by rw [map_zero]; exact hQ0)
    rw [hd0, map_zero]
  -- Now m3Exit R y₀ = 0 identically (since aeval m3In (C y₀ * pivot + const) = (X 4 - C y₀) * Q4 = 0)!
  have hExit0 : m3Exit R y₀ = 0 := by
    have h1 : aeval m3In (C y₀ * pivot7Free R + const7Free R) = (X 4 - C y₀) * Q4 := by
      rw [map_add, map_mul, aeval_C, MvPolynomial.algebraMap_eq, hA_fac, hB_fac]
      dsimp [Q4]; ring
    rw [hQ4_eq0, mul_zero] at h1
    have hswap : m3Exit R y₀ =
        aeval (![X 0, X 1, X 2, X 4, X 3] : Fin 5 → MvPolynomial (Fin 5) K)
          (aeval m3In (C y₀ * pivot7Free R + const7Free R)) := by
      unfold m3Exit m3A m3B
      rw [map_add, map_mul, aeval_C, MvPolynomial.algebraMap_eq, map_add, map_mul, aeval_C,
        MvPolynomial.algebraMap_eq]
      have hcomp : (aeval (![X 0, X 1, X 2, X 4, X 3] : Fin 5 → MvPolynomial (Fin 5) K)).comp
          (aeval m3In) = aeval m3Vec := by
        apply MvPolynomial.algHom_ext
        intro i; fin_cases i <;> simp [m3In, m3Vec]
      rw [show aeval _ (aeval m3In (pivot7Free R)) =
          ((aeval _).comp (aeval m3In)) (pivot7Free R) from rfl,
        show aeval _ (aeval m3In (const7Free R)) =
          ((aeval _).comp (aeval m3In)) (const7Free R) from rfl, hcomp]
      ring
    rw [hswap, h1, map_zero]
  -- Contradiction: m3Exit R y₀ = 0 forces m3_pderiv2_num = 0!
  have hnum0 : m3A R * pderiv 2 (-m3B R) - (-m3B R) * pderiv 2 (m3A R) = 0 := by
    have hid : m3A R * pderiv 2 (-m3B R) - (-m3B R) * pderiv 2 (m3A R) =
        -m3A R * pderiv 2 (m3Exit R y₀) + m3Exit R y₀ * pderiv 2 (m3A R) := by
      unfold m3Exit; simp only [map_add, map_neg, pderiv_C_mul]; ring
    rw [hid, hExit0, map_zero, mul_zero, zero_mul, add_zero]
  exact m3_pderiv2_num_ne_zero hR hLP hCE hc hnum0

/-- Gradient of the solved face value `y = -B / A` at a 7-tuple `z` with solved value `val`. -/
private def gradAt (R : MvPolynomial (Fin 8) K) (z : Fin 7 → RatFn (Fin 5) K)
    (val : RatFn (Fin 5) K) (i : Fin 7) : RatFn (Fin 5) K :=
  -(aeval z (pderiv i (const7Free R)) + val * aeval z (pderiv i (pivot7Free R))) /
    aeval z (pivot7Free R)

omit [CharZero K] in
/-- Helper: `gradAt R lam' y₀5` expressed via `pderiv` of `evalAtExit R y₀`. -/
private theorem gradAt_lam'_eval {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (y₀ : K) (i : Fin 7) :
    gradAt R ![g5 2, g5 4, g5 4, g5 4, m3Solve R, m3Solve R, m3Solve R]
        (algebraMap K (RatFn (Fin 5) K) y₀) i =
      -aeval (![g5 2, g5 4, m3Solve R] : Fin 3 → RatFn (Fin 5) K)
          (aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2, 0] : Fin 8 → MvPolynomial (Fin 3) K)
            (pderiv i.castSucc (evalAtExit R y₀))) /
        aeval (![g5 2, g5 4, g5 4, g5 4, m3Solve R, m3Solve R, m3Solve R] :
          Fin 7 → RatFn (Fin 5) K) (pivot7Free R) := by
  set L₅ := RatFn (Fin 5) K
  set r' : L₅ := m3Solve R
  set lam' : Fin 7 → L₅ := ![g5 2, g5 4, g5 4, g5 4, r', r', r']
  dsimp [gradAt]
  congr 1
  rw [evalAtExit_eq_linear hR y₀, map_add, pderiv_C_mul]
  have hpd_ren : ∀ P : MvPolynomial (Fin 7) K,
      pderiv i.castSucc (rename Fin.castSucc P) = rename Fin.castSucc (pderiv i P) := fun P ↦ by
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp =>
      simp only [map_mul, rename_X, pderiv_mul, hp, pderiv_X]
      by_cases hij : j = i
      · subst hij; simp
      · have hij' : j.castSucc ≠ i.castSucc := fun eq ↦ hij (Fin.castSucc_injective _ eq)
        simp [hij, hij']
  rw [hpd_ren, hpd_ren]
  have hcomp : ∀ P : MvPolynomial (Fin 7) K,
      aeval (![g5 2, g5 4, r'] : Fin 3 → L₅)
        (aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2, 0] : Fin 8 → MvPolynomial (Fin 3) K)
          (rename Fin.castSucc P)) = aeval lam' P := fun P ↦ by
    have hhom : (aeval (![g5 2, g5 4, r'] : Fin 3 → L₅)).comp
        ((aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2, 0] : Fin 8 → MvPolynomial (Fin 3) K)).comp
          (rename Fin.castSucc)) = aeval lam' := by
      apply MvPolynomial.algHom_ext
      intro j; fin_cases j <;> simp [lam', r']
    exact AlgHom.congr_fun hhom P
  change -((aeval lam') ((pderiv i) (const7Free R)) +
        (algebraMap K L₅) y₀ * (aeval lam') ((pderiv i) (pivot7Free R))) =
      -(aeval (![g5 2, g5 4, r'] : Fin 3 → L₅))
          ((aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2, 0] : Fin 8 → MvPolynomial (Fin 3) K))
            (C y₀ * (rename Fin.castSucc) ((pderiv i) (pivot7Free R)) +
              (rename Fin.castSucc) ((pderiv i) (const7Free R))))
  rw [map_add (aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2, 0] : Fin 8 → MvPolynomial (Fin 3) K)),
    map_mul (aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2, 0] : Fin 8 → MvPolynomial (Fin 3) K)),
    aeval_C, MvPolynomial.algebraMap_eq,
    map_add (aeval (![g5 2, g5 4, r'] : Fin 3 → L₅)),
    map_mul (aeval (![g5 2, g5 4, r'] : Fin 3 → L₅)),
    aeval_C, hcomp, hcomp]
  ring

omit [CharZero K] in
/-- Helper: if `7 ∉ Q.vars` and `rename levelMap Q = 0`, then `Q` vanishes on `(X 0, X 1³, X 2³, 0)`. -/
private theorem level_eval_eq_zero_of_rename_levelMap (Q : MvPolynomial (Fin 8) K)
    (h7Q : (7 : Fin 8) ∉ Q.vars) (hQ0 : rename levelMap Q = 0) :
    aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2, 0] : Fin 8 → MvPolynomial (Fin 3) K) Q = 0 := by
  have hev := (eval_genLower8_eq_zero_iff h7Q).mpr hQ0
  have hhom : (MvPolynomial.eval (genLower8 (K := K))).comp
      (MvPolynomial.map (algebraMap K (RatFn (Fin 3) K))) =
      (algebraMap (MvPolynomial (Fin 3) K) (RatFn (Fin 3) K)).comp
        (aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2, 0] : Fin 8 → MvPolynomial (Fin 3) K)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.map_C, eval_C, aeval_C]
      exact IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 3) K) (RatFn (Fin 3) K) c
    · intro j; fin_cases j <;> simp [genLower8, lowerLevel7, genX, genP, genQ]
  rw [← RingHom.comp_apply, hhom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe] at hev
  exact (IsFractionRing.injective (MvPolynomial (Fin 3) K) (RatFn (Fin 3) K)) (by simpa using hev)

omit [CharZero K] in
/-- Helper: `gradAt R lam' y₀5 3 ≠ 0` when `lowerGrad R y₀ 2 ≠ 0`. -/
private theorem gradAt_lam'_three_ne_zero {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) {y₀ : K}
    (hLP : HasLowerPivotNonzero R) (hCE : rename levelMap (evalAtExit R y₀) = 0)
    (hc : lowerGrad R y₀ 2 ≠ 0) :
    gradAt R ![g5 2, g5 4, g5 4, g5 4, m3Solve R, m3Solve R, m3Solve R]
      (algebraMap K (RatFn (Fin 5) K) y₀) 3 ≠ 0 := by
  have hAlam'_ne : aeval (![g5 2, g5 4, g5 4, g5 4, m3Solve R, m3Solve R, m3Solve R] :
      Fin 7 → RatFn (Fin 5) K) (pivot7Free R) ≠ 0 := up4_pivot_ne_zero hR hLP hCE hc
  rw [gradAt_lam'_eval hR y₀ 3]
  intro h0
  rw [div_eq_zero_iff] at h0
  have hnum0 : aeval (![g5 2, g5 4, m3Solve R] : Fin 3 → RatFn (Fin 5) K)
      (aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2, 0] : Fin 8 → MvPolynomial (Fin 3) K)
        (pderiv 3 (evalAtExit R y₀))) = 0 := by
    rcases h0 with hneg | hpiv
    · exact neg_eq_zero.mp hneg
    · exact absurd hpiv hAlam'_ne
  have hpoly0 : aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2, 0] : Fin 8 → MvPolynomial (Fin 3) K)
      (pderiv 3 (evalAtExit R y₀)) = 0 :=
    aeval_p'_q'_r'_injective hR hLP hCE hc (by rw [map_zero]; exact hnum0)
  apply hc
  unfold lowerGrad
  have hev3 : MvPolynomial.eval (genLower8 (K := K))
      (MvPolynomial.map (algebraMap K (RatFn (Fin 3) K)) (pderiv 3 (evalAtExit R y₀))) = 0 := by
    have hhom : (MvPolynomial.eval (genLower8 (K := K))).comp
        (MvPolynomial.map (algebraMap K (RatFn (Fin 3) K))) =
        (algebraMap (MvPolynomial (Fin 3) K) (RatFn (Fin 3) K)).comp
          (aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2, 0] : Fin 8 → MvPolynomial (Fin 3) K)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.map_C, eval_C, aeval_C]
        exact IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 3) K) (RatFn (Fin 3) K) c
      · intro j; fin_cases j <;> simp [genLower8, lowerLevel7, genX, genP, genQ]
    rw [← RingHom.comp_apply, hhom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, hpoly0, map_zero]
  change -MvPolynomial.eval (genLower8 (K := K))
      (MvPolynomial.map (algebraMap K (RatFn (Fin 3) K)) (pderiv 3 (evalAtExit R y₀))) /
    genLowerPivot R = 0
  rw [hev3, neg_zero, zero_div]

omit [CharZero K] in
/-- Helper: properties of the gradient `h = gradAt R lam' y₀5` on the level locus `lam'`. -/
private theorem gradAt_lam'_props {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) {y₀ : K}
    (hLP : HasLowerPivotNonzero R) (hCE : rename levelMap (evalAtExit R y₀) = 0)
    (hc : lowerGrad R y₀ 2 ≠ 0)
    (h3 : lowerGrad R y₀ 3 = 0) (h4 : lowerGrad R y₀ 4 = 0) (h5 : lowerGrad R y₀ 5 = 0) :
    gradAt R ![g5 2, g5 4, g5 4, g5 4, m3Solve R, m3Solve R, m3Solve R]
        (algebraMap K (RatFn (Fin 5) K) y₀) 0 = 0 ∧
    gradAt R ![g5 2, g5 4, g5 4, g5 4, m3Solve R, m3Solve R, m3Solve R]
        (algebraMap K (RatFn (Fin 5) K) y₀) 4 = 0 ∧
    gradAt R ![g5 2, g5 4, g5 4, g5 4, m3Solve R, m3Solve R, m3Solve R]
        (algebraMap K (RatFn (Fin 5) K) y₀) 5 = 0 ∧
    gradAt R ![g5 2, g5 4, g5 4, g5 4, m3Solve R, m3Solve R, m3Solve R]
        (algebraMap K (RatFn (Fin 5) K) y₀) 6 = 0 ∧
    gradAt R ![g5 2, g5 4, g5 4, g5 4, m3Solve R, m3Solve R, m3Solve R]
        (algebraMap K (RatFn (Fin 5) K) y₀) 1 +
      gradAt R ![g5 2, g5 4, g5 4, g5 4, m3Solve R, m3Solve R, m3Solve R]
        (algebraMap K (RatFn (Fin 5) K) y₀) 2 +
      gradAt R ![g5 2, g5 4, g5 4, g5 4, m3Solve R, m3Solve R, m3Solve R]
        (algebraMap K (RatFn (Fin 5) K) y₀) 3 = 0 ∧
    gradAt R ![g5 2, g5 4, g5 4, g5 4, m3Solve R, m3Solve R, m3Solve R]
        (algebraMap K (RatFn (Fin 5) K) y₀) 3 ≠ 0 := by
  set L₅ := RatFn (Fin 5) K
  set r' : L₅ := m3Solve R
  set lam' : Fin 7 → L₅ := ![g5 2, g5 4, g5 4, g5 4, r', r', r']
  set h := gradAt R lam' (algebraMap K L₅ y₀)
  have hh_eval : ∀ i : Fin 7,
      h i = -aeval (![g5 2, g5 4, r'] : Fin 3 → L₅)
          (aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2, 0] : Fin 8 → MvPolynomial (Fin 3) K)
            (pderiv i.castSucc (evalAtExit R y₀))) /
        aeval lam' (pivot7Free R) := fun i ↦ gradAt_lam'_eval hR y₀ i
  have hh0 : h 0 = 0 := by
    rw [hh_eval 0]
    have hpd0_ren : rename levelMap (pderiv 0 (evalAtExit R y₀)) = 0 := by
      have hcomm : ∀ P : MvPolynomial (Fin 8) K,
          pderiv 0 (rename levelMap P) = rename levelMap (pderiv 0 P) := fun P ↦ by
        induction P using MvPolynomial.induction_on with
        | C c => simp
        | add p q hp hq => simp only [map_add, hp, hq]
        | mul_X p j hp =>
          simp only [map_mul, rename_X, pderiv_mul, hp, pderiv_X]
          fin_cases j <;> simp [levelMap]
      rw [← hcomm, hCE, map_zero]
    change -aeval (![g5 2, g5 4, r'] : Fin 3 → L₅)
        (aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2, 0] : Fin 8 → MvPolynomial (Fin 3) K)
          (pderiv 0 (evalAtExit R y₀))) / aeval lam' (pivot7Free R) = 0
    rw [level_eval_eq_zero_of_rename_levelMap _ (notMem_vars_pderiv_of_notMem (notMem_vars_evalAtExit R y₀)) hpd0_ren,
      map_zero, neg_zero, zero_div]
  have hh_pair : ∀ (i : Fin 6), lowerGrad R y₀ i = 0 → h i.succ = 0 := fun i hi0 ↦ by
    rw [hh_eval i.succ]
    have ha₀ : genLowerPivot R ≠ 0 := eval_lowerLevel7_pivot7Free_ne_zero hR hLP
    unfold lowerGrad at hi0
    rw [div_eq_zero_iff] at hi0
    have hnum0 : MvPolynomial.eval (genLower8 (K := K))
        (MvPolynomial.map (algebraMap K (RatFn (Fin 3) K))
          (pderiv i.succ.castSucc (evalAtExit R y₀))) = 0 := by
      rcases hi0 with hneg | hpiv
      · exact neg_eq_zero.mp hneg
      · exact absurd hpiv ha₀
    have hren0 := (eval_genLower8_eq_zero_iff
      (notMem_vars_pderiv_of_notMem (notMem_vars_evalAtExit R y₀))).mp hnum0
    rw [level_eval_eq_zero_of_rename_levelMap _ (notMem_vars_pderiv_of_notMem (notMem_vars_evalAtExit R y₀)) hren0,
      map_zero, neg_zero, zero_div]
  have hh4 : h 4 = 0 := hh_pair 3 h3
  have hh5 : h 5 = 0 := hh_pair 4 h4
  have hh6 : h 6 = 0 := hh_pair 5 h5
  have hh123 : h 1 + h 2 + h 3 = 0 := by
    rw [hh_eval 1, hh_eval 2, hh_eval 3, ← add_div, ← add_div]
    have hsum0 : rename levelMap
        (pderiv 1 (evalAtExit R y₀) + pderiv 2 (evalAtExit R y₀) + pderiv 3 (evalAtExit R y₀)) = 0 := by
      rw [← pderiv_one_rename_levelMap, hCE, map_zero]
    have h7s : (7 : Fin 8) ∉ (pderiv 1 (evalAtExit R y₀) + pderiv 2 (evalAtExit R y₀) +
        pderiv 3 (evalAtExit R y₀)).vars := by
      intro hm
      have h7e := notMem_vars_evalAtExit R y₀
      rcases Finset.mem_union.mp (Finset.mem_of_subset (vars_add_subset _ _) hm) with h12 | h3'
      · rcases Finset.mem_union.mp (Finset.mem_of_subset (vars_add_subset _ _) h12) with h1' | h2'
        · exact notMem_vars_pderiv_of_notMem h7e h1'
        · exact notMem_vars_pderiv_of_notMem h7e h2'
      · exact notMem_vars_pderiv_of_notMem h7e h3'
    have h30 := congrArg (aeval (![g5 2, g5 4, r'] : Fin 3 → L₅))
      (level_eval_eq_zero_of_rename_levelMap _ h7s hsum0)
    simp only [map_add, map_zero] at h30
    change (-aeval (![g5 2, g5 4, r'] : Fin 3 → L₅)
            (aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2, 0] : Fin 8 → MvPolynomial (Fin 3) K)
              (pderiv 1 (evalAtExit R y₀))) +
          -aeval (![g5 2, g5 4, r'] : Fin 3 → L₅)
            (aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2, 0] : Fin 8 → MvPolynomial (Fin 3) K)
              (pderiv 2 (evalAtExit R y₀))) +
          -aeval (![g5 2, g5 4, r'] : Fin 3 → L₅)
            (aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2, 0] : Fin 8 → MvPolynomial (Fin 3) K)
              (pderiv 3 (evalAtExit R y₀)))) /
        aeval lam' (pivot7Free R) = 0
    have hnum : -aeval (![g5 2, g5 4, r'] : Fin 3 → L₅)
          (aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2, 0] : Fin 8 → MvPolynomial (Fin 3) K)
            (pderiv 1 (evalAtExit R y₀))) +
        -aeval (![g5 2, g5 4, r'] : Fin 3 → L₅)
          (aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2, 0] : Fin 8 → MvPolynomial (Fin 3) K)
            (pderiv 2 (evalAtExit R y₀))) +
        -aeval (![g5 2, g5 4, r'] : Fin 3 → L₅)
          (aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2, 0] : Fin 8 → MvPolynomial (Fin 3) K)
            (pderiv 3 (evalAtExit R y₀))) = 0 := by
      linear_combination -h30
    rw [hnum, zero_div]
  exact ⟨hh0, hh4, hh5, hh6, hh123, gradAt_lam'_three_ne_zero hR hLP hCE hc⟩

/-- Helper: `m 3 ≠ 0` (since `m 3 = ∂_{p'} r' ≠ 0`). -/
private theorem gradAt_m3_ne_zero {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) {y₀ : K}
    (hLP : HasLowerPivotNonzero R) (hCE : rename levelMap (evalAtExit R y₀) = 0)
    (hc : lowerGrad R y₀ 2 ≠ 0) :
    gradAt R ![g5 0, g5 1, g5 1, g5 2, g5 3, g5 4, g5 4] (m3Solve R) 3 ≠ 0 := by
  set L₅ := RatFn (Fin 5) K
  set r' : L₅ := m3Solve R
  set μ₃ : Fin 7 → L₅ := ![g5 0, g5 1, g5 1, g5 2, g5 3, g5 4, g5 4]
  have hAμ₃_ne : aeval μ₃ (pivot7Free R) ≠ 0 := by
    have h1 := eval_z0Vec_lowerA_ne_zero hR hLP 1
    rw [lowerA_eq_rename hR 1, aeval_rename] at h1
    have hcomp : z0Vec (K := K) ∘ lowerFaceMap 1 = μ₃ := by
      funext i; fin_cases i <;> rfl
    rwa [hcomp] at h1
  dsimp [gradAt]
  intro h0
  rw [div_eq_zero_iff] at h0
  have hnum0 : aeval μ₃ (pderiv 3 (const7Free R)) + r' * aeval μ₃ (pderiv 3 (pivot7Free R)) = 0 := by
    rcases h0 with hneg | hpiv
    · exact neg_eq_zero.mp hneg
    · exact absurd hpiv hAμ₃_ne
  have hpd2_m3 : ∀ P : MvPolynomial (Fin 7) K,
      algebraMap (MvPolynomial (Fin 5) K) L₅ (pderiv 2 (aeval m3Vec P)) =
        aeval μ₃ (pderiv 3 P) := fun P ↦ by
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp =>
      simp only [map_mul, aeval_X, pderiv_mul, pderiv_X, map_add, hp]
      have hcomp : algebraMap (MvPolynomial (Fin 5) K) L₅ (aeval m3Vec p) = aeval μ₃ p := by
        have hhom : (algebraMap (MvPolynomial (Fin 5) K) L₅).comp (aeval (R := K) (m3Vec (K := K))).toRingHom =
            (aeval μ₃).toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro c
            simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
            exact (IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 5) K) L₅ c).symm
          · intro i; fin_cases i <;> simp [m3Vec, μ₃, g5, L₅]
        exact RingHom.congr_fun hhom p
      rw [hcomp]
      fin_cases j <;> simp [m3Vec, μ₃, g5, L₅]
  rw [← hpd2_m3 (const7Free R), ← hpd2_m3 (pivot7Free R)] at hnum0
  change algebraMap (MvPolynomial (Fin 5) K) L₅ (pderiv 2 (m3B R)) +
    (-algebraMap (MvPolynomial (Fin 5) K) L₅ (m3B R) /
      algebraMap (MvPolynomial (Fin 5) K) L₅ (m3A R)) *
      algebraMap (MvPolynomial (Fin 5) K) L₅ (pderiv 2 (m3A R)) = 0 at hnum0
  have hA5_ne : algebraMap (MvPolynomial (Fin 5) K) L₅ (m3A R) ≠ 0 := fun hz ↦
    m3A_ne_zero hR hLP ((IsFractionRing.injective (MvPolynomial (Fin 5) K) L₅) (by simpa using hz))
  have hcl : algebraMap (MvPolynomial (Fin 5) K) L₅
      (m3A R * pderiv 2 (-m3B R) - (-m3B R) * pderiv 2 (m3A R)) = 0 := by
    simp only [map_sub, map_mul, map_neg]
    have hmul := congrArg (fun x ↦ -algebraMap (MvPolynomial (Fin 5) K) L₅ (m3A R) * x) hnum0
    rw [mul_zero] at hmul
    have hdiv : algebraMap (MvPolynomial (Fin 5) K) L₅ (m3A R) *
        (-algebraMap (MvPolynomial (Fin 5) K) L₅ (m3B R) /
          algebraMap (MvPolynomial (Fin 5) K) L₅ (m3A R)) =
        -algebraMap (MvPolynomial (Fin 5) K) L₅ (m3B R) := mul_div_cancel₀ _ hA5_ne
    linear_combination hmul +
      algebraMap (MvPolynomial (Fin 5) K) L₅ (pderiv 2 (m3A R)) * hdiv
  exact m3_pderiv2_num_ne_zero hR hLP hCE hc
    ((IsFractionRing.injective (MvPolynomial (Fin 5) K) L₅) (by simpa using hcl))

omit [CharZero K] in
/-- Helper: constant and order-1 coefficients of `aeval u P` for a 7-tuple of power series. -/
private theorem powerSeries_aeval_c01 (u : Fin 7 → PowerSeries (RatFn (Fin 5) K))
    (u0 u1 : Fin 7 → RatFn (Fin 5) K)
    (h0 : ∀ i, PowerSeries.coeff 0 (u i) = u0 i)
    (h1 : ∀ i, PowerSeries.coeff 1 (u i) = u1 i)
    (P : MvPolynomial (Fin 7) K) :
    PowerSeries.coeff 0 (aeval u P) = aeval u0 P ∧
    PowerSeries.coeff 1 (aeval u P) = ∑ i : Fin 7, aeval u0 (pderiv i P) * u1 i := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    constructor
    · rw [aeval_C, aeval_C, IsScalarTower.algebraMap_apply K (RatFn (Fin 5) K) (PowerSeries _)]
      exact PowerSeries.coeff_zero_C _
    · rw [aeval_C, IsScalarTower.algebraMap_apply K (RatFn (Fin 5) K) (PowerSeries _)]
      change PowerSeries.coeff 1 (PowerSeries.C (algebraMap K (RatFn (Fin 5) K) c)) = _
      rw [PowerSeries.coeff_C, ite_eq_right one_ne_zero]
      symm; refine Finset.sum_eq_zero fun i _ ↦ by simp
  | add p q hp hq =>
    constructor
    · simp only [map_add, hp.1, hq.1]
    · simp only [map_add, hp.2, hq.2, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    constructor
    · rw [map_mul (aeval u), aeval_X, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff, hp.1, h0, map_mul (aeval u0), aeval_X]
    · rw [map_mul (aeval u), aeval_X, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hp.1, hp.2, h0, h1]
      have hrhs : ∀ i : Fin 7,
          aeval u0 (pderiv i (p * X j)) * u1 i =
          aeval u0 (pderiv i p) * u1 i * u0 j + aeval u0 p * (if i = j then u1 j else 0) := fun i ↦ by
        rw [pderiv_mul, pderiv_X, map_add, map_mul, map_mul, aeval_X, add_mul]
        congr 1
        · ring
        · by_cases hij : i = j
          · subst hij; simp
          · rw [Pi.single_eq_of_ne (Ne.symm hij), map_zero, mul_zero, zero_mul,
              ite_eq_right hij, mul_zero]
      simp_rw [hrhs, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      have hsumj : (∑ i : Fin 7, if i = j then u1 j else 0) = u1 j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; exact ite_eq_right hij
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hsumj, add_comm]

omit [CharZero K] in
/-- Helper: `B(lam') + y₀5 * A(lam') = 0` on the level locus `lam'`. -/
private theorem eval_lam'_const_add_y0_pivot {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) {y₀ : K}
    (hCE : rename levelMap (evalAtExit R y₀) = 0) :
    aeval (![g5 2, g5 4, g5 4, g5 4, m3Solve R, m3Solve R, m3Solve R] : Fin 7 → RatFn (Fin 5) K)
        (const7Free R) +
      algebraMap K (RatFn (Fin 5) K) y₀ *
        aeval (![g5 2, g5 4, g5 4, g5 4, m3Solve R, m3Solve R, m3Solve R] : Fin 7 → RatFn (Fin 5) K)
          (pivot7Free R) = 0 := by
  set L₅ := RatFn (Fin 5) K
  set r' : L₅ := m3Solve R
  set lam' : Fin 7 → L₅ := ![g5 2, g5 4, g5 4, g5 4, r', r', r']
  have hcomp : aeval lam' (C y₀ * pivot7Free R + const7Free R) =
      aeval (![g5 2, g5 4, r'] : Fin 3 → L₅) (m3ToLvl (m3Exit R y₀)) := by
    rw [m3Exit_eq_aeval_evalAtExit hR y₀, evalAtExit_eq_linear hR y₀]
    have hhom : (aeval (![g5 2, g5 4, r'] : Fin 3 → L₅)).comp
        ((m3ToLvl (K := K)).comp (aeval m3Vec8)) =
        (aeval lam').comp (dropLast 7) := by
      apply MvPolynomial.algHom_ext
      intro i
      cases i using Fin.lastCases with
      | last =>
        simp only [AlgHom.comp_apply, dropLast, aeval_X, Fin.snoc_last, map_zero]
        change aeval ![g5 2, g5 4, r'] (m3ToLvl (m3Vec8 (7 : Fin 8))) = 0
        simp [m3Vec8]
      | cast u =>
        simp only [AlgHom.comp_apply, dropLast, aeval_X, Fin.snoc_castSucc]
        fin_cases u <;> simp [m3ToLvl, m3Vec8, lam']
    have hdrop : dropLast 7 (C y₀ * rename Fin.castSucc (pivot7Free R) +
        rename Fin.castSucc (const7Free R)) = C y₀ * pivot7Free R + const7Free R := by
      have hdr : ∀ P : MvPolynomial (Fin 7) K, dropLast 7 (rename Fin.castSucc P) = P :=
        fun P ↦ by
          unfold dropLast; rw [aeval_rename]
          have hc : (Fin.snoc (X : Fin 7 → MvPolynomial (Fin 7) K) 0) ∘ Fin.castSucc = X := by
            funext j; exact Fin.snoc_castSucc _ _ _
          rw [hc, aeval_X_left]; rfl
      rw [map_add, map_mul, hdr, hdr]; simp [dropLast, MvPolynomial.algebraMap_eq]
    rw [← hdrop]
    exact (AlgHom.congr_fun hhom _).symm
  rw [m3ToLvl_m3Exit hR hCE, map_zero] at hcomp
  rw [map_add, map_mul, aeval_C] at hcomp
  linear_combination hcomp

omit [CharZero K] in
/-- Helper: chain rule for `pderiv k (rename (lowerFaceMap ℓ) P)`. -/
private theorem pderiv_rename_lowerFaceMap (k : Fin 11) (ℓ : Fin 4) (P : MvPolynomial (Fin 7) K) :
    pderiv k (rename (lowerFaceMap ℓ) P) =
      ∑ j : Fin 7, if lowerFaceMap ℓ j = k then
        rename (lowerFaceMap ℓ) (pderiv j P) else 0 := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  | mul_X p j hp =>
    simp only [map_mul, rename_X, pderiv_mul, hp, pderiv_X]
    rw [Finset.sum_mul]
    have hxr : rename (lowerFaceMap ℓ) p *
        Pi.single (M := fun _ ↦ MvPolynomial (Fin 11) K) k 1 (lowerFaceMap ℓ j) =
        ∑ u : Fin 7, if lowerFaceMap ℓ u = k then
          rename (lowerFaceMap ℓ) p *
            rename (lowerFaceMap ℓ) (Pi.single (M := fun _ ↦ MvPolynomial (Fin 7) K) u 1 j)
          else 0 := by
      rw [Finset.sum_eq_single j]
      · rw [Pi.single_eq_same, map_one, mul_one]
        by_cases hjk : lowerFaceMap ℓ j = k
        · rw [ite_eq_left hjk, hjk, Pi.single_eq_same, mul_one]
        · rw [ite_eq_right hjk, Pi.single_eq_of_ne hjk, mul_zero]
      · intro u _ huj
        split_ifs
        · rw [Pi.single_eq_of_ne (Ne.symm huj), map_zero, mul_zero]
        · rfl
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hxr, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> simp [map_add, map_mul]

/-- Helper: constant and order-1 coefficients of the lower formal solutions `Y ℓ` along `z0Pert k`. -/
private theorem y_pert_c01 {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) {y₀ : K}
    (hLP : HasLowerPivotNonzero R) (hCE : rename levelMap (evalAtExit R y₀) = 0)
    (k : Fin 11) (hk : k ∈ ({4, 7, 9, 10} : Finset (Fin 11)))
    (Y : Fin 4 → PowerSeries (RatFn (Fin 5) K))
    (hY_mul : ∀ ℓ : Fin 4,
      aeval (z0Pert (K := K) k) (lowerA (evalP R) ℓ) * Y ℓ =
        -aeval (z0Pert (K := K) k) (lowerB (evalP R) ℓ)) :
    (∀ ℓ : Fin 4, PowerSeries.coeff 0 (Y ℓ) =
      if ℓ = 0 then algebraMap K (RatFn (Fin 5) K) y₀ else m3Solve R) ∧
    (∀ ℓ : Fin 4, PowerSeries.coeff 1 (Y ℓ) =
      if ℓ = 0 then 0 else ∑ j : Fin 7, if lowerFaceMap ℓ j = k then
        gradAt R ![g5 0, g5 1, g5 1, g5 2, g5 3, g5 4, g5 4] (m3Solve R) j else 0) := by
  let L₅ := RatFn (Fin 5) K
  let y₀5 : L₅ := algebraMap K L₅ y₀
  let r' : L₅ := m3Solve R
  let μ₃ : Fin 7 → L₅ := ![g5 0, g5 1, g5 1, g5 2, g5 3, g5 4, g5 4]
  have hAμ₃_ne : aeval μ₃ (pivot7Free R) ≠ 0 := by
    have h1 := eval_z0Vec_lowerA_ne_zero hR hLP 1
    rw [lowerA_eq_rename hR 1, aeval_rename] at h1
    have hcomp : z0Vec (K := K) ∘ lowerFaceMap 1 = μ₃ := by funext i; fin_cases i <;> rfl
    rwa [hcomp] at h1
  have hlow := eval_z0Vec_lowSolve hR hLP hCE
  have hY_c0 : ∀ ℓ : Fin 4, PowerSeries.coeff 0 (Y ℓ) = if ℓ = 0 then y₀5 else r' := fun ℓ ↦ by
    have hmul := congrArg (PowerSeries.coeff 0) (hY_mul ℓ)
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, map_neg,
      coeff0_aeval_z0Pert, coeff0_aeval_z0Pert] at hmul
    have hAℓ := eval_z0Vec_lowerA_ne_zero hR hLP ℓ
    by_cases hℓ : ℓ = 0
    · subst hℓ; rw [ite_eq_left rfl]; dsimp [y₀5]; rw [← hlow.1, eq_div_iff hAℓ]; linear_combination hmul
    · rw [ite_eq_right hℓ]; dsimp [r']; rw [← hlow.2 ℓ hℓ, eq_div_iff hAℓ]; linear_combination hmul
  refine ⟨hY_c0, fun ℓ ↦ ?_⟩
  have hmul := congrArg (PowerSeries.coeff 1) (hY_mul ℓ)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, map_neg, coeff0_aeval_z0Pert, coeff1_aeval_z0Pert,
    coeff1_aeval_z0Pert, hY_c0] at hmul
  have hAℓ := eval_z0Vec_lowerA_ne_zero hR hLP ℓ
  by_cases hℓ : ℓ = 0
  · subst hℓ
    have hnot : ∀ j : Fin 7, lowerFaceMap 0 j ≠ k := fun j ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl <;> fin_cases j <;> decide
    rw [lowerA_eq_rename hR 0, lowerB_eq_rename hR 0,
      pderiv_rename_lowerFaceMap, pderiv_rename_lowerFaceMap] at hmul
    simp only [hnot, ↓reduceIte, Finset.sum_const_zero, map_zero, zero_mul, add_zero,
      neg_zero] at hmul
    have hY10 : PowerSeries.coeff 1 (Y 0) = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (by simpa [lowerA_eq_rename hR 0] using hAℓ)
    simpa using hY10
  · have hcomp : z0Vec (K := K) ∘ lowerFaceMap ℓ = μ₃ := by
      funext j
      fin_cases ℓ
      · exact absurd rfl hℓ
      all_goals fin_cases j <;> rfl
    rw [ite_eq_right hℓ, lowerA_eq_rename hR ℓ, lowerB_eq_rename hR ℓ,
      pderiv_rename_lowerFaceMap, pderiv_rename_lowerFaceMap,
      map_sum, map_sum, aeval_rename, hcomp] at hmul
    simp only [ite_eq_right hℓ, gradAt]
    apply mul_left_cancel₀ hAμ₃_ne
    rw [Finset.mul_sum]
    have hrhs : ∑ j : Fin 7, aeval μ₃ (pivot7Free R) *
        (if lowerFaceMap ℓ j = k then
          -(aeval μ₃ (pderiv j (const7Free R)) + r' * aeval μ₃ (pderiv j (pivot7Free R))) /
            aeval μ₃ (pivot7Free R)
        else 0) =
        -(∑ j : Fin 7, aeval (z0Vec (K := K))
            (if lowerFaceMap ℓ j = k then
              rename (lowerFaceMap ℓ) (pderiv j (const7Free R)) else 0)) -
        (∑ j : Fin 7, aeval (z0Vec (K := K))
            (if lowerFaceMap ℓ j = k then
              rename (lowerFaceMap ℓ) (pderiv j (pivot7Free R)) else 0)) * r' := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjk : lowerFaceMap ℓ j = k
      · rw [ite_eq_left hjk, ite_eq_left hjk, ite_eq_left hjk, aeval_rename, aeval_rename,
          hcomp, mul_div_cancel₀ _ hAμ₃_ne]
        ring
      · simp [hjk]
    rw [hrhs]
    linear_combination hmul

/-- Helper: first-order differentiation of `T_{l₁} = T_{l₂}` along `z0Pert k` for `k ∈ {4, 7, 9, 10}`. -/
private theorem top_deriv_eq_of_pure_singleton {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hGA : GenericAgree (evalP R)) {y₀ : K} (hLP : HasLowerPivotNonzero R)
    (hCE : rename levelMap (evalAtExit R y₀) = 0) (hc : lowerGrad R y₀ 2 ≠ 0)
    (k : Fin 11) (l₁ l₂ : Fin 4) (hk : k ∈ ({4, 7, 9, 10} : Finset (Fin 11))) :
    let L₅ := RatFn (Fin 5) K
    let y₀5 : L₅ := algebraMap K L₅ y₀
    let r' : L₅ := m3Solve R
    let m := gradAt R ![g5 0, g5 1, g5 1, g5 2, g5 3, g5 4, g5 4] r'
    let n := gradAt R ![g5 1, g5 3, g5 3, g5 4, y₀5, r', r'] y₀5
    let h := gradAt R ![g5 2, g5 4, g5 4, g5 4, r', r', r'] y₀5
    let dy : Fin 4 → L₅ := fun ℓ ↦
      if ℓ = 0 then 0 else ∑ j : Fin 7, if lowerFaceMap ℓ j = k then m j else 0
    let u1 : Fin 4 → Fin 7 → L₅ :=
      ![![if k = 1 then 1 else 0, if k = 5 then 1 else 0, if k = 6 then 1 else 0,
          if k = 7 then 1 else 0, dy 0, dy 1, dy 2],
        ![if k = 2 then 1 else 0, if k = 5 then 1 else 0, if k = 8 then 1 else 0,
          if k = 9 then 1 else 0, dy 0, dy 1, dy 3],
        ![if k = 3 then 1 else 0, if k = 6 then 1 else 0, if k = 8 then 1 else 0,
          if k = 10 then 1 else 0, dy 0, dy 2, dy 3],
        ![if k = 4 then 1 else 0, if k = 7 then 1 else 0, if k = 9 then 1 else 0,
          if k = 10 then 1 else 0, dy 1, dy 2, dy 3]]
    (∑ i : Fin 7, (if l₁ = 3 then h i else n i) * u1 l₁ i) =
    (∑ i : Fin 7, (if l₂ = 3 then h i else n i) * u1 l₂ i) := by
  intro L₅ y₀5 r' m n h dy u1
  set μ₃ : Fin 7 → L₅ := ![g5 0, g5 1, g5 1, g5 2, g5 3, g5 4, g5 4]
  set ν : Fin 7 → L₅ := ![g5 1, g5 3, g5 3, g5 4, y₀5, r', r']
  set lam' : Fin 7 → L₅ := ![g5 2, g5 4, g5 4, g5 4, r', r', r']
  have hAν_ne : aeval ν (pivot7Free R) ≠ 0 := up1_pivot_ne_zero hR hGA hLP hCE hc
  have hAlam'_ne : aeval lam' (pivot7Free R) ≠ 0 := up4_pivot_ne_zero hR hLP hCE hc
  have hAμ₃_ne : aeval μ₃ (pivot7Free R) ≠ 0 := by
    have h1 := eval_z0Vec_lowerA_ne_zero hR hLP 1
    rw [lowerA_eq_rename hR 1, aeval_rename] at h1
    have hcomp : z0Vec (K := K) ∘ lowerFaceMap 1 = μ₃ := by
      funext i; fin_cases i <;> rfl
    rwa [hcomp] at h1
  have hlowDen_z0 : aeval (z0Vec (K := K)) (lowDen R) ≠ 0 := by
    simp only [lowDen, map_mul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (eval_z0Vec_lowerA_ne_zero hR hLP 0) (eval_z0Vec_lowerA_ne_zero hR hLP 1))
      (eval_z0Vec_lowerA_ne_zero hR hLP 2)) (eval_z0Vec_lowerA_ne_zero hR hLP 3)
  have hq0 : lowDen R ≠ 0 := fun h0 ↦ hlowDen_z0 (by rw [h0, map_zero])
  have hlow := eval_z0Vec_lowSolve hR hLP hCE
  have hunit_q : IsUnit (aeval (z0Pert (K := K) k) (lowDen R)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
      coeff0_aeval_z0Pert]
    exact isUnit_iff_ne_zero.mpr hlowDen_z0
  let ψ : Localization.Away (lowDen R) →+* PowerSeries L₅ :=
    IsLocalization.Away.lift (lowDen R) hunit_q
  have hψ_alg : ∀ f : MvPolynomial (Fin 11) K,
      ψ (algebraMap _ (Localization.Away (lowDen R)) f) = aeval (z0Pert k) f := fun f ↦
    IsLocalization.Away.lift_eq (lowDen R) hunit_q f
  have hunit_lowA : ∀ ℓ : Fin 4, IsUnit (aeval (z0Pert (K := K) k) (lowerA (evalP R) ℓ)) :=
    fun ℓ ↦ by
      rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
        coeff0_aeval_z0Pert]
      exact isUnit_iff_ne_zero.mpr (eval_z0Vec_lowerA_ne_zero hR hLP ℓ)
  let Y : Fin 4 → PowerSeries L₅ := fun ℓ ↦
    -aeval (z0Pert k) (lowerB (evalP R) ℓ) * (((hunit_lowA ℓ).unit⁻¹ : (PowerSeries L₅)ˣ) : PowerSeries L₅)
  have hY_mul : ∀ ℓ : Fin 4,
      aeval (z0Pert k) (lowerA (evalP R) ℓ) * Y ℓ = -aeval (z0Pert k) (lowerB (evalP R) ℓ) :=
    fun ℓ ↦ by
      dsimp [Y]
      have hu : aeval (z0Pert k) (lowerA (evalP R) ℓ) *
          (((hunit_lowA ℓ).unit⁻¹ : (PowerSeries L₅)ˣ) : PowerSeries L₅) = 1 :=
        (hunit_lowA ℓ).mul_val_inv
      calc
        aeval (z0Pert k) (lowerA (evalP R) ℓ) *
            (-aeval (z0Pert k) (lowerB (evalP R) ℓ) *
              (((hunit_lowA ℓ).unit⁻¹ : (PowerSeries L₅)ˣ) : PowerSeries L₅))
          = -aeval (z0Pert k) (lowerB (evalP R) ℓ) *
              (aeval (z0Pert k) (lowerA (evalP R) ℓ) *
                (((hunit_lowA ℓ).unit⁻¹ : (PowerSeries L₅)ˣ) : PowerSeries L₅)) := by ring
        _ = -aeval (z0Pert k) (lowerB (evalP R) ℓ) * 1 := by rw [hu]
        _ = -aeval (z0Pert k) (lowerB (evalP R) ℓ) := mul_one _
  obtain ⟨hY_c0, hY_c1⟩ := y_pert_c01 hR hLP hCE k hk Y hY_mul
  let U_s : Fin 4 → Fin 7 → PowerSeries L₅ :=
    ![![z0Pert k 1, z0Pert k 5, z0Pert k 6, z0Pert k 7, Y 0, Y 1, Y 2],
      ![z0Pert k 2, z0Pert k 5, z0Pert k 8, z0Pert k 9, Y 0, Y 1, Y 3],
      ![z0Pert k 3, z0Pert k 6, z0Pert k 8, z0Pert k 10, Y 0, Y 2, Y 3],
      ![z0Pert k 4, z0Pert k 7, z0Pert k 9, z0Pert k 10, Y 1, Y 2, Y 3]]
  have hψ_up : ∀ (l : Fin 4) (P : MvPolynomial (Fin 7) K),
      ψ (ratLocMapHom (upNum R l) (dvd_refl (lowDen R)) P) = aeval (U_s l) P := fun l P ↦ by
    have hhom : ψ.comp (ratLocMapHom (upNum R l) (dvd_refl (lowDen R))) =
        (aeval (U_s l)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          ratLocMapHom, ratLocHom_C, aeval_C]
        rw [hψ_alg, aeval_C]
      · intro i
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
        apply hunit_q.mul_right_cancel
        have h1 := congrArg ψ (ratLocHom_X_mul_q (upNum R l) (dvd_refl (lowDen R))
          (Localization.Away (lowDen R)) i)
        rw [map_mul, hψ_alg, hψ_alg] at h1
        change ψ (ratLocHom (upNum R l) (dvd_refl (lowDen R)) (Localization.Away (lowDen R)) (X i)) *
            aeval (z0Pert k) (lowDen R) = _
        rw [h1]
        have hA0 := hY_mul 0; have hA1 := hY_mul 1; have hA2 := hY_mul 2; have hA3 := hY_mul 3
        have hY0_mul : aeval (z0Pert k) (-lowerB (evalP R) 0 *
              (lowerA (evalP R) 1 * lowerA (evalP R) 2 * lowerA (evalP R) 3)) =
            Y 0 * aeval (z0Pert k) (lowDen R) := by
          simp only [lowDen, map_mul, map_neg]
          linear_combination -hA0 * (aeval (z0Pert k) (lowerA (evalP R) 1) *
            aeval (z0Pert k) (lowerA (evalP R) 2) * aeval (z0Pert k) (lowerA (evalP R) 3))
        have hY1_mul : aeval (z0Pert k) (-lowerB (evalP R) 1 *
              (lowerA (evalP R) 0 * lowerA (evalP R) 2 * lowerA (evalP R) 3)) =
            Y 1 * aeval (z0Pert k) (lowDen R) := by
          simp only [lowDen, map_mul, map_neg]
          linear_combination -hA1 * (aeval (z0Pert k) (lowerA (evalP R) 0) *
            aeval (z0Pert k) (lowerA (evalP R) 2) * aeval (z0Pert k) (lowerA (evalP R) 3))
        have hY2_mul : aeval (z0Pert k) (-lowerB (evalP R) 2 *
              (lowerA (evalP R) 0 * lowerA (evalP R) 1 * lowerA (evalP R) 3)) =
            Y 2 * aeval (z0Pert k) (lowDen R) := by
          simp only [lowDen, map_mul, map_neg]
          linear_combination -hA2 * (aeval (z0Pert k) (lowerA (evalP R) 0) *
            aeval (z0Pert k) (lowerA (evalP R) 1) * aeval (z0Pert k) (lowerA (evalP R) 3))
        have hY3_mul : aeval (z0Pert k) (-lowerB (evalP R) 3 *
              (lowerA (evalP R) 0 * lowerA (evalP R) 1 * lowerA (evalP R) 2)) =
            Y 3 * aeval (z0Pert k) (lowDen R) := by
          simp only [lowDen, map_mul, map_neg]
          linear_combination -hA3 * (aeval (z0Pert k) (lowerA (evalP R) 0) *
            aeval (z0Pert k) (lowerA (evalP R) 1) * aeval (z0Pert k) (lowerA (evalP R) 2))
        match l, i with
        | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
        | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
          simp only [upNum, U_s, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            map_mul, aeval_X]
          ring
        | 0, 4 | 1, 4 | 2, 4 => exact hY0_mul
        | 0, 5 | 1, 5 | 3, 4 => exact hY1_mul
        | 0, 6 | 2, 5 | 3, 5 => exact hY2_mul
        | 1, 6 | 2, 6 | 3, 6 => exact hY3_mul
    exact RingHom.congr_fun hhom P
  have hz0p_c0 : ∀ j : Fin 11, PowerSeries.coeff 0 (z0Pert (K := K) k j) = z0Vec j := fun j ↦ by
    unfold z0Pert; by_cases h : j = k <;> simp [h]
  have hz0p_c1 : ∀ j : Fin 11, PowerSeries.coeff 1 (z0Pert (K := K) k j) = if k = j then 1 else 0 :=
    fun j ↦ by
      unfold z0Pert
      by_cases h : j = k
      · subst h; simp
      · simp [h, Ne.symm h]
  have hUs_c0 : ∀ (l : Fin 4) (i : Fin 7),
      PowerSeries.coeff 0 (U_s l i) = if l = 3 then lam' i else ν i := fun l i ↦ by
    match l, i with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
    | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
      simp only [U_s, ν, lam', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte, hz0p_c0, z0Vec]
    | 0, 4 | 0, 5 | 0, 6 | 1, 4 | 1, 5 | 1, 6 | 2, 4 | 2, 5 | 2, 6 | 3, 4 | 3, 5 | 3, 6 =>
      simp only [U_s, ν, lam', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte, hY_c0]; rfl
  have hUs_c1 : ∀ (l : Fin 4) (i : Fin 7), PowerSeries.coeff 1 (U_s l i) = u1 l i := fun l i ↦ by
    match l, i with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
    | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
      simp only [U_s, u1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hz0p_c1]
    | 0, 4 | 0, 5 | 0, 6 | 1, 4 | 1, 5 | 1, 6 | 2, 4 | 2, 5 | 2, 6 | 3, 4 | 3, 5 | 3, 6 =>
      simp only [U_s, u1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hY_c1]; rfl
  have haeval_c01 : ∀ (l : Fin 4) (P : MvPolynomial (Fin 7) K),
      PowerSeries.coeff 0 (aeval (U_s l) P) = aeval (if l = 3 then lam' else ν) P ∧
      PowerSeries.coeff 1 (aeval (U_s l) P) =
        ∑ i : Fin 7, aeval (if l = 3 then lam' else ν) (pderiv i P) * u1 l i := fun l P ↦
    powerSeries_aeval_c01 (U_s l) (if l = 3 then lam' else ν) (u1 l)
      (fun i ↦ by rw [hUs_c0 l i]; split_ifs <;> rfl) (hUs_c1 l) P
  have hcr := congrArg ψ (cross_identity_away_all hR hGA hq0 l₁ l₂)
  simp only [map_mul, hψ_up] at hcr
  have hcr_shift : aeval (U_s l₁) (pivot7Free R) *
        (aeval (U_s l₂) (const7Free R) + PowerSeries.C y₀5 * aeval (U_s l₂) (pivot7Free R)) =
      aeval (U_s l₂) (pivot7Free R) *
        (aeval (U_s l₁) (const7Free R) + PowerSeries.C y₀5 * aeval (U_s l₁) (pivot7Free R)) := by
    linear_combination hcr
  have hExit_c0 : ∀ l : Fin 4,
      aeval (if l = 3 then lam' else ν) (const7Free R) +
        y₀5 * aeval (if l = 3 then lam' else ν) (pivot7Free R) = 0 := fun l ↦ by
    have hBlam' : aeval lam' (const7Free R) + y₀5 * aeval lam' (pivot7Free R) = 0 :=
      eval_lam'_const_add_y0_pivot hR hCE
    by_cases hl : l = 3
    · rw [ite_eq_left hl]; exact hBlam'
    · rw [ite_eq_right hl]
      have hcr0_raw := congrArg ψ (cross_identity_away_all hR hGA hq0 0 3)
      simp only [map_mul, hψ_up] at hcr0_raw
      have hcr0 := congrArg (PowerSeries.coeff 0) hcr0_raw
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff,
        (haeval_c01 0 _).1, (haeval_c01 3 _).1, (haeval_c01 3 _).1, (haeval_c01 0 _).1] at hcr0
      simp only [Fin.reduceEq, ↓reduceIte] at hcr0
      have hmul : aeval lam' (pivot7Free R) * (aeval ν (const7Free R) + y₀5 * aeval ν (pivot7Free R)) = 0 := by
        linear_combination -hcr0 + aeval ν (pivot7Free R) * hBlam'
      exact (mul_eq_zero.mp hmul).resolve_left hAlam'_ne
  have hA_ne : ∀ l : Fin 4, aeval (if l = 3 then lam' else ν) (pivot7Free R) ≠ 0 := fun l ↦ by
    by_cases hl : l = 3
    · rw [ite_eq_left hl]; exact hAlam'_ne
    · rw [ite_eq_right hl]; exact hAν_ne
  have hc1 := congrArg (PowerSeries.coeff 1) hcr_shift
  have hcoeff1_shift : ∀ l : Fin 4,
      PowerSeries.coeff 0 (aeval (U_s l) (const7Free R) + PowerSeries.C y₀5 * aeval (U_s l) (pivot7Free R)) = 0 ∧
      PowerSeries.coeff 1 (aeval (U_s l) (const7Free R) + PowerSeries.C y₀5 * aeval (U_s l) (pivot7Free R)) =
        -aeval (if l = 3 then lam' else ν) (pivot7Free R) *
          (∑ i : Fin 7, (if l = 3 then h i else n i) * u1 l i) := fun l ↦ by
    constructor
    · rw [map_add, PowerSeries.coeff_C_mul, (haeval_c01 l _).1, (haeval_c01 l _).1]
      exact hExit_c0 l
    · rw [map_add, PowerSeries.coeff_C_mul, (haeval_c01 l _).2, (haeval_c01 l _).2,
        Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      have hgrad_mul : ∀ (z : Fin 7 → L₅) (val c : L₅) (i : Fin 7),
          aeval z (pivot7Free R) ≠ 0 →
          aeval z (pderiv i (const7Free R)) * c + val * (aeval z (pderiv i (pivot7Free R)) * c) =
            -aeval z (pivot7Free R) * (gradAt R z val i * c) := fun z val c i hz ↦ by
        dsimp [gradAt]
        have h1 : aeval z (pivot7Free R) *
            (-(aeval z (pderiv i (const7Free R)) + val * aeval z (pderiv i (pivot7Free R))) /
              aeval z (pivot7Free R)) =
            -(aeval z (pderiv i (const7Free R)) + val * aeval z (pderiv i (pivot7Free R))) :=
          mul_div_cancel₀ _ hz
        linear_combination c * h1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hl : l = 3
      · rw [ite_eq_left hl, ite_eq_left hl]
        exact hgrad_mul lam' y₀5 (u1 l i) i hAlam'_ne
      · rw [ite_eq_right hl, ite_eq_right hl]
        exact hgrad_mul ν y₀5 (u1 l i) i hAν_ne
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    Finset.sum_singleton] at hc1
  change PowerSeries.coeff 0 (aeval (U_s l₁) (pivot7Free R)) *
        PowerSeries.coeff 1 (aeval (U_s l₂) (const7Free R) + PowerSeries.C y₀5 * aeval (U_s l₂) (pivot7Free R)) +
      PowerSeries.coeff 1 (aeval (U_s l₁) (pivot7Free R)) *
        PowerSeries.coeff 0 (aeval (U_s l₂) (const7Free R) + PowerSeries.C y₀5 * aeval (U_s l₂) (pivot7Free R)) =
      PowerSeries.coeff 0 (aeval (U_s l₂) (pivot7Free R)) *
        PowerSeries.coeff 1 (aeval (U_s l₁) (const7Free R) + PowerSeries.C y₀5 * aeval (U_s l₁) (pivot7Free R)) +
      PowerSeries.coeff 1 (aeval (U_s l₂) (pivot7Free R)) *
        PowerSeries.coeff 0 (aeval (U_s l₁) (const7Free R) + PowerSeries.C y₀5 * aeval (U_s l₁) (pivot7Free R)) at hc1
  rw [(hcoeff1_shift l₁).1, (hcoeff1_shift l₂).1, mul_zero, mul_zero, add_zero, add_zero,
    (haeval_c01 l₁ _).1, (haeval_c01 l₂ _).1, (hcoeff1_shift l₁).2, (hcoeff1_shift l₂).2] at hc1
  have hprod_ne : -aeval (if l₁ = 3 then lam' else ν) (pivot7Free R) *
      aeval (if l₂ = 3 then lam' else ν) (pivot7Free R) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (hA_ne l₁)) (hA_ne l₂)
  exact (mul_left_cancel₀ hprod_ne (by linear_combination hc1)).symm

/-- **Unconditional pure-singleton exclusion for `G 2 ≠ 0` (Lemma 42.2)**:
no multiaffine generically agreeing cube rule with constant exit `y₀` and nonzero lower pivot
can have `G 2 ≠ 0` and `G 3 = G 4 = G 5 = 0`. -/
theorem false_of_pure_singleton_G2_ne_zero {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hGA : GenericAgree (evalP R)) {y₀ : K} (hLP : HasLowerPivotNonzero R)
    (hCE : rename levelMap (evalAtExit R y₀) = 0)
    (hc : lowerGrad R y₀ 2 ≠ 0)
    (h3 : lowerGrad R y₀ 3 = 0) (h4 : lowerGrad R y₀ 4 = 0) (h5 : lowerGrad R y₀ 5 = 0) :
    False := by
  set L₅ := RatFn (Fin 5) K
  set y₀5 : L₅ := algebraMap K L₅ y₀
  set r' : L₅ := m3Solve R
  set m := gradAt R ![g5 0, g5 1, g5 1, g5 2, g5 3, g5 4, g5 4] r'
  set n := gradAt R ![g5 1, g5 3, g5 3, g5 4, y₀5, r', r'] y₀5
  set h := gradAt R ![g5 2, g5 4, g5 4, g5 4, r', r', r'] y₀5
  obtain ⟨hh0, hh4, hh5, hh6, hh123, hh3_ne⟩ := gradAt_lam'_props hR hLP hCE hc h3 h4 h5
  have hm3_ne : m 3 ≠ 0 := gradAt_m3_ne_zero hR hLP hCE hc
  have hn56 : n 5 + n 6 = 0 := by
    have h4eq := top_deriv_eq_of_pure_singleton hR hGA hLP hCE hc 4 0 3 (by decide)
    simp only [Fin.sum_univ_seven, lowerFaceMap, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.reduceEq, ↓reduceIte, hh0, hh4, hh5, hh6,
      mul_zero, zero_mul, mul_one, zero_add, add_zero] at h4eq
    have hmul : (n 5 + n 6) * m 3 = 0 := by linear_combination h4eq
    exact (mul_eq_zero.mp hmul).resolve_right hm3_ne
  have hh1_eq : h 1 = n 5 * m 5 := by
    have h7eq := top_deriv_eq_of_pure_singleton hR hGA hLP hCE hc 7 1 3 (by decide)
    simp only [Fin.sum_univ_seven, lowerFaceMap, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.reduceEq, ↓reduceIte, hh4, hh5, hh6,
      mul_zero, zero_mul, mul_one, zero_add, add_zero] at h7eq
    exact h7eq.symm
  have hh2_eq2 : h 2 = n 6 * m 5 := by
    have h9eq := top_deriv_eq_of_pure_singleton hR hGA hLP hCE hc 9 2 3 (by decide)
    simp only [Fin.sum_univ_seven, lowerFaceMap, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.reduceEq, ↓reduceIte, hh4, hh5, hh6,
      mul_zero, zero_mul, mul_one, zero_add, add_zero] at h9eq
    exact h9eq.symm
  have hh3_zero : h 3 = 0 := by
    linear_combination hh123 - hh1_eq - hh2_eq2 - m 5 * hn56
  exact hh3_ne hh3_zero

/-- **Unconditional pure-singleton exclusion (§33.1 + §42.2)**:
no multiaffine generically agreeing cube rule with constant exit `y₀` and nonzero lower pivot
can have a nonzero pure singleton lower gradient `G = (a, b, c; 0, 0, 0)`. -/
theorem false_of_pure_singleton_lowerGrad {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hGA : GenericAgree (evalP R)) {y₀ : K} (hLP : HasLowerPivotNonzero R)
    (hCE : rename levelMap (evalAtExit R y₀) = 0)
    (hsing : IsPureSingletonGrad (lowerGrad R y₀)) : False := by
  have hs1 := lowerGrad_singleton_sum hCE
  have h02 : lowerGrad R y₀ 0 ≠ 0 ∨ lowerGrad R y₀ 2 ≠ 0 := by
    by_contra hnot
    push Not at hnot
    have h1 : lowerGrad R y₀ 1 = 0 := by linear_combination hs1 - hnot.1 - hnot.2
    rcases hsing.1 with ha | hb | hc
    · exact ha hnot.1
    · exact hb h1
    · exact hc hnot.2
  rcases h02 with ha | hc
  · -- Apply Symmetry.gen 2 reversal to move G 0 ≠ 0 to G' 2 ≠ 0.
    have hgrad_rev := lowerGrad_rename_gen2 hR y₀
    have hc' : lowerGrad (rename (Symmetry.gen 2) R) y₀ 2 ≠ 0 := by rw [hgrad_rev]; exact ha
    have h3' : lowerGrad (rename (Symmetry.gen 2) R) y₀ 3 = 0 := by rw [hgrad_rev]; exact hsing.2.2.2
    have h4' : lowerGrad (rename (Symmetry.gen 2) R) y₀ 4 = 0 := by rw [hgrad_rev]; exact hsing.2.2.1
    have h5' : lowerGrad (rename (Symmetry.gen 2) R) y₀ 5 = 0 := by rw [hgrad_rev]; exact hsing.2.1
    exact false_of_pure_singleton_G2_ne_zero (polyMA_rename_gen2 hR)
      ((genericAgree_rename_iff R).mpr hGA) (hasLowerPivotNonzero_rename_gen2 hLP)
      (constantExit_rename_gen2 hCE) hc' h3' h4' h5'
  · exact false_of_pure_singleton_G2_ne_zero hR hGA hLP hCE hc hsing.2.1 hsing.2.2.1 hsing.2.2.2

/-- **Unconditional beta gradient reduction (§§32–33 + §§42.1–42.2)**:
for any irreducible multiaffine generically agreeing cube rule `R` with `7 ∈ R.vars`, constant exit
`y₀`, nonzero lower level pivot, and doubly singular upper pivot, either `R` has zero lower gradient
(`HasConstantExitZeroGrad R y₀`, feeding `O2ResidualWeightedNormal` / `O2ResidualWeightedFactors`)
OR `lowerGrad R y₀` is a nonzero pure-pair gradient `(0, 0, 0; u, w, v)` (the §34 leaf). -/
theorem zeroGrad_or_purePair_of_constantExit {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (hIrr : Irreducible R) (h7 : (7 : Fin 8) ∈ R.vars)
    (hGA : GenericAgree (evalP R)) {y₀ : K} (hLP : HasLowerPivotNonzero R)
    (hUp : HasDoublySingularUpperPivot R y₀) (hCE : rename levelMap (evalAtExit R y₀) = 0) :
    HasConstantExitZeroGrad R y₀ ∨ IsPurePairGrad (lowerGrad R y₀) := by
  by_cases hsing : lowerGrad R y₀ 0 ≠ 0 ∨ lowerGrad R y₀ 1 ≠ 0 ∨ lowerGrad R y₀ 2 ≠ 0
  · exfalso
    by_cases hpair : lowerGrad R y₀ 3 ≠ 0 ∨ lowerGrad R y₀ 4 ≠ 0 ∨ lowerGrad R y₀ 5 ≠ 0
    · exact false_of_mixed_lowerGrad hR hIrr h7 hGA hLP hUp hCE ⟨hsing, hpair⟩
    · push Not at hpair
      exact false_of_pure_singleton_lowerGrad hR hGA hLP hCE ⟨hsing, hpair.1, hpair.2.1, hpair.2.2⟩
  · push Not at hsing
    by_cases hpair : lowerGrad R y₀ 3 ≠ 0 ∨ lowerGrad R y₀ 4 ≠ 0 ∨ lowerGrad R y₀ 5 ≠ 0
    · exact Or.inr ⟨hsing.1, hsing.2.1, hsing.2.2, hpair⟩
    · push Not at hpair
      left
      rw [hasConstantExitZeroGrad_iff_lowerGrad_eq_zero hR hLP]
      refine ⟨hCE, funext fun i ↦ ?_⟩
      fin_cases i
      · exact hsing.1
      · exact hsing.2.1
      · exact hsing.2.2
      · exact hpair.1
      · exact hpair.2.1
      · exact hpair.2.2

end SingletonExclusion

end
end IntegrableSystems.CubeType.O2ResidualWeightedBetaSingleton
