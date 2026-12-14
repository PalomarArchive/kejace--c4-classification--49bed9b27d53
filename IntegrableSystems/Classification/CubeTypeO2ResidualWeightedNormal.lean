module

public import IntegrableSystems.Classification.CubeTypeO2LevelIdeal
public import IntegrableSystems.Classification.CubeTypeO2ResidualWeightedCube

/-!
# Generic-datum bridge, zero-gradient normal form (Lemma 111.2), and singleton-factor planes

Notes: `docs/conjectures/o2-jet-tower.md` §16.1 (Theorem 13), §111 (Lemma 111.2, Corollary 111.3),
and `docs/conjectures/o2-rds-astra.md` §§35–38.

This module closes the upstream constant-exit zero-gradient normal-form and generic-datum
obligations of `CubeTypeO2ResidualWeightedCube`:

1. **Zero-gradient normal form (`exists_w2Poly3_of_constantExit_zeroGrad`, Lemma 111.2)**:
   For a multiaffine `R : MvPolynomial (Fin 8) K` with constant exit `y₀ : K` and vanishing six
   lower level gradient polynomials (`HasConstantExitZeroGrad R y₀`), the endpoint specialization
   `evalAtExit R y₀` lies in `levelIdeal ^ 2` and admits the 3-variable multiaffine normal form
   `evalAtExit R y₀ = w2Poly3 F₀` (`F₀ : Fin 2 → Fin 2 → MvPolynomial (Fin 3) K`).
2. **Generic-datum bridge into `RatFn (Fin 3) K`**:
   Evaluates `pivot7Free R` and `lowerJetPoly R` at the generic level point
   `(genX, genP, genQ, algebraMap K _ y₀)` in `RatFn (Fin 3) K`, proving:
   * nonzero lower pivot from `HasLowerPivotNonzero R`,
   * vanishing upper pivot from `HasDoublySingularUpperPivot R y₀`,
   * `homogeneousComponent 0/1 (lowerJetPoly ...) = 0` and
     `homogeneousComponent 2 (lowerJetPoly ...) = hessianN6 a b c d` where
     `(a, b, c, d)` are the images of `F₀` in `RatFn (Fin 3) K`.
3. **All three singleton-factor planes (`dvd_X2_sub_X3_of_a_b_eq_zero`,
   `dvd_X1_sub_X3_of_c_d_eq_zero`, `dvd_X1_sub_X2_of_ac_bd_eq_zero`, and
   `exists_singleton_diff_dvd_of_excludedShape`)**:
   * `a = 0 ∧ b = 0` implies `(X 2 - X 3) ∣ evalAtExit R y₀`,
   * `c = 0 ∧ d = 0` implies `(X 1 - X 3) ∣ evalAtExit R y₀`,
   * `a + c = 0 ∧ b + d = 0` implies `(X 1 - X 2) ∣ evalAtExit R y₀`,
   * every clause of `O2ResidualHessian.ExcludedShape a b c d` forces a singleton-difference factor
     `X i - X j` (`i < j` in `{1, 2, 3}`) of `evalAtExit R y₀`.
4. **Conditional rule-level assembly**:
   `false_of_constantExit_zeroGrad_of_noDiffFactor` combines the above with
   `O2ResidualWeightedCube.false_of_constantExit_zeroGrad_flatnessCubicsZero`, keeping the
   no-singleton-difference-factor obligation (`NoSingletonDiffFactor`) and `FlatnessCubicsZero`
   explicit (the former is tackled in `CubeTypeO2ResidualWeightedFactors`).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ResidualWeightedNormal

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2ResidualPivot
open IntegrableSystems.CubeType.O2ResidualHessian
open IntegrableSystems.CubeType.O2ResidualWeightedCube
open IntegrableSystems.CubeType.O2ConjSInfra

noncomputable section

variable {K : Type*} [Field K]

/-! ## 1. Endpoint specialization and zero-gradient normal form (Lemma 111.2) -/

/-- Endpoint specialization `R|_{X₇ = y₀}` in `MvPolynomial (Fin 8) K`. -/
def evalAtExit (R : MvPolynomial (Fin 8) K) (y₀ : K) : MvPolynomial (Fin 8) K :=
  aeval (update X 7 (C y₀)) R

/-- Constant-exit and zero lower-gradient condition along `Λ̃`: `R|_{X₇ = y₀}` and all six
lower-variable partial derivatives `∂_k (R|_{X₇ = y₀})` (`k ∈ {1, …, 6}`) vanish on `Λ̃`. -/
def HasConstantExitZeroGrad (R : MvPolynomial (Fin 8) K) (y₀ : K) : Prop :=
  rename levelMap (evalAtExit R y₀) = 0 ∧
    ∀ k : Fin 8, k ≠ 0 → k ≠ 7 → rename levelMap (pderiv k (evalAtExit R y₀)) = 0

/-- Lower level pivot does not vanish identically on `Λ̃`. -/
def HasLowerPivotNonzero (R : MvPolynomial (Fin 8) K) : Prop :=
  rename levelMap (pderiv 7 R) ≠ 0

/-- Doubly singular upper-pivot condition at constant exit `y₀`: `pivot7Free R` vanishes identically
at `(p, q, q, q, y₀, y₀, y₀)` in `MvPolynomial (Fin 3) K`. -/
def HasDoublySingularUpperPivot (R : MvPolynomial (Fin 8) K) (y₀ : K) : Prop :=
  aeval (![X 1, X 2, X 2, X 2, C y₀, C y₀, C y₀] : Fin 7 → MvPolynomial (Fin 3) K)
    (pivot7Free R) = 0

/-- No singleton difference `X_i - X_j` (`i < j` in `{1, 2, 3}`) divides `P`. -/
def NoSingletonDiffFactor (P : MvPolynomial (Fin 8) K) : Prop :=
  ¬ ((X 1 - X 2) ∣ P) ∧ ¬ ((X 1 - X 3) ∣ P) ∧ ¬ ((X 2 - X 3) ∣ P)

/-- The 3-variable level arguments `(X₀, X_ā, X′_b̄)` of `F₀ a b` (free of `X₇`). -/
def levelArgs3 (a b : Fin 2) : Fin 3 → Fin 8 := ![0, barSlot a, barSlot' b]

/-- The `X₇`-free normal form `Σ_{a,b} Δ_a Δ′_b F₀_{ab}(X₀, X_ā, X′_b̄)` of Lemma 111.2. -/
def w2Poly3 (F₀ : Fin 2 → Fin 2 → MvPolynomial (Fin 3) K) : MvPolynomial (Fin 8) K :=
  ∑ a, ∑ b, dl a * dl' b * rename (levelArgs3 a b) (F₀ a b)

theorem evalAtExit_eq_linear {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (y₀ : K) :
    evalAtExit R y₀ =
      C y₀ * rename Fin.castSucc (pivot7Free R) + rename Fin.castSucc (const7Free R) := by
  unfold evalAtExit
  conv_lhs => rw [eq_X7_mul_pivot7Free_add_const7Free hR]
  rw [map_add, map_mul, aeval_X, update_self, aeval_rename, aeval_rename]
  have hcomp : (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 (C y₀)) ∘ Fin.castSucc =
      X ∘ Fin.castSucc := by
    funext i
    exact update_of_ne (Fin.castSucc_ne_last i) (C y₀) X
  rw [hcomp, ← rename_eq_aeval]

theorem notMem_vars_evalAtExit (R : MvPolynomial (Fin 8) K) (y₀ : K) :
    (7 : Fin 8) ∉ (evalAtExit R y₀).vars := by
  refine notMem_vars_aeval fun l _ ↦ ?_
  by_cases h : l = 7
  · subst h; simp
  · rw [update_of_ne h, vars_X]; simp [Ne.symm h]

theorem polyMA_evalAtExit {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (y₀ : K) :
    PolyMA (evalAtExit R y₀) := by
  intro v
  by_cases hv : v = 7
  · subst hv
    rw [degreeOf_eq_zero_of_notMem (notMem_vars_evalAtExit R y₀)]
    exact Nat.zero_le 1
  · have hloc : Loc v (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 (C y₀)) :=
      (loc_X v).update (Ne.symm hv) (by simp)
    exact (aff_aeval hloc (aff_of_degreeOf_le (hR v))).degreeOf_le

/-- A multiaffine polynomial vanishing along `Λ̃` together with its `1, 2, 4, 5` partial
derivatives lies in `levelIdeal ^ 2`. -/
theorem mem_levelIdeal_pow_two_of_zeroGrad {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (h0 : rename levelMap P = 0)
    (h1 : rename levelMap (pderiv 1 P) = 0) (h2 : rename levelMap (pderiv 2 P) = 0)
    (h4 : rename levelMap (pderiv 4 P) = 0) (h5 : rename levelMap (pderiv 5 P) = 0) :
    P ∈ levelIdeal (K := K) ^ 2 := by
  have hA : ∀ v, Aff v P := fun v ↦ aff_of_degreeOf_le (hP v)
  have htau : ∀ Q : MvPolynomial (Fin 8) K,
      rename levelMap Q = 0 → tauB 1 2 3 (tauB 4 5 6 Q) = 0 := fun Q hQ ↦ by
    rw [← rename_levelSec_levelMap, ← rename_rename, hQ, map_zero]
  have t1 : tauB 1 2 3 P = 0 := tauB_one_eq_zero hA (htau P h0) (htau _ h4) (htau _ h5)
  have t2 : tauB 4 5 6 P = 0 := tauB_two_eq_zero hA (htau P h0) (htau _ h1) (htau _ h2)
  have hdec := block_decomp (by decide) (by decide) (by decide) (hA 1) (hA 2) (hA 3) t1
  have tα : tauB 4 5 6 (cA 1 2 3 P) = 0 := by
    rw [tauB_two_cA, t2]; simp [cA, d00, d11]
  have tβ : tauB 4 5 6 (cB 1 2 3 P) = 0 := by
    rw [tauB_two_cB, t2]; simp [cB, d10, d01]
  have hα := block_decomp (by decide) (by decide) (by decide)
    (cA_aff (by decide) (by decide) (by decide) (hA 4))
    (cA_aff (by decide) (by decide) (by decide) (hA 5))
    (cA_aff (by decide) (by decide) (by decide) (hA 6)) tα
  have hβ := block_decomp (by decide) (by decide) (by decide)
    (cB_aff (by decide) (by decide) (by decide) (hA 4))
    (cB_aff (by decide) (by decide) (by decide) (hA 5))
    (cB_aff (by decide) (by decide) (by decide) (hA 6)) tβ
  have hmem : ∀ a b : MvPolynomial (Fin 8) K,
      a ∈ levelIdeal (K := K) → b ∈ levelIdeal (K := K) →
      ∀ c, a * (b * c) ∈ levelIdeal (K := K) ^ 2 := fun a b ha hb c ↦ by
    rw [pow_two, ← mul_assoc]
    exact Ideal.mul_mem_right c _ (Ideal.mul_mem_mul ha hb)
  have hX13 : (X 1 - X 3 : MvPolynomial (Fin 8) K) ∈ levelIdeal := Ideal.subset_span (by simp)
  have hX23 : (X 2 - X 3 : MvPolynomial (Fin 8) K) ∈ levelIdeal := Ideal.subset_span (by simp)
  have hX46 : (X 4 - X 6 : MvPolynomial (Fin 8) K) ∈ levelIdeal := Ideal.subset_span (by simp)
  have hX56 : (X 5 - X 6 : MvPolynomial (Fin 8) K) ∈ levelIdeal := Ideal.subset_span (by simp)
  rw [hdec, hα, hβ, mul_add, mul_add]
  exact add_mem
    (add_mem (hmem _ _ hX13 hX46 _) (hmem _ _ hX13 hX56 _))
    (add_mem (hmem _ _ hX23 hX46 _) (hmem _ _ hX23 hX56 _))

/-- **Lemma 111.2 (zero-gradient normal form)**: for a multiaffine `R` with constant exit `y₀` and
vanishing six lower level gradients, `evalAtExit R y₀ = w2Poly3 F₀` for multiaffine 3-variable
polynomials `F₀ : Fin 2 → Fin 2 → MvPolynomial (Fin 3) K`. -/
theorem exists_w2Poly3_of_constantExit_zeroGrad {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {y₀ : K} (hZG : HasConstantExitZeroGrad R y₀) :
    ∃ F₀ : Fin 2 → Fin 2 → MvPolynomial (Fin 3) K,
      (∀ a b v, (F₀ a b).degreeOf v ≤ 1) ∧ evalAtExit R y₀ = w2Poly3 F₀ := by
  have hP₀_MA : PolyMA (evalAtExit R y₀) := polyMA_evalAtExit hR y₀
  have hmem : evalAtExit R y₀ ∈ levelIdeal (K := K) ^ 2 :=
    mem_levelIdeal_pow_two_of_zeroGrad hP₀_MA hZG.1
      (hZG.2 1 (by decide) (by decide)) (hZG.2 2 (by decide) (by decide))
      (hZG.2 4 (by decide) (by decide)) (hZG.2 5 (by decide) (by decide))
  obtain ⟨F, hFMA, hFw2⟩ := exists_w2Poly_of_mem hP₀_MA hmem
  let drop3 : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 3) K :=
    aeval ![X 0, X 1, X 2, (0 : MvPolynomial (Fin 3) K)]
  let F₀ : Fin 2 → Fin 2 → MvPolynomial (Fin 3) K := fun a b ↦ drop3 (F a b)
  have hzs_rename : ∀ (a b : Fin 2) (f : MvPolynomial (Fin 4) K),
      zs 7 (rename (levelArgs a b) f) = rename (levelArgs3 a b) (drop3 f) := fun a b f ↦ by
    have hhom : (zs (7 : Fin 8)).comp (rename (levelArgs a b)) =
        (rename (levelArgs3 a b)).comp drop3 := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases a <;> fin_cases b <;> fin_cases i <;>
        simp [zs, levelArgs, levelArgs3, barSlot, barSlot', drop3]
    exact AlgHom.congr_fun hhom f
  have hdrop_deg : ∀ (f : MvPolynomial (Fin 4) K) (v : Fin 3),
      (∀ t, f.degreeOf t ≤ 1) → (drop3 f).degreeOf v ≤ 1 := fun f v hf ↦ by
    have hren : rename Fin.castSucc (drop3 f) = zs 3 f := by
      have hhom : (rename (Fin.castSucc : Fin 3 → Fin 4)).comp drop3 = zs (K := K) 3 := by
        apply MvPolynomial.algHom_ext
        intro i; fin_cases i <;> simp [drop3, zs]
      exact AlgHom.congr_fun hhom f
    rw [← degreeOf_rename_of_injective (Fin.castSucc_injective 3) v, hren]
    exact (aff_zs (Fin.castSucc_ne_last v).symm (aff_of_degreeOf_le (hf v.castSucc))).degreeOf_le
  refine ⟨F₀, fun a b v ↦ hdrop_deg (F a b) v (hFMA a b), ?_⟩
  have hzs7 : zs 7 (evalAtExit R y₀) = evalAtExit R y₀ :=
    zs_eq_self (notMem_vars_evalAtExit R y₀)
  rw [← hzs7, hFw2]
  simp only [w2Poly, w2Poly3, map_sum, map_mul]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hdl : zs 7 (dl (K := K) a) = dl a := by fin_cases a <;> simp [dl, zs]
  have hdl' : zs 7 (dl' (K := K) b) = dl' b := by fin_cases b <;> simp [dl', zs]
  rw [hdl, hdl', hzs_rename]

/-! ## 2. Generic-datum bridge into `RatFn (Fin 3) K` -/

/-- Generic level coordinates `(x, p, q)` in `RatFn (Fin 3) K = FractionRing (MvPolynomial (Fin 3) K)`. -/
def genX : RatFn (Fin 3) K := algebraMap (MvPolynomial (Fin 3) K) (RatFn (Fin 3) K) (X 0)
def genP : RatFn (Fin 3) K := algebraMap (MvPolynomial (Fin 3) K) (RatFn (Fin 3) K) (X 1)
def genQ : RatFn (Fin 3) K := algebraMap (MvPolynomial (Fin 3) K) (RatFn (Fin 3) K) (X 2)

/-- Embedding of a 3-variable polynomial coefficient into `RatFn (Fin 3) K`. -/
def genCoeff (f : MvPolynomial (Fin 3) K) : RatFn (Fin 3) K :=
  algebraMap (MvPolynomial (Fin 3) K) (RatFn (Fin 3) K) f

/-- Evaluating `map (algebraMap K (RatFn (Fin 3) K)) P` at `lowerLevel7 genX genP genQ` equals
the image in `RatFn (Fin 3) K` of `aeval ![X 0, X 1, X 1, X 1, X 2, X 2, X 2] P`. -/
private theorem eval_lowerLevel7_gen (P : MvPolynomial (Fin 7) K) :
    MvPolynomial.eval (lowerLevel7 (genX (K := K)) genP genQ)
        (MvPolynomial.map (algebraMap K (RatFn (Fin 3) K)) P) =
      genCoeff (aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] : Fin 7 → MvPolynomial (Fin 3) K) P) := by
  have hhom : (MvPolynomial.eval (lowerLevel7 (genX (K := K)) genP genQ)).comp
      (MvPolynomial.map (algebraMap K (RatFn (Fin 3) K))) =
      (algebraMap (MvPolynomial (Fin 3) K) (RatFn (Fin 3) K)).comp
        (aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] : Fin 7 → MvPolynomial (Fin 3) K)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.map_C, eval_C, aeval_C]
      exact IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 3) K) (RatFn (Fin 3) K) c
    · intro i
      fin_cases i <;> simp [lowerLevel7, genX, genP, genQ]
  exact RingHom.congr_fun hhom P

/-- Nonzero lower level pivot `rename levelMap (pderiv 7 R) ≠ 0` implies nonzero lower pivot at
the generic point `(genX, genP, genQ)` in `RatFn (Fin 3) K`. -/
theorem eval_lowerLevel7_pivot7Free_ne_zero {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hLP : HasLowerPivotNonzero R) :
    MvPolynomial.eval (lowerLevel7 (genX (K := K)) genP genQ)
      (MvPolynomial.map (algebraMap K (RatFn (Fin 3) K)) (pivot7Free R)) ≠ 0 := by
  rw [eval_lowerLevel7_gen]
  intro h0
  have hpoly0 : aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] : Fin 7 → MvPolynomial (Fin 3) K)
      (pivot7Free R) = 0 :=
    (IsFractionRing.injective (MvPolynomial (Fin 3) K) (RatFn (Fin 3) K)) (by simpa [genCoeff] using h0)
  have hpd7 : pderiv 7 R = rename Fin.castSucc (pivot7Free R) := by
    conv_lhs => rw [eq_X7_mul_pivot7Free_add_const7Free hR]
    have h7p : (7 : Fin 8) ∉ (rename Fin.castSucc (pivot7Free R)).vars := fun hm ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
      exact Fin.castSucc_ne_last i hi
    have h7c : (7 : Fin 8) ∉ (rename Fin.castSucc (const7Free R)).vars := fun hm ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
      exact Fin.castSucc_ne_last i hi
    rw [map_add, pderiv_mul, pderiv_X_self, pderiv_eq_zero_of_notMem_vars h7p,
      pderiv_eq_zero_of_notMem_vars h7c]
    ring
  have hlev : rename levelMap (pderiv 7 R) =
      rename (Fin.castSucc : Fin 3 → Fin 4)
        (aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] : Fin 7 → MvPolynomial (Fin 3) K) (pivot7Free R)) := by
    rw [hpd7, rename_rename]
    have hhom : (rename (levelMap ∘ Fin.castSucc) : MvPolynomial (Fin 7) K →ₐ[K] _) =
        (rename (Fin.castSucc : Fin 3 → Fin 4)).comp
          (aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] : Fin 7 → MvPolynomial (Fin 3) K)) := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i <;> simp [levelMap]
    exact AlgHom.congr_fun hhom (pivot7Free R)
  apply hLP
  rw [hlev, hpoly0, map_zero]

/-- Doubly singular upper-pivot condition implies `pivot7Free R` vanishes at the generic upper
point `upperLevel7 genP genQ (algebraMap K _ y₀)` in `RatFn (Fin 3) K`. -/
theorem eval_upperLevel7_pivot7Free_eq_zero {R : MvPolynomial (Fin 8) K} {y₀ : K}
    (hUp : HasDoublySingularUpperPivot R y₀) :
    MvPolynomial.eval (upperLevel7 (genP (K := K)) genQ (algebraMap K (RatFn (Fin 3) K) y₀))
      (MvPolynomial.map (algebraMap K (RatFn (Fin 3) K)) (pivot7Free R)) = 0 := by
  have hhom : (MvPolynomial.eval (upperLevel7 (genP (K := K)) genQ
        (algebraMap K (RatFn (Fin 3) K) y₀))).comp
      (MvPolynomial.map (algebraMap K (RatFn (Fin 3) K))) =
      (algebraMap (MvPolynomial (Fin 3) K) (RatFn (Fin 3) K)).comp
        (aeval (![X 1, X 2, X 2, X 2, C y₀, C y₀, C y₀] : Fin 7 → MvPolynomial (Fin 3) K)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.map_C, eval_C, aeval_C]
      exact IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 3) K) (RatFn (Fin 3) K) c
    · intro i
      fin_cases i <;>
        (simp [upperLevel7, genP, genQ];
         try exact IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 3) K) (RatFn (Fin 3) K) y₀)
  rw [← RingHom.comp_apply, hhom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    hUp, map_zero]

/-- Degree-`0, 1, 2` homogeneous components of `(X i - X 2) * (X j - X 5) * G` in
`MvPolynomial (Fin 6) L`. -/
private theorem homogeneousComponent_mul_lin_lin {L : Type*} [Field L]
    (p₁ p₂ G : MvPolynomial (Fin 6) L)
    (hp₁ : p₁.IsHomogeneous 1) (hp₂ : p₂.IsHomogeneous 1) :
    MvPolynomial.homogeneousComponent 0 (p₁ * p₂ * G) = 0 ∧
    MvPolynomial.homogeneousComponent 1 (p₁ * p₂ * G) = 0 ∧
    MvPolynomial.homogeneousComponent 2 (p₁ * p₂ * G) =
      p₁ * p₂ * C (MvPolynomial.eval 0 G) := by
  have hp12 : (p₁ * p₂).IsHomogeneous 2 := hp₁.mul hp₂
  have hcomp : ∀ n : ℕ, MvPolynomial.homogeneousComponent n (p₁ * p₂ * G) =
      if n < 2 then 0 else p₁ * p₂ * MvPolynomial.homogeneousComponent (n - 2) G := fun n ↦ by
    ext d
    rw [coeff_homogeneousComponent]
    by_cases hlt : n < 2
    · simp only [hlt, ↓reduceIte, AddMonoidAlgebra.coeff_zero]
      split_ifs with hd
      · rw [coeff_mul]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hsum : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hx
        have hdeg : x.1.degree + x.2.degree = d.degree := by
          rw [← hsum, map_add]
        by_cases h1 : x.1.degree = 2
        · omega
        · rw [hp12.coeff_eq_zero h1, zero_mul]
      · rfl
    · simp only [hlt, ↓reduceIte]
      have hge : 2 ≤ n := Nat.le_of_not_lt hlt
      split_ifs with hd
      · rw [coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hsum : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hx
        have hdeg : x.1.degree + x.2.degree = d.degree := by
          rw [← hsum, map_add]
        by_cases h1 : x.1.degree = 2
        · rw [coeff_homogeneousComponent, ite_eq_left_iff.mpr (by omega)]
        · rw [hp12.coeff_eq_zero h1, zero_mul, zero_mul]
      · rw [coeff_mul]
        refine (Finset.sum_eq_zero fun x hx ↦ ?_).symm
        have hsum : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hx
        have hdeg : x.1.degree + x.2.degree = d.degree := by
          rw [← hsum, map_add]
        by_cases h1 : x.1.degree = 2
        · rw [coeff_homogeneousComponent, ite_eq_right_iff.mpr (by omega), mul_zero]
        · rw [hp12.coeff_eq_zero h1, zero_mul]
  have h0G : MvPolynomial.homogeneousComponent 0 G = C (MvPolynomial.eval 0 G) := by
    ext d
    rw [coeff_homogeneousComponent, coeff_C]
    by_cases hd : d = 0
    · subst hd
      simp [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
    · have hdeg0 : d.degree ≠ 0 := by
        intro h
        apply hd
        ext i
        by_cases hi : d i = 0
        · exact hi
        · have hle : d i ≤ d.degree := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr hi)
          omega
      simp [hdeg0, Ne.symm hd]
  refine ⟨by simpa using hcomp 0, by simpa using hcomp 1, ?_⟩
  simpa [h0G] using hcomp 2

/-- **Generic jet extraction**: if `evalAtExit R y₀ = w2Poly3 F₀`, then at the generic point
`(genX, genP, genQ, algebraMap K _ y₀)` in `RatFn (Fin 3) K`, `lowerJetPoly` has vanishing
degree `0` and `1` components and degree `2` component equal to `hessianN6 a b c d` with
`(a, b, c, d) = (genCoeff (F₀ 0 0), genCoeff (F₀ 0 1), genCoeff (F₀ 1 0), genCoeff (F₀ 1 1))`. -/
theorem lowerJetPoly_homogeneousComponent_of_w2Poly3 {R : MvPolynomial (Fin 8) K} {y₀ : K}
    {F₀ : Fin 2 → Fin 2 → MvPolynomial (Fin 3) K} (hF₀ : evalAtExit R y₀ = w2Poly3 F₀) :
    MvPolynomial.homogeneousComponent 0
        (lowerJetPoly R (genX (K := K)) genP genQ (algebraMap K (RatFn (Fin 3) K) y₀)) = 0 ∧
    MvPolynomial.homogeneousComponent 1
        (lowerJetPoly R (genX (K := K)) genP genQ (algebraMap K (RatFn (Fin 3) K) y₀)) = 0 ∧
    MvPolynomial.homogeneousComponent 2
        (lowerJetPoly R (genX (K := K)) genP genQ (algebraMap K (RatFn (Fin 3) K) y₀)) =
      hessianN6 (genCoeff (F₀ 0 0)) (genCoeff (F₀ 0 1))
        (genCoeff (F₀ 1 0)) (genCoeff (F₀ 1 1)) := by
  set L := RatFn (Fin 3) K
  let σ : Fin 8 → MvPolynomial (Fin 6) L :=
    ![C genX, C genP + X 0, C genP + X 1, C genP + X 2,
      C genQ + X 3, C genQ + X 4, C genQ + X 5, C (algebraMap K L y₀)]
  have hjet_eq : lowerJetPoly R (genX (K := K)) genP genQ (algebraMap K L y₀) =
      aeval σ (MvPolynomial.map (algebraMap K L) (evalAtExit R y₀)) := by
    unfold lowerJetPoly evalAtExit
    have hhom : (aeval σ).toRingHom.comp (MvPolynomial.map (algebraMap K L)) =
        ((aeval σ).toRingHom.comp (MvPolynomial.map (algebraMap K L))).comp
          (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 (C y₀))).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro i
        fin_cases i <;> simp [σ]
    exact RingHom.congr_fun hhom R
  rw [hjet_eq, hF₀]
  have hG0 : ∀ (a b : Fin 2),
      MvPolynomial.eval (0 : Fin 6 → L)
          (aeval σ (MvPolynomial.map (algebraMap K L) (rename (levelArgs3 a b) (F₀ a b)))) =
        genCoeff (F₀ a b) := fun a b ↦ by
    have hhom : (MvPolynomial.eval (0 : Fin 6 → L)).comp
        ((aeval σ).toRingHom.comp ((MvPolynomial.map (algebraMap K L)).comp
          (rename (levelArgs3 a b)).toRingHom)) =
        algebraMap (MvPolynomial (Fin 3) K) L := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          rename_C, MvPolynomial.map_C, aeval_C, MvPolynomial.algebraMap_eq, eval_C]
        exact IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 3) K) L c
      · intro i
        fin_cases a <;> fin_cases b <;> fin_cases i <;>
          (simp [σ, levelArgs3, barSlot, barSlot', genX, genP, genQ]; rfl)
    exact RingHom.congr_fun hhom (F₀ a b)
  have hdl_σ : ∀ a : Fin 2,
      aeval σ (MvPolynomial.map (algebraMap K L) (dl a)) =
        if a = 0 then (X 0 - X 2 : MvPolynomial (Fin 6) L) else X 1 - X 2 := fun a ↦ by
    fin_cases a <;> simp [dl, σ]
  have hdl'_σ : ∀ b : Fin 2,
      aeval σ (MvPolynomial.map (algebraMap K L) (dl' b)) =
        if b = 0 then (X 3 - X 5 : MvPolynomial (Fin 6) L) else X 4 - X 5 := fun b ↦ by
    fin_cases b <;> simp [dl', σ]
  have hlin : ∀ i j : Fin 6, (X i - X j : MvPolynomial (Fin 6) L).IsHomogeneous 1 := fun i j ↦
    (isHomogeneous_X L i).sub (isHomogeneous_X L j)
  have hterm := fun a b ↦ homogeneousComponent_mul_lin_lin
    (if a = 0 then (X 0 - X 2 : MvPolynomial (Fin 6) L) else X 1 - X 2)
    (if b = 0 then (X 3 - X 5 : MvPolynomial (Fin 6) L) else X 4 - X 5)
    (aeval σ (MvPolynomial.map (algebraMap K L) (rename (levelArgs3 a b) (F₀ a b))))
    (by split_ifs <;> exact hlin _ _) (by split_ifs <;> exact hlin _ _)
  simp only [w2Poly3, map_sum, map_mul, hdl_σ, hdl'_σ]
  refine ⟨?_, ?_, ?_⟩
  · refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ (hterm a b).1
  · refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ (hterm a b).2.1
  · simp only [Fin.sum_univ_two, (hterm _ _).2.2, hG0, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide, hessianN6]
    ring

/-! ## 3. All three singleton-factor planes and `ExcludedShape` -/

/-- Plane 1 (`a = 0 ∧ b = 0`): forces `(X 2 - X 3) ∣ evalAtExit R y₀`. -/
theorem dvd_X2_sub_X3_of_a_b_eq_zero {R : MvPolynomial (Fin 8) K} {y₀ : K}
    {F₀ : Fin 2 → Fin 2 → MvPolynomial (Fin 3) K} (hF₀ : evalAtExit R y₀ = w2Poly3 F₀)
    (ha : genCoeff (F₀ 0 0) = 0) (hb : genCoeff (F₀ 0 1) = 0) :
    (X 2 - X 3) ∣ evalAtExit R y₀ := by
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 3) K) (RatFn (Fin 3) K)
  have h00 : F₀ 0 0 = 0 := hinj (by simpa [genCoeff] using ha)
  have h01 : F₀ 0 1 = 0 := hinj (by simpa [genCoeff] using hb)
  refine ⟨dl' 0 * rename (levelArgs3 1 0) (F₀ 1 0) + dl' 1 * rename (levelArgs3 1 1) (F₀ 1 1), ?_⟩
  rw [hF₀]
  simp only [w2Poly3, Fin.sum_univ_two, h00, h01, map_zero, mul_zero, add_zero, zero_add,
    dl, Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

/-- Plane 2 (`c = 0 ∧ d = 0`): forces `(X 1 - X 3) ∣ evalAtExit R y₀`. -/
theorem dvd_X1_sub_X3_of_c_d_eq_zero {R : MvPolynomial (Fin 8) K} {y₀ : K}
    {F₀ : Fin 2 → Fin 2 → MvPolynomial (Fin 3) K} (hF₀ : evalAtExit R y₀ = w2Poly3 F₀)
    (hc : genCoeff (F₀ 1 0) = 0) (hd : genCoeff (F₀ 1 1) = 0) :
    (X 1 - X 3) ∣ evalAtExit R y₀ := by
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 3) K) (RatFn (Fin 3) K)
  have h10 : F₀ 1 0 = 0 := hinj (by simpa [genCoeff] using hc)
  have h11 : F₀ 1 1 = 0 := hinj (by simpa [genCoeff] using hd)
  refine ⟨dl' 0 * rename (levelArgs3 0 0) (F₀ 0 0) + dl' 1 * rename (levelArgs3 0 1) (F₀ 0 1), ?_⟩
  rw [hF₀]
  simp only [w2Poly3, Fin.sum_univ_two, h10, h11, map_zero, mul_zero, add_zero,
    dl, Matrix.cons_val_zero]
  ring

/-- Key multiaffine identity for Plane 3 (`a + c = 0 ∧ b + d = 0`):
`(X₁ - X₃) · F(X₀, X₂, X_s) - (X₂ - X₃) · F(X₀, X₁, X_s) = (X₁ - X₂) · F(X₀, X₃, X_s)`
whenever `F` has degree `≤ 1` in its middle variable `X₁`. -/
private theorem diff_rename_aff1 {F : MvPolynomial (Fin 3) K} (hF : F.degreeOf 1 ≤ 1) (s : Fin 8) :
    (X 1 - X 3) * rename ![0, 2, s] F - (X 2 - X 3) * rename ![0, 1, s] F =
      (X 1 - X 2) * rename ![0, 3, s] F := by
  obtain ⟨α, β, hα, hβ, rfl⟩ := aff_of_degreeOf_le hF
  have hren : ∀ (t₁ t₂ : Fin 8) (p : MvPolynomial (Fin 3) K), (1 : Fin 3) ∉ p.vars →
      rename ![0, t₁, s] p = rename ![0, t₂, s] p := fun t₁ t₂ p hp ↦ by
    obtain ⟨q, rfl⟩ := exists_rename_eq_of_vars_subset_range p (![0, 2] : Fin 2 → Fin 3) (by decide)
      (fun v hv ↦ by
        fin_cases v
        · exact ⟨0, rfl⟩
        · exact absurd (Finset.mem_coe.mp hv) hp
        · exact ⟨1, rfl⟩)
    rw [rename_rename, rename_rename]
    congr 2
    funext i; fin_cases i <;> rfl
  simp only [map_add, map_mul, rename_X, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [hren 2 3 α hα, hren 1 3 α hα, hren 2 3 β hβ, hren 1 3 β hβ]
  ring

/-- Plane 3 (`a + c = 0 ∧ b + d = 0`): forces `(X 1 - X 2) ∣ evalAtExit R y₀`. -/
theorem dvd_X1_sub_X2_of_ac_bd_eq_zero {R : MvPolynomial (Fin 8) K} {y₀ : K}
    {F₀ : Fin 2 → Fin 2 → MvPolynomial (Fin 3) K}
    (hMA : ∀ a b v, (F₀ a b).degreeOf v ≤ 1) (hF₀ : evalAtExit R y₀ = w2Poly3 F₀)
    (hac : genCoeff (F₀ 0 0) + genCoeff (F₀ 1 0) = 0)
    (hbd : genCoeff (F₀ 0 1) + genCoeff (F₀ 1 1) = 0) :
    (X 1 - X 2) ∣ evalAtExit R y₀ := by
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 3) K) (RatFn (Fin 3) K)
  have h10 : F₀ 1 0 = -F₀ 0 0 := eq_neg_of_add_eq_zero_right
    (hinj (by simpa [genCoeff, map_add] using hac))
  have h11 : F₀ 1 1 = -F₀ 0 1 := eq_neg_of_add_eq_zero_right
    (hinj (by simpa [genCoeff, map_add] using hbd))
  refine ⟨dl' 0 * rename ![0, 3, 5] (F₀ 0 0) + dl' 1 * rename ![0, 3, 4] (F₀ 0 1), ?_⟩
  rw [hF₀]
  simp only [w2Poly3, Fin.sum_univ_two, h10, h11, map_neg, dl, levelArgs3, barSlot, barSlot',
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have h0 := diff_rename_aff1 (hMA 0 0 1) 5
  have h1 := diff_rename_aff1 (hMA 0 1 1) 4
  linear_combination dl' 0 * h0 + dl' 1 * h1

/-- Every clause of `O2ResidualHessian.ExcludedShape` forces a singleton-difference factor
`X 1 - X 2`, `X 1 - X 3`, or `X 2 - X 3` of `evalAtExit R y₀`. -/
theorem exists_singleton_diff_dvd_of_excludedShape {R : MvPolynomial (Fin 8) K} {y₀ : K}
    {F₀ : Fin 2 → Fin 2 → MvPolynomial (Fin 3) K}
    (hMA : ∀ a b v, (F₀ a b).degreeOf v ≤ 1) (hF₀ : evalAtExit R y₀ = w2Poly3 F₀)
    (hex : ExcludedShape (genCoeff (F₀ 0 0)) (genCoeff (F₀ 0 1))
      (genCoeff (F₀ 1 0)) (genCoeff (F₀ 1 1))) :
    (X 1 - X 2) ∣ evalAtExit R y₀ ∨ (X 1 - X 3) ∣ evalAtExit R y₀ ∨
      (X 2 - X 3) ∣ evalAtExit R y₀ := by
  rcases hex with ⟨ha, hb⟩ | ⟨hac, hbd⟩ | ⟨_, hc, hd⟩
  · exact Or.inr (Or.inr (dvd_X2_sub_X3_of_a_b_eq_zero hF₀ ha hb))
  · exact Or.inl (dvd_X1_sub_X2_of_ac_bd_eq_zero hMA hF₀ hac hbd)
  · exact Or.inr (Or.inl (dvd_X1_sub_X3_of_c_d_eq_zero hF₀ hc hd))

theorem not_excludedShape_of_noSingletonDiffFactor {R : MvPolynomial (Fin 8) K} {y₀ : K}
    {F₀ : Fin 2 → Fin 2 → MvPolynomial (Fin 3) K}
    (hMA : ∀ a b v, (F₀ a b).degreeOf v ≤ 1) (hF₀ : evalAtExit R y₀ = w2Poly3 F₀)
    (hnd : NoSingletonDiffFactor (evalAtExit R y₀)) :
    ¬ ExcludedShape (genCoeff (F₀ 0 0)) (genCoeff (F₀ 0 1))
      (genCoeff (F₀ 1 0)) (genCoeff (F₀ 1 1)) := by
  intro hex
  rcases exists_singleton_diff_dvd_of_excludedShape hMA hF₀ hex with h12 | h13 | h23
  · exact hnd.1 h12
  · exact hnd.2.1 h13
  · exact hnd.2.2 h23

/-! ## 4. Conditional rule-level exclusion assembly -/

/-- **Conditional constant-exit zero-gradient exclusion**:
for `[Field K] [CharZero K]` and an irreducible multiaffine GA rule `R` with `7 ∈ R.vars`,
constant exit `y₀`, nonzero lower level pivot, doubly singular upper pivot, vanishing six lower
level gradients, and `NoSingletonDiffFactor (evalAtExit R y₀)`, the generic Hessian normal form
cannot satisfy `FlatnessCubicsZero`. -/
theorem false_of_constantExit_zeroGrad_of_noDiffFactor [CharZero K]
    {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (hIrr : Irreducible R)
    (h7 : (7 : Fin 8) ∈ R.vars) (hGA : GenericAgree (evalP R))
    {y₀ : K} (hLP : HasLowerPivotNonzero R) (hUp : HasDoublySingularUpperPivot R y₀)
    (hZG : HasConstantExitZeroGrad R y₀)
    (hnd : NoSingletonDiffFactor (evalAtExit R y₀))
    (hcub : ∀ F₀ : Fin 2 → Fin 2 → MvPolynomial (Fin 3) K,
      (∀ a b v, (F₀ a b).degreeOf v ≤ 1) → evalAtExit R y₀ = w2Poly3 F₀ →
      FlatnessCubicsZero (genCoeff (F₀ 0 0)) (genCoeff (F₀ 0 1))
        (genCoeff (F₀ 1 0)) (genCoeff (F₀ 1 1))) : False := by
  obtain ⟨F₀, hMA, hF₀⟩ := exists_w2Poly3_of_constantExit_zeroGrad hR hZG
  have : CharZero (RatFn (Fin 3) K) :=
    charZero_of_injective_algebraMap (algebraMap K (RatFn (Fin 3) K)).injective
  obtain ⟨hDeg0, hDeg1, hDeg2⟩ := lowerJetPoly_homogeneousComponent_of_w2Poly3 hF₀
  exact false_of_constantExit_zeroGrad_flatnessCubicsZero hR hIrr h7 hGA
    (eval_lowerLevel7_pivot7Free_ne_zero hR hLP)
    (eval_upperLevel7_pivot7Free_eq_zero hUp)
    hDeg0 hDeg1 hDeg2
    (hcub F₀ hMA hF₀)
    (not_excludedShape_of_noSingletonDiffFactor hMA hF₀ hnd)

end

end IntegrableSystems.CubeType.O2ResidualWeightedNormal
