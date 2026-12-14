module

public import IntegrableSystems.Classification.CubeTypeO2ResidualWeightedBetaSingleton
public import IntegrableSystems.Classification.CubeTypeO2ResidualWeightedBetaPairCert

/-!
# Unconditional exclusion of pure-pair lower gradients (§34)

Notes: `docs/conjectures/o2-rds-astra.md` §34.

For a field `K` of characteristic zero and an irreducible multiaffine generically agreeing cube
rule `R : MvPolynomial (Fin 8) K` with `7 ∈ R.vars`, constant exit `y₀ : K`, nonzero lower level
pivot (`HasLowerPivotNonzero R`), and doubly singular upper pivot
(`HasDoublySingularUpperPivot R y₀`), this module unconditionally excludes every pure-pair lower
gradient `G = lowerGrad R y₀ = (0, 0, 0; u, w, v)` (`IsPurePairGrad (lowerGrad R y₀)`).

## Proof architecture (§34.1 bypass via `F_lead`)
1. Up to order reversal `Symmetry.gen 2` (swapping `G 3 ↔ G 5`), assume `v = G 5 ≠ 0` and set
   `t = G 3 / v`, so `G = ![0, 0, 0, t*v, -(1+t)*v, v]` (using `G 3 + G 4 + G 5 = 0`).
2. For `l = 0` and `e0 = ![0, 4, 5, 6, 7, 8, 9]`, `linJacMatrix G 0 e0` is lower triangular with
   diagonal `![1, 1, 1, 1, v, v, v]`, so `det = v ^ 3 ≠ 0` for EVERY `t`.
3. From `pivot_series_dvd_of_linJac_ne_zero` at `l = 0`, the leading homogeneous part `D_lead` of
   `A_shift = coefficientShift μ (pivot7Free R)` satisfies `aeval (betaLinMap G 0) D_lead ≠ 0` and
   `aeval (betaLinMap G k) D_lead = C (c k) * aeval (betaLinMap G 0) D_lead` for all `k : Fin 4`.
4. Let `F_orig = dropLast 7 (evalAtExit R y₀) = C y₀ * pivot7Free R + const7Free R` and
   `F_shift = coefficientShift μ F_orig`. Then `F_orig ≠ 0` (since `G 5 ≠ 0`), `eval 0 F_shift = 0`
   (since `μ = lowerLevel7 genP genQ y₀` lies on the constant-exit level locus), so `F_lead` is
   nonzero, squarefree, homogeneous of degree `s ≥ 1`, satisfies `pderiv 0 F_lead = 0`,
   `pderiv 1 F_lead + pderiv 2 F_lead + pderiv 3 F_lead = 0`, and when `s = 1` vanishes on
   `X 4 = X 5 = X 6 = 0` (since `G 0 = G 1 = G 2 = 0`).
5. From the shifted cross identity `A(U_0) * F(U_k) = A(U_k) * F(U_0)` at order `r + s`, canceling
   `aeval (betaLinMap G 0) D_lead ≠ 0` gives
   `aeval (betaLinMap G k) F_lead = C (c k) * aeval (betaLinMap G 0) F_lead`.
6. Mapping `F_lead` to `F6 : MvPolynomial (Fin 6) L` via `(0, a, b, c, v*p, v*q, v*r)` and
   specializing `(X 4..X 9) ↦ (a, b, c, d, e, h)` yields `aeval (T_j t) F6 = C (c_j) * F6`,
   contradicting `O2ResidualWeightedBetaPairCert.eq_zero_of_pair_transport_rigid`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ResidualWeightedBetaPair

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2ResidualPivot
open IntegrableSystems.CubeType.O2ResidualFlat
open IntegrableSystems.CubeType.O2ResidualJacobianRational
open IntegrableSystems.CubeType.O2ResidualWeighted
open IntegrableSystems.CubeType.O2ResidualWeightedDivisor
open IntegrableSystems.CubeType.O2ResidualWeightedCube
open IntegrableSystems.CubeType.O2ResidualWeightedNormal
open IntegrableSystems.CubeType.O2ResidualWeightedBetaLead
open IntegrableSystems.CubeType.O2ResidualWeightedBetaMixed
open IntegrableSystems.CubeType.O2ResidualWeightedBetaSingleton
open IntegrableSystems.CubeType.O2ResidualWeightedBetaPairCert
open IntegrableSystems.CubeType.O2ConjSInfra
open IntegrableSystems.CubeType.ReversalTransport

noncomputable section

attribute [local instance] MvPolynomial.algebraMvPolynomial

section Helpers

variable {K L : Type*} [Field K] [Field L]

/-- The `7 × 7` column selector `e0 = ![0, 4, 5, 6, 7, 8, 9]` for the submersive `l = 0` minor. -/
def pairE0 : Fin 7 → Fin 10 := ![0, 4, 5, 6, 7, 8, 9]

theorem pairE0_injective : Function.Injective pairE0 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [pairE0] at h <;> rfl

/-- `linJacMatrix G 0 pairE0` is lower triangular with determinant `(G 5) ^ 3`. -/
theorem linJacMatrix_pairE0_det (G : Fin 6 → L) :
    (linJacMatrix G 0 pairE0).det = (G 5) ^ 3 := by
  have htri : (linJacMatrix G 0 pairE0).BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hlt : i < j := hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hlt (by decide)
      | simp [linJacMatrix, betaLinMap, pairE0, -eval_zero, eval_zero_pderiv_betaLinForm,
          lowerFace6, Fin.sum_univ_six]
  rw [Matrix.det_of_isLowerTriangular _ htri, Fin.prod_univ_seven]
  simp only [linJacMatrix, Matrix.of_apply, betaLinMap, pairE0,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    pderiv_X, Pi.single_eq_same, map_one, eval_zero_pderiv_betaLinForm,
    lowerFace6, Fin.sum_univ_six, Fin.reduceEq, ↓reduceIte, zero_add, add_zero, one_mul]
  ring

/-- `degreeOf i (shiftHom μ P) ≤ degreeOf i P`: shifting variables by constants does not increase
individual coordinate degrees. -/
theorem degreeOf_shiftHom_le (μ : Fin 7 → L) (P : MvPolynomial (Fin 7) L) (i : Fin 7) :
    (shiftHom μ P).degreeOf i ≤ P.degreeOf i := by
  conv_lhs => rw [shiftHom, P.as_sum, map_sum]
  refine le_trans (degreeOf_sum_le i _ _) (Finset.sup_le fun m hm ↦ ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  refine le_trans (degreeOf_mul_le i _ _) ?_
  rw [degreeOf_C, zero_add]
  unfold Finsupp.prod
  refine le_trans (degreeOf_prod_le i _ _) ?_
  have hle_sum : ∑ j ∈ m.support, ((X j + C (μ j)) ^ m j).degreeOf i ≤ m i := by
    by_cases him : i ∈ m.support
    · rw [Finset.sum_eq_single i]
      · refine le_trans (degreeOf_pow_le i _ _) ?_
        have h1 : (X i + C (μ i)).degreeOf i ≤ 1 := by
          refine le_trans (degreeOf_add_le i _ _) (max_le ?_ ?_)
          · rw [degreeOf_X]; simp
          · rw [degreeOf_C]; exact Nat.zero_le 1
        exact le_trans (Nat.mul_le_mul_left _ h1) (by omega)
      · intro j _ hji
        refine Nat.eq_zero_of_le_zero (le_trans (degreeOf_pow_le i _ _) ?_)
        have h0 : (X j + C (μ j)).degreeOf i = 0 := by
          refine Nat.eq_zero_of_le_zero (le_trans (degreeOf_add_le i _ _) (max_le ?_ ?_))
          · rw [degreeOf_X, ite_eq_right hji.symm]
          · rw [degreeOf_C]
        rw [h0, mul_zero]
      · intro h; exact absurd him h
    · have h0 : ∑ j ∈ m.support, ((X j + C (μ j)) ^ m j).degreeOf i = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hji : j ≠ i := fun h ↦ him (h ▸ hj)
        refine Nat.eq_zero_of_le_zero (le_trans (degreeOf_pow_le i _ _) ?_)
        have hz : (X j + C (μ j)).degreeOf i = 0 := by
          refine Nat.eq_zero_of_le_zero (le_trans (degreeOf_add_le i _ _) (max_le ?_ ?_))
          · rw [degreeOf_X, ite_eq_right hji.symm]
          · rw [degreeOf_C]
        rw [hz, mul_zero]
      rw [h0]; exact Nat.zero_le _
  exact le_trans hle_sum (MvPolynomial.monomial_le_degreeOf i hm)

/-- `degreeOf i (homogeneousComponent s P) ≤ degreeOf i P`. -/
theorem degreeOf_homogeneousComponent_le {n : ℕ} (s : ℕ) (P : MvPolynomial (Fin n) L) (i : Fin n) :
    (MvPolynomial.homogeneousComponent s P).degreeOf i ≤ P.degreeOf i := by
  rw [degreeOf_eq_sup, degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have hne : (MvPolynomial.homogeneousComponent s P).coeff m ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hm
  rw [coeff_homogeneousComponent] at hne
  split_ifs at hne with hd
  · exact Finset.le_sup (f := fun d : Fin n →₀ ℕ ↦ d i) (MvPolynomial.mem_support_iff.mpr hne)
  · exact absurd rfl hne

/-- `degreeOf i (dropLast 7 (evalAtExit R y₀)) ≤ 1` when `PolyMA R`. -/
theorem degreeOf_dropLast_evalAtExit_le_one {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (y₀ : K) (i : Fin 7) :
    (dropLast 7 (evalAtExit R y₀)).degreeOf i ≤ 1 := by
  have h7 : (7 : Fin 8) ∉ (evalAtExit R y₀).vars := notMem_vars_evalAtExit R y₀
  have hren : rename Fin.castSucc (dropLast 7 (evalAtExit R y₀)) = evalAtExit R y₀ := by
    rw [evalAtExit_eq_linear hR y₀]
    have hdrop_ren : ∀ P : MvPolynomial (Fin 7) K, dropLast 7 (rename Fin.castSucc P) = P := fun P ↦ by
      unfold dropLast
      rw [aeval_rename]
      have hcomp : (Fin.snoc (X : Fin 7 → MvPolynomial (Fin 7) K) 0) ∘ Fin.castSucc = X := by
        funext j; exact Fin.snoc_castSucc _ _ _
      rw [hcomp, aeval_X_left]; rfl
    rw [map_add, map_mul, hdrop_ren, hdrop_ren]
    simp [dropLast, MvPolynomial.algebraMap_eq]
  have hd := degreeOf_rename_of_injective (Fin.castSucc_injective 7) i (p := dropLast 7 (evalAtExit R y₀))
  rw [hren] at hd
  rw [← hd]
  -- degreeOf i.castSucc (evalAtExit R y₀) ≤ degreeOf i.castSucc R ≤ 1
  unfold evalAtExit
  rw [R.as_sum, map_sum]
  refine le_trans (degreeOf_sum_le i.castSucc _ _) (Finset.sup_le fun m hm ↦ ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  refine le_trans (degreeOf_mul_le i.castSucc _ _) ?_
  rw [degreeOf_C, zero_add]
  unfold Finsupp.prod
  refine le_trans (degreeOf_prod_le i.castSucc _ _) ?_
  have hle : ∑ j ∈ m.support, (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 (C y₀) j ^ m j).degreeOf i.castSucc ≤
      m i.castSucc := by
    by_cases him : i.castSucc ∈ m.support
    · rw [Finset.sum_eq_single i.castSucc]
      · refine le_trans (degreeOf_pow_le i.castSucc _ _) ?_
        rw [update_of_ne (show i.castSucc ≠ (7 : Fin 8) from Fin.castSucc_ne_last i),
          degreeOf_X, ite_eq_left rfl, mul_one]
      · intro j _ hji
        refine Nat.eq_zero_of_le_zero (le_trans (degreeOf_pow_le i.castSucc _ _) ?_)
        have hz : (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 (C y₀) j).degreeOf i.castSucc = 0 := by
          by_cases hj7 : j = 7
          · subst hj7; rw [update_self, degreeOf_C]
          · rw [update_of_ne hj7, degreeOf_X, ite_eq_right hji.symm]
        rw [hz, mul_zero]
      · intro h; exact absurd him h
    · have h0 : ∑ j ∈ m.support,
          (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 (C y₀) j ^ m j).degreeOf i.castSucc = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hji : j ≠ i.castSucc := fun h ↦ him (h ▸ hj)
        refine Nat.eq_zero_of_le_zero (le_trans (degreeOf_pow_le i.castSucc _ _) ?_)
        have hz : (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 (C y₀) j).degreeOf i.castSucc = 0 := by
          by_cases hj7 : j = 7
          · subst hj7; rw [update_self, degreeOf_C]
          · rw [update_of_ne hj7, degreeOf_X, ite_eq_right hji.symm]
        rw [hz, mul_zero]
      rw [h0]; exact Nat.zero_le _
  exact le_trans hle (le_trans (MvPolynomial.monomial_le_degreeOf i.castSucc hm) (hR i.castSucc))

/-- `dropLast 7 (evalAtExit R y₀) = C y₀ * pivot7Free R + const7Free R`. -/
theorem dropLast_evalAtExit_eq {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (y₀ : K) :
    dropLast 7 (evalAtExit R y₀) = C y₀ * pivot7Free R + const7Free R := by
  rw [evalAtExit_eq_linear hR y₀]
  have hdrop_ren : ∀ P : MvPolynomial (Fin 7) K, dropLast 7 (rename Fin.castSucc P) = P := fun P ↦ by
    unfold dropLast
    rw [aeval_rename]
    have hcomp : (Fin.snoc (X : Fin 7 → MvPolynomial (Fin 7) K) 0) ∘ Fin.castSucc = X := by
      funext j; exact Fin.snoc_castSucc _ _ _
    rw [hcomp, aeval_X_left]; rfl
  rw [map_add, map_mul, hdrop_ren, hdrop_ren]
  simp [dropLast, MvPolynomial.algebraMap_eq]

/-- Coefficient-wise partial derivative `coeffPderivFun` for `MvPolynomial (Fin 7) (MvPolynomial (Fin 3) K)`. -/
private def coeffPderiv7 (v : Fin 3)
    (P : MvPolynomial (Fin 7) (MvPolynomial (Fin 3) K)) :
    MvPolynomial (Fin 7) (MvPolynomial (Fin 3) K) :=
  ∑ d ∈ P.support, monomial d (pderiv v (P.coeff d))

private theorem coeff_coeffPderiv7 (v : Fin 3)
    (P : MvPolynomial (Fin 7) (MvPolynomial (Fin 3) K)) (d : Fin 7 →₀ ℕ) :
    (coeffPderiv7 v P).coeff d = pderiv v (P.coeff d) := by
  unfold coeffPderiv7
  rw [MvPolynomial.coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, map_zero]

private theorem coeffPderiv7_add (v : Fin 3)
    (P Q : MvPolynomial (Fin 7) (MvPolynomial (Fin 3) K)) :
    coeffPderiv7 v (P + Q) = coeffPderiv7 v P + coeffPderiv7 v Q := by
  ext d m
  have h1 : (coeffPderiv7 v (P + Q)).coeff d = (coeffPderiv7 v P + coeffPderiv7 v Q).coeff d := by
    simp only [coeff_coeffPderiv7, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
  exact congrArg (fun f : MvPolynomial (Fin 3) K ↦ f.coeff m) h1

private theorem coeffPderiv7_mul (v : Fin 3)
    (P Q : MvPolynomial (Fin 7) (MvPolynomial (Fin 3) K)) :
    coeffPderiv7 v (P * Q) = coeffPderiv7 v P * Q + P * coeffPderiv7 v Q := by
  ext d m
  have h1 : (coeffPderiv7 v (P * Q)).coeff d =
      (coeffPderiv7 v P * Q + P * coeffPderiv7 v Q).coeff d := by
    rw [coeff_coeffPderiv7, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      coeff_mul, coeff_mul, coeff_mul, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [pderiv_mul, coeff_coeffPderiv7, coeff_coeffPderiv7]
  exact congrArg (fun f : MvPolynomial (Fin 3) K ↦ f.coeff m) h1

private theorem coeffPderiv7_C (v : Fin 3) (a : MvPolynomial (Fin 3) K) :
    coeffPderiv7 v (C a) = C (pderiv v a) := by
  ext d m
  have h1 : (coeffPderiv7 v (C a)).coeff d = (C (pderiv v a)).coeff d := by
    rw [coeff_coeffPderiv7, coeff_C, coeff_C]
    split_ifs <;> simp
  exact congrArg (fun f : MvPolynomial (Fin 3) K ↦ f.coeff m) h1

private theorem coeffPderiv7_X (v : Fin 3) (i : Fin 7) :
    coeffPderiv7 v (X i : MvPolynomial (Fin 7) (MvPolynomial (Fin 3) K)) = 0 := by
  ext d m
  have h1 : (coeffPderiv7 v (X i)).coeff d =
      (0 : MvPolynomial (Fin 7) (MvPolynomial (Fin 3) K)).coeff d := by
    rw [coeff_coeffPderiv7, MvPolynomial.coeff_X, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split_ifs <;> simp
  exact congrArg (fun f : MvPolynomial (Fin 3) K ↦ f.coeff m) h1

/-- For any nonzero `P : MvPolynomial (Fin 7) K` whose `coefficientShift` at
`μ = upperLevel7 genP genQ y₀L` has order `s`, its leading homogeneous component `P_lead` satisfies
`pderiv 0 P_lead = 0` and `pderiv 1 P_lead + pderiv 2 P_lead + pderiv 3 P_lead = 0`. -/
theorem pderiv_weightedLead_upperLevel7 {P : MvPolynomial (Fin 7) K} (y₀ : K) :
    let L := RatFn (Fin 3) K
    let y₀L : L := algebraMap K L y₀
    let P_shift : MvPolynomial (Fin 7) L :=
      coefficientShift (upperLevel7 (genP (K := K)) genQ y₀L) P
    let P_lead : MvPolynomial (Fin 7) L := weightedLead (fun _ ↦ 1) P_shift
    pderiv 0 P_lead = 0 ∧ pderiv 1 P_lead + pderiv 2 P_lead + pderiv 3 P_lead = 0 := by
  intro L y₀L P_shift P_lead
  let w1 : Fin 7 → ℕ := fun _ ↦ 1
  set s := weightedOrder w1 P_shift
  have hw_deg : ∀ d : Fin 7 →₀ ℕ, Finsupp.weight w1 d = d.degree := fun d ↦ by
    rw [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum]
    simp [w1]
  have hP_hom_eq : P_lead = MvPolynomial.homogeneousComponent s P_shift := by
    ext d
    change (weightedHomogeneousComponent w1 s P_shift).coeff d =
      (MvPolynomial.homogeneousComponent s P_shift).coeff d
    rw [coeff_weightedHomogeneousComponent, coeff_homogeneousComponent, hw_deg]
  let z3 : Fin 7 → MvPolynomial (Fin 3) K := ![X 1, X 2, X 2, X 2, C y₀, C y₀, C y₀]
  let Φ : MvPolynomial (Fin 7) K →ₐ[K] MvPolynomial (Fin 7) (MvPolynomial (Fin 3) K) :=
    aeval (fun i : Fin 7 ↦ X i + C (z3 i))
  have hΦ_map : MvPolynomial.map (algebraMap (MvPolynomial (Fin 3) K) L) (Φ P) = P_shift := by
    have hhom : (MvPolynomial.map (algebraMap (MvPolynomial (Fin 3) K) L)).comp Φ.toRingHom =
        coefficientShift (upperLevel7 (genP (K := K)) genQ y₀L) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Φ, aeval_C,
          coefficientShift, shiftHom]
        change MvPolynomial.map (algebraMap (MvPolynomial (Fin 3) K) L) (C (C c)) =
          aeval _ (MvPolynomial.map (algebraMap K L) (C c))
        rw [MvPolynomial.map_C, MvPolynomial.map_C, aeval_C, MvPolynomial.algebraMap_eq]
        congr 1
      · intro i
        have hy0_eq : algebraMap (MvPolynomial (Fin 3) K) L (C y₀) = y₀L := by
          rw [← MvPolynomial.algebraMap_eq]
          exact (IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 3) K) L y₀).symm
        fin_cases i
        · simp [Φ, z3, coefficientShift, shiftHom, upperLevel7, genP]; rfl
        · simp [Φ, z3, coefficientShift, shiftHom, upperLevel7, genQ]; rfl
        · simp [Φ, z3, coefficientShift, shiftHom, upperLevel7, genQ]; rfl
        · simp [Φ, z3, coefficientShift, shiftHom, upperLevel7, genQ]; rfl
        · simp [Φ, z3, coefficientShift, shiftHom, upperLevel7, hy0_eq]
        · simp [Φ, z3, coefficientShift, shiftHom, upperLevel7, hy0_eq]
        · simp [Φ, z3, coefficientShift, shiftHom, upperLevel7, hy0_eq]
    exact RingHom.congr_fun hhom P
  have hΦ_pd1 : ∀ Q : MvPolynomial (Fin 7) K, coeffPderiv7 1 (Φ Q) = pderiv 0 (Φ Q) := fun Q ↦ by
    induction Q using MvPolynomial.induction_on with
    | C c =>
      have : Φ (C c) = C (C c) := by simp [Φ, MvPolynomial.algebraMap_eq]
      rw [this, coeffPderiv7_C, pderiv_C, pderiv_C, map_zero]
    | add p q hp hq => simp only [map_add, coeffPderiv7_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, coeffPderiv7_mul, pderiv_mul, hp]
      have hi : coeffPderiv7 1 (Φ (X i)) = pderiv 0 (Φ (X i)) := by
        fin_cases i <;>
          simp [Φ, z3, map_add, coeffPderiv7_add, coeffPderiv7_X, coeffPderiv7_C, pderiv_X]
      rw [hi]
  have hΦ_pd2 : ∀ Q : MvPolynomial (Fin 7) K,
      coeffPderiv7 2 (Φ Q) = pderiv 1 (Φ Q) + pderiv 2 (Φ Q) + pderiv 3 (Φ Q) := fun Q ↦ by
    induction Q using MvPolynomial.induction_on with
    | C c =>
      have : Φ (C c) = C (C c) := by simp [Φ, MvPolynomial.algebraMap_eq]
      rw [this, coeffPderiv7_C, pderiv_C, pderiv_C, pderiv_C, pderiv_C, map_zero, add_zero, add_zero]
    | add p q hp hq => simp only [map_add, coeffPderiv7_add, hp, hq]; ring
    | mul_X p i hp =>
      simp only [map_mul, coeffPderiv7_mul, pderiv_mul, hp]
      have hi : coeffPderiv7 2 (Φ (X i)) =
          pderiv 1 (Φ (X i)) + pderiv 2 (Φ (X i)) + pderiv 3 (Φ (X i)) := by
        fin_cases i <;>
          simp [Φ, z3, map_add, coeffPderiv7_add, coeffPderiv7_X, coeffPderiv7_C, pderiv_X]
      rw [hi]; ring
  have hcoeff_lt : ∀ d : Fin 7 →₀ ℕ, d.degree < s → (Φ P).coeff d = 0 := fun d hd ↦ by
    have h0 : P_shift.coeff d = 0 := by
      by_contra hne
      have hm : d ∈ P_shift.support := MvPolynomial.mem_support_iff.mpr hne
      have hle := weightedOrder_le_weight (w := w1) hm
      rw [hw_deg] at hle
      omega
    rw [← hΦ_map, coeff_map] at h0
    exact (IsFractionRing.injective (MvPolynomial (Fin 3) K) L) (by simpa using h0)
  have hdeg_add1 : ∀ (d : Fin 7 →₀ ℕ) (j : Fin 7), (d + Finsupp.single j 1).degree = d.degree + 1 :=
    fun d j ↦ by rw [map_add, Finsupp.degree_single]
  constructor
  · ext d
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_pderiv, hP_hom_eq,
      coeff_homogeneousComponent, hdeg_add1]
    split_ifs with hd
    · have hd_lt : d.degree < s := by omega
      have hc0 : (coeffPderiv7 1 (Φ P)).coeff d = 0 := by
        rw [coeff_coeffPderiv7, hcoeff_lt d hd_lt, map_zero]
      rw [hΦ_pd1, coeff_pderiv] at hc0
      have hmap0 := congrArg (algebraMap (MvPolynomial (Fin 3) K) L) hc0
      simp only [map_mul, map_zero, map_add, map_natCast, map_one] at hmap0
      rw [← coeff_map, hΦ_map] at hmap0
      exact hmap0
    · simp
  · ext d
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, AddMonoidAlgebra.coeff_add,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply,
      coeff_pderiv, coeff_pderiv, coeff_pderiv, hP_hom_eq, coeff_homogeneousComponent,
      coeff_homogeneousComponent, coeff_homogeneousComponent]
    simp only [hdeg_add1]
    by_cases hds : d.degree + 1 = s
    · simp only [hds, ↓reduceIte]
      have hd_lt : d.degree < s := by omega
      have hc0 : (coeffPderiv7 2 (Φ P)).coeff d = 0 := by
        rw [coeff_coeffPderiv7, hcoeff_lt d hd_lt, map_zero]
      rw [hΦ_pd2, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        Finsupp.add_apply, coeff_pderiv, coeff_pderiv, coeff_pderiv] at hc0
      have hmap0 := congrArg (algebraMap (MvPolynomial (Fin 3) K) L) hc0
      simp only [map_add, map_mul, map_zero, map_natCast, map_one, ← coeff_map, hΦ_map] at hmap0
      exact hmap0
    · simp [hds]

/-- Evaluating any `Q : MvPolynomial (Fin 8) K` with `rename levelMap Q = 0` at
`Fin.snoc (upperLevel7 genP genQ y₀L) 0` (when `7 ∉ Q.vars`) gives `0`. -/
theorem eval_upperLevel7_dropLast_eq_zero {Q : MvPolynomial (Fin 8) K} {y₀ : K}
    (hQ : rename levelMap Q = 0) :
    MvPolynomial.eval (upperLevel7 (genP (K := K)) genQ (algebraMap K (RatFn (Fin 3) K) y₀))
      (MvPolynomial.map (algebraMap K (RatFn (Fin 3) K)) (dropLast 7 Q)) = 0 := by
  set L := RatFn (Fin 3) K
  set y₀L : L := algebraMap K L y₀
  let evLvl : MvPolynomial (Fin 4) K →+* L :=
    (MvPolynomial.eval (![genP (K := K), genQ, y₀L, 0] : Fin 4 → L)).comp
      (MvPolynomial.map (algebraMap K L))
  have hhom : (MvPolynomial.eval (upperLevel7 (genP (K := K)) genQ y₀L)).comp
      ((MvPolynomial.map (algebraMap K L)).comp (dropLast 7).toRingHom) =
      evLvl.comp (rename levelMap).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        dropLast, aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.map_C, eval_C,
        evLvl, rename_C]
    · intro i
      fin_cases i <;>
        (simp [evLvl, dropLast, upperLevel7, levelMap, Fin.snoc]; try rfl)
  have h1 := RingHom.congr_fun hhom Q
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1
  rw [h1, hQ, map_zero]

private theorem pderiv_coefficientShift [Algebra K L] (μ : Fin 7 → L) (idx : Fin 7)
    (Q : MvPolynomial (Fin 7) K) :
    pderiv idx (coefficientShift μ Q) = coefficientShift μ (pderiv idx Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [coefficientShift, shiftHom, MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, pderiv_mul, hp, map_add, pderiv_X]
    congr 1
    by_cases hji : j = idx
    · subst hji; simp [coefficientShift, shiftHom, pderiv_X]
    · rw [Pi.single_eq_of_ne hji, map_zero, mul_zero]
      simp [coefficientShift, shiftHom, pderiv_X, Pi.single_eq_of_ne hji]

private theorem pderiv_dropLast_pair (idx : Fin 7) (Q : MvPolynomial (Fin 8) K) :
    pderiv idx (dropLast 7 Q) = dropLast 7 (pderiv idx.castSucc Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [dropLast]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, hp]
    congr 2
    rw [dropLast, aeval_X, pderiv_X]
    cases j using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, map_zero, Pi.single_eq_of_ne (Fin.castSucc_ne_last idx).symm, map_zero]
    | cast u =>
      rw [Fin.snoc_castSucc, pderiv_X]
      by_cases h : u = idx
      · subst h; rw [Pi.single_eq_same, Pi.single_eq_same, map_one]
      · have h' : u.castSucc ≠ idx.castSucc := fun eq ↦ h (Fin.castSucc_injective _ eq)
        rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h', map_zero]

private theorem degreeOf_scale6_le (v : L) (i : Fin 7) (j : Fin 6) :
    ((![0, X 0, X 1, X 2, C v * X 3, C v * X 4, C v * X 5] :
      Fin 7 → MvPolynomial (Fin 6) L) i).degreeOf j ≤ if i = j.succ then 1 else 0 := by
  have hCX : ∀ k : Fin 6, (C v * X k).degreeOf j ≤ if j = k then 1 else 0 := fun k ↦
    le_trans (degreeOf_mul_le j _ _) (by rw [degreeOf_C, zero_add, degreeOf_X])
  cases i using Fin.cases with
  | zero => simp
  | succ k =>
    have hiff : (k.succ = j.succ) ↔ (j = k) := by
      constructor
      · intro h; exact (Fin.succ_injective _ h).symm
      · intro h; rw [h]
    rw [if_congr hiff rfl rfl]
    fin_cases k
    · change (X 0 : MvPolynomial (Fin 6) L).degreeOf j ≤ _; rw [degreeOf_X]; exact le_rfl
    · change (X 1 : MvPolynomial (Fin 6) L).degreeOf j ≤ _; rw [degreeOf_X]; exact le_rfl
    · change (X 2 : MvPolynomial (Fin 6) L).degreeOf j ≤ _; rw [degreeOf_X]; exact le_rfl
    · exact hCX 3
    · exact hCX 4
    · exact hCX 5

end Helpers

/-! ## Pure-pair exclusion (`G 5 ≠ 0` and full `IsPurePairGrad`) -/

section PurePairExclusion

variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 400000 in
/-- **Pure-pair exclusion for `G 5 ≠ 0` (§34)**:
no irreducible multiaffine generically agreeing cube rule with `7 ∈ R.vars`, constant exit `y₀`,
and nonzero lower pivot can have `G 0 = G 1 = G 2 = 0` and `G 5 ≠ 0`. -/
theorem false_of_pure_pair_G5_ne_zero {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (hIrr : Irreducible R) (h7 : (7 : Fin 8) ∈ R.vars)
    (hGA : GenericAgree (evalP R)) {y₀ : K} (hLP : HasLowerPivotNonzero R)
    (hCE : rename levelMap (evalAtExit R y₀) = 0)
    (hG0 : lowerGrad R y₀ 0 = 0) (hG1 : lowerGrad R y₀ 1 = 0) (hG2 : lowerGrad R y₀ 2 = 0)
    (hG5 : lowerGrad R y₀ 5 ≠ 0) : False := by
  set L := RatFn (Fin 3) K
  set y₀L : L := algebraMap K L y₀
  set G : Fin 6 → L := lowerGrad R y₀
  set v : L := G 5
  set t : L := G 3 / v
  have hv : v ≠ 0 := hG5
  have hG3 : G 3 = t * v := by
    simp only [t]; exact (div_mul_cancel₀ _ hv).symm
  have hG4 : G 4 = -(1 + t) * v := by
    have hsum : G 3 + G 4 + G 5 = 0 := lowerGrad_pair_sum hCE
    linear_combination hsum - hG3
  have ha₀ := eval_lowerLevel7_pivot7Free_ne_zero hR hLP
  set μ : Fin 7 → L := upperLevel7 (genP (K := K)) genQ y₀L
  set U := upperInputSeries hR ha₀ y₀L
  let w1 : Fin 7 → ℕ := fun _ ↦ 1
  have hw_deg : ∀ d : Fin 7 →₀ ℕ, Finsupp.weight w1 d = d.degree := fun d ↦ by
    rw [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum]; simp [w1]
  -- 1. Submersive l = 0 minor (det = v^3 ≠ 0 for EVERY t!)
  have hdet0 : (linJacMatrix G 0 pairE0).det ≠ 0 := by
    rw [linJacMatrix_pairE0_det G]
    exact pow_ne_zero 3 hv
  -- 2. D_lead (leading part of A_shift) satisfies aeval (betaLinMap G 0) D_lead ≠ 0 and
  --    aeval (betaLinMap G k) D_lead = C (c k) * aeval (betaLinMap G 0) D_lead.
  set A_shift : MvPolynomial (Fin 7) L := coefficientShift μ (pivot7Free R)
  have hA_ne : A_shift ≠ 0 :=
    (map_ne_zero_iff _ (injective_of_flat _ (coefficientShift_flat _))).mpr
      (pivot7Free_ne_zero hR h7)
  set r := weightedOrder w1 A_shift
  set D_lead := weightedLead w1 A_shift
  have hD_hom_eq : D_lead = MvPolynomial.homogeneousComponent r A_shift := by
    ext d
    change (weightedHomogeneousComponent w1 r A_shift).coeff d =
      (MvPolynomial.homogeneousComponent r A_shift).coeff d
    rw [coeff_weightedHomogeneousComponent, coeff_homogeneousComponent, hw_deg]
  have hD_hom : D_lead.IsHomogeneous r := by
    rw [hD_hom_eq]; exact homogeneousComponent_isHomogeneous r A_shift
  have hD_ne : D_lead ≠ 0 := weightedLead_ne_zero hA_ne
  have hD0_ne : aeval (betaLinMap G 0) D_lead ≠ 0 :=
    (map_ne_zero_iff _ (aeval_betaLinMap_injective_of_linJac_ne_zero G 0 pairE0 pairE0_injective hdet0)).mpr hD_ne
  have hA_lt : ∀ (l : Fin 4) (k : ℕ), k < r →
      PowerSeries.coeff k (aeval (U l) A_shift) = 0 := fun l k hk ↦
    coeff_aeval_eq_zero_of_lt (hasWeightedLead_upperInputSeries_linear hR hLP hCE l)
      (fun d hd ↦ weightedOrder_le_weight hd) hk
  have hA_r : ∀ l : Fin 4,
      PowerSeries.coeff r (aeval (U l) A_shift) = aeval (betaLinMap G l) D_lead := fun l ↦
    coeff_aeval_eq_aeval_weightedHomogeneousComponent
      (hasWeightedLead_upperInputSeries_linear hR hLP hCE l)
      (fun d hd ↦ weightedOrder_le_weight hd)
  have hD_prop : ∀ k : Fin 4,
      ∃ ck : L, aeval (betaLinMap G k) D_lead = C ck * aeval (betaLinMap G 0) D_lead := fun k ↦ by
    obtain ⟨Q, hQ⟩ := pivot_series_dvd_of_linJac_ne_zero hR hIrr h7 hGA hLP hCE
      pairE0_injective hdet0 k
    have hdvd : aeval (betaLinMap G 0) D_lead ∣ aeval (betaLinMap G k) D_lead := by
      refine ⟨PowerSeries.coeff 0 Q, ?_⟩
      have hcr := congrArg (PowerSeries.coeff r) hQ
      rw [hA_r k, PowerSeries.coeff_mul] at hcr
      rw [Finset.sum_eq_single (r, 0)] at hcr
      · rw [hA_r 0] at hcr; exact hcr
      · intro x hx hne
        have hsum : x.1 + x.2 = r := Finset.mem_antidiagonal.mp hx
        have hx1 : x.1 < r := by
          by_contra hge
          exact hne (Prod.ext (by omega) (by omega))
        rw [hA_lt 0 x.1 hx1, zero_mul]
      · intro h; simp at h
    exact aeval_betaLinMap_eq_C_mul_of_dvd hD_hom hdvd
  choose c hc using hD_prop
  -- 3. F_orig = dropLast 7 (evalAtExit R y₀), F_shift = coefficientShift μ F_orig, F_lead
  set F_orig : MvPolynomial (Fin 7) K := dropLast 7 (evalAtExit R y₀)
  have hF_orig_ne : F_orig ≠ 0 := by
    intro h0
    have hev0 : evalAtExit R y₀ = 0 := by
      have hren : rename Fin.castSucc F_orig = evalAtExit R y₀ := by
        dsimp only [F_orig]
        rw [dropLast_evalAtExit_eq hR y₀, evalAtExit_eq_linear hR y₀, map_add, map_mul, rename_C]
      rw [← hren, h0, map_zero]
    have hpd0 : pderiv 6 (evalAtExit R y₀) = 0 := by rw [hev0, map_zero]
    have hG5_0 : lowerGrad R y₀ 5 = 0 := by
      unfold lowerGrad
      change -MvPolynomial.eval genLower8 (MvPolynomial.map (algebraMap K L)
        (pderiv 6 (evalAtExit R y₀))) / genLowerPivot R = 0
      rw [hpd0, map_zero, map_zero, neg_zero, zero_div]
    exact hv hG5_0
  set F_shift : MvPolynomial (Fin 7) L := coefficientShift μ F_orig
  have hF_shift_ne : F_shift ≠ 0 :=
    (map_ne_zero_iff _ (injective_of_flat _ (coefficientShift_flat _))).mpr hF_orig_ne
  have hF_ev0 : MvPolynomial.eval 0 F_shift = 0 := by
    have hhom : (MvPolynomial.eval (0 : Fin 7 → L)).comp (coefficientShift μ) =
        (MvPolynomial.eval μ).comp (MvPolynomial.map (algebraMap K L)) := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [coefficientShift, shiftHom]
      · intro i; simp [coefficientShift, shiftHom]
    change ((MvPolynomial.eval 0).comp (coefficientShift μ)) F_orig = 0
    rw [hhom]
    exact eval_upperLevel7_dropLast_eq_zero hCE
  set s := weightedOrder w1 F_shift
  set F_lead := weightedLead w1 F_shift
  have hF_hom_eq : F_lead = MvPolynomial.homogeneousComponent s F_shift := by
    ext d
    change (weightedHomogeneousComponent w1 s F_shift).coeff d =
      (MvPolynomial.homogeneousComponent s F_shift).coeff d
    rw [coeff_weightedHomogeneousComponent, coeff_homogeneousComponent, hw_deg]
  have hF_hom : F_lead.IsHomogeneous s := by
    rw [hF_hom_eq]; exact homogeneousComponent_isHomogeneous s F_shift
  have hF_ne : F_lead ≠ 0 := weightedLead_ne_zero hF_shift_ne
  have hs_ge : 1 ≤ s := by
    by_contra hlt
    have hs0 : s = 0 := by omega
    have h0 : MvPolynomial.homogeneousComponent 0 F_shift = 0 := by
      rw [homogeneousComponent_zero, ← MvPolynomial.constantCoeff_eq, ← eval_zero,
        hF_ev0, map_zero]
    rw [hs0, h0] at hF_hom_eq
    exact hF_ne hF_hom_eq
  have hF_deg : ∀ i : Fin 7, F_lead.degreeOf i ≤ 1 := fun i ↦ by
    rw [hF_hom_eq]
    refine le_trans (degreeOf_homogeneousComponent_le s F_shift i) ?_
    refine le_trans (degreeOf_shiftHom_le μ _ i) ?_
    have hmap_deg : (MvPolynomial.map (algebraMap K L) F_orig).degreeOf i ≤ F_orig.degreeOf i := by
      rw [degreeOf_eq_sup, degreeOf_eq_sup]
      refine Finset.sup_le fun m hm ↦ Finset.le_sup (f := fun d : Fin 7 →₀ ℕ ↦ d i)
        (MvPolynomial.mem_support_iff.mpr fun h0 ↦
          MvPolynomial.mem_support_iff.mp hm (by rw [coeff_map, h0, map_zero]))
    exact le_trans hmap_deg (degreeOf_dropLast_evalAtExit_le_one hR y₀ i)
  obtain ⟨hpd0_F, hpd123_F⟩ := pderiv_weightedLead_upperLevel7 (P := F_orig) y₀
  have h0_not_vars : (0 : Fin 7) ∉ F_lead.vars := by
    intro hm
    have hpos : 0 < F_lead.degreeOf 0 := degreeOf_pos_of_mem_vars hm
    have hle := hF_deg 0
    have hdeg1 : F_lead.degreeOf 0 = 1 := by omega
    have hne : pderiv 0 F_lead ≠ 0 := by
      rw [degreeOf_eq_sup] at hdeg1
      obtain ⟨m, hm_supp, hm0⟩ : ∃ m ∈ F_lead.support, m 0 = 1 := by
        by_contra hall
        push Not at hall
        have hsup0 : F_lead.support.sup (fun d : Fin 7 →₀ ℕ ↦ d 0) = 0 := by
          refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm' ↦ ?_)
          have hle' := le_trans (MvPolynomial.monomial_le_degreeOf 0 hm') (hF_deg 0)
          have hne1 := hall m hm'
          omega
        omega
      intro h0
      let m' : Fin 7 →₀ ℕ := m - Finsupp.single 0 1
      have hc := congrArg (fun P : MvPolynomial (Fin 7) L ↦ P.coeff m') h0
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_pderiv] at hc
      have hadd : m' + Finsupp.single 0 1 = m := by
        ext j; by_cases hj : j = 0
        · subst hj; simp [m', hm0]
        · simp [m', Finsupp.single_eq_of_ne hj]
      have hm0' : m' 0 = 0 := by simp [m', hm0]
      rw [hadd, hm0'] at hc
      simp only [Nat.cast_zero, zero_add, mul_one] at hc
      exact MvPolynomial.mem_support_iff.mp hm_supp hc
    exact hne hpd0_F
  -- 4. Shifted cross identity A(U_0) * F(U_k) = A(U_k) * F(U_0) -> proportionality of F_lead
  have hF_shift_eq : F_shift = C y₀L * A_shift + coefficientShift μ (const7Free R) := by
    simp only [F_shift, F_orig, A_shift, dropLast_evalAtExit_eq hR y₀, map_add, map_mul]
    congr 1
    simp [coefficientShift, shiftHom, MvPolynomial.algebraMap_eq, y₀L]
  have hF_lt : ∀ (l : Fin 4) (k : ℕ), k < s →
      PowerSeries.coeff k (aeval (U l) F_shift) = 0 := fun l k hk ↦
    coeff_aeval_eq_zero_of_lt (hasWeightedLead_upperInputSeries_linear hR hLP hCE l)
      (fun d hd ↦ weightedOrder_le_weight hd) hk
  have hF_s : ∀ l : Fin 4,
      PowerSeries.coeff s (aeval (U l) F_shift) = aeval (betaLinMap G l) F_lead := fun l ↦
    coeff_aeval_eq_aeval_weightedHomogeneousComponent
      (hasWeightedLead_upperInputSeries_linear hR hLP hCE l)
      (fun d hd ↦ weightedOrder_le_weight hd)
  have hF_prop : ∀ k : Fin 4,
      aeval (betaLinMap G k) F_lead = C (c k) * aeval (betaLinMap G 0) F_lead := fun k ↦ by
    have hcross := cross_upperInputSeries hR hGA ha₀ y₀L 0 k
    have hcrossF : aeval (U 0) A_shift * aeval (U k) F_shift =
        aeval (U k) A_shift * aeval (U 0) F_shift := by
      rw [hF_shift_eq, map_add, map_mul, aeval_C, map_add, map_mul, aeval_C]
      linear_combination hcross
    have hcrs := congrArg (PowerSeries.coeff (r + s)) hcrossF
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at hcrs
    have hsum_eq : ∀ l m : Fin 4,
        ∑ x ∈ Finset.antidiagonal (r + s),
          PowerSeries.coeff x.1 (aeval (U l) A_shift) *
            PowerSeries.coeff x.2 (aeval (U m) F_shift) =
        aeval (betaLinMap G l) D_lead * aeval (betaLinMap G m) F_lead := fun l m ↦ by
      rw [Finset.sum_eq_single (r, s)]
      · rw [hA_r l, hF_s m]
      · intro x hx hne
        have hsum : x.1 + x.2 = r + s := Finset.mem_antidiagonal.mp hx
        by_cases hx1 : x.1 < r
        · rw [hA_lt l x.1 hx1, zero_mul]
        · have hx2 : x.2 < s := by
            by_contra hge
            exact hne (Prod.ext (by omega) (by omega))
          rw [hF_lt m x.2 hx2, mul_zero]
      · intro h; simp at h
    rw [hsum_eq 0 k, hsum_eq k 0, hc k] at hcrs
    exact mul_left_cancel₀ hD0_ne (by linear_combination hcrs)
  -- 5. Map F_lead to F6 : MvPolynomial (Fin 6) L via (0, a, b, c, v*p, v*q, v*r)
  let σ : Fin 7 → MvPolynomial (Fin 6) L :=
    ![0, X 0, X 1, X 2, C v * X 3, C v * X 4, C v * X 5]
  set F6 : MvPolynomial (Fin 6) L := aeval σ F_lead
  have hF6_ne : F6 ≠ 0 := by
    intro h0
    let τ : Fin 6 → MvPolynomial (Fin 7) L :=
      ![X 1, X 2, X 3, C v⁻¹ * X 4, C v⁻¹ * X 5, C v⁻¹ * X 6]
    have hinv : aeval τ F6 = F_lead := by
      have hcomp : aeval τ (aeval σ F_lead) = aeval (fun i ↦ aeval τ (σ i)) F_lead := by
        rw [← AlgHom.comp_apply]
        congr 1
        apply MvPolynomial.algHom_ext
        intro i; simp
      rw [hcomp]
      conv_rhs => rw [← aeval_X_left_apply F_lead]
      rw [F_lead.as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [aeval_monomial, aeval_monomial]
      congr 1
      refine Finsupp.prod_congr fun i hi ↦ ?_
      have hi0 : i ≠ 0 := fun h ↦ h0_not_vars (by
        subst h
        exact mem_vars_iff_degreeOf_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le
          (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)) (monomial_le_degreeOf 0 hm))))
      fin_cases i
      · exact absurd rfl hi0
      · simp [σ, τ]
      · simp [σ, τ]
      · simp [σ, τ]
      · simp [σ, τ, MvPolynomial.algebraMap_eq, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hv]
      · simp [σ, τ, MvPolynomial.algebraMap_eq, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hv]
      · simp [σ, τ, MvPolynomial.algebraMap_eq, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hv]
    rw [h0, map_zero] at hinv
    exact hF_ne hinv.symm
  have hF6_hom : F6.IsHomogeneous s := by
    dsimp only [F6]
    rw [F_lead.as_sum, map_sum]
    refine IsHomogeneous.sum _ _ _ fun d hd ↦ ?_
    have hdeg : d.degree = s := by
      have h1 := hF_hom (MvPolynomial.mem_support_iff.mp hd)
      simpa [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum] using h1
    rw [aeval_monomial, MvPolynomial.algebraMap_eq]
    have hσ1 : ∀ i ∈ d.support, (σ i ^ d i).IsHomogeneous (d i) := fun i hi ↦ by
      have hi0 : i ≠ 0 := fun h ↦ h0_not_vars (by
        subst h
        exact mem_vars_iff_degreeOf_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le
          (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)) (monomial_le_degreeOf 0 hd))))
      have h1 : (σ i).IsHomogeneous 1 := by
        fin_cases i
        · exact absurd rfl hi0
        · exact isHomogeneous_X L 0
        · exact isHomogeneous_X L 1
        · exact isHomogeneous_X L 2
        · simpa [σ] using (isHomogeneous_C (Fin 6) v).mul (isHomogeneous_X L 3)
        · simpa [σ] using (isHomogeneous_C (Fin 6) v).mul (isHomogeneous_X L 4)
        · simpa [σ] using (isHomogeneous_C (Fin 6) v).mul (isHomogeneous_X L 5)
      simpa using h1.pow (d i)
    have hprod : (d.prod fun i e ↦ σ i ^ e).IsHomogeneous d.degree := by
      unfold Finsupp.prod; rw [Finsupp.degree_apply]
      exact IsHomogeneous.prod d.support _ _ hσ1
    rw [hdeg] at hprod
    simpa using (isHomogeneous_C (Fin 6) (F_lead.coeff d)).mul hprod
  have hF6_deg : ∀ j : Fin 6, F6.degreeOf j ≤ 1 := fun j ↦ by
    have hσ_deg : ∀ (i : Fin 7), (σ i).degreeOf j ≤ if i = j.succ then 1 else 0 :=
      fun i ↦ degreeOf_scale6_le v i j
    dsimp only [F6]
    rw [F_lead.as_sum, map_sum]
    refine le_trans (degreeOf_sum_le j _ _) (Finset.sup_le fun m hm ↦ ?_)
    rw [aeval_monomial, MvPolynomial.algebraMap_eq]
    refine le_trans (degreeOf_mul_le j _ _) ?_
    rw [degreeOf_C, zero_add]
    unfold Finsupp.prod
    refine le_trans (degreeOf_prod_le j _ _) ?_
    have hle : ∑ i ∈ m.support, (σ i ^ m i).degreeOf j ≤ m j.succ := by
      by_cases hjm : j.succ ∈ m.support
      · rw [Finset.sum_eq_single j.succ]
        · refine le_trans (degreeOf_pow_le j _ _) ?_
          have h1 : (σ j.succ).degreeOf j ≤ 1 := by simpa using hσ_deg j.succ
          exact le_trans (Nat.mul_le_mul_left _ h1) (by omega)
        · intro i _ hij
          refine Nat.eq_zero_of_le_zero (le_trans (degreeOf_pow_le j _ _) ?_)
          have hz : (σ i).degreeOf j = 0 :=
            Nat.eq_zero_of_le_zero (by simpa [hij] using hσ_deg i)
          rw [hz, mul_zero]
        · intro h; exact absurd hjm h
      · have h0 : ∑ i ∈ m.support, (σ i ^ m i).degreeOf j = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hij : i ≠ j.succ := fun h ↦ hjm (h ▸ hi)
          refine Nat.eq_zero_of_le_zero (le_trans (degreeOf_pow_le j _ _) ?_)
          have hz : (σ i).degreeOf j = 0 :=
            Nat.eq_zero_of_le_zero (by simpa [hij] using hσ_deg i)
          rw [hz, mul_zero]
        rw [h0]; exact Nat.zero_le _
    exact le_trans hle (le_trans (MvPolynomial.monomial_le_degreeOf j.succ hm) (hF_deg j.succ))
  have hF6_pd : pderiv 0 F6 + pderiv 1 F6 + pderiv 2 F6 = 0 := by
    have hp0 : ∀ P : MvPolynomial (Fin 7) L, pderiv 0 (aeval σ P) = aeval σ (pderiv 1 P) := fun P ↦ by
      induction P using MvPolynomial.induction_on with
      | C a => simp [MvPolynomial.algebraMap_eq]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp =>
        simp only [map_mul, aeval_X, pderiv_mul, hp, map_add, pderiv_X]
        congr 1; fin_cases i <;> simp [σ, pderiv_X]
    have hp1 : ∀ P : MvPolynomial (Fin 7) L, pderiv 1 (aeval σ P) = aeval σ (pderiv 2 P) := fun P ↦ by
      induction P using MvPolynomial.induction_on with
      | C a => simp [MvPolynomial.algebraMap_eq]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp =>
        simp only [map_mul, aeval_X, pderiv_mul, hp, map_add, pderiv_X]
        congr 1; fin_cases i <;> simp [σ, pderiv_X]
    have hp2 : ∀ P : MvPolynomial (Fin 7) L, pderiv 2 (aeval σ P) = aeval σ (pderiv 3 P) := fun P ↦ by
      induction P using MvPolynomial.induction_on with
      | C a => simp [MvPolynomial.algebraMap_eq]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp =>
        simp only [map_mul, aeval_X, pderiv_mul, hp, map_add, pderiv_X]
        congr 1; fin_cases i <;> simp [σ, pderiv_X]
    rw [hp0 F_lead, hp1 F_lead, hp2 F_lead, ← map_add, ← map_add, hpd123_F, map_zero]
  have hF6_right0 : s = 1 →
      aeval (![X 0, X 1, X 2, 0, 0, 0] : Fin 6 → MvPolynomial (Fin 6) L) F6 = 0 := fun hs1 ↦ by
    -- When s = 1, F_lead = homogeneousComponent 1 F_shift, so its X 1, X 2, X 3 coefficients are
    -- eval 0 (pderiv i F_shift) = eval μ (pderiv i F_orig) = 0 from G 0 = G 1 = G 2 = 0!
    have hcoeff_F : ∀ (i : Fin 3),
        F_lead.coeff (Finsupp.single (⟨i.1 + 1, by omega⟩ : Fin 7) 1) = 0 := fun i ↦ by
      let idx : Fin 7 := ⟨i.1 + 1, by omega⟩
      have h1 : F_lead.coeff (Finsupp.single idx 1) = F_shift.coeff (Finsupp.single idx 1) := by
        rw [hF_hom_eq, hs1, coeff_homogeneousComponent]
        simp [Finsupp.degree_single]
      have h2 : F_shift.coeff (Finsupp.single idx 1) =
          MvPolynomial.eval 0 (pderiv idx F_shift) := by
        rw [eval_zero, MvPolynomial.constantCoeff_eq, coeff_pderiv]
        simp
      have h3 : MvPolynomial.eval 0 (pderiv idx F_shift) =
          MvPolynomial.eval μ (MvPolynomial.map (algebraMap K L) (pderiv idx F_orig)) := by
        rw [pderiv_coefficientShift]
        have hhom : (MvPolynomial.eval (0 : Fin 7 → L)).comp (coefficientShift μ) =
            (MvPolynomial.eval μ).comp (MvPolynomial.map (algebraMap K L)) := by
          apply MvPolynomial.ringHom_ext
          · intro a; simp [coefficientShift, shiftHom]
          · intro j; simp [coefficientShift, shiftHom]
        exact RingHom.congr_fun hhom (pderiv idx F_orig)
      have h4 : pderiv idx F_orig = dropLast 7 (pderiv idx.castSucc (evalAtExit R y₀)) :=
        pderiv_dropLast_pair idx (evalAtExit R y₀)
      have hren0 : rename levelMap (pderiv idx.castSucc (evalAtExit R y₀)) = 0 := by
        have hGi : lowerGrad R y₀ ⟨i.1, by omega⟩ = 0 := by
          fin_cases i
          · exact hG0
          · exact hG1
          · exact hG2
        unfold lowerGrad at hGi
        rw [div_eq_zero_iff] at hGi
        have hnum : MvPolynomial.eval genLower8
            (MvPolynomial.map (algebraMap K L) (pderiv idx.castSucc (evalAtExit R y₀))) = 0 := by
          rcases hGi with hneg | hpiv
          · exact neg_eq_zero.mp hneg
          · exact absurd hpiv ha₀
        exact (eval_genLower8_eq_zero_iff
          (notMem_vars_pderiv_of_notMem (notMem_vars_evalAtExit R y₀))).mp hnum
      rw [h1, h2, h3, h4]
      exact eval_upperLevel7_dropLast_eq_zero hren0
    dsimp only [F6]
    rw [F_lead.as_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hdeg1 : m.degree = 1 := by
      have h1 := hF_hom (MvPolynomial.mem_support_iff.mp hm)
      rw [hs1] at h1
      simpa [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum] using h1
    have hsum7 : m 0 + m 1 + m 2 + m 3 + m 4 + m 5 + m 6 = 1 := by
      rw [← hdeg1, Finsupp.degree_apply,
        Finset.sum_subset (Finset.subset_univ m.support) (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi),
        Fin.sum_univ_seven]
    have hcases : m = Finsupp.single 0 1 ∨ m = Finsupp.single 1 1 ∨ m = Finsupp.single 2 1 ∨
        m = Finsupp.single 3 1 ∨ m = Finsupp.single 4 1 ∨ m = Finsupp.single 5 1 ∨
        m = Finsupp.single 6 1 := by
      have h1 : m 0 = 1 ∨ m 1 = 1 ∨ m 2 = 1 ∨ m 3 = 1 ∨ m 4 = 1 ∨ m 5 = 1 ∨ m 6 = 1 := by omega
      rcases h1 with h | h | h | h | h | h | h
      · left; ext j; fin_cases j <;> simp <;> omega
      · right; left; ext j; fin_cases j <;> simp <;> omega
      · right; right; left; ext j; fin_cases j <;> simp <;> omega
      · right; right; right; left; ext j; fin_cases j <;> simp <;> omega
      · right; right; right; right; left; ext j; fin_cases j <;> simp <;> omega
      · right; right; right; right; right; left; ext j; fin_cases j <;> simp <;> omega
      · right; right; right; right; right; right; ext j; fin_cases j <;> simp <;> omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [aeval_monomial, Finsupp.prod_single_index (by simp), pow_one]; simp [σ]
    · have h0 : F_lead.coeff (Finsupp.single 1 1) = 0 := hcoeff_F 0
      rw [h0, map_zero, map_zero, map_zero]
    · have h0 : F_lead.coeff (Finsupp.single 2 1) = 0 := hcoeff_F 1
      rw [h0, map_zero, map_zero, map_zero]
    · have h0 : F_lead.coeff (Finsupp.single 3 1) = 0 := hcoeff_F 2
      rw [h0, map_zero, map_zero, map_zero]
    · rw [aeval_monomial, Finsupp.prod_single_index (by simp), pow_one]; simp [σ]
    · rw [aeval_monomial, Finsupp.prod_single_index (by simp), pow_one]; simp [σ]
    · rw [aeval_monomial, Finsupp.prod_single_index (by simp), pow_one]; simp [σ]
  -- 6. Specialize SrcPoly L -> MvPolynomial (Fin 6) L sending (X 4..X 9) |-> (a, b, c, d, e, h)
  let ψ : SrcPoly L →ₐ[L] MvPolynomial (Fin 6) L :=
    aeval ![0, 0, 0, 0, X 0, X 1, X 2, linD t, linE t, linH t]
  have hψ_P : ψ (betaLinForm G 0) = C v * X 3 := by
    simp only [ψ, betaLinForm, Fin.sum_univ_six, lowerFace6, hG0, hG1, hG2, hG3, hG4,
      map_add, map_mul, aeval_C, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, linD, MvPolynomial.algebraMap_eq, C_0, zero_mul, zero_add]
    simp only [C_neg, C_add, C_1]
    ring
  have hψ_Q : ψ (betaLinForm G 1) = C v * X 4 := by
    simp only [ψ, betaLinForm, Fin.sum_univ_six, lowerFace6, hG0, hG1, hG2, hG3, hG4,
      map_add, map_mul, aeval_C, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, linE, MvPolynomial.algebraMap_eq, C_0, zero_mul, zero_add]
    simp only [C_neg, C_add, C_1]
    ring
  have hψ_R : ψ (betaLinForm G 2) = C v * X 5 := by
    simp only [ψ, betaLinForm, Fin.sum_univ_six, lowerFace6, hG0, hG1, hG2, hG3, hG4,
      map_add, map_mul, aeval_C, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, linH, MvPolynomial.algebraMap_eq, C_0, zero_mul, zero_add]
    simp only [C_neg, C_add, C_1]
    ring
  have hψ_S : ψ (betaLinForm G 3) = C v * linS t := by
    simp only [ψ, betaLinForm, Fin.sum_univ_six, lowerFace6, hG0, hG1, hG2, hG3, hG4,
      map_add, map_mul, aeval_C, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, linS, MvPolynomial.algebraMap_eq, C_0, zero_mul, zero_add]
    simp only [C_neg, C_add, C_1]
    ring
  have hψ_0 : ψ (aeval (betaLinMap G 0) F_lead) = F6 := by
    have hcomp : ψ.comp (aeval (betaLinMap G 0)) = aeval σ := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp [ψ, betaLinMap, σ]
      · simp [ψ, betaLinMap, σ]
      · simp [ψ, betaLinMap, σ]
      · simp [ψ, betaLinMap, σ]
      · simpa [betaLinMap, σ] using hψ_P
      · simpa [betaLinMap, σ] using hψ_Q
      · simpa [betaLinMap, σ] using hψ_R
    exact AlgHom.congr_fun hcomp F_lead
  have hψ_1 : ψ (aeval (betaLinMap G 1) F_lead) = aeval (T2 t) F6 := by
    have hcomp : ψ.comp (aeval (betaLinMap G 1)) = (aeval (T2 t)).comp (aeval σ) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp [ψ, betaLinMap, σ]
      · simp [ψ, betaLinMap, σ, T2]
      · simp [ψ, betaLinMap, σ, T2]
      · simp [ψ, betaLinMap, σ, T2]
      · simp [betaLinMap, σ, T2, MvPolynomial.algebraMap_eq, hψ_P]
      · simp [betaLinMap, σ, T2, MvPolynomial.algebraMap_eq, hψ_Q]
      · simp [betaLinMap, σ, T2, MvPolynomial.algebraMap_eq, hψ_S]
    exact AlgHom.congr_fun hcomp F_lead
  have hψ_2 : ψ (aeval (betaLinMap G 2) F_lead) = aeval (T3 t) F6 := by
    have hcomp : ψ.comp (aeval (betaLinMap G 2)) = (aeval (T3 t)).comp (aeval σ) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp [ψ, betaLinMap, σ]
      · simp [ψ, betaLinMap, σ, T3]
      · simp [ψ, betaLinMap, σ, T3]
      · simp [ψ, betaLinMap, σ, T3]
      · simp [betaLinMap, σ, T3, MvPolynomial.algebraMap_eq, hψ_P]
      · simp [betaLinMap, σ, T3, MvPolynomial.algebraMap_eq, hψ_R]
      · simp [betaLinMap, σ, T3, MvPolynomial.algebraMap_eq, hψ_S]
    exact AlgHom.congr_fun hcomp F_lead
  have hψ_3 : ψ (aeval (betaLinMap G 3) F_lead) = aeval (T4 t) F6 := by
    have hcomp : ψ.comp (aeval (betaLinMap G 3)) = (aeval (T4 t)).comp (aeval σ) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp [ψ, betaLinMap, σ]
      · simp [ψ, betaLinMap, σ, T4]
      · simp [ψ, betaLinMap, σ, T4]
      · simp [ψ, betaLinMap, σ, T4]
      · simp [betaLinMap, σ, T4, MvPolynomial.algebraMap_eq, hψ_Q]
      · simp [betaLinMap, σ, T4, MvPolynomial.algebraMap_eq, hψ_R]
      · simp [betaLinMap, σ, T4, MvPolynomial.algebraMap_eq, hψ_S]
    exact AlgHom.congr_fun hcomp F_lead
  have hT2 : aeval (T2 t) F6 = C (c 1) * F6 := by
    have h := congrArg ψ (hF_prop 1)
    rw [hψ_1, map_mul, hψ_0] at h
    simpa [ψ, MvPolynomial.algebraMap_eq] using h
  have hT3 : aeval (T3 t) F6 = C (c 2) * F6 := by
    have h := congrArg ψ (hF_prop 2)
    rw [hψ_2, map_mul, hψ_0] at h
    simpa [ψ, MvPolynomial.algebraMap_eq] using h
  have hT4 : aeval (T4 t) F6 = C (c 3) * F6 := by
    have h := congrArg ψ (hF_prop 3)
    rw [hψ_3, map_mul, hψ_0] at h
    simpa [ψ, MvPolynomial.algebraMap_eq] using h
  exact hF6_ne (eq_zero_of_pair_transport_rigid hs_ge hF6_deg hF6_hom hF6_pd hF6_right0 hT2 hT3 hT4)

/-- **Unconditional pure-pair exclusion (§34)**:
no irreducible multiaffine generically agreeing cube rule with `7 ∈ R.vars`, constant exit `y₀`,
and nonzero lower pivot can have a pure-pair lower gradient. -/
theorem false_of_pure_pair_lowerGrad {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (hIrr : Irreducible R) (h7 : (7 : Fin 8) ∈ R.vars)
    (hGA : GenericAgree (evalP R)) {y₀ : K} (hLP : HasLowerPivotNonzero R)
    (hCE : rename levelMap (evalAtExit R y₀) = 0)
    (hpair : IsPurePairGrad (lowerGrad R y₀)) : False := by
  have hs2 := lowerGrad_pair_sum hCE
  have h35 : lowerGrad R y₀ 3 ≠ 0 ∨ lowerGrad R y₀ 5 ≠ 0 := by
    by_contra hnot
    push Not at hnot
    have h4 : lowerGrad R y₀ 4 = 0 := by linear_combination hs2 - hnot.1 - hnot.2
    rcases hpair.2.2.2 with h3 | h4' | h5
    · exact h3 hnot.1
    · exact h4' h4
    · exact h5 hnot.2
  rcases h35 with h3 | h5
  · -- Apply Symmetry.gen 2 reversal to swap G 3 ↔ G 5
    have hgrad_rev := lowerGrad_rename_gen2 hR y₀
    have h7' : (7 : Fin 8) ∈ (rename (Symmetry.gen 2) R).vars := by
      rw [mem_vars_iff_degreeOf_ne_zero] at h7 ⊢
      have hd := degreeOf_rename_of_injective (Symmetry.gen 2).injective (7 : Fin 8) (p := R)
      rw [show Symmetry.gen 2 7 = 7 from rfl] at hd
      rwa [hd]
    have hG0' : lowerGrad (rename (Symmetry.gen 2) R) y₀ 0 = 0 := by rw [hgrad_rev]; exact hpair.2.2.1
    have hG1' : lowerGrad (rename (Symmetry.gen 2) R) y₀ 1 = 0 := by rw [hgrad_rev]; exact hpair.2.1
    have hG2' : lowerGrad (rename (Symmetry.gen 2) R) y₀ 2 = 0 := by rw [hgrad_rev]; exact hpair.1
    have hG5' : lowerGrad (rename (Symmetry.gen 2) R) y₀ 5 ≠ 0 := by rw [hgrad_rev]; exact h3
    exact false_of_pure_pair_G5_ne_zero (polyMA_rename_gen2 hR)
      ((irreducible_rename_iff R).mpr hIrr) h7'
      ((genericAgree_rename_iff R).mpr hGA) (hasLowerPivotNonzero_rename_gen2 hLP)
      (constantExit_rename_gen2 hCE) hG0' hG1' hG2' hG5'
  · exact false_of_pure_pair_G5_ne_zero hR hIrr h7 hGA hLP hCE
      hpair.1 hpair.2.1 hpair.2.2.1 h5

end PurePairExclusion

end
end IntegrableSystems.CubeType.O2ResidualWeightedBetaPair
