module

public import IntegrableSystems.Classification.CubeTypeO2ResidualWeightedNormal
public import IntegrableSystems.Classification.CubeTypeO2ResidualWeightedFactors
public import IntegrableSystems.Classification.CubeTypeReversalTransport

/-!
# First-order formal upper maps, pivot divisibility (§31.2 / §39.1), and reversal transport

Notes: `docs/conjectures/o2-rds-astra.md` §§31–32, §39.1, and §42.1.

For a multiaffine, irreducible, generically agreeing cube rule `R : MvPolynomial (Fin 8) K`
(`[Field K] [CharZero K]`) with constant exit `y₀ : K`, nonzero lower level pivot
(`HasLowerPivotNonzero R`), and doubly singular upper pivot (`HasDoublySingularUpperPivot R y₀`):

1. **Lower level gradient (`lowerGrad R y₀ : Fin 6 → RatFn (Fin 3) K`)**:
   * Exact zero-sum layer identities `G 0 + G 1 + G 2 = 0` and `G 3 + G 4 + G 5 = 0`
     (`lowerGrad_singleton_sum`, `lowerGrad_pair_sum`).
   * Equivalence with `O2ResidualWeightedNormal.HasConstantExitZeroGrad`
     (`hasConstantExitZeroGrad_iff_lowerGrad_eq_zero`).
2. **Linear leading terms (`betaLinMap`)**:
   * Exact order-0 and order-1 coefficient extraction for `aeval (initSeries x p q)`
     (`coeff_zero_aeval_initSeries`, `coeff_one_aeval_initSeries`).
   * Proves `HasWeightedLead (fun _ ↦ 1) (betaLinMap (lowerGrad R y₀) l) (upperInputSeries ... l)`
     for all four upper cubes `l : Fin 4` (`hasWeightedLead_upperInputSeries_linear`).
   * Linear Jacobian minor invertibility implies injectivity of `aeval (betaLinMap G l)`
     (`aeval_betaLinMap_injective_of_linJac_ne_zero`).
3. **Algebraic formal pivot divisibility (§31.2 / §39.1)**:
   * Relates the cleared rational Jacobian determinant `ratJacobianDet (upNum R l) (lowDen R)
     (Fin.succ ∘ e)` at `lowerLevel11` directly to `((a₀ ^ 4) ^ 2) ^ 7 * (linJacMatrix G l e).det`
     (`ratJacobianDet_eval_lowerLevel11`).
   * Combines `O2ResidualJacobianRational.ringHom_flat_ratLocMapHom`,
     `O2ResidualWeightedCube.cross_identity_away_all`, `O2ResidualFlat.dvd_of_cross_of_flat_hom`,
     and `O2ResidualPivot.dvd_of_dvd_const7Free_mul` to derive formal power-series divisibility
     (`pivot_series_dvd_of_linJac_ne_zero`) and leading homogeneous pivot divisibility with the
     two level-translation PDEs `pderiv 0 D_lead = 0` and
     `pderiv 1 D_lead + pderiv 2 D_lead + pderiv 3 D_lead = 0` (`exists_leadingPivot_data`).
4. **Order-reversal transport (`Symmetry.gen 2`)**:
   * Transports `PolyMA`, `HasLowerPivotNonzero`, `HasDoublySingularUpperPivot`, constant exit,
     and `lowerGrad` (`![G 2, G 1, G 0, G 5, G 4, G 3]`) under `rename (Symmetry.gen 2) R`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ResidualWeightedBetaLead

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
open IntegrableSystems.CubeType.O2ConjSInfra
open IntegrableSystems.CubeType.ReversalTransport

noncomputable section

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-! ## 1. Lower level gradient, zero-sum identities, and `HasConstantExitZeroGrad` -/

section LowerGrad

variable {K : Type*} [Field K]

/-- Generic 8-coordinate lower level point `(genX, genP, genP, genP, genQ, genQ, genQ, 0)` in
`RatFn (Fin 3) K`. -/
def genLower8 : Fin 8 → RatFn (Fin 3) K :=
  Fin.snoc (lowerLevel7 (genX (K := K)) genP genQ) 0

/-- Lower level pivot `a₀ = pivot7Free R (genX, genP, genP, genP, genQ, genQ, genQ)` in
`RatFn (Fin 3) K`. -/
def genLowerPivot (R : MvPolynomial (Fin 8) K) : RatFn (Fin 3) K :=
  MvPolynomial.eval (lowerLevel7 (genX (K := K)) genP genQ)
    (MvPolynomial.map (algebraMap K (RatFn (Fin 3) K)) (pivot7Free R))

/-- The six-component constant-exit lower gradient `G = (a, b, c; u, w, v)` in `RatFn (Fin 3) K`,
where `G i = - ∂_{i+1}(evalAtExit R y₀)|_Λ / a₀`. -/
def lowerGrad (R : MvPolynomial (Fin 8) K) (y₀ : K) : Fin 6 → RatFn (Fin 3) K :=
  fun i ↦
    -MvPolynomial.eval (genLower8 (K := K))
        (MvPolynomial.map (algebraMap K (RatFn (Fin 3) K))
          (pderiv i.succ.castSucc (evalAtExit R y₀))) /
      genLowerPivot R

/-- Evaluation at `genLower8` of any `X 7`-free polynomial `Q` vanishes iff `rename levelMap Q = 0`. -/
theorem eval_genLower8_eq_zero_iff {Q : MvPolynomial (Fin 8) K} (h7 : (7 : Fin 8) ∉ Q.vars) :
    MvPolynomial.eval (genLower8 (K := K)) (MvPolynomial.map (algebraMap K (RatFn (Fin 3) K)) Q) = 0 ↔
      rename levelMap Q = 0 := by
  let g3 : Fin 8 → MvPolynomial (Fin 3) K := ![X 0, X 1, X 1, X 1, X 2, X 2, X 2, 0]
  have hev : MvPolynomial.eval (genLower8 (K := K))
        (MvPolynomial.map (algebraMap K (RatFn (Fin 3) K)) Q) =
      genCoeff (aeval g3 Q) := by
    have hhom : (MvPolynomial.eval (genLower8 (K := K))).comp
        (MvPolynomial.map (algebraMap K (RatFn (Fin 3) K))) =
        (algebraMap (MvPolynomial (Fin 3) K) (RatFn (Fin 3) K)).comp (aeval g3).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.map_C, eval_C, aeval_C]
        exact IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 3) K) (RatFn (Fin 3) K) c
      · intro i
        fin_cases i <;> simp [genLower8, lowerLevel7, genX, genP, genQ, g3]
    exact RingHom.congr_fun hhom Q
  have hren : rename levelMap Q = rename (Fin.castSucc : Fin 3 → Fin 4) (aeval g3 Q) := by
    rw [Q.as_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [rename_eq_aeval, aeval_monomial, aeval_monomial, map_mul, MvPolynomial.algebraMap_eq,
      MvPolynomial.algebraMap_eq, rename_C]
    congr 1
    unfold Finsupp.prod
    rw [map_prod]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi7 : i ≠ 7 := by
      intro h
      subst h
      exact h7 (mem_vars_iff_degreeOf_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le
        (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)) (monomial_le_degreeOf 7 hm))))
    rw [map_pow]
    fin_cases i <;> simp_all [g3, levelMap]
  rw [hev, hren]
  have hinj1 : Function.Injective (genCoeff (K := K)) :=
    IsFractionRing.injective (MvPolynomial (Fin 3) K) (RatFn (Fin 3) K)
  have hinj2 : Function.Injective (rename (Fin.castSucc : Fin 3 → Fin 4) :
      MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 4) K) :=
    rename_injective _ (Fin.castSucc_injective 3)
  constructor
  · intro h0
    have hq : aeval g3 Q = 0 := hinj1 (by simpa [genCoeff] using h0)
    rw [hq, map_zero]
  · intro h0
    have hq : aeval g3 Q = 0 := hinj2 (by simpa using h0)
    rw [hq, genCoeff, map_zero]

/-- Partial derivative `pderiv 1` commutes with `rename levelMap` as the sum over slots `1, 2, 3`. -/
theorem pderiv_one_rename_levelMap (P : MvPolynomial (Fin 8) K) :
    pderiv 1 (rename levelMap P) =
      rename levelMap (pderiv 1 P + pderiv 2 P + pderiv 3 P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    ring
  | mul_X p i hp =>
    simp only [map_mul, rename_X, pderiv_mul, hp, pderiv_X]
    fin_cases i <;> simp [levelMap] <;> ring

/-- Partial derivative `pderiv 2` commutes with `rename levelMap` as the sum over slots `4, 5, 6`. -/
theorem pderiv_two_rename_levelMap (P : MvPolynomial (Fin 8) K) :
    pderiv 2 (rename levelMap P) =
      rename levelMap (pderiv 4 P + pderiv 5 P + pderiv 6 P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    ring
  | mul_X p i hp =>
    simp only [map_mul, rename_X, pderiv_mul, hp, pderiv_X]
    fin_cases i <;> simp [levelMap] <;> ring

theorem notMem_vars_pderiv_of_notMem {σ : Type*} [DecidableEq σ] {P : MvPolynomial σ K}
    {v w : σ} (h : v ∉ P.vars) : v ∉ (pderiv w P).vars := by
  intro hm
  have hd := degreeOf_pos_of_mem_vars hm
  have hle : (pderiv w P).degreeOf v ≤ P.degreeOf v := by
    by_cases hvw : v = w
    · subst hvw
      have h0 : pderiv v P = 0 := pderiv_eq_zero_of_notMem_vars h
      rw [h0] at hm
      simp at hm
    · rw [degreeOf_eq_sup, degreeOf_eq_sup]
      refine Finset.sup_le fun m hm' ↦ ?_
      have hne : (pderiv w P).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm'
      rw [coeff_pderiv] at hne
      have hm_supp : m + Finsupp.single w 1 ∈ P.support := by
        rw [MvPolynomial.mem_support_iff]
        intro h0
        rw [h0, zero_mul] at hne
        exact hne rfl
      have hle' := Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s v) hm_supp
      simpa [Finsupp.single_eq_of_ne hvw] using hle'
  rw [degreeOf_eq_zero_of_notMem h] at hle
  omega

/-- Zero-sum singleton layer identity `G 0 + G 1 + G 2 = 0` for constant exit `y₀`. -/
theorem lowerGrad_singleton_sum {R : MvPolynomial (Fin 8) K} {y₀ : K}
    (hCE : rename levelMap (evalAtExit R y₀) = 0) :
    lowerGrad R y₀ 0 + lowerGrad R y₀ 1 + lowerGrad R y₀ 2 = 0 := by
  have hsum : rename levelMap
      (pderiv 1 (evalAtExit R y₀) + pderiv 2 (evalAtExit R y₀) + pderiv 3 (evalAtExit R y₀)) = 0 := by
    rw [← pderiv_one_rename_levelMap, hCE, map_zero]
  have h7 : (7 : Fin 8) ∉ (pderiv 1 (evalAtExit R y₀) + pderiv 2 (evalAtExit R y₀) +
      pderiv 3 (evalAtExit R y₀)).vars := by
    intro hm
    have h7e := notMem_vars_evalAtExit R y₀
    have hsub := Finset.mem_of_subset (vars_add_subset _ _) hm
    rcases Finset.mem_union.mp hsub with h12 | h3
    · rcases Finset.mem_union.mp (Finset.mem_of_subset (vars_add_subset _ _) h12) with h1 | h2
      · exact notMem_vars_pderiv_of_notMem h7e h1
      · exact notMem_vars_pderiv_of_notMem h7e h2
    · exact notMem_vars_pderiv_of_notMem h7e h3
  have hev := (eval_genLower8_eq_zero_iff h7).mpr hsum
  simp only [map_add] at hev
  unfold lowerGrad
  set φ := (MvPolynomial.eval (genLower8 (K := K))).comp
    (MvPolynomial.map (algebraMap K (RatFn (Fin 3) K)))
  change -φ (pderiv 1 (evalAtExit R y₀)) / genLowerPivot R +
      -φ (pderiv 2 (evalAtExit R y₀)) / genLowerPivot R +
      -φ (pderiv 3 (evalAtExit R y₀)) / genLowerPivot R = 0
  rw [← add_div, ← add_div]
  have hnum : -φ (pderiv 1 (evalAtExit R y₀)) + -φ (pderiv 2 (evalAtExit R y₀)) +
      -φ (pderiv 3 (evalAtExit R y₀)) = 0 := by
    change -(MvPolynomial.eval genLower8 _) + -(MvPolynomial.eval genLower8 _) +
      -(MvPolynomial.eval genLower8 _) = 0
    linear_combination -hev
  rw [hnum, zero_div]

/-- Zero-sum pair layer identity `G 3 + G 4 + G 5 = 0` for constant exit `y₀`. -/
theorem lowerGrad_pair_sum {R : MvPolynomial (Fin 8) K} {y₀ : K}
    (hCE : rename levelMap (evalAtExit R y₀) = 0) :
    lowerGrad R y₀ 3 + lowerGrad R y₀ 4 + lowerGrad R y₀ 5 = 0 := by
  have hsum : rename levelMap
      (pderiv 4 (evalAtExit R y₀) + pderiv 5 (evalAtExit R y₀) + pderiv 6 (evalAtExit R y₀)) = 0 := by
    rw [← pderiv_two_rename_levelMap, hCE, map_zero]
  have h7 : (7 : Fin 8) ∉ (pderiv 4 (evalAtExit R y₀) + pderiv 5 (evalAtExit R y₀) +
      pderiv 6 (evalAtExit R y₀)).vars := by
    intro hm
    have h7e := notMem_vars_evalAtExit R y₀
    have hsub := Finset.mem_of_subset (vars_add_subset _ _) hm
    rcases Finset.mem_union.mp hsub with h45 | h6
    · rcases Finset.mem_union.mp (Finset.mem_of_subset (vars_add_subset _ _) h45) with h4 | h5
      · exact notMem_vars_pderiv_of_notMem h7e h4
      · exact notMem_vars_pderiv_of_notMem h7e h5
    · exact notMem_vars_pderiv_of_notMem h7e h6
  have hev := (eval_genLower8_eq_zero_iff h7).mpr hsum
  simp only [map_add] at hev
  unfold lowerGrad
  set φ := (MvPolynomial.eval (genLower8 (K := K))).comp
    (MvPolynomial.map (algebraMap K (RatFn (Fin 3) K)))
  change -φ (pderiv 4 (evalAtExit R y₀)) / genLowerPivot R +
      -φ (pderiv 5 (evalAtExit R y₀)) / genLowerPivot R +
      -φ (pderiv 6 (evalAtExit R y₀)) / genLowerPivot R = 0
  rw [← add_div, ← add_div]
  have hnum : -φ (pderiv 4 (evalAtExit R y₀)) + -φ (pderiv 5 (evalAtExit R y₀)) +
      -φ (pderiv 6 (evalAtExit R y₀)) = 0 := by
    change -(MvPolynomial.eval genLower8 _) + -(MvPolynomial.eval genLower8 _) +
      -(MvPolynomial.eval genLower8 _) = 0
    linear_combination -hev
  rw [hnum, zero_div]

/-- Equivalence between `HasConstantExitZeroGrad R y₀` and vanishing of `lowerGrad R y₀`. -/
theorem hasConstantExitZeroGrad_iff_lowerGrad_eq_zero {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {y₀ : K} (hLP : HasLowerPivotNonzero R) :
    HasConstantExitZeroGrad R y₀ ↔
      rename levelMap (evalAtExit R y₀) = 0 ∧ lowerGrad R y₀ = 0 := by
  have ha₀ : genLowerPivot R ≠ 0 := eval_lowerLevel7_pivot7Free_ne_zero hR hLP
  constructor
  · rintro ⟨hCE, hgrad⟩
    refine ⟨hCE, funext fun i ↦ ?_⟩
    have hi0 : i.succ.castSucc ≠ (0 : Fin 8) := by fin_cases i <;> decide
    have hi7 : i.succ.castSucc ≠ (7 : Fin 8) := by fin_cases i <;> decide
    have h0 := hgrad i.succ.castSucc hi0 hi7
    have h7 : (7 : Fin 8) ∉ (pderiv i.succ.castSucc (evalAtExit R y₀)).vars :=
      notMem_vars_pderiv_of_notMem (notMem_vars_evalAtExit R y₀)
    have hev := (eval_genLower8_eq_zero_iff h7).mpr h0
    unfold lowerGrad
    rw [hev, neg_zero, zero_div]
    rfl
  · rintro ⟨hCE, hG0⟩
    refine ⟨hCE, fun k hk0 hk7 ↦ ?_⟩
    have hk_eq : ∃ i : Fin 6, i.succ.castSucc = k := by
      fin_cases k
      · exact absurd rfl hk0
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
      · exact absurd rfl hk7
    obtain ⟨i, rfl⟩ := hk_eq
    have hi : lowerGrad R y₀ i = 0 := congrFun hG0 i
    unfold lowerGrad at hi
    rw [div_eq_zero_iff] at hi
    have hnum : MvPolynomial.eval genLower8
        (MvPolynomial.map (algebraMap K (RatFn (Fin 3) K))
          (pderiv i.succ.castSucc (evalAtExit R y₀))) = 0 := by
      rcases hi with hneg | hpiv
      · exact neg_eq_zero.mp hneg
      · exact absurd hpiv ha₀
    exact (eval_genLower8_eq_zero_iff
      (notMem_vars_pderiv_of_notMem (notMem_vars_evalAtExit R y₀))).mp hnum

end LowerGrad

/-! ## 2. Linear leading upper maps `betaLinMap`, `HasWeightedLead`, and Jacobian dominance -/

section LinearLead

variable {K L : Type*} [Field K] [Field L]

/-- Linear lower-solve form `P_ℓ = Σ_i G_i X_{lowerFace6 ℓ i}` in `SrcPoly L`. -/
def betaLinForm (G : Fin 6 → L) (ℓ : Fin 4) : SrcPoly L :=
  ∑ i : Fin 6, C (G i) * X (lowerFace6 ℓ i)

/-- The four linear leading upper input maps `U_l^(1) : Fin 7 → SrcPoly L` for a lower gradient
`G : Fin 6 → L`. -/
def betaLinMap (G : Fin 6 → L) : Fin 4 → Fin 7 → SrcPoly L :=
  let P := betaLinForm G 0
  let Q := betaLinForm G 1
  let R := betaLinForm G 2
  let S := betaLinForm G 3
  ![![X 0, X 4, X 5, X 6, P, Q, R],
    ![X 1, X 4, X 7, X 8, P, Q, S],
    ![X 2, X 5, X 7, X 9, P, R, S],
    ![X 3, X 6, X 8, X 9, Q, R, S]]

/-- Every coordinate of `betaLinMap G l` is homogeneous of degree `1`. -/
theorem isHomogeneous_betaLinMap (G : Fin 6 → L) (l : Fin 4) (i : Fin 7) :
    (betaLinMap G l i).IsHomogeneous 1 := by
  have hform : ∀ ℓ : Fin 4, (betaLinForm G ℓ).IsHomogeneous 1 := fun ℓ ↦
    IsHomogeneous.sum _ _ _ fun j _ ↦ by
      simpa using (isHomogeneous_C (Fin 10) (G j)).mul (isHomogeneous_X L (lowerFace6 ℓ j))
  fin_cases l <;> fin_cases i <;> dsimp [betaLinMap] <;>
    first | exact isHomogeneous_X L _ | exact hform _

/-- The `7 × 7` linear Jacobian minor of `betaLinMap G l` with respect to columns `e : Fin 7 → Fin 10`. -/
def linJacMatrix (G : Fin 6 → L) (l : Fin 4) (e : Fin 7 → Fin 10) : Matrix (Fin 7) (Fin 7) L :=
  Matrix.of fun i j ↦ MvPolynomial.eval 0 (pderiv (e j) (betaLinMap G l i))

private theorem weight_one_eq_degree {n : ℕ} (d : Fin n →₀ ℕ) :
    Finsupp.weight (1 : Fin n → ℕ) d = d.degree := by
  simp [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum]

/-- Every homogeneous linear polynomial equals the sum of its `eval 0 (pderiv v ·) * X v`. -/
theorem eq_sum_eval_pderiv_mul_X {n : ℕ} {p : MvPolynomial (Fin n) L} (hp : p.IsHomogeneous 1) :
    p = ∑ v : Fin n, C (MvPolynomial.eval 0 (pderiv v p)) * X v := by
  ext d
  rw [MvPolynomial.coeff_sum]
  by_cases hd : d.degree = 1
  · have hsingle : ∃ w : Fin n, d = Finsupp.single w 1 := by
      have hsupp : d.support.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have : d.degree = 0 := by rw [Finsupp.degree_apply, hemp, Finset.sum_empty]
        omega
      obtain ⟨w, hw⟩ := hsupp
      have hdw : d w ≥ 1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hw)
      have hsum : ∑ u ∈ d.support, d u = 1 := by rwa [← Finsupp.degree_apply]
      have hdw1 : d w = 1 := by
        have hle := Finset.single_le_sum (fun u _ ↦ Nat.zero_le (d u)) hw
        omega
      refine ⟨w, ?_⟩
      ext u
      by_cases huw : u = w
      · subst huw; simp [hdw1]
      · rw [Finsupp.single_eq_of_ne huw]
        by_contra hne
        have hu : u ∈ d.support := Finsupp.mem_support_iff.mpr hne
        have hdu : d u ≥ 1 := Nat.pos_of_ne_zero hne
        have hle := Finset.add_le_sum (f := fun x ↦ d x) (fun _ _ ↦ Nat.zero_le _) hw hu (Ne.symm huw)
        omega
    obtain ⟨w, rfl⟩ := hsingle
    rw [Finset.sum_eq_single w]
    · rw [coeff_C_mul, MvPolynomial.coeff_X, ite_eq_left rfl, mul_one, eval_zero,
        MvPolynomial.constantCoeff_eq, coeff_pderiv]
      simp
    · intro v _ hvw
      rw [coeff_C_mul, MvPolynomial.coeff_X,
        ite_eq_right (fun h ↦ hvw (Finsupp.single_left_injective one_ne_zero h)), mul_zero]
    · intro hw; exact absurd (Finset.mem_univ w) hw
  · have hp0 : p.coeff d = 0 := by
      by_contra hne
      have h1 := hp hne
      rw [weight_one_eq_degree] at h1
      exact hd h1
    rw [hp0]
    symm
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [coeff_C_mul, MvPolynomial.coeff_X,
      ite_eq_right (fun h ↦ hd (by rw [← h, Finsupp.degree_single])), mul_zero]

/-- If a `7 × 7` linear Jacobian minor `linJacMatrix G l e` is invertible (`det ≠ 0`) for an
injection `e : Fin 7 → Fin 10`, then `aeval (betaLinMap G l) : MvPolynomial (Fin 7) L →ₐ[L] SrcPoly L`
is injective (dominant). -/
theorem aeval_betaLinMap_injective_of_linJac_ne_zero (G : Fin 6 → L) (l : Fin 4)
    (e : Fin 7 → Fin 10) (he : Function.Injective e)
    (hdet : (linJacMatrix G l e).det ≠ 0) :
    Function.Injective (aeval (betaLinMap G l) : MvPolynomial (Fin 7) L →ₐ[L] SrcPoly L) := by
  classical
  let M := linJacMatrix G l e
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  let Minv : Matrix (Fin 7) (Fin 7) L := M⁻¹
  have hmul : M * Minv = 1 := Matrix.mul_nonsing_inv M hunit
  let g : Fin 10 → MvPolynomial (Fin 7) L := fun v ↦
    if h : ∃ j : Fin 7, e j = v then
      ∑ k : Fin 7, C (Minv h.choose k) * X k
    else 0
  have hg_e : ∀ j : Fin 7, g (e j) = ∑ k : Fin 7, C (Minv j k) * X k := fun j ↦ by
    have hex : ∃ j' : Fin 7, e j' = e j := ⟨j, rfl⟩
    simp only [g, hex, ↓reduceDIte]
    have hch : hex.choose = j := he hex.choose_spec
    rw [hch]
  have hcomp : (aeval g).comp (aeval (betaLinMap G l)) = AlgHom.id L (MvPolynomial (Fin 7) L) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X]
    conv_lhs => rw [eq_sum_eval_pderiv_mul_X (isHomogeneous_betaLinMap G l i)]
    rw [map_sum]
    have hsplit : ∑ v : Fin 10, aeval g (C (MvPolynomial.eval 0 (pderiv v (betaLinMap G l i))) * X v) =
        ∑ j : Fin 7, C (M i j) * g (e j) := by
      have h1 : ∀ v : Fin 10,
          aeval g (C (MvPolynomial.eval 0 (pderiv v (betaLinMap G l i))) * X v) =
            C (MvPolynomial.eval 0 (pderiv v (betaLinMap G l i))) * g v := fun v ↦ by
        simp [map_mul, MvPolynomial.algebraMap_eq]
      simp_rw [h1]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.image e Finset.univ))]
      · rw [Finset.sum_image (fun a _ b _ hab ↦ he hab)]
        rfl
      · intro v _ hv
        have hnot : ¬ ∃ j : Fin 7, e j = v := by
          rintro ⟨j, rfl⟩
          exact hv (Finset.mem_image_of_mem e (Finset.mem_univ j))
        simp [g, hnot, ↓reduceDIte]
    rw [hsplit]
    simp_rw [hg_e, Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← map_sum]
    have hentry : ∀ k : Fin 7, ∑ j : Fin 7, M i j * Minv j k = (1 : Matrix (Fin 7) (Fin 7) L) i k :=
      fun k ↦ by
        change (M * Minv) i k = (1 : Matrix (Fin 7) (Fin 7) L) i k
        rw [hmul]
    simp_rw [hentry]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [Ne.symm hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  exact Function.LeftInverse.injective (g := aeval g) fun P ↦ by
    simpa [AlgHom.comp_apply] using AlgHom.congr_fun hcomp P

/-- Order-0 coefficient of `aeval (initSeries x p q) f`. -/
theorem coeff_zero_aeval_initSeries [Algebra K L] (x p q : L) (f : MvPolynomial (Fin 11) K) :
    PowerSeries.coeff 0 (aeval (initSeries x p q) f) =
      C (MvPolynomial.eval (lowerLevel11 x p q) (MvPolynomial.map (algebraMap K L) f)) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C, MvPolynomial.map_C, eval_C]
    rw [IsScalarTower.algebraMap_apply K L (PowerSeries (SrcPoly L)),
      IsScalarTower.algebraMap_apply L (SrcPoly L) (PowerSeries (SrcPoly L)),
      MvPolynomial.algebraMap_eq]
    exact PowerSeries.coeff_zero_C _
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f j hf =>
    rw [map_mul, aeval_X, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, hf,
      map_mul, map_mul, MvPolynomial.map_X, eval_X, map_mul]
    congr 1
    fin_cases j <;> simp [initSeries, lowerLevel11]

/-- Order-1 coefficient of `aeval (initSeries x p q) f`. -/
theorem coeff_one_aeval_initSeries [Algebra K L] (x p q : L) (f : MvPolynomial (Fin 11) K) :
    PowerSeries.coeff 1 (aeval (initSeries x p q) f) =
      ∑ v : Fin 10,
        C (MvPolynomial.eval (lowerLevel11 x p q)
          (MvPolynomial.map (algebraMap K L) (pderiv v.succ f))) * X v := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, IsScalarTower.algebraMap_apply K L (PowerSeries (SrcPoly L)),
      IsScalarTower.algebraMap_apply L (SrcPoly L) (PowerSeries (SrcPoly L)),
      MvPolynomial.algebraMap_eq]
    change PowerSeries.coeff 1 (PowerSeries.C (C (algebraMap K L c) : SrcPoly L)) = _
    rw [PowerSeries.coeff_C, ite_eq_right one_ne_zero]
    symm
    refine Finset.sum_eq_zero fun v _ ↦ by simp
  | add f g hf hg =>
    simp only [map_add, hf, hg, add_mul, Finset.sum_add_distrib]
  | mul_X f j hf =>
    rw [map_mul, aeval_X, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton, coeff_zero_aeval_initSeries, hf]
    have hj0 : PowerSeries.coeff 0 (initSeries x p q j) = C (lowerLevel11 x p q j) := by
      fin_cases j <;> simp [initSeries, lowerLevel11]
    have hj1 : PowerSeries.coeff 1 (initSeries x p q j) =
        ∑ v : Fin 10, if j = v.succ then (X v : SrcPoly L) else 0 := by
      have hsucc : ∀ (a : L) (u : Fin 10),
          PowerSeries.coeff 1 (PowerSeries.C (C a) + PowerSeries.X * PowerSeries.C (X u : SrcPoly L)) =
            X u := fun a u ↦ by
        simp
      have hsum_u : ∀ u : Fin 10,
          (X u : SrcPoly L) = ∑ v : Fin 10, if u.succ = v.succ then (X v : SrcPoly L) else 0 :=
        fun u ↦ by
          rw [Finset.sum_eq_single u]
          · simp
          · intro v _ hv
            exact ite_eq_right (fun h ↦ hv (Fin.succ_injective _ h.symm))
          · intro hu; exact absurd (Finset.mem_univ u) hu
      cases j using Fin.cases with
      | zero =>
        change PowerSeries.coeff 1 (PowerSeries.C (C x : SrcPoly L)) = _
        rw [PowerSeries.coeff_C, ite_eq_right one_ne_zero]
        symm
        refine Finset.sum_eq_zero fun v _ ↦ ite_eq_right (Fin.succ_ne_zero v).symm
      | succ u =>
        rw [← hsum_u u]
        fin_cases u <;> exact hsucc _ _
    rw [hj0, hj1]
    have hpd_rhs : ∀ v : Fin 10,
        C (MvPolynomial.eval (lowerLevel11 x p q)
          (MvPolynomial.map (algebraMap K L) (pderiv v.succ (f * X j)))) * X v =
        C (MvPolynomial.eval (lowerLevel11 x p q)
          (MvPolynomial.map (algebraMap K L) (pderiv v.succ f))) * X v * C (lowerLevel11 x p q j) +
        C (MvPolynomial.eval (lowerLevel11 x p q)
          (MvPolynomial.map (algebraMap K L) f)) * (if j = v.succ then X v else 0) := fun v ↦ by
      simp only [pderiv_mul, pderiv_X, map_add, map_mul, MvPolynomial.map_X, eval_X, add_mul]
      congr 1
      · ring
      · by_cases h : j = v.succ
        · subst h; simp
        · simp [h]
    simp_rw [hpd_rhs]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, add_comm]

/-- Evaluating `eval 0 (pderiv v ·)` on `coeff 1 (aeval (initSeries x p q) f)` recovers
`eval (lowerLevel11 x p q) (map _ (pderiv v.succ f))`. -/
theorem eval_zero_pderiv_coeff_one_initSeries [Algebra K L] (x p q : L)
    (f : MvPolynomial (Fin 11) K) (v : Fin 10) :
    MvPolynomial.eval 0 (pderiv v (PowerSeries.coeff 1 (aeval (initSeries x p q) f))) =
      MvPolynomial.eval (lowerLevel11 x p q)
        (MvPolynomial.map (algebraMap K L) (pderiv v.succ f)) := by
  rw [coeff_one_aeval_initSeries, map_sum, map_sum]
  rw [Finset.sum_eq_single v]
  · simp
  · intro u _ huv
    rw [pderiv_C_mul, pderiv_X, Pi.single_eq_of_ne huv, mul_zero, map_zero]
  · intro hv; exact absurd (Finset.mem_univ v) hv

/-- `lowerB ℓ + C y₀ * lowerA ℓ` equals `rename (lowerFaceMap ℓ) (dropLast 7 (evalAtExit R y₀))`. -/
theorem lowerB_add_y0_mul_lowerA_eq [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (y₀ : K) (ℓ : Fin 4) :
    lowerB (evalP R) ℓ + C y₀ * lowerA (evalP R) ℓ =
      rename (lowerFaceMap ℓ) (dropLast 7 (evalAtExit R y₀)) := by
  rw [lowerB_eq_rename hR ℓ, lowerA_eq_rename hR ℓ, evalAtExit_eq_linear hR y₀]
  have hdrop_ren : ∀ P : MvPolynomial (Fin 7) K, dropLast 7 (rename Fin.castSucc P) = P := fun P ↦ by
    unfold dropLast
    rw [aeval_rename]
    have hcomp : (Fin.snoc (X : Fin 7 → MvPolynomial (Fin 7) K) 0) ∘ Fin.castSucc = X := by
      funext i; exact Fin.snoc_castSucc _ _ _
    rw [hcomp, aeval_X_left]; rfl
  have hdrop : dropLast 7 (C y₀ * rename Fin.castSucc (pivot7Free R) +
      rename Fin.castSucc (const7Free R)) = C y₀ * pivot7Free R + const7Free R := by
    rw [map_add, map_mul, hdrop_ren, hdrop_ren]
    simp [dropLast, MvPolynomial.algebraMap_eq]
  rw [hdrop, map_add, map_mul, rename_C]
  ring

private theorem lowerFaceMap_succ (ℓ : Fin 4) (i : Fin 6) :
    lowerFaceMap ℓ i.succ = (lowerFace6 ℓ i).succ := by
  fin_cases ℓ <;> fin_cases i <;> rfl

private theorem pderiv_dropLast_eq (k : Fin 7) (Q : MvPolynomial (Fin 8) K) :
    pderiv k (dropLast 7 Q) = dropLast 7 (pderiv k.castSucc Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [dropLast]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, hp]
    congr 2
    rw [dropLast, aeval_X, pderiv_X]
    cases j using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, map_zero, Pi.single_eq_of_ne (Fin.castSucc_ne_last k).symm, map_zero]
    | cast u =>
      rw [Fin.snoc_castSucc, pderiv_X]
      by_cases h : u = k
      · subst h; rw [Pi.single_eq_same, Pi.single_eq_same, map_one]
      · have h' : u.castSucc ≠ k.castSucc := fun eq ↦ h (Fin.castSucc_injective _ eq)
        rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h', map_zero]

/-- **Linear `HasWeightedLead` for actual formal upper inputs**: under constant exit `y₀` and
nonzero lower pivot `hLP`, all four `upperInputSeries` have weight-1 leading terms
`betaLinMap (lowerGrad R y₀) l`. -/
theorem hasWeightedLead_upperInputSeries_linear [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) {y₀ : K} (hLP : HasLowerPivotNonzero R)
    (hCE : rename levelMap (evalAtExit R y₀) = 0) (l : Fin 4) :
    HasWeightedLead (fun _ : Fin 7 ↦ 1) (betaLinMap (lowerGrad R y₀) l)
      (upperInputSeries hR (eval_lowerLevel7_pivot7Free_ne_zero hR hLP)
        (algebraMap K (RatFn (Fin 3) K) y₀) l) := by
  set L := RatFn (Fin 3) K
  set ha₀ := eval_lowerLevel7_pivot7Free_ne_zero hR hLP
  set a₀ : L := genLowerPivot R
  set y₀L : L := algebraMap K L y₀
  have hCa0 : (C a₀ : SrcPoly L) ≠ 0 := fun h0 ↦ ha₀ (C_eq_zero.mp h0)
  have hy_lead : ∀ ℓ : Fin 4,
      PowerSeries.coeff 0 (lowSolveSeries hR ha₀ ℓ - PowerSeries.C (C y₀L)) = 0 ∧
      PowerSeries.coeff 1 (lowSolveSeries hR ha₀ ℓ - PowerSeries.C (C y₀L)) =
        betaLinForm (lowerGrad R y₀) ℓ := fun ℓ ↦ by
    set A := lowASeries R (genX (K := K)) genP genQ ℓ
    set Y := lowSolveSeries hR ha₀ ℓ - PowerSeries.C (C y₀L)
    set Δ := lowBSeries R (genX (K := K)) genP genQ ℓ + PowerSeries.C (C y₀L) * A
    have hAY : A * Y = -Δ := by
      have hsol := lowASeries_mul_lowSolveSeries hR ha₀ ℓ
      linear_combination hsol
    have hA0 : PowerSeries.coeff 0 A = C a₀ := by
      simpa [A, a₀, genLowerPivot] using constantCoeff_lowASeries hR (genX (K := K)) genP genQ ℓ
    have hΔ_eq : Δ = aeval (initSeries (genX (K := K)) genP genQ)
        (rename (lowerFaceMap ℓ) (dropLast 7 (evalAtExit R y₀))) := by
      rw [← lowerB_add_y0_mul_lowerA_eq hR y₀ ℓ, map_add, map_mul, aeval_C]
      change lowBSeries R _ _ _ ℓ + PowerSeries.C (C y₀L) * A =
        lowBSeries R _ _ _ ℓ + algebraMap K (PowerSeries (SrcPoly L)) y₀ * A
      congr 2
      rw [IsScalarTower.algebraMap_apply K L (PowerSeries (SrcPoly L)),
        IsScalarTower.algebraMap_apply L (SrcPoly L) (PowerSeries (SrcPoly L)),
        MvPolynomial.algebraMap_eq]
      rfl
    have hdrop_eval : ∀ Q : MvPolynomial (Fin 8) K, (7 : Fin 8) ∉ Q.vars →
        MvPolynomial.eval (lowerLevel11 (genX (K := K)) genP genQ)
          (MvPolynomial.map (algebraMap K L) (rename (lowerFaceMap ℓ) (dropLast 7 Q))) =
        MvPolynomial.eval (genLower8 (K := K)) (MvPolynomial.map (algebraMap K L) Q) := fun Q _ ↦ by
      rw [map_rename, eval_rename, dropLast]
      have hhom : (MvPolynomial.eval (lowerLevel11 (genX (K := K)) genP genQ ∘ lowerFaceMap ℓ)).comp
          ((MvPolynomial.map (algebraMap K L)).comp (aeval (Fin.snoc X 0)).toRingHom) =
          (MvPolynomial.eval (genLower8 (K := K))).comp (MvPolynomial.map (algebraMap K L)) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro j
          fin_cases ℓ <;> fin_cases j <;>
            (simp [lowerLevel11, lowerFaceMap, genLower8, lowerLevel7, Fin.snoc]; try rfl)
      exact RingHom.congr_fun hhom Q
    have hΔ0 : PowerSeries.coeff 0 Δ = 0 := by
      rw [hΔ_eq, coeff_zero_aeval_initSeries, hdrop_eval _ (notMem_vars_evalAtExit R y₀),
        (eval_genLower8_eq_zero_iff (notMem_vars_evalAtExit R y₀)).mpr hCE, map_zero]
    have hY0 : PowerSeries.coeff 0 Y = 0 := by
      have hc0 := congrArg (PowerSeries.coeff 0) hAY
      rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
        hA0, map_neg, hΔ0, neg_zero] at hc0
      exact (mul_eq_zero.mp hc0).resolve_left hCa0
    have hpd_ren : ∀ (v : Fin 10) (P : MvPolynomial (Fin 7) K),
        pderiv v.succ (rename (lowerFaceMap ℓ) P) =
          ∑ i : Fin 6, if lowerFace6 ℓ i = v then
            rename (lowerFaceMap ℓ) (pderiv i.succ P) else 0 := fun v P ↦ by
      induction P using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq =>
        simp only [map_add, hp, hq, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
      | mul_X p j hp =>
        simp only [map_mul, rename_X, pderiv_mul, hp, pderiv_X]
        rw [Finset.sum_mul]
        have hsum_r : rename (lowerFaceMap ℓ) p *
            (Pi.single (M := fun _ ↦ MvPolynomial (Fin 11) K) v.succ 1 (lowerFaceMap ℓ j)) =
            ∑ i : Fin 6, if lowerFace6 ℓ i = v then
              rename (lowerFaceMap ℓ) p *
                rename (lowerFaceMap ℓ) (Pi.single (M := fun _ ↦ MvPolynomial (Fin 7) K) i.succ 1 j)
              else 0 := by
          cases j using Fin.cases with
          | zero =>
            have h0 : lowerFaceMap ℓ 0 = 0 := by fin_cases ℓ <;> rfl
            rw [h0, Pi.single_eq_of_ne (Fin.succ_ne_zero v).symm, mul_zero]
            symm
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            split_ifs
            · rw [Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm, map_zero, mul_zero]
            · rfl
          | succ k =>
            rw [lowerFaceMap_succ, Finset.sum_eq_single k]
            · rw [Pi.single_eq_same, map_one, mul_one]
              by_cases hv : lowerFace6 ℓ k = v
              · rw [ite_eq_left hv, hv, Pi.single_eq_same, mul_one]
              · rw [ite_eq_right hv, Pi.single_eq_of_ne (fun h ↦ hv (Fin.succ_injective _ h)),
                  mul_zero]
            · intro i _ hik
              split_ifs
              · rw [Pi.single_eq_of_ne (fun h ↦ hik (Fin.succ_injective _ h.symm)),
                  map_zero, mul_zero]
              · rfl
            · intro hk; exact absurd (Finset.mem_univ k) hk
        rw [hsum_r, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> simp [map_add, map_mul]
    have hΔ1 : PowerSeries.coeff 1 Δ = C (-a₀) * betaLinForm (lowerGrad R y₀) ℓ := by
      rw [hΔ_eq, coeff_one_aeval_initSeries]
      simp_rw [hpd_ren, map_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      unfold betaLinForm
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single (lowerFace6 ℓ i)]
      · rw [ite_eq_left rfl, pderiv_dropLast_eq,
          hdrop_eval _ (notMem_vars_pderiv_of_notMem (notMem_vars_evalAtExit R y₀)),
          ← mul_assoc, ← map_mul]
        congr 2
        unfold lowerGrad
        have hpiv : a₀ ≠ 0 := ha₀
        change MvPolynomial.eval genLower8 (MvPolynomial.map (algebraMap K (RatFn (Fin 3) K)) _) =
          -a₀ * (-MvPolynomial.eval genLower8 (MvPolynomial.map (algebraMap K (RatFn (Fin 3) K)) _) / a₀)
        field_simp [hpiv]
      · intro v _ hv
        rw [ite_eq_right (Ne.symm hv), map_zero, map_zero, map_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hY1 : PowerSeries.coeff 1 Y = betaLinForm (lowerGrad R y₀) ℓ := by
      have hc1 := congrArg (PowerSeries.coeff 1) hAY
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
        Finset.sum_singleton] at hc1
      simp only [hA0, hY0, mul_zero, add_zero, map_neg, hΔ1] at hc1
      have hc1' : C a₀ * PowerSeries.coeff 1 Y = C a₀ * betaLinForm (lowerGrad R y₀) ℓ := by
        linear_combination hc1
      exact mul_left_cancel₀ hCa0 hc1'
    exact ⟨hY0, hY1⟩
  have hlin : ∀ (v : Fin 10),
      (∀ k < 1, PowerSeries.coeff k (PowerSeries.X * PowerSeries.C (X v : SrcPoly L)) = 0) ∧
        PowerSeries.coeff 1 (PowerSeries.X * PowerSeries.C (X v : SrcPoly L)) = X v := fun v ↦ by
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · interval_cases k; simp
    · simp
  have hsol : ∀ ℓ : Fin 4,
      (∀ k < 1, PowerSeries.coeff k (lowSolveSeries hR ha₀ ℓ - PowerSeries.C (C y₀L)) = 0) ∧
        PowerSeries.coeff 1 (lowSolveSeries hR ha₀ ℓ - PowerSeries.C (C y₀L)) =
          betaLinForm (lowerGrad R y₀) ℓ := fun ℓ ↦
    ⟨fun k hk ↦ by interval_cases k; exact (hy_lead ℓ).1, (hy_lead ℓ).2⟩
  intro i
  fin_cases l <;> fin_cases i <;> dsimp [upperInputSeries, betaLinMap]
  all_goals first | exact hlin _ | exact hsol _

end LinearLead

/-! ## 3. Formal pivot divisibility (§31.2 / §39.1) and leading-pivot PDEs -/

section PivotDivisibility

variable {K : Type*} [Field K]

/-- Exact numerator-denominator power-series identity:
`aeval (initSeries) (upNum R l i) = (upperInputSeries l i + C (C (upperLevel7 i))) * aeval (initSeries) (lowDen R)`. -/
theorem aeval_initSeries_upNum_eq [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {L : Type*} [Field L] [Algebra K L] {x p q : L}
    (ha₀ : MvPolynomial.eval (lowerLevel7 x p q)
      (MvPolynomial.map (algebraMap K L) (pivot7Free R)) ≠ 0)
    (y₀ : L) (l : Fin 4) (i : Fin 7) :
    aeval (initSeries x p q) (upNum R l i) =
      (upperInputSeries hR ha₀ y₀ l i + PowerSeries.C (C (upperLevel7 p q y₀ i))) *
        aeval (initSeries x p q) (lowDen R) := by
  have hA0 := lowASeries_mul_lowSolveSeries hR ha₀ 0
  have hA1 := lowASeries_mul_lowSolveSeries hR ha₀ 1
  have hA2 := lowASeries_mul_lowSolveSeries hR ha₀ 2
  have hA3 := lowASeries_mul_lowSolveSeries hR ha₀ 3
  simp only [lowASeries, lowBSeries] at hA0 hA1 hA2 hA3
  have hq : aeval (initSeries x p q) (lowDen R) =
      aeval (initSeries x p q) (lowerA (evalP R) 0) *
      aeval (initSeries x p q) (lowerA (evalP R) 1) *
      aeval (initSeries x p q) (lowerA (evalP R) 2) *
      aeval (initSeries x p q) (lowerA (evalP R) 3) := by
    simp only [lowDen, map_mul]
  have hX : ∀ (j : Fin 10) (c : L),
      initSeries x p q j.succ = PowerSeries.C (C c) + PowerSeries.X * PowerSeries.C (X j) →
      aeval (initSeries x p q) (lowDen R * X j.succ) =
        (PowerSeries.X * PowerSeries.C (X j) + PowerSeries.C (C c)) *
          aeval (initSeries x p q) (lowDen R) := fun j c hj ↦ by
    rw [map_mul, aeval_X, hj]; ring
  have hS0 : aeval (initSeries x p q)
      (-lowerB (evalP R) 0 * (lowerA (evalP R) 1 * lowerA (evalP R) 2 * lowerA (evalP R) 3)) =
      (lowSolveSeries hR ha₀ 0 - PowerSeries.C (C y₀) + PowerSeries.C (C y₀)) *
        aeval (initSeries x p q) (lowDen R) := by
    rw [hq, map_mul, map_neg, ← hA0]; simp only [map_mul]; ring
  have hS1 : aeval (initSeries x p q)
      (-lowerB (evalP R) 1 * (lowerA (evalP R) 0 * lowerA (evalP R) 2 * lowerA (evalP R) 3)) =
      (lowSolveSeries hR ha₀ 1 - PowerSeries.C (C y₀) + PowerSeries.C (C y₀)) *
        aeval (initSeries x p q) (lowDen R) := by
    rw [hq, map_mul, map_neg, ← hA1]; simp only [map_mul]; ring
  have hS2 : aeval (initSeries x p q)
      (-lowerB (evalP R) 2 * (lowerA (evalP R) 0 * lowerA (evalP R) 1 * lowerA (evalP R) 3)) =
      (lowSolveSeries hR ha₀ 2 - PowerSeries.C (C y₀) + PowerSeries.C (C y₀)) *
        aeval (initSeries x p q) (lowDen R) := by
    rw [hq, map_mul, map_neg, ← hA2]; simp only [map_mul]; ring
  have hS3 : aeval (initSeries x p q)
      (-lowerB (evalP R) 3 * (lowerA (evalP R) 0 * lowerA (evalP R) 1 * lowerA (evalP R) 2)) =
      (lowSolveSeries hR ha₀ 3 - PowerSeries.C (C y₀) + PowerSeries.C (C y₀)) *
        aeval (initSeries x p q) (lowDen R) := by
    rw [hq, map_mul, map_neg, ← hA3]; simp only [map_mul]; ring
  match l, i with
  | 0, 0 => exact hX 0 p rfl
  | 0, 1 => exact hX 4 q rfl
  | 0, 2 => exact hX 5 q rfl
  | 0, 3 => exact hX 6 q rfl
  | 0, 4 => exact hS0
  | 0, 5 => exact hS1
  | 0, 6 => exact hS2
  | 1, 0 => exact hX 1 p rfl
  | 1, 1 => exact hX 4 q rfl
  | 1, 2 => exact hX 7 q rfl
  | 1, 3 => exact hX 8 q rfl
  | 1, 4 => exact hS0
  | 1, 5 => exact hS1
  | 1, 6 => exact hS3
  | 2, 0 => exact hX 2 p rfl
  | 2, 1 => exact hX 5 q rfl
  | 2, 2 => exact hX 7 q rfl
  | 2, 3 => exact hX 9 q rfl
  | 2, 4 => exact hS0
  | 2, 5 => exact hS2
  | 2, 6 => exact hS3
  | 3, 0 => exact hX 3 p rfl
  | 3, 1 => exact hX 6 q rfl
  | 3, 2 => exact hX 8 q rfl
  | 3, 3 => exact hX 9 q rfl
  | 3, 4 => exact hS1
  | 3, 5 => exact hS2
  | 3, 6 => exact hS3

/-- Evaluates the cleared rational Jacobian determinant `ratJacobianDet (upNum R l) (lowDen R)
(Fin.succ ∘ e)` at `lowerLevel11 genX genP genQ`: it equals
`((genLowerPivot R ^ 4) ^ 2) ^ 7 * (linJacMatrix (lowerGrad R y₀) l e).det`. -/
theorem ratJacobianDet_eval_lowerLevel11 [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {y₀ : K} (hLP : HasLowerPivotNonzero R) (hCE : rename levelMap (evalAtExit R y₀) = 0)
    (l : Fin 4) (e : Fin 7 → Fin 10) :
    MvPolynomial.eval (lowerLevel11 (genX (K := K)) genP genQ)
        (MvPolynomial.map (algebraMap K (RatFn (Fin 3) K))
          (ratJacobianDet (upNum R l) (lowDen R) (Fin.succ ∘ e))) =
      ((genLowerPivot R ^ 4) ^ 2) ^ 7 * (linJacMatrix (lowerGrad R y₀) l e).det := by
  set L := RatFn (Fin 3) K
  set ha₀ := eval_lowerLevel7_pivot7Free_ne_zero hR hLP
  set y₀L : L := algebraMap K L y₀
  set q₀ : L := genLowerPivot R ^ 4
  have hq0_eq : MvPolynomial.eval (lowerLevel11 (genX (K := K)) genP genQ)
      (MvPolynomial.map (algebraMap K L) (lowDen R)) = q₀ := by
    have hA : ∀ ℓ : Fin 4,
        MvPolynomial.eval (lowerLevel11 (genX (K := K)) genP genQ)
          (MvPolynomial.map (algebraMap K L) (lowerA (evalP R) ℓ)) = genLowerPivot R := fun ℓ ↦ by
      have hc := constantCoeff_lowASeries hR (genX (K := K)) genP genQ ℓ
      rw [lowASeries, ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_zero_aeval_initSeries] at hc
      unfold genLowerPivot
      simpa using congrArg (MvPolynomial.eval (0 : Fin 10 → L)) hc
    simp only [lowDen, map_mul, hA, q₀]
    ring
  have hlead := hasWeightedLead_upperInputSeries_linear hR hLP hCE l
  have hentry : ∀ (i j : Fin 7),
      MvPolynomial.eval (lowerLevel11 (genX (K := K)) genP genQ)
        (MvPolynomial.map (algebraMap K L)
          (lowDen R * pderiv (e j).succ (upNum R l i) -
            upNum R l i * pderiv (e j).succ (lowDen R))) =
      q₀ ^ 2 * linJacMatrix (lowerGrad R y₀) l e i j := fun i j ↦ by
    have hid := aeval_initSeries_upNum_eq hR ha₀ y₀L l i
    have hU0 : PowerSeries.coeff 0 (upperInputSeries hR ha₀ y₀L l i) = 0 :=
      (hlead i).1 0 Nat.zero_lt_one
    have hU1 : PowerSeries.coeff 1 (upperInputSeries hR ha₀ y₀L l i) =
        betaLinMap (lowerGrad R y₀) l i := (hlead i).2
    set N0 := MvPolynomial.eval (lowerLevel11 (genX (K := K)) genP genQ)
      (MvPolynomial.map (algebraMap K L) (upNum R l i))
    have hN0 : PowerSeries.coeff 0 (aeval (initSeries (genX (K := K)) genP genQ) (upNum R l i)) =
        C N0 := coeff_zero_aeval_initSeries _ _ _ _
    have hQ0 : PowerSeries.coeff 0 (aeval (initSeries (genX (K := K)) genP genQ) (lowDen R)) =
        C q₀ := by
      rw [coeff_zero_aeval_initSeries, hq0_eq]
    have hc0 := congrArg (PowerSeries.coeff 0) hid
    rw [hN0, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      map_add, hU0, zero_add, PowerSeries.coeff_zero_C, hQ0, ← map_mul] at hc0
    have hN0_eq : N0 = upperLevel7 (genP (K := K)) genQ y₀L i * q₀ := by
      simpa using congrArg (MvPolynomial.eval (0 : Fin 10 → L)) hc0
    have hc1 := congrArg (PowerSeries.coeff 1) hid
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton] at hc1
    simp only [map_add, hU0, zero_add, hU1, PowerSeries.coeff_C,
      one_ne_zero, ↓reduceIte, add_zero, hQ0] at hc1
    have hcomb : C q₀ * PowerSeries.coeff 1 (aeval (initSeries (genX (K := K)) genP genQ) (upNum R l i)) -
        C N0 * PowerSeries.coeff 1 (aeval (initSeries (genX (K := K)) genP genQ) (lowDen R)) =
        C (q₀ ^ 2) * betaLinMap (lowerGrad R y₀) l i := by
      have hq2 : (C (q₀ ^ 2) : SrcPoly L) = C q₀ * C q₀ := by rw [sq, map_mul]
      rw [hq2, hc1, hN0_eq, map_mul]
      ring
    have hpd := congrArg (fun P ↦ MvPolynomial.eval 0 (pderiv (e j) P)) hcomb
    simp only [map_sub, pderiv_C_mul, map_mul, eval_C,
      eval_zero_pderiv_coeff_one_initSeries] at hpd
    simp only [map_sub, map_mul, hq0_eq]
    exact hpd
  unfold ratJacobianDet
  rw [Matrix.det_apply, map_sum, map_sum, Matrix.det_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul, map_zsmul, map_prod, map_prod]
  have hprod : (∏ i : Fin 7, MvPolynomial.eval (lowerLevel11 (genX (K := K)) genP genQ)
      (MvPolynomial.map (algebraMap K L)
        ((Matrix.of fun i j : Fin 7 ↦
          lowDen R * pderiv ((Fin.succ ∘ e) j) (upNum R l i) -
            upNum R l i * pderiv ((Fin.succ ∘ e) j) (lowDen R)) (σ i) i))) =
      (q₀ ^ 2) ^ 7 * ∏ i : Fin 7, linJacMatrix (lowerGrad R y₀) l e (σ i) i := by
    have h1 : ∀ i : Fin 7, MvPolynomial.eval (lowerLevel11 (genX (K := K)) genP genQ)
        (MvPolynomial.map (algebraMap K L)
          ((Matrix.of fun i j : Fin 7 ↦
            lowDen R * pderiv ((Fin.succ ∘ e) j) (upNum R l i) -
              upNum R l i * pderiv ((Fin.succ ∘ e) j) (lowDen R)) (σ i) i)) =
        q₀ ^ 2 * linJacMatrix (lowerGrad R y₀) l e (σ i) i := fun i ↦ hentry (σ i) i
    simp_rw [h1]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod, zsmul_eq_mul, zsmul_eq_mul]
  ring

/-- **Formal pivot divisibility (§31.2 / §39.1)** via rational-map Jacobian flatness:
if `e : Fin 7 → Fin 10` is injective and `(linJacMatrix (lowerGrad R y₀) l e).det ≠ 0`, then in
`PowerSeries (SrcPoly (RatFn (Fin 3) K))`, the `l`-th formal upper pivot divides every `m`-th
formal upper pivot. -/
theorem pivot_series_dvd_of_linJac_ne_zero [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (hIrr : Irreducible R) (h7 : (7 : Fin 8) ∈ R.vars)
    (hGA : GenericAgree (evalP R)) {y₀ : K} (hLP : HasLowerPivotNonzero R)
    (hCE : rename levelMap (evalAtExit R y₀) = 0)
    {l : Fin 4} {e : Fin 7 → Fin 10} (he : Function.Injective e)
    (hdet : (linJacMatrix (lowerGrad R y₀) l e).det ≠ 0) (m : Fin 4) :
    aeval (upperInputSeries hR (eval_lowerLevel7_pivot7Free_ne_zero hR hLP)
        (algebraMap K (RatFn (Fin 3) K) y₀) l)
        (coefficientShift (upperLevel7 (genP (K := K)) genQ (algebraMap K (RatFn (Fin 3) K) y₀))
          (pivot7Free R)) ∣
      aeval (upperInputSeries hR (eval_lowerLevel7_pivot7Free_ne_zero hR hLP)
          (algebraMap K (RatFn (Fin 3) K) y₀) m)
        (coefficientShift (upperLevel7 (genP (K := K)) genQ (algebraMap K (RatFn (Fin 3) K) y₀))
          (pivot7Free R)) := by
  set L := RatFn (Fin 3) K
  set ha₀ := eval_lowerLevel7_pivot7Free_ne_zero hR hLP
  set y₀L : L := algebraMap K L y₀
  set q := lowDen R
  set D := ratJacobianDet (upNum R l) q (Fin.succ ∘ e)
  have hq0 : q ≠ 0 := lowDen_ne_zero_of_pivot_ne_zero hR ha₀
  have hflat : (ratLocMapHom (upNum R l) (dvd_mul_right q D)).Flat :=
    ringHom_flat_ratLocMapHom (upNum R l) q (Fin.succ ∘ e) ((Fin.succ_injective 10).comp he)
  let ι : Localization.Away q →+* Localization.Away (q * D) :=
    IsLocalization.Away.lift q (isUnit_away_of_dvd (dvd_mul_right q D) (Localization.Away (q * D)))
  have hι_rat : ∀ (k : Fin 4) (P : MvPolynomial (Fin 7) K),
      ι (ratLocMapHom (upNum R k) (dvd_refl q) P) =
        ratLocMapHom (upNum R k) (dvd_mul_right q D) P := fun k P ↦ by
    have hhom : ι.comp (ratLocMapHom (upNum R k) (dvd_refl q)) =
        ratLocMapHom (upNum R k) (dvd_mul_right q D) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, ratLocMapHom, ratLocHom_C]
        exact IsLocalization.Away.lift_eq q _ (C c)
      · intro i
        simp only [RingHom.comp_apply, ratLocMapHom]
        have huq : IsUnit (algebraMap (MvPolynomial (Fin 11) K) (Localization.Away (q * D)) q) :=
          isUnit_away_of_dvd (dvd_mul_right q D) (Localization.Away (q * D))
        apply huq.mul_right_cancel
        have h1 := congrArg ι (ratLocHom_X_mul_q (upNum R k) (dvd_refl q) (Localization.Away q) i)
        rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at h1
        rw [h1, ratLocHom_X_mul_q]
    exact RingHom.congr_fun hhom P
  have hcross_qD :
      ratLocMapHom (upNum R l) (dvd_mul_right q D) (const7Free R) *
          ratLocMapHom (upNum R m) (dvd_mul_right q D) (pivot7Free R) =
        ratLocMapHom (upNum R l) (dvd_mul_right q D) (pivot7Free R) *
          ratLocMapHom (upNum R m) (dvd_mul_right q D) (const7Free R) := by
    have hcr := congrArg ι (cross_identity_away_all hR hGA hq0 l m)
    simp only [map_mul, hι_rat] at hcr
    linear_combination -hcr
  have hdvd_loc :
      ratLocMapHom (upNum R l) (dvd_mul_right q D) (pivot7Free R) ∣
        ratLocMapHom (upNum R m) (dvd_mul_right q D) (pivot7Free R) :=
    dvd_of_cross_of_flat_hom _ hflat (dvd_of_dvd_const7Free_mul hR hIrr h7) hcross_qD
  have hunit_q : IsUnit (aeval (initSeries (genX (K := K)) genP genQ) q) := by
    simp only [q, lowDen, map_mul]
    exact (((isUnit_lowASeries hR ha₀ 0).mul (isUnit_lowASeries hR ha₀ 1)).mul
      (isUnit_lowASeries hR ha₀ 2)).mul (isUnit_lowASeries hR ha₀ 3)
  have hunit_D : IsUnit (aeval (initSeries (genX (K := K)) genP genQ) D) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
      coeff_zero_aeval_initSeries, ratJacobianDet_eval_lowerLevel11 hR hLP hCE l e]
    have hne : ((genLowerPivot R ^ 4) ^ 2) ^ 7 * (linJacMatrix (lowerGrad R y₀) l e).det ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (pow_ne_zero _ ha₀))) hdet
    exact (isUnit_iff_ne_zero.mpr hne).map C
  have hunit_qD : IsUnit (aeval (initSeries (genX (K := K)) genP genQ) (q * D)) := by
    rw [map_mul]; exact hunit_q.mul hunit_D
  let ψ : Localization.Away (q * D) →+* PowerSeries (SrcPoly L) :=
    IsLocalization.Away.lift (q * D) hunit_qD
  have hψ_alg : ∀ f : MvPolynomial (Fin 11) K,
      ψ (algebraMap _ (Localization.Away (q * D)) f) =
        aeval (initSeries (genX (K := K)) genP genQ) f := fun f ↦
    IsLocalization.Away.lift_eq (q * D) hunit_qD f
  have hψ_rat : ∀ (k : Fin 4) (P : MvPolynomial (Fin 7) K),
      ψ (ratLocMapHom (upNum R k) (dvd_mul_right q D) P) =
        aeval (upperInputSeries hR ha₀ y₀L k)
          (coefficientShift (upperLevel7 (genP (K := K)) genQ y₀L) P) := fun k P ↦ by
    have hhom : ψ.comp (ratLocMapHom (upNum R k) (dvd_mul_right q D)) =
        (aeval (upperInputSeries hR ha₀ y₀L k)).toRingHom.comp
          (coefficientShift (upperLevel7 (genP (K := K)) genQ y₀L)) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          ratLocMapHom, ratLocHom_C, coefficientShift, shiftHom]
        rw [hψ_alg, aeval_C]
        change algebraMap K (PowerSeries (SrcPoly L)) c =
          aeval (upperInputSeries hR ha₀ y₀L k)
            (aeval (fun i ↦ X i + C (upperLevel7 (genP (K := K)) genQ y₀L i))
              (MvPolynomial.map (algebraMap K L) (C c)))
        rw [MvPolynomial.map_C, aeval_C, MvPolynomial.algebraMap_eq, aeval_C,
          IsScalarTower.algebraMap_apply K L (PowerSeries (SrcPoly L)),
          IsScalarTower.algebraMap_apply L (SrcPoly L) (PowerSeries (SrcPoly L)),
          MvPolynomial.algebraMap_eq]
      · intro i
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          ratLocMapHom, coefficientShift, shiftHom]
        apply hunit_q.mul_right_cancel
        have h1 := congrArg ψ (ratLocHom_X_mul_q (upNum R k) (dvd_mul_right q D)
          (Localization.Away (q * D)) i)
        rw [map_mul, hψ_alg, hψ_alg] at h1
        rw [h1]
        change aeval (initSeries (genX (K := K)) genP genQ) (upNum R k i) =
          aeval (upperInputSeries hR ha₀ y₀L k)
            (aeval (fun i ↦ X i + C (upperLevel7 (genP (K := K)) genQ y₀L i))
              (MvPolynomial.map (algebraMap K L) (X i))) *
            aeval (initSeries (genX (K := K)) genP genQ) q
        rw [MvPolynomial.map_X, aeval_X, map_add, aeval_X, aeval_C,
          IsScalarTower.algebraMap_apply L (SrcPoly L) (PowerSeries (SrcPoly L)),
          MvPolynomial.algebraMap_eq]
        exact aeval_initSeries_upNum_eq hR ha₀ y₀L k i
    exact RingHom.congr_fun hhom P
  have hdvd := map_dvd ψ hdvd_loc
  rwa [hψ_rat, hψ_rat] at hdvd

/-- Coefficient-wise partial derivative function on `MvPolynomial (Fin 7) (MvPolynomial (Fin 3) K)`. -/
private def coeffPderivFun (v : Fin 3) (P : MvPolynomial (Fin 7) (MvPolynomial (Fin 3) K)) :
    MvPolynomial (Fin 7) (MvPolynomial (Fin 3) K) :=
  ∑ d ∈ P.support, monomial d (pderiv v (P.coeff d))

private theorem coeff_coeffPderivFun (v : Fin 3)
    (P : MvPolynomial (Fin 7) (MvPolynomial (Fin 3) K)) (d : Fin 7 →₀ ℕ) :
    (coeffPderivFun v P).coeff d = pderiv v (P.coeff d) := by
  unfold coeffPderivFun
  rw [MvPolynomial.coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, map_zero]

private theorem coeffPderivFun_add (v : Fin 3)
    (P Q : MvPolynomial (Fin 7) (MvPolynomial (Fin 3) K)) :
    coeffPderivFun v (P + Q) = coeffPderivFun v P + coeffPderivFun v Q := by
  ext d m
  have h1 : (coeffPderivFun v (P + Q)).coeff d =
      (coeffPderivFun v P + coeffPderivFun v Q).coeff d := by
    rw [coeff_coeffPderivFun, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, Finsupp.add_apply, coeff_coeffPderivFun, coeff_coeffPderivFun, map_add]
  exact congrArg (fun f : MvPolynomial (Fin 3) K ↦ f.coeff m) h1

private theorem coeffPderivFun_mul (v : Fin 3)
    (P Q : MvPolynomial (Fin 7) (MvPolynomial (Fin 3) K)) :
    coeffPderivFun v (P * Q) = coeffPderivFun v P * Q + P * coeffPderivFun v Q := by
  ext d m
  have h1 : (coeffPderivFun v (P * Q)).coeff d =
      (coeffPderivFun v P * Q + P * coeffPderivFun v Q).coeff d := by
    rw [coeff_coeffPderivFun, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      coeff_mul, coeff_mul, coeff_mul, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [pderiv_mul, coeff_coeffPderivFun, coeff_coeffPderivFun]
  exact congrArg (fun f : MvPolynomial (Fin 3) K ↦ f.coeff m) h1

private theorem coeffPderivFun_C (v : Fin 3) (a : MvPolynomial (Fin 3) K) :
    coeffPderivFun v (C a) = C (pderiv v a) := by
  ext d m
  have h1 : (coeffPderivFun v (C a)).coeff d = (C (pderiv v a)).coeff d := by
    rw [coeff_coeffPderivFun, coeff_C, coeff_C]
    split_ifs <;> simp
  exact congrArg (fun f : MvPolynomial (Fin 3) K ↦ f.coeff m) h1

private theorem coeffPderivFun_X (v : Fin 3) (i : Fin 7) :
    coeffPderivFun v (X i : MvPolynomial (Fin 7) (MvPolynomial (Fin 3) K)) = 0 := by
  ext d m
  have h1 : (coeffPderivFun v (X i)).coeff d = (0 : MvPolynomial (Fin 7) (MvPolynomial (Fin 3) K)).coeff d := by
    rw [coeff_coeffPderivFun, MvPolynomial.coeff_X, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split_ifs <;> simp
  exact congrArg (fun f : MvPolynomial (Fin 3) K ↦ f.coeff m) h1

/-- **Leading homogeneous pivot data (§31.2 / §39.1)**:
for any irreducible multiaffine GA rule `R` with `7 ∈ R.vars`, constant exit `y₀`, nonzero lower
pivot `hLP`, and doubly singular upper pivot `hUp`, there exist `r ≥ 1` and a nonzero degree-`r`
homogeneous polynomial `D_lead : MvPolynomial (Fin 7) (RatFn (Fin 3) K)` satisfying:
* `pderiv 0 D_lead = 0`,
* `pderiv 1 D_lead + pderiv 2 D_lead + pderiv 3 D_lead = 0`,
* for every `l, m : Fin 4` and injective `e : Fin 7 → Fin 10` with
  `(linJacMatrix (lowerGrad R y₀) l e).det ≠ 0`,
  `aeval (betaLinMap (lowerGrad R y₀) l) D_lead ∣ aeval (betaLinMap (lowerGrad R y₀) m) D_lead`. -/
theorem exists_leadingPivot_data [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (hIrr : Irreducible R) (h7 : (7 : Fin 8) ∈ R.vars)
    (hGA : GenericAgree (evalP R)) {y₀ : K} (hLP : HasLowerPivotNonzero R)
    (hUp : HasDoublySingularUpperPivot R y₀) (hCE : rename levelMap (evalAtExit R y₀) = 0) :
    ∃ (r : ℕ) (D_lead : MvPolynomial (Fin 7) (RatFn (Fin 3) K)),
      1 ≤ r ∧
      D_lead.IsHomogeneous r ∧
      D_lead ≠ 0 ∧
      pderiv 0 D_lead = 0 ∧
      pderiv 1 D_lead + pderiv 2 D_lead + pderiv 3 D_lead = 0 ∧
      ∀ (l m : Fin 4) (e : Fin 7 → Fin 10), Function.Injective e →
        (linJacMatrix (lowerGrad R y₀) l e).det ≠ 0 →
        aeval (betaLinMap (lowerGrad R y₀) l) D_lead ∣
          aeval (betaLinMap (lowerGrad R y₀) m) D_lead := by
  set L := RatFn (Fin 3) K
  set y₀L : L := algebraMap K L y₀
  set A_shift : MvPolynomial (Fin 7) L :=
    coefficientShift (upperLevel7 (genP (K := K)) genQ y₀L) (pivot7Free R)
  have hA_ne : A_shift ≠ 0 :=
    (map_ne_zero_iff _ (injective_of_flat _ (coefficientShift_flat _))).mpr
      (pivot7Free_ne_zero hR h7)
  let w1 : Fin 7 → ℕ := fun _ ↦ 1
  set r := weightedOrder w1 A_shift
  set D_lead := weightedLead w1 A_shift
  have hw_deg : ∀ d : Fin 7 →₀ ℕ, Finsupp.weight w1 d = d.degree := fun d ↦ by
    rw [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum]
    simp [w1]
  have hD_hom_eq : D_lead = MvPolynomial.homogeneousComponent r A_shift := by
    ext d
    change (weightedHomogeneousComponent w1 r A_shift).coeff d =
      (MvPolynomial.homogeneousComponent r A_shift).coeff d
    rw [coeff_weightedHomogeneousComponent, coeff_homogeneousComponent, hw_deg]
  have hD_hom : D_lead.IsHomogeneous r := by
    rw [hD_hom_eq]; exact homogeneousComponent_isHomogeneous r A_shift
  have hD_ne : D_lead ≠ 0 := weightedLead_ne_zero hA_ne
  have hA_ev0 : MvPolynomial.eval 0 A_shift = 0 := by
    have hhom : (MvPolynomial.eval (0 : Fin 7 → L)).comp
        (coefficientShift (upperLevel7 (genP (K := K)) genQ y₀L)) =
        (MvPolynomial.eval (upperLevel7 (genP (K := K)) genQ y₀L)).comp
          (MvPolynomial.map (algebraMap K L)) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [coefficientShift, shiftHom]
      · intro i; simp [coefficientShift, shiftHom]
    change ((MvPolynomial.eval 0).comp (coefficientShift _)) (pivot7Free R) = 0
    rw [hhom]
    exact eval_upperLevel7_pivot7Free_eq_zero hUp
  have hr_ge : 1 ≤ r := by
    by_contra hlt
    have hr0 : r = 0 := by omega
    have h0 : MvPolynomial.homogeneousComponent 0 A_shift = 0 := by
      rw [homogeneousComponent_zero, ← MvPolynomial.constantCoeff_eq, ← eval_zero,
        hA_ev0, map_zero]
    rw [hr0, h0] at hD_hom_eq
    exact hD_ne hD_hom_eq
  let z3 : Fin 7 → MvPolynomial (Fin 3) K := ![X 1, X 2, X 2, X 2, C y₀, C y₀, C y₀]
  let Φ : MvPolynomial (Fin 7) K →ₐ[K] MvPolynomial (Fin 7) (MvPolynomial (Fin 3) K) :=
    aeval (fun i : Fin 7 ↦ X i + C (z3 i))
  have hΦ_map : MvPolynomial.map (algebraMap (MvPolynomial (Fin 3) K) L) (Φ (pivot7Free R)) =
      A_shift := by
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
    exact RingHom.congr_fun hhom (pivot7Free R)
  have hΦ_pd1 : ∀ P : MvPolynomial (Fin 7) K, coeffPderivFun 1 (Φ P) = pderiv 0 (Φ P) := fun P ↦ by
    induction P using MvPolynomial.induction_on with
    | C c =>
      have : Φ (C c) = C (C c) := by
        simp [Φ, MvPolynomial.algebraMap_eq]
      rw [this, coeffPderivFun_C, pderiv_C, pderiv_C, map_zero]
    | add p q hp hq => simp only [map_add, coeffPderivFun_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, coeffPderivFun_mul, pderiv_mul, hp]
      have hi : coeffPderivFun 1 (Φ (X i)) = pderiv 0 (Φ (X i)) := by
        fin_cases i <;>
          simp [Φ, z3, map_add, coeffPderivFun_add, coeffPderivFun_X, coeffPderivFun_C, pderiv_X]
      rw [hi]
  have hΦ_pd2 : ∀ P : MvPolynomial (Fin 7) K,
      coeffPderivFun 2 (Φ P) = pderiv 1 (Φ P) + pderiv 2 (Φ P) + pderiv 3 (Φ P) := fun P ↦ by
    induction P using MvPolynomial.induction_on with
    | C c =>
      have : Φ (C c) = C (C c) := by simp [Φ, MvPolynomial.algebraMap_eq]
      rw [this, coeffPderivFun_C, pderiv_C, pderiv_C, pderiv_C, pderiv_C, map_zero, add_zero, add_zero]
    | add p q hp hq =>
      simp only [map_add, coeffPderivFun_add, hp, hq]; ring
    | mul_X p i hp =>
      simp only [map_mul, coeffPderivFun_mul, pderiv_mul, hp]
      have hi : coeffPderivFun 2 (Φ (X i)) =
          pderiv 1 (Φ (X i)) + pderiv 2 (Φ (X i)) + pderiv 3 (Φ (X i)) := by
        fin_cases i <;>
          simp [Φ, z3, map_add, coeffPderivFun_add, coeffPderivFun_X, coeffPderivFun_C, pderiv_X]
      rw [hi]; ring
  have hcoeff_lt : ∀ d : Fin 7 →₀ ℕ, d.degree < r → (Φ (pivot7Free R)).coeff d = 0 := fun d hd ↦ by
    have h0 : A_shift.coeff d = 0 := by
      by_contra hne
      have hm : d ∈ A_shift.support := MvPolynomial.mem_support_iff.mpr hne
      have hle := weightedOrder_le_weight (w := w1) hm
      rw [hw_deg] at hle
      omega
    rw [← hΦ_map, coeff_map] at h0
    exact (IsFractionRing.injective (MvPolynomial (Fin 3) K) L) (by simpa using h0)
  have hdeg_add1 : ∀ (d : Fin 7 →₀ ℕ) (j : Fin 7), (d + Finsupp.single j 1).degree = d.degree + 1 :=
    fun d j ↦ by rw [map_add, Finsupp.degree_single]
  have hpd0_D : pderiv 0 D_lead = 0 := by
    ext d
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_pderiv, hD_hom_eq,
      coeff_homogeneousComponent, hdeg_add1]
    split_ifs with hd
    · have hd_lt : d.degree < r := by omega
      have hc0 : (coeffPderivFun 1 (Φ (pivot7Free R))).coeff d = 0 := by
        rw [coeff_coeffPderivFun, hcoeff_lt d hd_lt, map_zero]
      rw [hΦ_pd1, coeff_pderiv] at hc0
      have hmap0 := congrArg (algebraMap (MvPolynomial (Fin 3) K) L) hc0
      simp only [map_mul, map_zero, map_add, map_natCast, map_one] at hmap0
      rw [← coeff_map, hΦ_map] at hmap0
      exact hmap0
    · simp
  have hpd123_D : pderiv 1 D_lead + pderiv 2 D_lead + pderiv 3 D_lead = 0 := by
    ext d
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, AddMonoidAlgebra.coeff_add,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply,
      coeff_pderiv, coeff_pderiv, coeff_pderiv, hD_hom_eq, coeff_homogeneousComponent,
      coeff_homogeneousComponent, coeff_homogeneousComponent]
    simp only [hdeg_add1]
    by_cases hdr : d.degree + 1 = r
    · simp only [hdr, ↓reduceIte]
      have hd_lt : d.degree < r := by omega
      have hc0 : (coeffPderivFun 2 (Φ (pivot7Free R))).coeff d = 0 := by
        rw [coeff_coeffPderivFun, hcoeff_lt d hd_lt, map_zero]
      rw [hΦ_pd2, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        Finsupp.add_apply, coeff_pderiv, coeff_pderiv, coeff_pderiv] at hc0
      have hmap0 := congrArg (algebraMap (MvPolynomial (Fin 3) K) L) hc0
      simp only [map_add, map_mul, map_zero, map_natCast, map_one, ← coeff_map, hΦ_map] at hmap0
      exact hmap0
    · simp [hdr]
  refine ⟨r, D_lead, hr_ge, hD_hom, hD_ne, hpd0_D, hpd123_D, fun l m e he hdet ↦ ?_⟩
  obtain ⟨Q, hQ⟩ := pivot_series_dvd_of_linJac_ne_zero hR hIrr h7 hGA hLP hCE he hdet m
  have hlead_l := hasWeightedLead_upperInputSeries_linear hR hLP hCE l
  have hlead_m := hasWeightedLead_upperInputSeries_linear hR hLP hCE m
  have hSl_lt : ∀ k < r,
      PowerSeries.coeff k
        (aeval (upperInputSeries hR (eval_lowerLevel7_pivot7Free_ne_zero hR hLP) y₀L l) A_shift) = 0 :=
    fun k hk ↦ coeff_aeval_eq_zero_of_lt hlead_l (fun d hd ↦ weightedOrder_le_weight hd) hk
  have hSl_r :
      PowerSeries.coeff r
        (aeval (upperInputSeries hR (eval_lowerLevel7_pivot7Free_ne_zero hR hLP) y₀L l) A_shift) =
      aeval (betaLinMap (lowerGrad R y₀) l) D_lead :=
    coeff_aeval_eq_aeval_weightedHomogeneousComponent hlead_l
      (fun d hd ↦ weightedOrder_le_weight hd)
  have hSm_r :
      PowerSeries.coeff r
        (aeval (upperInputSeries hR (eval_lowerLevel7_pivot7Free_ne_zero hR hLP) y₀L m) A_shift) =
      aeval (betaLinMap (lowerGrad R y₀) m) D_lead :=
    coeff_aeval_eq_aeval_weightedHomogeneousComponent hlead_m
      (fun d hd ↦ weightedOrder_le_weight hd)
  refine ⟨PowerSeries.coeff 0 Q, ?_⟩
  have hcr := congrArg (PowerSeries.coeff r) hQ
  rw [hSm_r] at hcr
  rw [hcr, PowerSeries.coeff_mul]
  rw [Finset.sum_eq_single (r, 0)]
  · rw [hSl_r]
  · intro x hx hne
    have hsum : x.1 + x.2 = r := Finset.mem_antidiagonal.mp hx
    have hx1 : x.1 < r := by
      by_contra hge
      have hx1eq : x.1 = r := by omega
      have hx2eq : x.2 = 0 := by omega
      exact hne (Prod.ext hx1eq hx2eq)
    rw [hSl_lt x.1 hx1, zero_mul]
  · intro h; simp at h

private theorem isHomogeneous_of_aeval_isHomogeneous_one {L : Type*} [Field L] {m n r : ℕ}
    {P : MvPolynomial (Fin m) L} {f : Fin m → MvPolynomial (Fin n) L}
    (hP : P.IsHomogeneous r) (hf : ∀ i, (f i).IsHomogeneous 1) :
    (aeval f P).IsHomogeneous r := by
  rw [P.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd ↦ ?_
  have hdeg : d.degree = r := by
    have h1 := hP (MvPolynomial.mem_support_iff.mp hd)
    rwa [weight_one_eq_degree] at h1
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  have hprod : (d.prod fun i e ↦ f i ^ e).IsHomogeneous d.degree := by
    unfold Finsupp.prod
    rw [Finsupp.degree_apply]
    have h1 : ∀ i ∈ d.support, (f i ^ d i).IsHomogeneous (d i) := fun i _ ↦ by
      simpa using (hf i).pow (d i)
    exact IsHomogeneous.prod d.support _ _ h1
  rw [hdeg] at hprod
  simpa using (isHomogeneous_C (Fin n) (P.coeff d)).mul hprod

/-- For a degree-`r` homogeneous polynomial `D_lead`, divisibility
`aeval (betaLinMap G l) D_lead ∣ aeval (betaLinMap G m) D_lead` implies scalar proportionality
`aeval (betaLinMap G m) D_lead = C c * aeval (betaLinMap G l) D_lead`. -/
theorem aeval_betaLinMap_eq_C_mul_of_dvd {L : Type*} [Field L] {G : Fin 6 → L}
    {r : ℕ} {D_lead : MvPolynomial (Fin 7) L} (hD : D_lead.IsHomogeneous r)
    {l m : Fin 4}
    (hdvd : aeval (betaLinMap G l) D_lead ∣ aeval (betaLinMap G m) D_lead) :
    ∃ c : L, aeval (betaLinMap G m) D_lead = C c * aeval (betaLinMap G l) D_lead := by
  have hhom_aeval : ∀ k : Fin 4, (aeval (betaLinMap G k) D_lead).IsHomogeneous r := fun k ↦
    isHomogeneous_of_aeval_isHomogeneous_one hD (isHomogeneous_betaLinMap G k)
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨MvPolynomial.eval 0 q, ?_⟩
  have hr_m : MvPolynomial.homogeneousComponent r (aeval (betaLinMap G m) D_lead) =
      aeval (betaLinMap G m) D_lead := by
    ext d
    rw [coeff_homogeneousComponent]
    by_cases hd : d.degree = r
    · exact ite_eq_left hd
    · rw [ite_eq_right hd]
      symm
      by_contra hne
      have h1 := hhom_aeval m hne
      rw [weight_one_eq_degree] at h1
      exact hd h1
  have hcr := congrArg (MvPolynomial.homogeneousComponent r) hq
  rw [hr_m] at hcr
  rw [hcr]
  ext d
  rw [coeff_homogeneousComponent, coeff_C_mul]
  by_cases hd : d.degree = r
  · rw [ite_eq_left hd, coeff_mul]
    rw [Finset.sum_eq_single (d, 0)]
    · rw [eval_zero, MvPolynomial.constantCoeff_eq, mul_comm]
    · intro x hx hne
      have hsum : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hx
      have hx1 : x.1.degree ≠ r := by
        intro hx1r
        have hdeg_add : (x.1 + x.2).degree = x.1.degree + x.2.degree := map_add _ _ _
        rw [hsum] at hdeg_add
        have hx20 : x.2.degree = 0 := by omega
        have hx2eq : x.2 = 0 := by
          ext v
          by_contra hv
          have hpos : x.2 v ≥ 1 := Nat.pos_of_ne_zero hv
          have hle := Finset.single_le_sum (fun u _ ↦ Nat.zero_le (x.2 u))
            (Finsupp.mem_support_iff.mpr hv)
          rw [← Finsupp.degree_apply] at hle
          omega
        have hx1eq : x.1 = d := by simpa [hx2eq] using hsum
        exact hne (Prod.ext hx1eq hx2eq)
      have h0 : (aeval (betaLinMap G l) D_lead).coeff x.1 = 0 := by
        by_contra hc
        have h1 := hhom_aeval l hc
        rw [weight_one_eq_degree] at h1
        exact hx1 h1
      rw [h0, zero_mul]
    · intro h; simp at h
  · rw [ite_eq_right hd]
    have h0 : (aeval (betaLinMap G l) D_lead).coeff d = 0 := by
      by_contra hc
      have h1 := hhom_aeval l hc
      rw [weight_one_eq_degree] at h1
      exact hd h1
    rw [h0, mul_zero]

end PivotDivisibility

/-! ## 4. Order-reversal transport (`Symmetry.gen 2`) -/

section Reversal

variable {K : Type*} [Field K]

/-- `Symmetry.gen 2` preserves `PolyMA`. -/
theorem polyMA_rename_gen2 {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) :
    PolyMA (rename (Symmetry.gen 2) R) := fun v ↦ by
  have hd := degreeOf_rename_of_injective (Symmetry.gen 2).injective (Symmetry.gen 2 v) (p := R)
  rw [show Symmetry.gen 2 (Symmetry.gen 2 v) = v from Symmetry.genFun_genFun 2 v] at hd
  rw [hd]
  exact hR (Symmetry.gen 2 v)

/-- `evalAtExit` commutes with `rename (Symmetry.gen 2)`. -/
theorem evalAtExit_rename_gen2 (R : MvPolynomial (Fin 8) K) (y₀ : K) :
    evalAtExit (rename (Symmetry.gen 2) R) y₀ = rename (Symmetry.gen 2) (evalAtExit R y₀) := by
  unfold evalAtExit
  rw [aeval_rename, ← AlgHom.comp_apply, rename_eq_aeval]
  have hhom : (aeval (update X 7 (C y₀) ∘ Symmetry.gen 2) : MvPolynomial (Fin 8) K →ₐ[K] _) =
      (aeval (X ∘ Symmetry.gen 2)).comp (aeval (update X 7 (C y₀))) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [Symmetry.gen, Symmetry.genFun]
  exact AlgHom.congr_fun hhom R

/-- `rename levelMap` is invariant under `rename (Symmetry.gen 2)`. -/
theorem rename_levelMap_rename_gen2 (P : MvPolynomial (Fin 8) K) :
    rename levelMap (rename (Symmetry.gen 2) P) = rename levelMap P := by
  rw [rename_rename]
  have hcomp : levelMap ∘ Symmetry.gen 2 = levelMap := by
    funext i; fin_cases i <;> rfl
  rw [hcomp]

/-- Constant-exit condition is preserved by `Symmetry.gen 2`. -/
theorem constantExit_rename_gen2 {R : MvPolynomial (Fin 8) K} {y₀ : K}
    (hCE : rename levelMap (evalAtExit R y₀) = 0) :
    rename levelMap (evalAtExit (rename (Symmetry.gen 2) R) y₀) = 0 := by
  rw [evalAtExit_rename_gen2, rename_levelMap_rename_gen2, hCE]

/-- `pderiv k (rename (Symmetry.gen 2) P) = rename (Symmetry.gen 2) (pderiv (Symmetry.gen 2 k) P)`. -/
theorem pderiv_rename_gen2 (k : Fin 8) (P : MvPolynomial (Fin 8) K) :
    pderiv k (rename (Symmetry.gen 2) P) = rename (Symmetry.gen 2) (pderiv (Symmetry.gen 2 k) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, rename_X, pderiv_mul, hp, pderiv_X]
    by_cases h : Symmetry.gen 2 j = k
    · have h' : j = Symmetry.gen 2 k := by rw [← h]; exact (Symmetry.genFun_genFun 2 j).symm
      rw [h, h', Pi.single_eq_same, Pi.single_eq_same]
      simp [map_add, map_mul, rename_X]
      exact Or.inl (Symmetry.genFun_genFun 2 k).symm
    · have h' : j ≠ Symmetry.gen 2 k := fun eq ↦ h (by rw [eq]; exact Symmetry.genFun_genFun 2 k)
      rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']
      simp [map_mul, rename_X]

/-- `HasLowerPivotNonzero` is preserved by `Symmetry.gen 2`. -/
theorem hasLowerPivotNonzero_rename_gen2 {R : MvPolynomial (Fin 8) K}
    (hLP : HasLowerPivotNonzero R) :
    HasLowerPivotNonzero (rename (Symmetry.gen 2) R) := by
  unfold HasLowerPivotNonzero at *
  rw [pderiv_rename_gen2, show Symmetry.gen 2 7 = 7 from rfl, rename_levelMap_rename_gen2]
  exact hLP

/-- `pivot7Free` under `Symmetry.gen 2` equals `rename ![0, 3, 2, 1, 6, 5, 4] (pivot7Free R)`. -/
theorem pivot7Free_rename_gen2 {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) :
    pivot7Free (rename (Symmetry.gen 2) R) = rename ![0, 3, 2, 1, 6, 5, 4] (pivot7Free R) := by
  have h1 : rename Fin.castSucc (pivot7Free (rename (Symmetry.gen 2) R)) =
      rename Fin.castSucc (rename ![0, 3, 2, 1, 6, 5, 4] (pivot7Free R)) := by
    have hpd : ∀ P : MvPolynomial (Fin 8) K, PolyMA P →
        pderiv 7 P = rename Fin.castSucc (pivot7Free P) := fun P hP ↦ by
      conv_lhs => rw [eq_X7_mul_pivot7Free_add_const7Free hP]
      have h7p : (7 : Fin 8) ∉ (rename Fin.castSucc (pivot7Free P)).vars := fun hm ↦ by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
        exact Fin.castSucc_ne_last i hi
      have h7c : (7 : Fin 8) ∉ (rename Fin.castSucc (const7Free P)).vars := fun hm ↦ by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
        exact Fin.castSucc_ne_last i hi
      rw [map_add, pderiv_mul, pderiv_X_self, pderiv_eq_zero_of_notMem_vars h7p,
        pderiv_eq_zero_of_notMem_vars h7c]
      ring
    rw [← hpd _ (polyMA_rename_gen2 hR), pderiv_rename_gen2, show Symmetry.gen 2 7 = 7 from rfl,
      hpd R hR, rename_rename, rename_rename]
    have hcomp : (Symmetry.gen 2 : Fin 8 → Fin 8) ∘ Fin.castSucc =
        Fin.castSucc ∘ (![0, 3, 2, 1, 6, 5, 4] : Fin 7 → Fin 7) := by
      funext i; fin_cases i <;> rfl
    rw [hcomp]
  exact rename_injective _ (Fin.castSucc_injective 7) h1

/-- `HasDoublySingularUpperPivot` is preserved by `Symmetry.gen 2`. -/
theorem hasDoublySingularUpperPivot_rename_gen2 {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {y₀ : K} (hUp : HasDoublySingularUpperPivot R y₀) :
    HasDoublySingularUpperPivot (rename (Symmetry.gen 2) R) y₀ := by
  unfold HasDoublySingularUpperPivot at *
  rw [pivot7Free_rename_gen2 hR, aeval_rename]
  have hcomp : (![X 1, X 2, X 2, X 2, C y₀, C y₀, C y₀] : Fin 7 → MvPolynomial (Fin 3) K) ∘
      ![0, 3, 2, 1, 6, 5, 4] = ![X 1, X 2, X 2, X 2, C y₀, C y₀, C y₀] := by
    funext i; fin_cases i <;> rfl
  rw [hcomp]
  exact hUp

/-- `genLowerPivot` is invariant under `Symmetry.gen 2`. -/
theorem genLowerPivot_rename_gen2 {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) :
    genLowerPivot (rename (Symmetry.gen 2) R) = genLowerPivot R := by
  unfold genLowerPivot
  rw [pivot7Free_rename_gen2 hR, map_rename, eval_rename]
  have hcomp : lowerLevel7 (genX (K := K)) genP genQ ∘ ![0, 3, 2, 1, 6, 5, 4] =
      lowerLevel7 (genX (K := K)) genP genQ := by
    funext i; fin_cases i <;> rfl
  rw [hcomp]

/-- Reversal transport of `lowerGrad`: `Symmetry.gen 2` swaps `0 ↔ 2` (`a ↔ c`) and `3 ↔ 5` (`u ↔ v`). -/
theorem lowerGrad_rename_gen2 {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (y₀ : K) :
    lowerGrad (rename (Symmetry.gen 2) R) y₀ =
      ![lowerGrad R y₀ 2, lowerGrad R y₀ 1, lowerGrad R y₀ 0,
        lowerGrad R y₀ 5, lowerGrad R y₀ 4, lowerGrad R y₀ 3] := by
  have hev_gen2 : ∀ Q : MvPolynomial (Fin 8) K,
      MvPolynomial.eval (genLower8 (K := K))
        (MvPolynomial.map (algebraMap K (RatFn (Fin 3) K)) (rename (Symmetry.gen 2) Q)) =
      MvPolynomial.eval (genLower8 (K := K))
        (MvPolynomial.map (algebraMap K (RatFn (Fin 3) K)) Q) := fun Q ↦ by
    rw [map_rename, eval_rename]
    have hcomp : genLower8 (K := K) ∘ Symmetry.gen 2 = genLower8 (K := K) := by
      funext j; fin_cases j <;> rfl
    rw [hcomp]
  funext i
  unfold lowerGrad
  rw [evalAtExit_rename_gen2, pderiv_rename_gen2, hev_gen2, genLowerPivot_rename_gen2 hR]
  fin_cases i <;> rfl

end Reversal

end
end IntegrableSystems.CubeType.O2ResidualWeightedBetaLead
