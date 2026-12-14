module

public import IntegrableSystems.Classification.CubeTypeO2ResidualRRegPair

/-!
# Formal pair consistency, first deviation, and compatibility (`CubeTypeO2ResidualRRegPairCons`)

Paper: `docs/conjectures/o2-jet-tower.md` §90 (Lemmas 90.1, 90.3 (1)–(3)).

* `evalPS7`: formal composition of `f : PS 7 K` with `u : Fin 7 → PS 11 K` having zero constant term.
* `topPS`, `FormalPairCons`: the four formal tops in `PS 11 K` and their equality.
* `formalPairCons_of_levelDatum` (Lemma 90.3 (1)): at any regular level datum of a GA rule `R`,
  `(solvedPS Plo, solvedPS Pup)` satisfies `FormalPairCons`.
* `first_deviation` (Lemma 90.1): if two formal pairs agree in degrees `< n` (`n ≥ 2`), the
  degree-`n` difference of their tops is `pairLinOp ℓ h (Q, Q')`.
* `pderiv_solvedPS_level_eq_zero` (Lemma 90.3 (2)): if `gLoPoly R D.γ D.δ v = 0`, then
  `pderiv v (coeff k (solvedPS Pup))` vanishes on `Λ` for all `k`; and `f_lo(X₀, 0, …, 0) = 0`.
* `compat_solvedPS_sub_restrict` (Lemma 90.3 (3)): the lowest nonzero homogeneous component of
  `solvedPS P - solvedPS P|_F` has degree `≤ 1` in every `v ∉ F` and degree `≤ 2` in every `v ∈ F`;
  for `F = ∅`, the lowest nonzero component of `solvedPS P` is multiaffine.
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

/-! ## Formal composition `evalPS7` -/

/-- Formal composition `f(u)` in `PS 11 K` for `u : Fin 7 → PS 11 K` with zero constant terms. -/
def evalPS7 (f : PS 7 K) (u : Fin 7 → PS 11 K) : PS 11 K :=
  PowerSeries.mk fun n =>
    ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (aeval u (PowerSeries.coeff k f))

/-- If `u i` has zero constant term for all `i` and `p` is homogeneous of degree `k`, then
`PowerSeries.X ^ k ∣ aeval u p`, so `coeff n (aeval u p) = 0` for `n < k`. -/
theorem coeff_aeval_homogeneous_eq_zero {u : Fin 7 → PS 11 K}
    (hu : ∀ i, PowerSeries.constantCoeff (u i) = 0) {p : MvPolynomial (Fin 7) K} {k n : ℕ}
    (hp : p.IsHomogeneous k) (hkn : n < k) :
    PowerSeries.coeff n (aeval u p) = 0 := by
  have hdvd : ∀ i, PowerSeries.X ∣ u i := fun i =>
    PowerSeries.X_dvd_iff.mpr (hu i)
  choose v hv using hdvd
  have hfac : PowerSeries.X ^ k ∣ aeval u p := by
    rw [p.as_sum, map_sum]
    refine Finset.dvd_sum fun d hd => ?_
    have hdeg : ∑ i : Fin 7, d i = k := by
      have := hp (mem_support_iff.mp hd)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at this
      simpa using this
    rw [monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
    have hterm : ∀ i : Fin 7, aeval u ((X i : MvPolynomial (Fin 7) K) ^ d i) =
        PowerSeries.X ^ d i * v i ^ d i := fun i => by
      rw [map_pow, aeval_X, hv i, mul_pow]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨q, hq⟩ := hfac
  rw [hq, PowerSeries.coeff_X_pow_mul']
  exact ite_eq_right_iff.mpr (fun h => absurd h (Nat.not_le_of_lt hkn))

theorem evalPS7_dilate7 {u : Fin 7 → PS 11 K} (hu : ∀ i, PowerSeries.constantCoeff (u i) = 0)
    (p : MvPolynomial (Fin 7) K) : evalPS7 (dilate7 p) u = aeval u p := by
  refine PowerSeries.ext fun n => ?_
  simp only [evalPS7, PowerSeries.coeff_mk, coeff_dilate7]
  conv_rhs => rw [← sum_homogeneousComponent p, map_sum, map_sum]
  let N := max n p.totalDegree
  have h1 : ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (aeval u (homogeneousComponent k p)) =
      ∑ k ∈ Finset.range (N + 1), PowerSeries.coeff n (aeval u (homogeneousComponent k p)) := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left n p.totalDegree))) ?_
    intro k _ hk
    have hlt : n < k := by rw [Finset.mem_range] at hk; omega
    exact coeff_aeval_homogeneous_eq_zero hu (homogeneousComponent_isHomogeneous k p) hlt
  have h2 : ∑ k ∈ Finset.range (p.totalDegree + 1),
        PowerSeries.coeff n (aeval u (homogeneousComponent k p)) =
      ∑ k ∈ Finset.range (N + 1), PowerSeries.coeff n (aeval u (homogeneousComponent k p)) := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right n p.totalDegree))) ?_
    intro k _ hk
    have hgt : p.totalDegree < k := by rw [Finset.mem_range] at hk; omega
    rw [homogeneousComponent_eq_zero k p hgt, map_zero, map_zero]
  rw [h1, h2]

theorem evalPS7_neg (f : PS 7 K) (u : Fin 7 → PS 11 K) :
    evalPS7 (-f) u = -evalPS7 f u := by
  refine PowerSeries.ext fun n => ?_
  simp only [evalPS7, PowerSeries.coeff_mk, map_neg, Finset.sum_neg_distrib]

theorem evalPS7_mul {u : Fin 7 → PS 11 K} (hu : ∀ i, PowerSeries.constantCoeff (u i) = 0)
    {f g : PS 7 K}
    (hf : ∀ k, (PowerSeries.coeff k f).IsHomogeneous k)
    (hg : ∀ k, (PowerSeries.coeff k g).IsHomogeneous k) :
    evalPS7 (f * g) u = evalPS7 f u * evalPS7 g u := by
  refine PowerSeries.ext fun n => ?_
  simp only [evalPS7, PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_sum, map_mul]
  -- Expand LHS: `∑ k ≤ n, ∑ (i,j) ∈ antidiag k, ∑ (a,b) ∈ antidiag n, coeff a (aeval u f_i) * coeff b (aeval u g_j)`
  have hlhs : ∑ k ∈ Finset.range (n + 1),
      ∑ x ∈ Finset.antidiagonal k,
        ∑ y ∈ Finset.antidiagonal n,
          PowerSeries.coeff y.1 (aeval u (PowerSeries.coeff x.1 f)) *
            PowerSeries.coeff y.2 (aeval u (PowerSeries.coeff x.2 g)) =
      ∑ y ∈ Finset.antidiagonal n,
        ∑ k ∈ Finset.range (n + 1),
          ∑ x ∈ Finset.antidiagonal k,
            PowerSeries.coeff y.1 (aeval u (PowerSeries.coeff x.1 f)) *
              PowerSeries.coeff y.2 (aeval u (PowerSeries.coeff x.2 g)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
  rw [hlhs]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hy_eq : y.1 + y.2 = n := Finset.mem_antidiagonal.mp hy
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  -- Both sides sum `coeff y.1 (aeval u f_i) * coeff y.2 (aeval u g_j)` over `(i, j)` with `i ≤ y.1, j ≤ y.2`
  -- (since outside `i ≤ y.1, j ≤ y.2`, the summand is 0!).
  let F : ℕ × ℕ → MvPolynomial (Fin 11) K := fun p =>
    PowerSeries.coeff y.1 (aeval u (PowerSeries.coeff p.1 f)) *
      PowerSeries.coeff y.2 (aeval u (PowerSeries.coeff p.2 g))
  have hzero : ∀ p : ℕ × ℕ, ¬(p.1 ≤ y.1 ∧ p.2 ≤ y.2) → F p = 0 := by
    intro p hp
    dsimp only [F]
    by_cases h1' : p.1 ≤ y.1
    · have h2' : y.2 < p.2 := by omega
      rw [coeff_aeval_homogeneous_eq_zero hu (hg p.2) h2', mul_zero]
    · have h1'' : y.1 < p.1 := by omega
      rw [coeff_aeval_homogeneous_eq_zero hu (hf p.1) h1'', zero_mul]
  -- Rewrite LHS as sum over `s₁ = (range (n+1)).biUnion antidiagonal`
  have hbi : ∑ k ∈ Finset.range (n + 1), ∑ x ∈ Finset.antidiagonal k, F x =
      ∑ x ∈ (Finset.range (n + 1)).biUnion Finset.antidiagonal, F x := by
    rw [Finset.sum_biUnion]
    intro k₁ _ k₂ _ hne
    change Disjoint (Finset.antidiagonal k₁) (Finset.antidiagonal k₂)
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_antidiagonal] at hp1 hp2
    exact hne (hp1.symm.trans hp2)
  have hprod : ∑ i ∈ Finset.range (y.1 + 1), ∑ j ∈ Finset.range (y.2 + 1), F (i, j) =
      ∑ x ∈ Finset.range (y.1 + 1) ×ˢ Finset.range (y.2 + 1), F x :=
    (Finset.sum_product _ _ _).symm
  change (∑ k ∈ Finset.range (n + 1), ∑ x ∈ Finset.antidiagonal k, F x) =
    ∑ i ∈ Finset.range (y.1 + 1), ∑ j ∈ Finset.range (y.2 + 1), F (i, j)
  rw [hbi, hprod]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [Finset.mem_biUnion]
    exact ⟨p.1 + p.2, Finset.mem_range.mpr (by omega), Finset.mem_antidiagonal.mpr rfl⟩
  · intro p _ hp
    apply hzero p
    intro ⟨h1', h2'⟩
    exact hp (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩)

theorem aeval_mul_evalPS7_solvedPS {P : MvPolynomial (Fin 8) K}
    (h0 : eval 0 P = 0) (hA : eval 0 (pderiv 7 P) ≠ 0)
    {u : Fin 7 → PS 11 K} (hu : ∀ i, PowerSeries.constantCoeff (u i) = 0) :
    aeval u (down7 (pderiv 7 P)) * evalPS7 (solvedPS P) u = -aeval u (down7 (zs 7 P)) := by
  rw [← evalPS7_dilate7 hu, ← evalPS7_dilate7 hu, ← evalPS7_neg,
    ← evalPS7_mul hu (fun k => by rw [coeff_dilate7]; exact homogeneousComponent_isHomogeneous k _)
      (isFormalRule_solvedPS h0 hA).2,
    dilate7_mul_solvedPS hA]

/-! ## Formal pair tops and consistency (Lemma 90.3 (1)) -/

/-- The 7 raw linear variables `ε · z_{loIdx c i}` of lower cube `c` in `PS 11 K`. -/
def lowPS (c : Fin 4) : Fin 7 → PS 11 K :=
  fun i => PowerSeries.X * PowerSeries.C (X (loIdx c i))

theorem constantCoeff_lowPS (c : Fin 4) (i : Fin 7) :
    PowerSeries.constantCoeff (lowPS (K := K) c i) = 0 := by
  simp [lowPS]

/-- The 7 arguments of upper cube `l` for a lower formal rule `f_lo`. -/
def upPS (f_lo : PS 7 K) (l : Fin 4) : Fin 7 → PS 11 K :=
  ![PowerSeries.X * PowerSeries.C (X (upIdx l 0)),
    PowerSeries.X * PowerSeries.C (X (upIdx l 1)),
    PowerSeries.X * PowerSeries.C (X (upIdx l 2)),
    PowerSeries.X * PowerSeries.C (X (upIdx l 3)),
    evalPS7 f_lo (lowPS (upperLow l 0)),
    evalPS7 f_lo (lowPS (upperLow l 1)),
    evalPS7 f_lo (lowPS (upperLow l 2))]

theorem constantCoeff_evalPS7 {f : PS 7 K} (hf0 : PowerSeries.constantCoeff f = 0)
    (u : Fin 7 → PS 11 K) : PowerSeries.constantCoeff (evalPS7 f u) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, evalPS7, PowerSeries.coeff_mk]
  simp [PowerSeries.coeff_zero_eq_constantCoeff, hf0]

theorem constantCoeff_upPS {f_lo : PS 7 K} (hf0 : PowerSeries.constantCoeff f_lo = 0)
    (l : Fin 4) (i : Fin 7) : PowerSeries.constantCoeff (upPS f_lo l i) = 0 := by
  fin_cases i <;> simp [upPS, constantCoeff_evalPS7 hf0]

/-- Top `l` of the formal pair `(f_lo, f_up)` in `PS 11 K`. -/
def topPS (f_lo f_up : PS 7 K) (l : Fin 4) : PS 11 K :=
  evalPS7 f_up (upPS f_lo l)

/-- **Formal pair consistency**: the four formal tops agree in `PS 11 K`. -/
def FormalPairCons (f_lo f_up : PS 7 K) : Prop :=
  ∀ i j : Fin 4, topPS f_lo f_up i = topPS f_lo f_up j

/-- Helper: constant level-frame base vector in `Fin 11 → K` for `(a₀, a₁, a₂)`. -/
private def levelBase11 (a₀ a₁ a₂ : K) : Fin 11 → K :=
  ![a₀, a₁, a₁, a₁, a₁, a₂, a₂, a₂, a₂, a₂, a₂]

/-- The 11 deformed data `base_k + ε · X_k` in `PS 11 K`. -/
private def levelDataPS (a₀ a₁ a₂ : K) : Fin 11 → PS 11 K :=
  fun k => PowerSeries.C (C (levelBase11 a₀ a₁ a₂ k)) + PowerSeries.X * PowerSeries.C (X k)

/-- **Lemma 90.3 (1)**: at a regular level datum `(a₀, a₁, a₂)` of a multiaffine GA rule `R`,
the translated pair `(solvedPS Plo, solvedPS Pup)` is a consistent formal pair. -/
theorem formalPairCons_of_levelDatum [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (hGA : GenericAgree (evalP R))
    {a₀ a₁ a₂ a₃ a₄ : K}
    (hlo : slope (evalP R) (loPt a₀ a₁ a₂ 0) ≠ 0) (h₃ : a₃ = solve (evalP R) (loPt a₀ a₁ a₂ 0))
    (hup : slope (evalP R) (loPt a₁ a₂ a₃ 0) ≠ 0) (h₄ : a₄ = solve (evalP R) (loPt a₁ a₂ a₃ 0)) :
    FormalPairCons (solvedPS (trAt (loPt a₀ a₁ a₂ a₃) R))
      (solvedPS (trAt (loPt a₁ a₂ a₃ a₄) R)) := by
  set Plo := trAt (loPt a₀ a₁ a₂ a₃) R
  set Pup := trAt (loPt a₁ a₂ a₃ a₄) R
  have hPloMA : PolyMA Plo := polyMA_trAt _ R
  have hPupMA : PolyMA Pup := polyMA_trAt _ R
  have hRlo0 : eval (loPt a₀ a₁ a₂ a₃) R = 0 := by
    rw [h₃]; exact eval_loPt_solve hR hlo
  have hRup0 : eval (loPt a₁ a₂ a₃ a₄) R = 0 := by
    rw [h₄]; exact eval_loPt_solve hR hup
  have hPlo0 : eval 0 Plo = 0 := by
    change eval (fun _ => (0 : K)) (trAt _ R) = 0; rw [eval_zero_trAt hR]; exact hRlo0
  have hPup0 : eval 0 Pup = 0 := by
    change eval (fun _ => (0 : K)) (trAt _ R) = 0; rw [eval_zero_trAt hR]; exact hRup0
  have hPloA : eval 0 (pderiv 7 Plo) ≠ 0 := by
    have := grad_trAt_zero hR (loPt a₀ a₁ a₂ a₃) 7
    unfold O2Thm5Segre.grad at this
    change eval (fun _ => (0 : K)) (pderiv 7 (trAt _ R)) ≠ 0
    rw [this]
    have h7 : eval (loPt a₀ a₁ a₂ a₃) (pderiv 7 R) = eval ![a₀, a₁, a₂, a₃] (levelPivot R) := by
      have hl : loPt a₀ a₁ a₂ a₃ = ![a₀, a₁, a₂, a₃] ∘ levelMap := by
        funext i; fin_cases i <;> simp [loPt, levelMap]
      have hp7 : rename levelMap (pderiv 7 R) = levelPivot R := by
        rw [levelPivot, levelPoly, pderiv_rename_sum, Finset.sum_eq_single (7 : Fin 8)]
        · simp [levelMap]
        · intro b _ hb; rw [ite_eq_right_iff]; intro h; exfalso; revert hb h; fin_cases b <;> decide
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← hp7, eval_rename, hl]
    rw [h7, eval_levelPivot_indep hR, ← slope_evalP_loPt hR]; exact hlo
  have hPupA : eval 0 (pderiv 7 Pup) ≠ 0 := by
    have := grad_trAt_zero hR (loPt a₁ a₂ a₃ a₄) 7
    unfold O2Thm5Segre.grad at this
    change eval (fun _ => (0 : K)) (pderiv 7 (trAt _ R)) ≠ 0
    rw [this]
    have h7 : eval (loPt a₁ a₂ a₃ a₄) (pderiv 7 R) = eval ![a₁, a₂, a₃, a₄] (levelPivot R) := by
      have hl : loPt a₁ a₂ a₃ a₄ = ![a₁, a₂, a₃, a₄] ∘ levelMap := by
        funext i; fin_cases i <;> simp [loPt, levelMap]
      have hp7 : rename levelMap (pderiv 7 R) = levelPivot R := by
        rw [levelPivot, levelPoly, pderiv_rename_sum, Finset.sum_eq_single (7 : Fin 8)]
        · simp [levelMap]
        · intro b _ hb; rw [ite_eq_right_iff]; intro h; exfalso; revert hb h; fin_cases b <;> decide
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← hp7, eval_rename, hl]
    rw [h7, eval_levelPivot_indep hR, ← slope_evalP_loPt hR]; exact hup
  -- Relate `aeval (x₀ + u) R` to `aeval u (trAt x₀ R)` in `PS 11 K`
  have haeval_shift : ∀ (x₀ : Fin 8 → K) (u : Fin 8 → PS 11 K),
      aeval (fun v => PowerSeries.C (C (x₀ v)) + u v) R = aeval u (trAt x₀ R) := by
    intro x₀ u
    rw [trAt_eq_shiftAlg hR, shiftAlg]
    have hcomp : (aeval u).comp (aeval fun v : Fin 8 => X v + C (x₀ v)) =
        aeval (fun v => PowerSeries.C (C (x₀ v)) + u v) := by
      apply MvPolynomial.algHom_ext
      intro v
      simp only [AlgHom.comp_apply, aeval_X, map_add, algHom_C]
      have hC : algebraMap K (PS 11 K) (x₀ v) = PowerSeries.C (C (x₀ v)) := by
        rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 11) K) (PS 11 K),
          PowerSeries.algebraMap_eq, algebraMap_eq]
      rw [hC, add_comm]
    exact (AlgHom.congr_fun hcomp R).symm
  -- Helper: for `P = X 7 * up7 A + up7 B`, `aeval (u_with_t) P = t * aeval u A + aeval u B`.
  have haeval_aff7 : ∀ (P : MvPolynomial (Fin 8) K), PolyMA P →
      ∀ (u : Fin 7 → PS 11 K) (t : PS 11 K),
        aeval ![u 0, u 1, u 2, u 3, u 4, u 5, u 6, t] P =
          t * aeval u (down7 (pderiv 7 P)) + aeval u (down7 (zs 7 P)) := by
    intro P hPMA u t
    have h := (aff_of_degreeOf_le (hPMA 7)).eq
    have hPeq : P = X 7 * up7 (down7 (pderiv 7 P)) + up7 (down7 (zs 7 P)) := by
      rw [up7_down7_of_notMem h.2, up7_down7_of_notMem (notMem_vars_zs_self 7 P)]
      exact h.1
    conv_lhs => rw [hPeq]
    rw [map_add, map_mul, aeval_X]
    have hup : ∀ q : MvPolynomial (Fin 7) K,
        aeval ![u 0, u 1, u 2, u 3, u 4, u 5, u 6, t] (up7 q) = aeval u q := fun q => by
      rw [up7, aeval_rename]
      congr 2; funext i; fin_cases i <;> rfl
    rw [hup, hup]; rfl
  -- Set up `z` and `y` in `PS 11 K` for `family_cross_dom`
  set z : Fin 11 → PS 11 K := levelDataPS a₀ a₁ a₂
  set y : Fin 4 → PS 11 K := fun c =>
    PowerSeries.C (C a₃) + evalPS7 (solvedPS Plo) (lowPS c)
  have hloBR : ∀ c : Fin 4,
      loBR R z c = -PowerSeries.C (C a₃) * aeval (lowPS c) (down7 (pderiv 7 Plo)) +
        aeval (lowPS c) (down7 (zs 7 Plo)) := by
    intro c
    unfold loBR
    have hpt : loPtR z c 0 = fun v =>
        PowerSeries.C (C (loPt a₀ a₁ a₂ a₃ v)) +
          (![lowPS c 0, lowPS c 1, lowPS c 2, lowPS c 3, lowPS c 4, lowPS c 5, lowPS c 6,
            -PowerSeries.C (C a₃)] : Fin 8 → PS 11 K) v := by
      funext v; fin_cases c <;> fin_cases v <;>
        simp [loPtR, loPt, z, levelDataPS, levelBase11, lowPS, loIdx]
    rw [hpt, haeval_shift, haeval_aff7 Plo hPloMA]
  have hloAR : ∀ c : Fin 4, loAR R z c = aeval (lowPS c) (down7 (pderiv 7 Plo)) := by
    intro c
    unfold loAR
    have hpt1 : loPtR z c 1 = fun v =>
        PowerSeries.C (C (loPt a₀ a₁ a₂ a₃ v)) +
          (![lowPS c 0, lowPS c 1, lowPS c 2, lowPS c 3, lowPS c 4, lowPS c 5, lowPS c 6,
            1 - PowerSeries.C (C a₃)] : Fin 8 → PS 11 K) v := by
      funext v; fin_cases c <;> fin_cases v <;>
        simp [loPtR, loPt, z, levelDataPS, levelBase11, lowPS, loIdx]
    rw [hpt1, haeval_shift, haeval_aff7 Plo hPloMA, hloBR c]
    ring
  have hy : ∀ c : Fin 4, loBR R z c = -(y c * loAR R z c) := by
    intro c
    rw [hloBR c, hloAR c]
    have hmul := aeval_mul_evalPS7_solvedPS hPlo0 hPloA (constantCoeff_lowPS c)
    dsimp only [y]
    linear_combination hmul
  have hA_ne : ∀ c : Fin 4, loAR R z c ≠ 0 := by
    intro c h0'
    rw [hloAR c] at h0'
    have hc := congrArg PowerSeries.constantCoeff h0'
    have hcc : PowerSeries.constantCoeff (aeval (lowPS c) (down7 (pderiv 7 Plo))) =
        C (MvPolynomial.eval 0 (pderiv 7 Plo)) := by
      rw [← evalPS7_dilate7 (constantCoeff_lowPS c), ← PowerSeries.coeff_zero_eq_constantCoeff,
        evalPS7, PowerSeries.coeff_mk, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_zero_eq_constantCoeff,
        constantCoeff_dilate7, algHom_C, eval_down7_zero]
      rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 11) K) (PS 11 K),
        PowerSeries.algebraMap_eq, algebraMap_eq, PowerSeries.constantCoeff_C]
    rw [hcc, map_zero] at hc
    exact hPloA (C_eq_zero.mp hc)
  -- Apply `family_cross_dom`!
  intro i j
  have hcross := family_cross_dom hR hGA hy hA_ne i j
  have hupPtY_eq : ∀ (f_lo : PS 7 K) (l : Fin 4) (t : PS 11 K),
      upPtY z (fun c => PowerSeries.C (C a₃) + evalPS7 f_lo (lowPS c)) l t = fun v =>
        PowerSeries.C (C (loPt a₁ a₂ a₃ a₄ v)) +
          (![upPS f_lo l 0, upPS f_lo l 1, upPS f_lo l 2, upPS f_lo l 3,
            upPS f_lo l 4, upPS f_lo l 5, upPS f_lo l 6, t - PowerSeries.C (C a₄)] : Fin 8 → PS 11 K) v := by
    intro f_lo l t
    funext v; fin_cases l <;> fin_cases v <;>
      simp [upPtY, loPt, z, levelDataPS, levelBase11, upPS, upIdx, upperLow]
  have hupB : ∀ l : Fin 4,
      aeval (upPtY z y l 0) R =
        -PowerSeries.C (C a₄) * aeval (upPS (solvedPS Plo) l) (down7 (pderiv 7 Pup)) +
          aeval (upPS (solvedPS Plo) l) (down7 (zs 7 Pup)) := by
    intro l
    have hpt := hupPtY_eq (solvedPS Plo) l 0
    rw [zero_sub] at hpt
    rw [hpt, haeval_shift, haeval_aff7 Pup hPupMA]
  have hupA : ∀ l : Fin 4,
      aeval (upPtY z y l 1) R - aeval (upPtY z y l 0) R =
        aeval (upPS (solvedPS Plo) l) (down7 (pderiv 7 Pup)) := by
    intro l
    rw [hupPtY_eq (solvedPS Plo) l 1, haeval_shift, haeval_aff7 Pup hPupMA, hupB l]
    ring
  rw [hupA i, hupA j, hupB i, hupB j] at hcross
  have htop : ∀ l : Fin 4,
      aeval (upPS (solvedPS Plo) l) (down7 (pderiv 7 Pup)) *
        topPS (solvedPS Plo) (solvedPS Pup) l =
        -aeval (upPS (solvedPS Plo) l) (down7 (zs 7 Pup)) := fun l =>
    aeval_mul_evalPS7_solvedPS hPup0 hPupA
      (constantCoeff_upPS (isFormalRule_solvedPS hPlo0 hPloA).1 l)
  have hupA_ne : ∀ l : Fin 4,
      aeval (upPS (solvedPS Plo) l) (down7 (pderiv 7 Pup)) ≠ 0 := by
    intro l h0'
    have hc := congrArg PowerSeries.constantCoeff h0'
    have hcc : PowerSeries.constantCoeff
        (aeval (upPS (solvedPS Plo) l) (down7 (pderiv 7 Pup))) = C (eval 0 (pderiv 7 Pup)) := by
      rw [← evalPS7_dilate7 (constantCoeff_upPS (isFormalRule_solvedPS hPlo0 hPloA).1 l),
        ← PowerSeries.coeff_zero_eq_constantCoeff, evalPS7, PowerSeries.coeff_mk,
        Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_zero_eq_constantCoeff,
        constantCoeff_dilate7, algHom_C, eval_down7_zero]
      rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 11) K) (PS 11 K),
        PowerSeries.algebraMap_eq, algebraMap_eq, PowerSeries.constantCoeff_C]
    rw [hcc, map_zero] at hc
    exact hPupA (C_eq_zero.mp hc)
  have hdiff : aeval (upPS (solvedPS Plo) i) (down7 (pderiv 7 Pup)) *
      aeval (upPS (solvedPS Plo) j) (down7 (pderiv 7 Pup)) *
      (topPS (solvedPS Plo) (solvedPS Pup) i - topPS (solvedPS Plo) (solvedPS Pup) j) = 0 := by
    linear_combination aeval (upPS (solvedPS Plo) j) (down7 (pderiv 7 Pup)) * htop i -
      aeval (upPS (solvedPS Plo) i) (down7 (pderiv 7 Pup)) * htop j - hcross
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left
    (mul_ne_zero (hupA_ne i) (hupA_ne j)))

/-! ## Lemma 90.1: first deviation for formal pairs -/

/-- The linear lower value `ℓ(low_c)` in `MvPolynomial (Fin 11) K`. -/
def linLow (ℓ : MvPolynomial (Fin 7) K) (c : Fin 4) : MvPolynomial (Fin 11) K :=
  aeval (fun i : Fin 7 => (X (loIdx c i) : MvPolynomial (Fin 11) K)) ℓ

/-- The 7 linear upper arguments `up_l` in `MvPolynomial (Fin 11) K`. -/
def upLin (ℓ : MvPolynomial (Fin 7) K) (l : Fin 4) : Fin 7 → MvPolynomial (Fin 11) K :=
  ![X (upIdx l 0), X (upIdx l 1), X (upIdx l 2), X (upIdx l 3),
    linLow ℓ (upperLow l 0), linLow ℓ (upperLow l 1), linLow ℓ (upperLow l 2)]

/-- The formal pair linear operator `E_l(Q, Q') = Q'(up_l) + ∑_{s=4,5,6} h_s · Q(low_{l,s})`. -/
def pairLinOp (ℓ : MvPolynomial (Fin 7) K) (h : Fin 7 → K)
    (Q Q' : MvPolynomial (Fin 7) K) (l : Fin 4) : MvPolynomial (Fin 11) K :=
  aeval (upLin ℓ l) Q' +
    C (h 4) * aeval (fun i : Fin 7 => (X (loIdx (upperLow l 0) i) : MvPolynomial (Fin 11) K)) Q +
    C (h 5) * aeval (fun i : Fin 7 => (X (loIdx (upperLow l 1) i) : MvPolynomial (Fin 11) K)) Q +
    C (h 6) * aeval (fun i : Fin 7 => (X (loIdx (upperLow l 2) i) : MvPolynomial (Fin 11) K)) Q

/-- Helper: `coeff 1 (evalPS7 f (lowPS c)) = linLow (coeff 1 f) c`. -/
theorem coeff_one_evalPS7_lowPS {f : PS 7 K} (hf : IsFormalRule f) (c : Fin 4) :
    PowerSeries.coeff 1 (evalPS7 f (lowPS c)) = linLow (PowerSeries.coeff 1 f) c := by
  simp only [evalPS7, PowerSeries.coeff_mk]
  rw [Finset.sum_range_succ, Finset.sum_range_one, PowerSeries.coeff_zero_eq_constantCoeff,
    hf.1, map_zero, map_zero, zero_add]
  have h1 : aeval (lowPS c) (PowerSeries.coeff 1 f) =
      PowerSeries.X * PowerSeries.C (linLow (PowerSeries.coeff 1 f) c) := by
    have hhom := hf.2 1
    rw [(PowerSeries.coeff 1 f).as_sum, map_sum, linLow, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdeg : ∑ i : Fin 7, d i = 1 := by
      have := hhom (mem_support_iff.mp hd)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at this
      simpa using this
    rw [monomial_eq, map_mul, map_mul, algHom_C, algHom_C,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, map_prod]
    have hC : (algebraMap K (PS 11 K)) ((PowerSeries.coeff 1 f).coeff d) =
        PowerSeries.C (C ((PowerSeries.coeff 1 f).coeff d)) := by
      rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 11) K) (PS 11 K),
        PowerSeries.algebraMap_eq, algebraMap_eq]
    rw [hC, map_mul, map_prod]
    have hterm : ∀ i : Fin 7, aeval (lowPS (K := K) c) ((X i : MvPolynomial (Fin 7) K) ^ d i) =
        PowerSeries.X ^ d i * PowerSeries.C (X (loIdx c i) ^ d i) := fun i => by
      rw [map_pow, aeval_X, lowPS, mul_pow, map_pow]
    have hterm2 : ∀ i : Fin 7,
        aeval (fun i : Fin 7 => (X (loIdx c i) : MvPolynomial (Fin 11) K))
          ((X i : MvPolynomial (Fin 7) K) ^ d i) = X (loIdx c i) ^ d i := fun i => by
      rw [map_pow, aeval_X]
    simp_rw [hterm, hterm2, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg, pow_one,
      algebraMap_eq]
    ring
  rw [h1, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_C]

/-- Helper: `coeff n (aeval u p)` for homogeneous `p` of degree `n` depends only on `coeff 1 (u i)`. -/
theorem coeff_aeval_homogeneous_eq {u : Fin 7 → PS 11 K}
    (hu : ∀ i, PowerSeries.constantCoeff (u i) = 0) {p : MvPolynomial (Fin 7) K} {n : ℕ}
    (hp : p.IsHomogeneous n) :
    PowerSeries.coeff n (aeval u p) = aeval (fun i => PowerSeries.coeff 1 (u i)) p := by
  have hdvd : ∀ i, ∃ v : PS 11 K, u i = PowerSeries.X * v ∧
      PowerSeries.constantCoeff v = PowerSeries.coeff 1 (u i) := fun i => by
    obtain ⟨v, hv⟩ := PowerSeries.X_dvd_iff.mpr (hu i)
    refine ⟨v, hv, ?_⟩
    have := congrArg (PowerSeries.coeff 1) hv
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff] at this
    exact this.symm
  choose v hv hv0 using hdvd
  rw [p.as_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i : Fin 7, d i = n := by
    have := hp (mem_support_iff.mp hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at this
    simpa using this
  rw [monomial_eq, map_mul (aeval u), map_mul (aeval _), algHom_C, algHom_C,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, map_prod]
  have hC : (algebraMap K (PS 11 K)) (p.coeff d) = PowerSeries.C (C (p.coeff d)) := by
    rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 11) K) (PS 11 K),
      PowerSeries.algebraMap_eq, algebraMap_eq]
  rw [hC]
  have hterm : ∀ i : Fin 7, aeval u ((X i : MvPolynomial (Fin 7) K) ^ d i) =
      PowerSeries.X ^ d i * v i ^ d i := fun i => by
    rw [map_pow, aeval_X, hv i, mul_pow]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  rw [← mul_assoc, mul_comm (PowerSeries.C _), mul_assoc, PowerSeries.coeff_X_pow_mul',
    ite_eq_left_iff.mpr (fun h => absurd le_rfl h), Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_C, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, hv0 i, map_pow, aeval_X]

private theorem coeff_prod_pow_eq_of_agree {v v' : Fin 7 → PS 11 K} {d : Fin 7 →₀ ℕ} {M : ℕ}
    (hvv : ∀ i, ∀ m < M, PowerSeries.coeff m (v i) = PowerSeries.coeff m (v' i))
    (s : Finset (Fin 7)) :
    ∀ m < M, PowerSeries.coeff m (∏ i ∈ s, v i ^ d i) = PowerSeries.coeff m (∏ i ∈ s, v' i ^ d i) := by
  have hpow_eq : ∀ (i : Fin 7) (e m : ℕ), m < M →
      PowerSeries.coeff m (v i ^ e) = PowerSeries.coeff m (v' i ^ e) := by
    intro i e
    induction e with
    | zero => intro m _; simp
    | succ e ih =>
      intro m hm
      rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := Finset.mem_antidiagonal.mp hx
      rw [ih x.1 (by omega), hvv i x.2 (by omega)]
  induction s using Finset.induction_on with
  | empty => intro m _; simp
  | insert a s ha ih =>
    intro m hm
    rw [Finset.prod_insert ha, Finset.prod_insert ha, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := Finset.mem_antidiagonal.mp hx
    rw [hpow_eq a (d a) x.1 (by omega), ih x.2 (by omega)]

/-- Helper: if `u, u'` have zero constant terms and agree in degrees `< n` (`n ≥ 2`), then for any
homogeneous `p` of degree `k` with `2 ≤ k < n`, `coeff n (aeval u p) = coeff n (aeval u' p)`. -/
theorem coeff_aeval_homogeneous_eq_of_agree {u u' : Fin 7 → PS 11 K}
    (hu : ∀ i, PowerSeries.constantCoeff (u i) = 0)
    (hu' : ∀ i, PowerSeries.constantCoeff (u' i) = 0)
    {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n)
    (hagree : ∀ i d, d < n → PowerSeries.coeff d (u i) = PowerSeries.coeff d (u' i))
    {p : MvPolynomial (Fin 7) K} (hp : p.IsHomogeneous k) :
    PowerSeries.coeff n (aeval u p) = PowerSeries.coeff n (aeval u' p) := by
  have hv_ex : ∀ i, ∃ v v' : PS 11 K, u i = PowerSeries.X * v ∧ u' i = PowerSeries.X * v' ∧
      ∀ d < n - 1, PowerSeries.coeff d v = PowerSeries.coeff d v' := fun i => by
    obtain ⟨v, hv⟩ := PowerSeries.X_dvd_iff.mpr (hu i)
    obtain ⟨v', hv'⟩ := PowerSeries.X_dvd_iff.mpr (hu' i)
    refine ⟨v, v', hv, hv', fun d hd => ?_⟩
    have h1 := congrArg (PowerSeries.coeff (d + 1)) hv
    have h2 := congrArg (PowerSeries.coeff (d + 1)) hv'
    rw [PowerSeries.coeff_succ_X_mul] at h1 h2
    rw [← h1, ← h2, hagree i (d + 1) (by omega)]
  choose v v' hv hv' hvv using hv_ex
  rw [p.as_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i : Fin 7, d i = k := by
    have := hp (mem_support_iff.mp hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at this
    simpa using this
  rw [monomial_eq, map_mul (aeval u), map_mul (aeval u'), algHom_C, algHom_C,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, map_prod]
  have hC : (algebraMap K (PS 11 K)) (p.coeff d) = PowerSeries.C (C (p.coeff d)) := by
    rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 11) K) (PS 11 K),
      PowerSeries.algebraMap_eq, algebraMap_eq]
  rw [hC]
  have ht1 : ∀ i : Fin 7, aeval u ((X i : MvPolynomial (Fin 7) K) ^ d i) =
      PowerSeries.X ^ d i * v i ^ d i := fun i => by rw [map_pow, aeval_X, hv i, mul_pow]
  have ht2 : ∀ i : Fin 7, aeval u' ((X i : MvPolynomial (Fin 7) K) ^ d i) =
      PowerSeries.X ^ d i * v' i ^ d i := fun i => by rw [map_pow, aeval_X, hv' i, mul_pow]
  simp_rw [ht1, ht2, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  have hmc : ∀ s : PS 11 K,
      PowerSeries.C (C (p.coeff d)) * (PowerSeries.X ^ k * s) =
        PowerSeries.X ^ k * (PowerSeries.C (C (p.coeff d)) * s) := fun s => by
    rw [← mul_assoc, mul_comm (PowerSeries.C _), mul_assoc]
  rw [hmc, hmc, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul',
    ite_eq_left_iff.mpr (fun h => absurd (le_of_lt hkn) h),
    ite_eq_left_iff.mpr (fun h => absurd (le_of_lt hkn) h),
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  exact congrArg (C (p.coeff d) * ·) (coeff_prod_pow_eq_of_agree hvv Finset.univ (n - k) (by omega))

/-- **Lemma 90.1 (first deviation for formal pairs)**: if `(f_lo, f_up)` and `(F_lo, F_up)` are
formal rules that agree in degrees `< n` (`n ≥ 2`), with linear parts `ℓ = (f_lo)_1` and
`(f_up)_1 = ∑ h_v X_v`, then for every `l : Fin 4`:
`coeff n (topPS f_lo f_up l) - coeff n (topPS F_lo F_up l) = pairLinOp ℓ h (f_lo_n - F_lo_n) (f_up_n - F_up_n) l`. -/
theorem first_deviation {f_lo f_up F_lo F_up : PS 7 K}
    (hfl : IsFormalRule f_lo) (hfu : IsFormalRule f_up)
    (hFl : IsFormalRule F_lo) (hFu : IsFormalRule F_up)
    {n : ℕ} (hn : 2 ≤ n)
    (hlo_ag : ∀ k < n, PowerSeries.coeff k f_lo = PowerSeries.coeff k F_lo)
    (hup_ag : ∀ k < n, PowerSeries.coeff k f_up = PowerSeries.coeff k F_up)
    {h : Fin 7 → K} (hh : PowerSeries.coeff 1 f_up = ∑ v : Fin 7, C (h v) * X v)
    (l : Fin 4) :
    PowerSeries.coeff n (topPS f_lo f_up l) - PowerSeries.coeff n (topPS F_lo F_up l) =
      pairLinOp (PowerSeries.coeff 1 f_lo) h
        (PowerSeries.coeff n f_lo - PowerSeries.coeff n F_lo)
        (PowerSeries.coeff n f_up - PowerSeries.coeff n F_up) l := by
  -- First, `upPS f_lo l` and `upPS F_lo l` agree in degrees `< n`, and at degree `n` differ on
  -- slots `4, 5, 6` by `(f_lo_n - F_lo_n)(low_{l,s})`.
  have hlow_diff : ∀ c : Fin 4, ∀ d < n,
      PowerSeries.coeff d (evalPS7 f_lo (lowPS c)) =
        PowerSeries.coeff d (evalPS7 F_lo (lowPS c)) := fun c d hd => by
    simp only [evalPS7, PowerSeries.coeff_mk]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hlo_ag k (by rw [Finset.mem_range] at hk; omega)]
  have hlow_n : ∀ c : Fin 4,
      PowerSeries.coeff n (evalPS7 f_lo (lowPS c)) -
        PowerSeries.coeff n (evalPS7 F_lo (lowPS c)) =
      aeval (fun i : Fin 7 => (X (loIdx c i) : MvPolynomial (Fin 11) K))
        (PowerSeries.coeff n f_lo - PowerSeries.coeff n F_lo) := fun c => by
    simp only [evalPS7, PowerSeries.coeff_mk, Finset.sum_range_succ]
    have hsum : ∑ k ∈ Finset.range n, PowerSeries.coeff n (aeval (lowPS (K := K) c) (PowerSeries.coeff k f_lo)) =
        ∑ k ∈ Finset.range n, PowerSeries.coeff n (aeval (lowPS (K := K) c) (PowerSeries.coeff k F_lo)) :=
      Finset.sum_congr rfl fun k hk => by rw [hlo_ag k (Finset.mem_range.mp hk)]
    rw [hsum, add_sub_add_left_eq_sub,
      coeff_aeval_homogeneous_eq (constantCoeff_lowPS c) (hfl.2 n),
      coeff_aeval_homogeneous_eq (constantCoeff_lowPS c) (hFl.2 n), map_sub]
    have hc1 : (fun i : Fin 7 => PowerSeries.coeff 1 (lowPS (K := K) c i)) =
        fun i : Fin 7 => (X (loIdx c i) : MvPolynomial (Fin 11) K) := by
      funext i; simp [lowPS]
    rw [hc1]
  have hup_ag_d : ∀ i d, d < n →
      PowerSeries.coeff d (upPS f_lo l i) = PowerSeries.coeff d (upPS F_lo l i) := by
    intro i d hd
    fin_cases i <;> simp [upPS, hlow_diff _ d hd]
  have hup_c1 : (fun i : Fin 7 => PowerSeries.coeff 1 (upPS f_lo l i)) =
      upLin (PowerSeries.coeff 1 f_lo) l := by
    funext i
    fin_cases i <;> simp [upPS, upLin, coeff_one_evalPS7_lowPS hfl]
  have hup_c1' : (fun i : Fin 7 => PowerSeries.coeff 1 (upPS F_lo l i)) =
      upLin (PowerSeries.coeff 1 f_lo) l := by
    funext i
    rw [← hup_ag_d i 1 (by omega)]
    exact congrFun hup_c1 i
  -- Now expand `coeff n (topPS f_lo f_up l) - coeff n (topPS F_lo F_up l)`
  simp only [topPS, evalPS7, PowerSeries.coeff_mk, Finset.sum_range_succ]
  -- Split `range n` into `k = 0`, `k = 1`, and `2 ≤ k < n`:
  have h0_eq : PowerSeries.coeff n (aeval (upPS f_lo l) (PowerSeries.coeff 0 f_up)) = 0 ∧
      PowerSeries.coeff n (aeval (upPS F_lo l) (PowerSeries.coeff 0 F_up)) = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, hfu.1, hFu.1]; simp
  have hmid : ∑ k ∈ Finset.range n,
        PowerSeries.coeff n (aeval (upPS f_lo l) (PowerSeries.coeff k f_up)) -
      ∑ k ∈ Finset.range n,
        PowerSeries.coeff n (aeval (upPS F_lo l) (PowerSeries.coeff k F_up)) =
      PowerSeries.coeff n (aeval (upPS f_lo l) (PowerSeries.coeff 1 f_up)) -
        PowerSeries.coeff n (aeval (upPS F_lo l) (PowerSeries.coeff 1 F_up)) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single 1]
    · intro k hk hkne
      have hklt : k < n := Finset.mem_range.mp hk
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [h0_eq.1, h0_eq.2, sub_self]
      · have hk2 : 2 ≤ k := by omega
        rw [hup_ag k hklt,
          coeff_aeval_homogeneous_eq_of_agree (constantCoeff_upPS hfl.1 l)
            (constantCoeff_upPS hFl.1 l) hk2 hklt hup_ag_d (hFu.2 k),
          sub_self]
    · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1
  have h1_diff : PowerSeries.coeff n (aeval (upPS f_lo l) (PowerSeries.coeff 1 f_up)) -
      PowerSeries.coeff n (aeval (upPS F_lo l) (PowerSeries.coeff 1 F_up)) =
      C (h 4) * aeval (fun i => X (loIdx (upperLow l 0) i))
        (PowerSeries.coeff n f_lo - PowerSeries.coeff n F_lo) +
      C (h 5) * aeval (fun i => X (loIdx (upperLow l 1) i))
        (PowerSeries.coeff n f_lo - PowerSeries.coeff n F_lo) +
      C (h 6) * aeval (fun i => X (loIdx (upperLow l 2) i))
        (PowerSeries.coeff n f_lo - PowerSeries.coeff n F_lo) := by
    rw [← hup_ag 1 (by omega), hh, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib,
      Fin.sum_univ_seven]
    have hterm : ∀ v : Fin 7,
        PowerSeries.coeff n (aeval (upPS f_lo l) (C (h v) * X v)) -
          PowerSeries.coeff n (aeval (upPS F_lo l) (C (h v) * X v)) =
        C (h v) * (PowerSeries.coeff n (upPS f_lo l v) - PowerSeries.coeff n (upPS F_lo l v)) := fun v => by
      rw [map_mul (aeval (upPS f_lo l)), map_mul (aeval (upPS F_lo l)), algHom_C, algHom_C,
        aeval_X, aeval_X]
      have hC : (algebraMap K (PS 11 K)) (h v) = PowerSeries.C (C (h v)) := by
        rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 11) K) (PS 11 K),
          PowerSeries.algebraMap_eq, algebraMap_eq]
      rw [hC, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, mul_sub]
    simp_rw [hterm]
    simp only [upPS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val, sub_self, mul_zero, zero_add]
    rw [hlow_n (upperLow l 0), hlow_n (upperLow l 1), hlow_n (upperLow l 2)]
  have hn_diff : PowerSeries.coeff n (aeval (upPS f_lo l) (PowerSeries.coeff n f_up)) -
      PowerSeries.coeff n (aeval (upPS F_lo l) (PowerSeries.coeff n F_up)) =
      aeval (upLin (PowerSeries.coeff 1 f_lo) l)
        (PowerSeries.coeff n f_up - PowerSeries.coeff n F_up) := by
    rw [coeff_aeval_homogeneous_eq (constantCoeff_upPS hfl.1 l) (hfu.2 n),
      coeff_aeval_homogeneous_eq (constantCoeff_upPS hFl.1 l) (hFu.2 n),
      hup_c1, hup_c1', map_sub]
  unfold pairLinOp
  linear_combination hmid + h1_diff + hn_diff

/-! ## Lemma 90.3 (3): compatibility degree bounds -/

/-- Restrict a polynomial in `Fin 7` to the variables in `F : Finset (Fin 7)` by setting
`X_v ↦ 0` for `v ∉ F`. -/
def restrictF (F : Finset (Fin 7)) : MvPolynomial (Fin 7) K →ₐ[K] MvPolynomial (Fin 7) K :=
  aeval fun i => if i ∈ F then X i else 0

/-- Restrict a power series in `PS 7 K` coefficientwise to `F`. -/
def psRestrictF (F : Finset (Fin 7)) (f : PS 7 K) : PS 7 K :=
  PowerSeries.mk fun n => restrictF F (PowerSeries.coeff n f)

theorem degreeOf_homogeneousComponent_le {p : MvPolynomial (Fin 7) K} (k : ℕ) (v : Fin 7) :
    (homogeneousComponent k p).degreeOf v ≤ p.degreeOf v := by
  rw [degreeOf_le_iff]
  intro m hm
  rw [mem_support_iff, coeff_homogeneousComponent] at hm
  by_cases hdeg : Finsupp.degree m = k
  · rw [ite_eq_left_iff.mpr (fun h => absurd hdeg h)] at hm
    exact monomial_le_degreeOf v (mem_support_iff.mpr hm)
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hdeg)] at hm
    exact absurd rfl hm

private theorem restrictF_monomial (F : Finset (Fin 7)) (d : Fin 7 →₀ ℕ) (a : K) :
    restrictF F (monomial d a) = if ∀ i ∈ d.support, i ∈ F then monomial d a else 0 := by
  rw [monomial_eq, map_mul, algHom_C, algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
  by_cases hall : ∀ i ∈ d.support, i ∈ F
  · rw [ite_eq_left_iff.mpr (fun h => absurd hall h)]
    refine congrArg (C a * ·) (Finset.prod_congr rfl fun i _ => ?_)
    by_cases hdi : d i = 0
    · simp [hdi]
    · have hiF : i ∈ F := hall i (Finsupp.mem_support_iff.mpr hdi)
      rw [map_pow]; unfold restrictF; rw [aeval_X, ite_eq_left_iff.mpr (fun h => absurd hiF h)]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hall)]
    push Not at hall
    obtain ⟨i, hi, hiF⟩ := hall
    have hdi : d i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have h0' : restrictF F ((X i : MvPolynomial (Fin 7) K) ^ d i) = 0 := by
      rw [map_pow]; unfold restrictF
      rw [aeval_X, ite_eq_right_iff.mpr (fun h => absurd h hiF), zero_pow hdi]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h0', mul_zero]

private theorem psRestrictF_dilate7 (F : Finset (Fin 7)) (p : MvPolynomial (Fin 7) K) :
    psRestrictF F (dilate7 p) = dilate7 (restrictF F p) := by
  refine PowerSeries.ext fun k => ?_
  simp only [psRestrictF, PowerSeries.coeff_mk, coeff_dilate7]
  induction p using MvPolynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | monomial d a =>
    have hdeg : (monomial d a : MvPolynomial (Fin 7) K).IsHomogeneous (∑ i, d i) := by
      intro m hm
      have hmeq := Finset.mem_singleton.mp (support_monomial_subset (mem_support_iff.mpr hm))
      rw [hmeq, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]; simp
    rw [homogeneousComponent_of_mem hdeg, restrictF_monomial]
    by_cases hall : ∀ i ∈ d.support, i ∈ F
    · rw [ite_eq_left_iff.mpr (fun h => absurd hall h), homogeneousComponent_of_mem hdeg]
      by_cases hk : k = ∑ i, d i
      · rw [ite_eq_left_iff.mpr (fun h => absurd hk h), restrictF_monomial,
          ite_eq_left_iff.mpr (fun h => absurd hall h)]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hk), map_zero]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hall), map_zero]
      by_cases hk : k = ∑ i, d i
      · rw [ite_eq_left_iff.mpr (fun h => absurd hk h), restrictF_monomial,
          ite_eq_right_iff.mpr (fun h => absurd h hall)]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hk), map_zero]

private theorem degreeOf_restrictF_le (F : Finset (Fin 7)) (p : MvPolynomial (Fin 7) K) (v : Fin 7) :
    (restrictF F p).degreeOf v ≤ if v ∈ F then p.degreeOf v else 0 := by
  by_cases hv : v ∈ F
  · rw [ite_eq_left_iff.mpr (fun h => absurd hv h), degreeOf_le_iff]
    intro m hm
    have hsupp : (restrictF F p).support ⊆ p.support := by
      intro m' hm'
      rw [p.as_sum, map_sum] at hm'
      obtain ⟨d, hd, hmd⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm')
      rw [restrictF_monomial] at hmd
      split_ifs at hmd
      · rw [Finset.mem_singleton.mp (support_monomial_subset hmd)]; exact hd
      · rw [MvPolynomial.support_zero] at hmd; exact absurd hmd (Finset.notMem_empty _)
    exact monomial_le_degreeOf v (hsupp hm)
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hv)]
    unfold restrictF
    refine le_of_eq (degreeOf_eq_zero_of_notMem (notMem_vars_aeval (σ := Fin 7) (K := K) fun l _ => ?_))
    split_ifs with hl
    · rw [vars_X]; simp [show v ≠ l from fun h => hv (h ▸ hl)]
    · simp

/-- **Lemma 90.3 (3) (compatibility)**: for a multiaffine `P` with `P(0) = 0`, `∂₇P(0) ≠ 0`,
if `n` is the lowest degree where `coeff n (solvedPS P - psRestrictF F (solvedPS P)) ≠ 0`,
then that coefficient has degree `≤ 1` in every `v ∉ F` and degree `≤ 2` in every `v ∈ F`. -/
theorem compat_solvedPS_sub_restrict {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (_h0 : eval 0 P = 0) (hA : eval 0 (pderiv 7 P) ≠ 0) (F : Finset (Fin 7)) {n : ℕ}
    (hmin : ∀ k < n, PowerSeries.coeff k (solvedPS P - psRestrictF F (solvedPS P)) = 0) :
    (∀ v ∉ F, (PowerSeries.coeff n (solvedPS P - psRestrictF F (solvedPS P))).degreeOf v ≤ 1) ∧
    (∀ v ∈ F, (PowerSeries.coeff n (solvedPS P - psRestrictF F (solvedPS P))).degreeOf v ≤ 2) := by
  set A := down7 (pderiv 7 P)
  set B := down7 (zs 7 P)
  set AF := restrictF F A
  set BF := restrictF F B
  have hA0 : eval 0 A ≠ 0 := by rw [eval_down7_zero]; exact hA
  have hAF0 : eval 0 AF = eval 0 A := by
    dsimp only [AF]; unfold restrictF; rw [eval_aeval_subst]
    congr 2; funext i; split_ifs <;> simp
  have hmul := dilate7_mul_solvedPS hA
  have hres_mul : ∀ f g : PS 7 K,
      psRestrictF F (f * g) = psRestrictF F f * psRestrictF F g := fun f g => by
    refine PowerSeries.ext fun k => ?_
    simp only [psRestrictF, PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_sum, map_mul]
  have hmulF : dilate7 AF * psRestrictF F (solvedPS P) = -dilate7 BF := by
    have h1 := congrArg (psRestrictF F) hmul
    rw [hres_mul, psRestrictF_dilate7,
      show psRestrictF F (-dilate7 B) = -psRestrictF F (dilate7 B) from
        PowerSeries.ext fun k => by simp [psRestrictF],
      psRestrictF_dilate7] at h1
    exact h1
  have hdiff_eq : dilate7 (A * AF) * (solvedPS P - psRestrictF F (solvedPS P)) =
      dilate7 (A * BF - B * AF) := by
    rw [map_mul, map_sub, map_mul, map_mul]
    linear_combination dilate7 AF * hmul - dilate7 A * hmulF
  have hcn := congrArg (PowerSeries.coeff n) hdiff_eq
  rw [PowerSeries.coeff_mul, coeff_dilate7] at hcn
  rw [Finset.sum_eq_single (0, n)] at hcn
  · rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_dilate7, map_mul, hAF0] at hcn
    have hcoeff_eq : PowerSeries.coeff n (solvedPS P - psRestrictF F (solvedPS P)) =
        C ((eval 0 A * eval 0 A)⁻¹) * homogeneousComponent n (A * BF - B * AF) := by
      have hne : eval 0 A * eval 0 A ≠ 0 := mul_ne_zero hA0 hA0
      calc PowerSeries.coeff n (solvedPS P - psRestrictF F (solvedPS P))
          = C ((eval 0 A * eval 0 A)⁻¹) * (C (eval 0 A * eval 0 A) *
              PowerSeries.coeff n (solvedPS P - psRestrictF F (solvedPS P))) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul]
        _ = C ((eval 0 A * eval 0 A)⁻¹) * homogeneousComponent n (A * BF - B * AF) := by rw [hcn]
    have hA_ma : ∀ v : Fin 7, A.degreeOf v ≤ 1 := fun v =>
      (degreeOf_down7_le v _).trans (aff_pderiv 7 (aff_of_degreeOf_le (hP v.castSucc))).degreeOf_le
    have hB_ma : ∀ v : Fin 7, B.degreeOf v ≤ 1 := fun v =>
      (degreeOf_down7_le v _).trans
        (aff_zs (Fin.castSucc_ne_last v).symm (aff_of_degreeOf_le (hP v.castSucc))).degreeOf_le
    rw [hcoeff_eq]
    constructor
    · intro v hv
      refine (degreeOf_C_mul_le _ v _).trans ((degreeOf_homogeneousComponent_le n v).trans ?_)
      refine (degreeOf_sub_le v _ _).trans (max_le ?_ ?_)
      · refine (degreeOf_mul_le v _ _).trans ?_
        have h1 := hA_ma v
        have h2 : BF.degreeOf v ≤ if v ∈ F then B.degreeOf v else 0 := degreeOf_restrictF_le F B v
        rw [ite_eq_right_iff.mpr (fun h => absurd h hv)] at h2
        omega
      · refine (degreeOf_mul_le v _ _).trans ?_
        have h1 := hB_ma v
        have h2 : AF.degreeOf v ≤ if v ∈ F then A.degreeOf v else 0 := degreeOf_restrictF_le F A v
        rw [ite_eq_right_iff.mpr (fun h => absurd h hv)] at h2
        omega
    · intro v hv
      refine (degreeOf_C_mul_le _ v _).trans ((degreeOf_homogeneousComponent_le n v).trans ?_)
      refine (degreeOf_sub_le v _ _).trans (max_le ?_ ?_)
      · refine (degreeOf_mul_le v _ _).trans ?_
        have h1 := hA_ma v
        have h2 : BF.degreeOf v ≤ if v ∈ F then B.degreeOf v else 0 := degreeOf_restrictF_le F B v
        rw [ite_eq_left_iff.mpr (fun h => absurd hv h)] at h2
        have h3 := hB_ma v
        omega
      · refine (degreeOf_mul_le v _ _).trans ?_
        have h1 := hB_ma v
        have h2 : AF.degreeOf v ≤ if v ∈ F then A.degreeOf v else 0 := degreeOf_restrictF_le F A v
        rw [ite_eq_left_iff.mpr (fun h => absurd hv h)] at h2
        have h3 := hA_ma v
        omega
  · intro x hx hne
    have hlt : x.2 < n := by
      have hx' := Finset.mem_antidiagonal.mp hx
      by_contra hge
      exact hne (Prod.ext (by omega) (by omega))
    rw [hmin x.2 hlt, mul_zero]
  · intro h; exact absurd (Finset.mem_antidiagonal.mpr (show (0, n).1 + (0, n).2 = n from zero_add n)) h

/-! ## Lemma 90.3 (2): vanishing on the `X₀`-axis and derivatives along `Λ` -/

/-- Restriction of a `Fin 7` polynomial to the level subspace `Λ`: `(X₀, X₁, X₁, X₁, X₂, X₂, X₂)`. -/
def restrΛ : MvPolynomial (Fin 7) K →ₐ[K] MvPolynomial (Fin 3) K :=
  aeval ![X 0, X 1, X 1, X 1, X 2, X 2, X 2]

/-- Helper: if `C c * f_k + ∑_{i > 0} a_i * f_{k-i} = 0` for all `k` with `c ≠ 0`, then `f = 0`. -/
private theorem eq_zero_of_mul_eq_zero_of_const_ne_zero {n : ℕ} {a f : PS n K} {c : K} (hc : c ≠ 0)
    (ha0 : PowerSeries.constantCoeff a = C c) (h : a * f = 0) : f = 0 := by
  refine PowerSeries.ext fun k => ?_
  rw [map_zero]
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hk := congrArg (PowerSeries.coeff k) h
    rw [PowerSeries.coeff_mul, map_zero, Finset.sum_eq_single (0, k)] at hk
    · rw [PowerSeries.coeff_zero_eq_constantCoeff, ha0] at hk
      calc PowerSeries.coeff k f
          = C c⁻¹ * (C c * PowerSeries.coeff k f) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
        _ = 0 := by rw [hk, mul_zero]
    · intro x hx hne
      have hlt : x.2 < k := by
        have hx' := Finset.mem_antidiagonal.mp hx
        by_contra hge
        exact hne (Prod.ext (by omega) (by omega))
      rw [ih x.2 hlt, mul_zero]
    · intro h0'; exact absurd (Finset.mem_antidiagonal.mpr (zero_add k)) h0'

/-- **Lemma 90.3 (2a)**: at any regular level datum `(a₀, a₁, a₂, a₃)` of a split rule `R`,
`solvedPS (trAt (loPt a₀ a₁ a₂ a₃) R)` vanishes identically on the `X₀`-axis `(X₀, 0, …, 0)`. -/
theorem restrictF_zero_solvedPS_eq_zero [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (D : SplitDatum R) {a₀ a₁ a₂ a₃ : K}
    (hγ : eval ![0, a₁, a₂, 0] D.γ ≠ 0)
    (h₃ : a₃ = -eval ![0, a₁, a₂, 0] D.δ / eval ![0, a₁, a₂, 0] D.γ)
    (hP : eval ![a₀, a₁, a₂, 0] (levelPivot R) ≠ 0) :
    psRestrictF {0} (solvedPS (trAt (loPt a₀ a₁ a₂ a₃) R)) = 0 := by
  set Plo := trAt (loPt a₀ a₁ a₂ a₃) R
  have hPloA : eval 0 (pderiv 7 Plo) ≠ 0 := by
    have := grad_trAt_zero hR (loPt a₀ a₁ a₂ a₃) 7
    unfold O2Thm5Segre.grad at this
    change eval (fun _ => (0 : K)) (pderiv 7 (trAt _ R)) ≠ 0
    rw [this]
    have h7 : eval (loPt a₀ a₁ a₂ a₃) (pderiv 7 R) = eval ![a₀, a₁, a₂, a₃] (levelPivot R) := by
      have hl : loPt a₀ a₁ a₂ a₃ = ![a₀, a₁, a₂, a₃] ∘ levelMap := by
        funext i; fin_cases i <;> simp [loPt, levelMap]
      have hp7 : rename levelMap (pderiv 7 R) = levelPivot R := by
        rw [levelPivot, levelPoly, pderiv_rename_sum, Finset.sum_eq_single (7 : Fin 8)]
        · simp [levelMap]
        · intro b _ hb; rw [ite_eq_right_iff]; intro h; exfalso; revert hb h; fin_cases b <;> decide
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← hp7, eval_rename, hl]
    rw [h7, eval_levelPivot_indep hR]; exact hP
  have hB0 : restrictF {0} (down7 (zs 7 Plo)) = 0 := by
    refine MvPolynomial.funext fun x => ?_
    rw [map_zero]
    unfold restrictF down7 zs
    rw [eval_aeval_subst, eval_aeval_subst, eval_aeval_subst]
    have harg : (fun j : Fin 8 => eval (fun k : Fin 8 => eval (fun l : Fin 7 =>
          eval x (if l ∈ ({0} : Finset (Fin 7)) then (X l : MvPolynomial (Fin 7) K) else 0))
          (![X 0, X 1, X 2, X 3, X 4, X 5, X 6, 0] k))
        (update X 7 0 j)) = ![x 0, 0, 0, 0, 0, 0, 0, 0] := by
      funext j; fin_cases j <;> simp [update]
    rw [harg]
    dsimp only [Plo]
    rw [trAt_eq_shiftAlg hR, shiftAlg, eval_aeval_subst]
    have hsum : (fun v : Fin 8 => eval ![x 0, 0, 0, 0, 0, 0, 0, 0]
        (X v + C (loPt a₀ a₁ a₂ a₃ v))) = ![a₀ + x 0, a₁, a₂, a₃] ∘ levelMap := by
      funext v; fin_cases v <;> simp [loPt, levelMap, add_comm]
    rw [hsum, ← eval_rename]
    change eval ![a₀ + x 0, a₁, a₂, a₃] (levelPoly R) = 0
    have hL := congrArg (MvPolynomial.eval ![a₀ + x 0, a₁, a₂, a₃]) (levelPoly_eq R)
    have hgd := congrArg (MvPolynomial.eval ![a₀ + x 0, a₁, a₂, a₃]) D.hγδ
    simp only [map_add, map_mul, eval_X] at hL hgd
    have hγeq : eval ![a₀ + x 0, a₁, a₂, a₃] D.γ = eval ![0, a₁, a₂, 0] D.γ := by
      have h1 := O2ConjSInfra.eval_update_of_notMem_vars D.hγ0 ![a₀ + x 0, a₁, a₂, a₃] 0
      have h2 := O2ConjSInfra.eval_update_of_notMem_vars D.hγ3 (update ![a₀ + x 0, a₁, a₂, a₃] 0 0) 0
      have hu : update (update ![a₀ + x 0, a₁, a₂, a₃] 0 0) 3 0 = ![0, a₁, a₂, 0] := by
        funext i; fin_cases i <;> simp [update]
      rw [hu] at h2; exact (h2.trans h1).symm
    have hδeq : eval ![a₀ + x 0, a₁, a₂, a₃] D.δ = eval ![0, a₁, a₂, 0] D.δ := by
      have h1 := O2ConjSInfra.eval_update_of_notMem_vars D.hδ0 ![a₀ + x 0, a₁, a₂, a₃] 0
      have h2 := O2ConjSInfra.eval_update_of_notMem_vars D.hδ3 (update ![a₀ + x 0, a₁, a₂, a₃] 0 0) 0
      have hu : update (update ![a₀ + x 0, a₁, a₂, a₃] 0 0) 3 0 = ![0, a₁, a₂, 0] := by
        funext i; fin_cases i <;> simp [update]
      rw [hu] at h2; exact (h2.trans h1).symm
    rw [hγeq, hδeq] at hgd
    have hmul0 : eval ![0, a₁, a₂, 0] D.γ * eval ![a₀ + x 0, a₁, a₂, a₃] (levelPoly R) = 0 := by
      rw [show (![a₀ + x 0, a₁, a₂, a₃] : Fin 4 → K) 3 = a₃ from rfl] at hL
      have hca : eval ![0, a₁, a₂, 0] D.γ * a₃ = -eval ![0, a₁, a₂, 0] D.δ := by
        rw [h₃, mul_div_cancel₀ _ hγ]
      linear_combination eval ![0, a₁, a₂, 0] D.γ * hL + hgd +
        eval ![a₀ + x 0, a₁, a₂, a₃] (levelPivot R) * hca
    exact (mul_eq_zero.mp hmul0).resolve_left hγ
  have hmul := congrArg (psRestrictF {0}) (dilate7_mul_solvedPS hPloA)
  have hres_mul : psRestrictF {0} (dilate7 (down7 (pderiv 7 Plo)) * solvedPS Plo) =
      psRestrictF {0} (dilate7 (down7 (pderiv 7 Plo))) * psRestrictF {0} (solvedPS Plo) := by
    refine PowerSeries.ext fun k => ?_
    simp only [psRestrictF, PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_sum, map_mul]
  rw [hres_mul, psRestrictF_dilate7,
    show psRestrictF {0} (-dilate7 (down7 (zs 7 Plo))) = -psRestrictF {0} (dilate7 (down7 (zs 7 Plo))) from
      PowerSeries.ext fun k => by simp [psRestrictF],
    psRestrictF_dilate7, hB0, map_zero, neg_zero] at hmul
  have ha0 : PowerSeries.constantCoeff (dilate7 (restrictF {0} (down7 (pderiv 7 Plo)))) =
      C (eval 0 (pderiv 7 Plo)) := by
    rw [constantCoeff_dilate7]
    congr 1; unfold restrictF; rw [eval_aeval_subst, ← eval_down7_zero]
    congr 2; funext i; split_ifs <;> simp
  exact eq_zero_of_mul_eq_zero_of_const_ne_zero hPloA ha0 hmul

/-- Dilation `p ↦ ∑_k (homogeneousComponent k p) ε^k` on `Fin 3`. -/
private def dilate3 : MvPolynomial (Fin 3) K →ₐ[K] PS 3 K :=
  aeval (fun i : Fin 3 => PowerSeries.X * PowerSeries.C (X i))

/-- Coefficientwise restriction of `PS 7 K` to `Λ` (`PS 3 K`). -/
private def psMapΛ (f : PS 7 K) : PS 3 K :=
  PowerSeries.mk fun k => restrΛ (PowerSeries.coeff k f)

private theorem psMapΛ_mul (f g : PS 7 K) : psMapΛ (f * g) = psMapΛ f * psMapΛ g := by
  refine PowerSeries.ext fun k => ?_
  simp only [psMapΛ, PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_sum, map_mul]

private theorem psMapΛ_dilate7 (q : MvPolynomial (Fin 7) K) :
    psMapΛ (dilate7 q) = dilate3 (restrΛ q) := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    refine PowerSeries.ext fun k => ?_
    simp only [psMapΛ, PowerSeries.coeff_mk, algHom_C]
    have h7 : (algebraMap K (PS 7 K)) c = PowerSeries.C (C c) := by
      rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 7) K) (PS 7 K),
        PowerSeries.algebraMap_eq, algebraMap_eq]
    have h3 : (algebraMap K (PS 3 K)) c = PowerSeries.C (C c) := by
      rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 3) K) (PS 3 K),
        PowerSeries.algebraMap_eq, algebraMap_eq]
    rw [algebraMap_eq, algHom_C, h7, h3]
    cases k <;> simp
  | add p q hp hq =>
    rw [map_add, map_add, map_add, ← hp, ← hq]
    refine PowerSeries.ext fun k => ?_; simp [psMapΛ]
  | mul_X p i hp =>
    have hX : psMapΛ (dilate7 (X i : MvPolynomial (Fin 7) K)) =
        dilate3 (restrΛ (X i : MvPolynomial (Fin 7) K)) := by
      have hX7 : dilate7 (X i : MvPolynomial (Fin 7) K) = PowerSeries.X * PowerSeries.C (X i) := by
        unfold dilate7; rw [aeval_X]
      have hX3 : dilate3 (restrΛ (X i : MvPolynomial (Fin 7) K)) =
          PowerSeries.X * PowerSeries.C (restrΛ (X i : MvPolynomial (Fin 7) K)) := by
        unfold restrΛ; rw [aeval_X]
        fin_cases i <;> simp [dilate3]
      rw [hX7, hX3]
      refine PowerSeries.ext fun k => ?_
      simp only [psMapΛ, PowerSeries.coeff_mk]
      cases k with
      | zero => simp
      | succ m =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
        cases m <;> simp
    rw [map_mul, map_mul, map_mul, psMapΛ_mul, hp, hX]

private theorem constantCoeff_dilate3 (q : MvPolynomial (Fin 3) K) :
    PowerSeries.constantCoeff (dilate3 q) = C (eval 0 q) := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    rw [algHom_C, eval_C]
    rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 3) K) (PS 3 K),
      PowerSeries.algebraMap_eq, algebraMap_eq, PowerSeries.constantCoeff_C]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, eval_X, Pi.zero_apply, mul_zero, map_zero]
    unfold dilate3; rw [aeval_X, map_mul, PowerSeries.constantCoeff_X, zero_mul, mul_zero]

/-- **Lemma 90.3 (2b)**: if `gLoPoly R D.γ D.δ v = 0`, then at any regular level datum
`(b₀, b₁, b₂, b₃)` of `R`, `pderiv v (coeff k (solvedPS (trAt (loPt b₀ b₁ b₂ b₃) R)))`
vanishes on the level subspace `Λ` for all `k`. -/
theorem pderiv_solvedPS_level_eq_zero [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (D : SplitDatum R) {v : Fin 7} (hv : gLoPoly R D.γ D.δ v = 0)
    {b₀ b₁ b₂ b₃ : K}
    (hγ : eval ![0, b₁, b₂, 0] D.γ ≠ 0)
    (h₃ : b₃ = -eval ![0, b₁, b₂, 0] D.δ / eval ![0, b₁, b₂, 0] D.γ)
    (hP : eval ![b₀, b₁, b₂, 0] (levelPivot R) ≠ 0) :
    ∀ k : ℕ, restrΛ (pderiv v (PowerSeries.coeff k (solvedPS (trAt (loPt b₀ b₁ b₂ b₃) R)))) = 0 := by
  set P := trAt (loPt b₀ b₁ b₂ b₃) R
  set A := down7 (pderiv 7 P)
  set B := down7 (zs 7 P)
  have hPA : eval 0 (pderiv 7 P) ≠ 0 := by
    have := grad_trAt_zero hR (loPt b₀ b₁ b₂ b₃) 7
    unfold O2Thm5Segre.grad at this
    change eval (fun _ => (0 : K)) (pderiv 7 (trAt _ R)) ≠ 0
    rw [this]
    have h7 : eval (loPt b₀ b₁ b₂ b₃) (pderiv 7 R) = eval ![b₀, b₁, b₂, b₃] (levelPivot R) := by
      have hl : loPt b₀ b₁ b₂ b₃ = ![b₀, b₁, b₂, b₃] ∘ levelMap := by
        funext i; fin_cases i <;> simp [loPt, levelMap]
      have hp7 : rename levelMap (pderiv 7 R) = levelPivot R := by
        rw [levelPivot, levelPoly, pderiv_rename_sum, Finset.sum_eq_single (7 : Fin 8)]
        · simp [levelMap]
        · intro b _ hb; rw [ite_eq_right_iff]; intro h; exfalso; revert hb h; fin_cases b <;> decide
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← hp7, eval_rename, hl]
    rw [h7, eval_levelPivot_indep hR]; exact hP
  -- Shifted `γ, δ` on `Fin 3`
  let γs : MvPolynomial (Fin 3) K := aeval ![0, X 1 + C b₁, X 2 + C b₂, 0] D.γ
  let δs : MvPolynomial (Fin 3) K := aeval ![0, X 1 + C b₁, X 2 + C b₂, 0] D.δ
  have hpsMapΛ_mul := psMapΛ_mul (K := K)
  have hpsMapΛ_dilate7 := psMapΛ_dilate7 (K := K)
  have hcoeff_dilate3 := constantCoeff_dilate3 (K := K)
  -- Helper: `pderiv` commutes with `shiftAlg` and `down7`
  have hpderiv_shift : ∀ (x₀ : Fin 8 → K) (i : Fin 8) (q : MvPolynomial (Fin 8) K),
      pderiv i (shiftAlg x₀ q) = shiftAlg x₀ (pderiv i q) := by
    intro x₀ i q
    induction q using MvPolynomial.induction_on with
    | C c => simp [shiftAlg]
    | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
    | mul_X p j hp =>
      rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, hp]
      congr 1; unfold shiftAlg; rw [aeval_X, map_add, pderiv_C, add_zero, pderiv_X]
      by_cases hij : j = i
      · subst hij; simp
      · simp [Pi.single_eq_of_ne hij]
  have hpderiv_down7 : ∀ (i : Fin 7) (q : MvPolynomial (Fin 8) K),
      pderiv i (down7 q) = down7 (pderiv i.castSucc q) := by
    intro i q
    induction q using MvPolynomial.induction_on with
    | C c => simp [down7]
    | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
    | mul_X p j hp =>
      rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, hp]
      congr 1; unfold down7; rw [aeval_X, pderiv_X]
      fin_cases j <;> fin_cases i <;> simp
  have hpderiv_zs : ∀ (i : Fin 7) (q : MvPolynomial (Fin 8) K),
      pderiv i.castSucc (zs 7 q) = zs 7 (pderiv i.castSucc q) := by
    intro i q
    induction q using MvPolynomial.induction_on with
    | C c => simp [zs]
    | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
    | mul_X p j hp =>
      rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, hp]
      congr 1; unfold zs; rw [aeval_X, pderiv_X]
      by_cases hj7 : j = 7
      · subst hj7
        have hne : (7 : Fin 8) ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
        simp [hne]
      · rw [Function.update_of_ne hj7, pderiv_X]
        by_cases hij : j = i.castSucc
        · subst hij; simp
        · simp [Pi.single_eq_of_ne hij]
  have hpderiv_hom : ∀ (m : ℕ) (q : MvPolynomial (Fin 7) K),
      pderiv v (homogeneousComponent (m + 1) q) = homogeneousComponent m (pderiv v q) := by
    intro m q
    induction q using MvPolynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | monomial d a =>
      have hdeg : (monomial d a : MvPolynomial (Fin 7) K).IsHomogeneous (∑ i, d i) := by
        intro u hu
        have hueq := Finset.mem_singleton.mp (support_monomial_subset (mem_support_iff.mpr hu))
        rw [hueq, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]; simp
      rw [homogeneousComponent_of_mem hdeg]
      by_cases hdv : d v = 0
      · have hp0 : pderiv v (monomial d a) = 0 := by
          rw [pderiv_monomial, hdv, Nat.cast_zero, mul_zero, map_zero]
        rw [hp0, map_zero]
        split_ifs
        · exact hp0
        · rw [map_zero]
      · have hdeg' : (pderiv v (monomial d a)).IsHomogeneous ((∑ i, d i) - 1) := by
          rw [pderiv_monomial]
          intro u hu
          have hueq := Finset.mem_singleton.mp (support_monomial_subset (mem_support_iff.mpr hu))
          rw [hueq, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
          simp only [smul_eq_mul]
          have hsum : ∑ i : Fin 7, ((d - Finsupp.single v 1 : Fin 7 →₀ ℕ) i) = (∑ i : Fin 7, d i) - 1 := by
            have hle : (1 : ℕ) ≤ d v := Nat.pos_of_ne_zero hdv
            have h1 : ∑ i : Fin 7, ((d - Finsupp.single v 1 : Fin 7 →₀ ℕ) i) + 1 = ∑ i : Fin 7, d i := by
              rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v),
                ← Finset.sum_erase_add _ _ (Finset.mem_univ v)]
              have her : ∑ i ∈ Finset.univ.erase v, ((d - Finsupp.single v 1 : Fin 7 →₀ ℕ) i) =
                  ∑ i ∈ Finset.univ.erase v, d i :=
                Finset.sum_congr rfl fun i hi => by
                  rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hi),
                    Nat.sub_zero]
              rw [her, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
            omega
          simpa using hsum
        rw [homogeneousComponent_of_mem hdeg']
        have hpos : 1 ≤ ∑ i : Fin 7, d i :=
          (Nat.pos_of_ne_zero hdv).trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
        by_cases hm : m + 1 = ∑ i, d i
        · have hm' : m = (∑ i, d i) - 1 := by omega
          rw [ite_eq_left_iff.mpr (fun h => absurd hm h), ite_eq_left_iff.mpr (fun h => absurd hm' h)]
        · have hm' : m ≠ (∑ i, d i) - 1 := by omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h hm), map_zero,
            ite_eq_right_iff.mpr (fun h => absurd h hm')]
  -- Evaluate `restrΛ A`, `restrΛ B`, `restrΛ (pderiv v A)`, `restrΛ (pderiv v B)`
  have heval_tr : ∀ (q : MvPolynomial (Fin 8) K) (x : Fin 3 → K),
      eval x (restrΛ (down7 (shiftAlg (loPt b₀ b₁ b₂ b₃) q))) =
        eval (loPt (b₀ + x 0) (b₁ + x 1) (b₂ + x 2) b₃) q := by
    intro q x
    unfold restrΛ down7 shiftAlg
    rw [eval_aeval_subst, eval_aeval_subst, eval_aeval_subst]
    congr 2; funext i; fin_cases i <;> simp [loPt, add_comm]
  have hγδ_sh : ∀ x : Fin 3 → K,
      eval ![b₀ + x 0, b₁ + x 1, b₂ + x 2, b₃] D.γ = eval x γs ∧
      eval ![b₀ + x 0, b₁ + x 1, b₂ + x 2, b₃] D.δ = eval x δs := fun x => by
    constructor
    · dsimp only [γs]; rw [eval_aeval_subst]
      have h1 := O2ConjSInfra.eval_update_of_notMem_vars D.hγ0 ![b₀ + x 0, b₁ + x 1, b₂ + x 2, b₃] 0
      have h2 := O2ConjSInfra.eval_update_of_notMem_vars D.hγ3
        (update ![b₀ + x 0, b₁ + x 1, b₂ + x 2, b₃] 0 0) 0
      have hu : update (update ![b₀ + x 0, b₁ + x 1, b₂ + x 2, b₃] 0 0) 3 0 =
          fun i => eval x (![0, X 1 + C b₁, X 2 + C b₂, 0] i) := by
        funext i; fin_cases i <;> simp [update, add_comm]
      rw [hu] at h2; exact (h2.trans h1).symm
    · dsimp only [δs]; rw [eval_aeval_subst]
      have h1 := O2ConjSInfra.eval_update_of_notMem_vars D.hδ0 ![b₀ + x 0, b₁ + x 1, b₂ + x 2, b₃] 0
      have h2 := O2ConjSInfra.eval_update_of_notMem_vars D.hδ3
        (update ![b₀ + x 0, b₁ + x 1, b₂ + x 2, b₃] 0 0) 0
      have hu : update (update ![b₀ + x 0, b₁ + x 1, b₂ + x 2, b₃] 0 0) 3 0 =
          fun i => eval x (![0, X 1 + C b₁, X 2 + C b₂, 0] i) := by
        funext i; fin_cases i <;> simp [update, add_comm]
      rw [hu] at h2; exact (h2.trans h1).symm
  have hlo_map : ∀ x : Fin 3 → K,
      loPt (b₀ + x 0) (b₁ + x 1) (b₂ + x 2) b₃ = ![b₀ + x 0, b₁ + x 1, b₂ + x 2, b₃] ∘ levelMap :=
    fun x => by funext i; fin_cases i <;> simp [loPt, levelMap]
  have hp7_ren : ∀ q : MvPolynomial (Fin 8) K,
      rename levelMap (pderiv 7 q) = pderiv 3 (rename levelMap q) := fun q => by
    rw [pderiv_rename_sum, Finset.sum_eq_single (7 : Fin 8)]
    · simp [levelMap]
    · intro b _ hb; rw [ite_eq_right_iff]; intro h; exfalso; revert hb h; fin_cases b <;> decide
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrel_AB : γs * restrΛ B = (γs * C b₃ + δs) * restrΛ A := by
    refine MvPolynomial.funext fun x => ?_
    simp only [map_mul, map_add, eval_C]
    have hAx : eval x (restrΛ A) = eval ![b₀ + x 0, b₁ + x 1, b₂ + x 2, b₃] (levelPivot R) := by
      dsimp only [A, P]; rw [trAt_eq_shiftAlg hR, hpderiv_shift, heval_tr, hlo_map, ← eval_rename,
        hp7_ren]; rfl
    have hBx : eval x (restrΛ B) = eval ![b₀ + x 0, b₁ + x 1, b₂ + x 2, b₃] (levelPoly R) := by
      dsimp only [B, P]; rw [trAt_eq_shiftAlg hR]
      unfold restrΛ down7 zs shiftAlg
      rw [eval_aeval_subst, eval_aeval_subst, eval_aeval_subst, eval_aeval_subst]
      have harg : (fun i : Fin 8 => eval (fun j : Fin 8 => eval (fun k : Fin 8 =>
            eval (fun l : Fin 7 => eval x (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] l))
              (![X 0, X 1, X 2, X 3, X 4, X 5, X 6, 0] k))
            (update X 7 0 j)) (X i + C (loPt b₀ b₁ b₂ b₃ i))) =
          ![b₀ + x 0, b₁ + x 1, b₂ + x 2, b₃] ∘ levelMap := by
        funext i; fin_cases i <;> simp [loPt, levelMap, update, add_comm]
      rw [harg, ← eval_rename]; rfl
    rw [hAx, hBx, ← (hγδ_sh x).1, ← (hγδ_sh x).2]
    have hL := congrArg (MvPolynomial.eval ![b₀ + x 0, b₁ + x 1, b₂ + x 2, b₃]) (levelPoly_eq R)
    have hgd := congrArg (MvPolynomial.eval ![b₀ + x 0, b₁ + x 1, b₂ + x 2, b₃]) D.hγδ
    simp only [map_add, map_mul, eval_X] at hL hgd
    rw [show (![b₀ + x 0, b₁ + x 1, b₂ + x 2, b₃] : Fin 4 → K) 3 = b₃ from rfl] at hL
    linear_combination MvPolynomial.eval ![b₀ + x 0, b₁ + x 1, b₂ + x 2, b₃] D.γ * hL + hgd
  have hrel_dAB : γs * restrΛ (pderiv v B) = (γs * C b₃ + δs) * restrΛ (pderiv v A) := by
    refine MvPolynomial.funext fun x => ?_
    simp only [map_mul, map_add, eval_C]
    have hdAx : eval x (restrΛ (pderiv v A)) =
        eval ![b₀ + x 0, b₁ + x 1, b₂ + x 2, b₃] (lvGradA R v) := by
      dsimp only [A, P]
      rw [hpderiv_down7, trAt_eq_shiftAlg hR, hpderiv_shift, hpderiv_shift, heval_tr, hlo_map,
        ← eval_rename, IntegrableSystems.CubeType.ParityPencil.pderiv_comm v.castSucc 7,
        hp7_ren]; rfl
    have hdBx : eval x (restrΛ (pderiv v B)) =
        eval ![b₀ + x 0, b₁ + x 1, b₂ + x 2, b₃] (rename levelMap (pderiv v.castSucc R)) := by
      dsimp only [B, P]
      rw [hpderiv_down7, hpderiv_zs, trAt_eq_shiftAlg hR, hpderiv_shift]
      unfold restrΛ down7 zs shiftAlg
      rw [eval_aeval_subst, eval_aeval_subst, eval_aeval_subst, eval_aeval_subst]
      have harg : (fun i : Fin 8 => eval (fun j : Fin 8 => eval (fun k : Fin 8 =>
            eval (fun l : Fin 7 => eval x (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] l))
              (![X 0, X 1, X 2, X 3, X 4, X 5, X 6, 0] k))
            (update X 7 0 j)) (X i + C (loPt b₀ b₁ b₂ b₃ i))) =
          ![b₀ + x 0, b₁ + x 1, b₂ + x 2, b₃] ∘ levelMap := by
        funext i; fin_cases i <;> simp [loPt, levelMap, update, add_comm]
      rw [harg, ← eval_rename]
    rw [hdAx, hdBx, ← (hγδ_sh x).1, ← (hγδ_sh x).2]
    have hg0 := congrArg (MvPolynomial.eval ![b₀ + x 0, b₁ + x 1, b₂ + x 2, b₃]) hv
    unfold gLoPoly lvGradB at hg0
    simp only [map_sub, map_mul, eval_X, map_zero] at hg0
    rw [show (![b₀ + x 0, b₁ + x 1, b₂ + x 2, b₃] : Fin 4 → K) 3 = b₃ from rfl] at hg0
    linear_combination hg0
  -- Deduce `dilate3 (restrΛ (pderiv v A)) * psMapΛ (solvedPS P) + dilate3 (restrΛ (pderiv v B)) = 0`
  have hmulΛ : dilate3 (restrΛ A) * psMapΛ (solvedPS P) = -dilate3 (restrΛ B) := by
    have h1 := congrArg psMapΛ (dilate7_mul_solvedPS hPA)
    rw [hpsMapΛ_mul, hpsMapΛ_dilate7,
      show psMapΛ (-dilate7 B) = -psMapΛ (dilate7 B) from PowerSeries.ext fun k => by simp [psMapΛ],
      hpsMapΛ_dilate7] at h1
    exact h1
  have hγs0 : eval 0 γs ≠ 0 := by
    dsimp only [γs]; rw [eval_aeval_subst]
    have harg : (fun i : Fin 4 => eval (0 : Fin 3 → K) (![0, X 1 + C b₁, X 2 + C b₂, 0] i)) =
        ![0, b₁, b₂, 0] := by funext i; fin_cases i <;> simp
    rw [harg]; exact hγ
  have hA0Λ : eval 0 (restrΛ A) ≠ 0 := by
    unfold restrΛ; rw [eval_aeval_subst]
    have harg : (fun i : Fin 7 => eval (0 : Fin 3 → K) (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] i)) =
        (0 : Fin 7 → K) := by funext i; fin_cases i <;> simp
    rw [harg, eval_down7_zero]; exact hPA
  have hγf : dilate3 γs * psMapΛ (solvedPS P) + dilate3 (γs * C b₃ + δs) = 0 := by
    refine eq_zero_of_mul_eq_zero_of_const_ne_zero hA0Λ (hcoeff_dilate3 _) ?_
    have h1 : dilate3 (restrΛ A) * (dilate3 γs * psMapΛ (solvedPS P) + dilate3 (γs * C b₃ + δs)) =
        dilate3 γs * (dilate3 (restrΛ A) * psMapΛ (solvedPS P)) +
          dilate3 ((γs * C b₃ + δs) * restrΛ A) := by rw [map_mul]; ring
    rw [h1, hmulΛ, ← hrel_AB, map_mul]; ring
  have hd_eq : dilate3 (restrΛ (pderiv v A)) * psMapΛ (solvedPS P) +
      dilate3 (restrΛ (pderiv v B)) = 0 := by
    refine eq_zero_of_mul_eq_zero_of_const_ne_zero hγs0 (hcoeff_dilate3 _) ?_
    have h1 : dilate3 γs * (dilate3 (restrΛ (pderiv v A)) * psMapΛ (solvedPS P) +
          dilate3 (restrΛ (pderiv v B))) =
        dilate3 (restrΛ (pderiv v A)) * (dilate3 γs * psMapΛ (solvedPS P)) +
          dilate3 (γs * restrΛ (pderiv v B)) := by rw [map_mul]; ring
    rw [h1, hrel_dAB, map_mul]
    linear_combination dilate3 (restrΛ (pderiv v A)) * hγf
  -- Finally, `dilate3 (restrΛ A) * (PowerSeries.mk fun k => restrΛ (pderiv v (coeff k (solvedPS P)))) = 0`
  let dfΛ : PS 3 K := PowerSeries.mk fun k => restrΛ (pderiv v (PowerSeries.coeff k (solvedPS P)))
  have hdf0 : dilate3 (restrΛ A) * dfΛ = 0 := by
    refine PowerSeries.ext fun k => ?_
    rw [map_zero]
    cases k with
    | zero =>
      rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      simp only [dfΛ, PowerSeries.coeff_mk, PowerSeries.coeff_zero_eq_constantCoeff]
      have h0 : eval 0 P = 0 := by
        change eval (fun _ => (0 : K)) (trAt _ R) = 0
        rw [eval_zero_trAt hR]
        have hl : loPt b₀ b₁ b₂ b₃ = ![b₀, b₁, b₂, b₃] ∘ levelMap := by
          funext i; fin_cases i <;> simp [loPt, levelMap]
        rw [hl, ← eval_rename]
        change eval ![b₀, b₁, b₂, b₃] (levelPoly R) = 0
        have hL := congrArg (MvPolynomial.eval ![b₀, b₁, b₂, b₃]) (levelPoly_eq R)
        have hgd := congrArg (MvPolynomial.eval ![b₀, b₁, b₂, b₃]) D.hγδ
        simp only [map_add, map_mul, eval_X] at hL hgd
        rw [show (![b₀, b₁, b₂, b₃] : Fin 4 → K) 3 = b₃ from rfl] at hL
        have hγ0' := (hγδ_sh 0).1; have hδ0' := (hγδ_sh 0).2
        simp only [Pi.zero_apply, add_zero] at hγ0' hδ0'
        have hγv : eval 0 γs = eval ![0, b₁, b₂, 0] D.γ := by
          dsimp only [γs]; rw [eval_aeval_subst]
          congr 2; funext i; fin_cases i <;> simp
        have hδv : eval 0 δs = eval ![0, b₁, b₂, 0] D.δ := by
          dsimp only [δs]; rw [eval_aeval_subst]
          congr 2; funext i; fin_cases i <;> simp
        rw [hγv] at hγ0'; rw [hδv] at hδ0'
        rw [hγ0', hδ0'] at hgd
        have hm0 : eval ![0, b₁, b₂, 0] D.γ * eval ![b₀, b₁, b₂, b₃] (levelPoly R) = 0 := by
          have hca : eval ![0, b₁, b₂, 0] D.γ * b₃ = -eval ![0, b₁, b₂, 0] D.δ := by
            rw [h₃, mul_div_cancel₀ _ hγ]
          linear_combination eval ![0, b₁, b₂, 0] D.γ * hL + hgd +
            eval ![b₀, b₁, b₂, b₃] (levelPivot R) * hca
        exact (mul_eq_zero.mp hm0).resolve_left hγ
      rw [(isFormalRule_solvedPS h0 hPA).1, map_zero, map_zero, mul_zero]
    | succ m =>
      have hmul_k := congrArg (fun s => restrΛ (pderiv v (PowerSeries.coeff (m + 1) s)))
        (dilate7_mul_solvedPS hPA)
      rw [PowerSeries.coeff_mul, map_sum, map_sum, map_neg, map_neg, map_neg] at hmul_k
      simp_rw [pderiv_mul, map_add, map_mul, Finset.sum_add_distrib] at hmul_k
      have h1 : ∑ x ∈ Finset.antidiagonal (m + 1),
            restrΛ (PowerSeries.coeff x.1 (dilate7 A)) *
              restrΛ (pderiv v (PowerSeries.coeff x.2 (solvedPS P))) =
          PowerSeries.coeff (m + 1) (dilate3 (restrΛ A) * dfΛ) := by
        rw [PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← hpsMapΛ_dilate7 A]
        simp [psMapΛ, dfΛ]
      have h2 : ∑ x ∈ Finset.antidiagonal (m + 1),
            restrΛ (pderiv v (PowerSeries.coeff x.1 (dilate7 A))) *
              restrΛ (PowerSeries.coeff x.2 (solvedPS P)) =
          PowerSeries.coeff m (dilate3 (restrΛ (pderiv v A)) * psMapΛ (solvedPS P)) := by
        rw [PowerSeries.coeff_mul, ← hpsMapΛ_dilate7 (pderiv v A)]
        rw [Finset.Nat.sum_antidiagonal_succ]
        have h00 : pderiv v (PowerSeries.coeff 0 (dilate7 A)) = 0 := by
          rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_dilate7, pderiv_C]
        rw [h00, map_zero, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [coeff_dilate7, hpderiv_hom, ← coeff_dilate7]
        simp [psMapΛ]
      have h3 : restrΛ (pderiv v (PowerSeries.coeff (m + 1) (dilate7 B))) =
          PowerSeries.coeff m (dilate3 (restrΛ (pderiv v B))) := by
        rw [coeff_dilate7, hpderiv_hom, ← coeff_dilate7, ← hpsMapΛ_dilate7 (pderiv v B)]
        simp [psMapΛ]
      rw [h1, h2, h3] at hmul_k
      have hd_m := congrArg (PowerSeries.coeff m) hd_eq
      rw [map_add, map_zero] at hd_m
      linear_combination hmul_k - hd_m
  have hzero := eq_zero_of_mul_eq_zero_of_const_ne_zero hA0Λ (hcoeff_dilate3 _) hdf0
  intro k
  have hk := congrArg (PowerSeries.coeff k) hzero
  simpa [dfΛ] using hk

end

end IntegrableSystems.CubeType.O2ResidualRReg
