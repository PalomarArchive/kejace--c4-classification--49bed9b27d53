module

public import IntegrableSystems.Classification.CubeTypeO2ResidualRRegSetup
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Thm631TowerPS

/-!
# Formal pairs at a regular level datum (`CubeTypeO2ResidualRRegPair`)

Paper: `docs/conjectures/o2-jet-tower.md` §90 (Lemmas 90.1 and 90.3).

We represent a formal rule `f ∈ K[[X₀, …, X₆]]` with `f(0) = 0` as a univariate power series
`f : PowerSeries (MvPolynomial (Fin 7) K)` whose `n`-th coefficient is homogeneous of degree `n`
(`IsFormalRule f`). For a multiaffine translate `P = X₇ · A + B` with `A(0) ≠ 0`, `B(0) = 0`,
its formal solved series is `solvedPS P = -(dilate7 B) * (dilate7 A)⁻¹`.

* `formalPair_of_levelDatum` (Lemma 90.3 (1)): at a regular level datum of a GA rule `R`,
  `(solvedPS Plo, solvedPS Pup)` is a consistent formal pair (`FormalPairCons`), proved directly
  from `O2ConjS1.family_cross_dom` over `B = PowerSeries (MvPolynomial (Fin 11) K)`.
* `first_deviation` (Lemma 90.1): if `(f_lo, f_up)` and `(F_lo, F_up)` agree in degrees `< n`
  (`n ≥ 2`), the `n`-th coefficient of `top_l(f) - top_l(F)` is `E_l((f_lo - F_lo)_n, (f_up - F_up)_n)`.
* `pderiv_solvedPS_level_eq_zero` (Lemma 90.3 (2)): if `gLoPoly R D.γ D.δ v = 0`, then `∂_v f_up`
  and `∂_v f_lo` vanish on the level subspace `Λ` in every degree; in particular `f_lo(X₀, 0, …, 0) = 0`.
* `compat_solvedPS_sub_restrict` (Lemma 90.3 (3)): the lowest nonzero part of `f_up - f_up|_F`
  has degree `≤ 1` in every `v ∉ F` and degree `≤ 2` in every `v ∈ F`; the lowest nonzero part
  of `f_up` itself is multiaffine.
* `false_of_solvedPS_missing_var` (Lemma 90.3 (4)): if some `v : Fin 7` does not occur in any
  coefficient of `solvedPS (trAt x₀ R)`, then `R` cannot be both irreducible and of full support.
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
open IntegrableSystems.CubeType.O2ConjSInfra

noncomputable section

variable {K : Type*} [Field K]

/-- Univariate power series over `MvPolynomial (Fin n) K`. -/
abbrev PS (n : ℕ) (K : Type*) [Field K] := PowerSeries (MvPolynomial (Fin n) K)

/-! ## Restriction from `Fin 8` to `Fin 7` and dilation `X_i ↦ ε · X_i` -/

/-- Drop `X 7` (evaluate `X 7 ↦ 0`), landing in `MvPolynomial (Fin 7) K`. -/
def down7 : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 7) K :=
  aeval ![X 0, X 1, X 2, X 3, X 4, X 5, X 6, 0]

/-- Embed `MvPolynomial (Fin 7) K` into `MvPolynomial (Fin 8) K` via `Fin.castSucc`. -/
def up7 : MvPolynomial (Fin 7) K →ₐ[K] MvPolynomial (Fin 8) K :=
  rename Fin.castSucc

theorem down7_up7 (p : MvPolynomial (Fin 7) K) : down7 (up7 p) = p := by
  have h : down7.comp up7 = AlgHom.id K (MvPolynomial (Fin 7) K) := by
    apply MvPolynomial.algHom_ext
    intro i; fin_cases i <;> simp [down7, up7]
  exact AlgHom.congr_fun h p

theorem up7_down7_of_notMem {p : MvPolynomial (Fin 8) K} (h7 : (7 : Fin 8) ∉ p.vars) :
    up7 (down7 p) = p := by
  have h : up7 (down7 p) = aeval (fun i : Fin 8 => if i = 7 then (0 : MvPolynomial (Fin 8) K) else X i) p := by
    have he : up7.comp down7 = aeval (fun i : Fin 8 => if i = 7 then (0 : MvPolynomial (Fin 8) K) else X i) := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i <;> simp [up7, down7]
    exact AlgHom.congr_fun he p
  rw [h]
  exact aeval_eq_self fun l hl => by
    have hne : l ≠ 7 := fun h => h7 (h ▸ hl)
    simp [hne]

theorem eval_down7 (p : MvPolynomial (Fin 8) K) (x : Fin 7 → K) :
    eval x (down7 p) = eval ![x 0, x 1, x 2, x 3, x 4, x 5, x 6, 0] p := by
  rw [down7, eval_aeval_subst]
  congr 2; funext i; fin_cases i <;> simp

theorem eval_down7_zero (p : MvPolynomial (Fin 8) K) :
    eval 0 (down7 p) = eval 0 p := by
  rw [eval_down7]
  congr 2; funext i; fin_cases i <;> rfl

theorem eval_up7 (p : MvPolynomial (Fin 7) K) (x : Fin 8 → K) :
    eval x (up7 p) = eval (fun i : Fin 7 => x i.castSucc) p := by
  rw [up7, eval_rename]; rfl

theorem pderiv_down7 (v : Fin 7) (p : MvPolynomial (Fin 8) K) :
    pderiv v (down7 p) = down7 (pderiv v.castSucc p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, pderiv_mul, hp, pderiv_mul, map_add, map_mul, map_mul, pderiv_X]
    fin_cases i <;> fin_cases v <;> simp [down7, Pi.single_apply]

theorem degreeOf_down7_le (v : Fin 7) (p : MvPolynomial (Fin 8) K) :
    (down7 p).degreeOf v ≤ p.degreeOf v.castSucc := by
  rw [degreeOf_le_iff]
  intro m hm
  let f : Fin 8 → MvPolynomial (Fin 7) K := ![X 0, X 1, X 2, X 3, X 4, X 5, X 6, 0]
  have hsum : down7 p = ∑ d ∈ p.support, C (p.coeff d) * ∏ i : Fin 8, f i ^ d i := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod,
      algHom_C, algebraMap_eq]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow]; simp [down7, f]
  rw [hsum] at hm
  obtain ⟨d, hd, hmd⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  by_cases hd7 : d 7 = 0
  · have hprod : ∏ i : Fin 8, f i ^ d i =
        monomial (Finsupp.equivFunOnFinite.symm fun j : Fin 7 => d j.castSucc) 1 := by
      rw [Fin.prod_univ_eight, hd7, pow_zero, mul_one]
      rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_seven]
      simp [f]
    rw [hprod, C_mul_monomial, mul_one] at hmd
    have hmeq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmd)
    rw [hmeq]
    exact monomial_le_degreeOf v.castSucc hd
  · have hprod0 : ∏ i : Fin 8, f i ^ d i = 0 := by
      rw [Fin.prod_univ_eight]
      have hf7 : f 7 = 0 := rfl
      rw [hf7, zero_pow hd7, mul_zero]
    rw [hprod0, mul_zero, MvPolynomial.support_zero] at hmd
    exact absurd hmd (Finset.notMem_empty _)

/-- The dilation `p ↦ p(ε X₀, …, ε X₆)` as an algebra homomorphism into `PS 7 K`. -/
def dilate7 : MvPolynomial (Fin 7) K →ₐ[K] PS 7 K :=
  aeval fun i => PowerSeries.X * PowerSeries.C (X i)

theorem coeff_dilate7 (p : MvPolynomial (Fin 7) K) (k : ℕ) :
    PowerSeries.coeff k (dilate7 p) = homogeneousComponent k p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | monomial d a =>
    have hdeg : (monomial d a : MvPolynomial (Fin 7) K).IsHomogeneous (∑ i, d i) := by
      intro m hm
      have hmeq := Finset.mem_singleton.mp (support_monomial_subset (mem_support_iff.mpr hm))
      rw [hmeq, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
      simp
    have hdil : dilate7 (monomial d a) =
        PowerSeries.C (monomial d a) * PowerSeries.X ^ (∑ i : Fin 7, d i) := by
      have hC : (algebraMap K (PS 7 K)) a = PowerSeries.C (C a) := by
        rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 7) K) (PS 7 K),
          PowerSeries.algebraMap_eq, algebraMap_eq]
      rw [monomial_eq, map_mul, algHom_C, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        map_prod, hC, map_mul, map_prod]
      have hterm : ∀ x : Fin 7, dilate7 ((X x : MvPolynomial (Fin 7) K) ^ d x) =
          PowerSeries.X ^ d x * PowerSeries.C (X x ^ d x) := fun x => by
        rw [map_pow, dilate7, aeval_X, mul_pow, map_pow]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      ring
    rw [hdil, PowerSeries.coeff_C_mul_X_pow]
    by_cases hk : ∑ i : Fin 7, d i = k
    · rw [← hk, homogeneousComponent_of_mem hdeg]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h.symm hk)]
      symm
      rw [homogeneousComponent_eq_zero']
      intro m hm
      have hmeq := Finset.mem_singleton.mp (support_monomial_subset hm)
      rw [hmeq, Finsupp.degree_apply,
        Finset.sum_subset (Finset.subset_univ _) (fun _ _ hx => Finsupp.notMem_support_iff.mp hx)]
      exact hk

theorem constantCoeff_dilate7 (p : MvPolynomial (Fin 7) K) :
    PowerSeries.constantCoeff (dilate7 p) = C (eval 0 p) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_dilate7, homogeneousComponent_zero,
    eval_zero]
  rfl

/-- A power series in `PS 7 K` is a formal rule if `f(0) = 0` and its `k`-th coefficient is
homogeneous of degree `k`. -/
def IsFormalRule (f : PS 7 K) : Prop :=
  PowerSeries.constantCoeff f = 0 ∧ ∀ k : ℕ, (PowerSeries.coeff k f).IsHomogeneous k

/-- The formal solved series `f = -B(εX) / A(εX)` of a multiaffine `P = X₇ · A + B`. -/
def solvedPS (P : MvPolynomial (Fin 8) K) : PS 7 K :=
  open Classical in
  -(dilate7 (down7 (zs 7 P))) * PowerSeries.invOfUnit (dilate7 (down7 (pderiv 7 P)))
    (if h : eval 0 (down7 (pderiv 7 P)) ≠ 0 then
      ((Ne.isUnit h).map C).unit else 1)

theorem dilate7_mul_solvedPS {P : MvPolynomial (Fin 8) K} (hA : eval 0 (pderiv 7 P) ≠ 0) :
    dilate7 (down7 (pderiv 7 P)) * solvedPS P = -dilate7 (down7 (zs 7 P)) := by
  classical
  have hA' : eval 0 (down7 (pderiv 7 P)) ≠ 0 := by
    rw [eval_down7_zero]; exact hA
  unfold solvedPS
  split_ifs with h'
  · have hc : PowerSeries.constantCoeff (dilate7 (down7 (pderiv 7 P))) =
        (((Ne.isUnit h').map (C : K →+* MvPolynomial (Fin 7) K)).unit : MvPolynomial (Fin 7) K) := by
      rw [constantCoeff_dilate7]; rfl
    have hinv := PowerSeries.mul_invOfUnit (dilate7 (down7 (pderiv 7 P)))
      ((Ne.isUnit h').map (C : K →+* MvPolynomial (Fin 7) K)).unit hc
    linear_combination -dilate7 (down7 (zs 7 P)) * hinv
  · exact absurd hA' h'

theorem isFormalRule_solvedPS {P : MvPolynomial (Fin 8) K} (h0 : eval 0 P = 0)
    (hA : eval 0 (pderiv 7 P) ≠ 0) : IsFormalRule (solvedPS P) := by
  set A := down7 (pderiv 7 P)
  set B := down7 (zs 7 P)
  have hB0 : eval 0 B = 0 := by
    rw [eval_down7_zero, zs, eval_aeval_subst]
    have : (fun i : Fin 8 => eval (0 : Fin 8 → K) (update X 7 0 i)) = 0 := by
      funext i; fin_cases i <;> simp [update]
    rw [this]; exact h0
  have hA0 : eval 0 A ≠ 0 := by
    rw [eval_down7_zero]; exact hA
  have hmul := dilate7_mul_solvedPS hA
  have hc0 : PowerSeries.constantCoeff (solvedPS P) = 0 := by
    have hc := congrArg PowerSeries.constantCoeff hmul
    rw [map_mul, map_neg, constantCoeff_dilate7, constantCoeff_dilate7, hB0, C_0, neg_zero] at hc
    exact (mul_eq_zero.mp hc).resolve_left (C_ne_zero.mpr hA0)
  refine ⟨hc0, fun k => ?_⟩
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    have hcoeff := congrArg (PowerSeries.coeff n) hmul
    rw [PowerSeries.coeff_mul, map_neg, coeff_dilate7] at hcoeff
    have hsplit : ∑ x ∈ Finset.antidiagonal n,
        PowerSeries.coeff x.1 (dilate7 A) * PowerSeries.coeff x.2 (solvedPS P) =
        C (eval 0 A) * PowerSeries.coeff n (solvedPS P) +
        ∑ x ∈ (Finset.antidiagonal n).erase (0, n),
          PowerSeries.coeff x.1 (dilate7 A) * PowerSeries.coeff x.2 (solvedPS P) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_antidiagonal.mpr (show (0, n).1 + (0, n).2 = n from zero_add n)),
        PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_dilate7]
    rw [hsplit] at hcoeff
    have hsum_hom : (∑ x ∈ (Finset.antidiagonal n).erase (0, n),
        PowerSeries.coeff x.1 (dilate7 A) * PowerSeries.coeff x.2 (solvedPS P)).IsHomogeneous n := by
      refine IsHomogeneous.sum _ _ _ fun x hx => ?_
      have hx1 : x.1 + x.2 = n := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hx)
      have hx2 : x.2 < n := by
        have hne : x ≠ (0, n) := Finset.ne_of_mem_erase hx
        by_contra hge
        have : x.2 = n := by omega
        have : x.1 = 0 := by omega
        exact hne (Prod.ext (by omega) (by omega))
      rw [coeff_dilate7, ← hx1]
      exact (homogeneousComponent_isHomogeneous x.1 A).mul (ih x.2 hx2)
    have hC_hom : (C (eval 0 A) * PowerSeries.coeff n (solvedPS P)).IsHomogeneous n := by
      have heq : C (eval 0 A) * PowerSeries.coeff n (solvedPS P) =
          -(homogeneousComponent n B) -
          ∑ x ∈ (Finset.antidiagonal n).erase (0, n),
            PowerSeries.coeff x.1 (dilate7 A) * PowerSeries.coeff x.2 (solvedPS P) := by
        linear_combination hcoeff
      rw [heq]
      exact (homogeneousComponent_isHomogeneous n B).neg.sub hsum_hom
    have hinv : PowerSeries.coeff n (solvedPS P) =
        C (eval 0 A)⁻¹ * (C (eval 0 A) * PowerSeries.coeff n (solvedPS P)) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hA0, map_one, one_mul]
    rw [hinv]
    simpa using (isHomogeneous_C (Fin 7) (eval 0 A)⁻¹).mul hC_hom

/-- The degree-1 coefficient of `solvedPS P` is `∑ v, (-∂_v P(0) / ∂_7 P(0)) · X_v`. -/
theorem coeff_one_solvedPS {P : MvPolynomial (Fin 8) K} (h0 : eval 0 P = 0)
    (hA : eval 0 (pderiv 7 P) ≠ 0) :
    PowerSeries.coeff 1 (solvedPS P) =
      ∑ v : Fin 7, C (-eval 0 (pderiv v.castSucc P) / eval 0 (pderiv 7 P)) * X v := by
  have hmul := congrArg (PowerSeries.coeff 1) (dilate7_mul_solvedPS hA)
  rw [PowerSeries.coeff_mul, map_neg, coeff_dilate7] at hmul
  have hanti : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  rw [hanti, Finset.sum_pair (by decide)] at hmul
  have hc0 : PowerSeries.coeff 0 (solvedPS P) = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact (isFormalRule_solvedPS h0 hA).1
  rw [hc0, mul_zero, add_zero, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_dilate7] at hmul
  have hA0 : eval 0 (down7 (pderiv 7 P)) = eval 0 (pderiv 7 P) := eval_down7_zero _
  rw [hA0] at hmul
  have hB1 : homogeneousComponent 1 (down7 (zs 7 P)) =
      ∑ v : Fin 7, C (eval 0 (pderiv v.castSucc P)) * X v := by
    ext m
    rw [coeff_homogeneousComponent, coeff_sum]
    simp only [coeff_C_mul, coeff_X]
    by_cases hm : Finsupp.degree m = 1
    · rw [ite_eq_left_iff.mpr (fun h => absurd hm h)]
      have hex : ∃ v : Fin 7, m = Finsupp.single v 1 := by
        have hsum : ∑ v : Fin 7, m v = 1 := by
          rw [Finsupp.degree_apply,
            Finset.sum_subset (Finset.subset_univ _) (fun _ _ hx => Finsupp.notMem_support_iff.mp hx)] at hm
          exact hm
        obtain ⟨v, -, hv⟩ : ∃ v ∈ (Finset.univ : Finset (Fin 7)), 0 < m v := by
          by_contra h; push Not at h
          have : ∑ v : Fin 7, m v = 0 := Finset.sum_eq_zero fun v hv => Nat.eq_zero_of_le_zero (h v hv)
          omega
        refine ⟨v, Finsupp.ext fun w => ?_⟩
        by_cases hw : w = v
        · subst hw
          rw [Finsupp.single_eq_same]
          have : m w ≤ ∑ u : Fin 7, m u := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
          omega
        · rw [Finsupp.single_eq_of_ne hw]
          have : m w + m v ≤ ∑ u : Fin 7, m u :=
            Finset.add_le_sum (f := fun u : Fin 7 => m u) (s := Finset.univ)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ w) (Finset.mem_univ v) hw
          omega
      obtain ⟨v, rfl⟩ := hex
      rw [Finset.sum_eq_single v]
      · simp only [ite_true, mul_one]
        have hd := congrArg (MvPolynomial.eval 0) (pderiv_down7 v (zs 7 P))
        have hd0 : eval 0 (pderiv v (down7 (zs 7 P))) = (down7 (zs 7 P)).coeff (Finsupp.single v 1) := by
          rw [eval_zero, constantCoeff_eq, coeff_pderiv]
          simp
        rw [← hd0, hd, eval_down7_zero, zs,
          pderiv_aeval_comm (loc_zs (show (7 : Fin 8) ≠ v.castSucc from (Fin.castSucc_ne_last v).symm)),
          eval_aeval_subst]
        congr 2; funext i; fin_cases i <;> simp [update]
      · intro w _ hw
        rw [ite_eq_right_iff.mpr (fun h => absurd (Finsupp.single_left_injective one_ne_zero h) hw), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hm)]
      symm; refine Finset.sum_eq_zero fun v _ => ?_
      rw [ite_eq_right_iff.mpr (fun h => by
        subst h; exfalso; exact hm (by rw [Finsupp.degree_single])), mul_zero]
  rw [hB1] at hmul
  have hdiv : PowerSeries.coeff 1 (solvedPS P) =
      C (eval 0 (pderiv 7 P))⁻¹ * (C (eval 0 (pderiv 7 P)) * PowerSeries.coeff 1 (solvedPS P)) := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hA, map_one, one_mul]
  rw [hdiv, hmul, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← mul_assoc, ← map_mul, ← neg_mul, ← map_neg]
  congr 2; ring

/-! ## Lemma 90.3 (4): missing variable in `solvedPS` contradicts `Irreducible ∧ full support` -/

/-- Coefficientwise `pderiv v` on `PS 7 K`. -/
def psPderiv (v : Fin 7) (f : PS 7 K) : PS 7 K :=
  PowerSeries.mk fun n => pderiv v (PowerSeries.coeff n f)

theorem psPderiv_mul (v : Fin 7) (f g : PS 7 K) :
    psPderiv v (f * g) = psPderiv v f * g + f * psPderiv v g := by
  refine PowerSeries.ext fun n => ?_
  simp only [psPderiv, PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_add, map_sum, pderiv_mul,
    Finset.sum_add_distrib]

theorem psPderiv_dilate7 (v : Fin 7) (p : MvPolynomial (Fin 7) K) :
    psPderiv v (dilate7 p) = PowerSeries.X * dilate7 (pderiv v p) := by
  refine PowerSeries.ext fun n => ?_
  simp only [psPderiv, PowerSeries.coeff_mk, coeff_dilate7]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, homogeneousComponent_zero, pderiv_C]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_dilate7]
    ext d
    rw [coeff_pderiv, coeff_homogeneousComponent, coeff_homogeneousComponent, coeff_pderiv]
    have hw : Finsupp.degree (d + Finsupp.single v 1) = Finsupp.degree d + 1 := by
      rw [map_add, Finsupp.degree_single]
    rw [hw]
    by_cases h : Finsupp.degree d = m <;> simp [h]

/-- **Lemma 90.3 (4)**: if a variable `v : Fin 7` does not occur in any coefficient of
`solvedPS (trAt x₀ R)`, then `R` cannot be both irreducible and of full support. -/
theorem false_of_solvedPS_missing_var [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (hIrr : Irreducible R) (hvars : R.vars = Finset.univ)
    (x₀ : Fin 8 → K) (h0 : eval x₀ R = 0) (hA : eval x₀ (pderiv 7 R) ≠ 0)
    (v : Fin 7) (hmiss : ∀ k : ℕ, v ∉ (PowerSeries.coeff k (solvedPS (trAt x₀ R))).vars) :
    False := by
  set P := trAt x₀ R
  have hPMA : PolyMA P := polyMA_trAt x₀ R
  have hP0 : eval 0 P = 0 := by
    change eval (fun _ => (0 : K)) (trAt x₀ R) = 0
    rw [eval_zero_trAt hR]; exact h0
  have hPA : eval 0 (pderiv 7 P) ≠ 0 := by
    have := grad_trAt_zero hR x₀ 7
    unfold O2Thm5Segre.grad at this
    change eval (fun _ => (0 : K)) (pderiv 7 (trAt x₀ R)) ≠ 0
    rwa [this]
  have hmul := dilate7_mul_solvedPS hPA
  have hdp : psPderiv v (solvedPS P) = 0 := by
    refine PowerSeries.ext fun k => ?_
    simp only [psPderiv, PowerSeries.coeff_mk, map_zero]
    exact pderiv_eq_zero_of_notMem_vars (hmiss k)
  have hdiff := congrArg (psPderiv v) hmul
  rw [psPderiv_mul, hdp, mul_zero, add_zero, psPderiv_dilate7] at hdiff
  have hneg : psPderiv v (-dilate7 (down7 (zs 7 P))) =
      -(PowerSeries.X * dilate7 (pderiv v (down7 (zs 7 P)))) := by
    refine PowerSeries.ext fun k => ?_
    simp only [psPderiv, PowerSeries.coeff_mk, map_neg]
    have := congrArg (PowerSeries.coeff k) (psPderiv_dilate7 v (down7 (zs 7 P)))
    simpa [psPderiv] using congrArg Neg.neg this
  rw [hneg] at hdiff
  set A := down7 (pderiv 7 P)
  set B := down7 (zs 7 P)
  have hmul2 : PowerSeries.X * dilate7 (B * pderiv v A) =
      PowerSeries.X * dilate7 (A * pderiv v B) := by
    have h1 := congrArg (dilate7 A * ·) hdiff
    have h2 : dilate7 A * (PowerSeries.X * dilate7 (pderiv v A) * solvedPS P) =
        PowerSeries.X * dilate7 (pderiv v A) * (dilate7 A * solvedPS P) := by ring
    rw [h2, hmul] at h1
    simp only [map_mul]
    linear_combination -h1
  have hAB : B * pderiv v A = A * pderiv v B := by
    have h1 : dilate7 (B * pderiv v A) = dilate7 (A * pderiv v B) :=
      mul_left_cancel₀ PowerSeries.X_ne_zero hmul2
    have hcomp : ∀ k, homogeneousComponent k (B * pderiv v A) = homogeneousComponent k (A * pderiv v B) := by
      intro k
      have := congrArg (PowerSeries.coeff k) h1
      rwa [coeff_dilate7, coeff_dilate7] at this
    ext m
    have := congrArg (fun p => p.coeff m) (hcomp (Finsupp.degree m))
    simpa [coeff_homogeneousComponent] using this
  have hAv : Aff v A := aff_of_degreeOf_le ((degreeOf_down7_le v _).trans
    (aff_pderiv 7 (aff_of_degreeOf_le (hPMA v.castSucc))).degreeOf_le)
  have hBv : Aff v B := aff_of_degreeOf_le ((degreeOf_down7_le v _).trans
    (aff_zs (Fin.castSucc_ne_last v).symm (aff_of_degreeOf_le (hPMA v.castSucc))).degreeOf_le)
  obtain ⟨A1, A0, hA1, hA0, hAeq⟩ := hAv
  obtain ⟨B1, B0, hB1, hB0, hBeq⟩ := hBv
  have hdA : pderiv v A = A1 := by
    rw [hAeq, map_add, pderiv_mul, pderiv_X_self, pderiv_eq_zero_of_notMem_vars hA1,
      pderiv_eq_zero_of_notMem_vars hA0]; ring
  have hdB : pderiv v B = B1 := by
    rw [hBeq, map_add, pderiv_mul, pderiv_X_self, pderiv_eq_zero_of_notMem_vars hB1,
      pderiv_eq_zero_of_notMem_vars hB0]; ring
  rw [hdA, hdB, hAeq, hBeq] at hAB
  have hdet : B0 * A1 = A0 * B1 := by linear_combination hAB
  have hPeq : P = X 7 * up7 A + up7 B := by
    have h := (aff_of_degreeOf_le (hPMA 7)).eq
    rw [up7_down7_of_notMem h.2, up7_down7_of_notMem (notMem_vars_zs_self 7 P)]
    exact h.1
  have hfac : up7 A0 * P = up7 A * (X 7 * up7 A0 + up7 B0) := by
    rw [hPeq, hAeq, hBeq]
    simp only [map_add, map_mul]
    have hX : up7 (X v : MvPolynomial (Fin 7) K) = X v.castSucc := rename_X Fin.castSucc v
    rw [hX]
    have hdet' := congrArg up7 hdet
    simp only [map_mul] at hdet'
    linear_combination -X v.castSucc * hdet'
  have hP_irr : Irreducible P := by
    have htr := trAt_eq_shiftAlg hR x₀
    have hbij : (shiftAlg x₀).comp (shiftAlg (-x₀)) = AlgHom.id K (MvPolynomial (Fin 8) K) ∧
        (shiftAlg (-x₀)).comp (shiftAlg x₀) = AlgHom.id K (MvPolynomial (Fin 8) K) := by
      constructor <;> (apply MvPolynomial.algHom_ext; intro i; simp [shiftAlg, add_assoc])
    let e : MvPolynomial (Fin 8) K ≃ₐ[K] MvPolynomial (Fin 8) K :=
      AlgEquiv.ofAlgHom (shiftAlg x₀) (shiftAlg (-x₀)) hbij.1 hbij.2
    rw [show P = e R from htr]
    exact (MulEquiv.irreducible_iff e.toMulEquiv).mpr hIrr
  have hP_vars : P.vars = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro w
    by_contra hw
    have hR_eq : R = shiftAlg (-x₀) P := by
      change R = shiftAlg (-x₀) (trAt x₀ R)
      rw [trAt_eq_shiftAlg hR x₀]
      have h : (shiftAlg (-x₀)).comp (shiftAlg x₀) = AlgHom.id K (MvPolynomial (Fin 8) K) := by
        apply MvPolynomial.algHom_ext; intro i; simp [shiftAlg, add_assoc]
      exact (AlgHom.congr_fun h R).symm
    have hwR : w ∉ R.vars := by
      rw [hR_eq]
      exact notMem_vars_aeval fun l hl => by
        have hne : l ≠ w := fun h => hw (h ▸ hl)
        intro h
        rcases Finset.mem_union.mp (vars_add_subset _ _ h) with h1 | h1
        · rw [vars_X, Finset.mem_singleton] at h1; exact hne h1.symm
        · exact Finset.notMem_empty _ (vars_C (r := -x₀ l) ▸ h1)
    exact hwR (hvars ▸ Finset.mem_univ w)
  have hA0_ne : A0 ≠ 0 := by
    intro h0'
    apply hPA
    have hev := congrArg (MvPolynomial.eval 0) hAeq
    rw [h0', add_zero, map_mul, eval_X, Pi.zero_apply, zero_mul] at hev
    rwa [← eval_down7_zero (pderiv 7 P)]
  have hdvd : P ∣ up7 A * (X 7 * up7 A0 + up7 B0) := ⟨up7 A0, by rw [mul_comm P, hfac]⟩
  rcases hP_irr.prime.dvd_or_dvd hdvd with h1 | h2
  · have hAne : up7 A ≠ 0 := fun h0' => hPA (by
      have := congrArg (MvPolynomial.eval 0) h0'
      rw [eval_up7, map_zero] at this
      exact eval_down7_zero (pderiv 7 P) ▸ this)
    have h7A : (7 : Fin 8) ∉ (up7 A).vars := by
      intro h7
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (vars_rename Fin.castSucc A h7)
      exact Fin.castSucc_ne_last j hj
    obtain ⟨q, hq⟩ := h1
    have hqne : q ≠ 0 := fun h0' => hAne (by rw [hq, h0', mul_zero])
    have h7P : (7 : Fin 8) ∈ P.vars := hP_vars ▸ Finset.mem_univ 7
    have hdegP : 1 ≤ P.degreeOf 7 := by
      obtain ⟨m, hm, hm7⟩ := (mem_vars_iff_mem_support 7).mp h7P
      exact (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hm7)).trans
        (monomial_le_degreeOf 7 hm)
    have hdegA : (up7 A).degreeOf 7 = 0 := degreeOf_eq_zero_of_notMem h7A
    -- Wait: `degreeOf` of product in a domain is sum of `degreeOf`!
    -- Even simpler: `pderiv 7 (P * q) = 0` vs `P = X 7 * up7 A + up7 B`...
    -- Or just `false_of_dvd_missing`? No, here `P ∣ up7 A` (not `up7 A ∣ P`).
    -- Use `Polynomial`: `eval` at `X 7` via `MvPolynomial.finSuccEquiv` or `degreeOf_mul_eq`?
    -- Actually, we can just evaluate `pderiv 7`! Since `7 ∉ (up7 A).vars`, `up7 A` is independent of `X 7`,
    -- while `P = X 7 * up7 A + up7 B` has `deg_7 = 1`, so `up7 A = P * q` has `q ≠ 0` and
    -- `deg_7(P * q) = deg_7(P) + deg_7(q) ≥ 1`, contradiction!
    have hdeg_mul : (P * q).degreeOf 7 = P.degreeOf 7 + q.degreeOf 7 := by
      rw [degreeOf_eq_natDegree, degreeOf_eq_natDegree, degreeOf_eq_natDegree,
        map_mul, map_mul, Polynomial.natDegree_mul]
      · intro h0'; exact hP_irr.ne_zero (by
          have := congrArg (optionEquivLeft K { b : Fin 8 // b ≠ 7 }).symm h0'
          simp only [AlgEquiv.symm_apply_apply, map_zero] at this
          exact rename_injective _ (Equiv.optionSubtypeNe (7 : Fin 8)).symm.injective (by rwa [map_zero]))
      · intro h0'; exact hqne (by
          have := congrArg (optionEquivLeft K { b : Fin 8 // b ≠ 7 }).symm h0'
          simp only [AlgEquiv.symm_apply_apply, map_zero] at this
          exact rename_injective _ (Equiv.optionSubtypeNe (7 : Fin 8)).symm.injective (by rwa [map_zero]))
    rw [← hq, hdegA] at hdeg_mul
    omega
  · -- `P ∣ X 7 * up7 A0 + up7 B0`, impossible since `v.castSucc` is absent from it while `v.castSucc ∈ P.vars`!
    set Q := X 7 * up7 A0 + up7 B0
    have hQne : Q ≠ 0 := by
      intro h0'
      have hd := congrArg (pderiv 7) h0'
      have h7A0 : (7 : Fin 8) ∉ (up7 A0).vars := fun h7 => by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (vars_rename Fin.castSucc A0 h7)
        exact Fin.castSucc_ne_last j hj
      have h7B0 : (7 : Fin 8) ∉ (up7 B0).vars := fun h7 => by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (vars_rename Fin.castSucc B0 h7)
        exact Fin.castSucc_ne_last j hj
      rw [map_zero, map_add, pderiv_mul, pderiv_X_self, one_mul,
        pderiv_eq_zero_of_notMem_vars h7A0, mul_zero, add_zero,
        pderiv_eq_zero_of_notMem_vars h7B0, add_zero] at hd
      exact hA0_ne (rename_injective Fin.castSucc (Fin.castSucc_injective 7) (by rwa [map_zero]))
    have hvQ : v.castSucc ∉ Q.vars := by
      have hvA0 : v.castSucc ∉ (up7 A0).vars := fun hv => by
        obtain ⟨j, hj, hje⟩ := Finset.mem_image.mp (vars_rename Fin.castSucc A0 hv)
        exact hA0 (Fin.castSucc_injective 7 hje ▸ hj)
      have hvB0 : v.castSucc ∉ (up7 B0).vars := fun hv => by
        obtain ⟨j, hj, hje⟩ := Finset.mem_image.mp (vars_rename Fin.castSucc B0 hv)
        exact hB0 (Fin.castSucc_injective 7 hje ▸ hj)
      exact notMem_vars_add (notMem_vars_X_mul (Fin.castSucc_ne_last v) hvA0) hvB0
    obtain ⟨q, hq⟩ := h2
    have hqne : q ≠ 0 := fun h0' => hQne (by rw [hq, h0', mul_zero])
    have hvP : v.castSucc ∈ P.vars := hP_vars ▸ Finset.mem_univ v.castSucc
    have hdegP : 1 ≤ P.degreeOf v.castSucc := by
      obtain ⟨m, hm, hmv⟩ := (mem_vars_iff_mem_support v.castSucc).mp hvP
      exact (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hmv)).trans
        (monomial_le_degreeOf v.castSucc hm)
    have hdegQ : Q.degreeOf v.castSucc = 0 := degreeOf_eq_zero_of_notMem hvQ
    have hdeg_mul : (P * q).degreeOf v.castSucc = P.degreeOf v.castSucc + q.degreeOf v.castSucc := by
      rw [degreeOf_eq_natDegree, degreeOf_eq_natDegree, degreeOf_eq_natDegree,
        map_mul, map_mul, Polynomial.natDegree_mul]
      · intro h0'; exact hP_irr.ne_zero (by
          have := congrArg (optionEquivLeft K { b : Fin 8 // b ≠ v.castSucc }).symm h0'
          simp only [AlgEquiv.symm_apply_apply, map_zero] at this
          exact rename_injective _ (Equiv.optionSubtypeNe v.castSucc).symm.injective (by rwa [map_zero]))
      · intro h0'; exact hqne (by
          have := congrArg (optionEquivLeft K { b : Fin 8 // b ≠ v.castSucc }).symm h0'
          simp only [AlgEquiv.symm_apply_apply, map_zero] at this
          exact rename_injective _ (Equiv.optionSubtypeNe v.castSucc).symm.injective (by rwa [map_zero]))
    rw [← hq, hdegQ] at hdeg_mul
    omega

end

end IntegrableSystems.CubeType.O2ResidualRReg
