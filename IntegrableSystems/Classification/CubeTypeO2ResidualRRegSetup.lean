module

public import IntegrableSystems.Classification.CubeTypeO2Residual
public import IntegrableSystems.Classification.CubeTypeO2Thm12FirstJet
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Basic
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Pair

/-!
# Regular level-datum setup for `(R-reg)` (`CubeTypeO2ResidualRRegSetup`)

Paper: `docs/conjectures/o2-jet-tower.md` §§84, 90 (Lemma 90.2/90.3 without needing a Möbius
frame change, because `LevelDatumReg R` already provides a finite regular level datum).

Given `PolyMA R`, `SplitLevel R`, and `LevelDatumReg R`:
* `levelSplitDatum` extracts `γ, δ : MvPolynomial (Fin 4) K` free of `X 0, X 3` with `γ ≠ 0`,
  `γ * levelConst R = δ * levelPivot R`, and `eval ![a₀*, a₁*, a₂*, 0] γ ≠ 0`.
* `clearUp γ δ d p` clears denominators of `p(a₁, a₂, -δ(a₁, a₂)/γ(a₁, a₂))` as a polynomial
  in `a₁, a₂`.
* `upPivotPoly`, `gLoPoly`, `gUpPoly`: the cleared upper pivot and lower/upper level gradients.
* `gLoPoly_zero`, `gUpPoly_zero`, `gUpPoly_eq_zero_of_gLoPoly_eq_zero`: `0`-th gradients vanish
  identically and `Z_Λ ⊆ Z_Σ`.
* `exists_generic_levelDatum`: produces a regular level datum where every nonzero `gLoPoly v`,
  `gUpPoly v` is nonzero and `PairJetOne` holds.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ResidualRReg

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2Residual
open IntegrableSystems.CubeType.O2PairTower
open IntegrableSystems.CubeType.O2Thm12FirstJet
open IntegrableSystems.CubeType.O2ConjS1

noncomputable section

variable {K : Type*} [Field K]

/-! ## Level polynomial evaluation, slope, and solve -/

theorem loPt_update_seven (a₀ a₁ a₂ y t : K) :
    update (loPt a₀ a₁ a₂ y) 7 t = loPt a₀ a₁ a₂ t := by
  funext i; fin_cases i <;> simp [loPt, update]

theorem eval_levelConst_eq (R : MvPolynomial (Fin 8) K) (a₀ a₁ a₂ : K) :
    eval ![a₀, a₁, a₂, 0] (levelConst R) = evalP R (loPt a₀ a₁ a₂ 0) := by
  rw [evalP_loPt, levelConst, map_sub, map_mul, eval_X]
  simp

theorem slope_evalP_loPt {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (a₀ a₁ a₂ : K) :
    slope (evalP R) (loPt a₀ a₁ a₂ 0) = eval ![a₀, a₁, a₂, 0] (levelPivot R) := by
  unfold slope
  rw [loPt_update_seven, loPt_update_seven, evalP_loPt, evalP_loPt]
  conv_lhs => rw [levelPoly_eq R]
  simp only [map_add, map_mul, eval_X]
  have hP := O2ConjSInfra.eval_update_of_notMem_vars (aff_levelPoly hR).eq.2
    ![a₀, a₁, a₂, (0 : K)] 1
  have hC : (3 : Fin 4) ∉ (levelConst R).vars := by
    have h := (aff_levelPoly hR).eq.1
    have hc : levelConst R = zs 3 (levelPoly R) := by
      unfold levelConst levelPivot; linear_combination h
    rw [hc]; exact notMem_vars_zs_self 3 _
  have hC' := O2ConjSInfra.eval_update_of_notMem_vars hC ![a₀, a₁, a₂, (0 : K)] 1
  have hu : update ![a₀, a₁, a₂, (0 : K)] 3 1 = ![a₀, a₁, a₂, 1] := by
    funext i; fin_cases i <;> simp [update]
  rw [hu] at hP hC'
  change eval ![a₀, a₁, a₂, 1] (levelPivot R) = eval ![a₀, a₁, a₂, 0] (levelPivot R) at hP
  rw [hP, hC']
  simp

theorem solve_evalP_loPt {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (a₀ a₁ a₂ : K) :
    solve (evalP R) (loPt a₀ a₁ a₂ 0) =
      -eval ![a₀, a₁, a₂, 0] (levelConst R) / eval ![a₀, a₁, a₂, 0] (levelPivot R) := by
  unfold solve
  rw [loPt_update_seven, slope_evalP_loPt hR, eval_levelConst_eq]

theorem eval_levelPivot_indep {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (a₀ a₁ a₂ y : K) :
    eval ![a₀, a₁, a₂, y] (levelPivot R) = eval ![a₀, a₁, a₂, 0] (levelPivot R) := by
  have h := O2ConjSInfra.eval_update_of_notMem_vars (aff_levelPoly hR).eq.2
    ![a₀, a₁, a₂, (0 : K)] y
  have hu : update ![a₀, a₁, a₂, (0 : K)] 3 y = ![a₀, a₁, a₂, y] := by
    funext i; fin_cases i <;> simp [update]
  rwa [hu] at h

theorem notMem_vars_levelConst_three {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) :
    (3 : Fin 4) ∉ (levelConst R).vars := by
  have h := (aff_levelPoly hR).eq.1
  have hc : levelConst R = zs 3 (levelPoly R) := by
    unfold levelConst levelPivot; linear_combination h
  rw [hc]; exact notMem_vars_zs_self 3 _

theorem notMem_vars_levelPivot_three {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) :
    (3 : Fin 4) ∉ (levelPivot R).vars :=
  (aff_levelPoly hR).eq.2

/-! ## Degree bounds under `rename levelMap` -/

theorem aff_zero_rename_levelMap {p : MvPolynomial (Fin 8) K} (hp : p.degreeOf 0 ≤ 1) :
    Aff 0 (rename levelMap p) := by
  obtain ⟨a, b, ha, hb, hab⟩ := aff_of_degreeOf_le hp
  have hfree : ∀ q : MvPolynomial (Fin 8) K, (0 : Fin 8) ∉ q.vars →
      (0 : Fin 4) ∉ (rename levelMap q).vars := by
    intro q hq h0
    obtain ⟨v, hv, hv0⟩ := Finset.mem_image.mp (vars_rename levelMap q h0)
    have : v = 0 := by revert hv0; fin_cases v <;> decide
    exact hq (this ▸ hv)
  refine ⟨rename levelMap a, rename levelMap b, hfree a ha, hfree b hb, ?_⟩
  rw [hab, map_add, map_mul, rename_X]; rfl

theorem aff_three_rename_levelMap {p : MvPolynomial (Fin 8) K} (hp : p.degreeOf 7 ≤ 1) :
    Aff 3 (rename levelMap p) := by
  obtain ⟨a, b, ha, hb, hab⟩ := aff_of_degreeOf_le hp
  have hfree : ∀ q : MvPolynomial (Fin 8) K, (7 : Fin 8) ∉ q.vars →
      (3 : Fin 4) ∉ (rename levelMap q).vars := by
    intro q hq h3
    obtain ⟨v, hv, hv3⟩ := Finset.mem_image.mp (vars_rename levelMap q h3)
    have : v = 7 := by revert hv3; fin_cases v <;> decide
    exact hq (this ▸ hv)
  refine ⟨rename levelMap a, rename levelMap b, hfree a ha, hfree b hb, ?_⟩
  rw [hab, map_add, map_mul, rename_X]; rfl

private theorem degreeOf_pderiv_le' {σ : Type*} [DecidableEq σ] (u v : σ) (p : MvPolynomial σ K) :
    (pderiv u p).degreeOf v ≤ p.degreeOf v := by
  rw [degreeOf_le_iff]
  intro m hm
  rw [mem_support_iff, coeff_pderiv] at hm
  have hm' : m + Finsupp.single u 1 ∈ p.support := mem_support_iff.mpr (left_ne_zero_of_mul hm)
  have hle := monomial_le_degreeOf v hm'
  simp only [Finsupp.add_apply] at hle
  omega

theorem degreeOf_two_rename_levelMap_le {p : MvPolynomial (Fin 8) K}
    (h4 : p.degreeOf 4 ≤ 1) (h5 : p.degreeOf 5 ≤ 1) (h6 : p.degreeOf 6 ≤ 1) :
    (rename levelMap p).degreeOf 2 ≤ 3 := by
  rw [degreeOf_le_iff]
  intro m hm
  have hsum : rename levelMap p =
      ∑ d ∈ p.support, monomial (Finsupp.mapDomain levelMap d) (p.coeff d) := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun d _ => rename_monomial _ _ _
  rw [hsum] at hm
  obtain ⟨d, hd, hmd⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  have hmeq : m = Finsupp.mapDomain levelMap d :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmd)
  have hle4 : d 4 ≤ 1 := (monomial_le_degreeOf 4 hd).trans h4
  have hle5 : d 5 ≤ 1 := (monomial_le_degreeOf 5 hd).trans h5
  have hle6 : d 6 ≤ 1 := (monomial_le_degreeOf 6 hd).trans h6
  have hval : (Finsupp.mapDomain levelMap d) 2 = d 4 + d 5 + d 6 := by
    rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (fun _ => Finsupp.single_zero _),
      Finsupp.finsetSum_apply, Fin.sum_univ_eight]
    simp [levelMap]
  rw [hmeq, hval]
  omega

/-! ## Substituting `X 0 ↦ c` and the split factor `(γ, δ)` -/

/-- Substitute `X 0 ↦ C c`, leaving `X 1, X 2, X 3` unchanged. -/
def subst0 (c : K) : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 4) K :=
  aeval (update X 0 (C c))

theorem notMem_vars_subst0_zero (c : K) (p : MvPolynomial (Fin 4) K) :
    (0 : Fin 4) ∉ (subst0 c p).vars :=
  notMem_vars_aeval fun l _ => by
    by_cases hl : l = 0
    · subst hl; simp
    · rw [update_of_ne hl, vars_X]; simp [Ne.symm hl]

theorem notMem_vars_subst0 {c : K} {k : Fin 4} {p : MvPolynomial (Fin 4) K} (hk : k ∉ p.vars) :
    k ∉ (subst0 c p).vars :=
  notMem_vars_aeval fun l hl => by
    by_cases h0 : l = 0
    · subst h0; simp
    · rw [update_of_ne h0, vars_X]; simp only [Finset.mem_singleton]; rintro rfl; exact hk hl

theorem eval_subst0 (c a₀ a₁ a₂ y : K) (p : MvPolynomial (Fin 4) K) :
    eval ![a₀, a₁, a₂, y] (subst0 c p) = eval ![c, a₁, a₂, y] p := by
  rw [subst0, O2ConjSInfra.eval_aeval_subst]
  congr 2; funext i; fin_cases i <;> simp [update]

/-- **Split identity gives a level-one/two fraction `φ = -δ/γ`**: for any `c : K`,
`γ = (levelPivot R)(c, a₁, a₂)` and `δ = (levelConst R)(c, a₁, a₂)` satisfy
`γ * levelConst R = δ * levelPivot R`. -/
theorem subst0_levelPivot_mul_levelConst {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hsp : SplitLevel R) (c : K) :
    subst0 c (levelPivot R) * levelConst R = subst0 c (levelConst R) * levelPivot R := by
  have hP0 : Aff 0 (levelPivot R) := aff_pderiv 3 (aff_zero_rename_levelMap (hR 0))
  have hC0 : Aff 0 (levelConst R) := by
    have h := (aff_levelPoly hR).eq.1
    have hc : levelConst R = zs 3 (levelPoly R) := by
      unfold levelConst levelPivot; linear_combination h
    rw [hc]; exact aff_zs (by decide) (aff_zero_rename_levelMap (hR 0))
  obtain ⟨p1, p0, hp1, hp0, hP⟩ := hP0
  obtain ⟨q1, q0, hq1, hq0, hQ⟩ := hC0
  have hw := (splitLevel_iff_wronskian hR).mp hsp
  have hdP : pderiv 0 (levelPivot R) = p1 := by
    rw [hP, map_add, pderiv_mul, pderiv_X_self, pderiv_eq_zero_of_notMem_vars hp1,
      pderiv_eq_zero_of_notMem_vars hp0]; ring
  have hdQ : pderiv 0 (levelConst R) = q1 := by
    rw [hQ, map_add, pderiv_mul, pderiv_X_self, pderiv_eq_zero_of_notMem_vars hq1,
      pderiv_eq_zero_of_notMem_vars hq0]; ring
  rw [hdP, hdQ, hP, hQ] at hw
  have hdet : p0 * q1 = q0 * p1 := by linear_combination hw
  have hs_id : ∀ f : MvPolynomial (Fin 4) K, (0 : Fin 4) ∉ f.vars → subst0 c f = f := fun f hf =>
    aeval_eq_self fun l hl => update_of_ne (by rintro rfl; exact hf hl) _ _
  have hsP : subst0 c (levelPivot R) = C c * p1 + p0 := by
    rw [hP, map_add, map_mul, hs_id p1 hp1, hs_id p0 hp0]; simp [subst0]
  have hsQ : subst0 c (levelConst R) = C c * q1 + q0 := by
    rw [hQ, map_add, map_mul, hs_id q1 hq1, hs_id q0 hq0]; simp [subst0]
  rw [hsP, hsQ, hP, hQ]
  linear_combination (X 0 - C c) * hdet

/-! ## Clearing denominators for the upper shift `(a₁, a₂, -δ/γ)` -/

/-- The cleared substitution `γ^d · p(X 1, X 2, -δ/γ)` for `p` free of `X 3` with `degreeOf 2 ≤ d`. -/
def clearUp (γ δ : MvPolynomial (Fin 4) K) (d : ℕ) (p : MvPolynomial (Fin 4) K) :
    MvPolynomial (Fin 4) K :=
  ∑ m ∈ p.support, C (p.coeff m) * X 1 ^ m 0 * X 2 ^ m 1 * (-δ) ^ m 2 * γ ^ (d - m 2)

theorem notMem_vars_clearUp_of {γ δ p : MvPolynomial (Fin 4) K} {d : ℕ} {k : Fin 4}
    (hk1 : k ≠ 1) (hk2 : k ≠ 2) (hγ : k ∉ γ.vars) (hδ : k ∉ δ.vars) :
    k ∉ (clearUp γ δ d p).vars := by
  unfold clearUp
  intro hm
  have hsub : (∑ m ∈ p.support, C (p.coeff m) * X 1 ^ m 0 * X 2 ^ m 1 * (-δ) ^ m 2 *
      γ ^ (d - m 2)).vars ⊆
      p.support.biUnion fun m => (C (p.coeff m) * X 1 ^ m 0 * X 2 ^ m 1 * (-δ) ^ m 2 *
      γ ^ (d - m 2)).vars := vars_sum_subset _ _
  obtain ⟨m, -, hm'⟩ := Finset.mem_biUnion.mp (hsub hm)
  have hpow : ∀ (q : MvPolynomial (Fin 4) K) (n : ℕ), k ∉ q.vars → k ∉ (q ^ n).vars := by
    intro q n hq
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      intro h; rcases Finset.mem_union.mp (vars_mul _ _ h) with h1 | h1
      · exact ih h1
      · exact hq h1
  have h1 : k ∉ (X 1 : MvPolynomial (Fin 4) K).vars := by rw [vars_X]; simp [hk1]
  have h2 : k ∉ (X 2 : MvPolynomial (Fin 4) K).vars := by rw [vars_X]; simp [hk2]
  have h3 : k ∉ (-δ).vars := by rwa [vars_neg]
  have hC : k ∉ (C (p.coeff m) : MvPolynomial (Fin 4) K).vars := by simp
  have hmul : ∀ a b : MvPolynomial (Fin 4) K, k ∉ a.vars → k ∉ b.vars → k ∉ (a * b).vars :=
    fun a b ha hb h => (Finset.mem_union.mp (vars_mul a b h)).elim ha hb
  exact hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ hC (hpow _ _ h1)) (hpow _ _ h2)) (hpow _ _ h3))
    (hpow _ _ hγ) hm'

theorem eval_clearUp {γ δ p : MvPolynomial (Fin 4) K} {d : ℕ}
    (hp3 : (3 : Fin 4) ∉ p.vars) (hdeg : p.degreeOf 2 ≤ d)
    (a₁ a₂ : K) (hγ0 : eval ![0, a₁, a₂, 0] γ ≠ 0) :
    eval ![0, a₁, a₂, 0] (clearUp γ δ d p) =
      (eval ![0, a₁, a₂, 0] γ) ^ d *
        eval ![a₁, a₂, -eval ![0, a₁, a₂, 0] δ / eval ![0, a₁, a₂, 0] γ, 0] p := by
  set g := eval ![0, a₁, a₂, 0] γ
  set b := eval ![0, a₁, a₂, 0] δ
  unfold clearUp
  rw [map_sum, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm3 : m 3 = 0 := by
    by_contra hne
    exact hp3 ((mem_vars_iff_mem_support 3).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hne⟩)
  have hm2 : m 2 ≤ d := (monomial_le_degreeOf 2 hm).trans hdeg
  have hprod : (∏ i ∈ m.support, ![a₁, a₂, -b / g, 0] i ^ m i) =
      a₁ ^ m 0 * a₂ ^ m 1 * (-b / g) ^ m 2 := by
    rw [show (∏ i ∈ m.support, ![a₁, a₂, -b / g, 0] i ^ m i) =
        m.prod (fun i k => ![a₁, a₂, -b / g, 0] i ^ k) from rfl,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four]
    simp [hm3]
  rw [hprod]
  simp only [map_mul, map_pow, map_neg, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  have hdiv : g ^ d * (-b / g) ^ m 2 = (-b) ^ m 2 * g ^ (d - m 2) := by
    rw [div_pow, mul_div_assoc', div_eq_iff (pow_ne_zero _ hγ0)]
    calc g ^ d * (-b) ^ m 2 = (-b) ^ m 2 * g ^ (d - m 2 + m 2) := by
          rw [Nat.sub_add_cancel hm2, mul_comm]
      _ = (-b) ^ m 2 * g ^ (d - m 2) * g ^ m 2 := by rw [pow_add, mul_assoc]
  calc p.coeff m * a₁ ^ m 0 * a₂ ^ m 1 * (-b) ^ m 2 * g ^ (d - m 2)
      = p.coeff m * (a₁ ^ m 0 * a₂ ^ m 1) * ((-b) ^ m 2 * g ^ (d - m 2)) := by ring
    _ = p.coeff m * (a₁ ^ m 0 * a₂ ^ m 1) * (g ^ d * (-b / g) ^ m 2) := by rw [← hdiv]
    _ = g ^ d * (p.coeff m * (a₁ ^ m 0 * a₂ ^ m 1 * (-b / g) ^ m 2)) := by ring

/-! ## Upper pivot and cleared level gradients -/

theorem degreeOf_two_levelPivot_le {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) :
    (levelPivot R).degreeOf 2 ≤ 3 := by
  unfold levelPivot levelPoly
  exact (degreeOf_pderiv_le' 3 2 _).trans (degreeOf_two_rename_levelMap_le (hR 4) (hR 5) (hR 6))

theorem degreeOf_two_levelConst_le {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) :
    (levelConst R).degreeOf 2 ≤ 3 := by
  unfold levelConst
  refine (degreeOf_sub_le 2 _ _).trans (max_le
    (degreeOf_two_rename_levelMap_le (hR 4) (hR 5) (hR 6)) ?_)
  refine (degreeOf_mul_le 2 _ _).trans ?_
  rw [degreeOf_X_of_ne (by decide : (2 : Fin 4) ≠ 3), zero_add]
  exact degreeOf_two_levelPivot_le hR

/-- The cleared upper pivot polynomial `γ³ · P(a₁, a₂, -δ/γ)`. -/
def upPivotPoly (R : MvPolynomial (Fin 8) K) (γ δ : MvPolynomial (Fin 4) K) :
    MvPolynomial (Fin 4) K :=
  clearUp γ δ 3 (levelPivot R)

/-- The `y`-coefficient `A_v` of `rename levelMap (pderiv v R)`. -/
def lvGradA (R : MvPolynomial (Fin 8) K) (v : Fin 7) : MvPolynomial (Fin 4) K :=
  pderiv 3 (rename levelMap (pderiv v.castSucc R))

/-- The `y`-constant part `B_v` of `rename levelMap (pderiv v R)`. -/
def lvGradB (R : MvPolynomial (Fin 8) K) (v : Fin 7) : MvPolynomial (Fin 4) K :=
  rename levelMap (pderiv v.castSucc R) - X 3 * lvGradA R v

theorem lvGrad_decomp (R : MvPolynomial (Fin 8) K) (v : Fin 7) :
    rename levelMap (pderiv v.castSucc R) = X 3 * lvGradA R v + lvGradB R v := by
  unfold lvGradB; ring

theorem notMem_vars_lvGradA_three {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (v : Fin 7) :
    (3 : Fin 4) ∉ (lvGradA R v).vars := by
  have hp7 : (pderiv v.castSucc R).degreeOf 7 ≤ 1 := (degreeOf_pderiv_le' _ 7 R).trans (hR 7)
  exact (aff_three_rename_levelMap hp7).eq.2

theorem notMem_vars_lvGradB_three {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (v : Fin 7) :
    (3 : Fin 4) ∉ (lvGradB R v).vars := by
  have hp7 : (pderiv v.castSucc R).degreeOf 7 ≤ 1 := (degreeOf_pderiv_le' _ 7 R).trans (hR 7)
  have h := (aff_three_rename_levelMap hp7).eq.1
  have hc : lvGradB R v = zs 3 (rename levelMap (pderiv v.castSucc R)) := by
    unfold lvGradB lvGradA; linear_combination h
  rw [hc]; exact notMem_vars_zs_self 3 _

theorem degreeOf_two_lvGradA_le {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (v : Fin 7) :
    (lvGradA R v).degreeOf 2 ≤ 3 := by
  unfold lvGradA
  refine (degreeOf_pderiv_le' 3 2 _).trans (degreeOf_two_rename_levelMap_le ?_ ?_ ?_)
  · exact (degreeOf_pderiv_le' _ 4 R).trans (hR 4)
  · exact (degreeOf_pderiv_le' _ 5 R).trans (hR 5)
  · exact (degreeOf_pderiv_le' _ 6 R).trans (hR 6)

theorem degreeOf_two_lvGradB_le {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (v : Fin 7) :
    (lvGradB R v).degreeOf 2 ≤ 3 := by
  unfold lvGradB
  refine (degreeOf_sub_le 2 _ _).trans (max_le ?_ ?_)
  · exact degreeOf_two_rename_levelMap_le ((degreeOf_pderiv_le' _ 4 R).trans (hR 4))
      ((degreeOf_pderiv_le' _ 5 R).trans (hR 5)) ((degreeOf_pderiv_le' _ 6 R).trans (hR 6))
  · refine (degreeOf_mul_le 2 _ _).trans ?_
    rw [degreeOf_X_of_ne (by decide : (2 : Fin 4) ≠ 3), zero_add]
    exact degreeOf_two_lvGradA_le hR v

/-- The cleared lower gradient polynomial `γ · B_v - δ · A_v` (free of `X 3`). -/
def gLoPoly (R : MvPolynomial (Fin 8) K) (γ δ : MvPolynomial (Fin 4) K) (v : Fin 7) :
    MvPolynomial (Fin 4) K :=
  γ * lvGradB R v - δ * lvGradA R v

/-- The cleared upper gradient polynomial `γ⁶ · (P · B_v - Q · A_v)(a₁, a₂, -δ/γ)` (free of `X 0, X 3`). -/
def gUpPoly (R : MvPolynomial (Fin 8) K) (γ δ : MvPolynomial (Fin 4) K) (v : Fin 7) :
    MvPolynomial (Fin 4) K :=
  clearUp γ δ 6 (levelPivot R * lvGradB R v - levelConst R * lvGradA R v)

theorem notMem_vars_gLoPoly_three {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {γ δ : MvPolynomial (Fin 4) K} (hγ3 : (3 : Fin 4) ∉ γ.vars) (hδ3 : (3 : Fin 4) ∉ δ.vars)
    (v : Fin 7) : (3 : Fin 4) ∉ (gLoPoly R γ δ v).vars :=
  notMem_vars_sub
    (fun h => (Finset.mem_union.mp (vars_mul _ _ h)).elim hγ3 (notMem_vars_lvGradB_three hR v))
    (fun h => (Finset.mem_union.mp (vars_mul _ _ h)).elim hδ3 (notMem_vars_lvGradA_three hR v))

theorem eval_pderiv_loPt {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (v : Fin 7)
    (a₀ a₁ a₂ y : K) :
    eval (loPt a₀ a₁ a₂ y) (pderiv v.castSucc R) =
      y * eval ![a₀, a₁, a₂, 0] (lvGradA R v) + eval ![a₀, a₁, a₂, 0] (lvGradB R v) := by
  have h1 : eval (loPt a₀ a₁ a₂ y) (pderiv v.castSucc R) =
      eval ![a₀, a₁, a₂, y] (rename levelMap (pderiv v.castSucc R)) := by
    have hl : loPt a₀ a₁ a₂ y = ![a₀, a₁, a₂, y] ∘ levelMap := by
      funext i; fin_cases i <;> simp [loPt, levelMap]
    rw [eval_rename, hl]
  rw [h1, lvGrad_decomp, map_add, map_mul, eval_X]
  have hu : update ![a₀, a₁, a₂, (0 : K)] 3 y = ![a₀, a₁, a₂, y] := by
    funext i; fin_cases i <;> simp [update]
  have hA := O2ConjSInfra.eval_update_of_notMem_vars (notMem_vars_lvGradA_three hR v)
    ![a₀, a₁, a₂, (0 : K)] y
  have hB := O2ConjSInfra.eval_update_of_notMem_vars (notMem_vars_lvGradB_three hR v)
    ![a₀, a₁, a₂, (0 : K)] y
  rw [hu] at hA hB
  rw [hA, hB]
  simp

theorem eval_gLoPoly {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {γ δ : MvPolynomial (Fin 4) K} (hγ0 : (0 : Fin 4) ∉ γ.vars) (hδ0 : (0 : Fin 4) ∉ δ.vars)
    (v : Fin 7) (a₀ a₁ a₂ : K) (hγv : eval ![0, a₁, a₂, 0] γ ≠ 0) :
    eval ![a₀, a₁, a₂, 0] (gLoPoly R γ δ v) =
      eval ![0, a₁, a₂, 0] γ *
        eval (loPt a₀ a₁ a₂ (-eval ![0, a₁, a₂, 0] δ / eval ![0, a₁, a₂, 0] γ))
          (pderiv v.castSucc R) := by
  have hu : update ![0, a₁, a₂, (0 : K)] 0 a₀ = ![a₀, a₁, a₂, 0] := by
    funext i; fin_cases i <;> simp [update]
  have eγ : eval ![a₀, a₁, a₂, 0] γ = eval ![0, a₁, a₂, 0] γ := by
    rw [← hu]; exact O2ConjSInfra.eval_update_of_notMem_vars hγ0 _ _
  have eδ : eval ![a₀, a₁, a₂, 0] δ = eval ![0, a₁, a₂, 0] δ := by
    rw [← hu]; exact O2ConjSInfra.eval_update_of_notMem_vars hδ0 _ _
  rw [gLoPoly, map_sub, map_mul, map_mul, eγ, eδ, eval_pderiv_loPt hR]
  field_simp [hγv]
  ring

theorem eval_gUpPoly {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (γ δ : MvPolynomial (Fin 4) K) (v : Fin 7) (a₁ a₂ : K)
    (hγv : eval ![0, a₁, a₂, 0] γ ≠ 0)
    (hPv : eval ![a₁, a₂, -eval ![0, a₁, a₂, 0] δ / eval ![0, a₁, a₂, 0] γ, 0]
      (levelPivot R) ≠ 0) :
    let a₃ := -eval ![0, a₁, a₂, 0] δ / eval ![0, a₁, a₂, 0] γ
    let a₄ := -eval ![a₁, a₂, a₃, 0] (levelConst R) / eval ![a₁, a₂, a₃, 0] (levelPivot R)
    eval ![0, a₁, a₂, 0] (gUpPoly R γ δ v) =
      (eval ![0, a₁, a₂, 0] γ) ^ 6 * eval ![a₁, a₂, a₃, 0] (levelPivot R) *
        eval (loPt a₁ a₂ a₃ a₄) (pderiv v.castSucc R) := by
  intro a₃ a₄
  have h3 : (3 : Fin 4) ∉ (levelPivot R * lvGradB R v - levelConst R * lvGradA R v).vars :=
    notMem_vars_sub
      (fun h => (Finset.mem_union.mp (vars_mul _ _ h)).elim
        (notMem_vars_levelPivot_three hR) (notMem_vars_lvGradB_three hR v))
      (fun h => (Finset.mem_union.mp (vars_mul _ _ h)).elim
        (notMem_vars_levelConst_three hR) (notMem_vars_lvGradA_three hR v))
  have hdeg : (levelPivot R * lvGradB R v - levelConst R * lvGradA R v).degreeOf 2 ≤ 6 := by
    refine (degreeOf_sub_le 2 _ _).trans (max_le ?_ ?_)
    · exact (degreeOf_mul_le 2 _ _).trans
        (Nat.add_le_add (degreeOf_two_levelPivot_le hR) (degreeOf_two_lvGradB_le hR v))
    · exact (degreeOf_mul_le 2 _ _).trans
        (Nat.add_le_add (degreeOf_two_levelConst_le hR) (degreeOf_two_lvGradA_le hR v))
  rw [gUpPoly, eval_clearUp h3 hdeg a₁ a₂ hγv, map_sub, map_mul, map_mul, eval_pderiv_loPt hR]
  have ha₃ : -eval ![0, a₁, a₂, 0] δ / eval ![0, a₁, a₂, 0] γ = a₃ := rfl
  have hPv' : eval ![a₁, a₂, a₃, 0] (levelPivot R) ≠ 0 := hPv
  rw [ha₃]
  dsimp only [a₄]
  field_simp [hPv']
  ring

theorem gLoPoly_zero_eq_zero {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hsp : SplitLevel R) {γ δ : MvPolynomial (Fin 4) K}
    (hγδ : γ * levelConst R = δ * levelPivot R) (hPne : levelPivot R ≠ 0) :
    gLoPoly R γ δ 0 = 0 := by
  have h0 : rename levelMap (pderiv 0 R) = pderiv 0 (levelPoly R) := by
    rw [levelPoly, pderiv_rename_sum, Finset.sum_eq_single (0 : Fin 8)]
    · simp [levelMap]
    · intro b _ hb; rw [if_neg]; revert hb; fin_cases b <;> decide
    · intro h; exact absurd (Finset.mem_univ _) h
  have hA0 : lvGradA R 0 = pderiv 0 (levelPivot R) := by
    unfold lvGradA levelPivot
    rw [show (0 : Fin 7).castSucc = 0 from rfl, h0,
      IntegrableSystems.CubeType.ParityPencil.pderiv_comm 3 0]
  have hB0 : lvGradB R 0 = pderiv 0 (levelConst R) := by
    unfold lvGradB
    rw [show (0 : Fin 7).castSucc = 0 from rfl, h0, hA0]
    have hL := levelPoly_eq R
    have : pderiv 0 (levelPoly R) = X 3 * pderiv 0 (levelPivot R) + pderiv 0 (levelConst R) := by
      conv_lhs => rw [hL]
      rw [map_add, pderiv_mul, pderiv_X_of_ne (by decide : (3 : Fin 4) ≠ 0)]; ring
    linear_combination this
  have hw := (splitLevel_iff_wronskian hR).mp hsp
  have hmul : levelPivot R * gLoPoly R γ δ 0 = 0 := by
    unfold gLoPoly
    rw [hA0, hB0]
    linear_combination γ * hw + pderiv 0 (levelPivot R) * hγδ
  exact (mul_eq_zero.mp hmul).resolve_left hPne

theorem gUpPoly_eq_zero_of_gLoPoly_eq_zero {R : MvPolynomial (Fin 8) K}
    {γ δ : MvPolynomial (Fin 4) K} (hγne : γ ≠ 0)
    (hγδ : γ * levelConst R = δ * levelPivot R) {v : Fin 7}
    (hv : gLoPoly R γ δ v = 0) : gUpPoly R γ δ v = 0 := by
  have hmul : γ * (levelPivot R * lvGradB R v - levelConst R * lvGradA R v) = 0 := by
    unfold gLoPoly at hv
    linear_combination levelPivot R * hv - lvGradA R v * hγδ
  have h0 : levelPivot R * lvGradB R v - levelConst R * lvGradA R v = 0 :=
    (mul_eq_zero.mp hmul).resolve_left hγne
  unfold gUpPoly clearUp
  rw [h0]; simp

/-! ## Generic regular level datum with `PairJetOne` -/

/-- The bundled split-level datum extracted from `SplitLevel R` and `LevelDatumReg R`. -/
structure SplitDatum (R : MvPolynomial (Fin 8) K) where
  γ : MvPolynomial (Fin 4) K
  δ : MvPolynomial (Fin 4) K
  hγ0 : (0 : Fin 4) ∉ γ.vars
  hγ3 : (3 : Fin 4) ∉ γ.vars
  hδ0 : (0 : Fin 4) ∉ δ.vars
  hδ3 : (3 : Fin 4) ∉ δ.vars
  hγne : γ ≠ 0
  hPne : levelPivot R ≠ 0
  hγδ : γ * levelConst R = δ * levelPivot R
  hUpne : upPivotPoly R γ δ ≠ 0

/-- Extract a `SplitDatum` from `PolyMA R`, `SplitLevel R`, and `LevelDatumReg R`. -/
def splitDatum_of_levelDatumReg {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hsp : SplitLevel R) (hreg : LevelDatumReg R) : SplitDatum R :=
  let a₀ := hreg.choose
  let a₁ := hreg.choose_spec.choose
  let a₂ := hreg.choose_spec.choose_spec.choose
  let hspec := hreg.choose_spec.choose_spec.choose_spec
  let γ := subst0 a₀ (levelPivot R)
  let δ := subst0 a₀ (levelConst R)
  have hlo : eval ![a₀, a₁, a₂, 0] (levelPivot R) ≠ 0 := by
    rw [← slope_evalP_loPt hR]; exact hspec.1
  have hγval : eval ![0, a₁, a₂, 0] γ ≠ 0 := by
    rw [eval_subst0]; exact hlo
  have hγne : γ ≠ 0 := fun h => hγval (by rw [h, map_zero])
  have hPne : levelPivot R ≠ 0 := fun h => hlo (by rw [h, map_zero])
  have hupval : eval ![0, a₁, a₂, 0] (upPivotPoly R γ δ) ≠ 0 := by
    rw [upPivotPoly, eval_clearUp (notMem_vars_levelPivot_three hR) (degreeOf_two_levelPivot_le hR)
      a₁ a₂ hγval]
    have ha3 : -eval ![0, a₁, a₂, 0] δ / eval ![0, a₁, a₂, 0] γ =
        solve (evalP R) (loPt a₀ a₁ a₂ 0) := by
      rw [solve_evalP_loPt hR, eval_subst0, eval_subst0]
    rw [ha3, ← slope_evalP_loPt hR]
    exact mul_ne_zero (pow_ne_zero 3 hγval) hspec.2
  { γ := γ
    δ := δ
    hγ0 := notMem_vars_subst0_zero a₀ _
    hγ3 := notMem_vars_subst0 (notMem_vars_levelPivot_three hR)
    hδ0 := notMem_vars_subst0_zero a₀ _
    hδ3 := notMem_vars_subst0 (notMem_vars_levelConst_three hR)
    hγne := hγne
    hPne := hPne
    hγδ := subst0_levelPivot_mul_levelConst hR hsp a₀
    hUpne := fun h => hupval (by rw [h, map_zero]) }

/-- Gradient of `trAt x₀ R` at `0` equals the partial derivatives of `R` at `x₀`. -/
theorem grad_trAt_zero [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (x₀ : Fin 8 → K) (v : Fin 8) :
    O2Thm5Segre.grad (trAt x₀ R) 0 v = eval x₀ (pderiv v R) := by
  rw [O2Thm5Segre.grad, trAt_eq_shiftAlg hR, pderiv_shiftAlg, eval_shiftAlg]
  congr 2; funext i; simp

/-- **Existence of a generic regular level datum** avoiding any extra nonzero polynomial `H`
(free of `X 3`): at this datum both pivots are nonzero, `PairJetOne` holds for the lower and upper
gradients, and the zero pattern of the gradients matches the zero pattern of `gLoPoly` and `gUpPoly`. -/
theorem exists_generic_levelDatum [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hGA : GenericAgree (evalP R)) (D : SplitDatum R)
    (H : MvPolynomial (Fin 4) K) (hH3 : (3 : Fin 4) ∉ H.vars) (hHne : H ≠ 0) :
    ∃ a₀ a₁ a₂ : K,
      let a₃ := -eval ![0, a₁, a₂, 0] D.δ / eval ![0, a₁, a₂, 0] D.γ
      let a₄ := -eval ![a₁, a₂, a₃, 0] (levelConst R) / eval ![a₁, a₂, a₃, 0] (levelPivot R)
      eval ![0, a₁, a₂, 0] D.γ ≠ 0 ∧
      eval ![a₀, a₁, a₂, 0] (levelPivot R) ≠ 0 ∧
      eval ![a₁, a₂, a₃, 0] (levelPivot R) ≠ 0 ∧
      eval ![a₀, a₁, a₂, 0] H ≠ 0 ∧
      a₃ = solve (evalP R) (loPt a₀ a₁ a₂ 0) ∧
      a₄ = solve (evalP R) (loPt a₁ a₂ a₃ 0) ∧
      PairJetOne (O2Thm5Segre.grad (trAt (loPt a₀ a₁ a₂ a₃) R) 0)
        (O2Thm5Segre.grad (trAt (loPt a₁ a₂ a₃ a₄) R) 0) ∧
      (∀ v : Fin 7, O2Thm5Segre.grad (trAt (loPt a₀ a₁ a₂ a₃) R) 0 v.castSucc = 0 ↔
        gLoPoly R D.γ D.δ v = 0) ∧
      (∀ v : Fin 7, O2Thm5Segre.grad (trAt (loPt a₁ a₂ a₃ a₄) R) 0 v.castSucc = 0 ↔
        gUpPoly R D.γ D.δ v = 0) := by
  classical
  let nzLo : Finset (Fin 7) := Finset.univ.filter fun v => gLoPoly R D.γ D.δ v ≠ 0
  let nzUp : Finset (Fin 7) := Finset.univ.filter fun v => gUpPoly R D.γ D.δ v ≠ 0
  let W : MvPolynomial (Fin 4) K :=
    D.γ * levelPivot R * upPivotPoly R D.γ D.δ * H *
      (∏ v ∈ nzLo, gLoPoly R D.γ D.δ v) * (∏ v ∈ nzUp, gUpPoly R D.γ D.δ v)
  have hWne : W ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero D.hγne D.hPne)
      D.hUpne) hHne) ?_) ?_
    · exact Finset.prod_ne_zero_iff.mpr fun v hv => (Finset.mem_filter.mp hv).2
    · exact Finset.prod_ne_zero_iff.mpr fun v hv => (Finset.mem_filter.mp hv).2
  have hex : ∃ z : Fin 4 → K, eval z W ≠ 0 := by
    by_contra h
    push Not at h
    exact hWne (MvPolynomial.funext fun z => by rw [map_zero]; exact h z)
  obtain ⟨z, hz⟩ := hex
  have hW3 : (3 : Fin 4) ∉ W.vars := by
    have hmul : ∀ a b : MvPolynomial (Fin 4) K, (3 : Fin 4) ∉ a.vars → (3 : Fin 4) ∉ b.vars →
        (3 : Fin 4) ∉ (a * b).vars := fun a b ha hb h =>
      (Finset.mem_union.mp (vars_mul a b h)).elim ha hb
    have hprod : ∀ (s : Finset (Fin 7)) (f : Fin 7 → MvPolynomial (Fin 4) K),
        (∀ v ∈ s, (3 : Fin 4) ∉ (f v).vars) → (3 : Fin 4) ∉ (∏ v ∈ s, f v).vars := by
      intro s f hf
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        exact hmul _ _ (hf a (Finset.mem_insert_self a s))
          (ih fun v hv => hf v (Finset.mem_insert_of_mem hv))
    refine hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ D.hγ3
      (notMem_vars_levelPivot_three hR))
      (notMem_vars_clearUp_of (by decide) (by decide) D.hγ3 D.hδ3)) hH3) ?_) ?_
    · exact hprod _ _ fun v _ => notMem_vars_gLoPoly_three hR D.hγ3 D.hδ3 v
    · exact hprod _ _ fun v _ => notMem_vars_clearUp_of (by decide) (by decide) D.hγ3 D.hδ3
  have hz' : eval ![z 0, z 1, z 2, 0] W ≠ 0 := by
    have hu : update z 3 0 = ![z 0, z 1, z 2, 0] := by
      funext i; fin_cases i <;> simp [update]
    rw [← hu, O2ConjSInfra.eval_update_of_notMem_vars hW3]
    exact hz
  refine ⟨z 0, z 1, z 2, ?_⟩
  simp only [W, map_mul, map_prod] at hz'
  have hγz : eval ![z 0, z 1, z 2, 0] D.γ ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul hz'))))
  have hγz0 : eval ![0, z 1, z 2, 0] D.γ ≠ 0 := by
    have hu : update ![0, z 1, z 2, (0 : K)] 0 (z 0) = ![z 0, z 1, z 2, 0] := by
      funext i; fin_cases i <;> simp [update]
    rwa [← hu, O2ConjSInfra.eval_update_of_notMem_vars D.hγ0] at hγz
  have hPz : eval ![z 0, z 1, z 2, 0] (levelPivot R) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul hz'))))
  have hUpz : eval ![z 0, z 1, z 2, 0] (upPivotPoly R D.γ D.δ) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hz')))
  have hUpz0 : eval ![0, z 1, z 2, 0] (upPivotPoly R D.γ D.δ) ≠ 0 := by
    have h0 : (0 : Fin 4) ∉ (upPivotPoly R D.γ D.δ).vars :=
      notMem_vars_clearUp_of (by decide) (by decide) D.hγ0 D.hδ0
    have hu : update ![0, z 1, z 2, (0 : K)] 0 (z 0) = ![z 0, z 1, z 2, 0] := by
      funext i; fin_cases i <;> simp [update]
    rwa [← hu, O2ConjSInfra.eval_update_of_notMem_vars h0] at hUpz
  have hHz : eval ![z 0, z 1, z 2, 0] H ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hz'))
  have hLoz : ∀ v ∈ nzLo, eval ![z 0, z 1, z 2, 0] (gLoPoly R D.γ D.δ v) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hz'))
  have hUpGz : ∀ v ∈ nzUp, eval ![z 0, z 1, z 2, 0] (gUpPoly R D.γ D.δ v) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hz')
  set a₃ := -eval ![0, z 1, z 2, 0] D.δ / eval ![0, z 1, z 2, 0] D.γ
  set a₄ := -eval ![z 1, z 2, a₃, 0] (levelConst R) / eval ![z 1, z 2, a₃, 0] (levelPivot R)
  have hPupz : eval ![z 1, z 2, a₃, 0] (levelPivot R) ≠ 0 := by
    rw [upPivotPoly, eval_clearUp (notMem_vars_levelPivot_three hR) (degreeOf_two_levelPivot_le hR)
      (z 1) (z 2) hγz0] at hUpz0
    exact right_ne_zero_of_mul hUpz0
  have ha3 : a₃ = solve (evalP R) (loPt (z 0) (z 1) (z 2) 0) := by
    rw [solve_evalP_loPt hR]
    have hrel := congrArg (MvPolynomial.eval ![z 0, z 1, z 2, 0]) D.hγδ
    simp only [map_mul] at hrel
    have hu : update ![0, z 1, z 2, (0 : K)] 0 (z 0) = ![z 0, z 1, z 2, 0] := by
      funext i; fin_cases i <;> simp [update]
    have eγ : eval ![z 0, z 1, z 2, 0] D.γ = eval ![0, z 1, z 2, 0] D.γ := by
      rw [← hu]; exact O2ConjSInfra.eval_update_of_notMem_vars D.hγ0 _ _
    have eδ : eval ![z 0, z 1, z 2, 0] D.δ = eval ![0, z 1, z 2, 0] D.δ := by
      rw [← hu]; exact O2ConjSInfra.eval_update_of_notMem_vars D.hδ0 _ _
    rw [eγ, eδ] at hrel
    dsimp only [a₃]
    field_simp [hγz0, hPz]
    linear_combination hrel
  have ha4 : a₄ = solve (evalP R) (loPt (z 1) (z 2) a₃ 0) := by
    rw [solve_evalP_loPt hR]
  have hloS : slope (evalP R) (loPt (z 0) (z 1) (z 2) 0) ≠ 0 := by
    rwa [slope_evalP_loPt hR]
  have hupS : slope (evalP R) (loPt (z 1) (z 2) a₃ 0) ≠ 0 := by
    rwa [slope_evalP_loPt hR]
  have hPT := pairTower_level hR hGA hloS ha3 hupS ha4
  have hg7 : O2Thm5Segre.grad (trAt (loPt (z 0) (z 1) (z 2) a₃) R) 0 7 ≠ 0 := by
    rw [grad_trAt_zero hR]
    have : eval (loPt (z 0) (z 1) (z 2) a₃) (pderiv 7 R) =
        eval ![z 0, z 1, z 2, a₃] (levelPivot R) := by
      have hl : loPt (z 0) (z 1) (z 2) a₃ = ![z 0, z 1, z 2, a₃] ∘ levelMap := by
        funext i; fin_cases i <;> simp [loPt, levelMap]
      have h7 : rename levelMap (pderiv 7 R) = levelPivot R := by
        rw [levelPivot, levelPoly, pderiv_rename_sum, Finset.sum_eq_single (7 : Fin 8)]
        · simp [levelMap]
        · intro b _ hb; rw [if_neg]; revert hb; fin_cases b <;> decide
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← h7, eval_rename, hl]
    rw [this, eval_levelPivot_indep hR]
    exact hPz
  have hh7 : O2Thm5Segre.grad (trAt (loPt (z 1) (z 2) a₃ a₄) R) 0 7 ≠ 0 := by
    rw [grad_trAt_zero hR]
    have : eval (loPt (z 1) (z 2) a₃ a₄) (pderiv 7 R) =
        eval ![z 1, z 2, a₃, a₄] (levelPivot R) := by
      have hl : loPt (z 1) (z 2) a₃ a₄ = ![z 1, z 2, a₃, a₄] ∘ levelMap := by
        funext i; fin_cases i <;> simp [loPt, levelMap]
      have h7 : rename levelMap (pderiv 7 R) = levelPivot R := by
        rw [levelPivot, levelPoly, pderiv_rename_sum, Finset.sum_eq_single (7 : Fin 8)]
        · simp [levelMap]
        · intro b _ hb; rw [if_neg]; revert hb; fin_cases b <;> decide
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← h7, eval_rename, hl]
    rw [this, eval_levelPivot_indep hR]
    exact hPupz
  refine ⟨hγz0, hPz, hPupz, hHz, ha3, ha4, pairJetOne_of_pairTower hPT hg7 hh7, ?_, ?_⟩
  · intro v
    rw [grad_trAt_zero hR]
    constructor
    · intro hv
      by_contra hne
      have hnz := hLoz v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      rw [eval_gLoPoly hR D.hγ0 D.hδ0 v (z 0) (z 1) (z 2) hγz0] at hnz
      exact hnz (by rw [hv, mul_zero])
    · intro hv
      have h0 := eval_gLoPoly hR D.hγ0 D.hδ0 v (z 0) (z 1) (z 2) hγz0
      rw [hv, map_zero] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_left hγz0
  · intro v
    rw [grad_trAt_zero hR]
    have h0' : (0 : Fin 4) ∉ (gUpPoly R D.γ D.δ v).vars :=
      notMem_vars_clearUp_of (by decide) (by decide) D.hγ0 D.hδ0
    have hu : update ![0, z 1, z 2, (0 : K)] 0 (z 0) = ![z 0, z 1, z 2, 0] := by
      funext i; fin_cases i <;> simp [update]
    constructor
    · intro hv
      by_contra hne
      have hnz := hUpGz v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      rw [← hu, O2ConjSInfra.eval_update_of_notMem_vars h0',
        eval_gUpPoly hR D.γ D.δ v (z 1) (z 2) hγz0 hPupz] at hnz
      exact hnz (by rw [hv, mul_zero])
    · intro hv
      have h0 := eval_gUpPoly hR D.γ D.δ v (z 1) (z 2) hγz0 hPupz
      rw [hv, map_zero] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_left (mul_ne_zero (pow_ne_zero 6 hγz0) hPupz)

end

end IntegrableSystems.CubeType.O2ResidualRReg
