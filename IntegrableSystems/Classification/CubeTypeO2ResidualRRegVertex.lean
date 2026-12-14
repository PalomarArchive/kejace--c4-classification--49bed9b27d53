module

public import IntegrableSystems.Classification.CubeTypeO2ResidualRRegProp843
public import IntegrableSystems.Classification.CubeTypeO2ResidualRRegPairCons

/-!
# Upper vertex exclusion (Theorem 93.4, conditional on CAS-certified Propositions 93.1 & 93.3)

Paper: `docs/conjectures/o2-jet-tower.md` §93 (Propositions 93.1, 93.3, Lemma 93.2, Theorem 93.4).

* `Prop931`, `Prop933`: exact named propositions for the two CAS-certified full-rank statements
  (`scripts/cas/o2-jet-theory/results/split-vertex-exact.txt`, 48 + 80 Singular runs over `ℚ`).
* `lemma932`: every nonzero multiaffine polynomial `C` free of `X₇` in `levelIdeal ^ 2` has
  at a generic level point `λ ∈ Λ` a nonzero quadratic leading form
  `∑ a c, C (b a c) * quadD a * quadE c` (proved via `O2LevelIdeal.exists_w2Poly_of_mem`).
* `not_vertex`: Theorem 93.4 — an irreducible full-support GA split rule with a regular level datum
  cannot be of upper vertex type `IsVertex`, given `Prop931` and `Prop933`.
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

/-! ## Named CAS-certified propositions (Propositions 93.1 and 93.3) -/

/-- **Proposition 93.1** (CAS-certified over `ℚ[s, t]` in 48 runs, `split-vertex-exact.txt`):
for a nonzero linear lower jet `g` with `g 0 = 0`, `g 1 + g 2 + g 3 = 0`, `g 4 + g 5 + g 6 = 0`,
and `2 ≤ n ≤ 7`, any multiaffine form `Q'` of degree `n` in `X₀..X₆` with `Q'(up_l)` independent
of `l : Fin 4` is `0`. -/
def Prop931 : Prop :=
  ∀ (g : Fin 7 → K), g ≠ 0 → g 0 = 0 → g 1 + g 2 + g 3 = 0 → g 4 + g 5 + g 6 = 0 →
    ∀ (n : ℕ), 2 ≤ n → n ≤ 7 →
    ∀ (Q' : MvPolynomial (Fin 7) K),
      Q'.IsHomogeneous n → (∀ v : Fin 7, Q'.degreeOf v ≤ 1) →
      (∀ i j : Fin 4,
        aeval (upLin (∑ v : Fin 7, C (g v) * X v) i) Q' =
        aeval (upLin (∑ v : Fin 7, C (g v) * X v) j) Q') →
      Q' = 0

/-- The level-1 difference forms `X₁ - X₃, X₂ - X₃` in `MvPolynomial (Fin 7) K`. -/
def quadD : Fin 2 → MvPolynomial (Fin 7) K := ![X 1 - X 3, X 2 - X 3]

/-- The level-2 difference forms `X₄ - X₆, X₅ - X₆` in `MvPolynomial (Fin 7) K`. -/
def quadE : Fin 2 → MvPolynomial (Fin 7) K := ![X 4 - X 6, X 5 - X 6]

/-- Upper weight `i + 2j` of a monomial exponent `m : Fin 7 →₀ ℕ` (`i` raw factors in `0..3`,
`j` solved factors in `4..6`). -/
def upperWeight (m : Fin 7 →₀ ℕ) : ℕ :=
  (m 0 + m 1 + m 2 + m 3) + 2 * (m 4 + m 5 + m 6)

/-- A polynomial in `X₀..X₆` is upper-weight homogeneous of weight `μ` and degree `≥ 2`. -/
def IsUpperWeightHom (μ : ℕ) (γ : MvPolynomial (Fin 7) K) : Prop :=
  ∀ m ∈ γ.support, 2 ≤ Finsupp.degree m ∧ upperWeight m = μ

/-- The 7 upper arguments `(u^l; β(low_{l,4}), β(low_{l,5}), β(low_{l,6}))` for a quadratic lower
leading form `β`. -/
def upQuad (β : MvPolynomial (Fin 7) K) (l : Fin 4) : Fin 7 → MvPolynomial (Fin 11) K :=
  ![X (upIdx l 0), X (upIdx l 1), X (upIdx l 2), X (upIdx l 3),
    linLow β (upperLow l 0), linLow β (upperLow l 1), linLow β (upperLow l 2)]

/-- **Proposition 93.3** (CAS-certified over `ℚ[p, q, r]` in 80 runs, `split-vertex-exact.txt`):
for `b : Fin 2 → Fin 2 → K` nonzero, `β = ∑ a c, C (b a c) * quadD a * quadE c`, and
`2 ≤ μ ≤ 10`, any multiaffine combination `γ` of monomials of degree `≥ 2` and upper weight `μ`
with `γ(u^l; β(low_{l,·}))` independent of `l : Fin 4` is `0`. -/
def Prop933 : Prop :=
  ∀ (b : Fin 2 → Fin 2 → K), (∃ a c, b a c ≠ 0) →
    ∀ (μ : ℕ), 2 ≤ μ → μ ≤ 10 →
    ∀ (γ : MvPolynomial (Fin 7) K),
      IsUpperWeightHom μ γ → (∀ v : Fin 7, γ.degreeOf v ≤ 1) →
      (∀ i j : Fin 4,
        aeval (upQuad (∑ a : Fin 2, ∑ c : Fin 2, C (b a c) * quadD a * quadE c) i) γ =
        aeval (upQuad (∑ a : Fin 2, ∑ c : Fin 2, C (b a c) * quadD a * quadE c) j) γ) →
      γ = 0

/-! ## Lemma 93.2: leading form of a multiaffine polynomial in `levelIdeal ^ 2` -/

/-- The upper-weight `μ` component of a polynomial `p : MvPolynomial (Fin 7) K`. -/
def upperWeightPart (μ : ℕ) (p : MvPolynomial (Fin 7) K) : MvPolynomial (Fin 7) K :=
  ∑ m ∈ p.support.filter (fun m => upperWeight m = μ), monomial m (p.coeff m)

theorem coeff_upperWeightPart (μ : ℕ) (p : MvPolynomial (Fin 7) K) (m : Fin 7 →₀ ℕ) :
    (upperWeightPart μ p).coeff m = if upperWeight m = μ then p.coeff m else 0 := by
  unfold upperWeightPart
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases hm : m ∈ p.support ∧ upperWeight m = μ
  · rw [ite_eq_left_iff.mpr (fun h => absurd hm.2 h),
      Finset.sum_eq_single m]
    · simp
    · intro b _ hbm; simp [hbm]
    · intro h; exact absurd (Finset.mem_filter.mpr hm) h
  · by_cases hw : upperWeight m = μ
    · rw [ite_eq_left_iff.mpr (fun h => absurd hw h)]
      have hms : m ∉ p.support := fun h => hm ⟨h, hw⟩
      rw [notMem_support_iff.mp hms]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hne : b ≠ m := fun h => hms (h ▸ (Finset.mem_filter.mp hb).1)
      simp [hne]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hw)]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hne : b ≠ m := fun h => hw (h ▸ (Finset.mem_filter.mp hb).2)
      simp [hne]

/-- **Lemma 93.2**: if `C_poly` is multiaffine in `Fin 8`, free of `X 7`, nonzero, and lies in
`levelIdeal ^ 2`, then there exists a nonzero `H : MvPolynomial (Fin 4) K` (free of `X 3`) such
that at every level point `λ = loPt a₀ a₁ a₂ 0` with `eval ![a₀, a₁, a₂, 0] H ≠ 0`, the shifted
polynomial `C_lo = down7 (trAt λ C_poly)` has vanishing degree-0 and degree-1 parts, and its
quadratic part is `∑ a c, C (b a c) * quadD a * quadE c` with some `b a c ≠ 0`. -/
theorem lemma932 [Infinite K] {C_poly : MvPolynomial (Fin 8) K}
    (hMA : PolyMA C_poly) (h7 : (7 : Fin 8) ∉ C_poly.vars)
    (hW2 : C_poly ∈ levelIdeal (K := K) ^ 2) (hne : C_poly ≠ 0) :
    ∃ H : MvPolynomial (Fin 4) K, (3 : Fin 4) ∉ H.vars ∧ H ≠ 0 ∧
      ∀ a₀ a₁ a₂ : K, eval ![a₀, a₁, a₂, 0] H ≠ 0 →
        let C_lo := down7 (trAt (loPt a₀ a₁ a₂ 0) C_poly)
        homogeneousComponent 0 C_lo = 0 ∧
        homogeneousComponent 1 C_lo = 0 ∧
        ∃ b : Fin 2 → Fin 2 → K, (∃ a c, b a c ≠ 0) ∧
          homogeneousComponent 2 C_lo =
            ∑ a : Fin 2, ∑ c : Fin 2, C (b a c) * quadD a * quadE c := by
  obtain ⟨F, hF_ma, hC_eq⟩ := exists_w2Poly_of_mem hMA hW2
  -- Since `7 ∉ C_poly.vars`, we can replace each `F a c` by `zs 3 (F a c)` (free of `X 3`)!
  let F0 : Fin 2 → Fin 2 → MvPolynomial (Fin 4) K := fun a c => zs 3 (F a c)
  have hC_eq0 : C_poly = w2Poly F0 := by
    have hz : zs 7 C_poly = C_poly := zs_eq_self h7
    rw [← hz, hC_eq]
    unfold w2Poly
    simp only [map_sum, map_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    have hdl : zs 7 (dl a : MvPolynomial (Fin 8) K) = dl a := by
      fin_cases a <;> simp [dl, zs]
    have hdl' : zs 7 (dl' c : MvPolynomial (Fin 8) K) = dl' c := by
      fin_cases c <;> simp [dl', zs]
    have hren : zs 7 (rename (levelArgs a c) (F a c)) = rename (levelArgs a c) (F0 a c) := by
      dsimp only [F0]
      have hcomp : (zs (K := K) (7 : Fin 8)).comp (rename (levelArgs a c)) =
          (rename (levelArgs a c)).comp (zs (K := K) (3 : Fin 4)) := by
        apply MvPolynomial.algHom_ext
        intro i; fin_cases a <;> fin_cases c <;> fin_cases i <;>
          simp [zs, levelArgs, barSlot, barSlot', update]
      exact AlgHom.congr_fun hcomp (F a c)
    rw [hdl, hdl', hren]
  -- Since `C_poly ≠ 0`, some `F0 a₀ c₀ ≠ 0`.
  have hex : ∃ a c : Fin 2, F0 a c ≠ 0 := by
    by_contra hall; push Not at hall
    apply hne
    rw [hC_eq0, w2Poly]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ => ?_
    rw [hall a c, map_zero, mul_zero]
  obtain ⟨a₀, c₀, hFne⟩ := hex
  refine ⟨F0 a₀ c₀, notMem_vars_zs_self 3 _, hFne, fun x₀ x₁ x₂ hx => ?_⟩
  -- Compute `down7 (trAt (loPt x₀ x₁ x₂ 0) (w2Poly F0))`:
  -- `shiftAlg (loPt x₀ x₁ x₂ 0)` fixes `dl a` and `dl' c`!
  have hshift_dl : ∀ a : Fin 2,
      shiftAlg (loPt x₀ x₁ x₂ 0) (dl a) = dl a := fun a => by
    fin_cases a <;> simp [dl, shiftAlg, loPt]
  have hshift_dl' : ∀ c : Fin 2,
      shiftAlg (loPt x₀ x₁ x₂ 0) (dl' c) = dl' c := fun c => by
    fin_cases c <;> simp [dl', shiftAlg, loPt]
  have hdown_dl : ∀ a : Fin 2, down7 (dl a : MvPolynomial (Fin 8) K) = quadD a := fun a => by
    fin_cases a <;> simp [dl, quadD, down7]
  have hdown_dl' : ∀ c : Fin 2, down7 (dl' c : MvPolynomial (Fin 8) K) = quadE c := fun c => by
    fin_cases c <;> simp [dl', quadE, down7]
  have hC_lo : down7 (trAt (loPt x₀ x₁ x₂ 0) C_poly) =
      ∑ a : Fin 2, ∑ c : Fin 2,
        quadD a * quadE c * down7 (shiftAlg (loPt x₀ x₁ x₂ 0) (rename (levelArgs a c) (F0 a c))) := by
    rw [trAt_eq_shiftAlg hMA, hC_eq0, w2Poly, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_mul, map_mul, map_mul, hshift_dl a, hshift_dl' c, map_mul, hdown_dl a, hdown_dl' c]
  have hq_hom : ∀ a c : Fin 2, (quadD a * quadE c : MvPolynomial (Fin 7) K).IsHomogeneous 2 := by
    intro a c
    have hd : (quadD a : MvPolynomial (Fin 7) K).IsHomogeneous 1 := by
      fin_cases a <;> exact (isHomogeneous_X K _).sub (isHomogeneous_X K _)
    have he : (quadE c : MvPolynomial (Fin 7) K).IsHomogeneous 1 := by
      fin_cases c <;> exact (isHomogeneous_X K _).sub (isHomogeneous_X K _)
    exact hd.mul he
  have heval_zero : ∀ a c : Fin 2,
      eval 0 (down7 (shiftAlg (loPt x₀ x₁ x₂ 0) (rename (levelArgs a c) (F0 a c)))) =
        eval ![x₀, x₁, x₂, 0] (F0 a c) := fun a c => by
    rw [eval_down7_zero, eval_shiftAlg, eval_rename]
    congr 2; funext i; fin_cases a <;> fin_cases c <;> fin_cases i <;>
      simp [levelArgs, barSlot, barSlot', loPt]
  -- Since each summand is `quadD a * quadE c * q_{a,c}` where `quadD a * quadE c` is homogeneous
  -- of degree 2, `homogeneousComponent 0 = 0`, `homogeneousComponent 1 = 0`, and
  -- `homogeneousComponent 2 = ∑ a c, quadD a * quadE c * C (eval 0 q_{a,c})`!
  have hhc_mul : ∀ (p q : MvPolynomial (Fin 7) K), p.IsHomogeneous 2 →
      homogeneousComponent 0 (p * q) = 0 ∧
      homogeneousComponent 1 (p * q) = 0 ∧
      homogeneousComponent 2 (p * q) = C (eval 0 q) * p := by
    intro p q hp
    have hq_sum : p * q = ∑ k ∈ Finset.range (q.totalDegree + 1), p * homogeneousComponent k q := by
      conv_lhs => rw [← sum_homogeneousComponent q]
      rw [Finset.mul_sum]
    have hcomp : ∀ n : ℕ, homogeneousComponent n (p * q) =
        ∑ k ∈ Finset.range (q.totalDegree + 1),
          if 2 + k = n then p * homogeneousComponent k q else 0 := fun n => by
      rw [hq_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hhom := hp.mul (homogeneousComponent_isHomogeneous k q)
      by_cases hkn : 2 + k = n
      · rw [ite_eq_left_iff.mpr (fun h => absurd hkn h), ← hkn, homogeneousComponent_of_mem hhom,
          ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hkn)]
        rw [homogeneousComponent_eq_zero']
        intro m hm
        have := hhom (mem_support_iff.mp hm)
        rw [Finsupp.degree_apply,
          Finset.sum_subset (Finset.subset_univ _) (fun _ _ hx => Finsupp.notMem_support_iff.mp hx)]
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at this
        simp at this
        rw [this]; exact hkn
    refine ⟨?_, ?_, ?_⟩
    · rw [hcomp 0]; exact Finset.sum_eq_zero fun k _ => by simp
    · rw [hcomp 1]; exact Finset.sum_eq_zero fun k _ => by
        rw [ite_eq_right_iff.mpr (fun h => by omega)]
    · rw [hcomp 2, Finset.sum_eq_single 0]
      · simp [homogeneousComponent_zero, eval_zero, MvPolynomial.constantCoeff_eq, mul_comm]
      · intro k _ hk; rw [ite_eq_right_iff.mpr (fun h => by omega)]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h
  refine ⟨?_, ?_, fun a c => eval ![x₀, x₁, x₂, 0] (F0 a c), ⟨a₀, c₀, hx⟩, ?_⟩
  · rw [hC_lo, map_sum]
    refine Finset.sum_eq_zero fun a _ => by
      rw [map_sum]; exact Finset.sum_eq_zero fun c _ => (hhc_mul _ _ (hq_hom a c)).1
  · rw [hC_lo, map_sum]
    refine Finset.sum_eq_zero fun a _ => by
      rw [map_sum]; exact Finset.sum_eq_zero fun c _ => (hhc_mul _ _ (hq_hom a c)).2.1
  · rw [hC_lo, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [(hhc_mul _ _ (hq_hom a c)).2.2, heval_zero a c]
    ring

/-! ## Theorem 93.4: upper vertex exclusion -/

private theorem not_vertex_case1 [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (hGA : GenericAgree (evalP R)) (hsp : SplitLevel R) (D : SplitDatum R)
    (hV_up : ∀ v : Fin 7, gUpPoly R D.γ D.δ v = 0) {yStar : K} (hδ_eq : D.δ = C (-yStar) * D.γ)
    {C_poly : MvPolynomial (Fin 8) K} (hC0 : C_poly ≠ 0) (hCMA : PolyMA C_poly)
    (ha3_eq : ∀ a₁ a₂ : K, eval ![0, a₁, a₂, 0] D.γ ≠ 0 →
      -eval ![0, a₁, a₂, 0] D.δ / eval ![0, a₁, a₂, 0] D.γ = yStar)
    (ha4_eq : ∀ a₁ a₂ : K, eval ![a₁, a₂, yStar, 0] (levelPivot R) ≠ 0 →
      -eval ![a₁, a₂, yStar, 0] (levelConst R) / eval ![a₁, a₂, yStar, 0] (levelPivot R) = yStar)
    (hzs_trAt : ∀ x₀ x₁ x₂ : K,
      zs 7 (trAt (loPt x₀ x₁ x₂ yStar) R) = trAt (loPt x₀ x₁ x₂ 0) C_poly)
    (hcase1 : ∃ v : Fin 7, gLoPoly R D.γ D.δ v ≠ 0) (h931 : Prop931 (K := K)) : False := by
    have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
    obtain ⟨a₀, a₁, a₂, hγv, hPv, hPupv, _, ha3, ha4, _, hloIff, hupIff⟩ :=
      exists_generic_levelDatum hR hGA D 1 (by simp) one_ne_zero
    have h3 : -eval ![0, a₁, a₂, 0] D.δ / eval ![0, a₁, a₂, 0] D.γ = yStar := ha3_eq a₁ a₂ hγv
    rw [h3] at hPupv ha3 ha4
    have h4 : -eval ![a₁, a₂, yStar, 0] (levelConst R) / eval ![a₁, a₂, yStar, 0] (levelPivot R) = yStar :=
      ha4_eq a₁ a₂ hPupv
    rw [h4] at ha4
    have hloS : slope (evalP R) (loPt a₀ a₁ a₂ 0) ≠ 0 := by rwa [slope_evalP_loPt hR]
    have hupS : slope (evalP R) (loPt a₁ a₂ yStar 0) ≠ 0 := by rwa [slope_evalP_loPt hR]
    set Plo := trAt (loPt a₀ a₁ a₂ yStar) R
    set Pup := trAt (loPt a₁ a₂ yStar yStar) R
    have hcons := formalPairCons_of_levelDatum hR hGA hloS ha3 hupS ha4
    have hPlo0 : eval 0 Plo = 0 := by
      change eval (fun _ => (0 : K)) (trAt _ R) = 0
      rw [eval_zero_trAt hR, ha3]; exact eval_loPt_solve hR hloS
    have hPup0 : eval 0 Pup = 0 := by
      change eval (fun _ => (0 : K)) (trAt _ R) = 0
      rw [eval_zero_trAt hR, congrArg (loPt a₁ a₂ yStar) ha4]; exact eval_loPt_solve hR hupS
    have hPloA : eval 0 (pderiv 7 Plo) ≠ 0 := by
      change eval (fun _ => (0 : K)) (pderiv 7 (trAt _ R)) ≠ 0
      have := grad_trAt_zero hR (loPt a₀ a₁ a₂ yStar) 7
      unfold O2Thm5Segre.grad at this
      rw [this]
      have h7 : rename levelMap (pderiv 7 R) = levelPivot R := by
        rw [levelPivot, levelPoly, pderiv_rename_sum, Finset.sum_eq_single (7 : Fin 8)]
        · simp [levelMap]
        · intro b _ hb; rw [ite_eq_right_iff]; intro h; exfalso; revert hb h; fin_cases b <;> decide
        · intro h; exact absurd (Finset.mem_univ _) h
      have hl : loPt a₀ a₁ a₂ yStar = ![a₀, a₁, a₂, yStar] ∘ levelMap := by
        funext i; fin_cases i <;> simp [loPt, levelMap]
      have he : eval (loPt a₀ a₁ a₂ yStar) (pderiv 7 R) = eval ![a₀, a₁, a₂, yStar] (levelPivot R) := by
        rw [← h7, eval_rename, hl]
      rw [he, eval_levelPivot_indep hR]; exact hPv
    have hPupA : eval 0 (pderiv 7 Pup) ≠ 0 := by
      change eval (fun _ => (0 : K)) (pderiv 7 (trAt _ R)) ≠ 0
      have := grad_trAt_zero hR (loPt a₁ a₂ yStar yStar) 7
      unfold O2Thm5Segre.grad at this
      rw [this]
      have h7 : rename levelMap (pderiv 7 R) = levelPivot R := by
        rw [levelPivot, levelPoly, pderiv_rename_sum, Finset.sum_eq_single (7 : Fin 8)]
        · simp [levelMap]
        · intro b _ hb; rw [ite_eq_right_iff]; intro h; exfalso; revert hb h; fin_cases b <;> decide
        · intro h; exact absurd (Finset.mem_univ _) h
      have hl : loPt a₁ a₂ yStar yStar = ![a₁, a₂, yStar, yStar] ∘ levelMap := by
        funext i; fin_cases i <;> simp [loPt, levelMap]
      have he : eval (loPt a₁ a₂ yStar yStar) (pderiv 7 R) = eval ![a₁, a₂, yStar, yStar] (levelPivot R) := by
        rw [← h7, eval_rename, hl]
      rw [he, eval_levelPivot_indep hR]; exact hPupv
    -- `solvedPS Pup ≠ 0` (since `zs 7 Pup = trAt ... C_poly ≠ 0`)
    have hPupB_ne : down7 (zs 7 Pup) ≠ 0 := by
      intro h0'
      have h1 : zs 7 Pup = 0 := by
        rw [← up7_down7_of_notMem (notMem_vars_zs_self 7 Pup), h0', map_zero]
      rw [hzs_trAt, trAt_eq_shiftAlg hCMA] at h1
      apply hC0
      have hinv : (shiftAlg (-loPt a₁ a₂ yStar 0)).comp (shiftAlg (loPt a₁ a₂ yStar 0)) =
          AlgHom.id K (MvPolynomial (Fin 8) K) := by
        apply MvPolynomial.algHom_ext; intro i; simp [shiftAlg, add_assoc]
      have h2 := AlgHom.congr_fun hinv C_poly
      simp only [AlgHom.comp_apply, AlgHom.id_apply] at h2
      rw [← h2, h1, map_zero]
    -- `coeff 1 (solvedPS Pup) = 0` (since all `gUpPoly v = 0`)
    have hup_c1 : PowerSeries.coeff 1 (solvedPS Pup) = 0 := by
      rw [coeff_one_solvedPS hPup0 hPupA]
      refine Finset.sum_eq_zero fun v _ => ?_
      have hv0 : eval 0 (pderiv v.castSucc Pup) = 0 := by
        have h := (hupIff v).mpr (hV_up v)
        rw [h3, h4] at h
        have hg := grad_trAt_zero hR (loPt a₁ a₂ yStar yStar) v.castSucc
        unfold O2Thm5Segre.grad at hg h
        change eval (fun _ => (0 : K)) (pderiv v.castSucc (trAt _ R)) = 0
        exact h
      rw [hv0, neg_zero, zero_div, C_0, zero_mul]
    -- Find minimal `m ≥ 2` with `PowerSeries.coeff m (solvedPS Pup) ≠ 0`
    have hPup_ne : solvedPS Pup ≠ 0 := by
      intro h0'
      have hm := dilate7_mul_solvedPS hPupA
      rw [h0', mul_zero, eq_comm, neg_eq_zero] at hm
      apply hPupB_ne
      ext d
      have := congrArg (fun p => (PowerSeries.coeff (Finsupp.degree d) p).coeff d) hm
      rw [coeff_dilate7, coeff_homogeneousComponent, ite_eq_left_iff.mpr (fun h => absurd rfl h),
        map_zero, AddMonoidAlgebra.coeff_zero] at this
      exact this
    have hex_m : ∃ m : ℕ, PowerSeries.coeff m (solvedPS Pup) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hPup_ne (PowerSeries.ext fun m => by rw [hall m, map_zero])
    classical
    let m := Nat.find hex_m
    have hm_ne : PowerSeries.coeff m (solvedPS Pup) ≠ 0 := Nat.find_spec hex_m
    have hm_min : ∀ k < m, PowerSeries.coeff k (solvedPS Pup) = 0 :=
      fun k hk => Classical.not_not.mp (Nat.find_min hex_m hk)
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have : m = 0 ∨ m = 1 := by omega
      rcases this with h0' | h1'
      · exact hm_ne (by rw [h0', PowerSeries.coeff_zero_eq_constantCoeff]; exact (isFormalRule_solvedPS hPup0 hPupA).1)
      · exact hm_ne (by rw [h1']; exact hup_c1)
    -- By compatibility (`compat_solvedPS_sub_restrict` with `F = ∅`), `coeff m (solvedPS Pup)` is multiaffine!
    have hres_empty : psRestrictF ∅ (solvedPS Pup) = 0 := by
      refine PowerSeries.ext fun k => ?_
      simp only [psRestrictF, PowerSeries.coeff_mk, map_zero]
      cases k with
      | zero =>
        rw [PowerSeries.coeff_zero_eq_constantCoeff, (isFormalRule_solvedPS hPup0 hPupA).1, map_zero]
      | succ k' =>
        have hhom := (isFormalRule_solvedPS hPup0 hPupA).2 (k' + 1)
        rw [(PowerSeries.coeff (k' + 1) (solvedPS Pup)).as_sum, map_sum]
        refine Finset.sum_eq_zero fun d hd => ?_
        have hdeg : ∑ i : Fin 7, d i = k' + 1 := by
          have := hhom (mem_support_iff.mp hd)
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at this
          simpa using this
        obtain ⟨i, -, hi⟩ : ∃ i ∈ (Finset.univ : Finset (Fin 7)), d i ≠ 0 := by
          by_contra h; push Not at h
          have : ∑ i : Fin 7, d i = 0 := Finset.sum_eq_zero fun i hi => h i hi
          omega
        rw [monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
        have h0' : restrictF ∅ ((X i : MvPolynomial (Fin 7) K) ^ d i) = 0 := by
          rw [map_pow, restrictF, aeval_X,
            ite_eq_right_iff.mpr (fun h => absurd h (Finset.notMem_empty _)), zero_pow hi]
        rw [Finset.prod_eq_zero (Finset.mem_univ i) h0', mul_zero]
    have hcompat := (compat_solvedPS_sub_restrict (polyMA_trAt _ R) hPup0 hPupA ∅
      (fun k hk => by rw [hres_empty, sub_zero]; exact hm_min k hk)).1
    have hQ_ma : ∀ v : Fin 7, (PowerSeries.coeff m (solvedPS Pup)).degreeOf v ≤ 1 := fun v => by
      have := hcompat v (Finset.notMem_empty v)
      rwa [hres_empty, sub_zero] at this
    have hm7 : m ≤ 7 := by
      have hsupp : (PowerSeries.coeff m (solvedPS Pup)).support.Nonempty :=
        MvPolynomial.support_nonempty.mpr hm_ne
      obtain ⟨d, hd⟩ := hsupp
      have hdeg : ∑ i : Fin 7, d i = m := by
        have := (isFormalRule_solvedPS hPup0 hPupA).2 m (mem_support_iff.mp hd)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at this
        simpa using this
      have hle : ∀ i : Fin 7, d i ≤ 1 := fun i => (monomial_le_degreeOf i hd).trans (hQ_ma i)
      have hsum_le : ∑ i : Fin 7, d i ≤ ∑ _i : Fin 7, 1 :=
        Finset.sum_le_sum fun i _ => hle i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum_le
      omega
    -- Apply `first_deviation` against `(solvedPS Plo, 0)`!
    have h0_rule : IsFormalRule (0 : PS 7 K) := ⟨by simp, fun k => by simp [isHomogeneous_zero]⟩
    have htop0 : ∀ l : Fin 4, topPS (solvedPS Plo) 0 l = 0 := fun l => by
      refine PowerSeries.ext fun k => ?_; simp [topPS, evalPS7]
    have hQ_cons : ∀ i j : Fin 4,
        aeval (upLin (PowerSeries.coeff 1 (solvedPS Plo)) i) (PowerSeries.coeff m (solvedPS Pup)) =
        aeval (upLin (PowerSeries.coeff 1 (solvedPS Plo)) j) (PowerSeries.coeff m (solvedPS Pup)) := by
      intro i j
      have h1 := first_deviation (isFormalRule_solvedPS hPlo0 hPloA)
        (isFormalRule_solvedPS hPup0 hPupA) (isFormalRule_solvedPS hPlo0 hPloA) h0_rule hm2
        (fun _ _ => rfl) (fun k hk => by rw [hm_min k hk, map_zero])
        (h := 0) (by rw [hup_c1]; simp) i
      have h2 := first_deviation (isFormalRule_solvedPS hPlo0 hPloA)
        (isFormalRule_solvedPS hPup0 hPupA) (isFormalRule_solvedPS hPlo0 hPloA) h0_rule hm2
        (fun _ _ => rfl) (fun k hk => by rw [hm_min k hk, map_zero])
        (h := 0) (by rw [hup_c1]; simp) j
      simp only [htop0, map_zero, sub_zero, pairLinOp, Pi.zero_apply, zero_mul, add_zero] at h1 h2
      rw [← h1, ← h2, hcons i j]
    -- Now check the hypotheses of `Prop931` on `g v := -eval 0 (pderiv v.castSucc Plo) / eval 0 (pderiv 7 Plo)`!
    let g : Fin 7 → K := fun v => -eval 0 (pderiv v.castSucc Plo) / eval 0 (pderiv 7 Plo)
    have hlo_c1 : PowerSeries.coeff 1 (solvedPS Plo) = ∑ v : Fin 7, C (g v) * X v :=
      coeff_one_solvedPS hPlo0 hPloA
    have hg_ne : g ≠ 0 := by
      obtain ⟨v, hv⟩ := hcase1
      intro h0'
      have hgv := congrFun h0' v
      dsimp only [g] at hgv
      have hp0 : eval 0 (pderiv v.castSucc Plo) = 0 := by
        have := (div_eq_zero_iff.mp hgv).resolve_right hPloA
        exact neg_eq_zero.mp this
      have hlo_v := (hloIff v).mp (by
        rw [h3]; exact hp0)
      exact hv hlo_v
    have hg0 : g 0 = 0 := by
      dsimp only [g]
      have h0' := (hloIff 0).mpr (gLoPoly_zero_eq_zero hR hsp D.hγδ D.hPne)
      rw [h3] at h0'
      have : eval 0 (pderiv (0 : Fin 7).castSucc Plo) = 0 := h0'
      rw [this, neg_zero, zero_div]
    have hg_sum1 : g 1 + g 2 + g 3 = 0 := by
      have hw1 : wronsk1 D.γ D.δ = 0 := by
        unfold wronsk1; rw [hδ_eq, pderiv_C_mul]; ring
      have hsm := levelPivot_mul_wronsk1 D
      rw [hw1, mul_zero] at hsm
      have hs0 := (mul_eq_zero.mp hsm.symm).resolve_left D.hγne
      have hev := congrArg (MvPolynomial.eval ![a₀, a₁, a₂, 0]) hs0
      simp only [map_add, map_zero, eval_gLoPoly hR D.hγ0 D.hδ0 _ a₀ a₁ a₂ hγv, h3] at hev
      have hsum_p : eval (loPt a₀ a₁ a₂ yStar) (pderiv (1 : Fin 7).castSucc R) +
          eval (loPt a₀ a₁ a₂ yStar) (pderiv (2 : Fin 7).castSucc R) +
          eval (loPt a₀ a₁ a₂ yStar) (pderiv (3 : Fin 7).castSucc R) = 0 := by
        have : eval ![0, a₁, a₂, 0] D.γ * (eval (loPt a₀ a₁ a₂ yStar) (pderiv (1 : Fin 7).castSucc R) +
            eval (loPt a₀ a₁ a₂ yStar) (pderiv (2 : Fin 7).castSucc R) +
            eval (loPt a₀ a₁ a₂ yStar) (pderiv (3 : Fin 7).castSucc R)) = 0 := by linear_combination hev
        exact (mul_eq_zero.mp this).resolve_left hγv
      have htr : ∀ v : Fin 7, eval 0 (pderiv v.castSucc Plo) =
          eval (loPt a₀ a₁ a₂ yStar) (pderiv v.castSucc R) := fun v => by
        have := grad_trAt_zero hR (loPt a₀ a₁ a₂ yStar) v.castSucc
        exact this
      dsimp only [g]
      rw [htr 1, htr 2, htr 3]
      field_simp [hPloA]
      linear_combination -hsum_p
    have hg_sum2 : g 4 + g 5 + g 6 = 0 := by
      have hw2 : wronsk2 D.γ D.δ = 0 := by
        unfold wronsk2; rw [hδ_eq, pderiv_C_mul]; ring
      have hsm := levelPivot_mul_wronsk2 D
      rw [hw2, mul_zero] at hsm
      have hs0 := (mul_eq_zero.mp hsm.symm).resolve_left D.hγne
      have hev := congrArg (MvPolynomial.eval ![a₀, a₁, a₂, 0]) hs0
      simp only [map_add, map_zero, eval_gLoPoly hR D.hγ0 D.hδ0 _ a₀ a₁ a₂ hγv, h3] at hev
      have hsum_p : eval (loPt a₀ a₁ a₂ yStar) (pderiv (4 : Fin 7).castSucc R) +
          eval (loPt a₀ a₁ a₂ yStar) (pderiv (5 : Fin 7).castSucc R) +
          eval (loPt a₀ a₁ a₂ yStar) (pderiv (6 : Fin 7).castSucc R) = 0 := by
        have : eval ![0, a₁, a₂, 0] D.γ * (eval (loPt a₀ a₁ a₂ yStar) (pderiv (4 : Fin 7).castSucc R) +
            eval (loPt a₀ a₁ a₂ yStar) (pderiv (5 : Fin 7).castSucc R) +
            eval (loPt a₀ a₁ a₂ yStar) (pderiv (6 : Fin 7).castSucc R)) = 0 := by linear_combination hev
        exact (mul_eq_zero.mp this).resolve_left hγv
      have htr : ∀ v : Fin 7, eval 0 (pderiv v.castSucc Plo) =
          eval (loPt a₀ a₁ a₂ yStar) (pderiv v.castSucc R) := fun v =>
        grad_trAt_zero hR (loPt a₀ a₁ a₂ yStar) v.castSucc
      dsimp only [g]
      rw [htr 4, htr 5, htr 6]
      field_simp [hPloA]
      linear_combination -hsum_p
    rw [hlo_c1] at hQ_cons
    exact hm_ne (h931 g hg_ne hg0 hg_sum1 hg_sum2 m hm2 hm7
      (PowerSeries.coeff m (solvedPS Pup)) ((isFormalRule_solvedPS hPup0 hPupA).2 m) hQ_ma hQ_cons)

private theorem not_vertex_case2 [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (hGA : GenericAgree (evalP R)) (D : SplitDatum R)
    (hV_up : ∀ v : Fin 7, gUpPoly R D.γ D.δ v = 0) {yStar : K} (hδ_eq : D.δ = C (-yStar) * D.γ)
    {C_poly : MvPolynomial (Fin 8) K} (hC_def : C_poly = zs 7 R + C yStar * pderiv 7 R)
    (hC0 : C_poly ≠ 0) (hC7 : (7 : Fin 8) ∉ C_poly.vars)
    (hCMA : PolyMA C_poly) (hC_alpha : TypeAlpha C_poly)
    (ha3_eq : ∀ a₁ a₂ : K, eval ![0, a₁, a₂, 0] D.γ ≠ 0 →
      -eval ![0, a₁, a₂, 0] D.δ / eval ![0, a₁, a₂, 0] D.γ = yStar)
    (ha4_eq : ∀ a₁ a₂ : K, eval ![a₁, a₂, yStar, 0] (levelPivot R) ≠ 0 →
      -eval ![a₁, a₂, yStar, 0] (levelConst R) / eval ![a₁, a₂, yStar, 0] (levelPivot R) = yStar)
    (hzs_trAt : ∀ x₀ x₁ x₂ : K,
      zs 7 (trAt (loPt x₀ x₁ x₂ yStar) R) = trAt (loPt x₀ x₁ x₂ 0) C_poly)
    (hcase1 : ∀ v : Fin 7, gLoPoly R D.γ D.δ v = 0) (h933 : Prop933 (K := K)) : False := by
    have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
    have hC_W2 : C_poly ∈ levelIdeal (K := K) ^ 2 := by
      change O2ConjS.InW2 C_poly
      rw [inW2_iff_lgrad hCMA hC_alpha]
      intro v
      refine Fin.lastCases ?_ ?_ v
      · unfold lgrad
        rw [show Fin.last 7 = (7 : Fin 8) from rfl, pderiv_eq_zero_of_notMem_vars hC7, map_zero]
      · intro u
        unfold lgrad
        have hmul : D.γ * rename levelMap (pderiv u.castSucc C_poly) = 0 := by
          have h1 : rename levelMap (pderiv u.castSucc C_poly) =
              lvGradB R u + C yStar * lvGradA R u := by
            rw [hC_def, map_add, pderiv_C_mul, map_add, map_mul, rename_C]
            have hA : rename levelMap (pderiv u.castSucc (pderiv 7 R)) = lvGradA R u := by
              rw [IntegrableSystems.CubeType.ParityPencil.pderiv_comm u.castSucc 7]
              unfold lvGradA
              rw [pderiv_rename_sum, Finset.sum_eq_single (7 : Fin 8)]
              · simp [levelMap]
              · intro b _ hb; rw [ite_eq_right_iff]; intro h; exfalso; revert hb h; fin_cases b <;> decide
              · intro h; exact absurd (Finset.mem_univ _) h
            have hB : rename levelMap (pderiv u.castSucc (zs 7 R)) = lvGradB R u := by
              have h := (aff_of_degreeOf_le (hR 7)).eq.1
              have hd := congrArg (pderiv u.castSucc) h
              rw [map_add, pderiv_mul,
                pderiv_X_of_ne (show (7 : Fin 8) ≠ u.castSucc from (Fin.castSucc_ne_last u).symm),
                zero_mul, zero_add] at hd
              have hren := congrArg (rename levelMap) hd
              rw [map_add, map_mul, rename_X] at hren
              rw [hA, show levelMap 7 = (3 : Fin 4) from rfl] at hren
              unfold lvGradB; linear_combination -hren
            rw [hA, hB]
          rw [h1]
          have hgu := hcase1 u
          unfold gLoPoly at hgu
          have hCneg : (C (-yStar) : MvPolynomial (Fin 4) K) = -C yStar := map_neg C yStar
          linear_combination hgu + lvGradA R u * hδ_eq + D.γ * lvGradA R u * hCneg
        exact (mul_eq_zero.mp hmul).resolve_left D.hγne
    obtain ⟨H, hH3, hHne, hHspec⟩ := lemma932 hCMA hC7 hC_W2 hC0
    obtain ⟨a₀, a₁, a₂, hγv, hPv, hPupv, hHv, ha3, ha4, _, _, hupIff⟩ :=
      exists_generic_levelDatum hR hGA D H hH3 hHne
    have h3 : -eval ![0, a₁, a₂, 0] D.δ / eval ![0, a₁, a₂, 0] D.γ = yStar := ha3_eq a₁ a₂ hγv
    rw [h3] at hPupv ha3 ha4
    have h4 : -eval ![a₁, a₂, yStar, 0] (levelConst R) / eval ![a₁, a₂, yStar, 0] (levelPivot R) = yStar :=
      ha4_eq a₁ a₂ hPupv
    rw [h4] at ha4
    have hloS : slope (evalP R) (loPt a₀ a₁ a₂ 0) ≠ 0 := by rwa [slope_evalP_loPt hR]
    have hupS : slope (evalP R) (loPt a₁ a₂ yStar 0) ≠ 0 := by rwa [slope_evalP_loPt hR]
    set Plo := trAt (loPt a₀ a₁ a₂ yStar) R
    set Pup := trAt (loPt a₁ a₂ yStar yStar) R
    have hcons := formalPairCons_of_levelDatum hR hGA hloS ha3 hupS ha4
    have hPlo0 : eval 0 Plo = 0 := by
      change eval (fun _ => (0 : K)) (trAt _ R) = 0
      rw [eval_zero_trAt hR, ha3]; exact eval_loPt_solve hR hloS
    have hPup0 : eval 0 Pup = 0 := by
      change eval (fun _ => (0 : K)) (trAt _ R) = 0
      rw [eval_zero_trAt hR, congrArg (loPt a₁ a₂ yStar) ha4]; exact eval_loPt_solve hR hupS
    have hPloA : eval 0 (pderiv 7 Plo) ≠ 0 := by
      change eval (fun _ => (0 : K)) (pderiv 7 (trAt _ R)) ≠ 0
      have := grad_trAt_zero hR (loPt a₀ a₁ a₂ yStar) 7
      unfold O2Thm5Segre.grad at this; rw [this]
      have h7 : rename levelMap (pderiv 7 R) = levelPivot R := by
        rw [levelPivot, levelPoly, pderiv_rename_sum, Finset.sum_eq_single (7 : Fin 8)]
        · simp [levelMap]
        · intro b _ hb; rw [ite_eq_right_iff]; intro h; exfalso; revert hb h; fin_cases b <;> decide
        · intro h; exact absurd (Finset.mem_univ _) h
      have hl : loPt a₀ a₁ a₂ yStar = ![a₀, a₁, a₂, yStar] ∘ levelMap := by
        funext i; fin_cases i <;> simp [loPt, levelMap]
      have he : eval (loPt a₀ a₁ a₂ yStar) (pderiv 7 R) = eval ![a₀, a₁, a₂, yStar] (levelPivot R) := by
        rw [← h7, eval_rename, hl]
      rw [he, eval_levelPivot_indep hR]; exact hPv
    have hPupA : eval 0 (pderiv 7 Pup) ≠ 0 := by
      change eval (fun _ => (0 : K)) (pderiv 7 (trAt _ R)) ≠ 0
      have := grad_trAt_zero hR (loPt a₁ a₂ yStar yStar) 7
      unfold O2Thm5Segre.grad at this; rw [this]
      have h7 : rename levelMap (pderiv 7 R) = levelPivot R := by
        rw [levelPivot, levelPoly, pderiv_rename_sum, Finset.sum_eq_single (7 : Fin 8)]
        · simp [levelMap]
        · intro b _ hb; rw [ite_eq_right_iff]; intro h; exfalso; revert hb h; fin_cases b <;> decide
        · intro h; exact absurd (Finset.mem_univ _) h
      have hl : loPt a₁ a₂ yStar yStar = ![a₁, a₂, yStar, yStar] ∘ levelMap := by
        funext i; fin_cases i <;> simp [loPt, levelMap]
      have he : eval (loPt a₁ a₂ yStar yStar) (pderiv 7 R) = eval ![a₁, a₂, yStar, yStar] (levelPivot R) := by
        rw [← h7, eval_rename, hl]
      rw [he, eval_levelPivot_indep hR]; exact hPupv
    -- By `hHspec`, `C_lo := down7 (zs 7 Plo)` has `hc 0 = 0`, `hc 1 = 0`, `hc 2 = ∑ b * quadD * quadE ≠ 0`!
    obtain ⟨hlo_hc0, hlo_hc1, b0, hb0_ne, hlo_hc2⟩ := hHspec a₀ a₁ a₂ hHv
    have hClo_eq : down7 (zs 7 Plo) = down7 (trAt (loPt a₀ a₁ a₂ 0) C_poly) := by
      rw [hzs_trAt]
    -- So `coeff 1 (solvedPS Plo) = 0` and `coeff 2 (solvedPS Plo) = C (-A(0)⁻¹) * ∑ b0 * quadD * quadE`!
    set c_lo : K := -(eval 0 (pderiv 7 Plo))⁻¹
    have hc_lo_ne : c_lo ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hPloA)
    have hlo_c1 : PowerSeries.coeff 1 (solvedPS Plo) = 0 := by
      have hm := congrArg (PowerSeries.coeff 1) (dilate7_mul_solvedPS hPloA)
      rw [PowerSeries.coeff_mul, map_neg, coeff_dilate7, hClo_eq, hlo_hc1, neg_zero] at hm
      have hanti : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
      rw [hanti, Finset.sum_pair (by decide)] at hm
      dsimp only at hm
      rw [PowerSeries.coeff_zero_eq_constantCoeff, (isFormalRule_solvedPS hPlo0 hPloA).1,
        mul_zero, add_zero, constantCoeff_dilate7, eval_down7_zero] at hm
      exact (mul_eq_zero.mp hm).resolve_left (C_ne_zero.mpr hPloA)
    have hlo_c2 : PowerSeries.coeff 2 (solvedPS Plo) =
        ∑ a : Fin 2, ∑ c : Fin 2, C (c_lo * b0 a c) * quadD a * quadE c := by
      have hm := congrArg (PowerSeries.coeff 2) (dilate7_mul_solvedPS hPloA)
      rw [PowerSeries.coeff_mul, map_neg, coeff_dilate7, hClo_eq, hlo_hc2] at hm
      have hanti : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
      rw [hanti, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hm
      dsimp only at hm
      rw [hlo_c1, mul_zero, zero_add, PowerSeries.coeff_zero_eq_constantCoeff,
        (isFormalRule_solvedPS hPlo0 hPloA).1, mul_zero, add_zero,
        constantCoeff_dilate7, eval_down7_zero] at hm
      have hinv : PowerSeries.coeff 2 (solvedPS Plo) =
          C (eval 0 (pderiv 7 Plo))⁻¹ * (C (eval 0 (pderiv 7 Plo)) * PowerSeries.coeff 2 (solvedPS Plo)) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hPloA, map_one, one_mul]
      rw [hinv, hm, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [c_lo, map_mul, map_neg]; ring
    set β : MvPolynomial (Fin 7) K :=
      ∑ a : Fin 2, ∑ c : Fin 2, C (c_lo * b0 a c) * quadD a * quadE c
    -- Now `C_up := down7 (zs 7 Pup)` is nonzero, multiaffine, and has `hc 0 = 0`, `hc 1 = 0`.
    set C_up : MvPolynomial (Fin 7) K := down7 (zs 7 Pup)
    have hCup_ne : C_up ≠ 0 := by
      intro h0'
      dsimp only [C_up] at h0'
      have h1 : zs 7 Pup = 0 := by
        rw [← up7_down7_of_notMem (notMem_vars_zs_self 7 Pup), h0', map_zero]
      rw [hzs_trAt, trAt_eq_shiftAlg hCMA] at h1
      apply hC0
      have hinv : (shiftAlg (-loPt a₁ a₂ yStar 0)).comp (shiftAlg (loPt a₁ a₂ yStar 0)) =
          AlgHom.id K (MvPolynomial (Fin 8) K) := by
        apply MvPolynomial.algHom_ext; intro i; simp [shiftAlg, add_assoc]
      have h2 := AlgHom.congr_fun hinv C_poly
      simp only [AlgHom.comp_apply, AlgHom.id_apply] at h2
      rw [← h2, h1, map_zero]
    have hCup_ma : ∀ v : Fin 7, C_up.degreeOf v ≤ 1 := fun v =>
      (degreeOf_down7_le v _).trans
        (aff_zs (Fin.castSucc_ne_last v).symm (aff_of_degreeOf_le (polyMA_trAt _ R v.castSucc))).degreeOf_le
    have hCup_deg2 : ∀ m ∈ C_up.support, 2 ≤ Finsupp.degree m := by
      intro m hm
      by_contra hlt
      have : Finsupp.degree m = 0 ∨ Finsupp.degree m = 1 := by omega
      rcases this with hd0 | hd1
      · have hm0 : m = 0 := by
          ext i
          have hle : m i ≤ Finsupp.degree m := by
            rw [Finsupp.degree_apply,
              Finset.sum_subset (Finset.subset_univ _) (fun _ _ hx => Finsupp.notMem_support_iff.mp hx)]
            exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          rw [Finsupp.zero_apply]; omega
        rw [hm0, mem_support_iff] at hm
        have h0' : C_up.coeff 0 = 0 := by
          rw [← constantCoeff_eq, ← eval_zero, eval_down7_zero, zs, eval_aeval_subst]
          have : (fun i : Fin 8 => eval (0 : Fin 8 → K) (update X 7 0 i)) = 0 := by
            funext i; fin_cases i <;> simp [update]
          rw [this]; exact hPup0
        exact hm h0'
      · -- degree 1: `m = single v 1`, and `C_up.coeff (single v 1) = eval 0 (pderiv v.castSucc Pup) = 0`!
        have hsum : ∑ i : Fin 7, m i = 1 := by
          rw [Finsupp.degree_apply,
            Finset.sum_subset (Finset.subset_univ _) (fun _ _ hx => Finsupp.notMem_support_iff.mp hx)] at hd1
          exact hd1
        obtain ⟨v, -, hv⟩ : ∃ v ∈ (Finset.univ : Finset (Fin 7)), 0 < m v := by
          by_contra h; push Not at h
          have : ∑ i : Fin 7, m i = 0 := Finset.sum_eq_zero fun i hi => Nat.eq_zero_of_le_zero (h i hi)
          omega
        have hmv : m = Finsupp.single v 1 := by
          ext w
          by_cases hw : w = v
          · subst hw; rw [Finsupp.single_eq_same]
            have := Finset.single_le_sum (f := fun u : Fin 7 => m u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
            omega
          · rw [Finsupp.single_eq_of_ne hw]
            have := Finset.add_le_sum (f := fun u : Fin 7 => m u) (s := Finset.univ)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ w) (Finset.mem_univ v) hw
            omega
        rw [hmv, mem_support_iff] at hm
        have h1' : C_up.coeff (Finsupp.single v 1) = 0 := by
          have hd := congrArg (MvPolynomial.eval 0) (pderiv_down7 v (zs 7 Pup))
          have hd0 : eval 0 (pderiv v C_up) = C_up.coeff (Finsupp.single v 1) := by
            rw [eval_zero, constantCoeff_eq, coeff_pderiv]; simp
          rw [← hd0, hd, eval_down7_zero, zs,
            pderiv_aeval_comm (loc_zs (show (7 : Fin 8) ≠ v.castSucc from (Fin.castSucc_ne_last v).symm)),
            eval_aeval_subst]
          have : (fun i : Fin 8 => eval (0 : Fin 8 → K) (update X 7 0 i)) = 0 := by
            funext i; fin_cases i <;> simp [update]
          rw [this]
          have h := (hupIff v).mpr (hV_up v)
          rw [h3, h4] at h
          exact h
        exact hm h1'
    -- Show by strong induction on `μ` that `upperWeightPart μ C_up = 0` for all `μ`!
    -- For `μ < 2` or `μ > 10` this is automatic from `hCup_deg2` and `hCup_ma`.
    -- For `2 ≤ μ ≤ 10`, if all `< μ` vanish, then `PowerSeries.coeff μ (topPS Plo Pup l)`
    -- equals `C (-(eval 0 A_up)⁻¹) * aeval (upQuad β l) (upperWeightPart μ C_up)`, so `h933` kills it!
    have hall_zero : ∀ μ : ℕ, upperWeightPart μ C_up = 0 := by
      intro μ
      induction μ using Nat.strong_induction_on with
      | ind μ ih =>
        by_cases hlt2 : μ < 2
        · ext m; rw [coeff_upperWeightPart, AddMonoidAlgebra.coeff_zero]
          split_ifs with hw
          · by_contra hne'
            have hd2 := hCup_deg2 m (mem_support_iff.mpr hne')
            have hle : Finsupp.degree m ≤ upperWeight m := by
              rw [Finsupp.degree_apply,
                Finset.sum_subset (Finset.subset_univ _) (fun _ _ hx => Finsupp.notMem_support_iff.mp hx),
                Fin.sum_univ_seven]
              unfold upperWeight; omega
            omega
          · rfl
        by_cases hgt10 : 10 < μ
        · ext m; rw [coeff_upperWeightPart, AddMonoidAlgebra.coeff_zero]
          split_ifs with hw
          · by_contra hne'
            have hle : ∀ v : Fin 7, m v ≤ 1 := fun v =>
              (monomial_le_degreeOf v (mem_support_iff.mpr hne')).trans (hCup_ma v)
            have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
            have h4 := hle 4; have h5 := hle 5; have h6 := hle 6
            unfold upperWeight at hw; omega
          · rfl
        -- `2 ≤ μ ≤ 10`!
        have hμ2 : 2 ≤ μ := by omega
        have hμ10 : μ ≤ 10 := by omega
        -- Since `upperWeightPart k C_up = 0` for all `k < μ`, every monomial `m ∈ C_up.support`
        -- has `upperWeight m ≥ μ`.
        have hCup_wt : ∀ m ∈ C_up.support, μ ≤ upperWeight m := by
          intro m hm
          by_contra hlt
          have h0' := congrArg (fun p => p.coeff m) (ih (upperWeight m) (by omega))
          rw [coeff_upperWeightPart, ite_eq_left_iff.mpr (fun h => absurd rfl h),
            AddMonoidAlgebra.coeff_zero] at h0'
          exact (mem_support_iff.mp hm) h0'
        -- Also `upPS (solvedPS Plo) l` has `coeff 0 = 0`, and for `s ∈ {4, 5, 6}`, `coeff 1 = 0`
        -- and `coeff 2 = linLow β (upperLow l (s - 4))`!
        have hlow_c01 : ∀ c : Fin 4,
            PowerSeries.coeff 0 (evalPS7 (solvedPS Plo) (lowPS c)) = 0 ∧
            PowerSeries.coeff 1 (evalPS7 (solvedPS Plo) (lowPS c)) = 0 ∧
            PowerSeries.coeff 2 (evalPS7 (solvedPS Plo) (lowPS c)) = linLow β c := by
          intro c
          refine ⟨?_, ?_, ?_⟩
          · rw [PowerSeries.coeff_zero_eq_constantCoeff]
            exact constantCoeff_evalPS7 (isFormalRule_solvedPS hPlo0 hPloA).1 _
          · rw [coeff_one_evalPS7_lowPS (isFormalRule_solvedPS hPlo0 hPloA) c, hlo_c1, linLow, map_zero]
          · simp only [evalPS7, PowerSeries.coeff_mk, Finset.sum_range_succ, Finset.sum_range_zero,
              PowerSeries.coeff_zero_eq_constantCoeff, (isFormalRule_solvedPS hPlo0 hPloA).1,
              hlo_c1, map_zero, zero_add]
            rw [coeff_aeval_homogeneous_eq (constantCoeff_lowPS c)
              ((isFormalRule_solvedPS hPlo0 hPloA).2 2), hlo_c2]
            have hc1 : (fun i : Fin 7 => PowerSeries.coeff 1 (lowPS (K := K) c i)) =
                fun i : Fin 7 => (X (loIdx c i) : MvPolynomial (Fin 11) K) := by
              funext i; simp [lowPS]
            rw [hc1]; dsimp only [β, linLow]
        -- Compute `coeff k (aeval (upPS (solvedPS Plo) l) C_up)` for `k ≤ μ`:
        -- it is `0` for `k < μ`, and `aeval (upQuad β l) (upperWeightPart μ C_up)` for `k = μ`!
        have hcoeff_Cup : ∀ l : Fin 4,
            (∀ k < μ, PowerSeries.coeff k (aeval (upPS (solvedPS Plo) l) C_up) = 0) ∧
            PowerSeries.coeff μ (aeval (upPS (solvedPS Plo) l) C_up) =
              aeval (upQuad β l) (upperWeightPart μ C_up) := by
          intro l
          -- Factor each `upPS l i` as `X^(wt i) * v_i` where `wt i = 1` for `i ≤ 3`, `2` for `i ≥ 4`,
          -- and `constantCoeff (v_i) = upQuad β l i`!
          let wt : Fin 7 → ℕ := ![1, 1, 1, 1, 2, 2, 2]
          have hv_ex : ∀ i : Fin 7, ∃ v : PS 11 K,
              upPS (solvedPS Plo) l i = PowerSeries.X ^ wt i * v ∧
              PowerSeries.constantCoeff v = upQuad β l i := by
            intro i
            fin_cases i
            · exact ⟨PowerSeries.C (X (upIdx l 0)), by simp [upPS, wt], by simp [upQuad]⟩
            · exact ⟨PowerSeries.C (X (upIdx l 1)), by simp [upPS, wt], by simp [upQuad]⟩
            · exact ⟨PowerSeries.C (X (upIdx l 2)), by simp [upPS, wt], by simp [upQuad]⟩
            · exact ⟨PowerSeries.C (X (upIdx l 3)), by simp [upPS, wt], by simp [upQuad]⟩
            · obtain ⟨h0', h1', h2'⟩ := hlow_c01 (upperLow l 0)
              have hcc : PowerSeries.constantCoeff (evalPS7 (solvedPS Plo) (lowPS (upperLow l 0))) = 0 := by
                rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact h0'
              obtain ⟨v1, hv1⟩ := PowerSeries.X_dvd_iff.mpr hcc
              have hv1_0 : PowerSeries.constantCoeff v1 = 0 := by
                have := congrArg (PowerSeries.coeff 1) hv1
                rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff, h1'] at this
                exact this.symm
              obtain ⟨v2, hv2⟩ := PowerSeries.X_dvd_iff.mpr hv1_0
              refine ⟨v2, ?_, ?_⟩
              · change evalPS7 (solvedPS Plo) (lowPS (upperLow l 0)) = PowerSeries.X ^ 2 * v2
                rw [pow_two, hv1, hv2, mul_assoc]
              · have := congrArg (PowerSeries.coeff 2) (hv1.trans (congrArg (PowerSeries.X * ·) hv2))
                rw [← mul_assoc, ← pow_two, PowerSeries.coeff_X_pow_mul',
                  ite_eq_left_iff.mpr (fun h => absurd le_rfl h), Nat.sub_self,
                  PowerSeries.coeff_zero_eq_constantCoeff] at this
                rw [← this, h2']; rfl
            · obtain ⟨h0', h1', h2'⟩ := hlow_c01 (upperLow l 1)
              have hcc : PowerSeries.constantCoeff (evalPS7 (solvedPS Plo) (lowPS (upperLow l 1))) = 0 := by
                rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact h0'
              obtain ⟨v1, hv1⟩ := PowerSeries.X_dvd_iff.mpr hcc
              have hv1_0 : PowerSeries.constantCoeff v1 = 0 := by
                have := congrArg (PowerSeries.coeff 1) hv1
                rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff, h1'] at this
                exact this.symm
              obtain ⟨v2, hv2⟩ := PowerSeries.X_dvd_iff.mpr hv1_0
              refine ⟨v2, ?_, ?_⟩
              · change evalPS7 (solvedPS Plo) (lowPS (upperLow l 1)) = PowerSeries.X ^ 2 * v2
                rw [pow_two, hv1, hv2, mul_assoc]
              · have := congrArg (PowerSeries.coeff 2) (hv1.trans (congrArg (PowerSeries.X * ·) hv2))
                rw [← mul_assoc, ← pow_two, PowerSeries.coeff_X_pow_mul',
                  ite_eq_left_iff.mpr (fun h => absurd le_rfl h), Nat.sub_self,
                  PowerSeries.coeff_zero_eq_constantCoeff] at this
                rw [← this, h2']; rfl
            · obtain ⟨h0', h1', h2'⟩ := hlow_c01 (upperLow l 2)
              have hcc : PowerSeries.constantCoeff (evalPS7 (solvedPS Plo) (lowPS (upperLow l 2))) = 0 := by
                rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact h0'
              obtain ⟨v1, hv1⟩ := PowerSeries.X_dvd_iff.mpr hcc
              have hv1_0 : PowerSeries.constantCoeff v1 = 0 := by
                have := congrArg (PowerSeries.coeff 1) hv1
                rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff, h1'] at this
                exact this.symm
              obtain ⟨v2, hv2⟩ := PowerSeries.X_dvd_iff.mpr hv1_0
              refine ⟨v2, ?_, ?_⟩
              · change evalPS7 (solvedPS Plo) (lowPS (upperLow l 2)) = PowerSeries.X ^ 2 * v2
                rw [pow_two, hv1, hv2, mul_assoc]
              · have := congrArg (PowerSeries.coeff 2) (hv1.trans (congrArg (PowerSeries.X * ·) hv2))
                rw [← mul_assoc, ← pow_two, PowerSeries.coeff_X_pow_mul',
                  ite_eq_left_iff.mpr (fun h => absurd le_rfl h), Nat.sub_self,
                  PowerSeries.coeff_zero_eq_constantCoeff] at this
                rw [← this, h2']; rfl
          choose v hv hv0 using hv_ex
          have hmon : ∀ d : Fin 7 →₀ ℕ,
              aeval (upPS (solvedPS Plo) l) (monomial d (C_up.coeff d)) =
                PowerSeries.X ^ upperWeight d *
                  (PowerSeries.C (C (C_up.coeff d)) * ∏ i : Fin 7, v i ^ d i) := fun d => by
            rw [monomial_eq, map_mul, algHom_C, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              map_prod]
            have hC : (algebraMap K (PS 11 K)) (C_up.coeff d) = PowerSeries.C (C (C_up.coeff d)) := by
              rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 11) K) (PS 11 K),
                PowerSeries.algebraMap_eq, algebraMap_eq]
            rw [hC]
            have ht : ∀ i : Fin 7, aeval (upPS (solvedPS Plo) l) ((X i : MvPolynomial (Fin 7) K) ^ d i) =
                PowerSeries.X ^ (wt i * d i) * v i ^ d i := fun i => by
              rw [map_pow, aeval_X, hv i, mul_pow, ← pow_mul]
            have hsum_wt : ∑ i : Fin 7, wt i * d i = upperWeight d := by
              rw [Fin.sum_univ_seven]; simp [wt, upperWeight]; ring
            simp_rw [ht, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum_wt]
            ring
          constructor
          · intro k hk
            conv_lhs => rw [C_up.as_sum]
            rw [map_sum, map_sum]
            refine Finset.sum_eq_zero fun d hd => ?_
            rw [hmon d, PowerSeries.coeff_X_pow_mul']
            have hge := hCup_wt d hd
            exact ite_eq_right_iff.mpr (fun h => by omega)
          · conv_lhs => rw [C_up.as_sum]
            rw [map_sum, map_sum, upperWeightPart, map_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun d hd => ?_
            rw [hmon d, PowerSeries.coeff_X_pow_mul']
            have hge := hCup_wt d hd
            by_cases hweq : upperWeight d = μ
            · rw [ite_eq_left_iff.mpr (fun h => absurd hweq h),
                ite_eq_left_iff.mpr (fun h => absurd (le_of_eq hweq) h),
                hweq, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff,
                map_mul, PowerSeries.constantCoeff_C, map_prod, monomial_eq, map_mul, algHom_C,
                algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
              congr 1
              refine Finset.prod_congr rfl fun i _ => ?_
              rw [map_pow, hv0 i, map_pow, aeval_X]
            · rw [ite_eq_right_iff.mpr (fun h => by omega),
                ite_eq_right_iff.mpr (fun h => absurd h hweq)]
        -- Now extract `coeff μ (topPS (solvedPS Plo) (solvedPS Pup) l)` from
        -- `aeval (upPS l) A_up * topPS l = -aeval (upPS l) C_up`!
        have htop_μ : ∀ l : Fin 4,
            PowerSeries.coeff μ (topPS (solvedPS Plo) (solvedPS Pup) l) =
              C (-(eval 0 (pderiv 7 Pup))⁻¹) * aeval (upQuad β l) (upperWeightPart μ C_up) := by
          intro l
          have hmul := aeval_mul_evalPS7_solvedPS hPup0 hPupA
            (constantCoeff_upPS (isFormalRule_solvedPS hPlo0 hPloA).1 l)
          change aeval (upPS (solvedPS Plo) l) (down7 (pderiv 7 Pup)) *
            topPS (solvedPS Plo) (solvedPS Pup) l = -aeval (upPS (solvedPS Plo) l) C_up at hmul
          have hA_cc : PowerSeries.constantCoeff
              (aeval (upPS (solvedPS Plo) l) (down7 (pderiv 7 Pup))) = C (eval 0 (pderiv 7 Pup)) := by
            rw [← evalPS7_dilate7 (constantCoeff_upPS (isFormalRule_solvedPS hPlo0 hPloA).1 l),
              ← PowerSeries.coeff_zero_eq_constantCoeff, evalPS7, PowerSeries.coeff_mk,
              Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
              PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_zero_eq_constantCoeff,
              constantCoeff_dilate7, algHom_C, eval_down7_zero]
            rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 11) K) (PS 11 K),
              PowerSeries.algebraMap_eq, algebraMap_eq, PowerSeries.constantCoeff_C]
          -- By strong induction on `k < μ`, `coeff k (topPS l) = 0`!
          have htop_lt : ∀ k < μ, PowerSeries.coeff k (topPS (solvedPS Plo) (solvedPS Pup) l) = 0 := by
            intro k
            induction k using Nat.strong_induction_on with
            | ind k ihk =>
              intro hk
              have hck := congrArg (PowerSeries.coeff k) hmul
              rw [PowerSeries.coeff_mul, map_neg, (hcoeff_Cup l).1 k hk, neg_zero] at hck
              rw [Finset.sum_eq_single (0, k)] at hck
              · rw [PowerSeries.coeff_zero_eq_constantCoeff, hA_cc] at hck
                exact (mul_eq_zero.mp hck).resolve_left (C_ne_zero.mpr hPupA)
              · intro x hx hne'
                have hx' := Finset.mem_antidiagonal.mp hx
                have hlt' : x.2 < k := by by_contra hge; exact hne' (Prod.ext (by omega) (by omega))
                rw [ihk x.2 hlt' (by omega), mul_zero]
              · intro h; exact absurd (Finset.mem_antidiagonal.mpr (show (0, k).1 + (0, k).2 = k from zero_add k)) h
          have hcμ := congrArg (PowerSeries.coeff μ) hmul
          rw [PowerSeries.coeff_mul, map_neg, (hcoeff_Cup l).2] at hcμ
          rw [Finset.sum_eq_single (0, μ)] at hcμ
          · rw [PowerSeries.coeff_zero_eq_constantCoeff, hA_cc] at hcμ
            have hinv : PowerSeries.coeff μ (topPS (solvedPS Plo) (solvedPS Pup) l) =
                C (eval 0 (pderiv 7 Pup))⁻¹ * (C (eval 0 (pderiv 7 Pup)) *
                  PowerSeries.coeff μ (topPS (solvedPS Plo) (solvedPS Pup) l)) := by
              rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hPupA, map_one, one_mul]
            rw [hinv, hcμ, mul_neg, ← neg_mul, ← map_neg]
          · intro x hx hne'
            have hx' := Finset.mem_antidiagonal.mp hx
            have hlt' : x.2 < μ := by by_contra hge; exact hne' (Prod.ext (by omega) (by omega))
            rw [htop_lt x.2 hlt', mul_zero]
          · intro h; exact absurd (Finset.mem_antidiagonal.mpr (show (0, μ).1 + (0, μ).2 = μ from zero_add μ)) h
        -- Apply `Prop933`!
        have hγ_hom : IsUpperWeightHom μ (upperWeightPart μ C_up) := by
          intro m hm
          rw [mem_support_iff, coeff_upperWeightPart] at hm
          by_cases hw : upperWeight m = μ
          · rw [ite_eq_left_iff.mpr (fun h => absurd hw h)] at hm
            exact ⟨hCup_deg2 m (mem_support_iff.mpr hm), hw⟩
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hw)] at hm
            exact absurd rfl hm
        have hγ_ma : ∀ v : Fin 7, (upperWeightPart μ C_up).degreeOf v ≤ 1 := fun v => by
          rw [degreeOf_le_iff]; intro m hm
          rw [mem_support_iff, coeff_upperWeightPart] at hm
          split_ifs at hm
          · exact (monomial_le_degreeOf v (mem_support_iff.mpr hm)).trans (hCup_ma v)
          · exact absurd rfl hm
        have hγ_cons : ∀ i j : Fin 4,
            aeval (upQuad β i) (upperWeightPart μ C_up) =
              aeval (upQuad β j) (upperWeightPart μ C_up) := by
          intro i j
          have hci := htop_μ i
          have hcj := htop_μ j
          rw [hcons i j] at hci
          have heq := hci.symm.trans hcj
          exact mul_left_cancel₀ (C_ne_zero.mpr (neg_ne_zero.mpr (inv_ne_zero hPupA))) heq
        obtain ⟨a, c, hac⟩ := hb0_ne
        exact h933 (fun a c => c_lo * b0 a c) ⟨a, c, mul_ne_zero hc_lo_ne hac⟩ μ hμ2 hμ10
          (upperWeightPart μ C_up) hγ_hom hγ_ma hγ_cons
    -- Since `upperWeightPart μ C_up = 0` for all `μ`, `C_up = 0`, contradicting `hCup_ne`!
    apply hCup_ne
    ext m
    have := congrArg (fun p => p.coeff m) (hall_zero (upperWeight m))
    rwa [coeff_upperWeightPart, ite_eq_left_iff.mpr (fun h => absurd rfl h),
      AddMonoidAlgebra.coeff_zero] at this

/-- **Theorem 93.4 (upper vertex exclusion)**: an irreducible full-support multiaffine GA split
rule with a regular level datum cannot have upper vertex type `IsVertex`, given the two
CAS-certified propositions `Prop931` and `Prop933`. -/
theorem not_vertex [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (hIrr : Irreducible R) (hvars : R.vars = Finset.univ)
    (hGA : GenericAgree (evalP R)) (hsp : SplitLevel R) (D : SplitDatum R)
    (hV : IsVertex R D) (h931 : Prop931 (K := K)) (h933 : Prop933 (K := K)) : False := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  obtain ⟨hV_up, yStar, hδ_eq⟩ := hV
  set C_poly : MvPolynomial (Fin 8) K := zs 7 R + C yStar * pderiv 7 R
  have hR_decomp : R = (X 7 - C yStar) * pderiv 7 R + C_poly := by
    have h := (aff_of_degreeOf_le (hR 7)).eq.1
    dsimp only [C_poly]; linear_combination h
  by_cases hC0 : C_poly = 0
  · have hdvd : (X 7 - C yStar : MvPolynomial (Fin 8) K) ∣ R :=
      ⟨pderiv 7 R, by conv_lhs => rw [hR_decomp]; rw [hC0, add_zero]⟩
    have hnu : ¬ IsUnit (X 7 - C yStar : MvPolynomial (Fin 8) K) := by
      intro hu
      have hd := degreeOf_eq_zero_of_isUnit hu 7
      have h1 : (X 7 - C yStar : MvPolynomial (Fin 8) K).degreeOf 7 = 1 := by
        have hle : (X 7 - C yStar : MvPolynomial (Fin 8) K).degreeOf 7 ≤ 1 :=
          (degreeOf_sub_le 7 _ _).trans (max_le (by rw [degreeOf_X_self]) (by simp))
        have hge : 1 ≤ (X 7 - C yStar : MvPolynomial (Fin 8) K).degreeOf 7 := by
          refine (show (Finsupp.single (7 : Fin 8) 1) 7 = 1 from Finsupp.single_eq_same) ▸
            monomial_le_degreeOf 7 (mem_support_iff.mpr ?_)
          rw [coeff_sub, coeff_X, ite_eq_left_iff.mpr (fun h => absurd rfl h), coeff_C,
            ite_eq_right_iff.mpr (fun h => by
              have := congrArg (fun f : Fin 8 →₀ ℕ => f 7) h; simp at this)]
          simp
        omega
      omega
    have hmiss0 : (0 : Fin 8) ∉ (X 7 - C yStar : MvPolynomial (Fin 8) K).vars :=
      notMem_vars_sub (by rw [vars_X]; simp) (by simp)
    exact false_of_dvd_missing hdvd hnu ⟨0, hmiss0⟩ hIrr hvars
  have hC7 : (7 : Fin 8) ∉ C_poly.vars :=
    notMem_vars_add (notMem_vars_zs_self 7 R)
      (fun h => (Finset.mem_union.mp (vars_mul _ _ h)).elim (by simp)
        (aff_of_degreeOf_le (hR 7)).eq.2)
  have hCMA : PolyMA C_poly := by
    intro v
    by_cases hv7 : v = 7
    · subst hv7; rw [degreeOf_eq_zero_of_notMem hC7]; omega
    · refine (degreeOf_add_le v _ _).trans (max_le ?_ ?_)
      · exact (aff_zs (Ne.symm hv7) (aff_of_degreeOf_le (hR v))).degreeOf_le
      · exact (degreeOf_C_mul_le _ v _).trans
          (aff_pderiv 7 (aff_of_degreeOf_le (hR v))).degreeOf_le
  have hC_alpha : TypeAlpha C_poly := by
    unfold TypeAlpha
    have hmul : D.γ * rename levelMap C_poly = 0 := by
      have h1 : rename levelMap C_poly = levelConst R + C yStar * levelPivot R := by
        dsimp only [C_poly]
        rw [map_add, map_mul, rename_C]
        have hA : rename levelMap (pderiv 7 R) = levelPivot R := by
          rw [levelPivot, levelPoly, pderiv_rename_sum, Finset.sum_eq_single (7 : Fin 8)]
          · simp [levelMap]
          · intro b _ hb; rw [ite_eq_right_iff]; intro h; exfalso; revert hb h; fin_cases b <;> decide
          · intro h; exact absurd (Finset.mem_univ _) h
        have hB : rename levelMap (zs 7 R) = levelConst R := by
          have h := (aff_of_degreeOf_le (hR 7)).eq.1
          have hren := congrArg (rename levelMap) h
          rw [map_add, map_mul, rename_X] at hren
          change levelPoly R = X 3 * rename levelMap (pderiv 7 R) + rename levelMap (zs 7 R) at hren
          rw [hA] at hren
          unfold levelConst; linear_combination -hren
        rw [hA, hB]
      rw [h1]
      have hCneg : (C (-yStar) : MvPolynomial (Fin 4) K) = -C yStar := map_neg C yStar
      linear_combination D.hγδ + levelPivot R * hδ_eq + D.γ * levelPivot R * hCneg
    exact (mul_eq_zero.mp hmul).resolve_left D.hγne
  have ha3_eq : ∀ a₁ a₂ : K, eval ![0, a₁, a₂, 0] D.γ ≠ 0 →
      -eval ![0, a₁, a₂, 0] D.δ / eval ![0, a₁, a₂, 0] D.γ = yStar := by
    intro a₁ a₂ hγv
    rw [hδ_eq, map_mul, eval_C, neg_mul, neg_neg, mul_div_cancel_right₀ _ hγv]
  have ha4_eq : ∀ a₁ a₂ : K, eval ![a₁, a₂, yStar, 0] (levelPivot R) ≠ 0 →
      -eval ![a₁, a₂, yStar, 0] (levelConst R) / eval ![a₁, a₂, yStar, 0] (levelPivot R) = yStar := by
    intro a₁ a₂ hPv
    have hrel : levelConst R = C (-yStar) * levelPivot R := by
      have hm : D.γ * (levelConst R - C (-yStar) * levelPivot R) = 0 := by
        linear_combination D.hγδ + levelPivot R * hδ_eq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left D.hγne)
    rw [hrel, map_mul, eval_C, neg_mul, neg_neg, mul_div_cancel_right₀ _ hPv]
  have hzs_trAt : ∀ x₀ x₁ x₂ : K,
      zs 7 (trAt (loPt x₀ x₁ x₂ yStar) R) = trAt (loPt x₀ x₁ x₂ 0) C_poly := by
    intro x₀ x₁ x₂
    rw [trAt_eq_shiftAlg hR, trAt_eq_shiftAlg hCMA]
    conv_lhs => rw [hR_decomp]
    rw [map_add, map_mul, map_sub, shiftAlg_X, algHom_C, map_add, map_mul, map_sub, map_add,
      zs_X_self, algebraMap_eq]
    have hC7' : (7 : Fin 8) ∉ (shiftAlg (loPt x₀ x₁ x₂ yStar) C_poly).vars :=
      notMem_vars_aeval fun l hl => by
        have hne : l ≠ 7 := fun h => hC7 (h ▸ hl)
        intro h; rcases Finset.mem_union.mp (vars_add_subset _ _ h) with h1 | h1
        · rw [vars_X, Finset.mem_singleton] at h1; exact hne h1.symm
        · exact Finset.notMem_empty _ (vars_C (r := loPt x₀ x₁ x₂ yStar l) ▸ h1)
    have hsh_eq : shiftAlg (loPt x₀ x₁ x₂ yStar) C_poly = shiftAlg (loPt x₀ x₁ x₂ 0) C_poly := by
      refine MvPolynomial.funext fun z => ?_
      rw [eval_shiftAlg, eval_shiftAlg]
      have h1 := O2ConjSInfra.eval_update_of_notMem_vars hC7
        (fun i => z i + loPt x₀ x₁ x₂ yStar i) (z 7)
      have h2 : update (fun i => z i + loPt x₀ x₁ x₂ yStar i) 7 (z 7) =
          fun i => z i + loPt x₀ x₁ x₂ 0 i := by
        funext i; fin_cases i <;> simp [loPt, update]
      rw [h2] at h1; exact h1.symm
    rw [zs_eq_self hC7', hsh_eq, zero_add, algHom_C, algebraMap_eq, algHom_C, algebraMap_eq,
      show loPt x₀ x₁ x₂ yStar 7 = yStar from rfl, sub_self, zero_mul, zero_add]
  by_cases hcase1 : ∃ v : Fin 7, gLoPoly R D.γ D.δ v ≠ 0
  · exact not_vertex_case1 hR hGA hsp D hV_up hδ_eq hC0 hCMA ha3_eq ha4_eq hzs_trAt hcase1 h931
  · push Not at hcase1
    exact not_vertex_case2 hR hGA D hV_up hδ_eq rfl hC0 hC7 hCMA hC_alpha ha3_eq ha4_eq hzs_trAt hcase1 h933

end

end IntegrableSystems.CubeType.O2ResidualRReg
