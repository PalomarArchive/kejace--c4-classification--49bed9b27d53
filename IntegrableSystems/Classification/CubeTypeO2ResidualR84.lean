module

public import IntegrableSystems.Classification.CubeTypeO2Residual
public import IntegrableSystems.Classification.CubeTypeO2RootCalc
public import IntegrableSystems.Classification.CubeTypeO2Thm12Statement

/-!
# Theorem 84.1 (`R84`): a non-split level polynomial gives `LevelReg`

Notes: `docs/conjectures/o2-jet-tower.md` §84 (Theorem 84.1);
plan `docs/formalization/o2-formalization-plan.md` (RES.7).

Let `R` be a multi-affine 8-vertex rule over a characteristic-zero field `K` that is generically
agreeing (`GenericAgree (evalP R)`) and has a non-split level polynomial (`¬ SplitLevel R`).
Writing the level polynomial as `L = y · A(a₀, a₁, a₂) + B(a₀, a₁, a₂)`, the non-split hypothesis
gives `A ≠ 0` and nonzero Wronskian `A · ∂₀(-B) ≠ (-B) · ∂₀A`. By the dense-image lemma
(`O2ConjSInfra.eq_zero_of_eval_exit`), the level shift `σ(a) = (a₁, a₂, -B(a)/A(a))` is dominant.

For each vertex `v : Fin 8`, clearing the denominator `A` in `(∂_v R)(a₀, a₁, a₂, -B/A)` gives a
polynomial `Gpoly R v` in `a₀, a₁, a₂` with `Gpoly R 0 = A · ∂₀B - B · ∂₀A ≠ 0` and
`Gpoly R 7 = A² ≠ 0`. Letting `S = {v | Gpoly R v ≠ 0}` and `H = A · ∏_{v ∈ S} Gpoly R v ≠ 0`,
dominance of `σ` yields a datum `a` with `H(a) ≠ 0` and `H(σ(a)) ≠ 0`. At this regular level
datum, the pair tower vanishes (`O2PairTower.pairTower_level`), so the lower and upper gradients
`g, h` satisfy the nine first-jet equations (`O2Thm12FirstJet.pairJetOne_of_pairTower`). Since
`g 7 ≠ 0` and `h 0 ≠ 0`, the chain `g 7 · h 0 = g 1 · h 6 = g 2 · h 5 = g 3 · h 4` forces
`1, 2, 3, 4, 5, 6 ∈ S`, hence `S = Finset.univ`, so `a` itself witnesses `LevelReg R`.

Proved here: `r84 : O2Residual.R84 (K := K)` over any characteristic-zero field `K`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ResidualR84

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2Residual
open IntegrableSystems.CubeType.O2ConjSInfra
open IntegrableSystems.CubeType.O2Thm5Segre
open IntegrableSystems.CubeType.O2Thm12Pair
open IntegrableSystems.CubeType.O2PairTower
open IntegrableSystems.CubeType.O2Thm12FirstJet
open IntegrableSystems.CubeType.O2Thm12

noncomputable section

variable {K : Type*} [Field K]

/-! ## Projecting polynomials free of `X 3` from `Fin 4` to `Fin 3` -/

/-- Set `X 3 = 0` to project `K[a₀, a₁, a₂, y]` to `K[a₀, a₁, a₂]`. -/
private def drop3 : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 3) K :=
  aeval ![X 0, X 1, X 2, 0]

private theorem rename_castSucc_drop3 {p : MvPolynomial (Fin 4) K} (hp : (3 : Fin 4) ∉ p.vars) :
    rename Fin.castSucc (drop3 p) = p := by
  have h := MvPolynomial.hom_congr_vars
    (f₁ := (rename (Fin.castSucc : Fin 3 → Fin 4)).toRingHom.comp (drop3 (K := K)).toRingHom)
    (f₂ := RingHom.id (MvPolynomial (Fin 4) K))
    (p₁ := p) (p₂ := p)
    (RingHom.ext fun r ↦ by simp [drop3])
    (fun i hi _ ↦ by
      have hi3 : i ≠ 3 := fun h ↦ hp (h ▸ hi)
      fin_cases i
      · simp [drop3]
      · simp [drop3]
      · simp [drop3]
      · exact absurd rfl hi3)
    rfl
  simpa using h

private theorem drop3_ne_zero {p : MvPolynomial (Fin 4) K} (hp : (3 : Fin 4) ∉ p.vars)
    (hne : p ≠ 0) : drop3 p ≠ 0 := by
  intro h0
  apply hne
  rw [← rename_castSucc_drop3 hp, h0, map_zero]

private theorem eval_drop3 {p : MvPolynomial (Fin 4) K} (hp : (3 : Fin 4) ∉ p.vars)
    (a : Fin 3 → K) (y : K) :
    eval ![a 0, a 1, a 2, y] p = eval a (drop3 p) := by
  conv_lhs => rw [← rename_castSucc_drop3 hp]
  rw [eval_rename]
  have hcomp : (![a 0, a 1, a 2, y] : Fin 4 → K) ∘ Fin.castSucc = a := by
    funext i
    fin_cases i <;> rfl
  rw [hcomp]

private theorem pderiv_zero_drop3 (p : MvPolynomial (Fin 4) K) :
    pderiv 0 (drop3 p) = drop3 (pderiv 0 p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [drop3]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i ih =>
    simp only [map_mul, pderiv_mul, ih, map_add]
    fin_cases i <;> simp [drop3, pderiv_X]

/-! ## Level-map derivatives and affine structure -/

private theorem pderiv_rename_of_unique {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    {f : σ → τ} {k : σ} (huniq : ∀ i, f i = f k → i = k) (p : MvPolynomial σ K) :
    pderiv (f k) (rename f p) = rename f (pderiv k p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i ih =>
    simp only [map_mul, rename_X, pderiv_mul, ih, map_add]
    by_cases hik : i = k
    · subst hik; simp
    · have hfk : f i ≠ f k := fun h ↦ hik (huniq i h)
      rw [pderiv_X_of_ne hfk, pderiv_X_of_ne hik]
      simp

private theorem pderiv_zero_levelPoly (R : MvPolynomial (Fin 8) K) :
    pderiv 0 (levelPoly R) = rename levelMap (pderiv 0 R) := by
  have huniq : ∀ i : Fin 8, levelMap i = levelMap 0 → i = 0 := by
    intro i hi; fin_cases i <;> simp_all [levelMap]
  exact pderiv_rename_of_unique huniq R

private theorem levelPivot_eq_rename (R : MvPolynomial (Fin 8) K) :
    levelPivot R = rename levelMap (pderiv 7 R) := by
  have huniq : ∀ i : Fin 8, levelMap i = levelMap 7 → i = 7 := by
    intro i hi; fin_cases i <;> simp_all [levelMap]
  exact pderiv_rename_of_unique huniq R

private theorem notMem_vars_levelPivot {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) :
    (3 : Fin 4) ∉ (levelPivot R).vars :=
  (aff_levelPoly hR).eq.2

private theorem levelConst_eq_zs {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) :
    levelConst R = O2LevelIdeal.zs 3 (levelPoly R) := by
  have h := (aff_levelPoly hR).eq.1
  unfold levelConst levelPivot
  linear_combination h

private theorem notMem_vars_levelConst {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) :
    (3 : Fin 4) ∉ (levelConst R).vars := by
  rw [levelConst_eq_zs hR]
  exact O2LevelIdeal.notMem_vars_zs_self 3 _

private theorem aff3_rename_levelMap {q : MvPolynomial (Fin 8) K} (hq : O2LevelIdeal.Aff 7 q) :
    O2LevelIdeal.Aff 3 (rename levelMap q) := by
  obtain ⟨a, b, ha, hb, hab⟩ := hq
  have hfree : ∀ p : MvPolynomial (Fin 8) K, (7 : Fin 8) ∉ p.vars →
      (3 : Fin 4) ∉ (rename levelMap p).vars := by
    intro p hp h3
    obtain ⟨v, hv, hv3⟩ := Finset.mem_image.mp (vars_rename levelMap p h3)
    have : v = 7 := by revert hv3; fin_cases v <;> decide
    exact hp (this ▸ hv)
  refine ⟨rename levelMap a, rename levelMap b, hfree a ha, hfree b hb, ?_⟩
  rw [hab, map_add, map_mul, rename_X]
  rfl

private theorem eval_loPt_eq (q : MvPolynomial (Fin 8) K) (a₀ a₁ a₂ y : K) :
    eval (loPt a₀ a₁ a₂ y) q = eval ![a₀, a₁, a₂, y] (rename levelMap q) := by
  have hl : loPt a₀ a₁ a₂ y = ![a₀, a₁, a₂, y] ∘ levelMap := by
    funext i
    fin_cases i <;> simp [loPt, levelMap]
  rw [eval_rename, hl]

omit [Field K] in
private theorem update_loPt_seven (a₀ a₁ a₂ y z : K) :
    update (loPt a₀ a₁ a₂ y) 7 z = loPt a₀ a₁ a₂ z := by
  funext v
  fin_cases v <;> simp [loPt]

/-! ## Level pivot, constant part, and cleared level gradients in `K[a₀, a₁, a₂]` -/

/-- Level pivot `A(a₀, a₁, a₂)`. -/
private def levA (R : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 3) K :=
  drop3 (levelPivot R)

/-- Level constant part `B(a₀, a₁, a₂)`. -/
private def levB (R : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 3) K :=
  drop3 (levelConst R)

/-- Numerator `N = -B` of the level solved value `φ = N / A`. -/
private def levN (R : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 3) K :=
  -levB R

/-- Cleared level gradient `gPoly R v = N · q₁ + A · q₀` for `v : Fin 8`. -/
private def gPoly (R : MvPolynomial (Fin 8) K) (v : Fin 8) : MvPolynomial (Fin 3) K :=
  levN R * drop3 (pderiv 3 (rename levelMap (pderiv v R))) +
    levA R * drop3 (O2LevelIdeal.zs 3 (rename levelMap (pderiv v R)))

private theorem evalP_loPt_ab {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (a : Fin 3 → K) (y : K) :
    evalP R (loPt (a 0) (a 1) (a 2) y) = y * eval a (levA R) + eval a (levB R) := by
  rw [evalP_loPt, levelPoly_eq, map_add, map_mul, eval_X]
  change y * eval ![a 0, a 1, a 2, y] (levelPivot R) +
      eval ![a 0, a 1, a 2, y] (levelConst R) = _
  rw [eval_drop3 (notMem_vars_levelPivot hR) a y, eval_drop3 (notMem_vars_levelConst hR) a y]
  rfl

private theorem slope_loPt_eq {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (a : Fin 3 → K) :
    slope (evalP R) (loPt (a 0) (a 1) (a 2) 0) = eval a (levA R) := by
  unfold slope
  rw [update_loPt_seven, update_loPt_seven, evalP_loPt_ab hR, evalP_loPt_ab hR]
  ring

private theorem solve_loPt_eq {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (a : Fin 3 → K) :
    solve (evalP R) (loPt (a 0) (a 1) (a 2) 0) = eval a (levN R) / eval a (levA R) := by
  unfold solve
  rw [update_loPt_seven, evalP_loPt_ab hR, slope_loPt_eq hR, levN, map_neg]
  ring

private theorem eval_gPoly {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (v : Fin 8)
    (a : Fin 3 → K) (hA : eval a (levA R) ≠ 0) :
    eval a (levA R) *
        eval (loPt (a 0) (a 1) (a 2) (eval a (levN R) / eval a (levA R))) (pderiv v R) =
      eval a (gPoly R v) := by
  set q := rename levelMap (pderiv v R) with hqdef
  have haff : O2LevelIdeal.Aff 3 q :=
    aff3_rename_levelMap (O2LevelIdeal.aff_pderiv v (O2LevelIdeal.aff_of_degreeOf_le (hR 7)))
  obtain ⟨hqeq, hq3⟩ := haff.eq
  have hz3 : (3 : Fin 4) ∉ (O2LevelIdeal.zs 3 q).vars := O2LevelIdeal.notMem_vars_zs_self 3 q
  rw [eval_loPt_eq, ← hqdef]
  conv_lhs => rw [hqeq]
  rw [map_add, map_mul, eval_X]
  change eval a (levA R) *
      ((eval a (levN R) / eval a (levA R)) *
        eval ![a 0, a 1, a 2, eval a (levN R) / eval a (levA R)] (pderiv 3 q) +
        eval ![a 0, a 1, a 2, eval a (levN R) / eval a (levA R)] (O2LevelIdeal.zs 3 q)) = _
  rw [eval_drop3 hq3 a, eval_drop3 hz3 a]
  rw [gPoly, ← hqdef, map_add, map_mul, map_mul]
  field_simp [hA]

private theorem levA_ne_zero {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hnsp : ¬ SplitLevel R) : levA R ≠ 0 :=
  drop3_ne_zero (notMem_vars_levelPivot hR) (levelPivot_ne_zero_of_not_splitLevel hnsp)

private theorem wronskian_ne_zero {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hnsp : ¬ SplitLevel R) :
    levA R * pderiv 0 (levN R) ≠ levN R * pderiv 0 (levA R) := by
  intro heq
  apply hnsp
  rw [splitLevel_iff_wronskian hR]
  have h3p := notMem_vars_levelPivot hR
  have h3c := notMem_vars_levelConst hR
  have h3dp : (3 : Fin 4) ∉ (pderiv 0 (levelPivot R)).vars :=
    O2LevelIdeal.notMem_vars_pderiv 0 h3p
  have h3dc : (3 : Fin 4) ∉ (pderiv 0 (levelConst R)).vars :=
    O2LevelIdeal.notMem_vars_pderiv 0 h3c
  have hB : levA R * pderiv 0 (levB R) = levB R * pderiv 0 (levA R) := by
    rw [levN, map_neg] at heq
    linear_combination -heq
  have h1 : rename Fin.castSucc (levA R * pderiv 0 (levB R)) =
      levelPivot R * pderiv 0 (levelConst R) := by
    rw [map_mul, levA, levB, pderiv_zero_drop3, rename_castSucc_drop3 h3p,
      rename_castSucc_drop3 h3dc]
  have h2 : rename Fin.castSucc (levB R * pderiv 0 (levA R)) =
      levelConst R * pderiv 0 (levelPivot R) := by
    rw [map_mul, levA, levB, pderiv_zero_drop3, rename_castSucc_drop3 h3c,
      rename_castSucc_drop3 h3dp]
  rw [← h1, ← h2, hB]

private theorem gPoly_zero_ne_zero {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hnsp : ¬ SplitLevel R) : gPoly R 0 ≠ 0 := by
  have hq : rename levelMap (pderiv 0 R) =
      X 3 * pderiv 0 (levelPivot R) + pderiv 0 (levelConst R) := by
    rw [← pderiv_zero_levelPoly]
    conv_lhs => rw [levelPoly_eq]
    rw [map_add, pderiv_mul, pderiv_X_of_ne (show (3 : Fin 4) ≠ 0 by decide)]
    ring
  have h3dp : (3 : Fin 4) ∉ (pderiv 0 (levelPivot R)).vars :=
    O2LevelIdeal.notMem_vars_pderiv 0 (notMem_vars_levelPivot hR)
  have h3dc : (3 : Fin 4) ∉ (pderiv 0 (levelConst R)).vars :=
    O2LevelIdeal.notMem_vars_pderiv 0 (notMem_vars_levelConst hR)
  have hdp : pderiv 3 (rename levelMap (pderiv 0 R)) = pderiv 0 (levelPivot R) := by
    rw [hq, map_add, pderiv_mul, pderiv_X_self, pderiv_eq_zero_of_notMem_vars h3dp,
      pderiv_eq_zero_of_notMem_vars h3dc]
    ring
  have hzs : O2LevelIdeal.zs 3 (rename levelMap (pderiv 0 R)) = pderiv 0 (levelConst R) := by
    rw [hq, map_add, map_mul, O2LevelIdeal.zs_X_self, O2LevelIdeal.zs_eq_self h3dp,
      O2LevelIdeal.zs_eq_self h3dc]
    ring
  have hG0 : gPoly R 0 = levN R * pderiv 0 (levA R) - levA R * pderiv 0 (levN R) := by
    unfold gPoly
    rw [hdp, hzs, ← pderiv_zero_drop3, ← pderiv_zero_drop3]
    change levN R * pderiv 0 (levA R) + levA R * pderiv 0 (levB R) = _
    rw [levN, map_neg]
    ring
  rw [hG0]
  intro h0
  exact wronskian_ne_zero hR hnsp (by linear_combination -h0)

private theorem gPoly_seven_ne_zero {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hnsp : ¬ SplitLevel R) : gPoly R 7 ≠ 0 := by
  have h3p := notMem_vars_levelPivot hR
  have hG7 : gPoly R 7 = levA R * levA R := by
    unfold gPoly
    rw [← levelPivot_eq_rename, pderiv_eq_zero_of_notMem_vars h3p, map_zero, mul_zero, zero_add,
      O2LevelIdeal.zs_eq_self h3p]
    rfl
  rw [hG7]
  exact mul_ne_zero (levA_ne_zero hR hnsp) (levA_ne_zero hR hnsp)

/-! ## Theorem 84.1 (`R84`) -/

/-- **Theorem 84.1 (`R84`)**: over a characteristic-zero field, a multi-affine generically agreeing
rule with a non-split level polynomial has a regular level datum with all 16 lower and upper
partial derivatives nonzero (`LevelReg R`). -/
theorem r84 [CharZero K] : O2Residual.R84 (K := K) := by
  classical
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  intro R hR hG hnsp
  have hA0 : levA R ≠ 0 := levA_ne_zero hR hnsp
  have hW : levA R * pderiv 0 (levN R) ≠ levN R * pderiv 0 (levA R) :=
    wronskian_ne_zero hR hnsp
  -- The generic nonzero-gradient set `S` and its nonvanishing locus `H ≠ 0`.
  set S : Finset (Fin 8) := Finset.univ.filter (fun v ↦ gPoly R v ≠ 0) with hSdef
  set H : MvPolynomial (Fin 3) K := levA R * ∏ v ∈ S, gPoly R v with hHdef
  have hH0 : H ≠ 0 := mul_ne_zero hA0
    (Finset.prod_ne_zero_iff.mpr fun v hv ↦ (Finset.mem_filter.mp hv).2)
  -- By dominance of the level shift `σ(a) = (a₁, a₂, N(a)/A(a))`, some `a` satisfies
  -- `H(a) ≠ 0` and `H(σ(a)) ≠ 0`.
  have hex : ∃ a : Fin 3 → K, eval a H ≠ 0 ∧
      eval ![a 1, a 2, eval a (levN R) / eval a (levA R)] H ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hH0 (eq_zero_of_eval_exit hA0 hW hH0 fun a ha _ ↦ hno a ha)
  obtain ⟨a, haH, ha'H⟩ := hex
  set a₀ := a 0
  set a₁ := a 1
  set a₂ := a 2
  set a₃ := eval a (levN R) / eval a (levA R)
  set a' : Fin 3 → K := ![a₁, a₂, a₃]
  set a₄ := eval a' (levN R) / eval a' (levA R)
  -- Unpack `H(a) ≠ 0` and `H(a') ≠ 0`.
  have haA : eval a (levA R) ≠ 0 := by
    rw [hHdef, map_mul] at haH
    exact left_ne_zero_of_mul haH
  have haS : ∀ v ∈ S, eval a (gPoly R v) ≠ 0 := fun v hv ↦ by
    rw [hHdef, map_mul, map_prod] at haH
    exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul haH) v hv
  have ha'A : eval a' (levA R) ≠ 0 := by
    rw [hHdef, map_mul] at ha'H
    exact left_ne_zero_of_mul ha'H
  have ha'S : ∀ v ∈ S, eval a' (gPoly R v) ≠ 0 := fun v hv ↦ by
    rw [hHdef, map_mul, map_prod] at ha'H
    exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha'H) v hv
  -- Lower and upper slopes and solved values.
  have hs_lo : slope (evalP R) (loPt a₀ a₁ a₂ 0) ≠ 0 := by
    rw [slope_loPt_eq hR a]; exact haA
  have hsol3 : a₃ = solve (evalP R) (loPt a₀ a₁ a₂ 0) :=
    (solve_loPt_eq hR a).symm
  have hs_up : slope (evalP R) (loPt a₁ a₂ a₃ 0) ≠ 0 := by
    have := slope_loPt_eq hR a'
    simpa [a'] using (this ▸ ha'A)
  have hsol4 : a₄ = solve (evalP R) (loPt a₁ a₂ a₃ 0) := by
    have := solve_loPt_eq hR a'
    simpa [a'] using this.symm
  -- Lower and upper gradients at the regular level datum.
  set g : Fin 8 → K := fun v ↦ eval (loPt a₀ a₁ a₂ a₃) (pderiv v R) with hgdef
  set h : Fin 8 → K := fun v ↦ eval (loPt a₁ a₂ a₃ a₄) (pderiv v R) with hhdef
  have hg_mul : ∀ v, eval a (levA R) * g v = eval a (gPoly R v) := fun v ↦
    eval_gPoly hR v a haA
  have hh_mul : ∀ v, eval a' (levA R) * h v = eval a' (gPoly R v) := fun v ↦ by
    simpa [a', a₄, hhdef] using eval_gPoly hR v a' ha'A
  have hmem_of_g : ∀ v, g v ≠ 0 → v ∈ S := fun v hgv ↦ by
    rw [hSdef, Finset.mem_filter]
    refine ⟨Finset.mem_univ v, fun h0 ↦ ?_⟩
    have := hg_mul v
    rw [h0, map_zero] at this
    exact mul_ne_zero haA hgv this
  have hmem_of_h : ∀ v, h v ≠ 0 → v ∈ S := fun v hhv ↦ by
    rw [hSdef, Finset.mem_filter]
    refine ⟨Finset.mem_univ v, fun h0 ↦ ?_⟩
    have := hh_mul v
    rw [h0, map_zero] at this
    exact mul_ne_zero ha'A hhv this
  have hg_of_mem : ∀ v ∈ S, g v ≠ 0 := fun v hv ↦ by
    intro h0
    have := hg_mul v
    rw [h0, mul_zero] at this
    exact haS v hv this.symm
  have hh_of_mem : ∀ v ∈ S, h v ≠ 0 := fun v hv ↦ by
    intro h0
    have := hh_mul v
    rw [h0, mul_zero] at this
    exact ha'S v hv this.symm
  -- `0 ∈ S` and `7 ∈ S` directly from `¬ SplitLevel R`.
  have h0S : (0 : Fin 8) ∈ S := by
    rw [hSdef, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, gPoly_zero_ne_zero hR hnsp⟩
  have h7S : (7 : Fin 8) ∈ S := by
    rw [hSdef, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, gPoly_seven_ne_zero hR hnsp⟩
  -- Pair tower and first-jet equations (84.1) at `(a₀, a₁, a₂, a₃, a₄)`.
  have hT := pairTower_level hR hG hs_lo hsol3 hs_up hsol4
  set β : Fin 5 → K := ![a₀, a₁, a₂, a₃, a₄]
  have hlo_eq : loPt a₀ a₁ a₂ a₃ = fun w ↦ β (lvLo w) := loPt_eq a₀ a₁ a₂ a₃ a₄
  have hup_eq : loPt a₁ a₂ a₃ a₄ = fun w ↦ β (lvUp w) := loPt_eq_up a₀ a₁ a₂ a₃ a₄
  have hgr : grad (trAt (loPt a₀ a₁ a₂ a₃) R) 0 = g := by
    funext v
    rw [hlo_eq, grad_trAt_frame hR lvLo β v, ← hlo_eq]
  have hhr : grad (trAt (loPt a₁ a₂ a₃ a₄) R) 0 = h := by
    funext v
    rw [hup_eq, grad_trAt_frame hR lvUp β v, ← hup_eq]
  have hJ : PairJetOne g h := by
    have := pairJetOne_of_pairTower hT
      (by rw [hgr]; exact hg_of_mem 7 h7S)
      (by rw [hhr]; exact hh_of_mem 7 h7S)
    rwa [hgr, hhr] at this
  -- From `g 7 * h 0 = g 1 * h 6 = g 2 * h 5 = g 3 * h 4 ≠ 0`, every vertex lies in `S`.
  obtain ⟨r1, r2, r3, -, -, -, -, -, -⟩ := hJ
  have h70 : g 7 * h 0 ≠ 0 := mul_ne_zero (hg_of_mem 7 h7S) (hh_of_mem 0 h0S)
  have h16 : g 1 * h 6 ≠ 0 := r1 ▸ h70
  have h25 : g 2 * h 5 ≠ 0 := r2 ▸ h16
  have h34 : g 3 * h 4 ≠ 0 := r3 ▸ h25
  have hallS : ∀ v : Fin 8, v ∈ S := fun v ↦ by
    fin_cases v
    · exact h0S
    · exact hmem_of_g 1 (left_ne_zero_of_mul h16)
    · exact hmem_of_g 2 (left_ne_zero_of_mul h25)
    · exact hmem_of_g 3 (left_ne_zero_of_mul h34)
    · exact hmem_of_h 4 (right_ne_zero_of_mul h34)
    · exact hmem_of_h 5 (right_ne_zero_of_mul h25)
    · exact hmem_of_h 6 (right_ne_zero_of_mul h16)
    · exact h7S
  -- Conclude `LevelReg R` at `(a₀, a₁, a₂)`.
  refine ⟨a₀, a₁, a₂, hs_lo, ?_, ?_, ?_⟩
  · rwa [← hsol3]
  · intro v
    rw [← hsol3]
    exact hg_of_mem v (hallS v)
  · intro v
    rw [← hsol3, ← hsol4]
    exact hh_of_mem v (hallS v)

end

end IntegrableSystems.CubeType.O2ResidualR84
