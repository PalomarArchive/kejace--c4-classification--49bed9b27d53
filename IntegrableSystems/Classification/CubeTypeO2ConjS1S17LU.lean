module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S17
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Pair2
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Lin2

/-!
# S1.7, case (U) (Theorem 64.5 (U)): the second pair on `E₄` (O2F-82, lane L34)

Jet tower `docs/conjectures/o2-jet-tower.md` §§45, 47, 58, 64 (Proposition 45.2 (2), Lemma 45.1,
Remark 47.1, Propositions 58.1, 58.2, 64.2, Theorem 64.5 (U)).

Case (U) of `S16Setting` with `E₄`: the upper 2-jet is `X₇·λ′`. The paper's route: the exit is a
constant `y*` (Proposition 45.2 (2)); the second pair `(λ, K; λ′, C₀)` (the upper cubic jet) is
consistent; in `A_s` and `(123, 123)` Proposition 58.1 gives `C₀ ≡ 0` or `λ | K`, in `B_s`
Proposition 64.2 gives `C₀ ≡ 0` or `K = 0`; `C₀ ≡ 0` gives `K ≡ 0` (Remark 47.1), `λ | K` gives
`K ≡ 0` (Proposition 58.2); `K ≡ 0` gives `X₇ − y* | R` (Lemma 45.1).

* `ExitData.ConstAt E y` (the exit is `y` at the generic point), `KZero16` (`K ≡ 0`: the lower
  2-jet is `X₇·λ_a`), `upJet3` (the upper cubic jet), `C0Zero16` (`C₀ ≡ 0`: `upJet3` vanishes on
  `{X₇ = 0}`).
* Proved here:
  - `ExitData.eN_eq_of_constAt`, `exitAt_eq_of_eN`, `exitGrad_eq_zero_of_eN`: a generically
    constant exit is constant, with zero gradient;
  - `l563Hyp_of_kZero16`: a constant exit with `K ≡ 0` satisfies the hypothesis of Lemma 56.3;
  - `upJet_eq_of_upTriv`: in case (U) the upper 2-jet is `X₇·λ′` at the point;
  - **`secondPair16_at`** (the second pair at the rule, O2F-77 at a point of `S16Setting`):
    `crossPolV2 (lowJet) (upJet) (upJet3) 0 j = 0` whenever the upper 2-jet vanishes on `{X₇ = 0}`
    (from `pairTower_of_frame` and `pairTower_next`);
  - `closedGen_c0Zero16`: `C₀ ≡ 0` is a closed condition on a dense open set;
  - **`secondPairE4_of`**: `Prop58_1`, `Prop64_2`, `Rem47_1Shape`, `Rem47_1K`, `Prop58_2R` give
    `K ≡ 0` in case (U) on `E₄` (the seven classes);
  - **`thm64U_of`**: with `Prop45_2U` and `Lemma45_1R`, `Thm64U`.
* Named steps (statements only): `Prop58_1`, `Prop64_2` (pair level, numbers), `Prop45_2U`,
  `Rem47_1Shape`, `Rem47_1K`, `Prop58_2R`, `Lemma45_1R` (rule level).

Check of the pair statements: `scripts/cas/o2-conjS1/s17/pair_e4_check.py` (exact mirror of
`SecondPairCons`, Singular `minAssGTZ`), results in `scripts/cas/o2-conjS1/s17/out/`.

Not claimed: the named steps.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower O2Thm12Pair

noncomputable section

variable {K : Type*} [Field K]

local notation "R3" => MvPolynomial (Fin 3) K

/-! ## Definitions -/

section Defs

variable {R : MvPolynomial (Fin 8) K}

/-- The exit is the constant `y` at the generic level point. -/
def ExitData.ConstAt (E : ExitData R) (y : K) : Prop := Generic3 (fun a ↦ E.exitAt a = y)

/-- `K ≡ 0`: the lower 2-jet is `X₇·λ_a` at the generic level point. -/
def KZero16 (R : MvPolynomial (Fin 8) K) (E : ExitData R) : Prop :=
  Generic3 (fun a ↦ lowJet R E a = X 7 * lamLin (E.lamAt a))

/-- The upper cubic jet (the cubic form at `(a′, e(a′))`; its `X₇`-free part is `C₀`). -/
def upJet3 (R : MvPolynomial (Fin 8) K) (E : ExitData R) (a : Fin 3 → K) :
    MvPolynomial (Fin 8) K :=
  homogeneousComponent 3 (trAt (loPt (a 1) (a 2) (E.exitAt a) (E.exitAt (E.upA a))) R)

/-- `C₀ ≡ 0`: the upper cubic jet vanishes on `{X₇ = 0}` at the generic point. -/
def C0Zero16 (R : MvPolynomial (Fin 8) K) (E : ExitData R) : Prop :=
  Generic3 (fun a ↦ ∀ z : Fin 8 → K, z 7 = 0 → eval z (upJet3 R E a) = 0)

end Defs

/-! ## Named steps -/

/-- **Proposition 58.1 (pair level)**: second pair with `λ₁ = λ₂ = λ₃ = 0`, `λ₄λ₅λ₆ ≠ 0`,
`λ′ ≠ 0` (with `λ′₁ = λ′₂ = 0`, as on `E₄`): `C₀ ≡ 0` or `λ | K`. -/
def Prop58_1 : Prop := ∀ (l l' : Fin 4 → K) (κ κt : Fin 2 → Fin 2 → K),
  l 0 = 0 → l 1 = 0 → lam6 l 3 ≠ 0 → lam6 l 4 ≠ 0 → lam6 l 5 ≠ 0 →
  l' 0 = 0 → l' 1 = 0 → l' ≠ 0 →
  SecondPairCons l κ l' κt → κt = 0 ∨ lamLin l ∣ bRule l 0 κ

/-- **Proposition 64.2 (pair level, corrected)**: on `B_s` (`λ = λ_r(X_r − X_t)`, `λ′` with the same
zero pattern, both nonzero): `C₀ ≡ 0`, or `K = 0`, or `λ | K`. The paper states "`C₀ ≡ 0` or `K = 0`",
but its proof sends the branch `λ | K` (`k₂ = 0` for `s = 5`, `k₁ = 0` for `s = 4`) to Proposition
58.2, which is a rule-level statement; at the pair level that branch has further solutions
(`s = 4`: `K = Δ₁·λ` with `κ̃₁₂, κ̃₂₂` free; `s = 6`: `K = (X₁ − X₂)·λ`), found by
`scripts/cas/o2-conjS1/s17/null_t.py`. The three-way form is checked (mod 32003, Rabinowitsch, 30
data equations, `run_e4.py`). -/
def Prop64_2 : Prop := ∀ (l l' : Fin 4 → K) (κ κt : Fin 2 → Fin 2 → K),
  l 0 = 0 → l 1 = 0 → l' 0 = 0 → l' 1 = 0 → l ≠ 0 → l' ≠ 0 →
  (lam6 l 3 = 0 ∨ lam6 l 4 = 0 ∨ lam6 l 5 = 0) → (∀ k, lam6 l k = 0 → lam6 l' k = 0) →
  SecondPairCons l κ l' κt → κt = 0 ∨ κ = 0 ∨ lamLin l ∣ bRule l 0 κ

/-- **Proposition 45.2 (2)**: in case (U) the exit is a constant `y*`. -/
def Prop45_2U : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R), S16Setting R E →
  UpTriv R E → ∃ y, E.ConstAt y

/-- **Remark 47.1 (shape)**: in case (U) with constant exit, the `X₇`-free part of the upper cubic
jet is `C₀ = c0Form κ̃` for some `κ̃` (multiaffinity: `A = 0`, `B = K̃(·; u)`). -/
def Rem47_1Shape : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R) (y : K),
  S16Setting R E → E.ConstAt y → UpTriv R E →
  Generic3 (fun a ↦ ∃ κt : Fin 2 → Fin 2 → K, ∀ z : Fin 8 → K, z 7 = 0 →
    eval z (upJet3 R E a) = eval z (c0Form κt))

/-- **Remark 47.1 (`C₀ ≡ 0 ⇒ K ≡ 0`)**: `K = (a₂ − y*)·K̃` and `C₀ = 0` iff `K̃ = 0` on `M`. -/
def Rem47_1K : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R) (y : K),
  S16Setting R E → E.ConstAt y → UpTriv R E → C0Zero16 R E → KZero16 R E

/-- **Proposition 58.2** (constant exit, linear lower rule, `K` zero on `M`, i.e. case (U)):
`c ≡ 0`, i.e. `K ≡ 0`. -/
def Prop58_2R : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R) (y : K),
  S16Setting R E → E.E4 → E.ConstAt y → UpTriv R E → LowLin R E → KZero16 R E

/-- **Lemma 45.1 at the rule**: a constant exit `y` with `K ≡ 0` gives `X₇ − y | R`. -/
def Lemma45_1R : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R) (y : K),
  S16Setting R E → E.ConstAt y → KZero16 R E → (X 7 - C y) ∣ R

/-! ## A constant exit -/

section Const

variable {R : MvPolynomial (Fin 8) K}

theorem ExitData.eN_eq_of_constAt [Infinite K] (E : ExitData R) (hD : E.eD ≠ 0) {y : K}
    (h : E.ConstAt y) : E.eN = -(C y * E.eD) := by
  obtain ⟨g, hg, hgen⟩ := h
  refine eq_neg_of_add_eq_zero_left (eq_zero_of_generic (g := g * E.eD) (mul_ne_zero hg hD)
    fun a ha ↦ ?_)
  rw [map_mul] at ha
  have h1 := hgen a (left_ne_zero_of_mul ha)
  have h2 := right_ne_zero_of_mul ha
  have h1' : -eval a E.eN / eval a E.eD = y := h1
  rw [div_eq_iff h2] at h1'
  rw [map_add, map_mul, eval_C]
  linear_combination -h1'

theorem ExitData.exitAt_eq_of_eN (E : ExitData R) {y : K} (h : E.eN = -(C y * E.eD))
    (a : Fin 3 → K) (ha : eval a E.eD ≠ 0) : E.exitAt a = y := by
  rw [ExitData.exitAt, h, map_neg, map_mul, eval_C, neg_neg, mul_div_assoc, div_self ha, mul_one]

theorem ExitData.exitGrad_eq_zero_of_eN (E : ExitData R) {y : K} (h : E.eN = -(C y * E.eD))
    (a : Fin 3 → K) (ha : eval a E.eD ≠ 0) : E.exitGrad a = 0 := by
  funext i
  rw [ExitData.exitGrad, E.exitAt_eq_of_eN h a ha, h]
  simp only [map_neg, Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul, map_mul,
    eval_C, Pi.zero_apply]
  simp

theorem bRule_zero_zero (l : Fin 4 → K) : bRule l 0 0 = X 7 * lamLin l := by
  simp [bRule, lamLin]

theorem lamForm_eq_lamLin (l : Fin 4 → K) : lamForm l = lamLin l := rfl

/-- **A constant exit with `K ≡ 0` satisfies the hypothesis of Lemma 56.3.** -/
theorem l563Hyp_of_kZero16 [CharZero K] {E : ExitData R} (hS : S16Setting R E) {y : K}
    (hc : E.ConstAt y) (hK : KZero16 R E) : L563Hyp R E := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hN := E.eN_eq_of_constAt hS.eD hc
  refine generic3_imp (fun a ⟨hK, ha⟩ ↦ ?_) (generic3_and hK (generic3_ne_zero hS.eD))
  have hg := E.exitGrad_eq_zero_of_eN hN a ha
  refine ⟨by rw [hg]; rfl, by rw [hg]; rfl, ?_⟩
  rw [hK, hg, bRule_zero_zero]

end Const

/-! ## The second pair at the rule -/

section Second

variable {R : MvPolynomial (Fin 8) K}

private theorem s17_coeff_vTab (P : MvPolynomial (Fin 8) K) (S : Finset (Fin 8)) (k : ℕ) :
    (O2Thm5Segre.vTab P 0 S).coeff k = eval (boolVec S) (homogeneousComponent (k + 1) P) := by
  rw [O2Thm5Segre.vTab, Polynomial.coeff_divX, s18_coeff_linePoly_zero]

private theorem s17_vTab_eq (P : MvPolynomial (Fin 8) K) (h1 : homogeneousComponent 1 P = 0) :
    O2Thm5Segre.vTab P 0 = fun S ↦ Polynomial.X ^ 1 * (O2Thm5Segre.vTab P 0 S).divX := by
  funext S
  have h0 : (O2Thm5Segre.vTab P 0 S).coeff 0 = 0 := by rw [s17_coeff_vTab, h1, map_zero]
  conv_lhs => rw [← Polynomial.X_mul_divX_add (O2Thm5Segre.vTab P 0 S), h0]
  simp

/-- **The second pair at a point** (O2F-77 at the rule): if the upper 2-jet vanishes on `{X₇ = 0}`,
the polarisation of the pair cross polynomial at (lower 2-jet; upper 2-jet, upper cubic jet)
vanishes. -/
theorem secondPair16_at [CharZero K] (hR : PolyMA R) (hG : GenericAgree (evalP R))
    (hα : TypeAlpha R) (E : ExitData R) (a : Fin 3 → K) (h1 : eval a E.eD ≠ 0)
    (h2 : eval (E.upA a) E.eD ≠ 0) (hU : ∀ z : Fin 8 → K, z 7 = 0 → eval z (upJet R E a) = 0)
    (j : Fin 4) :
    crossPolV2 (tab (lowJet R E a)) (tab (upJet R E a)) (tab (upJet3 R E a)) 0 j = 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  set e := E.exitAt a with he
  set e' := E.exitAt (E.upA a) with he'
  set Plo := trAt (loPt (a 0) (a 1) (a 2) e) R with hPlo
  set Pup := trAt (loPt (a 1) (a 2) e e') R with hPup
  have hlow := (hess_eq_bRule hR hα E a h1).1
  have hupp : ∀ k < 2, homogeneousComponent k Pup = 0 := by
    have := (hess_eq_bRule hR hα E (E.upA a) h2).1
    simpa [ExitData.upA, hPup, he'] using this
  have hlo : eval (fun v ↦ (![a 0, a 1, a 2, e, e'] : Fin 5 → K) (lvLo v)) R = 0 := by
    rw [← loPt_eq]; exact eval_R_exit hα a e
  have hup : eval (fun v ↦ (![a 0, a 1, a 2, e, e'] : Fin 5 → K) (lvUp v)) R = 0 := by
    rw [← loPt_eq_up]; exact eval_R_exit hα (E.upA a) e'
  have hT := pairTower_of_frame hR hG (![a 0, a 1, a 2, e, e'] : Fin 5 → K) hlo hup
  rw [← loPt_eq, ← loPt_eq_up] at hT
  have h := hT j
  rw [s17_vTab_eq Plo (hlow 1 (by norm_num)), s17_vTab_eq Pup (hupp 1 (by norm_num))] at h
  have hn := pairTower_next h (fun S hS ↦ by
    rw [Polynomial.coeff_divX, s17_coeff_vTab]
    exact hU _ (by simp [boolVec, hS]))
  convert hn using 2
  · funext S; rw [Polynomial.coeff_divX, s17_coeff_vTab]; rfl
  · funext S; rw [Polynomial.coeff_divX, s17_coeff_vTab]; rfl
  · funext S; rw [Polynomial.coeff_divX, s17_coeff_vTab]; rfl

theorem pderiv_seven_bRule (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) :
    pderiv 7 (bRule l e κ) = lamLin l := by
  simp [bRule, lamLin, pderiv_X, Pi.single_apply]

/-- **Case (U) at a point**: the upper 2-jet is `X₇·λ′`. -/
theorem upJet_eq_of_upTriv [CharZero K] (hR : PolyMA R) (hα : TypeAlpha R) (E : ExitData R)
    (a : Fin 3 → K) (h2 : eval (E.upA a) E.eD ≠ 0)
    (hU : ∀ z : Fin 8 → K, z 7 = 0 → eval z (upJet R E a) = 0) :
    upJet R E a = X 7 * lamLin (E.lamAt (E.upA a)) := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  obtain ⟨κ', hκ'⟩ := (hess_eq_bRule hR hα E (E.upA a) h2).2
  have hupp : upJet R E a = bRule (E.lamAt (E.upA a)) (E.exitGrad (E.upA a)) κ' := by
    have e : loPt (E.upA a 0) (E.upA a 1) (E.upA a 2) (E.exitAt (E.upA a)) =
        loPt (a 1) (a 2) (E.exitAt a) (E.exitAt (E.upA a)) := by simp [ExitData.upA]
    rw [upJet, ← e]; exact hκ'
  have hX : upJet R E a = X 7 * pderiv 7 (upJet R E a) :=
    (eq_X7_mul_iff ((polyMA_homogeneousComponent_s18 (polyMA_trAt _ R) 2) 7)).2 hU
  rw [hX]
  congr 1
  rw [hupp, pderiv_seven_bRule]

/-- **`C₀ ≡ 0` is closed** on a dense open set. -/
theorem closedGen_c0Zero16 [CharZero K] (E : ExitData R) (hD : E.eD ≠ 0) :
    ClosedGen (fun a : Fin 3 → K ↦ ∀ z : Fin 8 → K, z 7 = 0 → eval z (upJet3 R E a) = 0) := by
  have hup := aeval_upPt_eD_ne_zero E hD
  set N : Fin 8 → R3 := ![X 1, X 2, X 2, X 2, -E.eN, -E.eN, -E.eN,
    -(E.clU E.eN * E.eD ^ E.dU E.eD)] with hN
  set D : Fin 8 → R3 := ![1, 1, 1, 1, E.eD, E.eD, E.eD, E.clU E.eD * E.eD ^ E.dU E.eN] with hDd
  have h := closedGen_jetND R N D (fun a ↦ loPt (a 1) (a 2) (E.exitAt a) (E.exitAt (E.upA a)))
    (g₀ := E.eD * E.clU E.eD) (mul_ne_zero hD (E.clU_ne hD hup)) (fun a ha ↦ ?_) 3 {y | y 7 = 0}
  · exact closedGen_congr (fun a ↦ ⟨fun h y hy ↦ h y hy, fun h y hy ↦ h y hy⟩) h
  rw [map_mul] at ha
  have h1 : eval a E.eD ≠ 0 := left_ne_zero_of_mul ha
  have h2 : eval a (E.clU E.eD) ≠ 0 := right_ne_zero_of_mul ha
  have h2' : eval (E.upA a) E.eD ≠ 0 := by
    intro h0; apply h2; rw [E.eval_clU _ a h1, h0, zero_mul]
  have hd : ∀ v, eval a (D v) ≠ 0 := fun v ↦ by
    fin_cases v <;> simp [hDd, h1, h2]
  refine ⟨hd, funext fun v ↦ ?_⟩
  fin_cases v
  · simp [hN, hDd, loPt]
  · simp [hN, hDd, loPt]
  · simp [hN, hDd, loPt]
  · simp [hN, hDd, loPt]
  · simp [hN, hDd, loPt, ExitData.exitAt, neg_div]
  · simp [hN, hDd, loPt, ExitData.exitAt, neg_div]
  · simp [hN, hDd, loPt, ExitData.exitAt, neg_div]
  · simp only [hN, hDd, loPt, Fin.reduceFinMk, Matrix.cons_val, map_neg, map_mul, map_pow]
    rw [E.eval_clU _ a h1, E.eval_clU _ a h1, ExitData.exitAt]
    field_simp

end Second

/-! ## Case (U) on `E₄`: `K ≡ 0` -/

section Assembly

variable [CharZero K] {R : MvPolynomial (Fin 8) K}

/-- `λ | bRule l 0 κ` with `λ ≠ 0` gives a linear cofactor. -/
theorem linCofactor_of_dvd {l : Fin 4 → K} (hl : l ≠ 0) {κ : Fin 2 → Fin 2 → K}
    (h : lamLin l ∣ bRule l 0 κ) :
    ∃ ℓ : MvPolynomial (Fin 8) K, ℓ.totalDegree ≤ 1 ∧ bRule l 0 κ = lamLin l * ℓ := by
  obtain ⟨q, hq⟩ := h
  refine ⟨q, ?_, hq⟩
  by_cases hq0 : q = 0
  · simp [hq0]
  have hlam := lamLin_ne_zero hl
  have h1 := totalDegree_mul_of_isDomain hlam hq0
  rw [← hq, (isHomogeneous_bRule l 0 κ).totalDegree (by rw [hq]; exact mul_ne_zero hlam hq0),
    (isHomogeneous_lamLin l).totalDegree hlam] at h1
  omega

/-- **Case (U) on `E₄` gives `K ≡ 0`** (Theorem 64.5 (U), Theorem 58.3 (U)), from the pair-level
Propositions 58.1, 64.2, Remark 47.1 and Proposition 58.2. -/
theorem kZero16_of_upTriv (h581 : Prop58_1 (K := K)) (h642 : Prop64_2 (K := K))
    (hSh : Rem47_1Shape (K := K)) (hRK : Rem47_1K (K := K)) (h582 : Prop58_2R (K := K))
    {E : ExitData R} (hS : S16Setting R E) (hE4 : E.E4) {y : K} (hc : E.ConstAt y)
    (hU : UpTriv R E) : KZero16 R E := by
  classical
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hα : TypeAlpha R := hS.ord.1
  have hN := E.eN_eq_of_constAt hS.eD hc
  set S6 : Finset (Fin 8) := {1, 2, 3, 4, 5, 6}
  have hup := aeval_upPt_eD_ne_zero E hS.eD
  set G : R3 := E.eD * ∏ v ∈ S6.filter (fun v ↦ E.lam v ≠ 0), E.lam v with hGd
  have hG0 : G ≠ 0 :=
    mul_ne_zero hS.eD (Finset.prod_ne_zero_iff.mpr fun v hv ↦ (Finset.mem_filter.mp hv).2)
  set F : R3 := E.eD * ∏ v ∈ S6.filter (fun v ↦ aeval E.upPt (E.lam v) ≠ 0), E.lam v with hFd
  have hF0 : aeval E.upPt F ≠ 0 := by
    rw [hFd, map_mul, map_prod]
    exact mul_ne_zero hup (Finset.prod_ne_zero_iff.mpr fun v hv ↦ (Finset.mem_filter.mp hv).2)
  obtain ⟨g, hg, hgen⟩ := exists_generic_exit E hS.eD F hF0
  have hl1 : E.lam 1 = 0 := hE4 1 (by decide)
  have hl2 : E.lam 2 = 0 := hE4 2 (by decide)
  have hAB : Generic3 (fun a ↦ (∀ z : Fin 8 → K, z 7 = 0 → eval z (upJet3 R E a) = 0) ∨
      ∃ ℓ : MvPolynomial (Fin 8) K, ℓ.totalDegree ≤ 1 ∧ lowJet R E a = lamLin (E.lamAt a) * ℓ) := by
    have hpt := generic3_and (generic3_and hU (hSh R E y hS hc hU))
      (generic3_ne_zero (mul_ne_zero hg hG0))
    refine generic3_imp (fun a ⟨⟨hUa, κt, hκt⟩, ha⟩ ↦ ?_) hpt
    rw [map_mul] at ha
    obtain ⟨h1, hFa⟩ := hgen a (left_ne_zero_of_mul ha)
    have hGa := right_ne_zero_of_mul ha
    rw [hGd, map_mul, map_prod] at hGa
    rw [hFd, map_mul, map_prod] at hFa
    have h2 : eval (E.upA a) E.eD ≠ 0 := left_ne_zero_of_mul hFa
    have hlo : ∀ v ∈ S6, E.lam v ≠ 0 → eval a (E.lam v) ≠ 0 := fun v hv hv0 ↦
      Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hGa) v (Finset.mem_filter.mpr ⟨hv, hv0⟩)
    have hupv : ∀ v ∈ S6, aeval E.upPt (E.lam v) ≠ 0 → eval (E.upA a) (E.lam v) ≠ 0 :=
      fun v hv hv0 ↦ Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hFa) v
        (Finset.mem_filter.mpr ⟨hv, hv0⟩)
    obtain ⟨κ, hκ⟩ := (hess_eq_bRule hS.ma hα E a h1).2
    have hg0 := E.exitGrad_eq_zero_of_eN hN a h1
    have hlow : lowJet R E a = bRule (E.lamAt a) 0 κ := by rw [← hg0]; exact hκ
    have hupp := upJet_eq_of_upTriv hS.ma hα E a h2 hUa
    have hpair : SecondPairCons (E.lamAt a) κ (E.lamAt (E.upA a)) κt := by
      intro j
      have h := secondPair16_at hS.ma hS.ga hα E a h1 h2 hUa j
      have h7 : ∀ S, 7 ∉ S → tab (upJet R E a) S = 0 := fun S hS7 ↦ by
        rw [hupp]; exact tab_X7_mul_eq_zero _ S hS7
      rw [crossPolV2_congr_of_seven _ h7 (U' := tab (upJet3 R E a)) (U'' := tab (c0Form κt))
        (fun S hS7 ↦ hκt (boolVec S) (by simp [boolVec, hS7]))] at h
      rw [hlow, hupp] at h
      exact h
    -- the patterns
    have hz0 : E.lamAt a 0 = 0 := by simp [ExitData.lamAt, hl1]
    have hz1 : E.lamAt a 1 = 0 := by simp [ExitData.lamAt, hl2]
    have hz0' : E.lamAt (E.upA a) 0 = 0 := by simp [ExitData.lamAt, hl1]
    have hz1' : E.lamAt (E.upA a) 1 = 0 := by simp [ExitData.lamAt, hl2]
    have hidx : ∀ k : Fin 6, (![1, 2, 3, 4, 5, 6] : Fin 6 → Fin 8) k ∈ S6 := by decide
    have hl : E.lamAt a ≠ 0 := by
      intro h0
      rcases lam45_of_notSubC E hS.notC with h4 | h5
      · have := congrFun h0 2
        exact mul_ne_zero h1 (hlo 4 (by decide) h4) this
      · have := congrFun h0 3
        exact mul_ne_zero h1 (hlo 5 (by decide) h5) this
    have hl' : E.lamAt (E.upA a) ≠ 0 := by
      have hU6 := hS.zup
      push_neg at hU6
      obtain ⟨v, hv, hv0⟩ := hU6
      intro h0
      have hk : ∃ k : Fin 6, (![1, 2, 3, 4, 5, 6] : Fin 6 → Fin 8) k = v := by
        simp [S6] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]
      obtain ⟨k, rfl⟩ := hk
      have := lam6_lamAt E hα (E.upA a) h2 k
      rw [h0] at this
      have hz : lam6 (0 : Fin 4 → K) k = 0 := by fin_cases k <;> simp [lam6]
      rw [hz] at this
      exact mul_ne_zero h2 (hupv _ (hidx k) hv0) this.symm
    have hsub : ∀ k, lam6 (E.lamAt a) k = 0 → lam6 (E.lamAt (E.upA a)) k = 0 := by
      intro k hk
      rw [lam6_lamAt E hα a h1] at hk
      rw [lam6_lamAt E hα (E.upA a) h2]
      have hz : E.lam ((![1, 2, 3, 4, 5, 6] : Fin 6 → Fin 8) k) = 0 := by
        by_contra hne
        exact mul_ne_zero h1 (hlo _ (hidx k) hne) hk
      simp [ExitData.lamPt, hz]
    have hC0 : κt = 0 → ∀ z : Fin 8 → K, z 7 = 0 → eval z (upJet3 R E a) = 0 := by
      rintro rfl z hz
      rw [hκt z hz]
      simp [c0Form]
    by_cases hzs : E.lam 4 = 0 ∨ E.lam 5 = 0 ∨ E.lam 6 = 0
    · have hpat : lam6 (E.lamAt a) 3 = 0 ∨ lam6 (E.lamAt a) 4 = 0 ∨ lam6 (E.lamAt a) 5 = 0 := by
        rw [lam6_lamAt E hα a h1, lam6_lamAt E hα a h1, lam6_lamAt E hα a h1]
        rcases hzs with h | h | h
        · left; simp [ExitData.lamPt, h]
        · right; left; simp [ExitData.lamPt, h]
        · right; right; simp [ExitData.lamPt, h]
      rcases h642 _ _ κ κt hz0 hz1 hz0' hz1' hl hl' hpat hsub hpair with h | h | h
      · exact Or.inl (hC0 h)
      · refine Or.inr ⟨X 7, by simp [totalDegree_X], ?_⟩
        rw [hlow, h, bRule_zero_zero, mul_comm]
      · obtain ⟨ℓ, hℓ, hL⟩ := linCofactor_of_dvd hl h
        exact Or.inr ⟨ℓ, hℓ, by rw [hlow, hL]⟩
    · push_neg at hzs
      have hne : ∀ k : Fin 6, 3 ≤ k.val → lam6 (E.lamAt a) k ≠ 0 := by
        intro k hk
        rw [lam6_lamAt E hα a h1]
        have hv : (![1, 2, 3, 4, 5, 6] : Fin 6 → Fin 8) k = 4 ∨
            (![1, 2, 3, 4, 5, 6] : Fin 6 → Fin 8) k = 5 ∨
            (![1, 2, 3, 4, 5, 6] : Fin 6 → Fin 8) k = 6 := by
          fin_cases k <;> simp at hk ⊢
        have hv0 : E.lam ((![1, 2, 3, 4, 5, 6] : Fin 6 → Fin 8) k) ≠ 0 := by
          rcases hv with h | h | h <;> rw [h]
          exacts [hzs.1, hzs.2.1, hzs.2.2]
        exact mul_ne_zero h1 (hlo _ (hidx k) hv0)
      rcases h581 _ _ κ κt hz0 hz1 (hne 3 (by decide)) (hne 4 (by decide)) (hne 5 (by decide))
        hz0' hz1' hl' hpair with h | h
      · exact Or.inl (hC0 h)
      · obtain ⟨ℓ, hℓ, hL⟩ := linCofactor_of_dvd hl h
        exact Or.inr ⟨ℓ, hℓ, by rw [hlow, hL]⟩
  rcases generic3_or_left (closedGen_c0Zero16 E hS.eD) hAB with h | h
  · exact hRK R E y hS hc hU h
  · exact h582 R E y hS hE4 hc hU h

/-- **Theorem 64.5, case (U)** from the named steps. -/
theorem thm64U_of (h452 : Prop45_2U (K := K)) (h581 : Prop58_1 (K := K))
    (h642 : Prop64_2 (K := K)) (hSh : Rem47_1Shape (K := K)) (hRK : Rem47_1K (K := K))
    (h582 : Prop58_2R (K := K)) (h451 : Lemma45_1R (K := K)) : Thm64U (K := K) := by
  intro R E hS hE4 hU
  obtain ⟨y, hc⟩ := h452 R E hS hU
  exact linFactor_of_X7 (h451 R E y hS hc (kZero16_of_upTriv h581 h642 hSh hRK h582 hS hE4 hc hU))

end Assembly

end

end IntegrableSystems.CubeType.O2ConjS1
