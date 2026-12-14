module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S16LU
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Cor47
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Lin56Mob

/-!
# S1.6, case (U): `K ≡ 0` from the second pair and Corollary 47.4 (lane L33, `Thm57UK`)

Jet tower `docs/conjectures/o2-jet-tower.md` §45 (Proposition 45.2 (2), the next order in case 2),
§47 (Remark 47.1, Corollary 47.4), §57 (Theorem 57.1, case (U)).

With a constant exit `y*` the lower 2-jet is `bRule λ_a 0 κ(a)`, and `κ(a)ᵢⱼ` is the value at
`(a₀, a₁³, a₂³, y*)` of `∂_{1+i}∂_{4+j}R`, a polynomial `kapP R y* i j` in `a`.

* `kapP`, `eval_kapP`, `lowJet_eq_kapP`: the lower 2-jet in terms of `kapP`.
* **`kapP_degreeOf_two`** (characteristic zero): `κ(a)` is affine in `a₂` (the paper's "`K` is affine
  in each of `a₀, a₁, a₂`"): `∂_{a₂}²` of `aeval (lvlY y) (∂_u ∂_s R)` is `2·∂₄∂₅∂₆∂_u R` at the level
  point, and `∂_{a₂}³` of the vanishing gradient `aeval (lvlY y) (∂_u R)` is `6·∂₄∂₅∂₆∂_u R`.
* **`kapP_upper_zero`**: case (U) (`K′ = 0` at `a′ = (a₁, a₂, y*)`) gives `κ(b₀, b₁, y*) = 0` for all
  `b` (Proposition 45.2 (2): `K = (a₂ − y*)·K̃`, `K̃ = ∂_{a₂}K`).
* `SecondPairR` (stated here, proved in `CubeTypeO2ConjS1S16LUR` as `secondPairR`): the second pair of §45 at the rule, with an upper cubic form
  `c0Form κt` (Remark 47.1) whose vanishing forces `K̃(a₁, a₂) = 0`.
* **`thm57UK_of`** (characteristic zero): `SecondPairR` and `Cor47_4` give `Thm57UK`.
* `thm57U_of_pair`: hence `Thm57U` from `SecondPairR` and `Cor47_4`.

Not claimed here: `SecondPairR` (see `secondPairR`), `Cor47_4`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower

noncomputable section

variable {K : Type*} [Field K]

local notation "R3" => MvPolynomial (Fin 3) K

/-! ## The level substitution -/

/-- `X ↦ (a₀, a₁³, a₂³, y)` as a substitution into `K[a₀, a₁, a₂]`. -/
def lvlY (y : K) : Fin 8 → R3 := ![X 0, X 1, X 1, X 1, X 2, X 2, X 2, C y]

theorem eval_aeval_s16 {n m : ℕ} (x : Fin n → K) (σ : Fin m → MvPolynomial (Fin n) K)
    (p : MvPolynomial (Fin m) K) : eval x (aeval σ p) = eval (fun i ↦ eval x (σ i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n ih => simp only [map_mul, aeval_X, eval_X, ih]

theorem eval_aeval_lvlY (y : K) (a : Fin 3 → K) (P : MvPolynomial (Fin 8) K) :
    eval a (aeval (lvlY y) P) = eval (loPt (a 0) (a 1) (a 2) y) P := by
  rw [eval_aeval_s16]
  congr 2
  funext i; fin_cases i <;> simp [lvlY, loPt]

/-- **The chain rule for `a₂`**: `∂_{a₂} ∘ aeval (lvlY y) = aeval (lvlY y) ∘ (∂₄ + ∂₅ + ∂₆)`. -/
theorem pderiv_two_aeval_lvlY (y : K) (P : MvPolynomial (Fin 8) K) :
    pderiv 2 (aeval (lvlY y) P) = aeval (lvlY y) (pderiv 4 P + pderiv 5 P + pderiv 6 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p n ih =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, ih, pderiv_X, map_add]
    fin_cases n <;> simp [lvlY, Pi.single_apply] <;> ring

/-! ## `κ(a)` as a polynomial -/

/-- `κ(a)ᵢⱼ = ∂_{1+i}∂_{4+j}R(a₀, a₁³, a₂³, y)`. -/
def kapP (R : MvPolynomial (Fin 8) K) (y : K) (i j : Fin 2) : R3 :=
  aeval (lvlY y) (pderiv ((![1, 2] : Fin 2 → Fin 8) i) (pderiv ((![4, 5] : Fin 2 → Fin 8) j) R))

theorem s16k_pderiv_aeval_shift (x : Fin 8 → K) (u : Fin 8) (p : MvPolynomial (Fin 8) K) :
    pderiv u (aeval (fun i ↦ (X i + C (x i) : MvPolynomial (Fin 8) K)) p) =
      aeval (fun i ↦ (X i + C (x i) : MvPolynomial (Fin 8) K)) (pderiv u p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n ih =>
    simp only [map_mul, pderiv_mul, ih, aeval_X, map_add]
    by_cases hn : n = u
    · subst hn; simp
    · simp [pderiv_X_of_ne hn, Pi.single_apply, Ne.symm hn]

theorem s16k_eval_zero_aeval_shift (x : Fin 8 → K) (p : MvPolynomial (Fin 8) K) :
    eval (0 : Fin 8 → K) (aeval (fun i ↦ (X i + C (x i) : MvPolynomial (Fin 8) K)) p) = eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n ih =>
    simp only [map_mul, aeval_X, map_add, eval_X, eval_C, Pi.zero_apply, zero_add]
    rw [ih]

private theorem s16k_coeff_zero_dd (u v : Fin 8) (T : MvPolynomial (Fin 8) K) :
    (pderiv u (pderiv v T)).coeff 0 =
      T.coeff (Finsupp.single v 1 + Finsupp.single u 1) *
        (((Finsupp.single u 1 : Fin 8 →₀ ℕ) v : K) + 1) := by
  rw [coeff_pderiv, coeff_pderiv]
  simp [add_comm]

private theorem s16k_eval_zero_dd (u v : Fin 8) (T : MvPolynomial (Fin 8) K) :
    eval (0 : Fin 8 → K) (pderiv u (pderiv v T)) =
      eval (0 : Fin 8 → K) (pderiv u (pderiv v (homogeneousComponent 2 T))) := by
  rw [eval_zero, constantCoeff_eq, constantCoeff_eq, s16k_coeff_zero_dd, s16k_coeff_zero_dd,
    coeff_homogeneousComponent]
  have : (Finsupp.single v 1 + Finsupp.single u 1 : Fin 8 →₀ ℕ).degree = 2 := by
    rw [map_add]; simp
  rw [if_pos this]

/-- Second derivatives of `R` at a point are those of its 2-jet. -/
theorem eval_dd_eq_jet {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (x : Fin 8 → K) (u v : Fin 8) :
    eval x (pderiv u (pderiv v R)) =
      eval (0 : Fin 8 → K) (pderiv u (pderiv v (homogeneousComponent 2 (trAt x R)))) := by
  rw [← s16k_eval_zero_dd, O2ConjS2.trAt_eq_aeval hR, s16k_pderiv_aeval_shift,
    s16k_pderiv_aeval_shift, s16k_eval_zero_aeval_shift]

theorem dd_bRule (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) (i j : Fin 2) :
    eval (0 : Fin 8 → K) (pderiv ((![1, 2] : Fin 2 → Fin 8) i)
      (pderiv ((![4, 5] : Fin 2 → Fin 8) j) (bRule l e κ))) = κ i j := by
  fin_cases i <;> fin_cases j <;> simp [bRule, Pi.single_apply]

/-- **The lower 2-jet at a constant exit** is `bRule λ_a 0 κ(a)` with `κ(a) = kapP(a)`. -/
theorem lowJet_eq_kapP [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hα : TypeAlpha R) (E : ExitData R) {y : K} (hc : ∀ i, pderiv i E.eN = 0 ∧ pderiv i E.eD = 0)
    (hy : ∀ a, E.exitAt a = y) (a : Fin 3 → K) (ha : eval a E.eD ≠ 0) :
    lowJet R E a = bRule (E.lamAt a) 0 (fun i j ↦ eval a (kapP R y i j)) := by
  obtain ⟨κ, hκ⟩ := (hess_eq_bRule hR hα E a ha).2
  have hg : E.exitGrad a = 0 := by
    funext i; simp [ExitData.exitGrad, (hc i).1, (hc i).2]
  have hlow : lowJet R E a = bRule (E.lamAt a) 0 κ := by
    rw [lowJet, hκ, hg]; rfl
  have hk : κ = fun i j ↦ eval a (kapP R y i j) := by
    funext i j
    rw [kapP, eval_aeval_lvlY, ← hy a, eval_dd_eq_jet hR]
    have : homogeneousComponent 2 (trAt (loPt (a 0) (a 1) (a 2) (E.exitAt a)) R) =
        bRule (E.lamAt a) 0 κ := hlow
    rw [this, dd_bRule]
  rw [hlow, hk]

/-! ## `κ` is affine in `a₂` -/

/-- `aeval (lvlY y)` of the gradient vanishes at a constant exit. -/
theorem aeval_lvlY_pderiv_eq_zero [CharZero K] {R : MvPolynomial (Fin 8) K} (E : ExitData R)
    (hD : E.eD ≠ 0) {y : K} (hc : ∀ i, pderiv i E.eN = 0 ∧ pderiv i E.eD = 0)
    (hy : ∀ a, E.exitAt a = y) (u : Fin 8) : aeval (lvlY y) (pderiv u R) = 0 := by
  haveI : Infinite K := Infinite.of_injective ((↑) : ℕ → K) Nat.cast_injective
  refine MvPolynomial.funext fun a ↦ ?_
  rw [eval_aeval_lvlY, eval_pderiv_loPt, map_zero]
  have hDc := eval_eq_of_pderiv_eq_zero (fun i ↦ (hc i).2)
  have hD0 : eval a E.eD ≠ 0 := by
    intro h0; apply hD
    refine MvPolynomial.funext fun b ↦ ?_
    rw [hDc b a, h0, map_zero]
  have := hy a
  rw [ExitData.exitAt] at this
  rw [← this]
  field_simp
  ring

theorem pderiv_four_five_six_cube {R : MvPolynomial (Fin 8) K} [CharZero K] (hR : PolyMA R)
    (u : Fin 8) (y : K) :
    pderiv 2 (pderiv 2 (pderiv 2 (aeval (lvlY y) (pderiv u R)))) =
      6 * aeval (lvlY y) (pderiv 4 (pderiv 5 (pderiv 6 (pderiv u R)))) := by
  set Q := pderiv u R
  have hQ : PolyMA Q := fun v ↦ (degreeOf_pderiv_le' v u R).trans (hR v)
  obtain ⟨p1, p2, p3, p4, p5⟩ := perm_triple Q
  have zz : ∀ a b c : Fin 8, a = b ∨ b = c ∨ a = c → pderiv a (pderiv b (pderiv c Q)) = 0 :=
    fun a b c h ↦ z3 hQ a b c h
  simp only [pderiv_two_aeval_lvlY, map_add, p1, p2, p3, p4, p5,
    zz 4 4 4 (by decide), zz 4 4 5 (by decide), zz 4 4 6 (by decide), zz 5 5 4 (by decide),
    zz 5 5 5 (by decide), zz 5 5 6 (by decide), zz 6 6 4 (by decide), zz 6 6 5 (by decide),
    zz 6 6 6 (by decide), zz 4 5 5 (by decide), zz 4 6 6 (by decide), zz 5 4 4 (by decide),
    zz 5 6 6 (by decide), zz 6 4 4 (by decide), zz 6 5 5 (by decide), zz 4 5 4 (by decide),
    zz 4 6 4 (by decide), zz 5 4 5 (by decide), zz 5 6 5 (by decide), zz 6 4 6 (by decide),
    zz 6 5 6 (by decide), map_zero, add_zero, zero_add]
  ring

theorem kapP_eq (R : MvPolynomial (Fin 8) K) (y : K) (i j : Fin 2) :
    kapP R y i j = aeval (lvlY y)
      (pderiv ((![4, 5] : Fin 2 → Fin 8) j) (pderiv ((![1, 2] : Fin 2 → Fin 8) i) R)) := by
  rw [kapP, IntegrableSystems.CubeType.ParityPencil.pderiv_comm]

/-- `∂_{a₂}²κ(a) = 2·∂₄∂₅∂₆∂_u R` at the level point. -/
theorem pderiv_sq_kapP {R : MvPolynomial (Fin 8) K} [CharZero K] (hR : PolyMA R) (y : K)
    (i j : Fin 2) :
    pderiv 2 (pderiv 2 (kapP R y i j)) =
      2 * aeval (lvlY y) (pderiv 4 (pderiv 5 (pderiv 6 (pderiv ((![1, 2] : Fin 2 → Fin 8) i) R)))) := by
  rw [kapP_eq]
  set Q := pderiv ((![1, 2] : Fin 2 → Fin 8) i) R
  have hQ : PolyMA Q := fun v ↦ (degreeOf_pderiv_le' v _ R).trans (hR v)
  obtain ⟨p1, p2, p3, p4, p5⟩ := perm_triple Q
  have zz : ∀ a b c : Fin 8, a = b ∨ b = c ∨ a = c → pderiv a (pderiv b (pderiv c Q)) = 0 :=
    fun a b c h ↦ z3 hQ a b c h
  fin_cases j <;>
  simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, pderiv_two_aeval_lvlY, map_add, p1, p2, p3, p4, p5,
    zz 4 4 4 (by decide), zz 4 4 5 (by decide), zz 4 4 6 (by decide), zz 5 5 4 (by decide),
    zz 5 5 5 (by decide), zz 5 5 6 (by decide), zz 6 6 4 (by decide), zz 6 6 5 (by decide),
    zz 6 6 6 (by decide), zz 4 5 5 (by decide), zz 4 6 6 (by decide), zz 5 4 4 (by decide),
    zz 5 6 6 (by decide), zz 6 4 4 (by decide), zz 6 5 5 (by decide), zz 4 5 4 (by decide),
    zz 4 6 4 (by decide), zz 5 4 5 (by decide), zz 5 6 5 (by decide), zz 6 4 6 (by decide),
    zz 6 5 6 (by decide), map_zero, add_zero, zero_add] <;>
  ring

/-- **`κ` is affine in `a₂`**, in the form used below: `∂_{a₂}²κ = 0`. -/
theorem pderiv_sq_kapP_eq_zero [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (E : ExitData R) (hD : E.eD ≠ 0) {y : K} (hc : ∀ i, pderiv i E.eN = 0 ∧ pderiv i E.eD = 0)
    (hy : ∀ a, E.exitAt a = y) (i j : Fin 2) : pderiv 2 (pderiv 2 (kapP R y i j)) = 0 := by
  rw [pderiv_sq_kapP hR]
  have h := pderiv_four_five_six_cube hR ((![1, 2] : Fin 2 → Fin 8) i) y
  rw [aeval_lvlY_pderiv_eq_zero E hD hc hy, map_zero, map_zero, map_zero] at h
  have h6 : (6 : R3) ≠ 0 := by
    rw [show (6 : R3) = C 6 from (map_ofNat C 6).symm, Ne, C_eq_zero]; norm_num
  rw [(mul_eq_zero.mp h.symm).resolve_left h6, mul_zero]

theorem kapP_degreeOf_two [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (E : ExitData R) (hD : E.eD ≠ 0) {y : K} (hc : ∀ i, pderiv i E.eN = 0 ∧ pderiv i E.eD = 0)
    (hy : ∀ a, E.exitAt a = y) (i j : Fin 2) : (kapP R y i j).degreeOf 2 ≤ 1 :=
  degreeOf_le_one_of_pderiv_sq 2 _ (pderiv_sq_kapP_eq_zero hR E hD hc hy i j)

/-! ## Case (U): `K(b₀, b₁, y*) = 0` -/

/-- A rule `bRule l 0 κ` that vanishes on `{X₇ = 0}` has `κ = 0`. -/
theorem bRule_kappa_eq_zero {l : Fin 4 → K} {κ : Fin 2 → Fin 2 → K}
    (h : ∀ y : Fin 8 → K, y 7 = 0 → eval y (bRule l 0 κ) = 0) : κ = 0 := by
  funext i j
  have := h (fun k ↦ if k = (![1, 2] : Fin 2 → Fin 8) i ∨ k = (![4, 5] : Fin 2 → Fin 8) j then 1
    else 0) (by fin_cases i <;> fin_cases j <;> simp)
  fin_cases i <;> fin_cases j <;> simpa [bRule] using this

/-- `p` free of `a₂` takes the same value at `b` and at `(b₀, b₁, y)`. -/
theorem eval_congr_two {p : R3} (h : (2 : Fin 3) ∉ p.vars) (b : Fin 3 → K) (y : K) :
    eval b p = eval ![b 0, b 1, y] p := by
  show eval₂ (RingHom.id K) b p = eval₂ (RingHom.id K) ![b 0, b 1, y] p
  refine eval₂_congr (f := RingHom.id K) (p := p) b _ ?_
  intro i c hi hc
  fin_cases i
  · rfl
  · rfl
  · exact absurd ((mem_vars_iff_mem_support _).mpr ⟨c, mem_support_iff.mpr hc, hi⟩) h

/-- A polynomial vanishing at `(a₁, a₂, y)` for generic `a` vanishes at every `(b₀, b₁, y)`. -/
theorem eval_shift_zero_of_generic [Infinite K] {p : R3} (y : K)
    (h : Generic3 (fun a ↦ eval ![a 1, a 2, y] p = 0)) (b : Fin 3 → K) :
    eval ![b 0, b 1, y] p = 0 := by
  obtain ⟨g, hg, hgen⟩ := h
  set F : R3 := aeval ![X 1, X 2, C y] p with hF
  have hev : ∀ a : Fin 3 → K, eval a F = eval ![a 1, a 2, y] p := fun a ↦ by
    rw [hF, eval_aeval_s16]
    congr 2
    funext k; fin_cases k <;> simp
  have hF0 : F = 0 := eq_zero_of_generic hg fun a ha ↦ by rw [hev]; exact hgen a ha
  have := hev ![0, b 0, b 1]
  rw [hF0, map_zero] at this
  simpa using this.symm

theorem eval_ne_zero_of_const [CharZero K] {R : MvPolynomial (Fin 8) K} (E : ExitData R)
    (hD : E.eD ≠ 0) (hc : ∀ i, pderiv i E.eN = 0 ∧ pderiv i E.eD = 0) (a : Fin 3 → K) :
    eval a E.eD ≠ 0 := by
  haveI : Infinite K := Infinite.of_injective ((↑) : ℕ → K) Nat.cast_injective
  have hDc := eval_eq_of_pderiv_eq_zero (fun i ↦ (hc i).2)
  intro h0; apply hD
  refine MvPolynomial.funext fun b ↦ ?_
  rw [hDc b a, h0, map_zero]

/-- **Case (U) gives `K(b₀, b₁, y*) = 0`** (Proposition 45.2 (2)). -/
theorem kapP_upper_zero [CharZero K] {R : MvPolynomial (Fin 8) K} {E : ExitData R}
    (hS : S16Setting R E) (hT : UpTriv R E) {y : K}
    (hc : ∀ i, pderiv i E.eN = 0 ∧ pderiv i E.eD = 0) (hy : ∀ a, E.exitAt a = y) (i j : Fin 2)
    (b : Fin 3 → K) : eval ![b 0, b 1, y] (kapP R y i j) = 0 := by
  haveI : Infinite K := Infinite.of_injective ((↑) : ℕ → K) Nat.cast_injective
  refine eval_shift_zero_of_generic y ?_ b
  refine generic3_imp ?_ hT
  intro a hTa
  have hup : E.upA a = ![a 1, a 2, y] := by
    funext k; fin_cases k <;> simp [ExitData.upA, hy a]
  have hlj := lowJet_eq_kapP hS.ma hS.ord.1 E hc hy (E.upA a)
    (eval_ne_zero_of_const E hS.eD hc _)
  have e : loPt (E.upA a 0) (E.upA a 1) (E.upA a 2) (E.exitAt (E.upA a)) =
      loPt (a 1) (a 2) (E.exitAt a) (E.exitAt (E.upA a)) := by simp [ExitData.upA]
  have hupp : upJet R E a = bRule (E.lamAt (E.upA a)) 0
      (fun i j ↦ eval (E.upA a) (kapP R y i j)) := by
    rw [upJet, ← e]; exact hlj
  have hk := bRule_kappa_eq_zero (fun z hz ↦ by rw [← hupp]; exact hTa z hz)
  have := congrFun (congrFun hk i) j
  simpa [hup] using this

/-! ## The second pair and Corollary 47.4 -/

/-- **The second pair of §45 at the rule** (named, open): in case (U) with constant exit `y*`, for
generic `a`, the pair `(λ_a, K(a); λ(a′), C₀)` is consistent (`SecondPairCons`, from the pair tower
at `(a, y*)` and `(a′, y*)`, `secondPairCons_of_tower`), with the upper cubic form `C₀ = c0Form κt`
of Remark 47.1, and `κt = 0` forces `K̃(a₁, a₂) = ∂_{a₂}K(a′) = 0`. -/
def SecondPairR : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R) (y : K), S16Setting R E →
  ¬ E.E4 → UpTriv R E → (∀ i, pderiv i E.eN = 0 ∧ pderiv i E.eD = 0) → (∀ a, E.exitAt a = y) →
  Generic3 (fun a ↦ ∃ κt : Fin 2 → Fin 2 → K,
    SecondPairCons (E.lamAt a) (fun i j ↦ eval a (kapP R y i j)) (E.lamAt (E.upA a)) κt ∧
    (κt = 0 → ∀ i j, eval (E.upA a) (pderiv 2 (kapP R y i j)) = 0))

theorem s16k_bRule_zero_zero (l : Fin 4 → K) : bRule l 0 0 = X 7 * lamLin l := by
  simp [bRule, lamLin]

/-- **`Thm57UK` from the second pair and Corollary 47.4** (characteristic zero). -/
theorem thm57UK_of [CharZero K] (hP : SecondPairR (K := K)) (hC : Cor47_4 (K := K)) :
    Thm57UK (K := K) := by
  intro R E hS hE4 hT hc
  haveI : Infinite K := Infinite.of_injective ((↑) : ℕ → K) Nat.cast_injective
  have hD0 := eval_ne_zero_of_const E hS.eD hc
  have hN := eval_eq_of_pderiv_eq_zero (fun i ↦ (hc i).1)
  have hDc := eval_eq_of_pderiv_eq_zero (fun i ↦ (hc i).2)
  set y := E.exitAt 0 with hy0
  have hy : ∀ a, E.exitAt a = y := fun a ↦ by rw [hy0, ExitData.exitAt, ExitData.exitAt, hN a 0, hDc a 0]
  have hup : ∀ a, E.upA a = ![a 1, a 2, y] := fun a ↦ by
    funext k; fin_cases k <;> simp [ExitData.upA, hy a]
  -- nondegeneracy of `λ`, `λ′` at the generic point
  have hα := hS.ord.1
  have h45 := lam45_of_notSubC E hS.notC
  have h12 : E.lam 1 ≠ 0 ∨ E.lam 2 ≠ 0 := by
    by_contra h; push_neg at h
    apply hE4
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact h.1
    · exact h.2
    · show E.lam 3 = 0
      rw [lam_three E hα 0 (hD0 0), h.1, h.2]; ring
  have hg45 : Generic3 (fun a ↦ E.lamAt a 2 ≠ 0 ∨ E.lamAt a 3 ≠ 0) := by
    rcases h45 with h | h
    · exact generic3_imp (fun a ha ↦ Or.inl (mul_ne_zero (hD0 a) ha)) (generic3_ne_zero h)
    · exact generic3_imp (fun a ha ↦ Or.inr (mul_ne_zero (hD0 a) ha)) (generic3_ne_zero h)
  have hg12 : Generic3 (fun a ↦ E.lamAt a 0 ≠ 0 ∨ E.lamAt a 1 ≠ 0) := by
    rcases h12 with h | h
    · exact generic3_imp (fun a ha ↦ Or.inl (mul_ne_zero (hD0 a) ha)) (generic3_ne_zero h)
    · exact generic3_imp (fun a ha ↦ Or.inr (mul_ne_zero (hD0 a) ha)) (generic3_ne_zero h)
  have hgu := generic_upper hα E hS.eD hS.zup
  have hpair := hP R E y hS hE4 hT hc hy
  -- the dichotomy at the generic point
  have hOr : Generic3 (fun a ↦ (∀ i j, eval ![a 1, a 2, y] (pderiv 2 (kapP R y i j)) = 0) ∨
      ∀ i j, eval a (kapP R y i j) = 0) := by
    refine generic3_imp ?_ (generic3_and (generic3_and hg45 hg12) (generic3_and hgu hpair))
    rintro a ⟨⟨h1, h2⟩, ⟨⟨-, -, h3⟩, κt, hsp, hκt⟩⟩
    rcases hC _ _ _ _ h1 h3 h2 hsp with h | h
    · left; intro i j; rw [← hup a]; exact hκt h i j
    · right; intro i j; exact congrFun (congrFun h i) j
  have hA : ClosedGen (fun a : Fin 3 → K ↦
      ∀ i j, eval ![a 1, a 2, y] (pderiv 2 (kapP R y i j)) = 0) := by
    refine ⟨1, one_ne_zero, {f | ∃ i j, f = aeval ![X 1, X 2, C y] (pderiv 2 (kapP R y i j))},
      fun a _ ↦ ?_⟩
    have hev : ∀ q : R3, eval a (aeval ![X 1, X 2, C y] q) = eval ![a 1, a 2, y] q := fun q ↦ by
      rw [eval_aeval_s16]; congr 2; funext k; fin_cases k <;> simp
    constructor
    · rintro h f ⟨i, j, rfl⟩; rw [hev]; exact h i j
    · intro h i j; rw [← hev]; exact h _ ⟨i, j, rfl⟩
  have hB : ClosedGen (fun a : Fin 3 → K ↦ ∀ i j, eval a (kapP R y i j) = 0) := by
    refine ⟨1, one_ne_zero, {f | ∃ i j, f = kapP R y i j}, fun a _ ↦ ?_⟩
    constructor
    · rintro h f ⟨i, j, rfl⟩; exact h i j
    · intro h i j; exact h _ ⟨i, j, rfl⟩
  have hK : ∀ a, (∀ i j, eval a (kapP R y i j) = 0) →
      lowJet R E a = X 7 * lamLin (E.lamAt a) := fun a ha ↦ by
    rw [lowJet_eq_kapP hS.ma hα E hc hy a (hD0 a), ← s16k_bRule_zero_zero]
    congr 1; funext i j; exact ha i j
  rcases generic3_or hA hB hOr with h | h
  · -- `K̃ ≡ 0`, and `K(b₀, b₁, y*) = 0`: `K ≡ 0`
    refine ⟨1, one_ne_zero, fun a _ ↦ hK a fun i j ↦ ?_⟩
    have hd2 : pderiv 2 (kapP R y i j) = 0 := by
      have hfree : (2 : Fin 3) ∉ (pderiv 2 (kapP R y i j)).vars :=
        notMem_vars_of_pderiv_eq_zero (pderiv_sq_kapP_eq_zero hS.ma E hS.eD hc hy i j)
      refine MvPolynomial.funext fun b ↦ ?_
      rw [eval_congr_two hfree b y, map_zero]
      exact eval_shift_zero_of_generic y (generic3_imp (fun a ha ↦ ha i j) h) b
    rw [eval_congr_two (notMem_vars_of_pderiv_eq_zero hd2) a y]
    exact kapP_upper_zero hS hT hc hy i j a
  · exact generic3_imp hK h

/-- **`Thm57U` from the second pair and Corollary 47.4** (characteristic zero). -/
theorem thm57U_of_pair [CharZero K] (hP : SecondPairR (K := K)) (hC : Cor47_4 (K := K)) :
    Thm57U (K := K) :=
  thm57U_of (thm57UK_of hP hC)

end

end IntegrableSystems.CubeType.O2ConjS1
