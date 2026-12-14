module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18Rule
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Thm55Proof
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Lin56

/-!
# S1.6, S1.7: the first pair dichotomy at the rule (O2F-81, O2F-82)

Jet tower `docs/conjectures/o2-jet-tower.md` §§55, 57, 63, 64 ("the pair `(R_a, R_{a′})` is consistent
for generic `a`; by Theorem 55.1 (or the classification of §55) one of (U), (L) holds for generic
`a`").

* **`aeval_upPt_eD_ne_zero`** (characteristic zero): the upper exit is finite, `eD(a₁, a₂, e(a)) ≢ 0`,
  for every exit datum with `eD ≠ 0` (no normalisation needed): if `∂₀e ≢ 0` the upper point is
  generic (O2F-76); if `e = e(a₁, a₂)` with `∂₁e ≢ 0`, the point `(a₂, e)` is generic; if
  `e = −n(a₂)/d(a₂)`, then `d(e) = 0` forces `d ∣ lc(d)·nᵏ`, so `d` is a constant.
* `upA`, `lowJet`, `upJet`: the upper point and the two 2-jets of the first pair; `UpTriv R E`
  (case (U): the upper 2-jet vanishes on `{X₇ = 0}`, i.e. `ε′ = 0`, `K′ = 0`), `LowLin R E` (case (L):
  `λ_a` divides the lower 2-jet).
* `clU`, `eval_clU`: an identity at the upper point `a′`, cleared by a power of `eD(a)`.
* `closedGen_upTriv`: case (U) is a closed condition on a dense open set (the two-level rational
  point `(a₁; a₂³; e(a)³; e(a′))` is cleared as in `closedGen_jet`).
* `Thm55Excl` (named Prop, O2F-84): the dichotomy on the eight classes excluded in Theorem 55.1
  (`{3,4} ⊆ Z_lo` or `{1,6} ⊆ Z_lo`, `Z_lo ⊆ Z_up`); certified exactly over `ℚ` (no moduli), not
  yet in Lean.
* **`firstPair_UL`** (characteristic zero): with `Thm55Excl`, for every rule of the S1.6/S1.7
  setting, `UpTriv R E ∨ LowLin R E`.

Not claimed: `Thm55Excl`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower O2Thm5Segre

noncomputable section

variable {K : Type*} [Field K]

local notation "R3" => MvPolynomial (Fin 3) K
local notation "Fr" => FractionRing (MvPolynomial (Fin 3) K)

/-! ## The upper exit is finite -/

section UpFinite

variable [CharZero K] {R : MvPolynomial (Fin 8) K}

private theorem s16_map_aeval (w : Fin 3 → Polynomial K) (F : R3) :
    Polynomial.map (C : K →+* R3) (aeval w F) =
      aeval (fun i ↦ Polynomial.map (C : K →+* R3) (w i)) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f j hf => simp [hf]

/-- **The upper exit is finite**: `eD(a₁, a₂, e(a)) ≢ 0`. -/
theorem aeval_upPt_eD_ne_zero (E : ExitData R) (hD : E.eD ≠ 0) : aeval E.upPt E.eD ≠ 0 := by
  intro h
  have hinj := IsFractionRing.injective R3 Fr
  have hDf : algebraMap R3 Fr E.eD ≠ 0 := fun h ↦ hD (hinj (by rw [h, map_zero]))
  by_cases hW0 : pderiv 0 E.eN * E.eD - E.eN * pderiv 0 E.eD = 0
  swap
  · exact hD (E.eq_zero_of_aeval_upPt hD hW0 h)
  obtain ⟨n0, d0⟩ := pderiv_eq_zero_of_wr E.cop hW0
  have nD0 := notMem_vars_of_pderiv_eq_zero d0
  by_cases hW1 : pderiv 1 E.eN * E.eD - E.eN * pderiv 1 E.eD = 0
  swap
  · -- `e = e(a₁, a₂)` with `∂₁e ≢ 0`: the point `(a₂, e)` is generic
    set F' : MvPolynomial (Fin 2) K := aeval ![0, X 0, X 1] E.eD with hF'
    have back : aeval ![(X 1 : R3), X 2] F' = E.eD := by
      rw [hF', ← AlgHom.comp_apply, comp_aeval]
      have := hom_congr_vars
        (f₁ := (aeval fun i ↦ aeval ![(X 1 : R3), X 2]
          ((![0, X 0, X 1] : Fin 3 → MvPolynomial (Fin 2) K) i)).toRingHom)
        (f₂ := RingHom.id _) (p₁ := E.eD) (p₂ := E.eD) (RingHom.ext fun r ↦ by simp)
        (fun i hi _ ↦ by
          fin_cases i
          · exact absurd hi nD0
          · simp
          · simp) rfl
      simpa using this
    have hev : aeval ![algebraMap R3 Fr (X 2), algebraMap R3 Fr (-E.eN) / algebraMap R3 Fr E.eD]
        F' = 0 := by
      have e : aeval E.upPt (aeval ![(X 1 : R3), X 2] F') =
          aeval (fun i ↦ aeval E.upPt ((![X 1, X 2] : Fin 2 → R3) i)) F' := by
        rw [← AlgHom.comp_apply, comp_aeval]
      rw [← h]
      conv_rhs => rw [← back]
      rw [e]
      refine congrArg (fun f ↦ aeval f F') (funext fun i ↦ ?_)
      fin_cases i
      · simp [ExitData.upPt]
      · simp [ExitData.upPt, ExitData.exit, neg_div]
    have hW' : pderiv 1 (-E.eN) * E.eD - (-E.eN) * pderiv 1 E.eD ≠ 0 := by
      intro h0; apply hW1; rw [map_neg] at h0; linear_combination -h0
    have hz := eq_zero_of_aeval_exit2 hD hW' hev
    exact hD (by rw [← back, hz, map_zero])
  -- `e = −n(a₂)/d(a₂)`
  obtain ⟨-, d1⟩ := pderiv_eq_zero_of_wr E.cop hW1
  have nD1 := notMem_vars_of_pderiv_eq_zero d1
  set w : Fin 3 → Polynomial K := ![0, 0, Polynomial.X] with hw
  set p : Polynomial K := aeval w E.eD with hp
  set v : Fin 3 → Polynomial R3 := ![Polynomial.C (X 1), Polynomial.C (X 2), Polynomial.X] with hv
  set P : Polynomial R3 := aeval v E.eD with hP
  have hPp : P = Polynomial.map (C : K →+* R3) p := by
    rw [hp, s16_map_aeval, hP]
    refine hom_congr_vars (f₁ := (aeval v).toRingHom)
      (f₂ := (aeval fun i ↦ Polynomial.map (C : K →+* R3) (w i)).toRingHom)
      (RingHom.ext fun r ↦ by simp) (fun i hi _ ↦ ?_) rfl
    fin_cases i
    · exact absurd hi nD0
    · exact absurd hi nD1
    · simp [hv, hw]
  have hp0 : p ≠ 0 := by
    intro h0
    apply hD
    have : Polynomial.aeval (X 2 : R3) p = E.eD := by
      rw [hp, ← AlgHom.comp_apply, comp_aeval]
      have := hom_congr_vars
        (f₁ := (aeval fun i ↦ Polynomial.aeval (X 2 : R3) (w i)).toRingHom)
        (f₂ := RingHom.id _) (p₁ := E.eD) (p₂ := E.eD) (RingHom.ext fun r ↦ by simp)
        (fun i hi _ ↦ by
          fin_cases i
          · exact absurd hi nD0
          · exact absurd hi nD1
          · simp [hw]) rfl
      simpa using this
    rw [← this, h0, map_zero]
  set n := P.natDegree
  have hn : n = p.natDegree := by
    show P.natDegree = _
    rw [hPp]; exact Polynomial.natDegree_map_eq_of_injective (C_injective _ _) p
  have hc := eval_mul_pow_eq_clearHom (algebraMap R3 Fr) (-E.eN) E.eD hDf (le_refl n)
  have hev : P.eval₂ (algebraMap R3 Fr) (algebraMap R3 Fr (-E.eN) / algebraMap R3 Fr E.eD) =
      aeval E.upPt E.eD := by
    rw [hP, eval₂_aeval]
    refine congrArg (fun f : Fin 3 → Fr ↦ (aeval f) E.eD) (funext fun j ↦ ?_)
    fin_cases j <;> simp [hv, ExitData.upPt, ExitData.exit, neg_div]
  rw [hev, h, zero_mul] at hc
  have hcl : clearHom (-E.eN) E.eD n P = 0 := hinj (by rw [← hc, map_zero])
  rw [clearHom, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one] at hcl
  have hdvd : E.eD ∣ P.coeff n * (-E.eN) ^ n := by
    have : P.coeff n * (-E.eN) ^ n =
        -∑ k ∈ Finset.range n, P.coeff k * (-E.eN) ^ k * E.eD ^ (n - k) := by
      linear_combination hcl
    rw [this]
    refine (Finset.dvd_sum fun k hk ↦ ?_).neg_right
    have : 1 ≤ n - k := by have := Finset.mem_range.mp hk; omega
    exact Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
  have hlc : P.coeff n = C (p.leadingCoeff) := by
    rw [hPp, Polynomial.coeff_map, hn]; rfl
  have hu : IsUnit (P.coeff n) := by
    rw [hlc]
    exact (isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp0)).map C
  have hrel : IsRelPrime E.eD ((-E.eN) ^ n) := by
    refine IsRelPrime.pow_right ?_
    have := E.cop.symm
    intro d h1 h2
    exact this h1 (by simpa using h2)
  have hDu : IsUnit E.eD :=
    isUnit_of_dvd_unit (hrel.dvd_of_dvd_mul_right (by simpa [mul_comm] using hdvd)) hu
  obtain ⟨c, -, hc'⟩ := (isUnit_iff_eq_C_of_isReduced).mp hDu
  have hc0 : c ≠ 0 := by rintro rfl; exact hD (by rw [hc', C_0])
  rw [hc', aeval_C] at h
  exact hc0 ((map_eq_zero_iff _ (algebraMap K Fr).injective).mp h)

end UpFinite


/-! ## The two jets of the first pair, and the cases (U), (L) -/

section Jets

variable {R : MvPolynomial (Fin 8) K}

/-- The upper point `a′ = (a₁, a₂, e(a))`. -/
def ExitData.upA (E : ExitData R) (a : Fin 3 → K) : Fin 3 → K := ![a 1, a 2, E.exitAt a]

/-- The lower 2-jet `R_a` (the Hessian at `(a, e(a))`). -/
def lowJet (R : MvPolynomial (Fin 8) K) (E : ExitData R) (a : Fin 3 → K) : MvPolynomial (Fin 8) K :=
  homogeneousComponent 2 (trAt (loPt (a 0) (a 1) (a 2) (E.exitAt a)) R)

/-- The upper 2-jet `R_{a′}` (the Hessian at `(a′, e(a′))`). -/
def upJet (R : MvPolynomial (Fin 8) K) (E : ExitData R) (a : Fin 3 → K) : MvPolynomial (Fin 8) K :=
  homogeneousComponent 2 (trAt (loPt (a 1) (a 2) (E.exitAt a) (E.exitAt (E.upA a))) R)

/-- **Case (U)** at the generic point: the upper rule is `X₇·λ′` (`ε′ = 0`, `K′ = 0`), i.e. the upper
2-jet vanishes on `{X₇ = 0}`. -/
def UpTriv (R : MvPolynomial (Fin 8) K) (E : ExitData R) : Prop :=
  Generic3 (fun a ↦ ∀ y : Fin 8 → K, y 7 = 0 → eval y (upJet R E a) = 0)

/-- **Case (L)** at the generic point: `λ_a` divides the lower rule, `R_a = λ_a·ℓ_a`. -/
def LowLin (R : MvPolynomial (Fin 8) K) (E : ExitData R) : Prop :=
  Generic3 (fun a ↦ ∃ ℓ : MvPolynomial (Fin 8) K, ℓ.totalDegree ≤ 1 ∧
    lowJet R E a = lamLin (E.lamAt a) * ℓ)

end Jets

/-! ## Clearing an identity at the upper point -/

section Clear

variable [CharZero K] {R : MvPolynomial (Fin 8) K}

/-- `F(a₁, a₂, e(a))·eD(a)ⁿ` as a polynomial in `a`. -/
def ExitData.clU (E : ExitData R) (F : R3) : R3 :=
  clearHom (-E.eN) E.eD
    (aeval ![Polynomial.C (X 1), Polynomial.C (X 2), Polynomial.X] F : Polynomial R3).natDegree
    (aeval ![Polynomial.C (X 1), Polynomial.C (X 2), Polynomial.X] F)

/-- The degree used in `clU`. -/
def ExitData.dU (_E : ExitData R) (F : R3) : ℕ :=
  (aeval ![Polynomial.C (X 1), Polynomial.C (X 2), Polynomial.X] F : Polynomial R3).natDegree

theorem ExitData.eval_clU (E : ExitData R) (F : R3) (a : Fin 3 → K) (h1 : eval a E.eD ≠ 0) :
    eval a (E.clU F) = eval (E.upA a) F * eval a E.eD ^ E.dU F := by
  set v : Fin 3 → Polynomial R3 := ![Polynomial.C (X 1), Polynomial.C (X 2), Polynomial.X] with hv
  set P : Polynomial R3 := aeval v F with hP
  have hc' := eval_mul_pow_eq_clearHom (eval a : R3 →+* K) (-E.eN) E.eD h1 (le_refl P.natDegree)
  have hev' : P.eval₂ (eval a : R3 →+* K) ((eval a : R3 →+* K) (-E.eN) / (eval a : R3 →+* K) E.eD) =
      eval (E.upA a) F := by
    rw [hP, eval₂_aeval_eval]
    refine congrArg (fun f : Fin 3 → K ↦ (eval f) F) (funext fun j ↦ ?_)
    fin_cases j
    · simp [hv, ExitData.upA]
    · simp [hv, ExitData.upA]
    · simp [hv, ExitData.upA, ExitData.exitAt, neg_div]
  rw [hev'] at hc'
  rw [ExitData.clU, ExitData.dU, ← hc']

theorem ExitData.clU_ne (E : ExitData R) (hD : E.eD ≠ 0) {F : R3} (hF : aeval E.upPt F ≠ 0) :
    E.clU F ≠ 0 := by
  set v : Fin 3 → Polynomial R3 := ![Polynomial.C (X 1), Polynomial.C (X 2), Polynomial.X] with hv
  set P : Polynomial R3 := aeval v F with hP
  have hinj := IsFractionRing.injective R3 Fr
  have hD' : algebraMap R3 Fr E.eD ≠ 0 := fun h ↦ hD (hinj (by rw [h, map_zero]))
  have hc := eval_mul_pow_eq_clearHom (algebraMap R3 Fr) (-E.eN) E.eD hD' (le_refl P.natDegree)
  have hev : P.eval₂ (algebraMap R3 Fr) (algebraMap R3 Fr (-E.eN) / algebraMap R3 Fr E.eD) =
      aeval E.upPt F := by
    rw [hP, eval₂_aeval]
    refine congrArg (fun f : Fin 3 → Fr ↦ (aeval f) F) (funext fun j ↦ ?_)
    fin_cases j <;> simp [hv, ExitData.upPt, ExitData.exit, neg_div]
  intro h0
  have h0' : clearHom (-E.eN) E.eD P.natDegree P = 0 := h0
  rw [h0', map_zero, hev] at hc
  exact (mul_ne_zero hF (pow_ne_zero _ hD')) hc

end Clear

/-! ## Jets at a rational point are closed conditions -/

section Closed

/-- The cleared line polynomial of `R` at the point `N/D` in direction `y`. -/
def hyND (R : MvPolynomial (Fin 8) K) (N D : Fin 8 → R3) (y : Fin 8 → K) : Polynomial R3 :=
  ∑ T : Finset (Fin 8), Polynomial.C (C (R.coeff (Multiaffine.squarefreeExponent T))) *
    (∏ v ∈ T, (Polynomial.C (N v) + Polynomial.X * Polynomial.C (D v * C (y v)))) *
    ∏ v ∈ Tᶜ, Polynomial.C (D v)

theorem hyND_map (R : MvPolynomial (Fin 8) K) (N D : Fin 8 → R3) (a : Fin 3 → K) (y : Fin 8 → K)
    (hd : ∀ v, eval a (D v) ≠ 0) :
    (hyND R N D y).map (eval a : R3 →+* K) =
      Polynomial.C (∏ v, eval a (D v)) *
        O2Thm5Segre.linePoly (trAt (fun v ↦ eval a (N v) / eval a (D v)) R) 0 y := by
  have hl : O2Thm5Segre.linePoly (trAt (fun v ↦ eval a (N v) / eval a (D v)) R) 0 y =
      aeval (fun v ↦ Polynomial.C (y v) * Polynomial.X)
        (trAt (fun v ↦ eval a (N v) / eval a (D v)) R) := by
    simp [O2Thm5Segre.linePoly]
  rw [hl, trAt, cubePull, hyND]
  simp only [map_sum, Polynomial.map_sum, map_mul, map_prod, Polynomial.map_mul, Polynomial.map_prod,
    Polynomial.map_add, Polynomial.map_C, Polynomial.map_X, map_add, aeval_X, aeval_C,
    Polynomial.coe_mapRingHom, one_mul, map_one, C_1, zero_mul, zero_add, Finset.prod_const_one,
    mul_one, map_zero, C_0]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have h1 : ∏ v ∈ T, (Polynomial.C (eval a (N v)) +
      Polynomial.X * (Polynomial.C (eval a (D v)) * Polynomial.C (y v))) =
      (∏ v ∈ T, Polynomial.C (eval a (D v))) *
        ∏ v ∈ T, (Polynomial.C (y v) * Polynomial.X +
          Polynomial.C (eval a (N v) / eval a (D v))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    have := hd v
    have e : Polynomial.C (eval a (N v)) = Polynomial.C (eval a (D v)) *
        Polynomial.C (eval a (N v) / eval a (D v)) := by
      rw [← Polynomial.C_mul, mul_div_cancel₀ _ this]
    rw [e]; ring
  rw [← Finset.prod_mul_prod_compl T (fun x ↦ Polynomial.C (eval a (D x)))]
  simp only [eval_C, Polynomial.algebraMap_eq]
  rw [h1]
  ring

theorem eval_hyND_coeff (R : MvPolynomial (Fin 8) K) (N D : Fin 8 → R3) (a : Fin 3 → K)
    (y : Fin 8 → K) (k : ℕ) (hd : ∀ v, eval a (D v) ≠ 0) :
    eval a ((hyND R N D y).coeff k) = (∏ v, eval a (D v)) *
      eval y (homogeneousComponent k (trAt (fun v ↦ eval a (N v) / eval a (D v)) R)) := by
  rw [← Polynomial.coeff_map (eval a : R3 →+* K), hyND_map R N D a y hd, Polynomial.coeff_C_mul,
    s18_coeff_linePoly_zero]

/-- **Jets at a rational point**: if on `{g₀ ≠ 0}` the point is `N/D` with nonzero denominators,
"`jetₖ` vanishes on `Y`" is a closed condition on a dense open set. -/
theorem closedGen_jetND (R : MvPolynomial (Fin 8) K) (N D : Fin 8 → R3) (pt : (Fin 3 → K) → Fin 8 → K)
    {g₀ : R3} (hg₀ : g₀ ≠ 0)
    (hpt : ∀ a, eval a g₀ ≠ 0 → (∀ v, eval a (D v) ≠ 0) ∧ pt a = fun v ↦ eval a (N v) / eval a (D v))
    (k : ℕ) (Y : Set (Fin 8 → K)) :
    ClosedGen (fun a : Fin 3 → K ↦ ∀ y ∈ Y, eval y (homogeneousComponent k (trAt (pt a) R)) = 0) := by
  refine ⟨g₀, hg₀, {f | ∃ y ∈ Y, f = (hyND R N D y).coeff k}, fun a ha ↦ ?_⟩
  obtain ⟨hd, hp⟩ := hpt a ha
  have hP : (∏ v, eval a (D v)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ ↦ hd v
  simp only [hp]
  constructor
  · intro hA f hf
    obtain ⟨y, hy, hfy⟩ := hf
    rw [hfy, eval_hyND_coeff R N D a y k hd, hA y hy, mul_zero]
  · intro h y hy
    have := h _ ⟨y, hy, rfl⟩
    rw [eval_hyND_coeff R N D a y k hd] at this
    exact (mul_eq_zero.mp this).resolve_left hP

variable [CharZero K] {R : MvPolynomial (Fin 8) K}

/-- **Case (U) is closed** on a dense open set. -/
theorem closedGen_upTriv (E : ExitData R) (hD : E.eD ≠ 0) :
    ClosedGen (fun a : Fin 3 → K ↦ ∀ y : Fin 8 → K, y 7 = 0 → eval y (upJet R E a) = 0) := by
  have hup := aeval_upPt_eD_ne_zero E hD
  set N : Fin 8 → R3 := ![X 1, X 2, X 2, X 2, -E.eN, -E.eN, -E.eN,
    -(E.clU E.eN * E.eD ^ E.dU E.eD)] with hN
  set D : Fin 8 → R3 := ![1, 1, 1, 1, E.eD, E.eD, E.eD, E.clU E.eD * E.eD ^ E.dU E.eN] with hDd
  have h := closedGen_jetND R N D (fun a ↦ loPt (a 1) (a 2) (E.exitAt a) (E.exitAt (E.upA a)))
    (g₀ := E.eD * E.clU E.eD) (mul_ne_zero hD (E.clU_ne hD hup)) (fun a ha ↦ ?_) 2 {y | y 7 = 0}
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

end Closed

/-! ## The dichotomy (U)/(L) -/

/-- **The eight classes excluded in Theorem 55.1** (O2F-84; [C-exact] over `ℚ` with one
representative per class, "no moduli" via `pairCons_levelScale`): `(λ₄, λ₅) ≠ 0`, `λ′ ≠ 0`,
`Z_lo ⊆ Z_up`, and the lower pattern contains `{3,4}` or `{1,6}` ⇒ (U) or (L). -/
def Thm55Excl : Prop := ∀ (l l' : Fin 4 → K) (e e' : Fin 3 → K) (κ κ' : Fin 2 → Fin 2 → K),
  (l 2 ≠ 0 ∨ l 3 ≠ 0) → l' ≠ 0 → (∀ k, lam6 l k = 0 → lam6 l' k = 0) →
  (lam6 l 2 = 0 ∧ lam6 l 3 = 0) ∨ (lam6 l 0 = 0 ∧ lam6 l 5 = 0) →
  PairCons (bRule l e κ) (bRule l' e' κ') →
  (e' = 0 ∧ κ' = 0) ∨ ∃ ℓ : MvPolynomial (Fin 8) K, ℓ.totalDegree ≤ 1 ∧ bRule l e κ = lamLin l * ℓ

/-- Theorem 55.1 and the excluded classes together. -/
theorem thm55_all (h55 : Thm55Excl (K := K)) {l l' : Fin 4 → K} {e e' : Fin 3 → K}
    {κ κ' : Fin 2 → Fin 2 → K} (hl : l 2 ≠ 0 ∨ l 3 ≠ 0) (hl' : l' ≠ 0)
    (hsub : ∀ k, lam6 l k = 0 → lam6 l' k = 0) (h : PairCons (bRule l e κ) (bRule l' e' κ')) :
    (e' = 0 ∧ κ' = 0) ∨ ∃ ℓ : MvPolynomial (Fin 8) K, ℓ.totalDegree ≤ 1 ∧
      bRule l e κ = lamLin l * ℓ := by
  by_cases hx : (lam6 l 2 = 0 ∧ lam6 l 3 = 0) ∨ (lam6 l 0 = 0 ∧ lam6 l 5 = 0)
  · exact h55 l l' e e' κ κ' hl hl' hsub hx h
  · push_neg at hx
    exact thm55_1 l l' e e' κ κ' hl hl' (fun h ↦ hx.1 h.1 h.2) (fun h ↦ hx.2 h.1 h.2) h

section FirstPair

variable [CharZero K] {R : MvPolynomial (Fin 8) K}

/-- The six coefficients of `lamAt` are the `λ_v(a)`, `v = 1, …, 6`. -/
theorem lam6_lamAt (E : ExitData R) (hα : TypeAlpha R) (a : Fin 3 → K) (ha : eval a E.eD ≠ 0)
    (k : Fin 6) : lam6 (E.lamAt a) k = E.lamPt a ((![1, 2, 3, 4, 5, 6] : Fin 6 → Fin 8) k) := by
  have h3 := lam_three E hα a ha
  have h6 := lam_six E hα a ha
  fin_cases k <;> simp [lam6, ExitData.lamAt, ExitData.lamPt, h3, h6] <;> ring

theorem lam45_of_notSubC (E : ExitData R) (hC : ¬ SubC R) : E.lam 4 ≠ 0 ∨ E.lam 5 ≠ 0 := by
  by_contra h
  push_neg at h
  exact hC ⟨by rw [E.grad 4, h.1]; simp, by rw [E.grad 5, h.2]; simp⟩

/-- **The first pair dichotomy at the rule** (Theorems 55.1, 57.1, 64.5, first step): for a rule of
type (α) outside sub-case (C) with `λ ≢ 0` on the upper points, case (U) or case (L) holds at the
generic point. -/
theorem firstPair_UL (h55 : Thm55Excl (K := K)) (hR : PolyMA R) (hG : GenericAgree (evalP R))
    (hα : TypeAlpha R) (hC : ¬ SubC R) (E : ExitData R) (hD : E.eD ≠ 0)
    (hU : ¬ ∀ v ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)), E.ZUp v) : UpTriv R E ∨ LowLin R E := by
  classical
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  set S : Finset (Fin 8) := {1, 2, 3, 4, 5, 6}
  have hup := aeval_upPt_eD_ne_zero E hD
  set G : R3 := E.eD * ∏ v ∈ S.filter (fun v ↦ E.lam v ≠ 0), E.lam v with hGd
  have hG0 : G ≠ 0 :=
    mul_ne_zero hD (Finset.prod_ne_zero_iff.mpr fun v hv ↦ (Finset.mem_filter.mp hv).2)
  set F : R3 := E.eD * ∏ v ∈ S.filter (fun v ↦ aeval E.upPt (E.lam v) ≠ 0), E.lam v with hFd
  have hF0 : aeval E.upPt F ≠ 0 := by
    rw [hFd, map_mul, map_prod]
    exact mul_ne_zero hup (Finset.prod_ne_zero_iff.mpr fun v hv ↦ (Finset.mem_filter.mp hv).2)
  obtain ⟨g, hg, hgen⟩ := exists_generic_exit E hD F hF0
  have hAB : Generic3 (fun a : Fin 3 → K ↦
      (∀ y : Fin 8 → K, y 7 = 0 → eval y (upJet R E a) = 0) ∨
      ∃ ℓ : MvPolynomial (Fin 8) K, ℓ.totalDegree ≤ 1 ∧ lowJet R E a = lamLin (E.lamAt a) * ℓ) := by
    refine ⟨g * G, mul_ne_zero hg hG0, fun a ha ↦ ?_⟩
    rw [map_mul] at ha
    obtain ⟨h1, hFa⟩ := hgen a (left_ne_zero_of_mul ha)
    have hGa := right_ne_zero_of_mul ha
    rw [hGd, map_mul, map_prod] at hGa
    rw [hFd, map_mul, map_prod] at hFa
    have h2 : eval (E.upA a) E.eD ≠ 0 := left_ne_zero_of_mul hFa
    have hlo : ∀ v ∈ S, E.lam v ≠ 0 → eval a (E.lam v) ≠ 0 := fun v hv hv0 ↦
      Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hGa) v (Finset.mem_filter.mpr ⟨hv, hv0⟩)
    have hupv : ∀ v ∈ S, aeval E.upPt (E.lam v) ≠ 0 → eval (E.upA a) (E.lam v) ≠ 0 :=
      fun v hv hv0 ↦ Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hFa) v
        (Finset.mem_filter.mpr ⟨hv, hv0⟩)
    -- the two jets in normal form, and the pair
    obtain ⟨κ, hκ⟩ := (hess_eq_bRule hR hα E a h1).2
    obtain ⟨κ', hκ'⟩ := (hess_eq_bRule hR hα E (E.upA a) h2).2
    have hpair := firstPair_cons_at hR hG hα E a h1 h2
    have hlow : lowJet R E a = bRule (E.lamAt a) (E.exitGrad a) κ := hκ
    have hupp : upJet R E a = bRule (E.lamAt (E.upA a)) (E.exitGrad (E.upA a)) κ' := by
      have e : loPt (E.upA a 0) (E.upA a 1) (E.upA a 2) (E.exitAt (E.upA a)) =
          loPt (a 1) (a 2) (E.exitAt a) (E.exitAt (E.upA a)) := by simp [ExitData.upA]
      rw [upJet, ← e]; exact hκ'
    have hpair' : PairCons (bRule (E.lamAt a) (E.exitGrad a) κ)
        (bRule (E.lamAt (E.upA a)) (E.exitGrad (E.upA a)) κ') := by
      rw [← hlow, ← hupp]; exact hpair
    -- the hypotheses of Theorem 55.1
    have hidx : ∀ k : Fin 6, (![1, 2, 3, 4, 5, 6] : Fin 6 → Fin 8) k ∈ S := by decide
    have hl : E.lamAt a 2 ≠ 0 ∨ E.lamAt a 3 ≠ 0 := by
      rcases lam45_of_notSubC E hC with h4 | h5
      · left; exact mul_ne_zero h1 (hlo 4 (by decide) h4)
      · right; exact mul_ne_zero h1 (hlo 5 (by decide) h5)
    have hl' : E.lamAt (E.upA a) ≠ 0 := by
      push_neg at hU
      obtain ⟨v, hv, hv0⟩ := hU
      intro h0
      have hk : ∃ k : Fin 6, (![1, 2, 3, 4, 5, 6] : Fin 6 → Fin 8) k = v := by
        simp [S] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]
      obtain ⟨k, rfl⟩ := hk
      have := lam6_lamAt E hα (E.upA a) h2 k
      rw [h0] at this
      have hz : lam6 (0 : Fin 4 → K) k = 0 := by fin_cases k <;> simp [lam6]
      rw [hz] at this
      exact mul_ne_zero h2 (hupv _ hv hv0) this.symm
    have hsub : ∀ k, lam6 (E.lamAt a) k = 0 → lam6 (E.lamAt (E.upA a)) k = 0 := by
      intro k hk
      rw [lam6_lamAt E hα a h1] at hk
      rw [lam6_lamAt E hα (E.upA a) h2]
      have hz : E.lam ((![1, 2, 3, 4, 5, 6] : Fin 6 → Fin 8) k) = 0 := by
        by_contra hne
        exact mul_ne_zero h1 (hlo _ (hidx k) hne) hk
      simp [ExitData.lamPt, hz]
    rcases thm55_all h55 hl hl' hsub hpair' with ⟨he, hk⟩ | ⟨ℓ, hℓ, hL⟩
    · left
      intro y hy
      rw [hupp, he, hk]
      simp [bRule, hy]
    · exact Or.inr ⟨ℓ, hℓ, by rw [hlow, hL]⟩
  exact generic3_or_left (closedGen_upTriv E hD) hAB

end FirstPair

end

end IntegrableSystems.CubeType.O2ConjS1
