module

public import IntegrableSystems.Classification.CubeTypeO2PairTable
public import IntegrableSystems.Classification.CubeTypeO2Thm12Pair

/-!
# The level-datum pair tower vanishes (O2F-09)

Plan `docs/formalization/o2-formalization-plan.md` (I3); notes `docs/conjectures/o2-thm12-lean.md`;
jet tower `docs/conjectures/o2-jet-tower.md` §8.2 (Proposition 8.1), §13.1.

* `trAt x₀ R = R(X + x₀)`, `eval_trAt`, `polyMA_trAt`.
* **`eval_crossPolyV2`**: the evaluation of the pair cross polynomial of two vertex tables is the
  pair cross value `crossG2` of the two homogenizations (pair version of
  `eval_crossPoly_eq_crossG`).
* `PairTower Plo Pup`: the dilation tower of the pair at the root `0` vanishes,
  `crossPolyV2 (vTab Plo 0) (vTab Pup 0) 0 j = 0` over `K[ε]` (all orders at once).
* **`pairTower_of_frame`**: for a GA multi-affine `R` and any level translation `β`
  (`x_I = β_{|I|} + ε ξ_I`) whose lower and upper translates vanish at `0`, the pair
  `(R(X + β_lo), R(X + β_up))` has a vanishing tower.
* **`pairTower_level`**: at a level datum `a₀, a₁, a₂` with nonzero lower and upper slopes, `a₃`, `a₄`
  the solved values, the translates by `loPt a₀ a₁ a₂ a₃` and `loPt a₁ a₂ a₃ a₄` form a pair with a
  vanishing tower (Proposition 8.1 with the two-rule tower of §13.1). No further regularity is
  needed (the slopes only make `a₃`, `a₄` roots).

Not claimed: Theorem 8.2, 9, 10, 12.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2PairTower

open Function Finset MvPolynomial
open SymmetricOctic (lowerVecVal)
open O2MainConditional O2Thm5Segre O2PairTable O2Thm12Pair

noncomputable section

variable {K : Type*} [Field K]

/-- `R(X + x₀)`. -/
def trAt (x₀ : Fin 8 → K) (R : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  cubePull R (fun v ↦ (1, x₀ v, 0, 1))

theorem polyMA_trAt (x₀ : Fin 8 → K) (R : MvPolynomial (Fin 8) K) : PolyMA (trAt x₀ R) :=
  polyMA_cubePull _ _

theorem eval_trAt {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (x₀ x : Fin 8 → K) :
    eval x (trAt x₀ R) = eval (fun v ↦ x v + x₀ v) R := by
  conv_rhs => rw [← cubePull_id hR]
  rw [trAt, eval_cubePull, eval_cubePull]
  simp

theorem eval_zero_trAt {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (x₀ : Fin 8 → K) :
    eval (fun _ ↦ (0 : K)) (trAt x₀ R) = eval x₀ R := by
  rw [eval_trAt hR]; simp

/-! ## Evaluation of the pair cross polynomial -/

/-- **Evaluation bridge for pairs**. -/
theorem eval_crossPolyV2 (Qlo Qup : (Fin 8 → K) → K) (z : Fin 11 → K) (i j : Fin 4) :
    eval z (crossPolyV2 (fun S ↦ Qlo (boolVec S)) (fun S ↦ Qup (boolVec S)) i j) =
      crossG2 (homog (A := K) Qlo) (homog (A := K) Qup) z 1 i j := by
  have hB : ∀ ℓ, eval z (lowerB Qlo ℓ) = lowerBG (homog (A := K) Qlo) z 1 ℓ := fun ℓ ↦ by
    rw [lowerB, eval_homog, lowerBG]
    congr 1 <;> fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVec, lowerVecVal]
  have hA : ∀ ℓ, eval z (lowerA Qlo ℓ) = lowerAG (homog (A := K) Qlo) z 1 ℓ := fun ℓ ↦ by
    rw [lowerA, map_sub, eval_homog, hB, lowerBG, lowerAG]
    have h := homog_update_seven Qlo (lowerVecVal z 1 ℓ) (lowerVecVal (1 : Fin 11 → K) 1 ℓ) 1 0
    simp only [lowerVecVal_update2] at h
    rw [h, show (fun j ↦ eval z (lowerVec (1 : MvPolynomial (Fin 11) K) ℓ j)) =
        lowerVecVal z 1 ℓ by fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVec, lowerVecVal],
      show (fun j ↦ eval z ((1 : Fin 8 → MvPolynomial (Fin 11) K) j)) =
        lowerVecVal (1 : Fin 11 → K) 1 ℓ by
          fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal]]
    ring
  have hU : ∀ (x y : MvPolynomial (Fin 11) K) (i : Fin 4),
      eval z (homog Qup (upperN Qlo x i) (upperD Qlo y i)) =
        homog (A := K) Qup (upperNG (homog (A := K) Qlo) z 1 (eval z x) i)
          (upperDG (homog (A := K) Qlo) z 1 (eval z y) i) := by
    intro x y i
    rw [eval_homog]
    congr 1 <;> fin_cases i <;> ext j <;> fin_cases j <;>
      simp [upperN, upperD, upperNG, upperDG, hB, hA]
  show eval z (homog Qup (upperN Qlo 0 i) (upperD Qlo 1 i) *
      homog Qup (upperN Qlo 1 j) (upperD Qlo 0 j) -
      homog Qup (upperN Qlo 0 j) (upperD Qlo 1 j) * homog Qup (upperN Qlo 1 i) (upperD Qlo 0 i)) = _
  simp only [crossG2, upperBG2, upperAG2, map_sub, map_mul, hU, map_zero, map_one]

/-! ## The pair tower -/

/-- **The dilation tower of a pair at the root `0` vanishes** (consistency of the pair at all
orders). -/
def PairTower (Plo Pup : MvPolynomial (Fin 8) K) : Prop :=
  ∀ j : Fin 4, crossPolyV2 (vTab Plo 0) (vTab Pup 0) 0 j = 0

theorem trAt_eq_frame (lv : Fin 8 → Fin 5) (β : Fin 5 → K) (R : MvPolynomial (Fin 8) K) :
    trAt (fun v ↦ β (lv v)) R = cubePull R (frame lv (fun _ ↦ 1) β) := rfl

/-- **Every scaled level frame of a GA rule gives a pair with a vanishing tower**: `R` GA
multi-affine, `x_I = β_{|I|} + α_{|I|} ξ_I` with `R(β_lo) = R(β_up) = 0`, and any two scalars. -/
theorem pairTower_frame [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hG : GenericAgree (evalP R)) (α β : Fin 5 → K) (c c' : K)
    (hlo : eval (fun v ↦ β (lvLo v)) R = 0) (hup : eval (fun v ↦ β (lvUp v)) R = 0) :
    PairTower (C c * cubePull R (frame lvLo α β)) (C c' * cubePull R (frame lvUp α β)) := by
  intro j
  refine eq_zero_of_forall_ne_map_eval fun ε hε ↦ ?_
  rw [map_crossPolyV2]
  have htab : ∀ (lv : Fin 8 → Fin 5) (u : K), eval (fun v ↦ β (lv v)) R = 0 →
      (Polynomial.evalRingHom ε) ∘ vTab (C u * cubePull R (frame lv α β)) 0 =
        fun S ↦ (fun x ↦ (ε⁻¹ * u) *
          evalP (cubePull R (frame lv (fun k ↦ ε * α k) β)) x) (boolVec S) := by
    intro lv u h0
    funext S
    have h0' : eval (fun _ ↦ (0 : K)) (C u * cubePull R (frame lv α β)) = 0 := by
      rw [map_mul, eval_cubePull_frame hR]; simp [h0]
    simp only [comp_apply, Polynomial.coe_evalRingHom, eval_vTab h0' S hε, evalP, map_mul,
      eval_C, eval_cubePull_frame hR]
    rw [mul_assoc]
    congr 3
    exact congrArg _ (funext fun v ↦ by ring)
  rw [htab lvLo c hlo, htab lvUp c' hup]
  refine MvPolynomial.funext fun z ↦ ?_
  rw [map_zero]
  refine (eval_crossPolyV2
    (fun x ↦ (ε⁻¹ * c) * evalP (cubePull R (frame lvLo (fun k ↦ ε * α k) β)) x)
    (fun x ↦ (ε⁻¹ * c') * evalP (cubePull R (frame lvUp (fun k ↦ ε * α k) β)) x) z 0 j).trans ?_
  have hsm : ∀ (lv : Fin 8 → Fin 5) (u : K),
      homog (A := K) (fun x ↦ u * evalP (cubePull R (frame lv (fun k ↦ ε * α k) β)) x) =
        fun n d ↦ u * homog (A := K) (evalP (cubePull R (frame lv (fun k ↦ ε * α k) β))) n d := by
    intro lv u; funext n d; exact homog_smul _ _ n d
  rw [hsm, hsm, crossG2_coeff_smul _ _ (pairHomog_homog _)]
  have h := crossG2_frame_eq_zero hR hG (fun k ↦ ε * α k) β z j
  simp only [pLo, pUp] at h
  rw [h, mul_zero]

/-- **The pair of a level translation has a vanishing tower.** -/
theorem pairTower_of_frame [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hG : GenericAgree (evalP R)) (β : Fin 5 → K)
    (hlo : eval (fun v ↦ β (lvLo v)) R = 0) (hup : eval (fun v ↦ β (lvUp v)) R = 0) :
    PairTower (trAt (fun v ↦ β (lvLo v)) R) (trAt (fun v ↦ β (lvUp v)) R) := by
  have h := pairTower_frame hR hG (fun _ ↦ 1) β 1 1 hlo hup
  simp only [C_1, one_mul] at h
  exact h

theorem loPt_eq (a₀ a₁ a₂ a₃ a₄ : K) :
    loPt a₀ a₁ a₂ a₃ = fun v ↦ (![a₀, a₁, a₂, a₃, a₄] : Fin 5 → K) (lvLo v) := by
  funext v; fin_cases v <;> rfl

theorem loPt_eq_up (a₀ a₁ a₂ a₃ a₄ : K) :
    loPt a₁ a₂ a₃ a₄ = fun v ↦ (![a₀, a₁, a₂, a₃, a₄] : Fin 5 → K) (lvUp v) := by
  funext v; fin_cases v <;> rfl

theorem eval_loPt_solve {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) {a₀ a₁ a₂ : K}
    (hs : slope (evalP R) (loPt a₀ a₁ a₂ 0) ≠ 0) :
    eval (loPt a₀ a₁ a₂ (solve (evalP R) (loPt a₀ a₁ a₂ 0))) R = 0 := by
  have h := (solve_spec (multiAffine_evalP hR) (loPt a₀ a₁ a₂ 0) hs _).mpr rfl
  have e : update (loPt a₀ a₁ a₂ 0) 7 (solve (evalP R) (loPt a₀ a₁ a₂ 0)) =
      loPt a₀ a₁ a₂ (solve (evalP R) (loPt a₀ a₁ a₂ 0)) := by
    funext v; fin_cases v <;> simp [loPt]
  rw [e] at h
  exact h

/-- **The level-datum pair tower vanishes** (Proposition 8.1 and §13.1 of the jet tower). -/
theorem pairTower_level [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hG : GenericAgree (evalP R)) {a₀ a₁ a₂ a₃ a₄ : K}
    (hlo : slope (evalP R) (loPt a₀ a₁ a₂ 0) ≠ 0) (h₃ : a₃ = solve (evalP R) (loPt a₀ a₁ a₂ 0))
    (hup : slope (evalP R) (loPt a₁ a₂ a₃ 0) ≠ 0) (h₄ : a₄ = solve (evalP R) (loPt a₁ a₂ a₃ 0)) :
    PairTower (trAt (loPt a₀ a₁ a₂ a₃) R) (trAt (loPt a₁ a₂ a₃ a₄) R) := by
  have e0 := eval_loPt_solve hR hlo
  have e1 := eval_loPt_solve hR hup
  rw [← h₃] at e0
  rw [← h₄] at e1
  have e0' : eval (fun v ↦ (![a₀, a₁, a₂, a₃, a₄] : Fin 5 → K) (lvLo v)) R = 0 := by
    rw [← loPt_eq]; exact e0
  have e1' : eval (fun v ↦ (![a₀, a₁, a₂, a₃, a₄] : Fin 5 → K) (lvUp v)) R = 0 := by
    rw [← loPt_eq_up]; exact e1
  have h := pairTower_of_frame hR hG _ e0' e1'
  rwa [← loPt_eq, ← loPt_eq_up] at h

end

end IntegrableSystems.CubeType.O2PairTower
