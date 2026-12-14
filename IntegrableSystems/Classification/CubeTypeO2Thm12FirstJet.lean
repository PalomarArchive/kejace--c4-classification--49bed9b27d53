module

public import IntegrableSystems.Classification.CubeTypeO2PairTower

/-!
# Theorem 12: first jets of consistent pairs (Theorem 8.2, T12.1)

Plan `docs/formalization/o2-formalization-plan.md` (T12.1); notes `docs/conjectures/o2-thm12-lean.md`;
jet tower `docs/conjectures/o2-jet-tower.md` §8.2 (Theorem 8.2).

* `linF g`: the pair homogenization `∑_v g_v n_v ∏_{w ≠ v} d_w` of the linear form `∑ g_v x_v`
  (`homog_linear`).
* `crossG2_linF_one`, `_two`, `_three`: the pair cross value of two linear rules at the data `z`
  in closed form, `h₇ g₇⁵ · (a linear form in z)`.
* `PairJetOne g h`: the nine bilinear equations of Theorem 8.2 between the lower gradient `g` and
  the upper gradient `h` (homogeneous form; with `g₇ = h₇ = 1` they are (84.1) of the notes):
  `g₇h₀ = g₁h₆ = g₂h₅ = g₃h₄`, `g₇h₁ = g₄h₅ = g₅h₄`, `g₇h₂ = g₄h₆ = g₆h₄`, `g₇h₃ = g₅h₆ = g₆h₅`.
* **`pairJetOne_of_crossG2`**: a consistent linear pair with `g₇ h₇ ≠ 0` satisfies `PairJetOne`.
* **`pairJetOne_of_pairTower`** (T12.1): a pair with a vanishing tower and `g₇ h₇ ≠ 0` at `0`
  (`g = grad Plo 0`, `h = grad Pup 0`) satisfies `PairJetOne`. The order-`0` coefficient of the
  tower is the linear pair (`eval_zero_vTab`); no root hypothesis is needed for this step.

Not claimed: the normal form, Theorems 9, 10, 12.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm12FirstJet

open Function Finset MvPolynomial
open SymmetricOctic (lowerVecVal)
open O2MainConditional O2Thm5Segre O2PairTable O2Thm12Pair O2PairTower

noncomputable section

/-- The pair homogenization of the linear form `∑ g_v x_v`. -/
def linF {A : Type*} [CommRing A] (g : Fin 8 → A) (n d : Fin 8 → A) : A :=
  ∑ v, g v * ∏ i, if i = v then n i else d i

variable {K : Type*} [Field K]

theorem homog_linear (g : Fin 8 → K) :
    homog (A := K) (fun f ↦ ∑ v, f v * g v) = linF g := by
  have hL : (fun f : Fin 8 → K ↦ ∑ v, f v * g v) =
      CubicFamilies.sparseEquation (List.ofFn fun v ↦ (({v} : Finset (Fin 8)), g v)) := by
    funext f
    simp [CubicFamilies.sparseEquation, Fin.sum_univ_eight, mul_comm]; ring
  rw [hL, CubicFamilies.homog_sparseEquation]
  funext n d
  simp [CubicFamilies.sparseForm, linF, Fin.sum_univ_eight]; ring

theorem crossG2_linF_one (g h : Fin 8 → K) (z : Fin 11 → K) :
    crossG2 (linF g) (linF h) z 1 0 1 = h 7 * g 7 ^ 5 * (-g 1*h 6*z 1 + g 1*h 6*z 2 - g 4*h 6*z 6 +
      g 4*h 6*z 8 - g 5*h 6*z 7 + g 5*h 6*z 9 + g 7*h 0*z 1 - g 7*h 0*z 2 + g 7*h 2*z 6 -
      g 7*h 2*z 8 + g 7*h 3*z 7 - g 7*h 3*z 9) := by
  simp [crossG2, upperBG2, upperAG2, upperNG, upperDG, lowerBG, lowerAG, lowerVecVal, linF,
    Fin.sum_univ_eight, Fin.prod_univ_eight]
  ring

theorem crossG2_linF_two (g h : Fin 8 → K) (z : Fin 11 → K) :
    crossG2 (linF g) (linF h) z 1 0 2 = h 7 * g 7 ^ 5 * (-g 1*h 6*z 1 + g 1*h 6*z 2 - g 2*h 5*z 2 +
      g 2*h 5*z 3 - g 4*h 5*z 5 + g 4*h 5*z 6 - g 4*h 6*z 6 + g 4*h 6*z 8 - g 5*h 6*z 7 +
      g 5*h 6*z 9 + g 6*h 5*z 10 - g 6*h 5*z 9 + g 7*h 0*z 1 - g 7*h 0*z 3 + g 7*h 1*z 5 -
      g 7*h 1*z 6 + g 7*h 2*z 6 - g 7*h 2*z 8 - g 7*h 3*z 10 + g 7*h 3*z 7) := by
  simp [crossG2, upperBG2, upperAG2, upperNG, upperDG, lowerBG, lowerAG, lowerVecVal, linF,
    Fin.sum_univ_eight, Fin.prod_univ_eight]
  ring

theorem crossG2_linF_three (g h : Fin 8 → K) (z : Fin 11 → K) :
    crossG2 (linF g) (linF h) z 1 0 3 = h 7 * g 7 ^ 5 * (-g 1*h 6*z 1 + g 1*h 6*z 2 - g 2*h 5*z 2 +
      g 2*h 5*z 3 - g 3*h 4*z 3 + g 3*h 4*z 4 - g 4*h 5*z 5 + g 4*h 5*z 6 - g 4*h 6*z 6 +
      g 4*h 6*z 8 - g 5*h 4*z 6 + g 5*h 4*z 7 - g 5*h 6*z 7 + g 5*h 6*z 9 - g 6*h 4*z 8 +
      g 6*h 4*z 9 + g 6*h 5*z 10 - g 6*h 5*z 9 + g 7*h 0*z 1 - g 7*h 0*z 4 + g 7*h 1*z 5 -
      g 7*h 1*z 7 + g 7*h 2*z 6 - g 7*h 2*z 9 - g 7*h 3*z 10 + g 7*h 3*z 7) := by
  simp [crossG2, upperBG2, upperAG2, upperNG, upperDG, lowerBG, lowerAG, lowerVecVal, linF,
    Fin.sum_univ_eight, Fin.prod_univ_eight]
  ring

/-- **The first-jet equations of a consistent pair** (Theorem 8.2, homogeneous form). -/
def PairJetOne (g h : Fin 8 → K) : Prop :=
  g 7 * h 0 = g 1 * h 6 ∧ g 1 * h 6 = g 2 * h 5 ∧ g 2 * h 5 = g 3 * h 4 ∧
    g 7 * h 1 = g 4 * h 5 ∧ g 4 * h 5 = g 5 * h 4 ∧
    g 7 * h 2 = g 4 * h 6 ∧ g 4 * h 6 = g 6 * h 4 ∧
    g 7 * h 3 = g 5 * h 6 ∧ g 5 * h 6 = g 6 * h 5

theorem coef_eq_zero {g h : Fin 8 → K} (hg : g 7 ≠ 0) (hh : h 7 ≠ 0) {E : K}
    (hE : h 7 * g 7 ^ 5 * E = 0) : E = 0 :=
  (mul_eq_zero.mp hE).resolve_left (mul_ne_zero hh (pow_ne_zero _ hg))

/-- **Theorem 8.2**: a consistent linear pair with `g₇ h₇ ≠ 0` satisfies `PairJetOne`. -/
theorem pairJetOne_of_crossG2 {g h : Fin 8 → K} (hg : g 7 ≠ 0) (hh : h 7 ≠ 0)
    (hc : ∀ (z : Fin 11 → K) (j : Fin 4), crossG2 (linF g) (linF h) z 1 0 j = 0) :
    PairJetOne g h := by
  have a1 := coef_eq_zero hg hh
    ((crossG2_linF_one g h (Pi.single 1 1)).symm.trans (hc _ 1))
  have a6 := coef_eq_zero hg hh
    ((crossG2_linF_one g h (Pi.single 6 1)).symm.trans (hc _ 1))
  have a7 := coef_eq_zero hg hh
    ((crossG2_linF_one g h (Pi.single 7 1)).symm.trans (hc _ 1))
  have b2 := coef_eq_zero hg hh
    ((crossG2_linF_two g h (Pi.single 2 1)).symm.trans (hc _ 2))
  have b5 := coef_eq_zero hg hh
    ((crossG2_linF_two g h (Pi.single 5 1)).symm.trans (hc _ 2))
  have b9 := coef_eq_zero hg hh
    ((crossG2_linF_two g h (Pi.single 9 1)).symm.trans (hc _ 2))
  have c3 := coef_eq_zero hg hh
    ((crossG2_linF_three g h (Pi.single 3 1)).symm.trans (hc _ 3))
  have c8 := coef_eq_zero hg hh
    ((crossG2_linF_three g h (Pi.single 8 1)).symm.trans (hc _ 3))
  have c7 := coef_eq_zero hg hh
    ((crossG2_linF_three g h (Pi.single 7 1)).symm.trans (hc _ 3))
  simp [Pi.single_apply] at a1 a6 a7 b2 b5 b9 c3 c8 c7
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination a1
  · linear_combination b2
  · linear_combination c3
  · linear_combination b5
  · linear_combination -c7 + a7 - b5
  · linear_combination a6
  · linear_combination c8
  · linear_combination a7
  · linear_combination b9

/-- The order-`0` coefficient of the tower is the linear pair. -/
theorem crossG2_linF_of_pairTower [Infinite K] {Plo Pup : MvPolynomial (Fin 8) K}
    (hT : PairTower Plo Pup) (z : Fin 11 → K) (j : Fin 4) :
    crossG2 (linF (grad Plo 0)) (linF (grad Pup 0)) z 1 0 j = 0 := by
  have h := congrArg (map (Polynomial.evalRingHom (0 : K))) (hT j)
  rw [map_crossPolyV2, map_zero] at h
  have htab : ∀ R : MvPolynomial (Fin 8) K, (Polynomial.evalRingHom (0 : K)) ∘ vTab R 0 =
      fun S ↦ (fun f ↦ ∑ v, f v * grad R 0 v) (boolVec S) := by
    intro R; funext S
    simp only [comp_apply, Polynomial.coe_evalRingHom, eval_zero_vTab, grad]
  rw [htab, htab] at h
  have := congrArg (MvPolynomial.eval z) h
  rw [map_zero] at this
  rw [← homog_linear, ← homog_linear, ← eval_crossPolyV2]
  exact this

/-- **T12.1 (first jets of a consistent pair)**. -/
theorem pairJetOne_of_pairTower [Infinite K] {Plo Pup : MvPolynomial (Fin 8) K}
    (hT : PairTower Plo Pup) (hg : grad Plo 0 7 ≠ 0) (hh : grad Pup 0 7 ≠ 0) :
    PairJetOne (grad Plo 0) (grad Pup 0) :=
  pairJetOne_of_crossG2 hg hh (crossG2_linF_of_pairTower hT)

end

end IntegrableSystems.CubeType.O2Thm12FirstJet
