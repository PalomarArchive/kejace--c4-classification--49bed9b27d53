module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18WCross

/-!
# S1.8: exact tops of the upper cubes under a W-form (lane L25, layer for O2F-86n, 86s)

Jet tower `docs/conjectures/o2-jet-tower.md` Propositions 86.9 and 87.3; ticket table
`docs/formalization/o2-conjS-S18-tickets.md` §4.

The paper computes the tops of the upper cubes along a level data line to order `ε²`. For a rule
with a W-form `γ(X_v)·R = ∂₇R·N_v + (X_p − X_v)(X_q − X_v)·w` an exact statement is available
instead: on every cube whose level-one slots satisfy `X_p = X_v` or `X_q = X_v` and whose slope is
nonzero, the top is exactly `ψ(X_v)` (`solve_eq_psiV_of_wform`). If two upper cubes of one datum have
this property, with different values in slot `v`, generic agreement fails, provided the relevant
slopes are nonzero (`false_of_two_upper`). The work is then to find data where the slopes are
nonzero.

* `crossPoly_eq_zero_of_ga`: generic agreement kills all cross polynomials `C_ij` (not only
  `C_0j`).
* `solve_upperFace_eq_of_ga`: at a point with the four lower slopes and two upper slopes nonzero,
  the two upper tops agree.
* `solve_eq_psiV_of_wform`: the exact top under the W-form at a coincidence of level-one slots.
* **`false_of_two_upper`**: the contradiction from two such upper cubes.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower
open Function (update update_self update_of_ne)

noncomputable section

variable {K : Type*} [Field K]

/-! ## Generic agreement: all cross polynomials vanish -/

theorem upperA_zero_ne_zero {Q : (Fin 8 → K) → K} (h : regPoly Q ≠ 0) : upperA Q 0 ≠ 0 := by
  intro h0
  apply h
  rw [regPoly, Finset.prod_eq_zero (Finset.mem_univ 0) h0, mul_zero]

theorem crossPoly_eq_zero_of_ga [Infinite K] {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q)
    (h : GenericAgree Q) (i j : Fin 4) : crossPoly Q i j = 0 := by
  obtain ⟨hG, h1, h2, h3⟩ := (genericAgree_iff hQ).mp h
  have h0 : ∀ k, crossPoly Q 0 k = 0 := by
    intro k
    fin_cases k
    · simp [crossPoly]
    · exact h1
    · exact h2
    · exact h3
  have key : upperA Q 0 * crossPoly Q i j =
      upperA Q i * crossPoly Q 0 j - upperA Q j * crossPoly Q 0 i := by
    simp only [crossPoly]; ring
  rw [h0, h0, mul_zero, mul_zero, sub_zero] at key
  exact (mul_eq_zero.mp key).resolve_left (upperA_zero_ne_zero hG)

/-- **Tops agree at a point** where the four lower slopes and the two upper slopes are nonzero. -/
theorem solve_upperFace_eq_of_ga [Infinite K] {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q)
    (h : GenericAgree Q) (z : Fin 11 → K) (i j : Fin 4)
    (hl : ∀ ℓ, slope Q ((initialOfCoords z).lowerFace ℓ) ≠ 0)
    (hi : slope Q ((initialOfCoords z).upperFace Q i) ≠ 0)
    (hj : slope Q ((initialOfCoords z).upperFace Q j) ≠ 0) :
    solve Q ((initialOfCoords z).upperFace Q i) = solve Q ((initialOfCoords z).upperFace Q j) := by
  have hc := congrArg (eval z) (crossPoly_eq_zero_of_ga hQ h i j)
  rw [crossPoly, map_sub, map_mul, map_mul, map_zero, eval_upperB hQ z i fun k ↦ hl _,
    eval_upperB hQ z j fun k ↦ hl _, eval_upperA hQ z i fun k ↦ hl _,
    eval_upperA hQ z j fun k ↦ hl _] at hc
  have hDi : (∏ k, slope Q ((initialOfCoords z).lowerFace (upperLow i k))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ hl _
  have hDj : (∏ k, slope Q ((initialOfCoords z).lowerFace (upperLow j k))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ hl _
  rw [solve, solve, neg_div, neg_div, neg_inj, div_eq_div_iff hi hj]
  have := mul_ne_zero hDi hDj
  apply mul_left_cancel₀ this
  linear_combination hc

/-! ## The exact top under a W-form -/

theorem eval_update_seven' {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (w : Fin 8 → K) (t : K) :
    eval (update w 7 t) R = t * eval (update w 7 0) (pderiv 7 R) + eval (update w 7 0) R := by
  obtain ⟨he, h7⟩ := (aff_of_degreeOf_le (hR 7)).eq
  have hz : ∀ s, eval (update w 7 s) (zs 7 R) = eval (update w 7 0) (zs 7 R) := fun s ↦ by
    rw [eval_update_of_notMem_vars (notMem_vars_zs_self 7 R),
      eval_update_of_notMem_vars (notMem_vars_zs_self 7 R)]
  have hd : ∀ s, eval (update w 7 s) (pderiv 7 R) = eval (update w 7 0) (pderiv 7 R) := fun s ↦ by
    rw [eval_update_of_notMem_vars h7, eval_update_of_notMem_vars h7]
  have key : ∀ s, eval (update w 7 s) R =
      s * eval (update w 7 0) (pderiv 7 R) + eval (update w 7 0) (zs 7 R) := fun s ↦ by
    conv_lhs => rw [he]
    simp only [map_add, map_mul, eval_X, update_self, hz s, hd s]
  rw [key t, key 0]
  ring

theorem slope_evalP_eq {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (f : Fin 8 → K) :
    slope (evalP R) f = eval (update f 7 0) (pderiv 7 R) := by
  rw [slope, evalP, evalP, eval_update_seven' hR, eval_update_seven' hR (t := 0)]
  ring

/-- **The exact top under a W-form.** If `γ(X_v)·R = ∂₇R·N_v + (X_p − X_v)(X_q − X_v)·w` and the cube
`f` has `f_p = f_v` or `f_q = f_v`, nonzero slope and `γ(f_v) ≠ 0`, its top is `ψ(f_v)`. -/
theorem solve_eq_psiV_of_wform {R w : MvPolynomial (Fin 8) K} (hR : PolyMA R) {m : Fin 4 → K}
    {v p q : Fin 8} (hW : (C (m 0) + C (m 1) * X v) * R =
      pderiv 7 R * nV m v + (X p - X v) * (X q - X v) * w)
    (hv7 : v ≠ 7) (hp7 : p ≠ 7) (hq7 : q ≠ 7) (f : Fin 8 → K) (hD : f p = f v ∨ f q = f v)
    (hs : slope (evalP R) f ≠ 0) (hγ : m 0 + m 1 * f v ≠ 0) :
    solve (evalP R) f = psiV m (f v) := by
  have e := congrArg (eval (update f 7 0)) hW
  have hfv : update f 7 0 v = f v := update_of_ne hv7 _ _
  have hD0 : (update f 7 0 p - update f 7 0 v) * (update f 7 0 q - update f 7 0 v) = 0 := by
    rw [update_of_ne hp7, update_of_ne hq7, hfv]
    rcases hD with h | h
    · rw [h, sub_self, zero_mul]
    · rw [h, sub_self, mul_zero]
  simp only [map_mul, map_add, map_sub, eval_C, eval_X, nV, hfv] at e
  rw [slope_evalP_eq hR] at hs
  rw [solve, slope_evalP_eq hR, evalP, psiV, neg_div, neg_div, neg_inj, div_eq_div_iff hs hγ]
  have : (update f 7 0 p - f v) * (update f 7 0 q - f v) = 0 := by rwa [hfv] at hD0
  rw [update_self] at e
  linear_combination e - eval (update f 7 0) w * this + 2 * eval (update f 7 0) w * this

theorem psiV_injective {m : Fin 4 → K} (hm : mobDet m ≠ 0) {a b : K} (ha : m 0 + m 1 * a ≠ 0)
    (hb : m 0 + m 1 * b ≠ 0) (h : psiV m a = psiV m b) : a = b := by
  rw [psiV, psiV, neg_div, neg_div, neg_inj, div_eq_div_iff ha hb] at h
  have : mobDet m * (a - b) = 0 := by rw [mobDet]; linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hm)

/-- **Two upper cubes with exact tops contradict generic agreement.** -/
theorem false_of_two_upper [Infinite K] {R w : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hga : GenericAgree (evalP R)) {m : Fin 4 → K} (hm : mobDet m ≠ 0) {v p q : Fin 8}
    (hW : (C (m 0) + C (m 1) * X v) * R = pderiv 7 R * nV m v + (X p - X v) * (X q - X v) * w)
    (hv7 : v ≠ 7) (hp7 : p ≠ 7) (hq7 : q ≠ 7) (z : Fin 11 → K) (i j : Fin 4)
    (hl : ∀ ℓ, slope (evalP R) ((initialOfCoords z).lowerFace ℓ) ≠ 0)
    (hi : slope (evalP R) ((initialOfCoords z).upperFace (evalP R) i) ≠ 0)
    (hj : slope (evalP R) ((initialOfCoords z).upperFace (evalP R) j) ≠ 0)
    (hDi : (initialOfCoords z).upperFace (evalP R) i p = (initialOfCoords z).upperFace (evalP R) i v ∨
      (initialOfCoords z).upperFace (evalP R) i q = (initialOfCoords z).upperFace (evalP R) i v)
    (hDj : (initialOfCoords z).upperFace (evalP R) j p = (initialOfCoords z).upperFace (evalP R) j v ∨
      (initialOfCoords z).upperFace (evalP R) j q = (initialOfCoords z).upperFace (evalP R) j v)
    (hγi : m 0 + m 1 * (initialOfCoords z).upperFace (evalP R) i v ≠ 0)
    (hγj : m 0 + m 1 * (initialOfCoords z).upperFace (evalP R) j v ≠ 0)
    (hne : (initialOfCoords z).upperFace (evalP R) i v ≠
      (initialOfCoords z).upperFace (evalP R) j v) : False := by
  have h := solve_upperFace_eq_of_ga (multiAffine_evalP hR) hga z i j hl hi hj
  rw [solve_eq_psiV_of_wform hR hW hv7 hp7 hq7 _ hDi hi hγi,
    solve_eq_psiV_of_wform hR hW hv7 hp7 hq7 _ hDj hj hγj] at h
  exact hne (psiV_injective hm hγi hγj h)

end

end IntegrableSystems.CubeType.O2ConjS1
