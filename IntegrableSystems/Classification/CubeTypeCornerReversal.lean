module

public import IntegrableSystems.Classification.CubeTypeRationalDominance
public import IntegrableSystems.Classification.CubeTypeWeightPropagation

/-!
# O2: generic agreement is invariant under the corner reversal `ρ : k ↦ 7 − k`

Fix F1 of `docs/conjectures/o2-theorem10-referee.md` (§3). For a multi-affine rule `R` in
`X₀, …, X₇` write `ρR = R(X₇, X₆, …, X₀)` (`revPoly`). The eight cube equations of `ρR` on the
4-cube are those of `R` after the reflection of the 4-cube that exchanges every vertex with its
antipode, so generic agreement of `ρR` is an initial-value statement from the *top* of the
4-cube for `R`.

* `revPoly`, `evalP_revPoly`, `polyMA_revPoly`, `irreducible_revPoly`, `mem_vars_revPoly`.
* `slope_zero_mul_slope`: on the graph `X₇ = solve R`, the coefficient of `X₀` times the
  coefficient of `X₇` is the split determinant `D₀`.
* `rev_face`: a face of `R` with nonzero slope and `D₀ ≠ 0`, read backwards with its solved
  value in slot `0`, is a regular face of `ρR` whose solved value is the original slot `0`.
* `revPt`: the reflected datum `Φ(z) = (T, y₂₃₄, y₁₃₄, y₁₂₄, y₁₂₃, x₃₄, x₂₄, x₂₃, x₁₄, x₁₃, x₁₂)`
  of a regular datum `z`.
* `rev_regular`: at a regular agreeing `z` with `D₀ ≠ 0` on its eight faces, `Φ(z)` is regular
  for `ρR`, the four tops of `ρR` at `Φ(z)` are all `x`, and its four lower solved values are
  `x₄, x₃, x₂, x₁`.
* `genericAgree_revPoly` (**F1**): for an irreducible multi-affine `R` with `X₀, X₄, X₅, X₆, X₇`
  over an infinite field, `GA(R) → GA(ρR)`; `genericAgree_revPoly_iff` for a rule with all eight
  variables.

Proof of F1. The map `Φ` is a rational self-map of `K¹¹`, and by `rev_regular` the backward
solve of `ρR` is a left inverse of `Φ` on a nonempty principal open set (`D₀ ≠ 0` on the upper
faces is generic by the independence of the upper entries, `WeightPropagation.eq_zero_of_upFace`).
A rational self-map with a generic left inverse is dominant
(`RatDominance.eq_zero_of_generic_left_inverse`), so the cross polynomials of `ρR`, which vanish
on the image of `Φ`, are zero. The referee's paper proof gets dominance from the rank of the
Jacobian (characteristic `0`); the left-inverse form needs no assumption on the characteristic.

Scope: the reversal lemma only. No classification statement, not C3, no O2 or BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.CornerReversal

open Function MvPolynomial ConjE WeightPropagation RatDominance

variable {K : Type*} [Field K]

/-! ## The reversed rule -/

/-- The corner reversal `ρR = R(X₇, X₆, …, X₀)`. -/
noncomputable def revPoly (R : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  rename Fin.rev R

theorem evalP_revPoly (R : MvPolynomial (Fin 8) K) (f : Fin 8 → K) :
    evalP (revPoly R) f = evalP R (f ∘ Fin.rev) := by
  rw [evalP, revPoly, eval_rename, evalP]

theorem revPoly_revPoly (R : MvPolynomial (Fin 8) K) : revPoly (revPoly R) = R := by
  rw [revPoly, revPoly, rename_rename]
  have : (Fin.rev ∘ Fin.rev : Fin 8 → Fin 8) = id := funext fun i ↦ Fin.rev_rev i
  rw [this, rename_id_apply]

theorem degreeOf_revPoly (R : MvPolynomial (Fin 8) K) (v : Fin 8) :
    (revPoly R).degreeOf v = R.degreeOf (Fin.rev v) := by
  have := degreeOf_rename_of_injective (p := R) Fin.rev_injective (Fin.rev v)
  rwa [Fin.rev_rev] at this

theorem polyMA_revPoly {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) : PolyMA (revPoly R) :=
  fun v ↦ by rw [degreeOf_revPoly]; exact hR _

theorem mem_vars_revPoly {R : MvPolynomial (Fin 8) K} {v : Fin 8} :
    v ∈ (revPoly R).vars ↔ Fin.rev v ∈ R.vars := by
  rw [mem_vars_iff_degreeOf_ne_zero, mem_vars_iff_degreeOf_ne_zero, degreeOf_revPoly]

theorem irreducible_revPoly {R : MvPolynomial (Fin 8) K} (hirr : Irreducible R) :
    Irreducible (revPoly R) :=
  (MulEquiv.irreducible_iff (renameEquiv K (Fin.revPerm (n := 8))).toMulEquiv).mpr hirr

theorem vars_revPoly_eq_univ {R : MvPolynomial (Fin 8) K} (hfull : R.vars = Finset.univ) :
    (revPoly R).vars = Finset.univ :=
  Finset.eq_univ_iff_forall.mpr fun v ↦ mem_vars_revPoly.mpr (by rw [hfull]; exact Finset.mem_univ _)

/-! ## One face read backwards -/

/-- Evaluation of a multi-affine rule in the split at slot `0`. -/
theorem evalP_update_seven_zero {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (f : Fin 8 → K)
    (s y : K) :
    evalP R (update (update f 7 y) 0 s) =
      (eval f (splitA₀ R 0) + eval f (splitA₁ R 0) * s) * y +
        (eval f (splitB₀ R 0) + eval f (splitB₁ R 0) * s) := by
  obtain ⟨h1, h2, h3, h4⟩ := vars_split_subset (R := R) (t := 0)
  have key : ∀ {P : MvPolynomial (Fin 8) K}, P.vars ⊆ (R.vars.erase 0).erase 7 →
      eval (update (update f 7 y) 0 s) P = eval f P := fun {P} hP ↦
    evalP_congr_vars (P := P) fun v hv ↦ by
      have hv' := hP hv
      simp only [Finset.mem_erase] at hv'
      rw [update_of_ne hv'.2.1, update_of_ne hv'.1]
  conv_lhs => rw [evalP, eq_split hR (by decide : (0 : Fin 8) ≠ 7)]
  simp only [map_add, map_mul, eval_X, key h1, key h2, key h3, key h4, update_self,
    update_of_ne (by decide : (7 : Fin 8) ≠ 0)]

/-- **The slot-`0` slope on the graph.** At a face `f` with nonzero slope, the coefficient of
`X₀` of `R` at `f` completed by its solved value, times the slope, is the split determinant
`D₀(f)`. -/
theorem slope_zero_mul_slope {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) {f : Fin 8 → K}
    (hf : slope (evalP R) f ≠ 0) :
    (evalP R (update (update f 7 (solve (evalP R) f)) 0 1) -
        evalP R (update (update f 7 (solve (evalP R) f)) 0 0)) * slope (evalP R) f =
      eval f (splitDet R 0) := by
  have e7 : ∀ y, evalP R (update f 7 y) =
      (eval f (splitA₀ R 0) + eval f (splitA₁ R 0) * f 0) * y +
        (eval f (splitB₀ R 0) + eval f (splitB₁ R 0) * f 0) := fun y ↦ by
    rw [← evalP_update_seven_zero hR f (f 0) y]
    congr 1
    funext j
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj]
  have hs : slope (evalP R) f = eval f (splitA₀ R 0) + eval f (splitA₁ R 0) * f 0 := by
    rw [slope, e7, e7]; ring
  rw [evalP_update_seven_zero hR, evalP_update_seven_zero hR, solve, e7, hs]
  rw [hs] at hf
  simp only [map_sub, map_mul]
  field_simp
  ring

/-- **One face read backwards.** Let `f` be a face of `R` with nonzero slope and `D₀(f) ≠ 0`,
and let `g` carry the entries `1, …, 6` of `f` in reversed order and the solved value of `f` in
slot `0`. Then `g` is a regular face of `ρR`, and its solved value is `f 0`. -/
theorem rev_face {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) {f g : Fin 8 → K}
    (hf : slope (evalP R) f ≠ 0) (hD : eval f (splitDet R 0) ≠ 0)
    (hg : ∀ j : Fin 8, j ≠ 0 → j ≠ 7 → g (Fin.rev j) = f j)
    (hg0 : g 0 = solve (evalP R) f) :
    slope (evalP (revPoly R)) g ≠ 0 ∧ solve (evalP (revPoly R)) g = f 0 := by
  have key : ∀ c, update g 7 c ∘ Fin.rev = update (update f 7 (solve (evalP R) f)) 0 c := by
    intro c
    funext j
    by_cases hj0 : j = 0
    · subst hj0
      simp [show (Fin.rev 0 : Fin 8) = 7 from rfl]
    by_cases hj7 : j = 7
    · subst hj7
      simp [show (Fin.rev 7 : Fin 8) = 0 from rfl, hg0]
    have hr : Fin.rev j ≠ 7 := fun h ↦ hj0 (by
      have := congrArg Fin.rev h
      rwa [Fin.rev_rev] at this)
    rw [comp_apply, update_of_ne hr, hg j hj0 hj7, update_of_ne hj0, update_of_ne hj7]
  have hsl : slope (evalP (revPoly R)) g =
      evalP R (update (update f 7 (solve (evalP R) f)) 0 1) -
        evalP R (update (update f 7 (solve (evalP R) f)) 0 0) := by
    rw [slope, evalP_revPoly, evalP_revPoly, key, key]
  have hne : slope (evalP (revPoly R)) g ≠ 0 := by
    rw [hsl]
    intro h0
    apply hD
    rw [← slope_zero_mul_slope hR hf, h0, zero_mul]
  refine ⟨hne, ?_⟩
  symm
  rw [← solve_spec (multiAffine_evalP (polyMA_revPoly hR)) g hne, evalP_revPoly, key]
  have e : update (update f 7 (solve (evalP R) f)) 0 (f 0) = update f 7 (solve (evalP R) f) := by
    funext j
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj]
  rw [e]
  exact (solve_spec (multiAffine_evalP hR) f hf _).mpr rfl

/-! ## The reflected datum -/

/-- The reflected datum of `z`: the top (through upper cube `1`), the four solved lower values
in the order `234, 134, 124, 123`, and the six face values in reversed order. In the coordinates
of `initialOfCoords` this is the initial datum of `ρR` on the reflected 4-cube. -/
noncomputable def revPt (R : MvPolynomial (Fin 8) K) (z : Fin 11 → K) : Fin 11 → K :=
  ![solve (evalP R) (upFace R 0 z),
    solve (evalP R) ((initialOfCoords z).lowerFace 3),
    solve (evalP R) ((initialOfCoords z).lowerFace 2),
    solve (evalP R) ((initialOfCoords z).lowerFace 1),
    solve (evalP R) ((initialOfCoords z).lowerFace 0), z 10, z 9, z 8, z 7, z 6, z 5]

/-- The coordinate of `z` recovered by the lower face `ℓ` of `ρR` at the reflected datum. -/
def backIdx : Fin 4 → Fin 11 := ![4, 3, 2, 1]

/-- Entry bookkeeping for `rev_regular`. -/
local macro "rev_book" : tactic => `(tactic|
  (intro j hj0 hj7
   fin_cases j <;>
    first
    | exact absurd rfl hj0
    | exact absurd rfl hj7
    | rfl))

/-- **The reflected datum is regular for `ρR`, and its backward solve returns `z`.** Let `z` be
eight-slope regular and agreeing for `R`, with `D₀ ≠ 0` at its four lower and four upper faces.
Then `Φ(z)` is eight-slope regular for `ρR`, the lower face `ℓ` of `ρR` at `Φ(z)` solves to
`z (backIdx ℓ)` (`x₄, x₃, x₂, x₁`), and every upper face of `ρR` at `Φ(z)` solves to `z 0`. -/
theorem rev_regular {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) {z : Fin 11 → K}
    (hreg : (initialOfCoords z).EightSlopeRegular (evalP R))
    (hag : (initialOfCoords z).Agree (evalP R))
    (hDl : ∀ ℓ, eval ((initialOfCoords z).lowerFace ℓ) (splitDet R 0) ≠ 0)
    (hDu : ∀ i, eval (upFace R i z) (splitDet R 0) ≠ 0) :
    (initialOfCoords (revPt R z)).EightSlopeRegular (evalP (revPoly R)) ∧
      (∀ ℓ, solve (evalP (revPoly R)) ((initialOfCoords (revPt R z)).lowerFace ℓ) =
        z (backIdx ℓ)) ∧
      ∀ i, solve (evalP (revPoly R))
        ((initialOfCoords (revPt R z)).upperFace (evalP (revPoly R)) i) = z 0 := by
  obtain ⟨hl, hu⟩ := (eightSlopeRegular_iff _).mp hreg
  obtain ⟨a2, a3, a4⟩ := hag
  have htop : ∀ i, solve (evalP R) (upFace R 0 z) = solve (evalP R) (upFace R i z) := by
    intro i
    fin_cases i
    · rfl
    · exact a2
    · exact a3
    · exact a4
  -- the lower faces of `ρR` are the upper faces of `R`
  have hL : ∀ ℓ, slope (evalP (revPoly R)) ((initialOfCoords (revPt R z)).lowerFace ℓ) ≠ 0 ∧
      solve (evalP (revPoly R)) ((initialOfCoords (revPt R z)).lowerFace ℓ) =
        z (backIdx ℓ) := by
    intro ℓ
    fin_cases ℓ
    · exact rev_face hR (f := upFace R 3 z) (hu 3) (hDu 3) (by rev_book) (htop 3)
    · exact rev_face hR (f := upFace R 2 z) (hu 2) (hDu 2) (by rev_book) (htop 2)
    · exact rev_face hR (f := upFace R 1 z) (hu 1) (hDu 1) (by rev_book) (htop 1)
    · exact rev_face hR (f := upFace R 0 z) (hu 0) (hDu 0) (by rev_book) (htop 0)
  have hL' : ∀ ℓ, solve (evalP (revPoly R)) ((initialOfCoords (revPt R z)).lowerFace ℓ) =
      z (backIdx ℓ) := fun ℓ ↦ (hL ℓ).2
  -- the upper faces of `ρR` are the lower faces of `R`
  have hU : ∀ i, slope (evalP (revPoly R)) (upFace (revPoly R) i (revPt R z)) ≠ 0 ∧
      solve (evalP (revPoly R)) (upFace (revPoly R) i (revPt R z)) = z 0 := by
    intro i
    rw [upFace_eq, hL', hL', hL']
    fin_cases i
    · exact rev_face hR (f := (initialOfCoords z).lowerFace 3) (hl 3) (hDl 3) (by rev_book) rfl
    · exact rev_face hR (f := (initialOfCoords z).lowerFace 2) (hl 2) (hDl 2) (by rev_book) rfl
    · exact rev_face hR (f := (initialOfCoords z).lowerFace 1) (hl 1) (hDl 1) (by rev_book) rfl
    · exact rev_face hR (f := (initialOfCoords z).lowerFace 0) (hl 0) (hDl 0) (by rev_book) rfl
  exact ⟨(eightSlopeRegular_iff _).mpr ⟨fun ℓ ↦ (hL ℓ).1, fun i ↦ (hU i).1⟩,
    fun ℓ ↦ (hL ℓ).2, fun i ↦ (hU i).2⟩

/-! ## The forward solution as a rational map -/

theorem isRatOn_solve_lower {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (ℓ : Fin 4) :
    IsRatOn {z | eval z (regPoly (evalP R)) ≠ 0}
      fun z ↦ solve (evalP R) ((initialOfCoords z).lowerFace ℓ) := by
  have hQ := multiAffine_evalP hR
  refine ⟨-lowerB (evalP R) ℓ, lowerA (evalP R) ℓ, fun z hz ↦ ?_⟩
  have hr := (eightSlopeRegular_iff _).mp ((eval_regPoly_ne_zero_iff hQ z).mp hz)
  dsimp only
  rw [eval_lowerA hQ, map_neg, eval_lowerB hQ, solve]
  exact ⟨hr.1 ℓ, div_mul_cancel₀ _ (hr.1 ℓ)⟩

theorem isRatOn_solve_upper {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (i : Fin 4) :
    IsRatOn {z | eval z (regPoly (evalP R)) ≠ 0} fun z ↦ solve (evalP R) (upFace R i z) := by
  have hQ := multiAffine_evalP hR
  refine ⟨-upperB (evalP R) i, upperA (evalP R) i, fun z hz ↦ ?_⟩
  have hr := (eightSlopeRegular_iff _).mp ((eval_regPoly_ne_zero_iff hQ z).mp hz)
  have hA : eval z (upperA (evalP R) i) ≠ 0 := by
    rw [eval_upperA hQ z i fun k ↦ hr.1 _]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hr.1 _) (hr.2 i)
  refine ⟨hA, ?_⟩
  dsimp only
  rw [solve_upperFace_eq hQ z i fun k ↦ hr.1 _, map_neg, div_mul_cancel₀ _ hA]

theorem isRatOn_upFace {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (i : Fin 4) (j : Fin 8) :
    IsRatOn {z | eval z (regPoly (evalP R)) ≠ 0} fun z ↦ upFace R i z j := by
  have h := isRatOn_solve_lower hR
  have e : (fun z : Fin 11 → K ↦ upFace R i z j) = fun z ↦
      ![z (upperCoord i 0), z (upperCoord i 1), z (upperCoord i 2), z (upperCoord i 3),
        solve (evalP R) ((initialOfCoords z).lowerFace (upperLow i 0)),
        solve (evalP R) ((initialOfCoords z).lowerFace (upperLow i 1)),
        solve (evalP R) ((initialOfCoords z).lowerFace (upperLow i 2)), 0] j :=
    funext fun z ↦ by rw [upFace_eq]
  rw [e]
  fin_cases j <;>
    first
    | exact isRatOn_apply _ _
    | exact h _
    | exact isRatOn_const _ 0

/-- `D₀` does not vanish at the upper face `i` of a generic datum. -/
theorem exists_generic_splitDet_upFace [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (h0 : (0 : Fin 8) ∈ R.vars)
    (h4 : (4 : Fin 8) ∈ R.vars) (h5 : (5 : Fin 8) ∈ R.vars) (h6 : (6 : Fin 8) ∈ R.vars)
    (h7 : (7 : Fin 8) ∈ R.vars) (i : Fin 4) :
    ∃ H : MvPolynomial (Fin 11) K, H ≠ 0 ∧ ∀ z, eval z H ≠ 0 →
      eval z (regPoly (evalP R)) ≠ 0 ∧ eval (upFace R i z) (splitDet R 0) ≠ 0 := by
  have hreg := regPoly_ne_zero hirr hR h4 h5 h6 h7
  have hrat : IsRatOn {z | eval z (regPoly (evalP R)) ≠ 0}
      fun z ↦ eval (upFace R i z) (splitDet R 0) :=
    IsRatOn.eval_comp (fun j ↦ isRatOn_upFace hR i j) _
  rcases hrat.eq_zero_or_generic hreg with h | h
  · exfalso
    have hdeg : R.degreeOf 7 = 1 := by
      have := hR 7
      have := mem_vars_iff_degreeOf_ne_zero.mp h7
      omega
    apply splitDet_ne_zero hirr hR hdeg (by decide : (0 : Fin 8) ≠ 7) h0
    exact eq_zero_of_upFace hirr hR h4 h5 h6 h7 i
      (fun f g hfg ↦ evalP_congr_vars fun v hv ↦ hfg v (mem_vars_splitDet hv).2.1) hreg h
  · exact h

/-! ## The reversal lemma -/

/-- **Fix F1: generic agreement passes to the corner reversal.** Let `R` be an irreducible
multi-affine rule depending on `X₀, X₄, X₅, X₆, X₇`, over an infinite field. If `R` is
generically agreeing, so is `ρR = R(X₇, …, X₀)`. -/
theorem genericAgree_revPoly [Infinite K] {R : MvPolynomial (Fin 8) K} (hirr : Irreducible R)
    (hR : PolyMA R) (h0 : (0 : Fin 8) ∈ R.vars) (h4 : (4 : Fin 8) ∈ R.vars)
    (h5 : (5 : Fin 8) ∈ R.vars) (h6 : (6 : Fin 8) ∈ R.vars) (h7 : (7 : Fin 8) ∈ R.vars)
    (hGA : GenericAgree (evalP R)) : GenericAgree (evalP (revPoly R)) := by
  have hQ := multiAffine_evalP hR
  have hQ' := multiAffine_evalP (polyMA_revPoly hR)
  obtain ⟨hreg, hc1, hc2, hc3⟩ := (genericAgree_iff hQ).mp hGA
  have hdeg : R.degreeOf 7 = 1 := by
    have := hR 7
    have := mem_vars_iff_degreeOf_ne_zero.mp h7
    omega
  have hD0 := splitDet_ne_zero hirr hR hdeg (by decide : (0 : Fin 8) ≠ 7) h0
  choose Hu hHu hHu' using fun i ↦ exists_generic_splitDet_upFace hirr hR h0 h4 h5 h6 h7 i
  obtain ⟨H, hHdef⟩ : ∃ H, H = regPoly (evalP R) *
      (∏ ℓ, rename (lowerCoord ℓ) (splitDet R 0)) * ∏ i, Hu i := ⟨_, rfl⟩
  have hH : H ≠ 0 := by
    rw [hHdef]
    exact mul_ne_zero (mul_ne_zero hreg (Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦
      rename_ne_zero_of_injective (lowerCoord_injective ℓ) hD0))
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hHu i)
  have hHreg : ∀ z, eval z H ≠ 0 → eval z (regPoly (evalP R)) ≠ 0 := fun z hz ↦ by
    rw [hHdef, map_mul, map_mul] at hz
    exact left_ne_zero_of_mul (left_ne_zero_of_mul hz)
  -- on `{H ≠ 0}` the reflected datum is regular for `ρR` and its backward solve returns `z`
  have hgood : ∀ z, eval z H ≠ 0 →
      (initialOfCoords (revPt R z)).EightSlopeRegular (evalP (revPoly R)) ∧
      (∀ ℓ, solve (evalP (revPoly R)) ((initialOfCoords (revPt R z)).lowerFace ℓ) =
        z (backIdx ℓ)) ∧
      ∀ i, solve (evalP (revPoly R))
        ((initialOfCoords (revPt R z)).upperFace (evalP (revPoly R)) i) = z 0 := by
    intro z hz
    have hzr := hHreg z hz
    rw [hHdef, map_mul, map_mul, map_prod, map_prod] at hz
    have hzu := right_ne_zero_of_mul hz
    have hzl := right_ne_zero_of_mul (left_ne_zero_of_mul hz)
    have hagree : (initialOfCoords z).Agree (evalP R) := by
      rw [agree_iff_cross_eval hQ hzr, hc1, hc2, hc3, map_zero]
      exact ⟨rfl, rfl, rfl⟩
    refine rev_regular hR ((eval_regPoly_ne_zero_iff hQ z).mp hzr) hagree (fun ℓ ↦ ?_)
      fun i ↦ (hHu' i z (Finset.prod_ne_zero_iff.mp hzu i (Finset.mem_univ _))).2
    have := Finset.prod_ne_zero_iff.mp hzl ℓ (Finset.mem_univ _)
    rwa [eval_rename_lowerCoord seven_not_mem_vars_splitDet] at this
  -- the reflected datum is a rational function of `z`
  have hΦ : ∀ j, IsRatOn {z | eval z H ≠ 0} fun z ↦ revPt R z j := by
    intro j
    have hlow := fun ℓ ↦ (isRatOn_solve_lower hR ℓ).mono (U := {z | eval z H ≠ 0}) hHreg
    have hup := (isRatOn_solve_upper hR 0).mono (U := {z | eval z H ≠ 0}) hHreg
    fin_cases j <;>
      first
      | exact hup
      | exact hlow _
      | exact isRatOn_apply _ _
  -- the backward solve of `ρR` is a left inverse
  have hinv : ∀ i : Fin 11, ∃ G E : MvPolynomial (Fin 11) K, ∀ z, eval z H ≠ 0 →
      eval (revPt R z) E ≠ 0 ∧ eval (revPt R z) G = z i * eval (revPt R z) E := by
    have hlowinv : ∀ ℓ : Fin 4, ∃ G E : MvPolynomial (Fin 11) K, ∀ z, eval z H ≠ 0 →
        eval (revPt R z) E ≠ 0 ∧
          eval (revPt R z) G = z (backIdx ℓ) * eval (revPt R z) E := fun ℓ ↦
      ⟨-lowerB (evalP (revPoly R)) ℓ, lowerA (evalP (revPoly R)) ℓ, fun z hz ↦ by
        obtain ⟨hr, hl, -⟩ := hgood z hz
        have hsl := ((eightSlopeRegular_iff _).mp hr).1 ℓ
        rw [eval_lowerA hQ', map_neg, eval_lowerB hQ', ← hl ℓ, solve, div_mul_cancel₀ _ hsl]
        exact ⟨hsl, rfl⟩⟩
    have htopinv : ∃ G E : MvPolynomial (Fin 11) K, ∀ z, eval z H ≠ 0 →
        eval (revPt R z) E ≠ 0 ∧ eval (revPt R z) G = z 0 * eval (revPt R z) E :=
      ⟨-upperB (evalP (revPoly R)) 0, upperA (evalP (revPoly R)) 0, fun z hz ↦ by
        obtain ⟨hr, -, hu⟩ := hgood z hz
        have hr' := (eightSlopeRegular_iff _).mp hr
        have hA : eval (revPt R z) (upperA (evalP (revPoly R)) 0) ≠ 0 := by
          rw [eval_upperA hQ' _ 0 fun k ↦ hr'.1 _]
          exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hr'.1 _) (hr'.2 0)
        refine ⟨hA, ?_⟩
        rw [← hu 0, solve_upperFace_eq hQ' _ 0 fun k ↦ hr'.1 _, map_neg,
          div_mul_cancel₀ _ hA]⟩
    have hcoord : ∀ i k : Fin 11, (∀ z, revPt R z k = z i) →
        ∃ G E : MvPolynomial (Fin 11) K, ∀ z, eval z H ≠ 0 →
          eval (revPt R z) E ≠ 0 ∧ eval (revPt R z) G = z i * eval (revPt R z) E :=
      fun i k h ↦ ⟨X k, 1, fun z _ ↦ by simp [h z]⟩
    intro i
    fin_cases i
    · exact htopinv
    · exact hlowinv 3
    · exact hlowinv 2
    · exact hlowinv 1
    · exact hlowinv 0
    · exact hcoord _ 10 fun z ↦ rfl
    · exact hcoord _ 9 fun z ↦ rfl
    · exact hcoord _ 8 fun z ↦ rfl
    · exact hcoord _ 7 fun z ↦ rfl
    · exact hcoord _ 6 fun z ↦ rfl
    · exact hcoord _ 5 fun z ↦ rfl
  -- the cross polynomials of `ρR` vanish on the image
  have hC : ∀ z, eval z H ≠ 0 → eval (revPt R z) (crossPoly (evalP (revPoly R)) 0 1) = 0 ∧
      eval (revPt R z) (crossPoly (evalP (revPoly R)) 0 2) = 0 ∧
      eval (revPt R z) (crossPoly (evalP (revPoly R)) 0 3) = 0 := by
    intro z hz
    obtain ⟨hr, -, hu⟩ := hgood z hz
    exact (agree_iff_cross_eval hQ' ((eval_regPoly_ne_zero_iff hQ' _).mpr hr)).mp
      ⟨(hu 0).trans (hu 1).symm, (hu 0).trans (hu 2).symm, (hu 0).trans (hu 3).symm⟩
  refine (genericAgree_iff hQ').mpr ⟨fun h0' ↦ ?_,
    eq_zero_of_generic_left_inverse hH hΦ hinv fun z hz ↦ (hC z hz).1,
    eq_zero_of_generic_left_inverse hH hΦ hinv fun z hz ↦ (hC z hz).2.1,
    eq_zero_of_generic_left_inverse hH hΦ hinv fun z hz ↦ (hC z hz).2.2⟩
  obtain ⟨z₀, hz₀⟩ := exists_eval_ne_zero_iff.mpr hH
  exact (eval_regPoly_ne_zero_iff hQ' _).mpr (hgood z₀ hz₀).1 (by rw [h0', map_zero])

/-- **Corner reversal, both directions**: for an irreducible multi-affine rule depending on all
eight slots, over an infinite field, `GA(ρR) ↔ GA(R)`. -/
theorem genericAgree_revPoly_iff [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (hfull : R.vars = Finset.univ) :
    GenericAgree (evalP (revPoly R)) ↔ GenericAgree (evalP R) := by
  have hv : ∀ i : Fin 8, i ∈ R.vars := fun i ↦ by rw [hfull]; exact Finset.mem_univ i
  have hv' : ∀ i : Fin 8, i ∈ (revPoly R).vars := fun i ↦ mem_vars_revPoly.mpr (hv _)
  refine ⟨fun h ↦ ?_, genericAgree_revPoly hirr hR (hv 0) (hv 4) (hv 5) (hv 6) (hv 7)⟩
  have := genericAgree_revPoly (irreducible_revPoly hirr) (polyMA_revPoly hR) (hv' 0) (hv' 4)
    (hv' 5) (hv' 6) (hv' 7) h
  rwa [revPoly_revPoly] at this

end IntegrableSystems.CubeType.CornerReversal
