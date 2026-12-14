module

public import IntegrableSystems.Classification.CubeTypeO2Thm5Statement
public import IntegrableSystems.Classification.CubeTypeParityPencil
public import IntegrableSystems.Classification.CubeTypeCornerReversal
public import IntegrableSystems.Classification.CubeTypeO2LevelIdeal

/-!
# The residual split of the O2 `thm5` input: definitions and assembly

Notes: `docs/conjectures/o2-jet-tower.md` §95 (statement of `residual` for Lean) and §84
(Corollary 84.2). Tickets O2F-03, O2F-04, O2F-05, O2F-06, O2F-19 of `docs/formalization/o2-tickets.json`.

The residual notions are read through the level polynomial `L = rename levelMap R`
in the four level variables `a₀, a₁, a₂, y` (indices `0..3`).

* `SplitLevel R`: the level polynomial satisfies the split identity of Corollary 84.2.
* `LevelDatumReg R`: a regular level datum (Proposition 8.1).
* `R84`: Theorem 84.1 (R-84) as a named proposition.
* `ResidualSplit`: `residual_split` of §95 as a named proposition.
* `RReg`, `RDs`: the open steps (R-reg), (R-ds) of §95, as named propositions.
* `splitLevel_iff_wronskian` (O2F-06): with `L = y·pivot + const` (`levelPoly_eq`; pivot and
  constant part free of `y` for a multiaffine rule), `SplitLevel` is the vanishing of the
  Wronskian of pivot and constant part in `a₀`.

Not claimed: any of the open named propositions; the O2 assembly; BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Residual

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.O2MainConditional IntegrableSystems.CubeType.O2Thm5Statement
open IntegrableSystems.CubeType.CornerReversal

noncomputable section

variable {K : Type*} [Field K]

/-! ## Definitions (§95) -/

/-- The level polynomial `L = rename levelMap R` in the variables `a₀, a₁, a₂, y`. -/
def levelPoly (R : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 4) K := rename levelMap R

/-- The pivot `∂_y L`. -/
def levelPivot (R : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 4) K := pderiv 3 (levelPoly R)

/-- The constant part `L - y ∂_y L` of the level polynomial. -/
def levelConst (R : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 4) K :=
  levelPoly R - X 3 * levelPivot R

/-- **Split level polynomial** (the split identity of Corollary 84.2; contains `TypeAlpha`). -/
def SplitLevel (R : MvPolynomial (Fin 8) K) : Prop :=
  pderiv 3 (levelPoly R) * pderiv 0 (levelPoly R) =
    levelPoly R * pderiv 0 (pderiv 3 (levelPoly R))

/-- **Regular level datum** (Proposition 8.1), with no condition on the gradients. -/
def LevelDatumReg (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ a₀ a₁ a₂ : K, slope (evalP R) (loPt a₀ a₁ a₂ 0) ≠ 0 ∧
    slope (evalP R) (loPt a₁ a₂ (solve (evalP R) (loPt a₀ a₁ a₂ 0)) 0) ≠ 0

/-- **(R-84)** [paper: Theorem 84.1]: a non-split level polynomial gives a regular level. -/
def R84 : Prop :=
  ∀ R : MvPolynomial (Fin 8) K, PolyMA R → GenericAgree (evalP R) → ¬ SplitLevel R → LevelReg R

/-- **`residual_split`** [paper: Corollary 84.2]: the split case of `residual`. -/
def ResidualSplit : Prop :=
  ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
    GenericAgree (evalP R) → SplitLevel R → ¬ TypeAlpha R → IrrClass R

/-- **(R-reg)** [paper: Theorem 94.1]: a split rule has no regular level datum. Open step. -/
def RReg : Prop :=
  ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
    GenericAgree (evalP R) → SplitLevel R → ¬ LevelDatumReg R

/-- **(R-ds)** [open; expected to be vacuous]: the split case with both `R` and its reversal
having no regular level datum. Open step. -/
def RDs : Prop :=
  ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
    GenericAgree (evalP R) → SplitLevel R → ¬ TypeAlpha R → ¬ LevelDatumReg R →
    ¬ LevelDatumReg (revPoly R) → IrrClass R

/-! ## Basic lemmas -/

/-- A type (α) rule has a split level polynomial: its level polynomial is zero. -/
theorem typeAlpha_splitLevel {R : MvPolynomial (Fin 8) K} (h : TypeAlpha R) : SplitLevel R := by
  unfold SplitLevel levelPoly
  unfold TypeAlpha at h
  rw [h]
  simp

/-- The level polynomial evaluated at a level point. -/
theorem evalP_loPt (R : MvPolynomial (Fin 8) K) (a₀ a₁ a₂ y : K) :
    evalP R (loPt a₀ a₁ a₂ y) = eval ![a₀, a₁, a₂, y] (levelPoly R) := by
  have hl : loPt a₀ a₁ a₂ y = ![a₀, a₁, a₂, y] ∘ levelMap := by
    funext i
    fin_cases i <;> simp [loPt, levelMap]
  unfold evalP levelPoly
  rw [eval_rename, hl]

/-! ## Assembly -/

/-- **`residual_of_R84_split`**: `residual` from (R-84) and `ResidualSplit` (the case split on
`SplitLevel R`). -/
theorem residual_of_R84_split (h84 : R84 (K := K)) (hs : ResidualSplit (K := K)) :
    ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → ¬ RegJet R → ¬ LevelReg R → ¬ TypeAlpha R → IrrClass R := by
  intro R hPM hIrr hvars hGA _ hnLev hnTA
  by_cases hsp : SplitLevel R
  · exact hs R hPM hIrr hvars hGA hsp hnTA
  · exact absurd (h84 R hPM hGA hsp) hnLev

/-! ## Reversal invariance (§95, `ρ` acts on the level notions) -/

/-- The level map is equivariant for the corner reversal. -/
theorem levelMap_rev (v : Fin 8) : levelMap (Fin.rev v) = Fin.rev (levelMap v) := by
  fin_cases v <;> decide

/-- The level map is equivariant for the corner reversal, as a map of the level indices. -/
theorem levelMap_comp_rev : (levelMap ∘ Fin.rev : Fin 8 → Fin 4) = Fin.rev ∘ levelMap :=
  funext levelMap_rev

/-- The level polynomial of the reversed rule is the reversed level polynomial. -/
theorem levelPoly_revPoly (R : MvPolynomial (Fin 8) K) :
    levelPoly (revPoly R) = rename Fin.rev (levelPoly R) := by
  unfold levelPoly revPoly
  rw [rename_rename, rename_rename, levelMap_comp_rev]

/-- `TypeAlpha` is invariant under the corner reversal. -/
theorem typeAlpha_revPoly_iff (R : MvPolynomial (Fin 8) K) :
    TypeAlpha (revPoly R) ↔ TypeAlpha R := by
  have key : rename levelMap (revPoly R) = rename Fin.rev (rename levelMap R) := by
    unfold revPoly
    rw [rename_rename, rename_rename, levelMap_comp_rev]
  unfold TypeAlpha
  rw [key]
  constructor
  · intro h
    apply rename_injective Fin.rev Fin.rev_injective
    rw [h, map_zero]
  · intro h
    rw [h, map_zero]

/-- `SplitLevel` is invariant under the corner reversal (the identity is symmetric in the level
indices `0` and `3`, and `Fin.rev` exchanges them). -/
theorem splitLevel_revPoly_iff (R : MvPolynomial (Fin 8) K) :
    SplitLevel (revPoly R) ↔ SplitLevel R := by
  have h3 : ∀ p : MvPolynomial (Fin 4) K, pderiv 3 (rename Fin.rev p) =
      rename Fin.rev (pderiv 0 p) := fun p ↦ by
    have := pderiv_rename (f := (Fin.rev : Fin 4 → Fin 4)) Fin.rev_injective 0 p
    rwa [show Fin.rev (0 : Fin 4) = 3 from rfl] at this
  have h0 : ∀ p : MvPolynomial (Fin 4) K, pderiv 0 (rename Fin.rev p) =
      rename Fin.rev (pderiv 3 p) := fun p ↦ by
    have := pderiv_rename (f := (Fin.rev : Fin 4 → Fin 4)) Fin.rev_injective 3 p
    rwa [show Fin.rev (3 : Fin 4) = 0 from rfl] at this
  unfold SplitLevel
  rw [levelPoly_revPoly]
  simp only [h3, h0, ← map_mul]
  rw [(rename_injective Fin.rev Fin.rev_injective).eq_iff,
    IntegrableSystems.CubeType.ParityPencil.pderiv_comm 3 0 (levelPoly R),
    mul_comm (pderiv 0 (levelPoly R))]

/-! ## Assembly from the open steps -/

/-- **`residualSplit_of_reg_ds`**: `ResidualSplit` from (R-reg) and (R-ds). -/
theorem residualSplit_of_reg_ds [Infinite K] (hreg : RReg (K := K)) (hds : RDs (K := K)) :
    ResidualSplit (K := K) := by
  intro R hPM hIrr hvars hGA hsp hnTA
  have hrevGA : GenericAgree (evalP (revPoly R)) :=
    (genericAgree_revPoly_iff hIrr hPM hvars).mpr hGA
  exact hds R hPM hIrr hvars hGA hsp hnTA (hreg R hPM hIrr hvars hGA hsp)
    (hreg (revPoly R) (polyMA_revPoly hPM) (irreducible_revPoly hIrr)
      (vars_revPoly_eq_univ hvars) hrevGA ((splitLevel_revPoly_iff R).mpr hsp))

/-! ## `SplitLevel` as a Wronskian in `a₀` (O2F-06) -/

/-- The level polynomial is `y · pivot + constant part`. -/
theorem levelPoly_eq (R : MvPolynomial (Fin 8) K) :
    levelPoly R = X 3 * levelPivot R + levelConst R := by
  unfold levelConst
  ring

/-- For a multiaffine rule the level polynomial has degree at most one in `y`. -/
theorem aff_levelPoly {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) :
    O2LevelIdeal.Aff 3 (levelPoly R) := by
  obtain ⟨a, b, ha, hb, hab⟩ := O2LevelIdeal.aff_of_degreeOf_le (hR 7)
  have hfree : ∀ q : MvPolynomial (Fin 8) K, (7 : Fin 8) ∉ q.vars →
      (3 : Fin 4) ∉ (rename levelMap q).vars := by
    intro q hq h3
    obtain ⟨v, hv, hv3⟩ := Finset.mem_image.mp (vars_rename levelMap q h3)
    have : v = 7 := by revert hv3; fin_cases v <;> decide
    exact hq (this ▸ hv)
  refine ⟨rename levelMap a, rename levelMap b, hfree a ha, hfree b hb, ?_⟩
  rw [levelPoly, hab, map_add, map_mul, rename_X]
  rfl

theorem degreeOf_levelPivot_three {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) :
    (levelPivot R).degreeOf 3 = 0 :=
  O2LevelIdeal.degreeOf_eq_zero_of_notMem (aff_levelPoly hR).eq.2

theorem degreeOf_levelConst_three {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) :
    (levelConst R).degreeOf 3 = 0 := by
  have h := (aff_levelPoly hR).eq.1
  have hc : levelConst R = O2LevelIdeal.zs 3 (levelPoly R) := by
    unfold levelConst levelPivot
    linear_combination h
  rw [hc]
  exact O2LevelIdeal.degreeOf_eq_zero_of_notMem (O2LevelIdeal.notMem_vars_zs_self 3 _)

/-- **`SplitLevel` is a Wronskian in `a₀`**: `pivot · ∂₀ const = const · ∂₀ pivot`. (The
identity `L = y · pivot + const` holds for every `R`; `PolyMA R` makes pivot and constant part free
of `y`; it is not needed for the equivalence.) -/
theorem splitLevel_iff_wronskian {R : MvPolynomial (Fin 8) K} (_hR : PolyMA R) :
    SplitLevel R ↔
      levelPivot R * pderiv 0 (levelConst R) = levelConst R * pderiv 0 (levelPivot R) := by
  have h0 : pderiv 0 (levelPoly R) = X 3 * pderiv 0 (levelPivot R) + pderiv 0 (levelConst R) := by
    conv_lhs => rw [levelPoly_eq]
    rw [map_add, pderiv_mul, pderiv_X_of_ne (show (3 : Fin 4) ≠ 0 by decide)]
    ring
  have hL := levelPoly_eq R
  unfold SplitLevel
  change levelPivot R * pderiv 0 (levelPoly R) = levelPoly R * pderiv 0 (levelPivot R) ↔ _
  rw [h0]
  constructor
  · intro h
    linear_combination h + pderiv 0 (levelPivot R) * hL
  · intro h
    linear_combination h - pderiv 0 (levelPivot R) * hL

/-- A non-split level polynomial has a nonzero pivot. -/
theorem levelPivot_ne_zero_of_not_splitLevel {R : MvPolynomial (Fin 8) K} (h : ¬ SplitLevel R) :
    levelPivot R ≠ 0 := by
  intro hP
  apply h
  unfold SplitLevel
  change levelPivot R * _ = _ * pderiv 0 (levelPivot R)
  rw [hP]
  simp

end

end IntegrableSystems.CubeType.O2Residual
