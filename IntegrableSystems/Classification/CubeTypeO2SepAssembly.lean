module

public import IntegrableSystems.Classification.CubeTypeO2GuardPoleEdge
public import IntegrableSystems.Classification.CubeTypeO2ListLevelTwist

/-!
# Separation inputs for the whole O2 list, and the main theorems with them discharged

Notes `docs/conjectures/o2-mixed-content-cover.md` §17; blueprint `thm:o2m_quotient_assembly`.

The list `O2List IrrList`: multi-affine rules that are guarded sources (`GuardedNF`) or
irreducible of full support in the irreducible declared list `IrrList` (`CubeTypeO2SepIrr`).

* `genericAgree_irrPoly`: every valid `IrrList` representative is GA (so `list_ga` holds for
  `IrrList`); `irrFullInputs_irrList` packages the inputs with `list_ga` discharged.
* `O2Rel`: `GuardRel` on two guarded sources, `IrrPolyRel` on two members of `IrrList`, and
  nothing across.
* **`separationInputs_o2List`**: `SeparationInputs (O2List IrrList) U0DeclEquiv O2Rel`, from
  `separationInputs_guard` (conditional on `NonVertexPoleRich`), `separationInputs_irr`, and the
  cross-sector theorem `not_u0DeclEquiv_guardedNF_irrFull` with `irrFull_of_irrList`.
* **`o2_main_decl_irrList`**: coverage, sufficiency and separation for `O2List IrrList`, under the
  four completeness inputs of the irreducible full-support sector (`thm5`, `thm12`, `conjS`,
  `residual`) and `NonVertexPoleRich`. Every other ingredient is proved.

`NonVertexPoleRich` is a theorem (`O2GuardPoleSquare.nonVertexPoleRich`); the unconditional
forms are `O2GuardPoleSquare.separationInputs_o2List'` and `O2GuardPoleSquare.o2_main_decl_irrList'`.

Not claimed: the completeness inputs (Conjecture L), O2-pt separation, O2, BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2SepAssembly

open Function Finset MvPolynomial
open MixedContentGuard MixedSectorInvariant O2MainConditional O2SepIrr O2IrrFullList
  O2GuardQuotient O2GuardPoleEdge QuarticBinomials O2ListLevelTwist

noncomputable section

variable {K : Type*} [Field K]

/-! ## Sufficiency of `IrrList` -/

theorem genericAgree_of_u0Family_affine [Infinite K] {R : MvPolynomial (Fin 8) K}
    (h : U0Family .affine R) : GenericAgree (evalP R) := by
  obtain ⟨hd, hr, hb⟩ := h
  set β : Fin 8 → K := fun i ↦ R.coeff (Finsupp.single i 1)
  have eR : R = C (R.coeff 0) + linPoly β := eq_C_add_sum_of_totalDegree_le_one hd
  have e : evalP R = fun f ↦ R.coeff 0 + linear β f := by
    funext f
    have hl := congrFun (evalP_linPoly (K := K) β) f
    simp only [evalP] at hl ⊢
    conv_lhs => rw [eR]
    rw [map_add, eval_C, hl]
  rw [e]
  exact (genericAgree_affineLinear_iff _ β).mpr ⟨hb 7, hr⟩

/-- **Every valid representative of `IrrList` is GA.** -/
theorem genericAgree_irrPoly [IsAlgClosed K] [CharZero K] {a : IrrRep K} (ha : a.Valid) :
    GenericAgree (evalP (irrPoly a)) := by
  have : Infinite K := IsAlgClosed.instInfinite
  rcases a with (⟨r⟩ | ⟨r⟩ | ⟨l, i⟩ | ⟨k, r⟩ | ⟨p, q, r⟩) | ⟨p, q, r⟩ | _ | ⟨i, κ⟩ | γ
  · exact ((homDeclPoly_scope ha.1).1 (Or.inl rfl)).2.2
  · exact ((homDeclPoly_scope ha.1).1 (Or.inr (Or.inl rfl))).2.2
  · exact absurd ha.2 (by simp [HomDeclRep.kind])
  · exact absurd ha.2 (by simp [HomDeclRep.kind])
  · exact genericAgree_of_u0Family_affine (u0Family_of_kind ha rfl)
  · exact genericAgree_of_u0Family_affine (u0Family_of_kind ha rfl)
  · exact u0EdgeQuad_genericAgree 1 (-1) 1 one_ne_zero (neg_ne_zero.mpr one_ne_zero)
  · exact (genericAgree_binomialPoly_iff i ha.2).mpr ha.1
  · exact genericAgree_sBKPγ ha

theorem genericAgree_of_irrList [IsAlgClosed K] [CharZero K] {R : MvPolynomial (Fin 8) K}
    (h : IrrList R) : GenericAgree (evalP R) := by
  obtain ⟨a, ha, rfl⟩ := h
  exact genericAgree_irrPoly ha

/-- **Inputs for `IrrList`**: `list_ga` is discharged; the four completeness fields stay named
hypotheses. -/
theorem irrFullInputs_irrList [IsAlgClosed K] [CharZero K]
    (thm5 : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → RegJet R → IrrList R)
    (thm12 : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → LevelReg R → IrrList R)
    (conjS : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → TypeAlpha R → IrrList R)
    (residual : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → ¬ RegJet R → ¬ LevelReg R → ¬ TypeAlpha R → IrrList R) :
    IrrFullInputs (IrrList (K := K)) :=
  ⟨fun _ h ↦ genericAgree_of_irrList h, thm5, thm12, conjS, residual⟩

/-! ## The whole list -/

/-- `O2List IrrList` is the union of the guarded list and `IrrList`. -/
theorem o2List_irrList_iff {R : MvPolynomial (Fin 8) K} :
    O2List IrrList R ↔ GuardList R ∨ IrrList R := by
  constructor
  · rintro ⟨hR, hg | ⟨-, -, hL⟩⟩
    · exact Or.inl ⟨hR, hg⟩
    · exact Or.inr hL
  · rintro (⟨hR, hg⟩ | hL)
    · exact ⟨hR, Or.inl hg⟩
    · have hf := irrFull_of_irrList hL
      exact ⟨polyMA_of_irrList hL, Or.inr ⟨hf.1, hf.2, hL⟩⟩

/-- **The explicit relation on `O2List IrrList`.** -/
def O2Rel (R R' : MvPolynomial (Fin 8) K) : Prop :=
  (GuardList R ∧ GuardList R' ∧ GuardRel R R') ∨ IrrPolyRel R R'

theorem irrList_of_irrPolyRel_left {R R' : MvPolynomial (Fin 8) K} (h : IrrPolyRel R R') :
    IrrList R := by
  obtain ⟨a, -, ha, -, rfl, -, -⟩ := h
  exact ⟨a, ha, rfl⟩

theorem irrList_of_irrPolyRel_right {R R' : MvPolynomial (Fin 8) K} (h : IrrPolyRel R R') :
    IrrList R' := by
  obtain ⟨-, b, -, hb, -, rfl, -⟩ := h
  exact ⟨b, hb, rfl⟩

/-- **`SeparationInputs` for the whole O2 list** (`K` algebraically closed of characteristic `0`),
conditional on `NonVertexPoleRich`. -/
theorem separationInputs_o2List [IsAlgClosed K] [CharZero K] (hPR : NonVertexPoleRich K) :
    SeparationInputs (O2List (IrrList (K := K))) U0DeclEquiv O2Rel := by
  have : Infinite K := IsAlgClosed.instInfinite
  intro R R' hR hR'
  rw [o2List_irrList_iff] at hR hR'
  rcases hR with hg | hi <;> rcases hR' with hg' | hi'
  · rw [separationInputs_guard hPR R R' hg hg']
    refine ⟨fun h ↦ Or.inl ⟨hg, hg', h⟩, ?_⟩
    rintro (⟨-, -, h⟩ | h)
    · exact h
    · exact absurd (irrFull_of_irrList (irrList_of_irrPolyRel_left h)) (not_irrFull_of_guardedNF hg.2)
  · refine ⟨fun h ↦ absurd h (not_u0DeclEquiv_guardedNF_irrFull hg.1 hg.2
      (polyMA_of_irrList hi') (irrFull_of_irrList hi')), ?_⟩
    rintro (⟨-, hg'', -⟩ | h)
    · exact absurd (irrFull_of_irrList hi') (not_irrFull_of_guardedNF hg''.2)
    · exact absurd (irrFull_of_irrList (irrList_of_irrPolyRel_left h)) (not_irrFull_of_guardedNF hg.2)
  · refine ⟨fun h ↦ absurd (Relation.EqvGen.symm _ _ h) (not_u0DeclEquiv_guardedNF_irrFull hg'.1
      hg'.2 (polyMA_of_irrList hi) (irrFull_of_irrList hi)), ?_⟩
    rintro (⟨hg'', -, -⟩ | h)
    · exact absurd (irrFull_of_irrList hi) (not_irrFull_of_guardedNF hg''.2)
    · exact absurd (irrFull_of_irrList (irrList_of_irrPolyRel_right h))
        (not_irrFull_of_guardedNF hg'.2)
  · rw [separationInputs_irr R R' hi hi']
    refine ⟨Or.inr, ?_⟩
    rintro (⟨hg, -, -⟩ | h)
    · exact absurd (irrFull_of_irrList hi) (not_irrFull_of_guardedNF hg.2)
    · exact h

/-- **O2-decl for `O2List IrrList`** (`K` algebraically closed of characteristic `0`): coverage,
sufficiency and separation with the explicit relation `O2Rel`. Hypotheses: the four completeness
inputs of the irreducible full-support sector and `NonVertexPoleRich`. -/
theorem o2_main_decl_irrList [IsAlgClosed K] [CharZero K]
    (thm5 : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → RegJet R → IrrList R)
    (thm12 : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → LevelReg R → IrrList R)
    (conjS : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → TypeAlpha R → IrrList R)
    (residual : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → ¬ RegJet R → ¬ LevelReg R → ¬ TypeAlpha R → IrrList R)
    (hPR : NonVertexPoleRich K) :
    (∀ P : MvPolynomial (Fin 8) K, PolyMA P →
      (GenericAgree (evalP P) ↔ ∃ R, O2List (IrrList (K := K)) R ∧ U0DeclEquiv (evalP P) (evalP R))) ∧
    (∀ R, O2List (IrrList (K := K)) R → GenericAgree (evalP R)) ∧
    SeparationInputs (O2List (IrrList (K := K))) U0DeclEquiv O2Rel :=
  o2_main_decl_of_inputs (irrFullInputs_irrList thm5 thm12 conjS residual)
    (separationInputs_o2List hPR)

/-- **O2-decl for `O2List IrrList`, square strata only**: the same with `NonVertexPoleRich`
replaced by `SquarePoleRich` (the vertex and edge strata are proved). -/
theorem o2_main_decl_irrList_of_squares [IsAlgClosed K] [CharZero K]
    (thm5 : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → RegJet R → IrrList R)
    (thm12 : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → LevelReg R → IrrList R)
    (conjS : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → TypeAlpha R → IrrList R)
    (residual : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → ¬ RegJet R → ¬ LevelReg R → ¬ TypeAlpha R → IrrList R)
    (hsq : SquarePoleRich K) :
    (∀ P : MvPolynomial (Fin 8) K, PolyMA P →
      (GenericAgree (evalP P) ↔
        ∃ R, O2List (IrrList (K := K)) R ∧ U0DeclEquiv (evalP P) (evalP R))) ∧
    (∀ R, O2List (IrrList (K := K)) R → GenericAgree (evalP R)) ∧
    SeparationInputs (O2List (IrrList (K := K))) U0DeclEquiv O2Rel :=
  o2_main_decl_irrList thm5 thm12 conjS residual (nonVertexPoleRich_of_squares hsq)

end

end IntegrableSystems.CubeType.O2SepAssembly
