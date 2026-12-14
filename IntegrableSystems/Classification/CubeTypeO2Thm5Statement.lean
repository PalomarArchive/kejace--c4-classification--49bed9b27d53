module

public import IntegrableSystems.Classification.CubeTypeO2GuardPoleSquare

/-!
# The `thm5` input of the O2 assembly: the literal form is false; the class form

Notes `docs/conjectures/o2-thm5-lean.md`.

The O2 assembly `O2GuardPoleSquare.o2_main_decl_irrList'` takes four completeness inputs of the
irreducible full-support sector in the form "`... → IrrList R`", where `IrrList R` says that `R`
is *literally* one of the normal forms `irrPoly a`. Jet-tower Theorem 5
(`docs/conjectures/o2-jet-tower.md` §6) classifies rules with a regular diagonal root only **up
to declared equivalence** (common translation, common Möbius map `M_s`, scalar). The literal form
is false:

* **`not_thm5_literal`**: the rule `2·(X₀ + … + X₇)` is multi-affine, irreducible, of full
  support, GA, has a regular diagonal root with all eight partial derivatives nonzero
  (`RegJet`), and is not in `IrrList` (it is declared equivalent to the representative
  `X₀ + … + X₇` and differs from it; separation `u0DeclEquiv_irrPoly_iff` leaves no other
  candidate). The same rule shows that `IrrFullInputs IrrList` is false
  (`not_irrFullInputs_irrList`), so `o2_main_decl_irrList'` has unsatisfiable hypotheses as
  stated.

The repair: the class `IrrClass R` (declared equivalent to a valid representative), which is
closed under declared equivalence.

* **`irrFullInputs_irrClass`**: the four completeness inputs in class form give
  `IrrFullInputs IrrClass` (`list_ga` from soundness of the declared relation).
* **`o2_main_decl_irrClass`**: coverage, sufficiency and separation for the list
  `O2List IrrList` (the same conclusion as `o2_main_decl_irrList'`), from the four inputs in
  class form. In this form `thm5` is jet-tower Theorem 5 as stated in the notes.

Not claimed: any of the four inputs, O2, BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm5Statement

open Function Finset MvPolynomial
open MixedContentGuard MixedSectorInvariant O2MainConditional O2GuardQuotient O2SepAssembly
  O2SepIrr O2IrrFullList O2SepLevelTwist O2GuardPoleSquare

noncomputable section

variable {K : Type*} [Field K]

/-! ## The literal form of `thm5` is false -/

/-- The representative `A_{1,1,1,1,0} = X₀ + … + X₇`. -/
def sumRep : IrrRep K := .hom (.affine 1 1 1)

theorem sumRep_valid : (sumRep : IrrRep K).Valid :=
  ⟨⟨one_ne_zero, one_ne_zero, one_ne_zero⟩, Or.inr (Or.inr rfl)⟩

/-- The counterexample `2·(X₀ + … + X₇)`. -/
def twoSum : MvPolynomial (Fin 8) K := C 2 * irrPoly (sumRep : IrrRep K)

theorem polyMA_twoSum : PolyMA (twoSum : MvPolynomial (Fin 8) K) := fun v ↦
  (degreeOf_C_mul_le _ v _).trans (polyMA_irrPoly _ v)

theorem eval_u0AffPoly_single0 (p q r : K) :
    eval (Pi.single 0 1) (u0AffPoly 1 p q r 0) = 1 := by
  simp [u0AffPoly]

theorem twoSum_eq : (twoSum : MvPolynomial (Fin 8) K) = C 2 * u0AffPoly 1 1 1 1 0 := rfl

theorem regJet_twoSum [CharZero K] : RegJet (twoSum : MvPolynomial (Fin 8) K) := by
  refine ⟨0, by simp [twoSum_eq, u0AffPoly], fun v ↦ ?_⟩
  rw [twoSum_eq]
  fin_cases v <;> simp [u0AffPoly, pderiv_X]

/-- **The literal form of `thm5` is false** (`K` algebraically closed of characteristic `0`):
`2·(X₀ + … + X₇)` satisfies every hypothesis and is not in `IrrList`. -/
theorem twoSum_counterexample [IsAlgClosed K] [CharZero K] :
    PolyMA (twoSum : MvPolynomial (Fin 8) K) ∧ Irreducible (twoSum : MvPolynomial (Fin 8) K) ∧
      (twoSum : MvPolynomial (Fin 8) K).vars = Finset.univ ∧
      GenericAgree (evalP (twoSum : MvPolynomial (Fin 8) K)) ∧
      RegJet (twoSum : MvPolynomial (Fin 8) K) ∧ ¬ IrrList (twoSum : MvPolynomial (Fin 8) K) := by
  have : Infinite K := IsAlgClosed.instInfinite
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hF := irrFull_irrPoly (sumRep_valid (K := K))
  have he : U0DeclEquiv (evalP (irrPoly (sumRep : IrrRep K))) (evalP twoSum) :=
    u0DeclEquiv_C_mul (polyMA_irrPoly _) h2
  refine ⟨polyMA_twoSum, ?_, ?_, ?_, regJet_twoSum, ?_⟩
  · have hu : IsUnit (C 2 : MvPolynomial (Fin 8) K) :=
      (isUnit_iff_ne_zero.mpr h2).map (C : K →+* MvPolynomial (Fin 8) K)
    exact (irreducible_isUnit_mul hu).mpr hF.1
  · rw [twoSum, vars_C_mul _ h2]; exact hF.2
  · exact (genericAgree_iff_of_u0DeclEquiv he).mp (genericAgree_irrPoly sumRep_valid)
  · rintro ⟨b, hb, hbe⟩
    have hrel : IrrRel sumRep b :=
      (u0DeclEquiv_irrPoly_iff sumRep_valid hb).mp (hbe ▸ he)
    rcases b with (⟨r⟩ | ⟨r⟩ | ⟨l, i⟩ | ⟨k, r⟩ | ⟨p, q, r⟩) | ⟨p, q, r⟩ | _ | ⟨i, κ⟩ | γ <;>
      simp only [sumRep, IrrRel, HomDeclRel] at hrel
    have h := congrArg (MvPolynomial.eval (Pi.single 0 1 : Fin 8 → K)) hbe
    rw [twoSum_eq, map_mul, eval_C, eval_u0AffPoly_single0] at h
    change _ = MvPolynomial.eval _ (u0AffPoly 1 p q r 0) at h
    rw [eval_u0AffPoly_single0] at h
    exact one_ne_zero (by linear_combination h : (1 : K) = 0)

/-- **`not_thm5_literal`**: the `thm5` hypothesis of `o2_main_decl_irrList'` is false. -/
theorem not_thm5_literal [IsAlgClosed K] [CharZero K] :
    ¬ ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → RegJet R → IrrList R := fun h ↦ by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := twoSum_counterexample (K := K)
  exact h6 (h _ h1 h2 h3 h4 h5)

/-- **`IrrFullInputs IrrList` is false**: no literal list of normal forms satisfies the
completeness fields, which require literal membership. -/
theorem not_irrFullInputs_irrList [IsAlgClosed K] [CharZero K] :
    ¬ IrrFullInputs (IrrList (K := K)) := fun h ↦
  not_thm5_literal (K := K) h.thm5

/-! ## The class form -/

/-- **The irreducible declared class**: declared equivalent to a valid representative. -/
def IrrClass (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ a : IrrRep K, a.Valid ∧ U0DeclEquiv (evalP R) (evalP (irrPoly a))

theorem irrClass_of_irrList {R : MvPolynomial (Fin 8) K} (h : IrrList R) : IrrClass R := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨a, ha, Relation.EqvGen.refl _⟩

theorem genericAgree_of_irrClass [IsAlgClosed K] [CharZero K] {R : MvPolynomial (Fin 8) K}
    (h : IrrClass R) : GenericAgree (evalP R) := by
  have : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨a, ha, he⟩ := h
  exact (genericAgree_iff_of_u0DeclEquiv he).mpr (genericAgree_irrPoly ha)

/-- The four completeness inputs in class form give `IrrFullInputs IrrClass`. -/
theorem irrFullInputs_irrClass [IsAlgClosed K] [CharZero K]
    (thm5 : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → RegJet R → IrrClass R)
    (thm12 : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → LevelReg R → IrrClass R)
    (conjS : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → TypeAlpha R → IrrClass R)
    (residual : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → ¬ RegJet R → ¬ LevelReg R → ¬ TypeAlpha R → IrrClass R) :
    IrrFullInputs (IrrClass (K := K)) :=
  ⟨fun _ h ↦ genericAgree_of_irrClass h, thm5, thm12, conjS, residual⟩

/-- **O2-decl for `O2List IrrList`, inputs in class form** (`K` algebraically closed of
characteristic `0`): coverage, sufficiency, and separation with the explicit relation `O2Rel`.
The hypotheses are the four completeness inputs of the irreducible full-support sector, each
concluding `IrrClass R` (declared equivalence to a list member); `thm5` is then jet-tower
Theorem 5 as stated. -/
theorem o2_main_decl_irrClass [IsAlgClosed K] [CharZero K]
    (thm5 : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → RegJet R → IrrClass R)
    (thm12 : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → LevelReg R → IrrClass R)
    (conjS : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → TypeAlpha R → IrrClass R)
    (residual : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → ¬ RegJet R → ¬ LevelReg R → ¬ TypeAlpha R → IrrClass R) :
    (∀ P : MvPolynomial (Fin 8) K, PolyMA P →
      (GenericAgree (evalP P) ↔
        ∃ R, O2List (IrrList (K := K)) R ∧ U0DeclEquiv (evalP P) (evalP R))) ∧
    (∀ R, O2List (IrrList (K := K)) R → GenericAgree (evalP R)) ∧
    SeparationInputs (O2List (IrrList (K := K))) U0DeclEquiv O2Rel := by
  have : Infinite K := IsAlgClosed.instInfinite
  have hcov := (o2_cover_decl_of_inputs (irrFullInputs_irrClass thm5 thm12 conjS residual)).1
  have hga : ∀ R, O2List (IrrList (K := K)) R → GenericAgree (evalP R) := fun R hR ↦ by
    rcases o2List_irrList_iff.mp hR with ⟨hP, hg⟩ | hL
    · exact genericAgree_of_guardedNF hP hg
    · exact genericAgree_of_irrList hL
  refine ⟨fun P hP ↦ ⟨fun hG ↦ ?_, ?_⟩, hga, separationInputs_o2List'⟩
  · obtain ⟨R, ⟨hR, hR'⟩, he⟩ := (hcov P hP).mp hG
    rcases hR' with hg | ⟨-, -, a, ha, he'⟩
    · exact ⟨R, ⟨hR, Or.inl hg⟩, he⟩
    · exact ⟨irrPoly a, o2List_irrList_iff.mpr (Or.inr ⟨a, ha, rfl⟩), Relation.EqvGen.trans _ _ _ he he'⟩
  · rintro ⟨R, hR, he⟩
    exact (genericAgree_iff_of_u0DeclEquiv he).mpr (hga R hR)

end

end IntegrableSystems.CubeType.O2Thm5Statement
