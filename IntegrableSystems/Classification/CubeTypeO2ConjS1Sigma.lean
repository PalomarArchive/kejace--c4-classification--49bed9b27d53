module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18
public import IntegrableSystems.Classification.CubeTypeN2SupportRules

/-!
# S1.8: the direction reversal `σ = Symmetry.gen 2` (O2F-83k = O2F-86t)

Ticket `docs/formalization/o2-conjS-S18-tickets.md` §2 (83k). In §§65–87 "the reversal" is
`σ = Symmetry.gen 2` (slots `1 ↔ 3`, `4 ↔ 6`), a GA symmetry that keeps the levels (`levelMap ∘ σ =
levelMap`) and the exit `ψ`.

* `lgrad_sum_one`, `lgrad_sum_two`: for type (α), `Σ_{v=1,2,3} lgrad R v = 0` and
  `Σ_{v=4,5,6} lgrad R v = 0` (the level directions are tangent to `Λ̃`).
* `ExitData.lam_sum_one`, `ExitData.lam_sum_two`: the same for `λ` (`λ₃ = −λ₁ − λ₂`,
  `λ₆ = −λ₄ − λ₅`).
* `lgrad_rename_gen_two`: `lgrad (σR) v = lgrad R (σ v)`; `ExitData.sigma`: the transported exit
  data (`λ′_v = λ_{σ v}`, same `eN`, `eD`).
* **`sigmaS18`**: `SigmaS18` holds.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS

noncomputable section

variable {K : Type*} [Field K]

/-! ## Chain rule for `rename` -/

theorem lgrad_sum_one {R : MvPolynomial (Fin 8) K} (h : TypeAlpha R) :
    lgrad R 1 + lgrad R 2 + lgrad R 3 = 0 := by
  have e := pderiv_rename_sum levelMap (1 : Fin 4) R
  rw [show rename levelMap R = 0 from h, map_zero, Fin.sum_univ_eight] at e
  simp [levelMap] at e
  simp only [lgrad]
  exact e.symm

theorem lgrad_sum_two {R : MvPolynomial (Fin 8) K} (h : TypeAlpha R) :
    lgrad R 4 + lgrad R 5 + lgrad R 6 = 0 := by
  have e := pderiv_rename_sum levelMap (2 : Fin 4) R
  rw [show rename levelMap R = 0 from h, map_zero, Fin.sum_univ_eight] at e
  simp [levelMap] at e
  simp only [lgrad]
  exact e.symm

/-- The factor `y·eD + eN` of the exit data is nonzero when `eD ≠ 0`. -/
theorem ExitData.factor_ne_zero {R : MvPolynomial (Fin 8) K} (E : ExitData R) (hD : E.eD ≠ 0) :
    (X 3 * rename Fin.castSucc E.eD + rename Fin.castSucc E.eN : MvPolynomial (Fin 4) K) ≠ 0 := by
  intro h
  have h3 := congrArg (pderiv 3) h
  have hc : ∀ q : MvPolynomial (Fin 3) K, pderiv (3 : Fin 4) (rename Fin.castSucc q) = 0 := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p i hp =>
      rw [map_mul, rename_X, Derivation.leibniz, hp,
        pderiv_X_of_ne (show i.castSucc ≠ (3 : Fin 4) from (Fin.castSucc_lt_last i).ne)]
      simp
  rw [map_add, Derivation.leibniz, hc, hc, pderiv_X_self, map_zero] at h3
  simp only [smul_eq_mul, mul_one, mul_zero, zero_add, add_zero] at h3
  exact hD ((rename_injective _ (Fin.castSucc_injective 3)) (by rw [h3, map_zero]))

theorem ExitData.lam_sum_one {R : MvPolynomial (Fin 8) K} (E : ExitData R) (hD : E.eD ≠ 0)
    (h : TypeAlpha R) : E.lam 1 + E.lam 2 + E.lam 3 = 0 := by
  have e := lgrad_sum_one h
  rw [E.grad, E.grad, E.grad, ← mul_add, ← mul_add, ← map_add, ← map_add] at e
  have := (mul_eq_zero.mp e).resolve_left (E.factor_ne_zero hD)
  exact (rename_injective _ (Fin.castSucc_injective 3)) (by rw [this, map_zero])

theorem ExitData.lam_sum_two {R : MvPolynomial (Fin 8) K} (E : ExitData R) (hD : E.eD ≠ 0)
    (h : TypeAlpha R) : E.lam 4 + E.lam 5 + E.lam 6 = 0 := by
  have e := lgrad_sum_two h
  rw [E.grad, E.grad, E.grad, ← mul_add, ← mul_add, ← map_add, ← map_add] at e
  have := (mul_eq_zero.mp e).resolve_left (E.factor_ne_zero hD)
  exact (rename_injective _ (Fin.castSucc_injective 3)) (by rw [this, map_zero])

/-! ## Transport under `σ` -/

local notation "σ₂" => Symmetry.gen 2

theorem gen_two_apply_apply (v : Fin 8) : σ₂ (σ₂ v) = v := by
  revert v; decide

theorem levelMap_comp_gen_two : levelMap ∘ (σ₂ : Fin 8 → Fin 8) = levelMap := by
  funext v; revert v; decide

theorem lgrad_rename_gen_two (R : MvPolynomial (Fin 8) K) (v : Fin 8) :
    lgrad (rename σ₂ R) v = lgrad R (σ₂ v) := by
  have e := pderiv_rename (Equiv.injective σ₂) (σ₂ v) R
  rw [gen_two_apply_apply] at e
  rw [lgrad, e, rename_rename, levelMap_comp_gen_two, lgrad]

theorem typeAlpha_rename_gen_two {R : MvPolynomial (Fin 8) K} (h : TypeAlpha R) :
    TypeAlpha (rename σ₂ R) := by
  rw [TypeAlpha, rename_rename, levelMap_comp_gen_two]; exact h

/-- The exit data of `σR`: `λ′_v = λ_{σ v}`, same `eN`, `eD`. -/
def ExitData.sigma {R : MvPolynomial (Fin 8) K} (E : ExitData R) : ExitData (rename σ₂ R) where
  eN := E.eN
  eD := E.eD
  lam := fun v ↦ E.lam (σ₂ v)
  cop := E.cop
  grad := fun v ↦ by rw [lgrad_rename_gen_two, E.grad]

/-- **O2F-83k. The direction reversal preserves the S1.8 setting.** -/
theorem sigmaS18 : SigmaS18 (K := K) := by
  intro R E m hS
  have hα : TypeAlpha R := hS.ord.1
  have hα' := typeAlpha_rename_gen_two hα
  have hma' : PolyMA (rename σ₂ R) := polyMA_rename_gen_two hS.ma
  refine ⟨E.sigma, ⟨hma', irreducible_rename_gen_two hS.irr, ?_, genericAgree_rename_gen_two hS.ga,
    ⟨hα', ?_⟩, ?_, hS.eD, ?_, hS.psi⟩, ?_, Iff.rfl, Iff.rfl⟩
  · ext j
    simp only [Finset.mem_univ, iff_true]
    rw [mem_vars_rename_gen_two_iff, hS.full]; exact Finset.mem_univ _
  · rw [inW2_iff_lgrad hma' hα']
    intro hall
    refine hS.ord.2 ((inW2_iff_lgrad hS.ma hα).mpr fun v ↦ ?_)
    have := hall (σ₂ v)
    rwa [lgrad_rename_gen_two, gen_two_apply_apply] at this
  · rintro ⟨h4, h5⟩
    rw [lgrad_rename_gen_two] at h4 h5
    refine hS.notC ⟨?_, h5⟩
    have e := lgrad_sum_two hα
    have h6 : lgrad R 6 = 0 := h4
    have h5' : lgrad R 5 = 0 := h5
    rw [h5', h6, add_zero, add_zero] at e
    exact e
  · intro v hv
    have hv' : σ₂ v ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)) := by
      revert v; decide
    exact hS.zup (σ₂ v) hv'
  · show (E.lam 3 = 0 ∧ E.lam 2 = 0) ↔ (E.lam 1 = 0 ∧ E.lam 2 = 0)
    have e := E.lam_sum_one hS.eD hα
    constructor
    · rintro ⟨h3, h2⟩; rw [h3, h2, add_zero, add_zero] at e; exact ⟨e, h2⟩
    · rintro ⟨h1, h2⟩; rw [h1, h2, zero_add, zero_add] at e; exact ⟨e, h2⟩

end

end IntegrableSystems.CubeType.O2ConjS1
