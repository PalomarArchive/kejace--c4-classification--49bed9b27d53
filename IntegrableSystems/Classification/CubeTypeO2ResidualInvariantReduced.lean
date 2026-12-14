module

public import IntegrableSystems.Classification.CubeTypeO2ResidualHessian
public import IntegrableSystems.Classification.CubeTypeO2ResidualCovectorsDirect
public import IntegrableSystems.Classification.CubeTypeO2ResidualInvariantJFamily

/-!
# Paper Proposition 37.1 for every `O2ResidualHessian.ReducedShape`

Closes Proposition 37.1 of `docs/conjectures/o2-rds-astra.md` for every non-excluded Hessian
`(a, b, c, d)` over any characteristic-zero field `L`, directly via
`O2ResidualCovectorsDirect.dominant_and_rigid`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ResidualInvariantReduced

open Function MvPolynomial
open IntegrableSystems.CubeType.O2ResidualHessian
open IntegrableSystems.CubeType.O2ResidualWeighted
open IntegrableSystems.CubeType.O2ResidualInvariant
open IntegrableSystems.CubeType.O2ResidualInvariantJFamily

noncomputable section

variable {L : Type*} [Field L]

/-! ## 1. Projective scaling of `hessianN` and `hessianW` -/

private theorem hessianN_mul (μ a b c d : L) (u v w E F H : MvPolynomial (Fin 10) L) :
    hessianN (μ * a) (μ * b) (μ * c) (μ * d) u v w E F H =
      C μ * hessianN a b c d u v w E F H := by
  unfold hessianN
  simp only [map_mul]
  ring

/-- Multiplying the Hessian coefficients `(a, b, c, d)` by a common scalar `μ` multiplies the
last three (quadratic) outputs of `hessianW` by `C μ` and leaves the first four linear outputs
unchanged. -/
theorem hessianW_mul_eq_scaleTail3 (μ a b c d : L) :
    hessianW (μ * a) (μ * b) (μ * c) (μ * d) = scaleTail3 μ (hessianW a b c d) := by
  funext l i
  fin_cases l <;> fin_cases i <;>
    simp [hessianW, scaleTail3, hessianN_mul]

private theorem not_singletonFactor_of_reducedShape {a b c d : L} (h : ReducedShape a b c d) :
    ¬ O2ResidualCovectorsDirect.SingletonFactor a b c d := by
  intro hs
  rcases h with
    ⟨hb, ha, hc, hbd⟩ |
    ⟨ha, hb, hc, hd⟩ |
    ⟨ha, hb, hc, hd⟩ |
    ⟨hb, ha, hc, hd⟩ |
    ⟨hb, ha, hc, hd⟩
  · rcases hs with ⟨_, h0⟩ | ⟨h0, _⟩ | ⟨_, h0⟩
    · exact hb h0
    · exact hb (hc ▸ h0)
    · exact hbd h0
  · rcases hs with ⟨h0, _⟩ | ⟨_, h0⟩ | ⟨h0, _⟩
    · exact ha h0
    · exact ha (neg_eq_zero.mp (hd ▸ h0))
    · exact ha (by simpa [hc] using h0)
  · rcases hs with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0⟩
    · exact ha h0
    · exact ha (neg_eq_zero.mp (hc ▸ h0))
    · exact ha (by simpa [hb, hd] using h0)
  · rcases hs with ⟨_, h0⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
    · exact hb h0
    · exact hb (hc ▸ h0)
    · exact hb (by simpa [ha, hc] using h0)
  · rcases hs with ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨h0, _⟩
    · exact hb h0
    · exact hb (neg_eq_zero.mp (hd ▸ h0))
    · exact hb (neg_eq_zero.mp (by simpa [ha, hc] using h0))

/-! ## 2. Proposition 37.1 for every `ReducedShape` (and `FlatnessCubicsZero ∧ ¬ ExcludedShape`) -/

variable [CharZero L]

/-- **Proposition 37.1 (dominance)**: for every characteristic-zero field `L` and every
`(a, b, c, d)` satisfying `O2ResidualHessian.ReducedShape a b c d`, all four weighted upper maps
`hessianW a b c d l` (`l : Fin 4`) are dominant (`aeval` injective). -/
theorem hessianW_dominant_of_reducedShape {a b c d : L} (h : ReducedShape a b c d) (l : Fin 4) :
    Function.Injective
      (aeval (hessianW a b c d l) : MvPolynomial (Fin 7) L →ₐ[L] MvPolynomial (Fin 10) L) :=
  (O2ResidualCovectorsDirect.dominant_and_rigid (not_singletonFactor_of_reducedShape h)).1 l

/-- **Proposition 37.1 (common rational invariant rigidity)**: for every characteristic-zero field
`L` and every `(a, b, c, d)` satisfying `O2ResidualHessian.ReducedShape a b c d`, the four ordered
weighted upper maps `hessianW a b c d` satisfy `CommonRatInvariantRigidFrac`. -/
theorem hessianW_commonRatInvariantRigidFrac_of_reducedShape {a b c d : L}
    (h : ReducedShape a b c d) :
    CommonRatInvariantRigidFrac (L := L) (hessianW a b c d) :=
  (O2ResidualCovectorsDirect.dominant_and_rigid (not_singletonFactor_of_reducedShape h)).2

/-- Dominance under `FlatnessCubicsZero` and the explicit rule-level exclusion
`¬ ExcludedShape a b c d`. -/
theorem hessianW_dominant_of_flatnessCubicsZero {a b c d : L}
    (hcub : FlatnessCubicsZero a b c d) (hnex : ¬ ExcludedShape a b c d) (l : Fin 4) :
    Function.Injective
      (aeval (hessianW a b c d l) : MvPolynomial (Fin 7) L →ₐ[L] MvPolynomial (Fin 10) L) :=
  hessianW_dominant_of_reducedShape ((excluded_or_reduced_of_cubics hcub).resolve_left hnex) l

/-- Common rational invariant rigidity under `FlatnessCubicsZero` and the explicit rule-level
exclusion `¬ ExcludedShape a b c d`. -/
theorem hessianW_commonRatInvariantRigidFrac_of_flatnessCubicsZero {a b c d : L}
    (hcub : FlatnessCubicsZero a b c d) (hnex : ¬ ExcludedShape a b c d) :
    CommonRatInvariantRigidFrac (L := L) (hessianW a b c d) :=
  hessianW_commonRatInvariantRigidFrac_of_reducedShape
    ((excluded_or_reduced_of_cubics hcub).resolve_left hnex)

/-- Direct specialization of Theorem 38.1 (`O2ResidualWeighted.exists_eq_C_mul_of_weightedCross`)
to any `ReducedShape a b c d`. -/
theorem hessianW_weighted_proportional_of_reducedShape {a b c d : L}
    (h : ReducedShape a b c d)
    {w : Fin 7 → ℕ} {U : Fin 4 → Fin 7 → PowerSeries (MvPolynomial (Fin 10) L)}
    (hU : ∀ l, HasWeightedLead w (hessianW a b c d l) (U l))
    {A B : MvPolynomial (Fin 7) L} (hA : A ≠ 0) (hB : B ≠ 0)
    (hcross : ∀ l m : Fin 4, aeval (U l) A * aeval (U m) B = aeval (U m) A * aeval (U l) B) :
    ∃ c : L, c ≠ 0 ∧ B = C c * A :=
  exists_eq_C_mul_of_weightedCross hU (hessianW_dominant_of_reducedShape h)
    (hessianW_commonRatInvariantRigidFrac_of_reducedShape h) hA hB hcross

/-- Direct specialization of Theorem 38.1 under `FlatnessCubicsZero` and `¬ ExcludedShape`. -/
theorem hessianW_weighted_proportional_of_flatnessCubicsZero {a b c d : L}
    (hcub : FlatnessCubicsZero a b c d) (hnex : ¬ ExcludedShape a b c d)
    {w : Fin 7 → ℕ} {U : Fin 4 → Fin 7 → PowerSeries (MvPolynomial (Fin 10) L)}
    (hU : ∀ l, HasWeightedLead w (hessianW a b c d l) (U l))
    {A B : MvPolynomial (Fin 7) L} (hA : A ≠ 0) (hB : B ≠ 0)
    (hcross : ∀ l m : Fin 4, aeval (U l) A * aeval (U m) B = aeval (U m) A * aeval (U l) B) :
    ∃ c : L, c ≠ 0 ∧ B = C c * A :=
  hessianW_weighted_proportional_of_reducedShape
    ((excluded_or_reduced_of_cubics hcub).resolve_left hnex) hU hA hB hcross

end

end IntegrableSystems.CubeType.O2ResidualInvariantReduced
