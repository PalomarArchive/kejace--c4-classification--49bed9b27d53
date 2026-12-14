module

public import IntegrableSystems.Classification.CubeTypeO2ResidualInvariantJacobianRank
public import IntegrableSystems.Classification.CubeTypeO2ResidualInvariantJFamilyCert
public import IntegrableSystems.Classification.CubeTypeO2ResidualInvariantJ

/-!
# Parameter-uniform rigidity for the `J` Hessian family `K = (-1, 1; 1, t)` (`t ≠ -1`)

Notes: `docs/conjectures/o2-rds-astra.md` §37.2–§37.3 (Proposition 37.1, `J` family).

## Main results

1. **Generic `J` family (`t ≠ 0`, `t ≠ -1`)**:
   * `hessianJFamily_mulVec_injective`: injectivity of `blockDiffMatrix (hessianW (-1) 1 1 t)` over
     `RatFn (Fin 10) L` from the kernel-checked `ℤ[t]` left inverse `liftTMat_mul_blockDiffMatrix_eval`.
   * `hessianJFamily_dominant`: dominance (`aeval` injectivity) of all four ordered maps
     `hessianW (-1) 1 1 t l` via `aeval_injective_of_blockDiffMatrix_leftInverse` (no parameter case
     splits on `7 × 7` minors).
   * `hessianJFamily_commonRatInvariantRigidFrac` and `hessianJFamily_weighted_proportional`.
2. **Parameter-uniform `J` family (`t ≠ -1`)**:
   * `hessianJUniform_dominant`, `hessianJUniform_commonRatInvariantRigidFrac`, and
     `hessianJUniform_weighted_proportional`, combining `t = 0` (`O2ResidualInvariantJ`) with
     `t ≠ 0, t ≠ -1`.
3. **Projective scaling of the last three outputs (`(P, Q, R) ↦ μ • (P, Q, R)`, `μ ≠ 0`)**:
   * `scaleTail3`, `hessianJUniform_scaleTail3_dominant`,
     `hessianJUniform_scaleTail3_commonRatInvariantRigidFrac`, and
     `hessianJUniform_scaleTail3_weighted_proportional`, supporting `ReducedShape` projective
     coefficients.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ResidualInvariantJFamily

open Function MvPolynomial
open IntegrableSystems.CubeType.O2ConjSInfra
open IntegrableSystems.CubeType.O2ResidualWeighted
open IntegrableSystems.CubeType.O2ResidualInvariant
open IntegrableSystems.CubeType.O2ResidualInvariantJ

noncomputable section

variable {L : Type*} [Field L] [CharZero L]

/-! ## 1. Generic `J` family (`t ≠ 0`, `t ≠ -1`) -/

private theorem certScalar_ne_zero {t : L} (ht0 : t ≠ 0) (ht1 : t ≠ -1) :
    (certDenom : L) * t * (t + 1) ≠ 0 := by
  have hD : (certDenom : L) ≠ 0 := by
    have hZ : certDenom ≠ 0 := by decide
    exact Int.cast_ne_zero.mpr hZ
  have ht1' : t + 1 ≠ 0 := fun h ↦ ht1 (eq_neg_of_add_eq_zero_left h)
  exact mul_ne_zero (mul_ne_zero hD ht0) ht1'

/-- For any characteristic-zero field `L` and `t ≠ 0, -1`, the `30 × 28` block difference matrix
`blockDiffMatrix (hessianW (-1 : L) 1 1 t)` is injective on covectors over `RatFn (Fin 10) L`. -/
theorem hessianJFamily_mulVec_injective {t : L} (ht0 : t ≠ 0) (ht1 : t ≠ -1) :
    Function.Injective
      (((blockDiffMatrix (hessianW (-1 : L) 1 1 t)).map
        (algebraMap (MvPolynomial (Fin 10) L) (RatFn (Fin 10) L))).mulVec) :=
  mulVec_injective_of_leftInverse_eval (blockDiffMatrix (hessianW (-1 : L) 1 1 t))
    (fun j ↦ (zStarInt j : L)) (liftTMat t) (certScalar_ne_zero ht0 ht1)
    (liftTMat_mul_blockDiffMatrix_eval t)

/-- For any characteristic-zero field `L` and `t ≠ 0, -1`, all four ordered maps
`hessianW (-1 : L) 1 1 t l` (`l : Fin 4`) are dominant (`aeval` injective). -/
theorem hessianJFamily_dominant {t : L} (ht0 : t ≠ 0) (ht1 : t ≠ -1) (l : Fin 4) :
    Function.Injective
      (aeval (hessianW (-1 : L) 1 1 t l) : MvPolynomial (Fin 7) L →ₐ[L] MvPolynomial (Fin 10) L) :=
  aeval_injective_of_blockDiffMatrix_leftInverse (hessianW (-1 : L) 1 1 t)
    (fun j ↦ (zStarInt j : L)) (liftTMat t) (certScalar_ne_zero ht0 ht1)
    (liftTMat_mul_blockDiffMatrix_eval t) l

/-- **Proposition 37.1 (generic `J` family, `t ≠ 0, -1`)**: over any characteristic-zero field `L`
and `t ≠ 0, -1`, `hessianW (-1 : L) 1 1 t` satisfies `CommonRatInvariantRigidFrac`. -/
theorem hessianJFamily_commonRatInvariantRigidFrac {t : L} (ht0 : t ≠ 0) (ht1 : t ≠ -1) :
    CommonRatInvariantRigidFrac (L := L) (hessianW (-1 : L) 1 1 t) :=
  commonRatInvariantRigidFrac_of_blockDiffMatrix_leftInverse (hessianW (-1 : L) 1 1 t)
    (fun j ↦ (zStarInt j : L)) (liftTMat t) (certScalar_ne_zero ht0 ht1)
    (liftTMat_mul_blockDiffMatrix_eval t)

/-- Direct specialization of Theorem 38.1 (`O2ResidualWeighted.exists_eq_C_mul_of_weightedCross`)
to the generic `J` family `K = (-1, 1; 1, t)` (`t ≠ 0, -1`). -/
theorem hessianJFamily_weighted_proportional {t : L} (ht0 : t ≠ 0) (ht1 : t ≠ -1)
    {w : Fin 7 → ℕ} {U : Fin 4 → Fin 7 → PowerSeries (MvPolynomial (Fin 10) L)}
    (hU : ∀ l, HasWeightedLead w (hessianW (-1 : L) 1 1 t l) (U l))
    {A B : MvPolynomial (Fin 7) L} (hA : A ≠ 0) (hB : B ≠ 0)
    (hcross : ∀ l m : Fin 4, aeval (U l) A * aeval (U m) B = aeval (U m) A * aeval (U l) B) :
    ∃ c : L, c ≠ 0 ∧ B = C c * A :=
  exists_eq_C_mul_of_weightedCross hU (hessianJFamily_dominant ht0 ht1)
    (hessianJFamily_commonRatInvariantRigidFrac ht0 ht1) hA hB hcross

/-! ## 2. Parameter-uniform `J` family (`t ≠ -1`, combining `t = 0` and `t ≠ 0`) -/

/-- **Uniform `J`-family dominance (`t ≠ -1`)**: for every characteristic-zero field `L` and
`t ≠ -1` (including `t = 0`), all four maps `hessianW (-1 : L) 1 1 t l` are dominant. -/
theorem hessianJUniform_dominant {t : L} (ht1 : t ≠ -1) (l : Fin 4) :
    Function.Injective
      (aeval (hessianW (-1 : L) 1 1 t l) : MvPolynomial (Fin 7) L →ₐ[L] MvPolynomial (Fin 10) L) := by
  by_cases ht0 : t = 0
  · subst ht0
    exact hessianJ_dominant l
  · exact hessianJFamily_dominant ht0 ht1 l

/-- **Uniform `J`-family rigidity (`t ≠ -1`)**: for every characteristic-zero field `L` and
`t ≠ -1` (including `t = 0`), `hessianW (-1 : L) 1 1 t` satisfies `CommonRatInvariantRigidFrac`. -/
theorem hessianJUniform_commonRatInvariantRigidFrac {t : L} (ht1 : t ≠ -1) :
    CommonRatInvariantRigidFrac (L := L) (hessianW (-1 : L) 1 1 t) := by
  by_cases ht0 : t = 0
  · subst ht0
    exact hessianJ_commonRatInvariantRigidFrac
  · exact hessianJFamily_commonRatInvariantRigidFrac ht0 ht1

/-- Direct specialization of Theorem 38.1 to the full `J` family `t ≠ -1`. -/
theorem hessianJUniform_weighted_proportional {t : L} (ht1 : t ≠ -1)
    {w : Fin 7 → ℕ} {U : Fin 4 → Fin 7 → PowerSeries (MvPolynomial (Fin 10) L)}
    (hU : ∀ l, HasWeightedLead w (hessianW (-1 : L) 1 1 t l) (U l))
    {A B : MvPolynomial (Fin 7) L} (hA : A ≠ 0) (hB : B ≠ 0)
    (hcross : ∀ l m : Fin 4, aeval (U l) A * aeval (U m) B = aeval (U m) A * aeval (U l) B) :
    ∃ c : L, c ≠ 0 ∧ B = C c * A :=
  exists_eq_C_mul_of_weightedCross hU (hessianJUniform_dominant ht1)
    (hessianJUniform_commonRatInvariantRigidFrac ht1) hA hB hcross

/-! ## 3. Nonzero common scaling of the last three output coordinates -/

/-- Scales the last three output coordinates `(4, 5, 6)` of a 7-output polynomial map by `μ`,
leaving the first four linear coordinates `(0, 1, 2, 3)` unchanged. -/
def scaleTail3 {R : Type*} [CommRing R] (μ : R)
    (W : Fin 4 → Fin 7 → MvPolynomial (Fin 10) R) :
    Fin 4 → Fin 7 → MvPolynomial (Fin 10) R :=
  fun l i ↦ if i.val < 4 then W l i else C μ * W l i

private theorem scaleTail3_eq_diag {R : Type*} [CommRing R] (μ : R)
    (W : Fin 4 → Fin 7 → MvPolynomial (Fin 10) R) :
    scaleTail3 μ W = fun l i ↦ C ((![1, 1, 1, 1, μ, μ, μ] : Fin 7 → R) i) * W l i := by
  funext l i
  fin_cases i <;> simp [scaleTail3]

private theorem tail3_scale_ne_zero {μ : L} (hμ : μ ≠ 0) :
    ∀ i : Fin 7, (![1, 1, 1, 1, μ, μ, μ] : Fin 7 → L) i ≠ 0 := fun i ↦ by
  fin_cases i <;> simp [hμ]

/-- Uniform `J`-family dominance under any nonzero common scaling `μ ≠ 0` of the last three
output coordinates (`t ≠ -1`). -/
theorem hessianJUniform_scaleTail3_dominant {t μ : L} (ht1 : t ≠ -1) (hμ : μ ≠ 0) (l : Fin 4) :
    Function.Injective
      (aeval (scaleTail3 μ (hessianW (-1 : L) 1 1 t) l) :
        MvPolynomial (Fin 7) L →ₐ[L] MvPolynomial (Fin 10) L) := by
  rw [scaleTail3_eq_diag]
  exact aeval_injective_of_scale (hessianW (-1 : L) 1 1 t l) ![1, 1, 1, 1, μ, μ, μ]
    (tail3_scale_ne_zero hμ) (hessianJUniform_dominant ht1 l)

/-- Uniform `J`-family `CommonRatInvariantRigidFrac` under any nonzero common scaling `μ ≠ 0` of
the last three output coordinates (`t ≠ -1`). -/
theorem hessianJUniform_scaleTail3_commonRatInvariantRigidFrac {t μ : L}
    (ht1 : t ≠ -1) (hμ : μ ≠ 0) :
    CommonRatInvariantRigidFrac (L := L) (scaleTail3 μ (hessianW (-1 : L) 1 1 t)) := by
  rw [scaleTail3_eq_diag]
  exact commonRatInvariantRigidFrac_of_scale (hessianW (-1 : L) 1 1 t) ![1, 1, 1, 1, μ, μ, μ]
    (tail3_scale_ne_zero hμ) (hessianJUniform_commonRatInvariantRigidFrac ht1)

/-- Weighted proportionality (Theorem 38.1) for the scaled `J` family `scaleTail3 μ (hessianW
(-1 : L) 1 1 t)` with `t ≠ -1` and `μ ≠ 0`. -/
theorem hessianJUniform_scaleTail3_weighted_proportional {t μ : L} (ht1 : t ≠ -1) (hμ : μ ≠ 0)
    {w : Fin 7 → ℕ} {U : Fin 4 → Fin 7 → PowerSeries (MvPolynomial (Fin 10) L)}
    (hU : ∀ l, HasWeightedLead w (scaleTail3 μ (hessianW (-1 : L) 1 1 t) l) (U l))
    {A B : MvPolynomial (Fin 7) L} (hA : A ≠ 0) (hB : B ≠ 0)
    (hcross : ∀ l m : Fin 4, aeval (U l) A * aeval (U m) B = aeval (U m) A * aeval (U l) B) :
    ∃ c : L, c ≠ 0 ∧ B = C c * A :=
  exists_eq_C_mul_of_weightedCross hU (hessianJUniform_scaleTail3_dominant ht1 hμ)
    (hessianJUniform_scaleTail3_commonRatInvariantRigidFrac ht1 hμ) hA hB hcross

end

end IntegrableSystems.CubeType.O2ResidualInvariantJFamily
