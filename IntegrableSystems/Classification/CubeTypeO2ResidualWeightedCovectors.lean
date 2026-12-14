module

public import IntegrableSystems.Classification.CubeTypeO2ResidualWeightedFactors
public import IntegrableSystems.Classification.CubeTypeO2ResidualCovectorsDirect

/-!
# Actual zero-gradient exclusions from covector certificates

This applies the formal cube-input construction directly to dominant, rigid
Hessian maps. The first generic chart forces a coefficient product to vanish
for every actual zero-gradient GoodRule with the displayed pivot hypotheses.
No singular-fibre flatness or four-cubic condition is assumed.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ResidualWeightedCovectors
open MvPolynomial O2ResidualPivot O2ResidualInvariant O2ResidualWeighted
open O2ResidualWeightedDivisor O2ResidualWeightedCube O2ResidualWeightedNormal
open O2ResidualInvariantReduced O2ResidualInvariantJFamily O2ConjSInfra
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem hessianW_dominant_mul {μ a b c d : L} (hμ : μ ≠ 0)
    (hdom : ∀ l, Function.Injective (aeval (hessianW a b c d l) :
      MvPolynomial (Fin 7) L →ₐ[L] MvPolynomial (Fin 10) L)) (l : Fin 4) :
    Function.Injective (aeval (hessianW (μ*a) (μ*b) (μ*c) (μ*d) l) :
      MvPolynomial (Fin 7) L →ₐ[L] MvPolynomial (Fin 10) L) := by
  rw [hessianW_mul_eq_scaleTail3]
  have heq : scaleTail3 μ (hessianW a b c d) l = fun i ↦
      C ((![1,1,1,1,μ,μ,μ] : Fin 7 → L) i) * hessianW a b c d l i := by
    funext i; fin_cases i <;> simp [scaleTail3]
  rw [heq]
  exact aeval_injective_of_scale _ _ (by intro i; fin_cases i <;> simp [hμ]) (hdom l)

theorem hessianW_rigid_mul {μ a b c d : L} (hμ : μ ≠ 0)
    (hrigid : CommonRatInvariantRigidFrac (L:=L) (hessianW a b c d)) :
    CommonRatInvariantRigidFrac (L:=L) (hessianW (μ*a) (μ*b) (μ*c) (μ*d)) := by
  rw [hessianW_mul_eq_scaleTail3]
  have heq : scaleTail3 μ (hessianW a b c d) = fun l i ↦
      C ((![1,1,1,1,μ,μ,μ] : Fin 7 → L) i) * hessianW a b c d l i := by
    funext l i; fin_cases i <;> simp [scaleTail3]
  rw [heq]
  exact commonRatInvariantRigidFrac_of_scale _ _
    (by intro i; fin_cases i <;> simp [hμ]) hrigid

theorem false_of_constantExit_zeroGrad_dominant_rigid [CharZero K] [CharZero L]
    {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (hIrr : Irreducible R)
    (h7 : (7 : Fin 8) ∈ R.vars) (hGA : GenericAgree (evalP R))
    {x p q y₀ a b c d : L}
    (ha₀ : eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) ≠ 0)
    (hUpZero : eval (upperLevel7 p q y₀) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) = 0)
    (hDeg0 : MvPolynomial.homogeneousComponent 0 (lowerJetPoly R x p q y₀) = 0)
    (hDeg1 : MvPolynomial.homogeneousComponent 1 (lowerJetPoly R x p q y₀) = 0)
    (hDeg2 : MvPolynomial.homogeneousComponent 2 (lowerJetPoly R x p q y₀) =
      C (-eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R))) *
        hessianN6 a b c d)
    (hdom : ∀ l, Function.Injective (aeval (hessianW a b c d l) :
      MvPolynomial (Fin 7) L →ₐ[L] MvPolynomial (Fin 10) L))
    (hrigid : CommonRatInvariantRigidFrac (L:=L) (hessianW a b c d)) : False := by
  have hzero : MvPolynomial.eval (0 : Fin 7 → L)
      (coefficientShift (upperLevel7 p q y₀) (pivot7Free R)) = 0 := by
    have hhom : (MvPolynomial.eval (0 : Fin 7 → L)).comp (coefficientShift (upperLevel7 p q y₀)) =
        (MvPolynomial.eval (upperLevel7 p q y₀)).comp (MvPolynomial.map (algebraMap K L)) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [coefficientShift, shiftHom]
      · intro i; simp [coefficientShift, shiftHom]
    rw [← RingHom.comp_apply, hhom, RingHom.comp_apply]
    exact hUpZero
  exact false_of_coefficientShift_weighted_pivot hR hIrr h7 (upperLevel7 p q y₀)
    (hasWeightedLead_upperInputSeries hR ha₀ hDeg0 hDeg1 hDeg2)
    hdom
    hrigid
    hzero (cross_upperInputSeries hR hGA ha₀ y₀)

theorem false_of_constantExit_zeroGrad_hessianN6_dominant_rigid [CharZero K] [CharZero L]
    {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (hIrr : Irreducible R)
    (h7 : (7 : Fin 8) ∈ R.vars) (hGA : GenericAgree (evalP R))
    {x p q y₀ a b c d : L}
    (ha₀ : eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) ≠ 0)
    (hUpZero : eval (upperLevel7 p q y₀) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) = 0)
    (hDeg0 : MvPolynomial.homogeneousComponent 0 (lowerJetPoly R x p q y₀) = 0)
    (hDeg1 : MvPolynomial.homogeneousComponent 1 (lowerJetPoly R x p q y₀) = 0)
    (hDeg2 : MvPolynomial.homogeneousComponent 2 (lowerJetPoly R x p q y₀) = hessianN6 a b c d)
    (hdom : ∀ l, Function.Injective (aeval (hessianW a b c d l) :
      MvPolynomial (Fin 7) L →ₐ[L] MvPolynomial (Fin 10) L))
    (hrigid : CommonRatInvariantRigidFrac (L:=L) (hessianW a b c d)) : False := by
  set a₀ := eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R))
  set μ := (-a₀)⁻¹
  have hμ : μ ≠ 0 := inv_ne_zero (neg_ne_zero.mpr ha₀)
  have hDeg2' : MvPolynomial.homogeneousComponent 2 (lowerJetPoly R x p q y₀) =
      C (-a₀) * hessianN6 (μ * a) (μ * b) (μ * c) (μ * d) := by
    rw [hDeg2]
    unfold hessianN6
    simp only [map_mul]
    have hmul : C (-a₀) * C μ = (1 : MvPolynomial (Fin 6) L) := by
      rw [← map_mul, mul_inv_cancel₀ (neg_ne_zero.mpr ha₀), map_one]
    linear_combination -(C a * (X 0 - X 2) * (X 3 - X 5) + C b * (X 0 - X 2) * (X 4 - X 5) +
      C c * (X 1 - X 2) * (X 3 - X 5) + C d * (X 1 - X 2) * (X 4 - X 5)) * hmul
  exact false_of_constantExit_zeroGrad_dominant_rigid hR hIrr h7 hGA ha₀ hUpZero hDeg0 hDeg1 hDeg2'
    (hessianW_dominant_mul hμ hdom) (hessianW_rigid_mul hμ hrigid)

/-- The first generic-chart product must vanish at the actual generic quadratic jet. -/
theorem generic_coefficient_product_eq_zero [CharZero K]
    {R : MvPolynomial (Fin 8) K} (hR : O2ConjS2.GoodRule R)
    {y₀ : K} (hLP : HasLowerPivotNonzero R) (hUp : HasDoublySingularUpperPivot R y₀)
    {F₀ : Fin 2 → Fin 2 → MvPolynomial (Fin 3) K}
    (hF₀ : evalAtExit R y₀ = w2Poly3 F₀) :
    genCoeff (F₀ 0 0) * genCoeff (F₀ 0 1) *
      (genCoeff (F₀ 0 0) + genCoeff (F₀ 0 1)) *
      (genCoeff (F₀ 0 0) + genCoeff (F₀ 1 0)) = 0 := by
  by_contra hn
  have : CharZero (RatFn (Fin 3) K) :=
    charZero_of_injective_algebraMap (algebraMap K (RatFn (Fin 3) K)).injective
  obtain ⟨hdom,hrigid⟩ := O2ResidualCovectorsDirect.dominant_and_rigid_of_chart1 hn
  obtain ⟨h0,h1,h2⟩ := lowerJetPoly_homogeneousComponent_of_w2Poly3 hF₀
  exact false_of_constantExit_zeroGrad_hessianN6_dominant_rigid
    hR.1 hR.2.1 (hR.2.2.1 ▸ Finset.mem_univ 7) hR.2.2.2
    (eval_lowerLevel7_pivot7Free_ne_zero hR.1 hLP)
    (eval_upperLevel7_pivot7Free_eq_zero hUp) h0 h1 h2 hdom hrigid

end
end IntegrableSystems.CubeType.O2ResidualWeightedCovectors
