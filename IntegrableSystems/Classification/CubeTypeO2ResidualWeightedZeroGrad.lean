module

public import IntegrableSystems.Classification.CubeTypeO2ResidualWeightedCovectors
public import IntegrableSystems.Classification.CubeTypeO2ResidualCovectorsDirect

/-!
# Constant-exit zero-gradient exclusion without singular-fibre flatness

The generic quadratic jet lies outside all three singleton-factor planes,
by the rule-level difference-factor exclusions. Universal Hessian rigidity
(`O2ResidualCovectorsDirect.dominant_and_rigid`) then closes the actual
weighted cross obstruction. No four-cubic condition or singular-fibre flatness
assumption is required.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ResidualWeightedZeroGrad
open MvPolynomial O2ResidualWeightedNormal O2ResidualWeightedFactors
open O2ResidualWeightedCovectors O2ResidualCovectorsDirect O2ConjSInfra
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

theorem false_of_goodRule_constantExit_zeroGrad
    {R : MvPolynomial (Fin 8) K} (hR : O2ConjS2.GoodRule R)
    {y₀ : K} (hLP : HasLowerPivotNonzero R)
    (hUp : HasDoublySingularUpperPivot R y₀)
    (hZG : HasConstantExitZeroGrad R y₀) : False := by
  obtain ⟨F₀,hMA,hF₀⟩ := exists_w2Poly3_of_constantExit_zeroGrad hR.1 hZG
  have : CharZero (RatFn (Fin 3) K) :=
    charZero_of_injective_algebraMap (algebraMap K (RatFn (Fin 3) K)).injective
  have hnd := noSingletonDiffFactor_of_goodRule hR y₀
  have hn : ¬ SingletonFactor (genCoeff (F₀ 0 0)) (genCoeff (F₀ 0 1))
      (genCoeff (F₀ 1 0)) (genCoeff (F₀ 1 1)) := by
    intro h
    rcases h with ⟨ha,hb⟩ | ⟨hc,hd⟩ | ⟨hac,hbd⟩
    · exact hnd.2.2 (dvd_X2_sub_X3_of_a_b_eq_zero hF₀ ha hb)
    · exact hnd.2.1 (dvd_X1_sub_X3_of_c_d_eq_zero hF₀ hc hd)
    · exact hnd.1 (dvd_X1_sub_X2_of_ac_bd_eq_zero hMA hF₀ hac hbd)
  obtain ⟨hdom,hrigid⟩ := O2ResidualCovectorsDirect.dominant_and_rigid hn
  obtain ⟨h0,h1,h2⟩ := lowerJetPoly_homogeneousComponent_of_w2Poly3 hF₀
  exact false_of_constantExit_zeroGrad_hessianN6_dominant_rigid
    hR.1 hR.2.1 (hR.2.2.1 ▸ Finset.mem_univ 7) hR.2.2.2
    (eval_lowerLevel7_pivot7Free_ne_zero hR.1 hLP)
    (eval_upperLevel7_pivot7Free_eq_zero hUp) h0 h1 h2 hdom hrigid

end
end IntegrableSystems.CubeType.O2ResidualWeightedZeroGrad
