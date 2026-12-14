module

public import IntegrableSystems.Classification.CubeTypeO2ResidualR84
public import IntegrableSystems.Classification.CubeTypeO2ResidualRRegUnconditional
public import IntegrableSystems.Classification.CubeTypeO2ResidualD1DirectCollapse
public import IntegrableSystems.Classification.CubeTypeO2ResidualD2Complement
public import IntegrableSystems.Classification.CubeTypeO2ResidualD2Const00Bridge
public import IntegrableSystems.Classification.CubeTypeO2ResidualWeightedComplete

/-!
# Final Assembly Bridge for `O2Residual.RDs` and `residual`

Combines all already-verified unconditional components:
* `O2ResidualR84.r84 : O2Residual.R84`
* `O2ResidualRReg.rreg_unconditional : O2Residual.RReg`
* `O2ResidualD1Direct.nonbinaryExitExcluded : O2ResidualD1Reduction.D1NonbinaryExitExcluded K`
* `O2ResidualD2Complement.exists_normal_frame_d1_or_d2const00`
* `O2ResidualD2Const00Bridge.exists_constantExit_data_of_d2Const00Shape`
* `O2ResidualWeightedComplete.false_of_goodRule_constantExit` (incorporating
  `O2ResidualWeightedBetaAssembly` and `O2ResidualWeightedZeroGrad`)

to reduce both `O2Residual.RDs` and the exact `residual` input of
`O2ConjSInput.o2_main_decl_of_leaves` to the two remaining branch theorems:
1. `D1BinaryAffineToAlternatingJet K` (binary D1 higher Taylor + pair-zero),
2. `D2MovingExcluded K` (nonconstant-exit D2 exclusion, Theorem 18.3).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ResidualRDsBridge

open MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2Thm5Statement
open IntegrableSystems.CubeType.O2Residual
open IntegrableSystems.CubeType.O2ResidualR84
open IntegrableSystems.CubeType.O2ResidualRReg
open IntegrableSystems.CubeType.O2ResidualFrame
open IntegrableSystems.CubeType.O2ResidualD1Reduction
open IntegrableSystems.CubeType.O2ResidualD1Direct
open IntegrableSystems.CubeType.O2ResidualD2Complement
open IntegrableSystems.CubeType.O2ResidualD2Const00Bridge
open IntegrableSystems.CubeType.O2ResidualWeightedComplete
open IntegrableSystems.CubeType.O2ConjS2
open IntegrableSystems.CubeType.CornerReversal

noncomputable section

variable {K : Type*} [Field K]

/-- **Complete `O2Residual.RDs` assembly** from the two remaining branch exclusions
(binary D1 and nonconstant D2). Constant-exit D2, nonbinary D1, and RReg are all unconditional. -/
theorem rds_of_branches [CharZero K] [IsAlgClosed K]
    (hBin : D1BinaryAffineToAlternatingJet K)
    (hMov : D2MovingExcluded K) :
    O2Residual.RDs (K := K) := by
  intro R hPM hIrr hvars hGA hsp hnTA _hnR _hnRev
  have : Infinite K := IsAlgClosed.instInfinite
  have hGood : GoodRule R := ⟨hPM, hIrr, hvars, hGA⟩
  obtain ⟨g, hg, hR', _hirr, hcase⟩ :=
    exists_normal_frame_d1_or_d2const00 hMov hGood hsp hnTA
  exfalso
  rcases hcase with ⟨S₀, c₀, ς₂, hfac, hS₀, hS₀_d0, hc₀, hc₀_d2, hς₂_ne,
      hassoc, hc₀_d0, hc₀_d1, _, hς0, hς1⟩ | h00
  · have hsp' : SplitLevel (cubePull R (fun _ ↦ g)) := splitLevel_cubePull_const hGood.1 hg hsp
    have hnR' : ¬ LevelDatumReg (cubePull R (fun _ ↦ g)) :=
      rreg_unconditional _ hR'.1 hR'.2.1 hR'.2.2.1 hR'.2.2.2 hsp'
    have hrevGA' : GenericAgree (evalP (revPoly (cubePull R (fun _ ↦ g)))) :=
      (genericAgree_revPoly_iff hR'.2.1 hR'.1 hR'.2.2.1).mpr hR'.2.2.2
    have hnRev' : ¬ LevelDatumReg (revPoly (cubePull R (fun _ ↦ g))) :=
      rreg_unconditional _ (polyMA_revPoly hR'.1) (irreducible_revPoly hR'.2.1)
        (vars_revPoly_eq_univ hR'.2.2.1) hrevGA' ((splitLevel_revPoly_iff _).mpr hsp')
    exact d1_shape_false_of_bridges nonbinaryExitExcluded hBin hR' hsp' hnR' hnRev' hfac
      hS₀ hS₀_d0 hc₀ hc₀_d0 hc₀_d1 hc₀_d2 hς₂_ne hassoc hς0 hς1
  · obtain ⟨y₀, hLP, hUp, hCE⟩ := exists_constantExit_data_of_d2Const00Shape hR'.1 h00
    exact false_of_goodRule_constantExit hR' hLP hUp hCE

/-- **Exact `residual` assembly** matching the `residual` hypothesis of
`O2ConjSInput.o2_main_decl_of_leaves`. -/
theorem residual_of_branches [CharZero K] [IsAlgClosed K]
    (hBin : D1BinaryAffineToAlternatingJet K)
    (hMov : D2MovingExcluded K) :
    ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → ¬ RegJet R → ¬ LevelReg R → ¬ TypeAlpha R → IrrClass R :=
  have : Infinite K := IsAlgClosed.instInfinite
  O2Residual.residual_of_R84_split O2ResidualR84.r84
    (O2Residual.residualSplit_of_reg_ds O2ResidualRReg.rreg_unconditional
      (rds_of_branches hBin hMov))

end
end IntegrableSystems.CubeType.O2ResidualRDsBridge
