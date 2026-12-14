module

public import IntegrableSystems.Classification.CubeTypeO2Thm5ParamRigCore
public import IntegrableSystems.Classification.CubeTypeO2Thm5Statement

@[expose] public section
namespace IntegrableSystems.CubeType.O2Thm5ParamRig
open MvPolynomial O2Thm5Cases O2Thm5Normal O2Thm5Statement O2Thm5Family
noncomputable section
variable {K : Type*} [Field K]

/-- The candidates are in the form (N), given class membership for consistency. -/
theorem normN_candP [IsAlgClosed K] [CharZero K] {p q r μ q' : K} (hp : p ≠ 0) (hq : q ≠ 0)
    (hr : r ≠ 0) (hirr : IrrClass (candP (segreVec p q r) μ q')) :
    NormN (candP (segreVec p q r) μ q') p q r := by
  refine ⟨polyMA_candP _ _ _, genericAgree_of_irrClass hirr, ?_, ?_, hp, hq, hr⟩
  · rw [eval_zero_eq_cf (polyMA_candP _ _ _), cf_candP]
    simp (config := { decide := true }) [cfLin, qeC]
  · funext v
    rw [grad_zero_eq_coeff, ← cf, cf_candP]
    fin_cases v <;> simp (config := { decide := true }) [cfLin, qeC]

end
end IntegrableSystems.CubeType.O2Thm5ParamRig
