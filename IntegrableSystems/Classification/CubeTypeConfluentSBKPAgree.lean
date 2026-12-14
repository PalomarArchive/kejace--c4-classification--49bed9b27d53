module

public import IntegrableSystems.Classification.CubeTypeConfluentSBKPAgreeCore
import IntegrableSystems.Classification.CubeTypeConfluentSBKP
public import IntegrableSystems.Classification.CubeTypeSymmetry

@[expose] public section

namespace IntegrableSystems.CubeType.ConfluentSBKP

open Function MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-- **Generic agreement of the confluent Schwarzian BKP rule**, every `c`, characteristic `0`. -/
theorem genericAgree_sBKPc [CharZero K] (c : K) : GenericAgree (evalP (sBKPc c)) := by
  rw [evalP_sBKPc_eq_latShift two_ne_zero]
  exact genericAgree_latShift schwarzianBKP_multiAffine translInv_schwarzianBKP _
    Symmetry.genericAgree_schwarzianBKP

/-- **The cross identities of the confluent rule**: the regularity polynomial is nonzero and the
three cleared cross polynomials vanish identically (characteristic `0`). -/
theorem sBKPc_cross_identities [CharZero K] (c : K) :
    regPoly (evalP (sBKPc c)) ≠ 0 ∧ crossPoly (evalP (sBKPc c)) 0 1 = 0 ∧
      crossPoly (evalP (sBKPc c)) 0 2 = 0 ∧ crossPoly (evalP (sBKPc c)) 0 3 = 0 :=
  (genericAgree_iff (multiAffine_evalP (polyMA_sBKPc c))).mp (genericAgree_sBKPc c)

end

end IntegrableSystems.CubeType.ConfluentSBKP
