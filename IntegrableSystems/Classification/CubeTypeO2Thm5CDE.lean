module

public import IntegrableSystems.Classification.CubeTypeO2Thm5CaseC
public import IntegrableSystems.Classification.CubeTypeO2Thm5CaseD
public import IntegrableSystems.Classification.CubeTypeO2Thm5CaseE

/-!
# Theorem 5: the sign characters done; `thm5` from cases (a), (b)

Notes `docs/conjectures/o2-thm5-lean.md` §6.

**`thm5_input_of_caseA_caseB`** (`K` algebraically closed of characteristic `0`): the `thm5` input of
`O2Thm5Statement.o2_main_decl_irrClass` follows from `Thm5CaseA` and `Thm5CaseB` alone. Cases
(c), (d), (e) are proved (`thm5CaseC`, `thm5CaseD`, `thm5CaseE`). Not claimed: cases (a), (b),
O2, BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm5CDE

open O2MainConditional O2Thm5Cases O2Thm5Statement

/-- **`thm5` from cases (a), (b).** -/
theorem thm5_input_of_caseA_caseB {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (hA : Thm5CaseA (K := K)) (hB : Thm5CaseB (K := K)) :
    ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → RegJet R → IrrClass R := by
  have : Infinite K := IsAlgClosed.instInfinite
  exact thm5_input_of_cases hA hB O2Thm5CaseC.thm5CaseC O2Thm5CaseD.thm5CaseD
    O2Thm5CaseE.thm5CaseE

end IntegrableSystems.CubeType.O2Thm5CDE
