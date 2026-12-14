module

public import O2Statement

/-!
# Comparator challenge: Problem O2 (Unconditional Classification of Irreducible 3D Cube Rules)

Trusted statement of `O2Challenge.o2_irrClass_unconditional` (whose definitions live in
`O2Statement`, importing ONLY Mathlib), judged by `lake comparator`
(Lean + NanoDa + `con-ron`) against `Solution.lean`.
-/

@[expose] public section

namespace O2Challenge

open MvPolynomial

variable {K : Type*} [Field K]

theorem o2_irrClass_unconditional [IsAlgClosed K] [CharZero K] :
    ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → IrrClass R := by
  sorry

end O2Challenge
