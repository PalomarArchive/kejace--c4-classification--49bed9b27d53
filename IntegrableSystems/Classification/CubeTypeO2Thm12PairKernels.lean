module

public import IntegrableSystems.Classification.CubeTypeO2Thm12PairCases
import IntegrableSystems.Classification.CubeTypeO2LaurentKernels
import IntegrableSystems.Classification.CubeTypeO2UniformQuarticBridge

/-!
# The compressed quadratic, cubic, and high-degree pair kernels

The Laurent certificates give the two quadratic kernels and the generic cubic
kernel. Uniform quartic rigidity supplies every degree from four through eight.
`thm12_input_of_BCDE` assembles these kernels with the four remaining pair cases.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm12PairKernels

open MvPolynomial JetCert TropicalCross
open O2MainConditional O2Thm5Segre O2Thm5Statement O2Thm12PairParam O2Thm12PairComb O2Thm12PairA
  O2Thm12PairCases

variable {K : Type*} [Field K] [CharZero K]

/-- Theorem 9, degree `2` on the line `p = 1`. -/
def PairKer2B : Prop :=
  ∀ θ : ℕ → K, θ 257 * (θ 257 ^ 2 - 1) ≠ 0 → KRes2 segre2BF 2 [[3, 17, 129, 18, 656, 80]] θ

theorem pairKer2 : PairKer2 (K := K) := O2LaurentKernels.pairKer2_laurent

theorem pairKer2B : PairKer2B (K := K) := O2LaurentKernels.pairKer2B_laurent

theorem pairKer3 : PairKer3 (K := K) := O2LaurentKernels.pairKer3_laurent

theorem pairKerHi : PairKerHi (K := K) := O2UniformQuartic.pairKerHi_uniform

/-- **The `thm12` input** from the cases (b)–(e) of Theorem 10 (the kernels of Theorem 9 and case (a)
are proved). -/
theorem thm12_input_of_BCDE [IsAlgClosed K] (hB : Thm12PairB (K := K)) (hC : Thm12PairC (K := K))
    (hD : Thm12PairD (K := K)) (hE : Thm12PairE (K := K)) :
    ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → LevelReg R → IrrClass R :=
  thm12_input_of_cases pairKer2 pairKer3 pairKerHi hB hC hD hE

end IntegrableSystems.CubeType.O2Thm12PairKernels
