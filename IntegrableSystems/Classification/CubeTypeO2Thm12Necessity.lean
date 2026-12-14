module

public import IntegrableSystems.Classification.CubeTypeO2IrrClass
import IntegrableSystems.Classification.CubeTypeO2Thm12PairB
import IntegrableSystems.Classification.CubeTypeO2SignAssembly

/-!
# Necessity of the level-regular O2 classification

Assembles the four pair cases with `thm12_input_of_BCDE`. The full-list assembly,
including the separate single-rule input, remains in `CubeTypeO2Thm12Input`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm12Input

open MvPolynomial JetCert TropicalCross O2MainConditional O2Thm5Segre O2Thm5Statement
open MixedContentGuard MixedSectorInvariant O2GuardQuotient O2SepIrr O2IrrFullList
  O2SepLevelTwist O2GuardPoleSquare

variable {K : Type*} [Field K] [CharZero K]

/-- **The `thm12` input of `o2_main_decl_irrClass`**: every irreducible multi-affine GA rule of
full support with `LevelReg` is declared equivalent to a list member. -/
theorem thm12_input [IsAlgClosed K] :
    ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → LevelReg R → IrrClass R :=
  O2Thm12PairKernels.thm12_input_of_BCDE O2Thm12PairB.thm12PairB O2SignAssembly.thm12PairC_direct
    O2SignAssembly.thm12PairD_direct O2SignAssembly.thm12PairE_direct

end IntegrableSystems.CubeType.O2Thm12Input
