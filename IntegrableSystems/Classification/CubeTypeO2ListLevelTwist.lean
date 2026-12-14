module

public import IntegrableSystems.Classification.CubeTypeO2ListLevelTwistCore
public import IntegrableSystems.Classification.CubeTypeO2ListEdgeQuad
import IntegrableSystems.Classification.CubeTypeConfluentSBKPClass

@[expose] public section

namespace IntegrableSystems.CubeType.O2ListLevelTwist

open Function Finset MvPolynomial
open O2MainConditional O2ListGA O2ListEdgeQuad ConfluentSBKP MixedTwistedPole

noncomputable section

variable {K : Type*} [Field K]

/-- **Lemma 11 for Schwarzian BKP**: every nonzero multiple of every invertible common Möbius image
of every level twist `sBKP^γ` is GA. -/
theorem genericAgree_cubePull_sBKPγ [IsAlgClosed K] [CharZero K] {γ : K × K × K × K}
    (hγ : gdet γ ≠ 0) {g : K × K × K × K} (hg : gdet g ≠ 0) {a : K} (ha : a ≠ 0) :
    GenericAgree (evalP (C a * cubePull (sBKPγ γ) (fun _ ↦ g))) :=
  genericAgree_of_expectedListMob (expectedListMob_cubePull_sBKPγ hγ hg ha)

/-- **The level twists `sBKP^γ` are GA.** -/
theorem genericAgree_sBKPγ [IsAlgClosed K] [CharZero K] {γ : K × K × K × K}
    (hγ : gdet γ ≠ 0) : GenericAgree (evalP (sBKPγ γ)) :=
  genericAgree_of_expectedListMob (expectedListMob_sBKPγ hγ)

end

end IntegrableSystems.CubeType.O2ListLevelTwist
