module

public import IntegrableSystems.Classification.CubeTypeO2ListGACore
public import IntegrableSystems.Classification.CubeTypeO2MainConditional
import IntegrableSystems.Classification.CubeTypeMixedTwistedPole
import IntegrableSystems.Classification.PlusClass

@[expose] public section

namespace IntegrableSystems.CubeType.O2ListGA

open Function Finset MvPolynomial
open O2MainConditional MixedTwistedOrbit MixedTwistedPole

noncomputable section

variable {K : Type*} [Field K]

/-- **Every common Möbius image of Schwarzian BKP is GA** (characteristic `0`, any invertible
common datum, any nonzero scalar). -/
theorem genericAgree_cubePull_sBKP [CharZero K] {g : K × K × K × K} (hg : gdet g ≠ 0) {κ : K}
    (hκ : κ ≠ 0) :
    GenericAgree (evalP (C κ * cubePull (ConfluentSBKP.sBKPc (0 : K)) (fun _ ↦ g))) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  refine genericAgree_of_expectedList (expectedList_cubePull_of_poleRich ?_
    (ConfluentSBKP.polyMA_sBKPc 0) (by rw [evalP_sBKPc_zero]; exact poleRich_schwarzianBKP) hg hκ)
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, rfl⟩))))

end

end IntegrableSystems.CubeType.O2ListGA
