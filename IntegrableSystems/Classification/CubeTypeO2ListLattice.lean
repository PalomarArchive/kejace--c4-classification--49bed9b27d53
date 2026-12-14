module

public import IntegrableSystems.Classification.CubeTypeO2ListLatticeCore
public import IntegrableSystems.Classification.CubeTypeO2ListPoleRich
import IntegrableSystems.Classification.CubeTypeLatticeStep
import IntegrableSystems.Classification.CubeTypeU0PtEquiv

@[expose] public section

namespace IntegrableSystems.CubeType.O2ListLattice

open Function Finset MvPolynomial
open O2MainConditional O2ListGA MixedTwistedOrbit MixedTwistedPole

noncomputable section

variable {K : Type*} [Field K]

/-- **Every common Möbius image of `sBKP_c` is GA.** -/
theorem genericAgree_cubePull_sBKPc [CharZero K] (c : K) {g : K × K × K × K} (hg : gdet g ≠ 0)
    {a : K} (ha : a ≠ 0) :
    GenericAgree (evalP (C a * cubePull (ConfluentSBKP.sBKPc c) (fun _ ↦ g))) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  exact genericAgree_of_expectedList (expectedList_cubePull_of_poleRich
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rfl⟩))))) (ConfluentSBKP.polyMA_sBKPc c)
    (poleRich_sBKPc c) hg ha)

/-- **Every common Möbius image of a multi-affine representative of `BKP_μ` is GA.** -/
theorem genericAgree_cubePull_BKPmu [CharZero K] {μ : K} (hμ : μ ≠ 0)
    {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (he : evalP R = twist (weightChar μ) (schwarzianBKP (K := K)))
    {g : K × K × K × K} (hg : gdet g ≠ 0) {a : K} (ha : a ≠ 0) :
    GenericAgree (evalP (C a * cubePull R (fun _ ↦ g))) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  exact genericAgree_of_expectedList (expectedList_cubePull_of_poleRich
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨μ, hμ, he⟩)))) hR (he ▸ poleRich_BKPmu hμ) hg ha)

end

end IntegrableSystems.CubeType.O2ListLattice
