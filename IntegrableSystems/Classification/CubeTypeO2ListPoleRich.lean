module

public import IntegrableSystems.Classification.CubeTypeO2ListPoleRichCore
public import IntegrableSystems.Classification.CubeTypeO2ListGA
import IntegrableSystems.Classification.CubeTypeMixedDilationPole

@[expose] public section

namespace IntegrableSystems.CubeType.O2ListPoleRich

open Function Finset MvPolynomial
open O2MainConditional O2ListGA MixedTwistedOrbit MixedTwistedPole MixedDilationPole
open QuarticBinomials

noncomputable section

variable {K : Type*} [Field K]

/-- **Every common Möbius image of a GA binomial is GA.** -/
theorem genericAgree_cubePull_binomialPoly [CharZero K] {i : Fin 35} (hi : i ∈ agreeingIndices)
    {κ : K} (hκ : κ ≠ 0) {g : K × K × K × K} (hg : gdet g ≠ 0) {c : K} (hc : c ≠ 0) :
    GenericAgree (evalP (C c * cubePull (binomialPoly i κ) (fun _ ↦ g))) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  exact genericAgree_of_expectedList (expectedList_cubePull_of_poleRich
    (Or.inr (Or.inr (Or.inl ⟨i, hi, κ, hκ, rfl⟩))) (polyMA_binomialPoly i κ)
    (poleRich_binomialPoly hi hκ) hg hc)


/-- **Every common Möbius image of `∏_v X_v − κ` is GA.** -/
theorem genericAgree_cubePull_prodPoly [CharZero K] {κ : K} (hκ : κ ≠ 0)
    {g : K × K × K × K} (hg : gdet g ≠ 0) {c : K} (hc : c ≠ 0) :
    GenericAgree (evalP (C c * cubePull (prodPoly κ) (fun _ ↦ g))) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hMA : PolyMA (prodPoly κ) := by
    intro v
    unfold prodPoly
    refine (degreeOf_sub_le v _ _).trans (max_le ?_ (by simp [degreeOf_C]))
    refine (degreeOf_prod_le v univ (fun j ↦ (X j : MvPolynomial (Fin 8) K))).trans ?_
    simp [degreeOf_X]
  exact genericAgree_of_expectedList (expectedList_cubePull_of_poleRich
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨κ, hκ, rfl⟩))))) hMA
    (by rw [evalP_prodPoly]; exact poleRich_prodModel hκ) hg hc)

end

end IntegrableSystems.CubeType.O2ListPoleRich
