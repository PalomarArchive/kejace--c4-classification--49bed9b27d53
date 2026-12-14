module

public import IntegrableSystems.Classification.CubeTypeO2ListMiwaCore
public import IntegrableSystems.Classification.CubeTypeO2ListLattice

@[expose] public section

namespace IntegrableSystems.CubeType.O2ListMiwa

open Function Finset MvPolynomial
open O2MainConditional O2ListGA MixedTwistedOrbit MixedTwistedPole

noncomputable section

variable {K : Type*} [Field K]

/-- **Every common Möbius image of a translated Miwa member of the expected list is GA.** -/
theorem genericAgree_cubePull_miwa [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hMA : PolyMA R) (hd : R.totalDegree ≤ 2) (hv : R.vars = Finset.univ)
    (hnf : U0QuadNF R) {s₀ b t : K} (hs : s₀ ≠ 0) (hb : b ≠ 0)
    (hR : R = u0Transl t (miwaPoly s₀ b)) {g : K × K × K × K} (hg : gdet g ≠ 0) {a : K}
    (ha : a ≠ 0) : GenericAgree (evalP (C a * cubePull R (fun _ ↦ g))) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  exact genericAgree_of_expectedList (expectedList_cubePull_of_poleRich
    (Or.inl ⟨hirr, hMA, hd, hv, hnf⟩) hMA (hR ▸ poleRich_u0Transl_miwa hs hb t) hg ha)

end

end IntegrableSystems.CubeType.O2ListMiwa
