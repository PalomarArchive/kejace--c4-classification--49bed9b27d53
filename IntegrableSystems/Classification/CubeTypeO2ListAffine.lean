module

public import IntegrableSystems.Classification.CubeTypeO2ListAffineCore
public import IntegrableSystems.Classification.CubeTypeO2ListMiwa
import IntegrableSystems.Classification.CubeTypeN2HomQuadRed

@[expose] public section

namespace IntegrableSystems.CubeType.O2ListAffine

open Function Finset MvPolynomial
open O2MainConditional O2ListGA MixedTwistedOrbit MixedTwistedPole

noncomputable section

variable {K : Type*} [Field K]

/-- **Every common Möbius image of a full-support rank-one affine member of `ExpectedBase` is
GA** (characteristic `0`). -/
theorem genericAgree_cubePull_affine [CharZero K] {γ : K} {b : Fin 8 → K} (hb7 : b 7 ≠ 0)
    (hb : RankOne b) (hv : (C γ + linPoly b : MvPolynomial (Fin 8) K).vars = Finset.univ)
    (hMA : PolyMA (C γ + linPoly b : MvPolynomial (Fin 8) K)) {g : K × K × K × K}
    (hg : gdet g ≠ 0) {a : K} (ha : a ≠ 0) :
    GenericAgree (evalP (C a * cubePull (C γ + linPoly b) (fun _ ↦ g))) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have e : evalP (C γ + linPoly b : MvPolynomial (Fin 8) K) = fun f ↦ γ + linear b f := by
    funext f; rw [← evalP_linPoly]; simp [evalP]
  have hbv : ∀ v, b v ≠ 0 := fun v hv0 ↦ by
    have hmem : v ∈ (C γ + linPoly b : MvPolynomial (Fin 8) K).vars := by rw [hv]; exact mem_univ v
    have hsub : (C γ + linPoly b : MvPolynomial (Fin 8) K).vars ⊆ Finset.univ.erase v := by
      refine (vars_add_subset _ _).trans (union_subset (by simp) ?_)
      intro w hw
      obtain ⟨u, -, hu⟩ := mem_biUnion.mp (vars_sum_subset _ _ hw)
      by_cases hbu : b u = 0
      · simp [hbu] at hu
      · have hwu : w = u := by
          rw [vars_C_mul _ hbu, vars_X] at hu
          exact mem_singleton.mp hu
        exact mem_erase.mpr ⟨fun h ↦ hbu (hwu ▸ h ▸ hv0), mem_univ w⟩
    exact (mem_erase.mp (hsub hmem)).1 rfl
  exact genericAgree_of_expectedList (expectedList_cubePull_of_poleRich
    (Or.inr (Or.inl ⟨γ, b, rfl, hb7, hb, hv⟩)) hMA
    (by rw [e]; exact poleRich_affine hb7 hb (hbv 4) (hbv 5)) hg ha)

end

end IntegrableSystems.CubeType.O2ListAffine
