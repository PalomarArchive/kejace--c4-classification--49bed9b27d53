module

public import IntegrableSystems.Classification.CubeTypeO2MainConditionalCore
import IntegrableSystems.Classification.CubeTypeMixedContentGuard
import IntegrableSystems.Classification.CubeTypeU0PtEquiv
import IntegrableSystems.Classification.CubeTypeDeclSound
import IntegrableSystems.Classification.CubeTypeU0PtMerge
import IntegrableSystems.Classification.CubeTypeU0R2
import IntegrableSystems.Classification.CubeTypeHomQuarticBinomialPoly
public import IntegrableSystems.Classification.CubeTypeConfluentSBKPAgree
import IntegrableSystems.Classification.PlusClass

@[expose] public section

namespace IntegrableSystems.CubeType.O2MainConditional

open Function Finset MvPolynomial
open MixedContentCover MixedContentGuard

noncomputable section

variable {K : Type*} [Field K]

open QuarticBinomials ConfluentSBKP in
/-- **Sufficiency of the expected list** (characteristic `0`). -/
theorem genericAgree_of_expectedBase [CharZero K] {R : MvPolynomial (Fin 8) K}
    (h : ExpectedBase R) : GenericAgree (evalP R) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  rcases h with ⟨hirr, hMA, hd, hv, hnf⟩ | ⟨γ, b, rfl, hb7, hb, -⟩ | ⟨i, hi, κ, hκ, rfl⟩ |
    ⟨μ, hμ, he⟩ | ⟨c, rfl⟩ | ⟨κ, hκ, rfl⟩
  · exact (genericAgree_iff_u0QuadNF hirr hMA hd hv).mpr hnf
  · have e : evalP (C γ + linPoly b) = fun f ↦ γ + linear b f := by
      funext f; rw [← evalP_linPoly]; simp [evalP]
    rw [e]; exact (genericAgree_affineLinear_iff γ b).mpr ⟨hb7, hb⟩
  · exact (genericAgree_binomialPoly_iff i hκ).mpr hi
  · rw [he]
    exact (genericAgree_iff_of_u0PtEquiv (u0PtEquiv_schwarzianBKP_torus hμ)).mp
      Symmetry.genericAgree_schwarzianBKP
  · exact genericAgree_sBKPc c
  · exact genericAgree_prodPoly hκ

theorem genericAgree_of_expectedList [CharZero K] {R : MvPolynomial (Fin 8) K}
    (h : ExpectedList R) : GenericAgree (evalP R) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨R₀, h₀, he⟩ := h
  exact (genericAgree_iff_of_u0DeclEquiv he).mpr (genericAgree_of_expectedBase h₀)

/-- **Inputs for the expected list**: `list_ga` is discharged; the four completeness fields stay
named hypotheses. -/
theorem irrFullInputs_expected [CharZero K]
    (thm5 : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → RegJet R → ExpectedList R)
    (thm12 : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → LevelReg R → ExpectedList R)
    (conjS : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → TypeAlpha R → ExpectedList R)
    (residual : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → ¬ RegJet R → ¬ LevelReg R → ¬ TypeAlpha R → ExpectedList R) :
    IrrFullInputs (ExpectedList (K := K)) :=
  ⟨fun _ h ↦ genericAgree_of_expectedList h, thm5, thm12, conjS, residual⟩

end

end IntegrableSystems.CubeType.O2MainConditional
