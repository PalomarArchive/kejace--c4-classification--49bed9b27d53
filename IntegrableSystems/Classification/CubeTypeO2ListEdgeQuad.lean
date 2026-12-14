module

public import IntegrableSystems.Classification.CubeTypeO2ListEdgeQuadCore
public import IntegrableSystems.Classification.CubeTypeO2ListAffine

@[expose] public section

namespace IntegrableSystems.CubeType.O2ListEdgeQuad

open Function Finset MvPolynomial
open O2MainConditional O2ListGA O2ListLattice MixedTwistedOrbit MixedTwistedPole

noncomputable section

variable {K : Type*} [Field K]

/-- **Every common Möbius image of an edge-quadric member of the expected list is GA.** -/
theorem genericAgree_cubePull_u0EdgeQuad [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hMA : PolyMA R) (hd : R.totalDegree ≤ 2) (hv : R.vars = Finset.univ)
    (hnf : U0QuadNF R) {s₀ s₂ s₇ : K} (h0 : s₀ ≠ 0) (h2 : s₂ ≠ 0)
    (hR : C s₂ * R = u0EdgeQuad s₀ s₂ s₇) {g : K × K × K × K} (hg : gdet g ≠ 0) {a : K}
    (ha : a ≠ 0) : GenericAgree (evalP (C a * cubePull R (fun _ ↦ g))) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hpr : PoleRich (evalP R) := by
    have h := poleRich_const_mul (inv_ne_zero h2) (poleRich_u0EdgeQuad h0 h2 s₇)
    have he : (fun f ↦ s₂⁻¹ * evalP (u0EdgeQuad s₀ s₂ s₇) f) = evalP R := by
      funext f
      rw [← hR]
      simp [evalP, h2]
    rwa [he] at h
  exact genericAgree_of_expectedList (expectedList_cubePull_of_poleRich
    (Or.inl ⟨hirr, hMA, hd, hv, hnf⟩) hMA hpr hg ha)

open O2ListPoleRich O2ListMiwa O2ListAffine in
/-- **Sufficiency for the expected list closed under common Möbius images** (characteristic `0`):
every nonzero multiple of every invertible common Möbius image of every multi-affine base member
of the expected list is GA. -/
theorem genericAgree_cubePull_of_expectedBase [CharZero K] {R : MvPolynomial (Fin 8) K}
    (h : ExpectedBase R) (hMA : PolyMA R) {g : K × K × K × K} (hg : gdet g ≠ 0) {a : K}
    (ha : a ≠ 0) : GenericAgree (evalP (C a * cubePull R (fun _ ↦ g))) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  rcases h with ⟨hirr, hMA', hd, hv, hnf⟩ | ⟨γ, b, rfl, hb7, hb, hv⟩ | ⟨i, hi, κ, hκ, rfl⟩ |
    ⟨μ, hμ, he⟩ | ⟨c, rfl⟩ | ⟨κ, hκ, rfl⟩
  · obtain ⟨s₀, s₂, s₇, -, ⟨-, -, -, hd1, hrank⟩ | ⟨-, hs0, b, hb, hR⟩ | ⟨hs2, hs0, hR⟩⟩ := id hnf
    · -- the rank-one linear disjunct: an affine rule of full support
      set β : Fin 8 → K := fun i ↦ R.coeff (Finsupp.single i 1)
      have eR : R = C (R.coeff 0) + linPoly β := eq_C_add_sum_of_totalDegree_le_one hd1
      have hβ7 : β 7 ≠ 0 := by
        intro h0
        have h7 : (7 : Fin 8) ∈ R.vars := by rw [hv]; exact mem_univ _
        rw [eR] at h7
        obtain ⟨u, -, hu⟩ := mem_biUnion.mp (vars_sum_subset _ _
          ((mem_union.mp (vars_add_subset _ _ h7)).resolve_left (by simp)))
        by_cases hbu : β u = 0
        · simp [hbu] at hu
        · rw [vars_C_mul _ hbu, vars_X] at hu
          exact hbu (mem_singleton.mp hu ▸ h0)
      rw [eR] at hMA hv ⊢
      exact genericAgree_cubePull_affine hβ7 hrank hv hMA hg ha
    · exact genericAgree_cubePull_miwa hirr hMA hd hv hnf hs0 hb hR hg ha
    · exact genericAgree_cubePull_u0EdgeQuad hirr hMA hd hv hnf hs0 hs2 hR hg ha
  · exact genericAgree_cubePull_affine hb7 hb hv hMA hg ha
  · exact genericAgree_cubePull_binomialPoly hi hκ hg ha
  · exact genericAgree_cubePull_BKPmu hμ hMA he hg ha
  · exact genericAgree_cubePull_sBKPc c hg ha
  · exact genericAgree_cubePull_prodPoly hκ hg ha

/-- **`list_ga` for the Möbius-closed expected list** (characteristic `0`). -/
theorem genericAgree_of_expectedListMob [CharZero K] {R : MvPolynomial (Fin 8) K}
    (h : ExpectedListMob R) : GenericAgree (evalP R) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨R₀, g, a, hb, hMA, hg, ha, he⟩ := h
  exact (genericAgree_iff_of_u0DeclEquiv he).mpr (genericAgree_cubePull_of_expectedBase hb hMA hg ha)

/-- The conditional O2 inputs for the Möbius-closed expected list, with `list_ga` discharged. -/
theorem irrFullInputs_expectedMob [CharZero K]
    (thm5 : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → RegJet R → ExpectedListMob R)
    (thm12 : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → LevelReg R → ExpectedListMob R)
    (conjS : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → TypeAlpha R → ExpectedListMob R)
    (residual : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → ¬ RegJet R → ¬ LevelReg R → ¬ TypeAlpha R → ExpectedListMob R) :
    IrrFullInputs (ExpectedListMob (K := K)) :=
  ⟨fun _ h ↦ genericAgree_of_expectedListMob h, thm5, thm12, conjS, residual⟩

end

end IntegrableSystems.CubeType.O2ListEdgeQuad
