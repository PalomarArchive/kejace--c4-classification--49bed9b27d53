module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18SecondG04

/-!
# S1.8, O2F-86c: assembly of `SecondPairConstG04` (pattern `{1,2,3,4}`; lane L46)

Assembles `secondPairConstG04 : SecondPairConstG04` from `sp2g4_cert` and `typeL_g4`
(`CubeTypeO2ConjS1S18SecondG04`).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-- **O2F-86c, `g′ ≡ 0`, pattern `{1,2,3,4}` (Proposition 86.4 [C-exact]).** -/
theorem secondPairConstG04 [CharZero K] : SecondPairConstG04 (K := K) := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  intro l μ κ J β h1c h2 ha hb hd hP
  obtain ⟨hm0, hm1⟩ := h1c ⟨ha, hb⟩
  obtain ⟨h2a, h2b, -, h2d, -⟩ := h2
  have hc : l 3 ≠ 0 := h2d.resolve_left (not_not.mpr hd)
  have hm2 : μ 2 = 0 := h2a.mp hd
  have hm3 : μ 3 ≠ 0 := fun h ↦ hc (h2b.mpr h)
  have hl : l = ![0, 0, 0, l 3] := by
    funext i; fin_cases i <;> simp [ha, hb, hd]
  have hμ : μ = ![0, 0, 0, μ 3] := by
    funext i; fin_cases i <;> simp [hm0, hm1, hm2]
  rw [hl, hμ] at hP
  rw [hl]
  by_cases hκ : κ 0 0 = 0 ∧ κ 1 0 = 0
  · exact Or.inr (typeL_g4 hc hκ.1 hκ.2)
  · left
    have hκ' : κ 0 0 ≠ 0 ∨ κ 1 0 ≠ 0 := by
      by_contra h
      push Not at h
      exact hκ h
    have hD : ∀ c, sp2d (![0, 0, 0, l 3] : Fin 4 → K) c ≠ 0 :=
      sp2d_ne_zero (Or.inr hc)
    have hall : SpHall ![0, 0, 0, l 3] ![0, 0, 0, μ 3] κ J β := fun j ↦ by
      have hj := hP j
      rw [← sp2_cross_const (![0, 0, 0, l 3]) (![0, 0, 0, μ 3]) κ J β hD 0 j]
      exact hj
    exact sp2g4_cert hc hm3 hall hκ'

end

end IntegrableSystems.CubeType.O2ConjS1
