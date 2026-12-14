module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18SecondPat
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18SecondDep

/-!
# S1.8, O2F-86c `SecondPairConst`: assembly from the zero patterns

The lower zero pattern `(Z⁽¹⁾, Z⁽²⁾)` of `λ` is decided by `λ₁, λ₂, λ₁ + λ₂` and `λ₄, λ₅, λ₄ + λ₅`
(`l 0, l 1, l 0 + l 1`, `l 2, l 3, l 2 + l 3`). Fourteen of the twenty patterns are proved in
`CubeTypeO2ConjS1S18SecondPat` (`sp2case_*`); the remaining six are the named Props below.

* `SecondPairConst34`, `SecondPairConst16`: the patterns `{3,4}` and `{1,6}` (Proposition 86.13). There
  the four lower slopes are linearly dependent (`λ₁₂₄ − λ₁₃₄ + λ₂₃₄ = 0`, resp. its mirror), so the
  three-infinite configurations of `CubeTypeO2ConjS1S18SecondCfg` degenerate.
* `SecondPairConstG0`: `g′ ≡ 0` (`λ₁ = λ₂ = 0`; patterns `{1,2,3}`, `{1,2,3,4}`, `{1,2,3,5}`,
  `{1,2,3,6}`; Propositions 86.2, 65.6 (a), 86.4).
* **`secondPairConst_of`**: these three Props give `SecondPairConst` (characteristic zero).

Lane L42 (hand-written below the generated part): `secondPairConst34`, `secondPairConst16` (proved,
`CubeTypeO2ConjS1S18SecondDep`); `SecondPairConstG0` is reduced to the two patterns `{1,2,3,4}`,
`{1,2,3,6}` (`secondPairConstG0_of`; level-two part `∅`: `sp2pat_Ge`, `{5}`: `sp2pat_A_5`). Open:
`SecondPairConstG04`, `SecondPairConstG06` (Proposition 86.4 [C-exact]). **`secondPairConst_of'`**.

The generated part comes from `scripts/cas/o2-conjS1/s18/sp2gen/gendisp.py`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-- **Open (O2F-86c, pattern `{3,4}`; Proposition 86.13).** -/
def SecondPairConst34 : Prop := ∀ (l μ : Fin 4 → K) (κ J κt : Fin 2 → Fin 2 → K), Pat1c l μ →
  Pat2 l μ → l 0 ≠ 0 → l 0 + l 1 = 0 → l 2 = 0 →
  PairCons (bRule l ![0, 0, 0] κ) (X 7 * aForm μ 0 J + c0Z κt) → κt = 0 ∨ TypeL l ![0, 0, 0] κ

/-- **Open (O2F-86c, pattern `{1,6}`; Proposition 86.13).** -/
def SecondPairConst16 : Prop := ∀ (l μ : Fin 4 → K) (κ J κt : Fin 2 → Fin 2 → K), Pat1c l μ →
  Pat2 l μ → l 0 = 0 → l 1 ≠ 0 → l 2 + l 3 = 0 →
  PairCons (bRule l ![0, 0, 0] κ) (X 7 * aForm μ 0 J + c0Z κt) → κt = 0 ∨ TypeL l ![0, 0, 0] κ

/-- **Open (O2F-86c, `g′ ≡ 0`: patterns `{1,2,3} ∪ …`; Propositions 86.2, 65.6 (a), 86.4).** -/
def SecondPairConstG0 : Prop := ∀ (l μ : Fin 4 → K) (κ J κt : Fin 2 → Fin 2 → K), Pat1c l μ →
  Pat2 l μ → l 0 = 0 → l 1 = 0 →
  PairCons (bRule l ![0, 0, 0] κ) (X 7 * aForm μ 0 J + c0Z κt) → κt = 0 ∨ TypeL l ![0, 0, 0] κ

/-- **O2F-86c from the three open pattern Props.** -/
theorem secondPairConst_of [CharZero K] (h34 : SecondPairConst34 (K := K))
    (h16 : SecondPairConst16 (K := K)) (hg0 : SecondPairConstG0 (K := K)) :
    SecondPairConst (K := K) := by
  intro l μ κ J β h1c h2 hP
  by_cases ha : l 0 = 0 <;> by_cases hb : l 1 = 0 <;> by_cases hc : l 0 + l 1 = 0 <;>
    by_cases hd : l 2 = 0 <;> by_cases he : l 3 = 0 <;> by_cases hf : l 2 + l 3 = 0
  · exact hg0 l μ κ J β h1c h2 ha hb hP
  · exact hg0 l μ κ J β h1c h2 ha hb hP
  · exact hg0 l μ κ J β h1c h2 ha hb hP
  · exact hg0 l μ κ J β h1c h2 ha hb hP
  · exact hg0 l μ κ J β h1c h2 ha hb hP
  · exact hg0 l μ κ J β h1c h2 ha hb hP
  · exact hg0 l μ κ J β h1c h2 ha hb hP
  · exact hg0 l μ κ J β h1c h2 ha hb hP
  · exact hg0 l μ κ J β h1c h2 ha hb hP
  · exact hg0 l μ κ J β h1c h2 ha hb hP
  · exact hg0 l μ κ J β h1c h2 ha hb hP
  · exact hg0 l μ κ J β h1c h2 ha hb hP
  · exact hg0 l μ κ J β h1c h2 ha hb hP
  · exact hg0 l μ κ J β h1c h2 ha hb hP
  · exact hg0 l μ κ J β h1c h2 ha hb hP
  · exact hg0 l μ κ J β h1c h2 ha hb hP
  · exact absurd (by linear_combination hc - ha) hb
  · exact absurd (by linear_combination hc - ha) hb
  · exact absurd (by linear_combination hc - ha) hb
  · exact absurd (by linear_combination hc - ha) hb
  · exact absurd (by linear_combination hc - ha) hb
  · exact absurd (by linear_combination hc - ha) hb
  · exact absurd (by linear_combination hc - ha) hb
  · exact absurd (by linear_combination hc - ha) hb
  · exact h2.2.2.2.1.elim (absurd hd) (absurd he)
  · exact h2.2.2.2.1.elim (absurd hd) (absurd he)
  · exact absurd (by linear_combination hf - hd) he
  · exact sp2case_1_4 l μ κ J β h2 ha hb hc hd he hf hP
  · exact absurd (by linear_combination hf - he) hd
  · exact sp2case_1_5 l μ κ J β h2 ha hb hc hd he hf hP
  · exact h16 l μ κ J β h1c h2 ha hb hf hP
  · exact sp2case_1_e l μ κ J β h2 ha hb hc hd he hf hP
  · exact absurd (by linear_combination hc - hb) ha
  · exact absurd (by linear_combination hc - hb) ha
  · exact absurd (by linear_combination hc - hb) ha
  · exact absurd (by linear_combination hc - hb) ha
  · exact absurd (by linear_combination hc - hb) ha
  · exact absurd (by linear_combination hc - hb) ha
  · exact absurd (by linear_combination hc - hb) ha
  · exact absurd (by linear_combination hc - hb) ha
  · exact h2.2.2.2.1.elim (absurd hd) (absurd he)
  · exact h2.2.2.2.1.elim (absurd hd) (absurd he)
  · exact absurd (by linear_combination hf - hd) he
  · exact sp2case_2_4 l μ κ J β h2 ha hb hc hd he hf hP
  · exact absurd (by linear_combination hf - he) hd
  · exact sp2case_2_5 l μ κ J β h2 ha hb hc hd he hf hP
  · exact sp2case_2_6 l μ κ J β h2 ha hb hc hd he hf hP
  · exact sp2case_2_e l μ κ J β h2 ha hb hc hd he hf hP
  · exact h2.2.2.2.1.elim (absurd hd) (absurd he)
  · exact h2.2.2.2.1.elim (absurd hd) (absurd he)
  · exact absurd (by linear_combination hf - hd) he
  · exact h34 l μ κ J β h1c h2 ha hc hd hP
  · exact absurd (by linear_combination hf - he) hd
  · exact sp2case_3_5 l μ κ J β h2 ha hb hc hd he hf hP
  · exact sp2case_3_6 l μ κ J β h2 ha hb hc hd he hf hP
  · exact sp2case_3_e l μ κ J β h2 ha hb hc hd he hf hP
  · exact h2.2.2.2.1.elim (absurd hd) (absurd he)
  · exact h2.2.2.2.1.elim (absurd hd) (absurd he)
  · exact absurd (by linear_combination hf - hd) he
  · exact sp2case_e_4 l μ κ J β h2 ha hb hc hd he hf hP
  · exact absurd (by linear_combination hf - he) hd
  · exact sp2case_e_5 l μ κ J β h2 ha hb hc hd he hf hP
  · exact sp2case_e_6 l μ κ J β h2 ha hb hc hd he hf hP
  · exact sp2case_e_e l μ κ J β h2 ha hb hc hd he hf hP


/-! ## Lane L42: the patterns `{3,4}`, `{1,6}` and `g′ ≡ 0` with level-two part `∅`, `{5}` -/

private theorem vec4_eq (l : Fin 4 → K) : l = ![l 0, l 1, l 2, l 3] := by
  funext i; fin_cases i <;> rfl

/-- **O2F-86c, pattern `{3,4}` (Proposition 86.13).** -/
theorem secondPairConst34 [CharZero K] : SecondPairConst34 (K := K) := by
  intro l μ κ J β _ h2 ha hc hd hP
  obtain ⟨h2a, h2b, -, h2d, -⟩ := h2
  have he : l 3 ≠ 0 := h2d.resolve_left (not_not.mpr hd)
  have hm3 : μ 3 ≠ 0 := fun h ↦ he (h2b.mpr h)
  have hm2 : μ 2 = 0 := h2a.mp hd
  have hl1 : l 1 = -l 0 := by linear_combination hc
  rw [vec4_eq μ, hm2] at hP
  rw [vec4_eq l, hl1, hd] at hP ⊢
  exact sp2pat_34 (l 0) 0 (l 3) (μ 0) (μ 1) (μ 3) κ J β ha he hm3 hP

/-- **O2F-86c, pattern `{1,6}` (Proposition 86.13, mirror image).** -/
theorem secondPairConst16 [CharZero K] : SecondPairConst16 (K := K) := by
  intro l μ κ J β _ h2 ha hb hf hP
  obtain ⟨h2a, -, h2c, h2d, -⟩ := h2
  have hl3 : l 3 = -l 2 := by linear_combination hf
  have hm3 : μ 3 = -μ 2 := by linear_combination h2c.mp hf
  have hc : l 2 ≠ 0 := fun h ↦ h2d.elim (· h) (fun h' ↦ h' (by rw [hl3, h, neg_zero]))
  have hm2 : μ 2 ≠ 0 := fun h ↦ hc (h2a.mpr h)
  rw [vec4_eq μ, hm3] at hP
  rw [vec4_eq l, hl3, ha] at hP ⊢
  exact sp2pat_16 0 (l 1) (l 2) (μ 0) (μ 1) (μ 2) κ J β hb hc hm2 hP

/-- **Open (O2F-86c, `g′ ≡ 0`, pattern `{1,2,3,4}`; Proposition 86.4 [C-exact]).** -/
def SecondPairConstG04 : Prop := ∀ (l μ : Fin 4 → K) (κ J κt : Fin 2 → Fin 2 → K), Pat1c l μ →
  Pat2 l μ → l 0 = 0 → l 1 = 0 → l 2 = 0 →
  PairCons (bRule l ![0, 0, 0] κ) (X 7 * aForm μ 0 J + c0Z κt) → κt = 0 ∨ TypeL l ![0, 0, 0] κ

/-- **Open (O2F-86c, `g′ ≡ 0`, pattern `{1,2,3,6}`; Proposition 86.4 [C-exact]).** -/
def SecondPairConstG06 : Prop := ∀ (l μ : Fin 4 → K) (κ J κt : Fin 2 → Fin 2 → K), Pat1c l μ →
  Pat2 l μ → l 0 = 0 → l 1 = 0 → l 2 + l 3 = 0 →
  PairCons (bRule l ![0, 0, 0] κ) (X 7 * aForm μ 0 J + c0Z κt) → κt = 0 ∨ TypeL l ![0, 0, 0] κ

/-- **`g′ ≡ 0`**: the patterns `{1,2,3}` (`sp2pat_Ge`) and `{1,2,3,5}` (`sp2pat_A_5`) are proved; the
two remaining ones are `SecondPairConstG04`, `SecondPairConstG06`. -/
theorem secondPairConstG0_of [CharZero K] (h4 : SecondPairConstG04 (K := K))
    (h6 : SecondPairConstG06 (K := K)) : SecondPairConstG0 (K := K) := by
  intro l μ κ J β h1c h2 ha hb hP
  by_cases hd : l 2 = 0
  · exact h4 l μ κ J β h1c h2 ha hb hd hP
  by_cases hf : l 2 + l 3 = 0
  · exact h6 l μ κ J β h1c h2 ha hb hf hP
  obtain ⟨hm0, hm1⟩ := h1c ⟨ha, hb⟩
  obtain ⟨h2a, h2b, h2c, -, -⟩ := h2
  have hm2 : μ 2 ≠ 0 := fun h ↦ hd (h2a.mpr h)
  by_cases he : l 3 = 0
  · have hm3 : μ 3 = 0 := h2b.mp he
    rw [vec4_eq μ, hm0, hm1, hm3] at hP
    rw [vec4_eq l, ha, hb, he] at hP ⊢
    exact sp2pat_A_5 (l 2) (μ 2) κ J β hd hm2 hP
  · have hm3 : μ 3 ≠ 0 := fun h ↦ he (h2b.mpr h)
    have hm23 : μ 2 + μ 3 ≠ 0 := fun h ↦ hf (h2c.mpr h)
    rw [vec4_eq μ, hm0, hm1] at hP
    rw [vec4_eq l, ha, hb] at hP ⊢
    exact sp2pat_Ge 0 (l 3) (l 2) (μ 2) (μ 3) κ J β hd he (by rwa [add_comm]) hm2 hm3 hm23 hP

/-- **O2F-86c from the two open `g′ ≡ 0` patterns `{1,2,3,4}`, `{1,2,3,6}`.** -/
theorem secondPairConst_of' [CharZero K] (h4 : SecondPairConstG04 (K := K))
    (h6 : SecondPairConstG06 (K := K)) : SecondPairConst (K := K) :=
  secondPairConst_of secondPairConst34 secondPairConst16 (secondPairConstG0_of h4 h6)

end

end IntegrableSystems.CubeType.O2ConjS1
