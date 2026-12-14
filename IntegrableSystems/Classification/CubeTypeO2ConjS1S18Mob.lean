module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18MobPatA
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18MobPatB

/-!
# S1.8, O2F-86d `SecondPairMob`: assembly from the zero patterns

The lower zero pattern `(Z⁽¹⁾, Z⁽²⁾)` of `λ` is decided by `λ₁, λ₂, λ₁ + λ₂` and `λ₄, λ₅, λ₄ + λ₅`
(`l 0, l 1, l 0 + l 1`, `l 2, l 3, l 2 + l 3`). `SecondPairMob` excludes `g′ = 0` with level-two zero
`{4}`/`{6}`, which leaves 18 patterns.

* 15 patterns (`spmcase_*`, `CubeTypeO2ConjS1S18MobPatA`, `…PatB`): at the three-infinite configurations of
  `CubeTypeO2ConjS1S18SecondCfg` the pair identities are affine in `Kd` with a `p₂` term
  (`CubeTypeO2ConjS1S18MobCfg`), and a combination of them is a nonzero multiple of `p₂` (Props 65.10, 86.7).
  Not case (L) gives nonzero lower numerators: if one vanishes on a configuration, explicit evaluations
  give the case (L) values of `κ` (`typeL_mob_c0`, `…_c1`, `…_zero`, `…_g0`), or a contradiction.
* `{1,2,3,5}` (`spmcase_A_5`): the three-infinite rows are consistent; the rows of three two-infinite
  configurations (`spmyA5_i`, two lower slopes vanish identically) are not.
* **Open**: `SecondPairMob34`, `SecondPairMob16` (patterns `{3,4}`, `{1,6}`). The four lower slopes are
  linearly dependent, the three-infinite configurations degenerate, and the `J`-free rows of the
  two-infinite configurations are consistent (`scripts/cas/o2-conjS1/s18/sp2mob/out/dep_{34,16}.txt`: they fix
  `Kd`); the remaining pair identities involve `J` and `κ`.
* **`secondPairMob_of`**: the two open Props give `SecondPairMob` (characteristic zero).

The generated parts come from `scripts/cas/o2-conjS1/s18/sp2mob/` (`genmobcfg.py`, `genmobpat.py`,
`genmobdep.py`, `genmobasm.py`).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-- **Open (O2F-86d, pattern `{3,4}`).** -/
def SecondPairMob34 : Prop := ∀ (p₁ p₂ : K) (l μ : Fin 4 → K) (κ J Kd : Fin 2 → Fin 2 → K),
  p₁ ≠ 0 → p₂ ≠ 0 → Pat1 l μ → Pat2 l μ → l 0 ≠ 0 → l 0 + l 1 = 0 → l 2 = 0 →
  PairCons (bRule l ![0, p₁, 0] κ)
    ((X 7 - C p₂ * X 3) * aForm μ p₁ J + u3Form p₁ p₂ μ J Kd) → TypeL l ![0, p₁, 0] κ

/-- **Open (O2F-86d, pattern `{1,6}`).** -/
def SecondPairMob16 : Prop := ∀ (p₁ p₂ : K) (l μ : Fin 4 → K) (κ J Kd : Fin 2 → Fin 2 → K),
  p₁ ≠ 0 → p₂ ≠ 0 → Pat1 l μ → Pat2 l μ → l 0 = 0 → l 1 ≠ 0 → l 2 + l 3 = 0 →
  PairCons (bRule l ![0, p₁, 0] κ)
    ((X 7 - C p₂ * X 3) * aForm μ p₁ J + u3Form p₁ p₂ μ J Kd) → TypeL l ![0, p₁, 0] κ

/-- **O2F-86d from the two open pattern Props** (16 of the 18 patterns proved). -/
theorem secondPairMob_of [CharZero K] (h34 : SecondPairMob34 (K := K))
    (h16 : SecondPairMob16 (K := K)) : SecondPairMob (K := K) := by
  intro p₁ p₂ l μ κ J Kd hp1 hp2 h1 h2 hG hP
  by_cases ha : l 0 = 0 <;> by_cases hb : l 1 = 0 <;> by_cases hc : l 0 + l 1 = 0 <;>
    by_cases hd : l 2 = 0 <;> by_cases he : l 3 = 0 <;> by_cases hf : l 2 + l 3 = 0
  · exact h2.2.2.2.1.elim (absurd hd) (absurd he)
  · exact h2.2.2.2.1.elim (absurd hd) (absurd he)
  · exact absurd (by linear_combination hf - hd) he
  · exact absurd ⟨ha, hb, Or.inl hd⟩ hG
  · exact absurd (by linear_combination hf - he) hd
  · exact spmcase_A_5 p₁ p₂ l μ κ J Kd hp1 hp2 h2 ha hb hc hd he hf hP
  · exact absurd ⟨ha, hb, Or.inr hf⟩ hG
  · exact spmcase_A_e p₁ p₂ l μ κ J Kd hp1 hp2 h2 ha hb hc hd he hf hP
  · exact absurd (by linear_combination ha + hb) hc
  · exact absurd (by linear_combination ha + hb) hc
  · exact absurd (by linear_combination ha + hb) hc
  · exact absurd (by linear_combination ha + hb) hc
  · exact absurd (by linear_combination ha + hb) hc
  · exact absurd (by linear_combination ha + hb) hc
  · exact absurd (by linear_combination ha + hb) hc
  · exact absurd (by linear_combination ha + hb) hc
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
  · exact spmcase_1_4 p₁ p₂ l μ κ J Kd hp1 hp2 h2 ha hb hc hd he hf hP
  · exact absurd (by linear_combination hf - he) hd
  · exact spmcase_1_5 p₁ p₂ l μ κ J Kd hp1 hp2 h2 ha hb hc hd he hf hP
  · exact h16 p₁ p₂ l μ κ J Kd hp1 hp2 h1 h2 ha hb hf hP
  · exact spmcase_1_e p₁ p₂ l μ κ J Kd hp1 hp2 h2 ha hb hc hd he hf hP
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
  · exact spmcase_2_4 p₁ p₂ l μ κ J Kd hp1 hp2 h2 ha hb hc hd he hf hP
  · exact absurd (by linear_combination hf - he) hd
  · exact spmcase_2_5 p₁ p₂ l μ κ J Kd hp1 hp2 h2 ha hb hc hd he hf hP
  · exact spmcase_2_6 p₁ p₂ l μ κ J Kd hp1 hp2 h2 ha hb hc hd he hf hP
  · exact spmcase_2_e p₁ p₂ l μ κ J Kd hp1 hp2 h2 ha hb hc hd he hf hP
  · exact h2.2.2.2.1.elim (absurd hd) (absurd he)
  · exact h2.2.2.2.1.elim (absurd hd) (absurd he)
  · exact absurd (by linear_combination hf - hd) he
  · exact h34 p₁ p₂ l μ κ J Kd hp1 hp2 h1 h2 ha hc hd hP
  · exact absurd (by linear_combination hf - he) hd
  · exact spmcase_3_5 p₁ p₂ l μ κ J Kd hp1 hp2 h2 ha hb hc hd he hf hP
  · exact spmcase_3_6 p₁ p₂ l μ κ J Kd hp1 hp2 h2 ha hb hc hd he hf hP
  · exact spmcase_3_e p₁ p₂ l μ κ J Kd hp1 hp2 h2 ha hb hc hd he hf hP
  · exact h2.2.2.2.1.elim (absurd hd) (absurd he)
  · exact h2.2.2.2.1.elim (absurd hd) (absurd he)
  · exact absurd (by linear_combination hf - hd) he
  · exact spmcase_e_4 p₁ p₂ l μ κ J Kd hp1 hp2 h2 ha hb hc hd he hf hP
  · exact absurd (by linear_combination hf - he) hd
  · exact spmcase_e_5 p₁ p₂ l μ κ J Kd hp1 hp2 h2 ha hb hc hd he hf hP
  · exact spmcase_e_6 p₁ p₂ l μ κ J Kd hp1 hp2 h2 ha hb hc hd he hf hP
  · exact spmcase_e_e p₁ p₂ l μ κ J Kd hp1 hp2 h2 ha hb hc hd he hf hP

end

end IntegrableSystems.CubeType.O2ConjS1
