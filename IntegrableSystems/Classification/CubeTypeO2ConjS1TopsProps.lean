module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1TopsCfg
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18WDiv2

/-!
# S1.8: Propositions 86.9 and 87.3 from configurations of the cross-ratio family (O2F-86n, 86s)

Jet tower `docs/conjectures/o2-jet-tower.md` Propositions 86.9, 87.3; ticket table
`docs/formalization/o2-conjS-S18-tickets.md` §4.

Route (differs from the paper, which expands tops along a level data line to order `ε²`): in the
cross-ratio family `R = Q⁴𝔞 + Q⁵𝔟` (Proposition 86.11, `prop86_11_of`) with the W-form at slot `v`
(`wFormV`), two upper cubes with a level-one coincidence at slot `v` have exact tops `ψ(slot v)`
(`CubeTypeO2ConjS1Tops`); a configuration with nonzero slopes contradicts GA
(`CubeTypeO2ConjS1TopsCfg`). The hypotheses on `λ₄, λ₅, λ₆` become the diagonal conditions
`ρ∂₇Q ≠ 0` (`col1_d7_ne_zero`).

* Named Props (one configuration each, found by `scripts/cas/o2-conjS1/s18/tops_config.py`):
  `FamCfgV1` (`v = 1`), `FamCfgV2N` (`v = 2` with `ρ∂₇Q⁴ ≠ 0`), `FamCfgV3` (`v = 3`), `FamCfgV3L4`
  (`v = 3`, `λ₄ ≡ 0`). `FamCfgV2` (`v = 2` with `ρ∂₇Q⁵ ≠ 0`) is **proved** (`famCfgV2`, config C2).
* **`prop87_3_of`**: `FamCfgV3L4 → Prop87_3` (the case `v = 2` is proved here).
* **`prop86_9_of`**: `FamCfgV1 → FamCfgV2N → FamCfgV3 → Prop86_9` (characteristic zero).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower
open Function (update update_self update_of_ne)

noncomputable section

variable {K : Type*} [Field K]

/-- The common hypotheses: a GA member of the family with a W-form at slot `v`. -/
def FamGA (R Q4 Q5 w : MvPolynomial (Fin 8) K) (m : Fin 4 → K) (v : Fin 8) : Prop :=
  PolyMA R ∧ GenericAgree (evalP R) ∧ CrossFam R m Q4 Q5 ∧ mobDet m ≠ 0 ∧
    (m 0 ≠ 0 ∨ m 1 ≠ 0) ∧ InD2X0 w ∧
    (C (m 0) + C (m 1) * X v) * R =
      pderiv 7 R * nV m v + (X (oth v).1 - X v) * (X (oth v).2 - X v) * w

/-- **Configuration, `v = 2`, `ρ∂₇Q⁵ ≠ 0`, `ρ∂₇(Q⁴ + Q⁵) ≠ 0`** (proved, `famCfgV2`). -/
def FamCfgV2 : Prop := Infinite K → ∀ (R Q4 Q5 w : MvPolynomial (Fin 8) K) (m : Fin 4 → K),
  FamGA R Q4 Q5 w m 2 → col1 (pderiv 7 Q5) ≠ 0 → col1 (pderiv 7 Q4 + pderiv 7 Q5) ≠ 0 → False

/-- **Configuration, `v = 2`, `ρ∂₇Q⁴ ≠ 0`, `ρ∂₇(Q⁴ + Q⁵) ≠ 0`** (open; configuration `x₃ = x₁`,
`x₄ = x₂`, `x₁₃ = x₂₃`... cubes 1 and 4 of `tops_config.py 2 Q4,Q4+Q5`). -/
def FamCfgV2N : Prop := Infinite K → ∀ (R Q4 Q5 w : MvPolynomial (Fin 8) K) (m : Fin 4 → K),
  FamGA R Q4 Q5 w m 2 → col1 (pderiv 7 Q4) ≠ 0 → col1 (pderiv 7 Q4 + pderiv 7 Q5) ≠ 0 → False

/-- **Configuration, `v = 1`** (open; `tops_config.py 1 Q4+Q5,Q4` and `1 Q4+Q5,Q5`). -/
def FamCfgV1 : Prop := Infinite K → ∀ (R Q4 Q5 w : MvPolynomial (Fin 8) K) (m : Fin 4 → K),
  FamGA R Q4 Q5 w m 1 → col1 (pderiv 7 Q4 + pderiv 7 Q5) ≠ 0 →
    (col1 (pderiv 7 Q4) ≠ 0 ∨ col1 (pderiv 7 Q5) ≠ 0) → False

/-- **Configuration, `v = 3`** (open; `tops_config.py 3 Q4,Q5` and `3 Q4,Q4+Q5`). -/
def FamCfgV3 : Prop := Infinite K → ∀ (R Q4 Q5 w : MvPolynomial (Fin 8) K) (m : Fin 4 → K),
  FamGA R Q4 Q5 w m 3 → col1 (pderiv 7 Q4) ≠ 0 →
    (col1 (pderiv 7 Q5) ≠ 0 ∨ col1 (pderiv 7 Q4 + pderiv 7 Q5) ≠ 0) → False

/-- **Configuration, `v = 3`, `λ₄ ≡ 0`** (open; `Q⁴` is zero on the level-one diagonal but not
zero; `tops_config.py 3 Q5,Q4+Q5 P` gives one configuration for each plane `P` on which `∂₇Q⁴` may
vanish, none for all planes at once). -/
def FamCfgV3L4 : Prop := Infinite K → ∀ (R Q4 Q5 w : MvPolynomial (Fin 8) K) (m : Fin 4 → K),
  FamGA R Q4 Q5 w m 3 → rename levelMap Q4 = 0 → Q4 ≠ 0 → col1 (pderiv 7 Q5) ≠ 0 →
    col1 (pderiv 7 Q4 + pderiv 7 Q5) ≠ 0 → False

theorem oth_two : oth (2 : Fin 8) = (1, 3) := by decide

theorem famCfgV2 : FamCfgV2 (K := K) := by
  intro _ R Q4 Q5 w m ⟨hR, hga, hF, hmd, hm, hw, hW⟩ d5 d45
  rw [oth_two] at hW
  exact false_cfgC2 hR hga hF hmd hm hW hw d5 d45

/-! ## From the λ-conditions to the diagonal conditions -/

theorem rename_eq_zero_of_lam {R Q4 Q5 : MvPolynomial (Fin 8) K} {m : Fin 4 → K} (E : ExitData R)
    (hD : E.eD ≠ 0) (hm : m 0 ≠ 0 ∨ m 1 ≠ 0) (hF : CrossFam R m Q4 Q5) :
    (E.lam 4 = 0 ↔ rename levelMap Q4 = 0) ∧ (E.lam 5 = 0 ↔ rename levelMap Q5 = 0) ∧
      (E.lam 6 = 0 ↔ rename levelMap (Q4 + Q5) = 0) := by
  have hN := nLev_ne_zero hm
  refine ⟨?_, ?_, ?_⟩
  · rw [lam_eq_zero_iff E hD, lgrad_fam_four hF, mul_eq_zero, or_iff_left hN]
  · rw [lam_eq_zero_iff E hD, lgrad_fam_five hF, mul_eq_zero, or_iff_left hN]
  · rw [lam_eq_zero_iff E hD, lgrad_fam_six hF, neg_eq_zero, mul_eq_zero, or_iff_left hN]

theorem inW2_of_fam {R Q4 Q5 : MvPolynomial (Fin 8) K} {m : Fin 4 → K} (hF : CrossFam R m Q4 Q5)
    (h4 : rename levelMap Q4 = 0) (h5 : rename levelMap Q5 = 0) : InW2 R := by
  have m4 : Q4 ∈ levelIdeal (K := K) := typeAlpha_iff_mem_levelIdeal.mp h4
  have m5 : Q5 ∈ levelIdeal (K := K) := typeAlpha_iff_mem_levelIdeal.mp h5
  have a : (X 4 - X 6 : MvPolynomial (Fin 8) K) ∈ levelIdeal (K := K) :=
    Ideal.subset_span (by simp)
  have b : (X 5 - X 6 : MvPolynomial (Fin 8) K) ∈ levelIdeal (K := K) :=
    Ideal.subset_span (by simp)
  rw [InW2, hF.eq, pow_two]
  refine Ideal.add_mem _ ?_ ?_
  · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul m4 a)
  · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul m5 b)

/-! ## Proposition 87.3 -/

theorem not_isUnit_X_sub_X {i j : Fin 8} (h : i ≠ j) : ¬ IsUnit (X i - X j : MvPolynomial (Fin 8) K) := by
  intro hu
  obtain ⟨c, -, hc⟩ := (isUnit_iff_eq_C_of_isReduced).mp hu
  have := congrArg (pderiv i) hc
  simp [pderiv_X, Pi.single_apply, h] at this

theorem not_isUnit_nX0 {m : Fin 4 → K} (hm : m 0 ≠ 0 ∨ m 1 ≠ 0) :
    ¬ IsUnit (nX0 m 4) := by
  intro hu
  obtain ⟨c, -, hc⟩ := (isUnit_iff_eq_C_of_isReduced).mp hu
  have h1 := congrArg (pderiv 4) hc
  simp only [nX0, map_add, Derivation.leibniz, pderiv_X, pderiv_C, Pi.single_apply, smul_eq_mul,
    mul_zero, add_zero, map_zero] at h1
  simp at h1
  rcases hm with h0 | h0
  · have := congrArg (eval (fun _ ↦ (0 : K))) h1
    simp at this; exact h0 this
  · have h2 := congrArg (eval (fun _ ↦ (1 : K))) h1
    have h3 := congrArg (eval (fun _ ↦ (0 : K))) h1
    simp at h2 h3; rw [h3, zero_add] at h2; exact h0 h2

theorem q4_ne_zero_of_irr {R Q4 Q5 : MvPolynomial (Fin 8) K} {m : Fin 4 → K}
    (hF : CrossFam R m Q4 Q5) (hm : m 0 ≠ 0 ∨ m 1 ≠ 0) (hirr : Irreducible R) : Q4 ≠ 0 := by
  intro h0
  have e : R = (Q5 * nX0 m 4) * (X 5 - X 6) := by rw [hF.eq, h0]; ring
  rw [e] at hirr
  rcases hirr.isUnit_or_isUnit rfl with h | h
  · exact not_isUnit_nX0 hm (isUnit_of_mul_isUnit_right h)
  · exact not_isUnit_X_sub_X (by decide) h

/-- **O2F-86s. Proposition 87.3 from the open configuration `v = 3`** (the case `v = 2` is proved by
configuration C2). -/
theorem prop87_3_of [Infinite K] (h3 : FamCfgV3L4 (K := K)) : Prop87_3 (K := K) := by
  intro R E m v hS hmd _ hl4 hv ⟨w, hw, hW⟩ ⟨Q4, Q5, h4, h5, hR⟩
  have hF : CrossFam R m Q4 Q5 := ⟨h4, h5, hR⟩
  have hm := hS.psi.1
  obtain ⟨e4, e5, e6⟩ := rename_eq_zero_of_lam E hS.eD hm hF
  have r4 : rename levelMap Q4 = 0 := e4.mp hl4
  have r5 : rename levelMap Q5 ≠ 0 := fun h ↦ hS.ord.2 (inW2_of_fam hF r4 h)
  have r45 : rename levelMap (Q4 + Q5) ≠ 0 := by rwa [map_add, r4, zero_add]
  have hv' : v ∈ ({1, 2, 3} : Finset (Fin 8)) := by rcases hv with rfl | rfl <;> decide
  obtain ⟨-, d5, d45⟩ := col1_d7_ne_zero hm hF hv' hW
  have hG : FamGA R Q4 Q5 w m v := ⟨hS.ma, hS.ga, hF, hmd, hm, hw, hW⟩
  rcases hv with rfl | rfl
  · exact famCfgV2 ‹_› R Q4 Q5 w m hG (d5 r5) (d45 r45)
  · exact h3 ‹_› R Q4 Q5 w m hG r4 (q4_ne_zero_of_irr hF hm hS.irr) (d5 r5) (d45 r45)

/-! ## Proposition 86.9 -/

/-- **O2F-86n. Proposition 86.9 from the open configurations** (characteristic zero). -/
theorem prop86_9_of [CharZero K] (h1 : FamCfgV1 (K := K)) (h2 : FamCfgV2N (K := K))
    (h3 : FamCfgV3 (K := K)) : Prop86_9 (K := K) := by
  intro R E m v hS hmd hg hsupp hcase
  have hinf : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hv : v ∈ ({1, 2, 3} : Finset (Fin 8)) := by
    rcases hcase with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  obtain ⟨w, hw, hW⟩ := wFormV R E m v hS hmd hv hsupp
  obtain ⟨Q4, Q5, h4, h5, hR⟩ := prop86_11_of R E m v hS hmd hg hv ⟨w, hw, hW⟩
  have hF : CrossFam R m Q4 Q5 := ⟨h4, h5, hR⟩
  have hm := hS.psi.1
  obtain ⟨e4, e5, e6⟩ := rename_eq_zero_of_lam E hS.eD hm hF
  obtain ⟨d4, d5, d45⟩ := col1_d7_ne_zero hm hF hv hW
  have hG : FamGA R Q4 Q5 w m v := ⟨hS.ma, hS.ga, hF, hmd, hm, hw, hW⟩
  rcases hcase with ⟨rfl, hl6⟩ | ⟨rfl, hl4⟩ | ⟨rfl, hl4, hl6⟩
  · have r45 : rename levelMap (Q4 + Q5) ≠ 0 := fun h ↦ hl6 (e6.mpr h)
    have r : rename levelMap Q4 ≠ 0 ∨ rename levelMap Q5 ≠ 0 := by
      by_contra hc
      push Not at hc
      exact r45 (by rw [map_add, hc.1, hc.2, add_zero])
    exact h1 hinf R Q4 Q5 w m hG (d45 r45) (r.imp d4 d5)
  · have r4 : rename levelMap Q4 ≠ 0 := fun h ↦ hl4 (e4.mpr h)
    have r : rename levelMap Q5 ≠ 0 ∨ rename levelMap (Q4 + Q5) ≠ 0 := by
      by_contra hc
      push Not at hc
      exact r4 (by rw [show Q4 = (Q4 + Q5) - Q5 by ring, map_sub, hc.1, hc.2, sub_zero])
    exact h3 hinf R Q4 Q5 w m hG (d4 r4) (r.imp d5 d45)
  · have r4 : rename levelMap Q4 ≠ 0 := fun h ↦ hl4 (e4.mpr h)
    have r45 : rename levelMap (Q4 + Q5) ≠ 0 := fun h ↦ hl6 (e6.mpr h)
    exact h2 hinf R Q4 Q5 w m hG (d4 r4) (d45 r45)

end

end IntegrableSystems.CubeType.O2ConjS1
