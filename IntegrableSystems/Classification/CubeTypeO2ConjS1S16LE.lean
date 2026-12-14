module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S16LD
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S16Sing
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Thm631TowerProof

/-!
# S1.6, case (L): reduction of `Prop63_2R` and `Prop63_3R` to `Prop63_2Sing`, `Prop63_3Sing` (lane L58)

Jet tower `docs/conjectures/o2-jet-tower.md` §63 (Propositions 63.2, 63.3).

* `pderiv0_eq_zero_of_zup_zLo`: if `E.ZUp v` and `¬ E.ZLo v` (`λ_v ≢ 0` on lower points but `λ_v(a′) ≡ 0`),
  then `∂₀ eN = ∂₀ eD = 0`.
* `prop63_3_exact`: closes the two exact classes `(4, 34)` and `(6, 16)` of Proposition 63.3 directly
  via `pderiv0_eq_zero_of_zup_zLo`, `ε₁ ≡ 0`, and `L563Hyp ∨ T631Hyp s` (`lemma56_3g`, `thm63_1`).
* `prop63_2R_of`, `prop63_3R_of`, `s1_6_of_sing`: discharges `Prop63_2R`, `Prop63_3R`, and `S1_6`
  modulo `Thm55Excl`, `Thm57U`, `Prop63_2Sing`, `Prop63_3Sing`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower

noncomputable section

variable {K : Type*} [Field K]

/-- If `λ_v ≢ 0` on lower points (`¬ E.ZLo v`) and `λ_v(a′) ≡ 0` (`E.ZUp v`), then the exit is
independent of `a₀`: `∂₀ eN = 0` and `∂₀ eD = 0`. -/
theorem pderiv0_eq_zero_of_zup_zLo [CharZero K] {R : MvPolynomial (Fin 8) K} (E : ExitData R)
    (hD : E.eD ≠ 0) {v : Fin 8} (hLo : ¬ E.ZLo v) (hUp : E.ZUp v) :
    pderiv 0 E.eN = 0 ∧ pderiv 0 E.eD = 0 := by
  have w0 : pderiv 0 E.eN * E.eD - E.eN * pderiv 0 E.eD = 0 := by
    by_contra hW
    exact hLo (E.eq_zero_of_aeval_upPt hD hW hUp)
  exact pderiv_eq_zero_of_wr E.cop w0

private theorem s16le_grad_zero {R : MvPolynomial (Fin 8) K} (E : ExitData R) {i : Fin 3}
    (h : E.epsP i = 0) (b : Fin 3 → K) (hb : eval b E.eD ≠ 0) : E.exitGrad b i = 0 := by
  rw [E.exitGrad_eq b hb, h, map_zero, zero_div]

/-- **Proposition 63.3, exact classes `(4, 34)` and `(6, 16)`**: when `{1, 2, 3} ∩ Z_lo = ∅`,
`E.ZUp v₀` for some `v₀ ∈ {1, 2, 3}`, and `λ_k ≠ 0` for `k ∈ {4, 5, 6} \ {s}`, either `L563Hyp`
or `T631Hyp (![4, 5, 6] s)` holds. -/
theorem prop63_3_exact [CharZero K] {R : MvPolynomial (Fin 8) K} {E : ExitData R}
    (hS : S16Setting R E) (hLow : LowLin R E)
    {v₀ : Fin 8} (hLo0 : ¬ E.ZLo v₀) (hUp0 : E.ZUp v₀)
    (h123 : ∀ k : Fin 3, E.lam (![1, 2, 3] k) ≠ 0)
    (s : Fin 3) (hs : ∀ k : Fin 3, k ≠ s → E.lam (![4, 5, 6] k) ≠ 0) :
    L563Hyp R E ∨ T631Hyp R E (![4, 5, 6] s) := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  obtain ⟨p0N, p0D⟩ := pderiv0_eq_zero_of_zup_zLo E hS.eD hLo0 hUp0
  have w0 : E.epsP 0 = 0 := by simp [ExitData.epsP, p0N, p0D]
  obtain ⟨g, hg, hgen⟩ := genPt hS.ma hS.ord.1 hS.notC E hS.eD hLow 0 s
    (fun k _ ↦ h123 k) hs
  have w1 : E.epsP 1 = 0 := by
    refine eq_zero_of_generic hg fun a ha ↦ ?_
    have hga := hgen a ha
    obtain ⟨hDa, -, hZL, -, -, -⟩ := id hga
    obtain ⟨-, -, -, -, hc, -, -⟩ := hga.data hS (fun k _ ↦ h123 k) hs
    have hc0 : E.exitGrad a 1 * lam6 (E.lamAt a) 0 = 0 := by
      have := hc 0; simpa [cvec] using this
    have hl1_ne : lam6 (E.lamAt a) 0 ≠ 0 := fun h0 ↦ h123 0 ((hZL 0).mpr h0)
    have he1 : E.exitGrad a 1 = 0 := (mul_eq_zero.mp hc0).resolve_right hl1_ne
    rw [E.exitGrad_eq a hDa] at he1
    exact (div_eq_zero_iff.mp he1).resolve_right (pow_ne_zero 2 hDa)
  have wr1 : pderiv 1 E.eN * E.eD - E.eN * pderiv 1 E.eD = 0 := by
    have : E.eN * pderiv 1 E.eD - E.eD * pderiv 1 E.eN = 0 := w1
    linear_combination -this
  obtain ⟨p1N, p1D⟩ := pderiv_eq_zero_of_wr E.cop wr1
  by_cases w2 : E.epsP 2 = 0
  · left
    refine ⟨g, hg, fun a ha ↦ ?_⟩
    obtain ⟨hDa, -, -, -, hLa, -⟩ := hgen a ha
    have e1 := s16le_grad_zero E w1 a hDa
    have e2 := s16le_grad_zero E w2 a hDa
    refine ⟨e1, e2, ?_⟩
    rw [hLa]
    exact linRule_eq_bRule_zero _ _ 0 s e1 e2
  · right
    refine ⟨p0N, p0D, p1N, p1D, fun h ↦ w2 ?_, g, hg, fun a ha ↦ ?_⟩
    · simp only [ExitData.epsP]; linear_combination -h
    · obtain ⟨hDa, -, -, -, hLa, -⟩ := hgen a ha
      rw [hLa, s16le_grad_zero E w0 a hDa, s16le_grad_zero E w1 a hDa]
      exact linRule_eq_slot _ 0 s _

/-- **Proposition 63.2 (`Prop63_2R`) from `Prop63_2Sing`** (discharges the regular sub-branches via
`lemma56_3g` and `thm63_1`). -/
theorem prop63_2R_of [CharZero K] (hSing : Prop63_2Sing (K := K)) : Prop63_2R (K := K) := by
  intro R E hS h13 hLow
  by_cases h563 : L563Hyp R E
  · exact Or.inr (Or.inl ⟨0, by decide, linFactor_of_l563 lemma56_3g hS h563⟩)
  by_cases h631 : ∃ s ∈ ({4, 5, 6} : Finset (Fin 8)), T631Hyp R E s
  · obtain ⟨s, hs, hT⟩ := h631
    exact Or.inr (Or.inl ⟨s, by simp at hs ⊢; tauto, linFactor_of_t631 thm63_1 hS hs hT⟩)
  push Not at h631
  have ⟨hA, hB⟩ := hSing R E hS hLow h563 h631
  rcases h13 with h | h
  · exact Or.inr (Or.inl ⟨1, by decide, hA h⟩)
  · exact Or.inr (Or.inl ⟨3, by decide, hB h⟩)

/-- **Proposition 63.3 (`Prop63_3R`) from `Prop63_3Sing`** (closes `(4, 34)` and `(6, 16)` exactly
and discharges the regular sub-branches via `lemma56_3g` and `thm63_1`). -/
theorem prop63_3R_of [CharZero K] (hSing : Prop63_3Sing (K := K)) : Prop63_3R (K := K) := by
  intro R E hS h46 hLow
  by_cases h563 : L563Hyp R E
  · exact Or.inr (Or.inl ⟨0, by decide, linFactor_of_l563 lemma56_3g hS h563⟩)
  by_cases h631 : ∃ s ∈ ({4, 5, 6} : Finset (Fin 8)), T631Hyp R E s
  · obtain ⟨s, hs, hT⟩ := h631
    exact Or.inr (Or.inl ⟨s, by simp at hs ⊢; tauto, linFactor_of_t631 thm63_1 hS hs hT⟩)
  push Not at h631
  rcases h46 with ⟨hU34, hL4 | hL34⟩ | ⟨hU16, hL6 | hL16⟩
  · -- Class `(4, 34)`: exact via `prop63_3_exact`
    have hLo3 : ¬ E.ZLo 3 := fun h ↦ by
      have := (hL4 3 (by decide)).mp h; revert this; decide
    have hUp3 : E.ZUp 3 := (hU34 3 (by decide)).mpr (by decide)
    have h123 : ∀ k : Fin 3, E.lam (![1, 2, 3] k) ≠ 0 := fun k hk ↦ by
      fin_cases k
      · have := (hL4 1 (by decide)).mp hk; revert this; decide
      · have := (hL4 2 (by decide)).mp hk; revert this; decide
      · have := (hL4 3 (by decide)).mp hk; revert this; decide
    have hs : ∀ k : Fin 3, k ≠ 0 → E.lam (![4, 5, 6] k) ≠ 0 := fun k hk h0 ↦ by
      fin_cases k
      · exact hk rfl
      · have := (hL4 5 (by decide)).mp h0; revert this; decide
      · have := (hL4 6 (by decide)).mp h0; revert this; decide
    rcases prop63_3_exact hS hLow hLo3 hUp3 h123 0 hs with h | h
    · exact absurd h h563
    · exact absurd h (h631 4 (by decide))
  · exact Or.inr (Or.inr (Or.inl ((hSing R E hS hLow h563 h631).1 ⟨hU34, hL34⟩)))
  · -- Class `(6, 16)`: exact via `prop63_3_exact`
    have hLo1 : ¬ E.ZLo 1 := fun h ↦ by
      have := (hL6 1 (by decide)).mp h; revert this; decide
    have hUp1 : E.ZUp 1 := (hU16 1 (by decide)).mpr (by decide)
    have h123 : ∀ k : Fin 3, E.lam (![1, 2, 3] k) ≠ 0 := fun k hk ↦ by
      fin_cases k
      · have := (hL6 1 (by decide)).mp hk; revert this; decide
      · have := (hL6 2 (by decide)).mp hk; revert this; decide
      · have := (hL6 3 (by decide)).mp hk; revert this; decide
    have hs : ∀ k : Fin 3, k ≠ 2 → E.lam (![4, 5, 6] k) ≠ 0 := fun k hk h0 ↦ by
      fin_cases k
      · have := (hL6 4 (by decide)).mp h0; revert this; decide
      · have := (hL6 5 (by decide)).mp h0; revert this; decide
      · exact hk rfl
    rcases prop63_3_exact hS hLow hLo1 hUp1 h123 2 hs with h | h
    · exact absurd h h563
    · exact absurd h (h631 6 (by decide))
  · exact Or.inr (Or.inr (Or.inr ((hSing R E hS hLow h563 h631).2 ⟨hU16, hL16⟩)))

/-- **S1.6 from `Thm55Excl`, `Thm57U`, and the singular branches `Prop63_2Sing`, `Prop63_3Sing`.** -/
theorem s1_6_of_sing [CharZero K] (h55 : Thm55Excl (K := K)) (hU : Thm57U (K := K))
    (h632 : Prop63_2Sing (K := K)) (h633 : Prop63_3Sing (K := K)) : S1_6 (K := K) :=
  s1_6_of_L h55 hU (prop63_2R_of h632) (prop63_3R_of h633) thm63_1

end

end IntegrableSystems.CubeType.O2ConjS1
