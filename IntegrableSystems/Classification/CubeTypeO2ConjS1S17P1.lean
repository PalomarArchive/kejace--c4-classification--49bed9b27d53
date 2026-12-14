module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S17P1G1
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S17P1G2a
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S17P1G2b
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S17P1B4
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S17P1B5
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S17P1B6
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S17LR
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S17LK
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S17Prop582

/-!
# S1.7: Propositions 58.1 and 64.2 at pair level (O2F-82, lane L51)

Jet tower `docs/conjectures/o2-jet-tower.md` §58 (Proposition 58.1), §64 (Proposition 64.2, in the
corrected three-way form of lane L34). Named steps `Prop58_1`, `Prop64_2` of
`CubeTypeO2ConjS1S17LU`.

Write `l = (0, 0, a, b)`, `λ′ = (0, 0, c, d)` and `δᵢ = a·κᵢ₁ − b·κᵢ₀` (`i = 0, 1`). Then
`λ | K` iff `δ₀ = δ₁ = 0` (`p51_dvd`). If `δ ≠ 0`, the configuration lemmas of
`CubeTypeO2ConjS1S17P1Cfg` give `κ̃ = 0`:

* generic `λ` (`a, b, a + b ≠ 0`, Proposition 58.1): `κ̃₀₁ = κ̃₁₁ = 0` from the lower faces `0, 2`
  (face `1` if `c ≠ 0`, face `3` if `d ≠ 0`); `κ̃₀₀ = κ̃₁₀ = 0` from the lower faces `1, 2` if
  `d ≠ 0`, else from `2, 3` (`c + d = c ≠ 0`);
* `B₄` (`a = 0`, so `c = 0`, `d ≠ 0`): faces `0, 2` and then `0, 3`;
* `B₅` (`b = 0`, so `d = 0`, `c ≠ 0`): faces `0, 2` and `2, 3`;
* `B₆` (`a + b = 0`, so `c + d = 0`): faces `0, 3`, `1, 3`, and `0, 3` again.

So at pair level `Prop64_2` holds in the stronger form `κ̃ = 0 ∨ λ | K` (the branch `κ = 0` is a case
of `λ | K`).

* **`prop58_1`**, **`prop64_2`** (characteristic zero).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

private theorem p51_vec {l : Fin 4 → K} (h0 : l 0 = 0) (h1 : l 1 = 0) :
    l = ![0, 0, l 2, l 3] := by
  funext i; fin_cases i <;> simp [h0, h1]

/-- **`λ | K` from `δ = 0`.** -/
theorem p51_dvd {a b : K} {κ : Fin 2 → Fin 2 → K} (hab : a ≠ 0 ∨ b ≠ 0)
    (h0 : a * κ 0 1 - b * κ 0 0 = 0) (h1 : a * κ 1 1 - b * κ 1 0 = 0) :
    lamLin ![0, 0, a, b] ∣ bRule ![0, 0, a, b] 0 κ := by
  by_cases hb : b = 0
  · have ha : a ≠ 0 := hab.resolve_right (not_not.mpr hb)
    subst hb
    have e01 : κ 0 1 = 0 := by
      rcases mul_eq_zero.mp (by linear_combination h0 : a * κ 0 1 = 0) with h | h
      · exact absurd h ha
      · exact h
    have e11 : κ 1 1 = 0 := by
      rcases mul_eq_zero.mp (by linear_combination h1 : a * κ 1 1 = 0) with h | h
      · exact absurd h ha
      · exact h
    refine ⟨X 7 + C (κ 0 0 / a) * (X 1 - X 3) + C (κ 1 0 / a) * (X 2 - X 3), ?_⟩
    have c00 : C (κ 0 0) = C (κ 0 0 / a) * (C a : MvPolynomial (Fin 8) K) := by
      rw [← map_mul, div_mul_cancel₀ _ ha]
    have c10 : C (κ 1 0) = C (κ 1 0 / a) * (C a : MvPolynomial (Fin 8) K) := by
      rw [← map_mul, div_mul_cancel₀ _ ha]
    simp only [bRule, lamLin, e01, e11, Pi.zero_apply, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_zero, zero_mul, mul_zero, sub_zero, add_zero, zero_add]
    rw [c00, c10]
    ring
  · refine ⟨X 7 + C (κ 0 1 / b) * (X 1 - X 3) + C (κ 1 1 / b) * (X 2 - X 3), ?_⟩
    have c01 : C (κ 0 1) = C (κ 0 1 / b) * (C b : MvPolynomial (Fin 8) K) := by
      rw [← map_mul, div_mul_cancel₀ _ hb]
    have c11 : C (κ 1 1) = C (κ 1 1 / b) * (C b : MvPolynomial (Fin 8) K) := by
      rw [← map_mul, div_mul_cancel₀ _ hb]
    have c00 : C (κ 0 0) = C (κ 0 1 / b) * (C a : MvPolynomial (Fin 8) K) := by
      rw [← map_mul]; congr 1; field_simp; linear_combination -h0
    have c10 : C (κ 1 0) = C (κ 1 1 / b) * (C a : MvPolynomial (Fin 8) K) := by
      rw [← map_mul]; congr 1; field_simp; linear_combination -h1
    simp only [bRule, lamLin, Pi.zero_apply, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_zero, zero_mul, mul_zero, sub_zero, add_zero, zero_add]
    rw [c00, c10, c01, c11]
    ring

private theorem p51_ev {P Q : MvPolynomial (Fin 6) K} (h : P = Q) (p : Fin 6 → K) :
    eval p P = eval p Q := by rw [h]

/-- Coefficients of `κ̃₀₁·s + (κ̃₀₁ + κ̃₁₁)·r`. -/
private theorem p51_t01 {κt : Fin 2 → Fin 2 → K}
    (h : (C (κt 0 1) * X 3 + C (κt 0 1) * X 4 + C (κt 1 1) * X 4 : MvPolynomial (Fin 6) K) = 0) :
    κt 0 1 = 0 ∧ κt 1 1 = 0 := by
  have e1 := p51_ev h ![0, 0, 0, 1, 0, 0]
  have e2 := p51_ev h ![0, 0, 0, 0, 1, 0]
  simp at e1 e2
  exact ⟨e1, by linear_combination e2 - e1⟩

/-- Coefficients of `κ̃₀₀·s + κ̃₁₀·r`. -/
private theorem p51_t00 {κt : Fin 2 → Fin 2 → K}
    (h : (C (κt 0 0) * X 3 + C (κt 1 0) * X 4 : MvPolynomial (Fin 6) K) = 0) :
    κt 0 0 = 0 ∧ κt 1 0 = 0 := by
  have e1 := p51_ev h ![0, 0, 0, 1, 0, 0]
  have e2 := p51_ev h ![0, 0, 0, 0, 1, 0]
  simp at e1 e2
  exact ⟨e1, e2⟩

private theorem p51_kt {κt : Fin 2 → Fin 2 → K} (h00 : κt 0 0 = 0) (h01 : κt 0 1 = 0)
    (h10 : κt 1 0 = 0) (h11 : κt 1 1 = 0) : κt = 0 := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

private theorem p51_l_ne {a b : K} (h : a ≠ 0 ∨ b ≠ 0) : (![0, 0, a, b] : Fin 4 → K) ≠ 0 := by
  intro h0
  rcases h with h | h
  · exact h (by simpa using congrFun h0 2)
  · exact h (by simpa using congrFun h0 3)

/-- **Proposition 58.1 (pair level)**: `C₀ ≡ 0` or `λ | K`. -/
theorem prop58_1 [CharZero K] : Prop58_1 (K := K) := by
  intro l l' κ κt h0 h1 h4 h5 h6 h0' h1' hl' hP
  rw [p51_vec h0 h1] at hP ⊢
  rw [p51_vec h0' h1'] at hP hl'
  set a := l 2
  set b := l 3
  set c := l' 2
  set d := l' 3
  have ha : a ≠ 0 := by simpa [lam6] using h4
  have hb : b ≠ 0 := by simpa [lam6] using h5
  have hab : a + b ≠ 0 := by
    intro h; apply h6; simp only [lam6]; simp; linear_combination -h
  have hcd : c ≠ 0 ∨ d ≠ 0 := by
    by_contra hc; push Not at hc; apply hl'; rw [hc.1, hc.2]; funext i; fin_cases i <;> rfl
  have hl := p51_l_ne (Or.inl ha : a ≠ 0 ∨ b ≠ 0)
  by_cases hδ : a * κ 0 1 - b * κ 0 0 = 0 ∧ a * κ 1 1 - b * κ 1 0 = 0
  · exact Or.inr (p51_dvd (Or.inl ha) hδ.1 hδ.2)
  left
  have hδ' : a * κ 0 1 - b * κ 0 0 ≠ 0 ∨ a * κ 1 1 - b * κ 1 0 ≠ 0 := by tauto
  have h1x : κt 0 1 = 0 ∧ κt 1 1 = 0 := by
    by_cases hc : c = 0
    · exact p51_t01 (p51_g02d hP hl ha hb hab (hcd.resolve_left (not_not.mpr hc)) hδ')
    · exact p51_t01 (p51_g02c hP hl ha hb hab hc hδ')
  have h0x : κt 0 0 = 0 ∧ κt 1 0 = 0 := by
    by_cases hd : d = 0
    · have hc : c ≠ 0 := hcd.resolve_right (not_not.mpr hd)
      exact p51_t00 (p51_g23cd hP hl ha hb hab (by rw [hd, add_zero]; exact hc) hδ')
    · exact p51_t00 (p51_g12d hP hl ha hb hab hd hδ')
  exact p51_kt h0x.1 h1x.1 h0x.2 h1x.2

/-- **Proposition 64.2 (pair level, corrected)**: `C₀ ≡ 0`, or `K = 0`, or `λ | K`. In fact
`C₀ ≡ 0` or `λ | K`. -/
theorem prop64_2 [CharZero K] : Prop64_2 (K := K) := by
  intro l l' κ κt h0 h1 h0' h1' hl hl' hpat hsub hP
  rw [p51_vec h0 h1] at hP hl ⊢
  rw [p51_vec h0' h1'] at hP hl'
  have hsub' := hsub
  rw [p51_vec h0 h1, p51_vec h0' h1'] at hsub'
  set a := l 2
  set b := l 3
  set c := l' 2
  set d := l' 3
  have hab0 : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h; push Not at h; apply hl; rw [h.1, h.2]; funext i; fin_cases i <;> rfl
  have hcd0 : c ≠ 0 ∨ d ≠ 0 := by
    by_contra h; push Not at h; apply hl'; rw [h.1, h.2]; funext i; fin_cases i <;> rfl
  by_cases hδ : a * κ 0 1 - b * κ 0 0 = 0 ∧ a * κ 1 1 - b * κ 1 0 = 0
  · exact Or.inr (Or.inr (p51_dvd hab0 hδ.1 hδ.2))
  left
  rcases hpat with hp | hp | hp
  · -- `B₄`: `a = 0`
    have ha : a = 0 := by simpa [lam6] using hp
    have hc : c = 0 := by simpa [lam6] using hsub' 3 (by simpa [lam6] using ha)
    have hb : b ≠ 0 := hab0.resolve_left (not_not.mpr ha)
    have hd : d ≠ 0 := hcd0.resolve_left (not_not.mpr hc)
    rw [ha] at hP hδ
    rw [hc] at hP
    have hδ' : κ 0 0 ≠ 0 ∨ κ 1 0 ≠ 0 := by
      by_contra h; push Not at h; apply hδ; rw [h.1, h.2]; simp
    have hl := p51_l_ne (Or.inr hb : (0 : K) ≠ 0 ∨ b ≠ 0)
    have h1x := p51_t01 (p51_b4_02 (a := 0) (c := 0) hP hl hb hd hδ')
    have h0x := p51_b4_03 (a := 0) (c := 0) hP hl h1x.1 h1x.2 hb hd hδ'
    have e1 := p51_ev h0x ![0, 0, 0, 1, 0, 0]
    have e2 := p51_ev h0x ![0, 0, 0, 0, 0, 1]
    simp at e1 e2
    have t00 : κt 0 0 = 0 := e1.resolve_left hb
    exact p51_kt t00 h1x.1 (by linear_combination -e2 - t00) h1x.2
  · -- `B₅`: `b = 0`
    have hb : b = 0 := by simpa [lam6] using hp
    have hd : d = 0 := by simpa [lam6] using hsub' 4 (by simpa [lam6] using hb)
    have ha : a ≠ 0 := hab0.resolve_right (not_not.mpr hb)
    have hc : c ≠ 0 := hcd0.resolve_right (not_not.mpr hd)
    rw [hb] at hP hδ
    rw [hd] at hP
    have hδ' : κ 0 1 ≠ 0 ∨ κ 1 1 ≠ 0 := by
      by_contra h; push Not at h; apply hδ; rw [h.1, h.2]; simp
    have hl := p51_l_ne (Or.inl ha : a ≠ 0 ∨ (0 : K) ≠ 0)
    have h1x := p51_t01 (p51_b5_02 (b := 0) (d := 0) hP hl ha hc hδ')
    have h0x := p51_t00 (p51_b5_23 (b := 0) (d := 0) hP hl ha hc hδ')
    exact p51_kt h0x.1 h1x.1 h0x.2 h1x.2
  · -- `B₆`: `a + b = 0`
    have hb : b = -a := by
      have : -a - b = 0 := by simpa [lam6] using hp
      linear_combination -this
    have hd : d = -c := by
      have : -c - d = 0 := by simpa [lam6] using hsub' 5 (by simpa [lam6] using hp)
      linear_combination -this
    have ha : a ≠ 0 := by
      rcases hab0 with h | h
      · exact h
      · intro h'; apply h; rw [hb, h', neg_zero]
    have hc : c ≠ 0 := by
      rcases hcd0 with h | h
      · exact h
      · intro h'; apply h; rw [hd, h', neg_zero]
    rw [hb] at hP hδ
    rw [hd] at hP
    have hδ' : κ 0 0 + κ 0 1 ≠ 0 ∨ κ 1 0 + κ 1 1 ≠ 0 := by
      by_contra h; push Not at h; apply hδ
      constructor
      · linear_combination a * h.1
      · linear_combination a * h.2
    have hl := p51_l_ne (Or.inl ha : a ≠ 0 ∨ -a ≠ 0)
    have h1x := p51_t01 (p51_b6_03 (b := 0) (d := 0) hP hl ha hc hδ')
    have h00 : κt 0 0 = 0 := by
      have := p51_b6_13 (b := 0) (d := 0) hP hl ha hc hδ'
      simpa using p51_ev this 0
    have h10 : κt 1 0 = 0 := by
      have := p51_b6_03t (b := 0) (d := 0) hP hl h00 h1x.1 h1x.2 ha hc hδ'
      simpa using p51_ev this 0
    exact p51_kt h00 h1x.1 h10 h1x.2

/-- **Theorem 64.5, case (U) (closed)** (O2F-82): every `E₄` rule with trivial upper jet
has a factor `X₇ − y*`. -/
theorem thm64U [CharZero K] : Thm64U (K := K) :=
  thm64U_of prop45_2U prop58_1 prop64_2 rem47_1Shape rem47_1K prop58_2R lemma45_1R

end

end IntegrableSystems.CubeType.O2ConjS1
