module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18FirstCN
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18FirstC1
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18FirstC2
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18FirstC3
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18FirstCA
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18

/-!
# S1.8, first pair, constant exit (O2F-86a): assembly over the lower zero patterns

`FirstPairConst` (`docs/formalization/o2-conjS-S18-tickets.md` §3) from the generated pattern lemmas
`s18FcPat**` (`CubeTypeO2ConjS1S18FirstC{N,1,2,3,A}`).

* `s18cases1`, `s18cases2`: the five level-one and the four level-two zero patterns.
* `s18typeL_of_zero`, `s18typeL_A`: the type (L) conclusions of the pattern lemmas give `TypeL`.
* `firstPairConst_of`: `FirstPairConst` from the three named Props `FirstPairConstA4`,
  `FirstPairConstA5`, `FirstPairConstA6` (the patterns `{1,2,3,4}`, `{1,2,3,5}`, `{1,2,3,6}`, open
  here); the other 17 patterns are proved.

Route (not the paper's pole argument): at points of `Frac K[x, y, t]` whose level-one values are a
`0/1` vector and where one upper face is flat (its three level-two values equal), the first-pair
relation reads `𝒜(u_f)·K′(u_g) = 0`; a coefficient of `𝒜(u_f)` that is a product of nonzero pattern
quantities and nonzero linear forms in `κ` gives `𝒜(u_f) ≠ 0`, and the coefficients of `K′(u_g)` are
linear equations on `κ′`. A case split on linear forms in `κ` (found by the generator) closes each
pattern.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open Function Finset MvPolynomial O2PairTable

noncomputable section

variable {K : Type*} [Field K]

theorem s18vec4 (l : Fin 4 → K) : l = ![l 0, l 1, l 2, l 3] := by
  ext i; fin_cases i <;> rfl

theorem s18eq_neg {a b : K} (h : a + b = 0) : b = -a := by linear_combination h

/-- The five level-one zero patterns. -/
theorem s18cases1 (l : Fin 4 → K) :
    (l 0 ≠ 0 ∧ l 1 ≠ 0 ∧ l 0 + l 1 ≠ 0) ∨ (l 0 = 0 ∧ l 1 ≠ 0) ∨ (l 1 = 0 ∧ l 0 ≠ 0) ∨
      (l 0 + l 1 = 0 ∧ l 0 ≠ 0) ∨ (l 0 = 0 ∧ l 1 = 0) := by
  by_cases h0 : l 0 = 0 <;> by_cases h1 : l 1 = 0
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h0, h1⟩)))
  · exact Or.inr (Or.inl ⟨h0, h1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h0⟩))
  · by_cases h01 : l 0 + l 1 = 0
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h01, h0⟩)))
    · exact Or.inl ⟨h0, h1, h01⟩

/-- The four level-two zero patterns allowed by `Pat2`. -/
theorem s18cases2 {l μ : Fin 4 → K} (h : Pat2 l μ) :
    (l 2 ≠ 0 ∧ l 3 ≠ 0 ∧ l 2 + l 3 ≠ 0 ∧ μ 2 ≠ 0 ∧ μ 3 ≠ 0 ∧ μ 2 + μ 3 ≠ 0) ∨
      (l 2 = 0 ∧ μ 2 = 0 ∧ l 3 ≠ 0 ∧ μ 3 ≠ 0) ∨ (l 3 = 0 ∧ μ 3 = 0 ∧ l 2 ≠ 0 ∧ μ 2 ≠ 0) ∨
      (l 2 + l 3 = 0 ∧ μ 2 + μ 3 = 0 ∧ l 2 ≠ 0 ∧ μ 2 ≠ 0) := by
  obtain ⟨e2, e3, e23, hl, hμ⟩ := h
  by_cases h2 : l 2 = 0
  · have h3 : l 3 ≠ 0 := by rcases hl with h | h; exact absurd h2 h; exact h
    exact Or.inr (Or.inl ⟨h2, e2.mp h2, h3, fun h ↦ h3 (e3.mpr h)⟩)
  by_cases h3 : l 3 = 0
  · exact Or.inr (Or.inr (Or.inl ⟨h3, e3.mp h3, h2, fun h ↦ h2 (e2.mpr h)⟩))
  by_cases h23 : l 2 + l 3 = 0
  · exact Or.inr (Or.inr (Or.inr ⟨h23, e23.mp h23, h2, fun h ↦ h2 (e2.mpr h)⟩))
  exact Or.inl ⟨h2, h3, h23, fun h ↦ h2 (e2.mpr h), fun h ↦ h3 (e3.mpr h), fun h ↦ h23 (e23.mpr h)⟩

theorem s18totalDegree_lin (a b : K) (u : MvPolynomial (Fin 8) K) (hu : u.totalDegree ≤ 1) :
    (u + C a * (X 1 - X 3) + C b * (X 2 - X 3)).totalDegree ≤ 1 := by
  have hX : ∀ i : Fin 8, (X i : MvPolynomial (Fin 8) K).totalDegree ≤ 1 := fun i ↦ by
    rw [totalDegree_X]
  have hs : ∀ i j : Fin 8, (X i - X j : MvPolynomial (Fin 8) K).totalDegree ≤ 1 := fun i j ↦
    (totalDegree_sub _ _).trans (max_le (hX i) (hX j))
  have hc : ∀ (c : K) (i j : Fin 8), (C c * (X i - X j) : MvPolynomial (Fin 8) K).totalDegree ≤ 1 :=
    fun c i j ↦ (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hs i j)
  exact (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le hu (hc a 1 3)))
    (hc b 2 3))

/-- `κ = 0`: the constant-exit lower rule is `X₇·λ` (type (L)). -/
theorem s18typeL_of_zero {l : Fin 4 → K} {κ : Fin 2 → Fin 2 → K}
    (h : κ 0 0 = 0 ∧ κ 0 1 = 0 ∧ κ 1 0 = 0 ∧ κ 1 1 = 0) : TypeL l ![0, 0, 0] κ := by
  obtain ⟨a, b, c, d⟩ := h
  refine ⟨X 7, by rw [totalDegree_X], ?_⟩
  simp [bRule, lamF, a, b, c, d]
  ring

/-- `g′ ≡ 0`: `κ = m ⊗ (λ₄, λ₅)` makes the lower rule `λ·(X₇ + m(Δ))` (type (L)). -/
theorem s18typeL_A {l : Fin 4 → K} {κ : Fin 2 → Fin 2 → K} (h0 : l 0 = 0) (h1 : l 1 = 0)
    (hl2 : l 2 ≠ 0) (h : l 3 * κ 0 0 - l 2 * κ 0 1 = 0 ∧ l 3 * κ 1 0 - l 2 * κ 1 1 = 0) :
    TypeL l ![0, 0, 0] κ := by
  obtain ⟨a, b⟩ := h
  obtain ⟨m0, e00⟩ : ∃ m0, κ 0 0 = m0 * l 2 := ⟨κ 0 0 / l 2, by field_simp⟩
  obtain ⟨m1, e10⟩ : ∃ m1, κ 1 0 = m1 * l 2 := ⟨κ 1 0 / l 2, by field_simp⟩
  have e01 : κ 0 1 = m0 * l 3 :=
    mul_left_cancel₀ hl2 (by linear_combination -a + l 3 * e00)
  have e11 : κ 1 1 = m1 * l 3 :=
    mul_left_cancel₀ hl2 (by linear_combination -b + l 3 * e10)
  refine ⟨X 7 + C m0 * (X 1 - X 3) + C m1 * (X 2 - X 3),
    s18totalDegree_lin _ _ _ (by rw [totalDegree_X]), ?_⟩
  simp only [bRule, lamF, h0, h1, e00, e01, e10, e11, Matrix.cons_val, map_mul, map_zero, map_add]
  ring

/-! ## The patterns not closed here -/

/-- **O2F-86a, pattern `{1,2,3,4}`** (open here): `g′ ≡ 0`, level-two zero `{4}`. -/
def FirstPairConstA4 : Prop := ∀ (l μ : Fin 4 → K) (κ κ' J : Fin 2 → Fin 2 → K),
  l 0 = 0 → l 1 = 0 → l 2 = 0 → Pat1c l μ → Pat2 l μ →
  PolarCons (bRule l ![0, 0, 0] κ) (bil κ') (X 7 * aForm μ 0 J) → κ' = 0 ∨ TypeL l ![0, 0, 0] κ

/-- **O2F-86a, pattern `{1,2,3,5}`** (open here). -/
def FirstPairConstA5 : Prop := ∀ (l μ : Fin 4 → K) (κ κ' J : Fin 2 → Fin 2 → K),
  l 0 = 0 → l 1 = 0 → l 3 = 0 → Pat1c l μ → Pat2 l μ →
  PolarCons (bRule l ![0, 0, 0] κ) (bil κ') (X 7 * aForm μ 0 J) → κ' = 0 ∨ TypeL l ![0, 0, 0] κ

/-- **O2F-86a, pattern `{1,2,3,6}`** (open here). -/
def FirstPairConstA6 : Prop := ∀ (l μ : Fin 4 → K) (κ κ' J : Fin 2 → Fin 2 → K),
  l 0 = 0 → l 1 = 0 → l 2 + l 3 = 0 → Pat1c l μ → Pat2 l μ →
  PolarCons (bRule l ![0, 0, 0] κ) (bil κ') (X 7 * aForm μ 0 J) → κ' = 0 ∨ TypeL l ![0, 0, 0] κ

/-! ## The assembly -/

/-- **O2F-86a** from the three open patterns. -/
theorem firstPairConst_of (hA4 : FirstPairConstA4 (K := K)) (hA5 : FirstPairConstA5 (K := K))
    (hA6 : FirstPairConstA6 (K := K)) : FirstPairConst (K := K) := by
  intro l μ κ κ' J hc h2 hP
  have hF := s18FRel_of_polarCons hP
  rw [s18vec4 l, s18vec4 μ] at hF
  rcases s18cases1 l with ⟨hl0, hl1, hl01⟩ | ⟨h0, hl1⟩ | ⟨h1, hl0⟩ | ⟨h01, hl0⟩ | ⟨h0, h1⟩ <;>
  rcases s18cases2 h2 with ⟨hl2, hl3, hl23, hm2, hm3, hm23⟩ | ⟨h2', hμ2, hl3, hm3⟩ |
    ⟨h3, hμ3, hl2, hm2⟩ | ⟨h23, hμ23, hl2, hm2⟩
  -- level one: no zero
  · rcases s18FcPatNN hl0 hl1 hl01 hl2 hl3 hl23 hm2 hm3 hm23 hF with h | h
    · exact Or.inl h
    · exact Or.inr (s18typeL_of_zero h)
  · rw [h2', hμ2] at hF
    rcases s18FcPatN4 hl0 hl1 hl01 hl3 hm3 hF with h | h
    · exact Or.inl h
    · exact Or.inr (s18typeL_of_zero h)
  · rw [h3, hμ3] at hF
    rcases s18FcPatN5 hl0 hl1 hl01 hl2 hm2 hF with h | h
    · exact Or.inl h
    · exact Or.inr (s18typeL_of_zero h)
  · rw [s18eq_neg h23, s18eq_neg hμ23] at hF
    rcases s18FcPatN6 hl0 hl1 hl01 hl2 hm2 hF with h | h
    · exact Or.inl h
    · exact Or.inr (s18typeL_of_zero h)
  -- level one: {1}
  · rw [h0] at hF
    rcases s18FcPat1N hl1 hl2 hl3 hl23 hm2 hm3 hm23 hF with h | h
    · exact Or.inl h
    · exact Or.inr (s18typeL_of_zero h)
  · rw [h0, h2', hμ2] at hF
    rcases s18FcPat14 hl1 hl3 hm3 hF with h | h
    · exact Or.inl h
    · exact Or.inr (s18typeL_of_zero h)
  · rw [h0, h3, hμ3] at hF
    rcases s18FcPat15 hl1 hl2 hm2 hF with h | h
    · exact Or.inl h
    · exact Or.inr (s18typeL_of_zero h)
  · rw [h0, s18eq_neg h23, s18eq_neg hμ23] at hF
    rcases s18FcPat16 hl1 hl2 hm2 hF with h | h
    · exact Or.inl h
    · exact Or.inr (s18typeL_of_zero h)
  -- level one: {2}
  · rw [h1] at hF
    rcases s18FcPat2N hl0 hl2 hl3 hl23 hm2 hm3 hm23 hF with h | h
    · exact Or.inl h
    · exact Or.inr (s18typeL_of_zero h)
  · rw [h1, h2', hμ2] at hF
    rcases s18FcPat24 hl0 hl3 hm3 hF with h | h
    · exact Or.inl h
    · exact Or.inr (s18typeL_of_zero h)
  · rw [h1, h3, hμ3] at hF
    rcases s18FcPat25 hl0 hl2 hm2 hF with h | h
    · exact Or.inl h
    · exact Or.inr (s18typeL_of_zero h)
  · rw [h1, s18eq_neg h23, s18eq_neg hμ23] at hF
    rcases s18FcPat26 hl0 hl2 hm2 hF with h | h
    · exact Or.inl h
    · exact Or.inr (s18typeL_of_zero h)
  -- level one: {3}
  · rw [s18eq_neg h01] at hF
    rcases s18FcPat3N hl0 hl2 hl3 hl23 hm2 hm3 hm23 hF with h | h
    · exact Or.inl h
    · exact Or.inr (s18typeL_of_zero h)
  · rw [s18eq_neg h01, h2', hμ2] at hF
    rcases s18FcPat34 hl0 hl3 hm3 hF with h | h
    · exact Or.inl h
    · exact Or.inr (s18typeL_of_zero h)
  · rw [s18eq_neg h01, h3, hμ3] at hF
    rcases s18FcPat35 hl0 hl2 hm2 hF with h | h
    · exact Or.inl h
    · exact Or.inr (s18typeL_of_zero h)
  · rw [s18eq_neg h01, s18eq_neg h23, s18eq_neg hμ23] at hF
    rcases s18FcPat36 hl0 hl2 hm2 hF with h | h
    · exact Or.inl h
    · exact Or.inr (s18typeL_of_zero h)
  -- level one: {1,2,3} (`g′ ≡ 0`)
  · obtain ⟨hμ0, hμ1⟩ := hc ⟨h0, h1⟩
    rw [h0, h1, hμ0, hμ1] at hF
    rcases s18FcPatAN hl2 hl3 hl23 hm2 hm3 hm23 hF with h | h
    · exact Or.inl h
    · exact Or.inr (s18typeL_A h0 h1 hl2 h)
  · exact hA4 l μ κ κ' J h0 h1 h2' hc h2 hP
  · exact hA5 l μ κ κ' J h0 h1 h3 hc h2 hP
  · exact hA6 l μ κ κ' J h0 h1 h23 hc h2 hP

end

end IntegrableSystems.CubeType.O2ConjS1
