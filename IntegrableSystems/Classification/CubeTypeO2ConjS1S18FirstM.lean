module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18FirstMN
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18FirstM1
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18FirstM2
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18FirstM3
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18FirstMA
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18FirstC

/-!
# S1.8, first pair, Möbius exit (O2F-86b): assembly over the lower zero patterns

`FirstPairMob` (`docs/formalization/o2-conjS-S18-tickets.md` §3) from the generated pattern lemmas
`s18FmPat**` (`CubeTypeO2ConjS1S18FirstM{N,1,2,3,A}`), by the route of `CubeTypeO2ConjS1S18FirstC`.

Type (L) for `bRule l (0, p, 0) κ` (`p ≠ 0`) is a condition on `κ` that depends on the level-one
pattern: impossible when `λ₁λ₂(λ₁ + λ₂) ≠ 0`; `κ = 0` when `λ₁ + λ₂ = 0`; `κ = −pΔ₁ ⊗ λ⁽²⁾` when
`λ₁ = 0` (rule `(X₇ − pX₁)·λ`); `κ = −pΔ₂ ⊗ λ⁽²⁾` when `λ₂ = 0`; `κ = m ⊗ λ⁽²⁾` when `g′ ≡ 0`.

* `firstPairMob_of`: `FirstPairMob` from the named Props `FirstPairMobA4`, `FirstPairMobA5`,
  `FirstPairMobA6` (`g′ ≡ 0` with level-two zero `{4}`, `{5}`, `{6}`) and `FirstPairMobN6`,
  `FirstPairMob26`, `FirstPairMob36` (level-two zero `{6}` with level-one zero `∅`, `{2}`, `{3}`),
  open here; the other 14 patterns are proved.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open Function Finset MvPolynomial O2PairTable

noncomputable section

variable {K : Type*} [Field K]

theorem s18totalDegree_Xsub (p : K) (i : Fin 8) :
    (X 7 - C p * X i : MvPolynomial (Fin 8) K).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X])
    ((totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add, totalDegree_X])))

/-- Möbius exit, `λ₁ + λ₂ = 0`, `κ = 0`: the lower rule is `(X₇ − pX₃)·λ`. -/
theorem s18typeLm_zero {l : Fin 4 → K} {p : K} {κ : Fin 2 → Fin 2 → K} (h01 : l 0 + l 1 = 0)
    (h : κ 0 0 = 0 ∧ κ 0 1 = 0 ∧ κ 1 0 = 0 ∧ κ 1 1 = 0) : TypeL l ![0, p, 0] κ := by
  obtain ⟨a, b, c, d⟩ := h
  refine ⟨X 7 - C p * X 3, s18totalDegree_Xsub p 3, ?_⟩
  have e : l 1 = -l 0 := by linear_combination h01
  simp only [bRule, lamF, a, b, c, d, e, Matrix.cons_val, map_zero, map_mul, map_neg, map_add]
  ring

/-- Möbius exit, `λ₁ = 0`, `κ = −pΔ₁ ⊗ λ⁽²⁾`: the lower rule is `(X₇ − pX₁)·λ`. -/
theorem s18typeLm_1 {l : Fin 4 → K} {p : K} {κ : Fin 2 → Fin 2 → K} (h0 : l 0 = 0)
    (h : κ 0 0 = -(p * l 2) ∧ κ 0 1 = -(p * l 3) ∧ κ 1 0 = 0 ∧ κ 1 1 = 0) :
    TypeL l ![0, p, 0] κ := by
  obtain ⟨a, b, c, d⟩ := h
  refine ⟨X 7 - C p * X 1, s18totalDegree_Xsub p 1, ?_⟩
  simp only [bRule, lamF, a, b, c, d, h0, Matrix.cons_val, map_zero, map_mul, map_neg, map_add]
  ring

/-- Möbius exit, `λ₂ = 0`, `κ = −pΔ₂ ⊗ λ⁽²⁾`: the lower rule is `(X₇ − pX₂)·λ`. -/
theorem s18typeLm_2 {l : Fin 4 → K} {p : K} {κ : Fin 2 → Fin 2 → K} (h1 : l 1 = 0)
    (h : κ 0 0 = 0 ∧ κ 0 1 = 0 ∧ κ 1 0 = -(p * l 2) ∧ κ 1 1 = -(p * l 3)) :
    TypeL l ![0, p, 0] κ := by
  obtain ⟨a, b, c, d⟩ := h
  refine ⟨X 7 - C p * X 2, s18totalDegree_Xsub p 2, ?_⟩
  simp only [bRule, lamF, a, b, c, d, h1, Matrix.cons_val, map_zero, map_mul, map_neg, map_add]
  ring

/-- Möbius exit, `g′ ≡ 0`: `κ = m ⊗ λ⁽²⁾` makes the lower rule `λ·(X₇ − pX₃ + m(Δ))`. -/
theorem s18typeLm_A {l : Fin 4 → K} {p : K} {κ : Fin 2 → Fin 2 → K} (h0 : l 0 = 0) (h1 : l 1 = 0)
    (hl2 : l 2 ≠ 0) (h : l 3 * κ 0 0 - l 2 * κ 0 1 = 0 ∧ l 3 * κ 1 0 - l 2 * κ 1 1 = 0) :
    TypeL l ![0, p, 0] κ := by
  obtain ⟨a, b⟩ := h
  obtain ⟨m0, e00⟩ : ∃ m0, κ 0 0 = m0 * l 2 := ⟨κ 0 0 / l 2, by field_simp⟩
  obtain ⟨m1, e10⟩ : ∃ m1, κ 1 0 = m1 * l 2 := ⟨κ 1 0 / l 2, by field_simp⟩
  have e01 : κ 0 1 = m0 * l 3 :=
    mul_left_cancel₀ hl2 (by linear_combination -a + l 3 * e00)
  have e11 : κ 1 1 = m1 * l 3 :=
    mul_left_cancel₀ hl2 (by linear_combination -b + l 3 * e10)
  refine ⟨X 7 - C p * X 3 + C m0 * (X 1 - X 3) + C m1 * (X 2 - X 3),
    s18totalDegree_lin _ _ _ (s18totalDegree_Xsub p 3), ?_⟩
  simp only [bRule, lamF, h0, h1, e00, e01, e10, e11, Matrix.cons_val, map_mul, map_zero, map_add,
    map_neg]
  ring

/-! ## The patterns not closed here -/

/-- **O2F-86b, pattern `{1,2,3,4}`** (open here): `g′ ≡ 0`, level-two zero `{4}`. -/
def FirstPairMobA4 : Prop := ∀ (p : K) (l μ : Fin 4 → K) (κ κ' J : Fin 2 → Fin 2 → K), p ≠ 0 →
  l 0 = 0 → l 1 = 0 → l 2 = 0 → Pat1 l μ → Pat2 l μ →
  PolarCons (bRule l ![0, p, 0] κ) (bil κ') (X 7 * aForm μ p J) → κ' = 0 ∨ TypeL l ![0, p, 0] κ

/-- **O2F-86b, pattern `{1,2,3,5}`** (open here). -/
def FirstPairMobA5 : Prop := ∀ (p : K) (l μ : Fin 4 → K) (κ κ' J : Fin 2 → Fin 2 → K), p ≠ 0 →
  l 0 = 0 → l 1 = 0 → l 3 = 0 → Pat1 l μ → Pat2 l μ →
  PolarCons (bRule l ![0, p, 0] κ) (bil κ') (X 7 * aForm μ p J) → κ' = 0 ∨ TypeL l ![0, p, 0] κ

/-- **O2F-86b, pattern `{1,2,3,6}`** (open here). -/
def FirstPairMobA6 : Prop := ∀ (p : K) (l μ : Fin 4 → K) (κ κ' J : Fin 2 → Fin 2 → K), p ≠ 0 →
  l 0 = 0 → l 1 = 0 → l 2 + l 3 = 0 → Pat1 l μ → Pat2 l μ →
  PolarCons (bRule l ![0, p, 0] κ) (bil κ') (X 7 * aForm μ p J) → κ' = 0 ∨ TypeL l ![0, p, 0] κ

/-- **O2F-86b, pattern `{6}`** (open here): no level-one zero, level-two zero `{6}`. -/
def FirstPairMobN6 : Prop := ∀ (p : K) (l μ : Fin 4 → K) (κ κ' J : Fin 2 → Fin 2 → K), p ≠ 0 →
  l 0 ≠ 0 → l 1 ≠ 0 → l 0 + l 1 ≠ 0 → l 2 + l 3 = 0 → Pat1 l μ → Pat2 l μ →
  PolarCons (bRule l ![0, p, 0] κ) (bil κ') (X 7 * aForm μ p J) → κ' = 0 ∨ TypeL l ![0, p, 0] κ

/-- **O2F-86b, pattern `{2,6}`** (open here). -/
def FirstPairMob26 : Prop := ∀ (p : K) (l μ : Fin 4 → K) (κ κ' J : Fin 2 → Fin 2 → K), p ≠ 0 →
  l 1 = 0 → l 0 ≠ 0 → l 2 + l 3 = 0 → Pat1 l μ → Pat2 l μ →
  PolarCons (bRule l ![0, p, 0] κ) (bil κ') (X 7 * aForm μ p J) → κ' = 0 ∨ TypeL l ![0, p, 0] κ

/-- **O2F-86b, pattern `{3,6}`** (open here). -/
def FirstPairMob36 : Prop := ∀ (p : K) (l μ : Fin 4 → K) (κ κ' J : Fin 2 → Fin 2 → K), p ≠ 0 →
  l 0 + l 1 = 0 → l 0 ≠ 0 → l 2 + l 3 = 0 → Pat1 l μ → Pat2 l μ →
  PolarCons (bRule l ![0, p, 0] κ) (bil κ') (X 7 * aForm μ p J) → κ' = 0 ∨ TypeL l ![0, p, 0] κ

/-! ## The assembly -/

/-- **O2F-86b** from the six open patterns. -/
theorem firstPairMob_of (hA4 : FirstPairMobA4 (K := K)) (hA5 : FirstPairMobA5 (K := K))
    (hA6 : FirstPairMobA6 (K := K)) (hN6 : FirstPairMobN6 (K := K)) (h26 : FirstPairMob26 (K := K))
    (h36 : FirstPairMob36 (K := K)) : FirstPairMob (K := K) := by
  intro p l μ κ κ' J hp h1p h2 hP
  have hF := s18FRel_of_polarCons hP
  rw [s18vec4 l, s18vec4 μ] at hF
  rcases s18cases1 l with ⟨hl0, hl1, hl01⟩ | ⟨h0, hl1⟩ | ⟨h1, hl0⟩ | ⟨h01, hl0⟩ | ⟨h0, h1⟩ <;>
  rcases s18cases2 h2 with ⟨hl2, hl3, hl23, hm2, hm3, hm23⟩ | ⟨h2', hμ2, hl3, hm3⟩ |
    ⟨h3, hμ3, hl2, hm2⟩ | ⟨h23, hμ23, hl2, hm2⟩
  -- level one: no zero (type (L) impossible)
  · rcases s18FmPatNN hl0 hl1 hl01 hl2 hl3 hl23 hm2 hm3 hm23 hp hF with h | h
    · exact Or.inl h
    · exact absurd h one_ne_zero
  · rw [h2', hμ2] at hF
    rcases s18FmPatN4 hl0 hl1 hl01 hl3 hm3 hp hF with h | h
    · exact Or.inl h
    · exact absurd h one_ne_zero
  · rw [h3, hμ3] at hF
    rcases s18FmPatN5 hl0 hl1 hl01 hl2 hm2 hp hF with h | h
    · exact Or.inl h
    · exact absurd h one_ne_zero
  · exact hN6 p l μ κ κ' J hp hl0 hl1 hl01 h23 h1p h2 hP
  -- level one: {1}
  · rw [h0] at hF
    rcases s18FmPat1N hl1 hl2 hl3 hl23 hm2 hm3 hm23 hp hF with h | ⟨a, b, c, d⟩
    · exact Or.inl h
    · exact Or.inr (s18typeLm_1 h0 ⟨by linear_combination a, by linear_combination b,
        by linear_combination c, by linear_combination d⟩)
  · rw [h0, h2', hμ2] at hF
    rcases s18FmPat14 hl1 hl3 hm3 hp hF with h | ⟨a, b, c, d⟩
    · exact Or.inl h
    · exact Or.inr (s18typeLm_1 h0 ⟨by linear_combination a + p * h2', by linear_combination b,
        by linear_combination c, by linear_combination d⟩)
  · rw [h0, h3, hμ3] at hF
    rcases s18FmPat15 hl1 hl2 hm2 hp hF with h | ⟨a, b, c, d⟩
    · exact Or.inl h
    · exact Or.inr (s18typeLm_1 h0 ⟨by linear_combination a, by linear_combination b + p * h3,
        by linear_combination c, by linear_combination d⟩)
  · rw [h0, s18eq_neg h23, s18eq_neg hμ23] at hF
    rcases s18FmPat16 hl1 hl2 hm2 hp hF with h | ⟨a, b, c, d⟩
    · exact Or.inl h
    · exact Or.inr (s18typeLm_1 h0 ⟨by linear_combination a, by linear_combination b + p * h23,
        by linear_combination c, by linear_combination d⟩)
  -- level one: {2}
  · rw [h1] at hF
    rcases s18FmPat2N hl0 hl2 hl3 hl23 hm2 hm3 hm23 hp hF with h | ⟨a, b, c, d⟩
    · exact Or.inl h
    · exact Or.inr (s18typeLm_2 h1 ⟨by linear_combination a, by linear_combination b,
        by linear_combination c, by linear_combination d⟩)
  · rw [h1, h2', hμ2] at hF
    rcases s18FmPat24 hl0 hl3 hm3 hp hF with h | ⟨a, b, c, d⟩
    · exact Or.inl h
    · exact Or.inr (s18typeLm_2 h1 ⟨by linear_combination a, by linear_combination b,
        by linear_combination c + p * h2', by linear_combination d⟩)
  · rw [h1, h3, hμ3] at hF
    rcases s18FmPat25 hl0 hl2 hm2 hp hF with h | ⟨a, b, c, d⟩
    · exact Or.inl h
    · exact Or.inr (s18typeLm_2 h1 ⟨by linear_combination a, by linear_combination b,
        by linear_combination c, by linear_combination d + p * h3⟩)
  · exact h26 p l μ κ κ' J hp h1 hl0 h23 h1p h2 hP
  -- level one: {3}
  · rw [s18eq_neg h01] at hF
    rcases s18FmPat3N hl0 hl2 hl3 hl23 hm2 hm3 hm23 hp hF with h | h
    · exact Or.inl h
    · exact Or.inr (s18typeLm_zero h01 h)
  · rw [s18eq_neg h01, h2', hμ2] at hF
    rcases s18FmPat34 hl0 hl3 hm3 hp hF with h | h
    · exact Or.inl h
    · exact Or.inr (s18typeLm_zero h01 h)
  · rw [s18eq_neg h01, h3, hμ3] at hF
    rcases s18FmPat35 hl0 hl2 hm2 hp hF with h | h
    · exact Or.inl h
    · exact Or.inr (s18typeLm_zero h01 h)
  · exact h36 p l μ κ κ' J hp h01 hl0 h23 h1p h2 hP
  -- level one: {1,2,3} (`g′ ≡ 0`)
  · have hμ0 : μ 0 = 0 := h1p.1.mp h0
    have hμ1 : μ 1 = 0 := h1p.2.1.mp h1
    rw [h0, h1, hμ0, hμ1] at hF
    rcases s18FmPatAN hl2 hl3 hl23 hm2 hm3 hm23 hp hF with h | h
    · exact Or.inl h
    · exact Or.inr (s18typeLm_A h0 h1 hl2 h)
  · exact hA4 p l μ κ κ' J hp h0 h1 h2' h1p h2 hP
  · exact hA5 p l μ κ κ' J hp h0 h1 h3 h1p h2 hP
  · exact hA6 p l μ κ κ' J hp h0 h1 h23 h1p h2 hP

end

end IntegrableSystems.CubeType.O2ConjS1
