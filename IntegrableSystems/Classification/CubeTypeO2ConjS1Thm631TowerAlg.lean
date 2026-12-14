module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Thm631
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Thm631TowerPS

/-!
# The tower step of Theorem 63.1: the final linear algebra

Jet tower `docs/conjectures/o2-jet-tower.md` §§56, 63. On the data family `G` (all level-one
values equal, the six level-two values free) the lower values are `φ(x_{s(c)})` exactly and the
slot-`s` value of every upper cube is the same. The leading `ε⁴` coefficients of the cleared top
equalities `Π_i w_i A_j = Π_j w_j A_i` are `P_i Ω_i D_j = P_j Ω_j D_i` with
* `t631P s i`: `Π_s` of the first-order lower values of upper cube `i` (`(Y_r − Y_s)(Y_t − Y_s)`);
* `t631Om ω i`: the gradient `ω` of `w` at the upper diagonal point, along the level-two values of
  cube `i`;
* `t631D l μ s i`: the first-order slope `λ_{a′}(v^i)` of upper cube `i`
  (slots `1–3`: level-two deviations; slots `4–6`: `μ = φ′` times the lower deviations).

**`t631_final`**: with `λ₃ = −λ₁ − λ₂`, `λ₆ = −λ₄ − λ₅`, `λ_s = 0`, `λ ≠ 0` and `μ ≠ 0`, these
identities force `ω = 0`. (Checked by `scripts/cas/o2-conjS/thm631tower/final_alg.py`; this covers
the regular and the singular upper cubes of Lemma 56.2 at once.)
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.O2ConjSInfra

noncomputable section

variable {K : Type*} [Field K]

/-- The slot `s` (`4, 5, 6`) as an index of the seven lower coordinates. -/
def t631s7 (s : Fin 8) : Fin 7 := ⟨s.val % 7, Nat.mod_lt _ (by norm_num)⟩

/-- The data coordinate of the slot-`s` value of the lower cube in slot `4 + m` of upper cube `i`. -/
def t631y (s : Fin 8) (i : Fin 4) (m : Fin 3) : Fin 11 := loIdx (upperLow i m) (t631s7 s)

/-- The first-order lower values in the slots `4, 5, 6` of upper cube `i`. -/
def t631vY (s : Fin 8) (i : Fin 4) : Fin 8 → MvPolynomial (Fin 11) K :=
  ![0, 0, 0, 0, X (t631y s i 0), X (t631y s i 1), X (t631y s i 2), 0]

/-- `P_i = Π_s` at the first-order lower values. -/
def t631P (s : Fin 8) (i : Fin 4) : MvPolynomial (Fin 11) K :=
  aeval (t631vY s i) (slotQuad (K := K) s)

/-- `Ω_i = Σ_k ω_k ξ_{(i, k)}`. -/
def t631Om (ω : Fin 3 → K) (i : Fin 4) : MvPolynomial (Fin 11) K :=
  C (ω 0) * X (upIdx i 1) + C (ω 1) * X (upIdx i 2) + C (ω 2) * X (upIdx i 3)

/-- `D_i = λ(v^i)`. -/
def t631D (l : Fin 8 → K) (μ : K) (s : Fin 8) (i : Fin 4) : MvPolynomial (Fin 11) K :=
  C (l 1) * X (upIdx i 1) + C (l 2) * X (upIdx i 2) + C (l 3) * X (upIdx i 3) +
    C μ * (C (l 4) * X (t631y s i 0) + C (l 5) * X (t631y s i 1) + C (l 6) * X (t631y s i 2))

section Final

variable [CharZero K]

private theorem ev (k : Fin 11) (F : MvPolynomial (Fin 11) K) (h : F = 0) :
    eval (Pi.single k 1) F = 0 := by rw [h, map_zero]

private theorem om_zero_of (ω : Fin 3 → K) (i : Fin 4) (h : t631Om ω i = 0) : ω = 0 := by
  have e1 := ev (upIdx i 1) _ h
  have e2 := ev (upIdx i 2) _ h
  have e3 := ev (upIdx i 3) _ h
  fin_cases i <;> simp [t631Om, upIdx] at e1 e2 e3 <;>
    (funext k; fin_cases k <;> simpa)

private theorem P_ne (s : Fin 8) (i : Fin 4) (z : Fin 11 → K)
    (h : eval z (t631P s i) ≠ 0) : (t631P (K := K) s i) ≠ 0 := fun h0 ↦ h (by rw [h0, map_zero])

/-- **The final linear algebra of the tower step.** -/
theorem t631_final {s : Fin 8} (hs : s ∈ ({4, 5, 6} : Finset (Fin 8))) {l : Fin 8 → K} {μ : K}
    (h3 : l 3 = -l 1 - l 2) (h6 : l 6 = -l 4 - l 5) (hls : l s = 0)
    (hl : ∃ v ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)), l v ≠ 0) (hμ : μ ≠ 0) {ω : Fin 3 → K}
    (h : ∀ i j, t631P s i * t631Om ω i * t631D l μ s j = t631P s j * t631Om ω j * t631D l μ s i) :
    ω = 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  obtain ⟨v, hv, hlv⟩ := hl
  have hcan : ∀ i j, t631P (K := K) s j = 0 → t631P (K := K) s i ≠ 0 →
      ω = 0 ∨ t631D l μ s j = 0 := by
    intro i j hj hi
    have e := h i j
    rw [hj, zero_mul, zero_mul, mul_assoc] at e
    rcases mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hi) with e | e
    · exact Or.inl (om_zero_of ω i e)
    · exact Or.inr e
  have hcan2 : ∀ i j, t631D l μ s i = 0 → t631P (K := K) s i ≠ 0 →
      ω = 0 ∨ t631D l μ s j = 0 := by
    intro i j hj hi
    have e := h i j
    rw [hj, mul_zero, mul_assoc] at e
    rcases mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hi) with e | e
    · exact Or.inl (om_zero_of ω i e)
    · exact Or.inr e
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs hv
  rcases hs with rfl | rfl | rfl
  · -- s = 4: cubes 0, 1 have `P = 0`
    have hP0 : t631P (K := K) 4 0 = 0 := by simp [t631P, t631vY, slotQuad, t631y, t631s7, loIdx, upperLow]
    have hP2 : t631P (K := K) 4 2 ≠ 0 := P_ne _ _ (Pi.single 5 1)
      (by simp [t631P, t631vY, slotQuad, t631y, t631s7, loIdx, upperLow])
    rcases hcan 2 0 hP0 hP2 with hω | hD0
    · exact hω
    have a1 := ev 5 _ hD0; have a2 := ev 6 _ hD0; have a3 := ev 7 _ hD0
    simp [t631D, upIdx, t631y, t631s7, loIdx, upperLow] at a1 a2 a3
    have hD2 : t631D l μ 4 2 = 0 := MvPolynomial.funext fun z ↦ by
      simp [t631D, upIdx, t631y, t631s7, loIdx, upperLow]
      linear_combination z 6 * a1 + z 8 * a2 + z 10 * a3 + (μ * z 5 - μ * z 6) * hls
    rcases hcan2 2 3 hD2 hP2 with hω | hD3
    · exact hω
    have b1 := ev 6 _ hD3; have b2 := ev 7 _ hD3
    simp [t631D, upIdx, t631y, t631s7, loIdx, upperLow] at b1 b2
    have h5 : l 5 = 0 := b1.resolve_left hμ
    exfalso; apply hlv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
  · -- s = 5: cubes 0, 3 have `P = 0`
    have hP0 : t631P (K := K) 5 0 = 0 := by simp [t631P, t631vY, slotQuad, t631y, t631s7, loIdx, upperLow]
    have hP3 : t631P (K := K) 5 3 = 0 := by simp [t631P, t631vY, slotQuad, t631y, t631s7, loIdx, upperLow]
    have hP1 : t631P (K := K) 5 1 ≠ 0 := P_ne _ _ (Pi.single 7 1)
      (by simp [t631P, t631vY, slotQuad, t631y, t631s7, loIdx, upperLow])
    rcases hcan 1 0 hP0 hP1 with hω | hD0
    · exact hω
    rcases hcan 1 3 hP3 hP1 with hω | hD3
    · exact hω
    have a1 := ev 5 _ hD0; have a2 := ev 6 _ hD0
    have b1 := ev 7 _ hD3; have b3 := ev 10 _ hD3
    simp [t631D, upIdx, t631y, t631s7, loIdx, upperLow] at a1 a2 b1 b3
    have h4 : l 4 = 0 := by
      have : μ * l 4 = 0 := by linear_combination b1 - a1 - μ * hls
      exact (mul_eq_zero.mp this).resolve_left hμ
    exfalso; apply hlv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
  · -- s = 6: cubes 2, 3 have `P = 0`
    have hP2 : t631P (K := K) 6 2 = 0 := by simp [t631P, t631vY, slotQuad, t631y, t631s7, loIdx, upperLow]
    have hP3 : t631P (K := K) 6 3 = 0 := by simp [t631P, t631vY, slotQuad, t631y, t631s7, loIdx, upperLow]
    have hP0 : t631P (K := K) 6 0 ≠ 0 := P_ne _ _ (Pi.single 10 1)
      (by simp [t631P, t631vY, slotQuad, t631y, t631s7, loIdx, upperLow])
    have hP1 : t631P (K := K) 6 1 ≠ 0 := P_ne _ _ (Pi.single 10 1)
      (by simp [t631P, t631vY, slotQuad, t631y, t631s7, loIdx, upperLow])
    rcases hcan 0 2 hP2 hP0 with hω | hD2
    · exact hω
    rcases hcan 0 3 hP3 hP0 with hω | hD3
    · exact hω
    have a1 := ev 6 _ hD2; have a2 := ev 8 _ hD2; have a3 := ev 10 _ hD2
    have b1 := ev 7 _ hD3
    simp [t631D, upIdx, t631y, t631s7, loIdx, upperLow] at a1 a2 a3 b1
    have hD1 : t631D l μ 6 1 = 0 := MvPolynomial.funext fun z ↦ by
      simp [t631D, upIdx, t631y, t631s7, loIdx, upperLow]
      linear_combination z 5 * a1 + z 8 * a2 + z 9 * a3 + (μ * z 10 - μ * z 9) * hls
    rcases hcan2 1 0 hD1 hP1 with hω | hD0
    · exact hω
    have c1 := ev 6 _ hD0; have c2 := ev 8 _ hD0
    simp [t631D, upIdx, t631y, t631s7, loIdx, upperLow] at c1 c2
    have h4 : l 4 = 0 := c2.resolve_left hμ
    have h5 : l 5 = 0 := by linear_combination h6 - hls - h4
    exfalso; apply hlv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

end Final

end

end IntegrableSystems.CubeType.O2ConjS1
