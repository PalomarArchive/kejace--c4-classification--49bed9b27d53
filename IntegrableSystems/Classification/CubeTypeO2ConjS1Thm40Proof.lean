module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Thm40Step

/-!
# S1 sub-case (A): Theorem 40 algebraic part and `S1NoA` (O2F-69)

Jet tower `docs/conjectures/o2-jet-tower.md` §40; gap note `docs/conjectures/o2-conjS-gaps.md` §4.3.

Proves **`thm40Alg : Thm40Alg`**, **`thm40 : Thm40`**, and **`s1NoA : S1NoA`** (characteristic zero):
sub-case (A) is empty.

## Proof outline
1. For a generic level point `a` with `(exitPar R a).SubA`, `γ(a₀, a₁) ≠ 0`, `γ(a₁, a₂) ≠ 0`, and
   `Y ↦ ∂₇R(a₁; a₂, a₂, a₂; Y; 0)` nonzero:
   - Differentiating `(γX₇ + δ) ∣ R|_{Π₁}` in slots `4, 5` shows `H₄, H₅` vanish at `y₀ = −δ(a₀,a₁)/γ(a₀,a₁)`.
   - Shifting the fibre exits `t_c = y₀ + u_c` puts the exit forms in §40 normal form
     `G(u) = (g₁₀ + u g₁₁, g₂₀ + u g₂₁)`, `H(u) = u · (α, β)` with `(g₁₀, g₂₀) ≠ (0, 0)` and `(α, β) ≠ (0, 0)`.
2. Pure algebraic core `thm40_core_at`:
   - **Lemma 40.1** (`α + β ≠ 0` and `G₁ + G₂ ≢ 0`): on `F¹ = {ξ₁ = ξ₁₂ = ξ₁₃ = ξ₁₄ = 0}`, solving
     `f₀ = f₁ = f₂ = 0` reduces `f₃ = 0` to `(U + (1 − u₃/u₂) W) · (ξ₂, ξ₂₃, ξ₂₄) = 0`.
     The fibre identity gives `v × (U + (1 − u₃/u₂) W) = 0` for `v = (E₀, E₂, E₃)(u₀, u₁, u₃)`.
     Clearing `u₂` and setting `u₂ = 0` gives `v × U = 0` and `v × W = 0`. Since `U × W ≢ 0`
     (checked at 5 explicit points), `E₂ = E₃ = 0`.
   - **Mirror** (`α ≠ 0` and `G₁ ≢ 0`): direction reversal `1 ↔ 4, 2 ↔ 3` reduces to Lemma 40.1,
     giving `E₂ = E₁ = 0`.
   - **Case (c)** (`α + β = 0`, `G₁ ≡ 0`): explicit fibre vectors `e_{ξ₃₄}` and `e_{ξ₂₃} + e_{ξ₂₄}` give `E₃ = E₂ = 0`.
   - **Case (d)** (`α = 0`, `G₁ + G₂ ≡ 0`): mirror vectors `e_{ξ₁₂}` and `e_{ξ₁₃} + e_{ξ₂₃}` give `E₁ = E₂ = 0`.
3. **Step 3**: Evaluating `E₁, E₂, E₃` on the diagonal `Y = (t, t, t)` where `E₁ + E₂ + E₃ = 0` gives
   `E₁ = E₂ = 0`, i.e. `gb · lg0 R k = db · lg1 R k` for `k ∈ {1, 2}` as well as `k ∈ {4, 5}` at `(a₁, a₂, t)`.
   Thus all `2 × 2` minors of `[lg0; lg1]` vanish on a dense open subset of `K³`, giving `FixedExit R`,
   contradicting `SubA R`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS

noncomputable section

variable {K : Type*} [Field K]

/-! ## Step 1: Pure algebraic core (Lemma 40.1, mirror, Cases (c) and (d)) -/

section AlgCore

private def sRow (g10 g11 g20 g21 α β : K) (u : K) (c : Fin 4) : Fin 11 → K :=
  exFaceVec (exitCoef (g10 + u * g11) (g20 + u * g21) (u * α) (u * β)) c

private def swz (E : Fin 4 → MvPolynomial (Fin 3) K) (u : Fin 4 → K) (ξ : Fin 11 → K) (l : Fin 4) : K :=
  ∑ k : Fin 4, ξ (upSlotIdx l k) * eval (u ∘ triIdx l) (E k)

/-- If `v × U = 0` and `v × W = 0` in a commutative ring, then `v_k^2 · (U × W) = 0`. -/
private theorem sq_mul_cross_eq_zero {R : Type*} [CommRing R]
    {v0 v1 v2 u0 u1 u2 w0 w1 w2 : R}
    (hu0 : v1 * u2 - v2 * u1 = 0) (hu1 : v2 * u0 - v0 * u2 = 0) (hu2 : v0 * u1 - v1 * u0 = 0)
    (hw0 : v1 * w2 - v2 * w1 = 0) (hw1 : v2 * w0 - v0 * w2 = 0) (hw2 : v0 * w1 - v1 * w0 = 0) :
    (v0 ^ 2 * (u1 * w2 - u2 * w1) = 0 ∧ v0 ^ 2 * (u2 * w0 - u0 * w2) = 0 ∧
      v0 ^ 2 * (u0 * w1 - u1 * w0) = 0) ∧
    (v1 ^ 2 * (u1 * w2 - u2 * w1) = 0 ∧ v1 ^ 2 * (u2 * w0 - u0 * w2) = 0 ∧
      v1 ^ 2 * (u0 * w1 - u1 * w0) = 0) ∧
    (v2 ^ 2 * (u1 * w2 - u2 * w1) = 0 ∧ v2 ^ 2 * (u2 * w0 - u0 * w2) = 0 ∧
      v2 ^ 2 * (u0 * w1 - u1 * w0) = 0) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · linear_combination v0 * w2 * hu2 - v1 * u0 * hw1 + v0 * w1 * hu1 - v2 * u0 * hw2
  · linear_combination -v0 * w0 * hu1 + v0 * u0 * hw1
  · linear_combination -v0 * w0 * hu2 + v0 * u0 * hw2
  · linear_combination -v1 * w1 * hu0 + v1 * u1 * hw0
  · linear_combination v1 * w0 * hu0 - v2 * u1 * hw2 + v1 * w2 * hu2 - v0 * u1 * hw0
  · linear_combination -v1 * w1 * hu2 + v1 * u1 * hw2
  · linear_combination -v2 * w2 * hu0 + v2 * u2 * hw0
  · linear_combination -v2 * w2 * hu1 + v2 * u2 * hw1
  · linear_combination v2 * w1 * hu1 - v0 * u2 * hw0 + v2 * w0 * hu0 - v1 * u2 * hw1

/-- In Lemma 40.1 (`σ ≠ 0`, `G₃ ≢ 0`, `(g₁₀, g₂₀) ≠ (0, 0)`), the cleared cross product `U × W'`
is nonzero as a triple of polynomials in `(X₀, X₁, X₂)`. -/
private theorem uw_cross_ne_zero {g10 g11 g20 g21 α β : K}
    (hG0 : g10 ≠ 0 ∨ g20 ≠ 0) (hσ : α + β ≠ 0) (hS : g10 + g20 ≠ 0 ∨ g11 + g21 ≠ 0) :
    let σ := α + β
    let s0 := g10 + g20
    let s1 := g11 + g21
    let p3 : MvPolynomial (Fin 3) K := C g10 + C g11 * X 2
    let q0 : MvPolynomial (Fin 3) K := C g20 + C g21 * X 0
    let q1 : MvPolynomial (Fin 3) K := C g20 + C g21 * X 1
    let S0 : MvPolynomial (Fin 3) K := C s0 + C s1 * X 0
    let S1 : MvPolynomial (Fin 3) K := C s0 + C s1 * X 1
    let u0 : MvPolynomial (Fin 3) K := p3
    let u1 : MvPolynomial (Fin 3) K := C α * X 2
    let u2 : MvPolynomial (Fin 3) K := C β * X 2
    let w0 : MvPolynomial (Fin 3) K := C g20 * q0 * S1 - C s0 * q1 * S0
    let w1 : MvPolynomial (Fin 3) K := -(C g20 * C σ * X 0 * S1)
    let w2 : MvPolynomial (Fin 3) K := C s0 * C σ * X 1 * S0
    u1 * w2 - u2 * w1 ≠ 0 ∨ u2 * w0 - u0 * w2 ≠ 0 ∨ u0 * w1 - u1 * w0 ≠ 0 := by
  intro σ s0 s1 p3 q0 q1 S0 S1 u0 u1 u2 w0 w1 w2
  by_contra h
  push Not at h
  obtain ⟨h0, h1, h2⟩ := h
  have e011 := congrArg (eval ![0, 1, 1]) h0
  have e101 := congrArg (eval ![1, 0, 1]) h0
  have e111 := congrArg (eval ![1, 1, 1]) h0
  simp only [u0, u1, u2, w0, w1, w2, p3, q0, q1, S0, S1, map_sub, map_mul, map_add, map_neg,
    eval_C, eval_X, map_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e011 e101 e111
  have hαs0 : α * s0 = 0 := by
    have : σ * (α * s0) * s0 = 0 := by linear_combination e011
    have hmul : α * s0 * s0 = 0 := (mul_eq_zero.mp (by linear_combination this)).resolve_left hσ
    by_cases hs0 : s0 = 0
    · simp [hs0]
    · exact (mul_eq_zero.mp hmul).resolve_right hs0
  have hβg20s0 : β * g20 * s0 = 0 := by
    have : σ * (β * g20 * s0) = 0 := by linear_combination e101
    exact (mul_eq_zero.mp this).resolve_left hσ
  have hβg20s1 : β * g20 * s1 = 0 := by
    have : σ * (β * g20 * s1) = 0 := by
      linear_combination e111 - σ * (s0 + s1) * hαs0 - σ * hβg20s0
    exact (mul_eq_zero.mp this).resolve_left hσ
  have hβg20 : β * g20 = 0 := by
    rcases hS with hs0 | hs1
    · exact (mul_eq_zero.mp hβg20s0).resolve_right hs0
    · exact (mul_eq_zero.mp hβg20s1).resolve_right hs1
  by_cases hs0 : s0 = 0
  · have hs1 : s1 ≠ 0 := hS.resolve_left (not_not.mpr hs0)
    have hg10_eq : g10 = -g20 := by linear_combination hs0
    have hg20 : g20 ≠ 0 := by
      rcases hG0 with h1' | h2'
      · intro h0'; apply h1'; rw [hg10_eq, h0', neg_zero]
      · exact h2'
    have hg10 : g10 ≠ 0 := by rw [hg10_eq]; exact neg_ne_zero.mpr hg20
    have e2 := congrArg (eval ![1, 1, 0]) h2
    simp only [u0, u1, u2, w0, w1, w2, p3, q0, q1, S0, S1, map_sub, map_mul, map_add, map_neg,
      eval_C, eval_X, map_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hs0] at e2
    have : g10 * g20 * σ * s1 = 0 := by linear_combination -e2
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hg10 hg20) hσ) hs1 this
  · have hα0 : α = 0 := (mul_eq_zero.mp hαs0).resolve_right hs0
    have hβ0 : β ≠ 0 := by intro h0'; apply hσ; rw [hα0, h0', add_zero]
    have hg20 : g20 = 0 := (mul_eq_zero.mp hβg20).resolve_left hβ0
    have hg10 : g10 ≠ 0 := by intro h0'; apply hs0; show g10 + g20 = 0; rw [h0', hg20, add_zero]
    have e1 := congrArg (eval ![0, 1, 0]) h1
    simp only [u0, u1, u2, w0, w1, w2, p3, q0, q1, S0, S1, map_sub, map_mul, map_add, map_neg,
      eval_C, eval_X, map_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e1
    have : g10 * s0 * s0 * σ = 0 := by linear_combination -e1
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hg10 hs0) hs0) hσ this

/-- **Lemma 40.1 (algebraic form)**: if `α + β ≠ 0`, `G₃ ≢ 0`, and `(g₁₀, g₂₀) ≠ (0, 0)`,
then `E 2 = 0 ∧ E 3 = 0`. -/
private theorem lemma40_1_alg [Infinite K] {g10 g11 g20 g21 α β : K}
    (hG0 : g10 ≠ 0 ∨ g20 ≠ 0) (hσ : α + β ≠ 0) (hS : g10 + g20 ≠ 0 ∨ g11 + g21 ≠ 0)
    {E : Fin 4 → MvPolynomial (Fin 3) K} {P : MvPolynomial (Fin 3) K} (hP : P ≠ 0)
    {D : MvPolynomial (Fin 4) K} (hD : D ≠ 0)
    (hfib : ∀ u : Fin 4 → K, eval u D ≠ 0 →
      ∀ ξ : Fin 11 → K, (∀ c, dotv (sRow g10 g11 g20 g21 α β (u c) c) ξ = 0) →
      ∀ j : Fin 4,
        eval (u ∘ triIdx 0) P * swz E u ξ j = eval (u ∘ triIdx j) P * swz E u ξ 0) :
    E 2 = 0 ∧ E 3 = 0 := by
  set σ := α + β
  set s0 := g10 + g20
  set s1 := g11 + g21
  set p3 : MvPolynomial (Fin 3) K := C g10 + C g11 * X 2
  set q0 : MvPolynomial (Fin 3) K := C g20 + C g21 * X 0
  set q1 : MvPolynomial (Fin 3) K := C g20 + C g21 * X 1
  set S0 : MvPolynomial (Fin 3) K := C s0 + C s1 * X 0
  set S1 : MvPolynomial (Fin 3) K := C s0 + C s1 * X 1
  set u0 : MvPolynomial (Fin 3) K := p3
  set u1 : MvPolynomial (Fin 3) K := C α * X 2
  set u2 : MvPolynomial (Fin 3) K := C β * X 2
  set w0 : MvPolynomial (Fin 3) K := C g20 * q0 * S1 - C s0 * q1 * S0
  set w1 : MvPolynomial (Fin 3) K := -(C g20 * C σ * X 0 * S1)
  set w2 : MvPolynomial (Fin 3) K := C s0 * C σ * X 1 * S0
  set S01 : MvPolynomial (Fin 3) K := S0 * S1
  -- Nonzero locus polynomial in `Fin 4`
  have htri0_inj : Function.Injective (triIdx 0) := by decide
  have htri1_inj : Function.Injective (triIdx 1) := by decide
  have hP0_ne : rename (triIdx 0) P ≠ 0 := fun h0 ↦ hP (rename_injective _ htri0_inj (by simpa using h0))
  have hS0_ne : (C s0 + C s1 * X 0 : MvPolynomial (Fin 4) K) ≠ 0 := by
    intro h0
    have e0 := congrArg (eval 0) h0
    have e1 := congrArg (eval (Pi.single 0 1)) h0
    simp at e0 e1; rw [e0, zero_add] at e1
    exact hS.elim (fun h ↦ h e0) (fun h ↦ h e1)
  have hS1_ne : (C s0 + C s1 * X 1 : MvPolynomial (Fin 4) K) ≠ 0 := by
    intro h0
    have e0 := congrArg (eval 0) h0
    have e1 := congrArg (eval (Pi.single 1 1)) h0
    simp at e0 e1; rw [e0, zero_add] at e1
    exact hS.elim (fun h ↦ h e0) (fun h ↦ h e1)
  set Qbig : MvPolynomial (Fin 4) K :=
    D * rename (triIdx 0) P * X 2 * (C s0 + C s1 * X 0) * (C s0 + C s1 * X 1)
  have hQbig : Qbig ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hD hP0_ne) (X_ne_zero 2)) hS0_ne) hS1_ne
  -- Helper: on the locus `Qbig ≠ 0`, any `(z0, z1, z2)` orthogonal to `ρ` gives `v · z = 0`
  have horth : ∀ u : Fin 4 → K, eval u Qbig ≠ 0 →
      let y1 : Fin 3 → K := u ∘ triIdx 1
      let r0 : K := u 2 * eval y1 (S01 * u0) + (u 2 - u 3) * eval y1 w0
      let r1 : K := u 2 * eval y1 (S01 * u1) + (u 2 - u 3) * eval y1 w1
      let r2 : K := u 2 * eval y1 (S01 * u2) + (u 2 - u 3) * eval y1 w2
      ∀ z0 z1 z2 : K, r0 * z0 + r1 * z1 + r2 * z2 = 0 →
        z0 * eval y1 (E 0) + z1 * eval y1 (E 2) + z2 * eval y1 (E 3) = 0 := by
    intro u hu y1 r0 r1 r2 z0 z1 z2 hrz
    simp only [Qbig, map_mul, eval_rename, eval_X, map_add, eval_C] at hu
    have hDu : eval u D ≠ 0 :=
      left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hu)))
    have hPu : eval (u ∘ triIdx 0) P ≠ 0 :=
      right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hu)))
    have hu2 : u 2 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hu))
    have hs0u : s0 + s1 * u 0 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hu)
    have hs1u : s0 + s1 * u 1 ≠ 0 := right_ne_zero_of_mul hu
    set ξ3 : K := ((g20 + u 0 * g21) * z0 - σ * u 0 * z1) / (s0 + s1 * u 0) with hξ3def
    set ξ4 : K := ((g20 + u 1 * g21) * z0 - σ * u 1 * z2) / (s0 + s1 * u 1) with hξ4def
    set ξ34 : K := ((g20 + u 2 * g21) * ξ3 - (s0 + s1 * u 2) * ξ4) / (σ * u 2) with hξ34def
    set ξ : Fin 11 → K := ![0, 0, z0, ξ3, ξ4, 0, 0, 0, z1, z2, ξ34]
    have hξ3m : (s0 + s1 * u 0) * ξ3 = (g20 + u 0 * g21) * z0 - σ * u 0 * z1 := by
      rw [hξ3def, mul_div_cancel₀ _ hs0u]
    have hξ4m : (s0 + s1 * u 1) * ξ4 = (g20 + u 1 * g21) * z0 - σ * u 1 * z2 := by
      rw [hξ4def, mul_div_cancel₀ _ hs1u]
    have hξ34m : (σ * u 2) * ξ34 = (g20 + u 2 * g21) * ξ3 - (s0 + s1 * u 2) * ξ4 := by
      rw [hξ34def, mul_div_cancel₀ _ (mul_ne_zero hσ hu2)]
    have hξrow : ∀ c : Fin 4, dotv (sRow g10 g11 g20 g21 α β (u c) c) ξ = 0 := by
      intro c
      have hdot_gen : ∀ (a b d e x3 x4 x34 : K) (k : Fin 4),
          dotv (exFaceVec (exitCoef a b d e) k) ![0, 0, z0, x3, x4, 0, 0, 0, z1, z2, x34] =
          match k with
          | 0 => b * z0 + (-a - b) * x3 + (-d - e) * z1
          | 1 => b * z0 + (-a - b) * x4 + (-d - e) * z2
          | 2 => b * x3 + (-a - b) * x4 + (-d - e) * x34
          | 3 => a * z0 + b * x3 + (-a - b) * x4 + d * z1 + e * z2 + (-d - e) * x34 := by
        intro a b d e x3 x4 x34 k
        match k with
        | 0 | 1 | 2 | 3 =>
          simp [dotv, exFaceVec, exitCoef, Fin.sum_univ_succ]; ring
      match c with
      | 0 =>
        rw [sRow, hdot_gen]; dsimp only [s0, s1, σ] at hξ3m ⊢; linear_combination -hξ3m
      | 1 =>
        rw [sRow, hdot_gen]; dsimp only [s0, s1, σ] at hξ4m ⊢; linear_combination -hξ4m
      | 2 =>
        rw [sRow, hdot_gen]; dsimp only [s0, s1, σ] at hξ34m ⊢; linear_combination -hξ34m
      | 3 =>
        rw [sRow, hdot_gen]
        have hr0e : r0 = u 2 * ((s0 + s1 * u 0) * (s0 + s1 * u 1) * (g10 + g11 * u 3)) +
            (u 2 - u 3) * (g20 * (g20 + g21 * u 0) * (s0 + s1 * u 1) -
              s0 * (g20 + g21 * u 1) * (s0 + s1 * u 0)) := by
          dsimp only [r0, y1, S01, u0, w0, p3, q0, q1, S0, S1]
          simp only [map_mul, map_add, map_sub, eval_C, eval_X, Function.comp_apply,
            triIdx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have hr1e : r1 = u 2 * ((s0 + s1 * u 0) * (s0 + s1 * u 1) * (α * u 3)) +
            (u 2 - u 3) * (-(g20 * σ * u 0 * (s0 + s1 * u 1))) := by
          dsimp only [r1, y1, S01, u1, w1, S0, S1]
          simp only [map_mul, map_add, map_neg, eval_C, eval_X, Function.comp_apply,
            triIdx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have hr2e : r2 = u 2 * ((s0 + s1 * u 0) * (s0 + s1 * u 1) * (β * u 3)) +
            (u 2 - u 3) * (s0 * σ * u 1 * (s0 + s1 * u 0)) := by
          dsimp only [r2, y1, S01, u2, w2, S0, S1]
          simp only [map_mul, map_add, eval_C, eval_X, Function.comp_apply,
            triIdx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have hrz' := hrz
        rw [hr0e, hr1e, hr2e] at hrz'
        have hden : (s0 + s1 * u 0) * (s0 + s1 * u 1) * u 2 ≠ 0 :=
          mul_ne_zero (mul_ne_zero hs0u hs1u) hu2
        refine mul_left_cancel₀ hden ?_
        rw [mul_zero]
        dsimp only [s0, s1, σ] at hξ3m hξ4m hξ34m hrz' ⊢
        linear_combination hrz' - ((g10 + g20 + (g11 + g21) * u 0) * (g10 + g20 + (g11 + g21) * u 1) * u 3) * hξ34m
          + ((u 2 - u 3) * g20 * (g10 + g20 + (g11 + g21) * u 1)) * hξ3m
          - ((u 2 - u 3) * (g10 + g20) * (g10 + g20 + (g11 + g21) * u 0)) * hξ4m
    have hf := hfib u hDu ξ hξrow 1
    have hw0z : swz E u ξ 0 = 0 := by
      simp [swz, upSlotIdx, ξ, Fin.sum_univ_four]
    have hw1 : swz E u ξ 1 = z0 * eval y1 (E 0) + z1 * eval y1 (E 2) + z2 * eval y1 (E 3) := by
      simp [swz, upSlotIdx, ξ, y1, Fin.sum_univ_four]
    rw [hw0z, mul_zero, hw1] at hf
    exact (mul_eq_zero.mp hf).resolve_left hPu
  -- Extract the three cross-product equations `(v × (S01 * U)) = 0` and `(v × W') = 0`
  have extract : ∀ A B : MvPolynomial (Fin 3) K,
      (∀ u : Fin 4 → K, eval u Qbig ≠ 0 →
        u 2 * eval (u ∘ triIdx 1) A + (u 2 - u 3) * eval (u ∘ triIdx 1) B = 0) →
      A = 0 ∧ B = 0 := by
    intro A B hAB
    have hpoly : X 2 * rename (triIdx 1) A + (X 2 - X 3) * rename (triIdx 1) B = 0 := by
      refine eq_zero_of_eval_eq_zero_on_nonzero_locus hQbig fun u hu ↦ ?_
      simp only [map_add, map_mul, map_sub, eval_X, eval_rename]
      exact hAB u hu
    have hcomp : ∀ F : MvPolynomial (Fin 3) K,
        aeval ![(X 0 : MvPolynomial (Fin 3) K), X 1, 0, X 2] (rename (triIdx 1) F) = F := by
      intro F
      rw [aeval_rename]
      have : (![(X 0 : MvPolynomial (Fin 3) K), X 1, 0, X 2] ∘ triIdx 1) = X := by
        funext i; fin_cases i <;> rfl
      rw [this, aeval_X_left_apply]
    have hB0 : B = 0 := by
      have h0 := congrArg (aeval ![(X 0 : MvPolynomial (Fin 3) K), X 1, 0, X 2]) hpoly
      simp only [map_add, map_mul, map_sub, map_zero, aeval_X, hcomp,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0
      have : (-X 2 : MvPolynomial (Fin 3) K) * B = 0 := by linear_combination h0
      exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr (X_ne_zero 2))
    rw [hB0, map_zero, mul_zero, add_zero] at hpoly
    have hA0 : A = 0 := by
      have h1 := (mul_eq_zero.mp hpoly).resolve_left (X_ne_zero 2)
      exact rename_injective _ htri1_inj (by simpa using h1)
    exact ⟨hA0, hB0⟩
  have hc2 := extract (E 0 * (S01 * u1) - E 2 * (S01 * u0)) (E 0 * w1 - E 2 * w0) (fun u hu ↦ by
    have h := horth u hu (u 2 * eval (u ∘ triIdx 1) (S01 * u1) + (u 2 - u 3) * eval (u ∘ triIdx 1) w1)
      (-(u 2 * eval (u ∘ triIdx 1) (S01 * u0) + (u 2 - u 3) * eval (u ∘ triIdx 1) w0)) 0 (by ring)
    simp only [map_sub, map_mul] at h ⊢
    linear_combination h)
  have hc1 := extract (E 3 * (S01 * u0) - E 0 * (S01 * u2)) (E 3 * w0 - E 0 * w2) (fun u hu ↦ by
    have h := horth u hu (-(u 2 * eval (u ∘ triIdx 1) (S01 * u2) + (u 2 - u 3) * eval (u ∘ triIdx 1) w2))
      0 (u 2 * eval (u ∘ triIdx 1) (S01 * u0) + (u 2 - u 3) * eval (u ∘ triIdx 1) w0) (by ring)
    simp only [map_sub, map_mul] at h ⊢
    linear_combination h)
  have hc0 := extract (E 2 * (S01 * u2) - E 3 * (S01 * u1)) (E 2 * w2 - E 3 * w1) (fun u hu ↦ by
    have h := horth u hu 0 (u 2 * eval (u ∘ triIdx 1) (S01 * u2) + (u 2 - u 3) * eval (u ∘ triIdx 1) w2)
      (-(u 2 * eval (u ∘ triIdx 1) (S01 * u1) + (u 2 - u 3) * eval (u ∘ triIdx 1) w1)) (by ring)
    simp only [map_sub, map_mul] at h ⊢
    linear_combination h)
  have hS01_ne : S01 ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · intro h0
      have e0 := congrArg (eval 0) h0
      have e1 := congrArg (eval (Pi.single 0 1)) h0
      simp [S0] at e0 e1; rw [e0, zero_add] at e1
      exact hS.elim (fun h ↦ h e0) (fun h ↦ h e1)
    · intro h0
      have e0 := congrArg (eval 0) h0
      have e1 := congrArg (eval (Pi.single 1 1)) h0
      simp [S1] at e0 e1; rw [e0, zero_add] at e1
      exact hS.elim (fun h ↦ h e0) (fun h ↦ h e1)
  have hu0 : E 2 * u2 - E 3 * u1 = 0 :=
    (mul_eq_zero.mp (by linear_combination hc0.1 : S01 * (E 2 * u2 - E 3 * u1) = 0)).resolve_left hS01_ne
  have hu1 : E 3 * u0 - E 0 * u2 = 0 :=
    (mul_eq_zero.mp (by linear_combination hc1.1 : S01 * (E 3 * u0 - E 0 * u2) = 0)).resolve_left hS01_ne
  have hu2 : E 0 * u1 - E 2 * u0 = 0 :=
    (mul_eq_zero.mp (by linear_combination hc2.1 : S01 * (E 0 * u1 - E 2 * u0) = 0)).resolve_left hS01_ne
  obtain ⟨-, ⟨h1a, h1b, h1c⟩, ⟨h2a, h2b, h2c⟩⟩ :=
    sq_mul_cross_eq_zero hu0 hu1 hu2 hc0.2 hc1.2 hc2.2
  rcases uw_cross_ne_zero hG0 hσ hS with hne | hne | hne
  · exact ⟨eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h1a).resolve_right hne),
      eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h2a).resolve_right hne)⟩
  · exact ⟨eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h1b).resolve_right hne),
      eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h2b).resolve_right hne)⟩
  · exact ⟨eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h1c).resolve_right hne),
      eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h2c).resolve_right hne)⟩

private def rev4 : Fin 4 → Fin 4 := ![3, 2, 1, 0]
private def rev3 : Fin 3 → Fin 3 := ![2, 1, 0]
private def rev11 : Fin 11 → Fin 11 := ![0, 4, 3, 2, 1, 10, 9, 7, 8, 6, 5]

/-- **Pure algebraic core of Theorem 40** (Lemma 40.1, its mirror, and Cases (c), (d)). -/
private theorem thm40_core_at [Infinite K] {g10 g11 g20 g21 α β : K}
    (hG0 : g10 ≠ 0 ∨ g20 ≠ 0) (hH : α ≠ 0 ∨ β ≠ 0)
    {E : Fin 4 → MvPolynomial (Fin 3) K} {P : MvPolynomial (Fin 3) K} (hP : P ≠ 0)
    {D : MvPolynomial (Fin 4) K} (hD : D ≠ 0)
    (hfib : ∀ u : Fin 4 → K, eval u D ≠ 0 →
      ∀ ξ : Fin 11 → K, (∀ c, dotv (sRow g10 g11 g20 g21 α β (u c) c) ξ = 0) →
      ∀ j : Fin 4,
        eval (u ∘ triIdx 0) P * swz E u ξ j = eval (u ∘ triIdx j) P * swz E u ξ 0) :
    (E 2 = 0 ∧ E 3 = 0) ∨ (E 2 = 0 ∧ E 1 = 0) := by
  -- Lemma 40.1
  by_cases h401 : α + β ≠ 0 ∧ (g10 + g20 ≠ 0 ∨ g11 + g21 ≠ 0)
  · exact Or.inl (lemma40_1_alg hG0 h401.1 h401.2 hP hD hfib)
  -- Mirror of Lemma 40.1 via direction reversal `1 ↔ 4, 2 ↔ 3`
  by_cases h401m : α ≠ 0 ∧ (g10 ≠ 0 ∨ g11 ≠ 0)
  · right
    set E' : Fin 4 → MvPolynomial (Fin 3) K :=
      ![rename rev3 (E 0), rename rev3 (E 3), rename rev3 (E 2), rename rev3 (E 1)]
    set P' : MvPolynomial (Fin 3) K := rename rev3 P
    have hrev3_inj : Function.Injective rev3 := by decide
    have hrev4_inj : Function.Injective rev4 := by decide
    have htri0_inj : Function.Injective (triIdx 0) := by decide
    have hP'_ne : P' ≠ 0 := fun h0 ↦ hP (rename_injective _ hrev3_inj (by simpa using h0))
    set D' : MvPolynomial (Fin 4) K := rename rev4 D * rename (rev4 ∘ triIdx 0) P
    have hD'_ne : D' ≠ 0 := mul_ne_zero
      (fun h0 ↦ hD (rename_injective _ hrev4_inj (by simpa using h0)))
      (fun h0 ↦ hP (rename_injective _ (hrev4_inj.comp htri0_inj) (by simpa using h0)))
    have hG0' : (-g10 - g20) ≠ 0 ∨ g20 ≠ 0 := by
      rcases hG0 with h1 | h2
      · by_cases h2' : g20 = 0
        · left; rw [h2', sub_zero]; exact neg_ne_zero.mpr h1
        · exact Or.inr h2'
      · exact Or.inr h2
    have hσ' : (-α - β) + β ≠ 0 := by
      have : (-α - β) + β = -α := by ring
      rw [this]; exact neg_ne_zero.mpr h401m.1
    have hS' : (-g10 - g20) + g20 ≠ 0 ∨ (-g11 - g21) + g21 ≠ 0 := by
      rcases h401m.2 with h1 | h2
      · left; have : (-g10 - g20) + g20 = -g10 := by ring
        rw [this]; exact neg_ne_zero.mpr h1
      · right; have : (-g11 - g21) + g21 = -g11 := by ring
        rw [this]; exact neg_ne_zero.mpr h2
    have hfib' : ∀ u : Fin 4 → K, eval u D' ≠ 0 →
        ∀ ξ : Fin 11 → K,
          (∀ c, dotv (sRow (-g10 - g20) (-g11 - g21) g20 g21 (-α - β) β (u c) c) ξ = 0) →
        ∀ j : Fin 4,
          eval (u ∘ triIdx 0) P' * swz E' u ξ j = eval (u ∘ triIdx j) P' * swz E' u ξ 0 := by
      intro u huD ξ hξ j
      simp only [D', map_mul, eval_rename] at huD
      have hDu : eval (u ∘ rev4) D ≠ 0 := left_ne_zero_of_mul huD
      have hP0u : eval ((u ∘ rev4) ∘ triIdx 0) P ≠ 0 := right_ne_zero_of_mul huD
      set u' : Fin 4 → K := u ∘ rev4
      set ξ' : Fin 11 → K := ξ ∘ rev11
      have hξ' : ∀ c : Fin 4, dotv (sRow g10 g11 g20 g21 α β (u' c) c) ξ' = 0 := by
        intro c
        have hc := hξ (rev4 c)
        have hdot : dotv (sRow g10 g11 g20 g21 α β (u' c) c) ξ' =
            dotv (sRow (-g10 - g20) (-g11 - g21) g20 g21 (-α - β) β (u (rev4 c)) (rev4 c)) ξ := by
          fin_cases c <;>
            simp [sRow, dotv, exFaceVec, exitCoef, u', ξ', rev4, rev11,
              Fin.sum_univ_succ, Fin.sum_univ_zero] <;> ring
        rw [hdot, hc]
      have hP_rev : ∀ l : Fin 4, eval (u ∘ triIdx l) P' = eval (u' ∘ triIdx (rev4 l)) P := by
        intro l
        rw [show P' = rename rev3 P from rfl, eval_rename]
        refine congrArg (fun f ↦ eval f P) (_root_.funext fun i ↦ ?_)
        fin_cases l <;> fin_cases i <;> rfl
      have hswz_rev : ∀ l : Fin 4, swz E' u ξ l = swz E u' ξ' (rev4 l) := by
        intro l
        have hE_rev : ∀ (k : Fin 4), eval (u ∘ triIdx l) (E' k) =
            eval (u' ∘ triIdx (rev4 l)) (E (![0, 3, 2, 1] k)) := by
          intro k
          have harg : (u ∘ triIdx l) ∘ rev3 = u' ∘ triIdx (rev4 l) := by
            funext i; fin_cases l <;> fin_cases i <;> rfl
          match k with
          | 0 => simp only [E', eval_rename, harg, Matrix.cons_val_zero]
          | 1 => simp only [E', eval_rename, harg, Matrix.cons_val_one, Matrix.cons_val_zero]
          | 2 => simp only [E', eval_rename, harg, Matrix.cons_val]
          | 3 => simp only [E', eval_rename, harg, Matrix.cons_val]
        match l with
        | 0 => simp [swz, Fin.sum_univ_four, hE_rev, upSlotIdx, ξ', rev4, rev11]; ring
        | 1 => simp [swz, Fin.sum_univ_four, hE_rev, upSlotIdx, ξ', rev4, rev11]; ring
        | 2 => simp [swz, Fin.sum_univ_four, hE_rev, upSlotIdx, ξ', rev4, rev11]; ring
        | 3 => simp [swz, Fin.sum_univ_four, hE_rev, upSlotIdx, ξ', rev4, rev11]; ring
      rw [hP_rev 0, hP_rev j, hswz_rev j, hswz_rev 0]
      have h1 := hfib u' hDu ξ' hξ' (rev4 j)
      have h2 := hfib u' hDu ξ' hξ' (rev4 0)
      have hmul : eval (u' ∘ triIdx 0) P *
          (eval (u' ∘ triIdx (rev4 0)) P * swz E u' ξ' (rev4 j) -
            eval (u' ∘ triIdx (rev4 j)) P * swz E u' ξ' (rev4 0)) = 0 := by
        linear_combination eval (u' ∘ triIdx (rev4 0)) P * h1 - eval (u' ∘ triIdx (rev4 j)) P * h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hP0u)
    obtain ⟨hE2', hE3'⟩ := lemma40_1_alg hG0' hσ' hS' hP'_ne hD'_ne hfib'
    exact ⟨rename_injective _ hrev3_inj (by simpa [E'] using hE2'),
      rename_injective _ hrev3_inj (by simpa [E'] using hE3')⟩
  -- Remaining cases: (c) `α + β = 0 ∧ g10 = g11 = 0`, or (d) `α = 0 ∧ s0 = s1 = 0`
  have htri0_inj : Function.Injective (triIdx 0) := by decide
  have htri1_inj : Function.Injective (triIdx 1) := by decide
  have htri2_inj : Function.Injective (triIdx 2) := by decide
  have htri3_inj : Function.Injective (triIdx 3) := by decide
  have hP0_ne : rename (triIdx 0) P ≠ 0 := fun h0 ↦ hP (rename_injective _ htri0_inj (by simpa using h0))
  have hP3_ne : rename (triIdx 3) P ≠ 0 := fun h0 ↦ hP (rename_injective _ htri3_inj (by simpa using h0))
  by_cases hσ0 : α + β = 0
  · -- Case (c): `α + β = 0` ⇒ `α ≠ 0`, so `g10 = g11 = 0`
    have hα0 : α ≠ 0 := fun h0 ↦ hH.elim (fun h ↦ h h0) fun h ↦ h (by linear_combination hσ0 - h0)
    have hg1 : g10 = 0 ∧ g11 = 0 := by
      by_contra hc; apply h401m; exact ⟨hα0, not_and_or.mp hc⟩
    have hβeq : β = -α := by linear_combination hσ0
    left
    have hE3 : E 3 = 0 := by
      have hpoly : rename (triIdx 2) (E 3) = 0 := by
        refine eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero hD hP0_ne) fun u hu ↦ ?_
        rw [map_mul, eval_rename] at hu
        set ξ : Fin 11 → K := Pi.single 10 1
        have hξ : ∀ c, dotv (sRow g10 g11 g20 g21 α β (u c) c) ξ = 0 := fun c ↦ by
          fin_cases c <;> simp [sRow, dotv, exFaceVec, exitCoef, ξ, Fin.sum_univ_succ, hβeq]
        have hf := hfib u (left_ne_zero_of_mul hu) ξ hξ 2
        have hw0 : swz E u ξ 0 = 0 := by simp [swz, upSlotIdx, ξ, Fin.sum_univ_four]
        have hw2 : swz E u ξ 2 = eval (u ∘ triIdx 2) (E 3) := by
          simp [swz, upSlotIdx, ξ, Fin.sum_univ_four]
        rw [hw0, mul_zero, hw2] at hf
        rw [eval_rename]
        exact (mul_eq_zero.mp hf).resolve_left (right_ne_zero_of_mul hu)
      exact rename_injective _ htri2_inj (by simpa using hpoly)
    have hE2 : E 2 = 0 := by
      have hpoly : rename (triIdx 1) (E 2) = 0 := by
        refine eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero hD hP0_ne) fun u hu ↦ ?_
        rw [map_mul, eval_rename] at hu
        set ξ : Fin 11 → K := ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0]
        have hξ : ∀ c, dotv (sRow g10 g11 g20 g21 α β (u c) c) ξ = 0 := fun c ↦ by
          fin_cases c <;> simp [sRow, dotv, exFaceVec, exitCoef, ξ, Fin.sum_univ_succ, hβeq] <;> ring
        have hf := hfib u (left_ne_zero_of_mul hu) ξ hξ 1
        have hw0 : swz E u ξ 0 = 0 := by simp [swz, upSlotIdx, ξ, Fin.sum_univ_four]
        have hw1 : swz E u ξ 1 = eval (u ∘ triIdx 1) (E 2) := by
          simp [swz, upSlotIdx, ξ, Fin.sum_univ_four, hE3]
        rw [hw0, mul_zero, hw1] at hf
        rw [eval_rename]
        exact (mul_eq_zero.mp hf).resolve_left (right_ne_zero_of_mul hu)
      exact rename_injective _ htri1_inj (by simpa using hpoly)
    exact ⟨hE2, hE3⟩
  · -- Case (d): `α + β ≠ 0` ⇒ `g10 + g20 = 0 ∧ g11 + g21 = 0`, so `g10 ≠ 0`, so `α = 0`
    have hS0 : g10 + g20 = 0 ∧ g11 + g21 = 0 := by
      by_contra hc; apply h401; exact ⟨hσ0, not_and_or.mp hc⟩
    have hg10 : g10 ≠ 0 := by
      rcases hG0 with h1 | h2
      · exact h1
      · intro h0; apply h2; linear_combination hS0.1 - h0
    have hα0 : α = 0 := by
      by_contra hc; apply h401m; exact ⟨hc, Or.inl hg10⟩
    right
    have hE1 : E 1 = 0 := by
      have hpoly : rename (triIdx 1) (E 1) = 0 := by
        refine eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero (mul_ne_zero hD hP0_ne) hP3_ne)
          fun u hu ↦ ?_
        rw [map_mul, map_mul, eval_rename, eval_rename] at hu
        have hDu := left_ne_zero_of_mul (left_ne_zero_of_mul hu)
        have hP0u := right_ne_zero_of_mul (left_ne_zero_of_mul hu)
        have hP3u := right_ne_zero_of_mul hu
        set ξ : Fin 11 → K := Pi.single 5 1
        have hξ : ∀ c, dotv (sRow g10 g11 g20 g21 α β (u c) c) ξ = 0 := fun c ↦ by
          fin_cases c <;> simp [sRow, dotv, exFaceVec, exitCoef, ξ, Fin.sum_univ_succ, hα0]
        have hf1 := hfib u hDu ξ hξ 1
        have hf3 := hfib u hDu ξ hξ 3
        have hw3 : swz E u ξ 3 = 0 := by simp [swz, upSlotIdx, ξ, Fin.sum_univ_four]
        have hw1 : swz E u ξ 1 = eval (u ∘ triIdx 1) (E 1) := by
          simp [swz, upSlotIdx, ξ, Fin.sum_univ_four]
        rw [hw3, mul_zero] at hf3
        have hw0 : swz E u ξ 0 = 0 := (mul_eq_zero.mp hf3.symm).resolve_left hP3u
        rw [hw0, mul_zero, hw1] at hf1
        rw [eval_rename]
        exact (mul_eq_zero.mp hf1).resolve_left hP0u
      exact rename_injective _ htri1_inj (by simpa using hpoly)
    have hE2 : E 2 = 0 := by
      have hpoly : rename (triIdx 2) (E 2) = 0 := by
        refine eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero (mul_ne_zero hD hP0_ne) hP3_ne)
          fun u hu ↦ ?_
        rw [map_mul, map_mul, eval_rename, eval_rename] at hu
        have hDu := left_ne_zero_of_mul (left_ne_zero_of_mul hu)
        have hP0u := right_ne_zero_of_mul (left_ne_zero_of_mul hu)
        have hP3u := right_ne_zero_of_mul hu
        set ξ : Fin 11 → K := ![0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0]
        have hξ : ∀ c, dotv (sRow g10 g11 g20 g21 α β (u c) c) ξ = 0 := fun c ↦ by
          fin_cases c <;> simp [sRow, dotv, exFaceVec, exitCoef, ξ, Fin.sum_univ_succ, hα0] <;> ring
        have hf2 := hfib u hDu ξ hξ 2
        have hf3 := hfib u hDu ξ hξ 3
        have hw3 : swz E u ξ 3 = 0 := by simp [swz, upSlotIdx, ξ, Fin.sum_univ_four]
        have hw2 : swz E u ξ 2 = eval (u ∘ triIdx 2) (E 2) := by
          simp [swz, upSlotIdx, ξ, Fin.sum_univ_four, hE1]
        rw [hw3, mul_zero] at hf3
        have hw0 : swz E u ξ 0 = 0 := (mul_eq_zero.mp hf3.symm).resolve_left hP3u
        rw [hw0, mul_zero, hw2] at hf2
        rw [eval_rename]
        exact (mul_eq_zero.mp hf2).resolve_left hP0u
      exact rename_injective _ htri2_inj (by simpa using hpoly)
    exact ⟨hE2, hE1⟩

end AlgCore

/-! ## Step 2: Connecting `R` and `hdvd` to `thm40_core_at` and Step 3 -/

section Main

private theorem pderiv_rename_unique {σ : Type*} [DecidableEq σ] (f : σ → σ) (v : σ)
    (hf : ∀ u, f u = v ↔ u = v) (P : MvPolynomial σ K) :
    pderiv v (rename f P) = rename f (pderiv v P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p u hp =>
    simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, hp, smul_eq_mul]
    by_cases huv : u = v
    · subst huv
      have hfv : f u = u := (hf u).mpr rfl
      simp [hfv]
    · have hfv : f u ≠ v := fun h ↦ huv ((hf u).mp h)
      simp [huv, hfv]

private theorem eval_vars01' {γ : MvPolynomial (Fin 8) K} (hγ : ∀ v ∈ γ.vars, v = 0 ∨ v = 1)
    {x y : Fin 8 → K} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : eval x γ = eval y γ := by
  refine hom_congr_vars (RingHom.ext fun r ↦ by simp) (fun i hi _ ↦ ?_) rfl
  rcases hγ i hi with rfl | rfl <;> simp [h0, h1]

/-- From `(γ X₇ + δ) ∣ R|_{Π₁}` with `γ, δ ∈ K[X₀, X₁]`, for `v ∈ {4, 5}` we have
`γ(a₀, a₁) · lg0 R v + (−δ(a₀, a₁)) · lg1 R v = 0` at `a`. -/
private theorem h45_vanish_of_dvd {R γ δ : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hγv : ∀ v ∈ γ.vars, v = 0 ∨ v = 1) (hδv : ∀ v ∈ δ.vars, v = 0 ∨ v = 1)
    (hdvd : (γ * X 7 + δ) ∣ rename piOne R) (a : Fin 3 → K)
    (hg0 : eval (piPt (a 0) (a 1) 0 0) γ ≠ 0) {v : Fin 8} (hv : v = 4 ∨ v = 5) :
    eval (piPt (a 0) (a 1) 0 0) γ * eval (zlev a 0) (lg0 R v) =
      eval (piPt (a 0) (a 1) 0 0) δ * eval (zlev a 0) (lg1 R v) := by
  obtain ⟨Q, hQ⟩ := hdvd
  have huniq : ∀ u : Fin 8, piOne u = v ↔ u = v := by
    intro u; rcases hv with rfl | rfl <;> (fin_cases u <;> decide)
  have hvγ : v ∉ γ.vars := fun hm ↦ by rcases hγv v hm with h | h <;> rcases hv with rfl | rfl <;> simp at h
  have hvδ : v ∉ δ.vars := fun hm ↦ by rcases hδv v hm with h | h <;> rcases hv with rfl | rfl <;> simp at h
  have hv7 : v ≠ 7 := by rcases hv with rfl | rfl <;> decide
  have hpd := congrArg (pderiv v) hQ
  rw [pderiv_rename_unique piOne v huniq, Derivation.leibniz, map_add, Derivation.leibniz,
    pderiv_eq_zero_of_notMem_vars hvγ, pderiv_eq_zero_of_notMem_vars hvδ, pderiv_X_of_ne hv7.symm] at hpd
  simp only [smul_eq_mul, zero_mul, mul_zero, add_zero, zero_add] at hpd
  set g0 := eval (piPt (a 0) (a 1) 0 0) γ
  set d0 := eval (piPt (a 0) (a 1) 0 0) δ
  set y0 := -d0 / g0
  set x : Fin 8 → K := piPt (a 0) (a 1) ![a 2, a 2, a 2] y0
  have hev := congrArg (eval x) hpd
  rw [eval_rename, map_mul, map_add, map_mul, eval_X] at hev
  have hcomp : x ∘ piOne = zlev a y0 ∘ levelMap := by
    funext k; fin_cases k <;> rfl
  have hxγ : eval x γ = g0 := eval_vars01' hγv (by simp [x, piPt]) (by simp [x, piPt])
  have hxδ : eval x δ = d0 := eval_vars01' hδv (by simp [x, piPt]) (by simp [x, piPt])
  have hx7 : x 7 = y0 := rfl
  rw [hcomp, ← eval_rename, show rename levelMap (pderiv v R) = lgrad R v from rfl,
    hxγ, hxδ, hx7] at hev
  have hroot : g0 * y0 + d0 = 0 := by simp only [y0]; field_simp [hg0]; ring
  rw [hroot, zero_mul, eval_lgrad_zlev hR v a y0] at hev
  have := congrArg (fun z ↦ g0 * z) hev
  simp only [mul_add, mul_zero, y0] at this
  have hcancel : g0 * (-d0 / g0 * eval (zlev a 0) (lg1 R v)) =
      -d0 * eval (zlev a 0) (lg1 R v) := by field_simp [hg0]
  rw [hcancel] at this
  linear_combination this

/-- `ecoef` expressed as evaluation of an explicit polynomial in `Y : Fin 3 → K`. -/
private def ecoefPoly (R : MvPolynomial (Fin 8) K) (gb db a1 a2 y0 : K) (k : Fin 4) :
    MvPolynomial (Fin 3) K :=
  let sub (s : Fin 8) (v : K) : Fin 8 → MvPolynomial (Fin 3) K :=
    Function.update ![C a1, C a2, C a2, C a2, C y0 + X 0, C y0 + X 1, C y0 + X 2, 0] s (C v)
  let tc (m : Fin 8 → MvPolynomial (Fin 3) K) : MvPolynomial (Fin 3) K :=
    C db * (aeval (Function.update m 7 1) R - aeval (Function.update m 7 0) R) -
      C gb * aeval (Function.update m 7 0) R
  tc (sub (slot4 k) 1) - tc (sub (slot4 k) 0)

private theorem eval_ecoefPoly (R : MvPolynomial (Fin 8) K) (gb db a1 a2 y0 : K)
    (k : Fin 4) (u : Fin 3 → K) :
    eval u (ecoefPoly R gb db a1 a2 y0 k) =
      ecoef R gb db a1 a2 (fun i ↦ y0 + u i) k := by
  simp only [ecoefPoly, ecoef, tc1, map_sub, map_mul, eval_C]
  have hev : ∀ (s : Fin 8) (v c : K),
      eval u (aeval (Function.update
        (Function.update ![C a1, C a2, C a2, C a2, C y0 + X 0, C y0 + X 1, C y0 + X 2, 0]
          s (C v)) 7 (C c)) R) =
      eval (Function.update (Function.update (piPt a1 a2 (fun i ↦ y0 + u i) 0) s v) 7 c) R := by
    intro s v c
    rw [O2ConjSInfra.eval_aeval_subst]
    refine congrArg (fun f ↦ eval f R) (_root_.funext fun j ↦ ?_)
    by_cases h7 : j = 7
    · subst h7; simp
    · rw [Function.update_of_ne h7, Function.update_of_ne h7]
      by_cases hs : j = s
      · subst hs; simp
      · rw [Function.update_of_ne hs, Function.update_of_ne hs]
        fin_cases j <;> simp [piPt]
  have h1 := hev (slot4 k) 1 1; have h2 := hev (slot4 k) 1 0
  have h3 := hev (slot4 k) 0 1; have h4 := hev (slot4 k) 0 0
  simp only [map_one, map_zero] at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4]

private theorem ecoef_diag_eq (hR : PolyMA R) (gb db a1 a2 t : K) {k : Fin 4} (hk : k ≠ 0) :
    ecoef R gb db a1 a2 ![t, t, t] k =
      db * eval (zlev ![a1, a2, t] 0) (lg1 R (slot4 k)) -
        gb * eval (zlev ![a1, a2, t] 0) (lg0 R (slot4 k)) := by
  have hs7 : slot4 k ≠ 7 := by fin_cases k <;> decide
  have hdiff : ∀ (m : Fin 8 → K),
      eval (Function.update m (slot4 k) 1) R - eval (Function.update m (slot4 k) 0) R =
        eval m (pderiv (slot4 k) R) := by
    intro m
    obtain ⟨he, hnot⟩ := (aff_of_degreeOf_le (hR (slot4 k))).eq
    have h1 := congrArg (eval (Function.update m (slot4 k) 1)) he
    have h0 := congrArg (eval (Function.update m (slot4 k) 0)) he
    simp only [map_add, map_mul, eval_X, Function.update_self, one_mul, zero_mul, add_zero] at h1 h0
    rw [O2ConjSInfra.eval_update_of_notMem_vars (O2LevelIdeal.notMem_vars_zs_self _ _)] at h1 h0
    rw [O2ConjSInfra.eval_update_of_notMem_vars hnot] at h1
    linear_combination h1 - h0
  set m := piPt a1 a2 ![t, t, t] 0
  have h1 : eval (Function.update (Function.update m (slot4 k) 1) 7 1) R -
      eval (Function.update (Function.update m (slot4 k) 0) 7 1) R =
      eval (Function.update m 7 1) (pderiv (slot4 k) R) := by
    rw [Function.update_comm hs7, Function.update_comm hs7]; exact hdiff (Function.update m 7 1)
  have h0 : eval (Function.update (Function.update m (slot4 k) 1) 7 0) R -
      eval (Function.update (Function.update m (slot4 k) 0) 7 0) R =
      eval (Function.update m 7 0) (pderiv (slot4 k) R) := by
    rw [Function.update_comm hs7, Function.update_comm hs7]; exact hdiff (Function.update m 7 0)
  have heco : ecoef R gb db a1 a2 ![t, t, t] k =
      db * (eval (Function.update m 7 1) (pderiv (slot4 k) R) -
        eval (Function.update m 7 0) (pderiv (slot4 k) R)) -
        gb * eval (Function.update m 7 0) (pderiv (slot4 k) R) := by
    unfold ecoef tc1; linear_combination db * (h1 - h0) - gb * h0
  have hm0 : Function.update m 7 0 = zlev ![a1, a2, t] 0 ∘ levelMap := by
    funext j; fin_cases j <;> rfl
  have hm1 : Function.update m 7 1 = zlev ![a1, a2, t] 1 ∘ levelMap := by
    funext j; fin_cases j <;> rfl
  rw [heco, hm0, hm1, ← eval_rename, ← eval_rename]
  change db * (eval (zlev ![a1, a2, t] 1) (lgrad R (slot4 k)) -
      eval (zlev ![a1, a2, t] 0) (lgrad R (slot4 k))) -
      gb * eval (zlev ![a1, a2, t] 0) (lgrad R (slot4 k)) = _
  rw [eval_lgrad_zlev hR _ _ 1, eval_lgrad_zlev hR _ _ 0]
  ring

/-- **Theorem 40, the algebraic part (`Thm40Alg`)**, over any infinite field. -/
theorem thm40Alg_of_infinite [Infinite K] : Thm40Alg (K := K) := by
  intro R hR _hI _hV _hG hO hA hpiv γ δ hγv hδv hγ0 hdvd hfib
  have hα := hO.1
  -- Nonzero polynomial cutting out `SubA` on `Fin 4` (`zlev` coords `(a₀, a₁, a₂, y)`)
  obtain ⟨gA, hgA, hgenA⟩ := exists_generic_subA hR hA
  -- Pull `gA` to `Fin 3` at `y = 0` (note `gA` is built from `lg0, lg1`, independent of `X 3`,
  -- or just pick `y*` with `aeval ![X 0, X 1, X 2, C y*] gA ≠ 0`)
  obtain ⟨z0, hz0⟩ : ∃ z : Fin 4 → K, eval z gA ≠ 0 := by
    by_contra hc; push Not at hc; exact hgA (MvPolynomial.funext fun z ↦ by simpa using hc z)
  set gA3 : MvPolynomial (Fin 3) K := aeval ![X 0, X 1, X 2, C (z0 3)] gA with hgA3def
  have hgA3 : gA3 ≠ 0 := fun h0 ↦ hz0 (by
    have e := congrArg (eval (z0 ∘ Fin.castSucc)) h0
    rw [map_zero, hgA3def, O2ConjSInfra.eval_aeval_subst] at e
    have hf : (fun i : Fin 4 ↦ eval (z0 ∘ Fin.castSucc)
        ((![X 0, X 1, X 2, C (z0 3)] : Fin 4 → MvPolynomial (Fin 3) K) i)) = z0 := by
      funext i; fin_cases i <;> simp
    rw [hf] at e; exact e)
  -- `γ(a₀, a₁)` and `γ(a₁, a₂)` as nonzero polynomials in `Fin 3`
  set γ01 : MvPolynomial (Fin 3) K := aeval ![X 0, X 1, 0, 0, 0, 0, 0, 0] γ with hγ01def
  set γ12 : MvPolynomial (Fin 3) K := aeval ![X 1, X 2, 0, 0, 0, 0, 0, 0] γ with hγ12def
  have hγ01 : γ01 ≠ 0 := by
    obtain ⟨x, hx⟩ : ∃ x : Fin 8 → K, eval x γ ≠ 0 := by
      by_contra hc; push Not at hc; exact hγ0 (MvPolynomial.funext fun x ↦ by simpa using hc x)
    intro h0
    have e := congrArg (eval ![x 0, x 1, 0]) h0
    rw [map_zero, hγ01def, O2ConjSInfra.eval_aeval_subst] at e
    have heq : eval (fun i ↦ eval ![x 0, x 1, 0]
        ((![X 0, X 1, 0, 0, 0, 0, 0, 0] : Fin 8 → MvPolynomial (Fin 3) K) i)) γ = eval x γ :=
      eval_vars01' hγv (by simp) (by simp)
    exact hx (heq ▸ e)
  have hγ12 : γ12 ≠ 0 := by
    obtain ⟨x, hx⟩ : ∃ x : Fin 8 → K, eval x γ ≠ 0 := by
      by_contra hc; push Not at hc; exact hγ0 (MvPolynomial.funext fun x ↦ by simpa using hc x)
    intro h0
    have e := congrArg (eval ![0, x 0, x 1]) h0
    rw [map_zero, hγ12def, O2ConjSInfra.eval_aeval_subst] at e
    have heq : eval (fun i ↦ eval ![0, x 0, x 1]
        ((![X 1, X 2, 0, 0, 0, 0, 0, 0] : Fin 8 → MvPolynomial (Fin 3) K) i)) γ = eval x γ :=
      eval_vars01' hγv (by simp) (by simp)
    exact hx (heq ▸ e)
  -- Nonzero `piv(a₁, a₂, Y*)` in `Fin 3` from `hpiv : rename piOne (pderiv 7 R) ≠ 0`
  obtain ⟨xp, hxp⟩ : ∃ x : Fin 8 → K, eval x (rename piOne (pderiv 7 R)) ≠ 0 := by
    by_contra hc; push Not at hc; exact hpiv (MvPolynomial.funext fun x ↦ by simpa using hc x)
  set piv12 : MvPolynomial (Fin 3) K :=
    aeval ![X 1, X 2, X 2, X 2, C (xp 4), C (xp 5), C (xp 6), 0] (pderiv 7 R) with hpiv12def
  have hpiv12 : piv12 ≠ 0 := by
    intro h0
    have e := congrArg (eval ![0, xp 0, xp 1]) h0
    rw [map_zero, hpiv12def, O2ConjSInfra.eval_aeval_subst] at e
    obtain ⟨-, h7⟩ := (aff_of_degreeOf_le (hR 7)).eq
    have heq : eval (fun i ↦ eval ![0, xp 0, xp 1]
        ((![X 1, X 2, X 2, X 2, C (xp 4), C (xp 5), C (xp 6), 0] : Fin 8 → MvPolynomial (Fin 3) K) i))
        (pderiv 7 R) = eval xp (rename piOne (pderiv 7 R)) := by
      rw [eval_rename]
      refine hom_congr_vars (RingHom.ext fun r ↦ by simp) (fun i hi _ ↦ ?_) rfl
      fin_cases i <;> simp [piOne]
      · exact absurd hi h7
    exact hxp (heq ▸ e)
  -- Combine into one nonzero polynomial `G3 : MvPolynomial (Fin 3) K`
  set G3 : MvPolynomial (Fin 3) K := gA3 * γ01 * γ12 * piv12
  have hG3 : G3 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hgA3 hγ01) hγ12) hpiv12
  -- Pick one point `a*` where `G3(a*) ≠ 0`, and fix `a0* := a* 0`
  obtain ⟨aStar, haStar⟩ : ∃ a : Fin 3 → K, eval a G3 ≠ 0 := by
    by_contra hc; push Not at hc; exact hG3 (MvPolynomial.funext fun a ↦ by simpa using hc a)
  set G2 : MvPolynomial (Fin 4) K := aeval ![C (aStar 0), X 0, X 1] G3 with hG2def
  have hG2 : G2 ≠ 0 := fun h0 ↦ haStar (by
    have e := congrArg (eval ![aStar 1, aStar 2, 0, 0]) h0
    rw [map_zero, hG2def, O2ConjSInfra.eval_aeval_subst] at e
    have hf : (fun i : Fin 3 ↦ eval ![aStar 1, aStar 2, 0, 0]
        ((![C (aStar 0), X 0, X 1] : Fin 3 → MvPolynomial (Fin 4) K) i)) = aStar := by
      funext i; fin_cases i <;> simp
    rw [hf] at e; exact e)
  -- Key: at every `z : Fin 4 → K` with `eval z G2 ≠ 0`, all `2 × 2` minors of `[lg0; lg1]` vanish at `z`
  have hminors : ∀ v ∈ ({1, 2, 4, 5} : Finset (Fin 8)), ∀ w ∈ ({1, 2, 4, 5} : Finset (Fin 8)),
      lg0 R v * lg1 R w - lg1 R v * lg0 R w = 0 := by
    intro v hv w hw
    refine eq_zero_of_eval_eq_zero_on_nonzero_locus hG2 fun z hz ↦ ?_
    set a : Fin 3 → K := ![aStar 0, z 0, z 1]
    have haG : eval a G3 ≠ 0 := by
      rw [hG2def, O2ConjSInfra.eval_aeval_subst] at hz
      have hf : (fun i : Fin 3 ↦ eval z
          ((![C (aStar 0), X 0, X 1] : Fin 3 → MvPolynomial (Fin 4) K) i)) = a := by
        funext i; fin_cases i <;> simp [a]
      rwa [hf] at hz
    simp only [G3, map_mul] at haG
    have haSubA : (exitPar R a).SubA := by
      have hgAa : eval a gA3 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))
      have hz' : eval ![a 0, a 1, a 2, z0 3] gA ≠ 0 := by
        rw [hgA3def, O2ConjSInfra.eval_aeval_subst] at hgAa
        have hf : (fun i : Fin 4 ↦ eval a
            ((![X 0, X 1, X 2, C (z0 3)] : Fin 4 → MvPolynomial (Fin 3) K) i)) =
            ![a 0, a 1, a 2, z0 3] := by funext i; fin_cases i <;> simp
        rwa [hf] at hgAa
      have := hgenA ![a 0, a 1, a 2, z0 3] hz'
      have e : (![a 0, a 1, a 2, z0 3] : Fin 4 → K) ∘ Fin.castSucc = a := by
        funext i; fin_cases i <;> rfl
      rwa [e] at this
    have haγ0 : eval (piPt (a 0) (a 1) 0 0) γ ≠ 0 := by
      have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))
      rw [hγ01def, O2ConjSInfra.eval_aeval_subst] at h1
      have heq : eval (fun i ↦ eval a
          ((![X 0, X 1, 0, 0, 0, 0, 0, 0] : Fin 8 → MvPolynomial (Fin 3) K) i)) γ =
          eval (piPt (a 0) (a 1) 0 0) γ := eval_vars01' hγv (by simp [piPt]) (by simp [piPt])
      rwa [← heq]
    have haγ1 : eval (piPt (a 1) (a 2) 0 0) γ ≠ 0 := by
      have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul haG)
      rw [hγ12def, O2ConjSInfra.eval_aeval_subst] at h1
      have heq : eval (fun i ↦ eval a
          ((![X 1, X 2, 0, 0, 0, 0, 0, 0] : Fin 8 → MvPolynomial (Fin 3) K) i)) γ =
          eval (piPt (a 1) (a 2) 0 0) γ := eval_vars01' hγv (by simp [piPt]) (by simp [piPt])
      rwa [← heq]
    have haPiv : eval (piPt (a 1) (a 2) ![xp 4, xp 5, xp 6] 0) (pderiv 7 R) ≠ 0 := by
      have h1 := right_ne_zero_of_mul haG
      rw [hpiv12def, O2ConjSInfra.eval_aeval_subst] at h1
      have hf : (fun i : Fin 8 ↦ eval a
          ((![X 1, X 2, X 2, X 2, C (xp 4), C (xp 5), C (xp 6), 0] : Fin 8 → MvPolynomial (Fin 3) K) i)) =
          piPt (a 1) (a 2) ![xp 4, xp 5, xp 6] 0 := by funext i; fin_cases i <;> simp [piPt]
      rwa [hf] at h1
    -- Shift parameters at `y0 = -δ(a₀, a₁) / γ(a₀, a₁)`
    set p := exitPar R a
    set g0 := eval (piPt (a 0) (a 1) 0 0) γ
    set d0 := eval (piPt (a 0) (a 1) 0 0) δ
    set y0 := -d0 / g0
    have hh4 := h45_vanish_of_dvd hR hγv hδv hdvd a haγ0 (Or.inl rfl)
    have hh5 := h45_vanish_of_dvd hR hγv hδv hdvd a haγ0 (Or.inr rfl)
    have hp4 : p.h40 + y0 * p.h41 = 0 := by
      change eval (zlev a 0) (lg0 R 4) + (-d0 / g0) * eval (zlev a 0) (lg1 R 4) = 0
      field_simp [haγ0]; linear_combination hh4
    have hp5 : p.h50 + y0 * p.h51 = 0 := by
      change eval (zlev a 0) (lg0 R 5) + (-d0 / g0) * eval (zlev a 0) (lg1 R 5) = 0
      field_simp [haγ0]; linear_combination hh5
    have hH_ne : p.h41 ≠ 0 ∨ p.h51 ≠ 0 := by
      by_contra h0; push Not at h0
      apply haSubA.1
      refine ⟨?_, h0.1, ?_, h0.2⟩
      · rw [h0.1, mul_zero, add_zero] at hp4; exact hp4
      · rw [h0.2, mul_zero, add_zero] at hp5; exact hp5
    have hG0_ne : p.g10 + y0 * p.g11 ≠ 0 ∨ p.g20 + y0 * p.g21 ≠ 0 := by
      by_contra h0; push Not at h0
      obtain ⟨i, j, hij⟩ := haSubA.2
      apply hij
      have hm : ∀ k : Fin 4, ![p.g10, p.g20, p.h40, p.h50] k =
          -y0 * ![p.g11, p.g21, p.h41, p.h51] k := by
        intro k
        match k with
        | 0 => simp only [Matrix.cons_val_zero]; linear_combination h0.1
        | 1 => simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; linear_combination h0.2
        | 2 => simp only [Matrix.cons_val]; linear_combination hp4
        | 3 => simp only [Matrix.cons_val]; linear_combination hp5
      rw [hm i, hm j]; ring
    -- Build shifted `D, P, E` and apply `thm40_core_at`
    obtain ⟨D, hD, hDf⟩ := hfib a haSubA haγ1
    set gb := eval (piPt (a 1) (a 2) 0 0) γ
    set db := eval (piPt (a 1) (a 2) 0 0) δ
    set Ds : MvPolynomial (Fin 4) K := aeval (fun c : Fin 4 ↦ C y0 + X c) D with hDsdef
    have hDs : Ds ≠ 0 := by
      intro h0; apply hD
      have e := congrArg (aeval (fun c : Fin 4 ↦ X c - C y0)) h0
      rw [map_zero, hDsdef, ← AlgHom.comp_apply, comp_aeval] at e
      have hf : (fun c : Fin 4 ↦ aeval (fun i : Fin 4 ↦ X i - C y0) (C y0 + X c)) = X := by
        funext c; simp
      rw [hf, aeval_X_left_apply] at e; exact e
    set Ps : MvPolynomial (Fin 3) K :=
      aeval ![C (a 1), C (a 2), C (a 2), C (a 2), C y0 + X 0, C y0 + X 1, C y0 + X 2, 0] (pderiv 7 R) with hPsdef
    have hPs_eval : ∀ u : Fin 3 → K,
        eval u Ps = eval (piPt (a 1) (a 2) (fun i ↦ y0 + u i) 0) (pderiv 7 R) := fun u ↦ by
      rw [hPsdef, O2ConjSInfra.eval_aeval_subst]
      refine congrArg (fun f ↦ eval f (pderiv 7 R)) (_root_.funext fun j ↦ ?_)
      fin_cases j <;> simp [piPt]
    have hPs : Ps ≠ 0 := fun h0 ↦ haPiv (by
      have e := congrArg (eval ![xp 4 - y0, xp 5 - y0, xp 6 - y0]) h0
      rw [map_zero, hPs_eval] at e
      have hf : (fun i : Fin 3 ↦ y0 + (![xp 4 - y0, xp 5 - y0, xp 6 - y0] : Fin 3 → K) i) =
          ![xp 4, xp 5, xp 6] := by funext i; fin_cases i <;> simp
      rw [hf] at e; exact e)
    set Es : Fin 4 → MvPolynomial (Fin 3) K := fun k ↦ ecoefPoly R gb db (a 1) (a 2) y0 k
    have hfib_s : ∀ u : Fin 4 → K, eval u Ds ≠ 0 →
        ∀ ξ : Fin 11 → K,
          (∀ c, dotv (sRow (p.g10 + y0 * p.g11) p.g11 (p.g20 + y0 * p.g21) p.g21 p.h41 p.h51 (u c) c) ξ = 0) →
        ∀ j : Fin 4,
          eval (u ∘ triIdx 0) Ps * swz Es u ξ j = eval (u ∘ triIdx j) Ps * swz Es u ξ 0 := by
      intro u huD ξ hξ j
      set t : Fin 4 → K := fun c ↦ y0 + u c
      have htD : eval t D ≠ 0 := by
        rw [hDsdef, O2ConjSInfra.eval_aeval_subst] at huD
        have hf : (fun c : Fin 4 ↦ eval u (C y0 + X c)) = t := by funext c; simp [t]
        rwa [hf] at huD
      have hrow : ∀ c, dotv (p.row (t c) c) ξ = 0 := fun c ↦ by
        have h1 : p.g10 + t c * p.g11 = p.g10 + y0 * p.g11 + u c * p.g11 := by simp [t]; ring
        have h2 : p.g20 + t c * p.g21 = p.g20 + y0 * p.g21 + u c * p.g21 := by simp [t]; ring
        have h3 : p.h40 + t c * p.h41 = u c * p.h41 := by simp [t]; linear_combination hp4
        have h4 : p.h50 + t c * p.h51 = u c * p.h51 := by simp [t]; linear_combination hp5
        have hEq : p.row (t c) c =
            sRow (p.g10 + y0 * p.g11) p.g11 (p.g20 + y0 * p.g21) p.g21 p.h41 p.h51 (u c) c := by
          unfold ExitParams.row sRow; rw [h1, h2, h3, h4]
        rw [hEq]; exact hξ c
      have hswz : ∀ l, swz Es u ξ l = wz R gb db a t ξ l := fun l ↦ by
        simp only [swz, wz, Es, eval_ecoefPoly]; rfl
      rw [hPs_eval, hPs_eval, hswz, hswz]
      exact hDf t htD ξ hrow j
    have hcore := thm40_core_at hG0_ne hH_ne hPs hDs hfib_s
    -- Step 3: evaluate `Es k` on the diagonal `u = ![z 2 - y0, z 2 - y0, z 2 - y0]`
    set t := z 2
    set uD : Fin 3 → K := ![t - y0, t - y0, t - y0]
    have hdiag : ∀ k : Fin 4, eval uD (Es k) = ecoef R gb db (a 1) (a 2) ![t, t, t] k := by
      intro k
      rw [eval_ecoefPoly]
      have hf : (fun i : Fin 3 ↦ y0 + uD i) = ![t, t, t] := by funext i; fin_cases i <;> simp [uD]
      rw [hf]
    have hsum123 : ecoef R gb db (a 1) (a 2) ![t, t, t] 1 +
        ecoef R gb db (a 1) (a 2) ![t, t, t] 2 +
        ecoef R gb db (a 1) (a 2) ![t, t, t] 3 = 0 := by
      rw [ecoef_diag_eq hR _ _ _ _ _ (by decide), ecoef_diag_eq hR _ _ _ _ _ (by decide),
        ecoef_diag_eq hR _ _ _ _ _ (by decide)]
      have h3 := lgrad_three hα
      have hlg0 : eval (zlev ![a 1, a 2, t] 0) (lg0 R 1) +
          eval (zlev ![a 1, a 2, t] 0) (lg0 R 2) +
          eval (zlev ![a 1, a 2, t] 0) (lg0 R 3) = 0 := by
        have e := congrArg (eval (zlev ![a 1, a 2, t] 0)) h3
        simp only [map_add, map_neg, map_sub, eval_lgrad_zlev hR _ _ 0, zero_mul, add_zero] at e
        linear_combination e
      have hlg1 : eval (zlev ![a 1, a 2, t] 0) (lg1 R 1) +
          eval (zlev ![a 1, a 2, t] 0) (lg1 R 2) +
          eval (zlev ![a 1, a 2, t] 0) (lg1 R 3) = 0 := by
        have e1 := congrArg (eval (zlev ![a 1, a 2, t] 1)) h3
        simp only [map_add, map_neg, map_sub, eval_lgrad_zlev hR _ _ 1, one_mul] at e1
        linear_combination e1 - hlg0
      simp only [slot4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination db * hlg1 - gb * hlg0
    have h12 : ecoef R gb db (a 1) (a 2) ![t, t, t] 1 = 0 ∧
        ecoef R gb db (a 1) (a 2) ![t, t, t] 2 = 0 := by
      rcases hcore with ⟨h2, h3⟩ | ⟨h2, h1⟩
      · have e2 : ecoef R gb db (a 1) (a 2) ![t, t, t] 2 = 0 := by rw [← hdiag 2, h2, map_zero]
        have e3 : ecoef R gb db (a 1) (a 2) ![t, t, t] 3 = 0 := by rw [← hdiag 3, h3, map_zero]
        exact ⟨by linear_combination hsum123 - e2 - e3, e2⟩
      · have e2 : ecoef R gb db (a 1) (a 2) ![t, t, t] 2 = 0 := by rw [← hdiag 2, h2, map_zero]
        have e1 : ecoef R gb db (a 1) (a 2) ![t, t, t] 1 = 0 := by rw [← hdiag 1, h1, map_zero]
        exact ⟨e1, e2⟩
    -- All four `lg0, lg1` for `{1, 2, 4, 5}` satisfy `gb * lg0 = db * lg1` at `z`
    have hprop : ∀ u ∈ ({1, 2, 4, 5} : Finset (Fin 8)),
        gb * eval z (lg0 R u) = db * eval z (lg1 R u) := by
      intro u hu
      have hz_eq : z ∘ Fin.castSucc = ![a 1, a 2, t] := by funext i; fin_cases i <;> rfl
      have e0 : eval z (lg0 R u) = eval (zlev ![a 1, a 2, t] 0) (lg0 R u) := by
        rw [eval_lg0_eq hR u z, hz_eq]
      have e1 : eval z (lg1 R u) = eval (zlev ![a 1, a 2, t] 0) (lg1 R u) := by
        rw [eval_lg1_eq hR u z, hz_eq]
      rw [e0, e1]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · have := h12.1; rw [ecoef_diag_eq hR _ _ _ _ _ (by decide)] at this
        simp only [slot4, Matrix.cons_val_one, Matrix.cons_val] at this
        linear_combination -this
      · have := h12.2; rw [ecoef_diag_eq hR _ _ _ _ _ (by decide)] at this
        simp only [slot4, Matrix.cons_val] at this
        linear_combination -this
      · exact h45_vanish_of_dvd hR hγv hδv hdvd ![a 1, a 2, t] haγ1 (Or.inl rfl)
      · exact h45_vanish_of_dvd hR hγv hδv hdvd ![a 1, a 2, t] haγ1 (Or.inr rfl)
    have hpv := hprop v hv
    have hpw := hprop w hw
    simp only [map_sub, map_mul]
    have hmul : gb * (eval z (lg0 R v) * eval z (lg1 R w) - eval z (lg1 R v) * eval z (lg0 R w)) = 0 := by
      linear_combination eval z (lg1 R w) * hpv - eval z (lg1 R v) * hpw
    exact (mul_eq_zero.mp hmul).resolve_left haγ1
  exact hA.1 fun v hv w hw ↦ sub_eq_zero.mp (hminors v hv w hw)

end Main

/-- **Theorem 40, the algebraic part (`Thm40Alg`)**, characteristic zero. -/
theorem thm40Alg [CharZero K] : Thm40Alg (K := K) := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  exact thm40Alg_of_infinite

/-- **Theorem 40 (`Thm40`)**, characteristic zero. -/
theorem thm40 [CharZero K] : Thm40 (K := K) := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  exact thm40_of_alg thm40Alg

/-- **`S1NoA`** (sub-case (A) is empty), characteristic zero. -/
theorem s1NoA [CharZero K] : S1NoA (K := K) := s1NoA_of_thm40Alg thm40Alg

end

end IntegrableSystems.CubeType.O2ConjS1

