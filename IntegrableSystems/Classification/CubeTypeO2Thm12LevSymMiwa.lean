module

public import IntegrableSystems.Classification.CubeTypeO2Thm12LevSymAff

/-!
# Level symmetries of the Miwa forms (T12.10, T12.11, kind `.hom (.miwa r)`)

Jet tower `docs/conjectures/o2-jet-tower.md` §13.4, row Miwa of the `LevSym` table.

For `A = X₀X₇ + r(X₁X₆ − X₂X₅ + X₃X₄)` (`r ≠ 0`): every level map is affine (two poles in level
`1` or `2` kill the pullback, a pole at level `0` or `3` makes it independent of `X₁`), the
translations vanish (the linear coefficients), so every `σ_k` is a scaling and the twist is the
Miwa form `aX₀X₇ + b(X₁X₆ − X₂X₅ + X₃X₄)` with `a, b ≠ 0`: **`levSymTwist_u0MiwaPoly`**.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm12LevSym

open Function Finset MvPolynomial
open O2MainConditional O2Thm5Statement O2SepIrr O2Thm12 O2Thm12Close

noncomputable section

variable {K : Type*} [Field K]

theorem u0MiwaPoly_monoSum (a b : K) :
    u0MiwaPoly a b = ∑ j : Fin 4, C (![a, b, -b, b] j) *
      ∏ k ∈ (![{0, 7}, {1, 6}, {2, 5}, {3, 4}] j : Finset (Fin 8)), X k := by
  simp [Fin.sum_univ_succ, u0MiwaPoly]; ring

/-- The homogenised Miwa form. -/
def miwaHom (a b : K) (n d : Fin 8 → K) : K :=
    a * (n 0 * d 1 * d 2 * d 3 * d 4 * d 5 * d 6 * n 7) +
    b * (d 0 * n 1 * d 2 * d 3 * d 4 * d 5 * n 6 * d 7) +
    (-b) * (d 0 * d 1 * n 2 * d 3 * d 4 * n 5 * d 6 * d 7) +
    b * (d 0 * d 1 * d 2 * n 3 * n 4 * d 5 * d 6 * d 7)

theorem eval_cubePull_u0MiwaPoly (a b : K) (μ : Fin 8 → K × K × K × K) (x : Fin 8 → K) :
    eval x (cubePull (u0MiwaPoly a b) μ) =
      miwaHom a b (fun k ↦ nn (μ k) (x k)) (fun k ↦ dd (μ k) (x k)) := by
  rw [u0MiwaPoly_monoSum, eval_cubePull_monoSum]
  simp [Fin.sum_univ_succ, Fin.prod_univ_eight, miwaHom]; ring

/-- The level symmetry equation, evaluated. -/
def MiwaSym (r e : K) (σ : Fin 4 → K × K × K × K) : Prop :=
  ∀ x : Fin 8 → K, eval x (u0MiwaPoly 1 r) =
    e * miwaHom 1 r (fun k ↦ nn (σ (levelMap k)) (x k)) (fun k ↦ dd (σ (levelMap k)) (x k))

theorem miwa_w1 {r e : K} {σ : Fin 4 → K × K × K × K} (H : MiwaSym r e σ) :
    (σ 1).2.2.1 = 0 := by
  by_contra hk
  obtain ⟨s, hs⟩ := exists_dd_eq_zero hk
  have h0 := H ![1, s, s, 0, 0, 0, 0, 1]
  simp [miwaHom, levelMap, hs, u0MiwaPoly] at h0

theorem miwa_w2 {r e : K} {σ : Fin 4 → K × K × K × K} (H : MiwaSym r e σ) :
    (σ 2).2.2.1 = 0 := by
  by_contra hk
  obtain ⟨s, hs⟩ := exists_dd_eq_zero hk
  have h0 := H ![1, 0, 0, 0, s, s, 0, 1]
  simp [miwaHom, levelMap, hs, u0MiwaPoly] at h0

theorem miwa_w0 {r e : K} {σ : Fin 4 → K × K × K × K} (H : MiwaSym r e σ) (hr : r ≠ 0) :
    (σ 0).2.2.1 = 0 := by
  have hw1 := miwa_w1 H
  have hw2 := miwa_w2 H
  by_contra hk
  obtain ⟨s, hs⟩ := exists_dd_eq_zero hk
  have h0 := H ![s, 0, 0, 0, 0, 0, 1, 0]
  have h1 := H ![s, 1, 0, 0, 0, 0, 1, 0]
  simp [miwaHom, levelMap, hs, u0MiwaPoly, -zero_eq_mul, -mul_eq_zero] at h0 h1
  simp only [dd, hw1, hw2, zero_mul, zero_add] at h0 h1
  exact hr (by linear_combination h1 - h0)

theorem miwa_w3 {r e : K} {σ : Fin 4 → K × K × K × K} (H : MiwaSym r e σ) (hr : r ≠ 0) :
    (σ 3).2.2.1 = 0 := by
  have hw1 := miwa_w1 H
  have hw2 := miwa_w2 H
  by_contra hk
  obtain ⟨s, hs⟩ := exists_dd_eq_zero hk
  have h0 := H ![0, 0, 0, 0, 0, 0, 1, s]
  have h1 := H ![0, 1, 0, 0, 0, 0, 1, s]
  simp [miwaHom, levelMap, hs, u0MiwaPoly, -zero_eq_mul, -mul_eq_zero] at h0 h1
  simp only [dd, hw1, hw2, zero_mul, zero_add] at h0 h1
  exact hr (by linear_combination h1 - h0)

/-- The normalised Miwa case: the translations vanish, the twist is a Miwa form. -/
theorem miwa_norm [CharZero K] {r : K} (hr : r ≠ 0) (lam t : Fin 4 → K) (hlam : ∀ k, lam k ≠ 0)
    (e : K) (he : e ≠ 0)
    (H : ∀ x, eval x (u0MiwaPoly 1 r) =
      e * eval (fun v ↦ lam (levelMap v) * x v + t (levelMap v)) (u0MiwaPoly 1 r)) :
    TwistOK (cubePull (u0MiwaPoly 1 r) (twistLift fun k ↦ (lam k, t k, 0, 1))) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have h0 := H ![0, 0, 0, 0, 0, 0, 0, 0]
  have hx0 := H ![1, 0, 0, 0, 0, 0, 0, 0]
  have hx1 := H ![0, 1, 0, 0, 0, 0, 0, 0]
  have hx6 := H ![0, 0, 0, 0, 0, 0, 1, 0]
  have hx7 := H ![0, 0, 0, 0, 0, 0, 0, 1]
  simp [u0MiwaPoly, levelMap, -zero_eq_mul, -mul_eq_zero] at h0 hx0 hx1 hx6 hx7
  have e0 : e * lam 0 * t 3 = 0 := by linear_combination h0 - hx0
  have e1 : e * r * lam 1 * t 2 = 0 := by linear_combination h0 - hx1
  have e6 : e * r * lam 2 * t 1 = 0 := by linear_combination h0 - hx6
  have e7 : e * t 0 * lam 3 = 0 := by linear_combination h0 - hx7
  have t3 : t 3 = 0 := (mul_eq_zero.mp e0).resolve_left (mul_ne_zero he (hlam 0))
  have t2 : t 2 = 0 :=
    (mul_eq_zero.mp e1).resolve_left (mul_ne_zero (mul_ne_zero he hr) (hlam 1))
  have t1 : t 1 = 0 :=
    (mul_eq_zero.mp e6).resolve_left (mul_ne_zero (mul_ne_zero he hr) (hlam 2))
  have t0 : t 0 = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp e7).resolve_right (hlam 3))).resolve_left he
  have hT : cubePull (u0MiwaPoly 1 r) (twistLift fun k ↦ (lam k, t k, 0, 1)) =
      u0MiwaPoly (lam 2 * (lam 1 * lam 0)) (r * (lam 0 * (lam 1 * lam 0))) := by
    refine MvPolynomial.funext fun x ↦ ?_
    rw [twistLift_aff, eval_cubePull_u0MiwaPoly]
    simp [miwaHom, u0MiwaPoly, twLam, twT, levelMap, nn, dd, t0, t1, t2]
    ring
  rw [hT]
  exact twistOK_u0MiwaPoly (mul_ne_zero (hlam 2) (mul_ne_zero (hlam 1) (hlam 0)))
    (mul_ne_zero hr (mul_ne_zero (hlam 0) (mul_ne_zero (hlam 1) (hlam 0))))

/-- **`LevSym` completeness and twists for the Miwa forms.** -/
theorem levSymTwist_u0MiwaPoly [CharZero K] {r : K} (hr : r ≠ 0) :
    LevSymTwist (u0MiwaPoly 1 r) := by
  intro σ hdet e he hsym
  have hA : PolyMA (u0MiwaPoly (1 : K) r) := (u0Family_miwa r hr).polyMA
  have H : MiwaSym r e σ := fun x ↦ by
    have := congrArg (MvPolynomial.eval x) hsym
    rw [map_mul, eval_C] at this
    rw [this, eval_cubePull_u0MiwaPoly]; rfl
  have hw0 := miwa_w0 H hr
  have hw1 := miwa_w1 H
  have hw2 := miwa_w2 H
  have hw3 := miwa_w3 H hr
  refine twistOK_of_affine hA hdet (fun k ↦ ?_) he hsym fun lam t hlam e' he' H' ↦
    miwa_norm hr lam t hlam e' he' H'
  fin_cases k
  exacts [hw0, hw1, hw2, hw3]

end

end IntegrableSystems.CubeType.O2Thm12LevSym
