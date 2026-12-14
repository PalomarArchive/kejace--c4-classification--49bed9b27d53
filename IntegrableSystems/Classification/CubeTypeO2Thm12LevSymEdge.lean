module

public import IntegrableSystems.Classification.CubeTypeO2Thm12LevSymAff

/-!
# Level symmetries of the edge quadrics (T12.10, T12.11, kinds `.hom (.edge r)`, `.excEdge`)

Jet tower `docs/conjectures/o2-jet-tower.md` §13.4, row edge quadric of the `LevSym` table.

For `A = E_{1,b,c} = (X₀ + bX₂ + c)(bX₇ + X₅ + c) − (X₁ + bX₄ + c)(X₃ + bX₆ + c)` (`b ≠ 0`, any
`c`; this covers `.hom (.edge r)` with `c = 0` and `.excEdge` with `b = −1`, `c = 1`):

* every level map is affine (poles: two in level `1` or `2` kill the pullback; one at level `0` or
  `3` makes it independent of `X₁`);
* the quadratic coefficients force a common scaling `λ`, and the linear ones give
  `t₀ + bt₁ = t₁ + bt₂ = (λ − 1)c`;
* the twist is `λ² E_{1, bλ, bt₀ + c}`, an edge quadric: **`levSymTwist_u0EdgeQuad`**.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm12LevSym

open Function Finset MvPolynomial
open O2MainConditional O2Thm5Statement O2SepIrr O2Thm12 O2Thm12Close

noncomputable section

variable {K : Type*} [Field K]

theorem u0EdgeQuad_monoSum (b c : K) :
    u0EdgeQuad 1 b c = ∑ j : Fin 18, C (![1 * b, 1 * 1, 1 * c, b * b, b * 1, b * c, c * b, c * 1,
      c * c, -(1 * 1), -(1 * b), -(1 * c), -(b * 1), -(b * b), -(b * c), -(c * 1), -(c * b),
      -(c * c)] j) * ∏ k ∈ (![{0, 7}, {0, 5}, {0}, {2, 7}, {2, 5}, {2}, {7}, {5}, ∅, {1, 3},
        {1, 6}, {1}, {3, 4}, {4, 6}, {4}, {3}, {6}, ∅] j : Finset (Fin 8)), X k := by
  simp [Fin.sum_univ_succ, u0EdgeQuad]; ring

/-- The homogenised edge quadric. -/
def edgeHom (b c : K) (n d : Fin 8 → K) : K :=
    (1 * b) * (n 0 * d 1 * d 2 * d 3 * d 4 * d 5 * d 6 * n 7) +
    (1 * 1) * (n 0 * d 1 * d 2 * d 3 * d 4 * n 5 * d 6 * d 7) +
    (1 * c) * (n 0 * d 1 * d 2 * d 3 * d 4 * d 5 * d 6 * d 7) +
    (b * b) * (d 0 * d 1 * n 2 * d 3 * d 4 * d 5 * d 6 * n 7) +
    (b * 1) * (d 0 * d 1 * n 2 * d 3 * d 4 * n 5 * d 6 * d 7) +
    (b * c) * (d 0 * d 1 * n 2 * d 3 * d 4 * d 5 * d 6 * d 7) +
    (c * b) * (d 0 * d 1 * d 2 * d 3 * d 4 * d 5 * d 6 * n 7) +
    (c * 1) * (d 0 * d 1 * d 2 * d 3 * d 4 * n 5 * d 6 * d 7) +
    (c * c) * (d 0 * d 1 * d 2 * d 3 * d 4 * d 5 * d 6 * d 7) +
    (-(1 * 1)) * (d 0 * n 1 * d 2 * n 3 * d 4 * d 5 * d 6 * d 7) +
    (-(1 * b)) * (d 0 * n 1 * d 2 * d 3 * d 4 * d 5 * n 6 * d 7) +
    (-(1 * c)) * (d 0 * n 1 * d 2 * d 3 * d 4 * d 5 * d 6 * d 7) +
    (-(b * 1)) * (d 0 * d 1 * d 2 * n 3 * n 4 * d 5 * d 6 * d 7) +
    (-(b * b)) * (d 0 * d 1 * d 2 * d 3 * n 4 * d 5 * n 6 * d 7) +
    (-(b * c)) * (d 0 * d 1 * d 2 * d 3 * n 4 * d 5 * d 6 * d 7) +
    (-(c * 1)) * (d 0 * d 1 * d 2 * n 3 * d 4 * d 5 * d 6 * d 7) +
    (-(c * b)) * (d 0 * d 1 * d 2 * d 3 * d 4 * d 5 * n 6 * d 7) +
    (-(c * c)) * (d 0 * d 1 * d 2 * d 3 * d 4 * d 5 * d 6 * d 7)

theorem eval_cubePull_u0EdgeQuad (b c : K) (μ : Fin 8 → K × K × K × K) (x : Fin 8 → K) :
    eval x (cubePull (u0EdgeQuad 1 b c) μ) =
      edgeHom b c (fun k ↦ nn (μ k) (x k)) (fun k ↦ dd (μ k) (x k)) := by
  rw [u0EdgeQuad_monoSum, eval_cubePull_monoSum]
  simp [Fin.sum_univ_succ, Fin.prod_univ_eight, edgeHom]; ring

/-- The level symmetry equation, evaluated. -/
def EdgeSym (b c e : K) (σ : Fin 4 → K × K × K × K) : Prop :=
  ∀ x : Fin 8 → K, eval x (u0EdgeQuad 1 b c) =
    e * edgeHom b c (fun k ↦ nn (σ (levelMap k)) (x k)) (fun k ↦ dd (σ (levelMap k)) (x k))

theorem edge_w1 {b c e : K} {σ : Fin 4 → K × K × K × K} (H : EdgeSym b c e σ) :
    (σ 1).2.2.1 = 0 := by
  by_contra hk
  obtain ⟨s, hs⟩ := exists_dd_eq_zero hk
  have h0 := H ![0, s, s, 0, 0, 1 - c, 0, 0]
  have h1 := H ![1, s, s, 0, 0, 1 - c, 0, 0]
  simp [edgeHom, levelMap, hs, u0EdgeQuad, -zero_eq_mul, -mul_eq_zero] at h0 h1
  exact one_ne_zero (by linear_combination h1 - h0 : (1 : K) = 0)

theorem edge_w2 {b c e : K} {σ : Fin 4 → K × K × K × K} (H : EdgeSym b c e σ) (hb : b ≠ 0) :
    (σ 2).2.2.1 = 0 := by
  by_contra hk
  obtain ⟨s, hs⟩ := exists_dd_eq_zero hk
  have h0 := H ![0, 0, 0, 0, s, s, 0, (1 - s - c) / b]
  have h1 := H ![1, 0, 0, 0, s, s, 0, (1 - s - c) / b]
  simp [edgeHom, levelMap, hs, u0EdgeQuad, -zero_eq_mul, -mul_eq_zero] at h0 h1
  have key : b * ((1 - s - c) / b) = 1 - s - c := by field_simp
  exact one_ne_zero (by linear_combination h1 - h0 - key : (1 : K) = 0)

theorem edge_w0 {b c e : K} {σ : Fin 4 → K × K × K × K} (H : EdgeSym b c e σ) (hb : b ≠ 0) :
    (σ 0).2.2.1 = 0 := by
  have hw1 := edge_w1 H
  have hw2 := edge_w2 H hb
  by_contra hk
  obtain ⟨s, hs⟩ := exists_dd_eq_zero hk
  have h0 := H ![s, 0, 0, 1 - c, 0, 0, 0, 0]
  have h1 := H ![s, 1, 0, 1 - c, 0, 0, 0, 0]
  simp [edgeHom, levelMap, hs, u0EdgeQuad, -zero_eq_mul, -mul_eq_zero] at h0 h1
  simp only [dd, hw1, hw2, zero_mul, zero_add] at h0 h1
  exact one_ne_zero (by linear_combination h0 - h1 : (1 : K) = 0)

theorem edge_w3 {b c e : K} {σ : Fin 4 → K × K × K × K} (H : EdgeSym b c e σ) (hb : b ≠ 0) :
    (σ 3).2.2.1 = 0 := by
  have hw1 := edge_w1 H
  have hw2 := edge_w2 H hb
  by_contra hk
  obtain ⟨s, hs⟩ := exists_dd_eq_zero hk
  have h0 := H ![0, 0, 0, 1 - c, 0, 0, 0, s]
  have h1 := H ![0, 1, 0, 1 - c, 0, 0, 0, s]
  simp [edgeHom, levelMap, hs, u0EdgeQuad, -zero_eq_mul, -mul_eq_zero] at h0 h1
  simp only [dd, hw1, hw2, zero_mul, zero_add] at h0 h1
  exact one_ne_zero (by linear_combination h0 - h1 : (1 : K) = 0)

/-- The normalised edge case: a common scaling, two linear relations, and the twist is an edge
quadric. -/
theorem edge_norm [CharZero K] {b c : K} (hb : b ≠ 0) (lam t : Fin 4 → K)
    (hlam : ∀ k, lam k ≠ 0) (e : K) (he : e ≠ 0)
    (H : ∀ x, eval x (u0EdgeQuad 1 b c) =
      e * eval (fun v ↦ lam (levelMap v) * x v + t (levelMap v)) (u0EdgeQuad 1 b c)) :
    TwistOK (cubePull (u0EdgeQuad 1 b c) (twistLift fun k ↦ (lam k, t k, 0, 1))) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have h0 := H ![0, 0, 0, 0, 0, 0, 0, 0]
  have hx0 := H ![1, 0, 0, 0, 0, 0, 0, 0]
  have hx1 := H ![0, 1, 0, 0, 0, 0, 0, 0]
  have hx3 := H ![0, 0, 0, 1, 0, 0, 0, 0]
  have hx5 := H ![0, 0, 0, 0, 0, 1, 0, 0]
  have hx6 := H ![0, 0, 0, 0, 0, 0, 1, 0]
  have hx7 := H ![0, 0, 0, 0, 0, 0, 0, 1]
  have hx05 := H ![1, 0, 0, 0, 0, 1, 0, 0]
  have hx13 := H ![0, 1, 0, 1, 0, 0, 0, 0]
  have hx16 := H ![0, 1, 0, 0, 0, 0, 1, 0]
  have hx07 := H ![1, 0, 0, 0, 0, 0, 0, 1]
  simp [u0EdgeQuad, levelMap, -zero_eq_mul, -mul_eq_zero] at h0 hx0 hx1 hx3 hx5 hx6 hx7
  simp [u0EdgeQuad, levelMap, -zero_eq_mul, -mul_eq_zero] at hx05 hx13 hx16 hx07
  have q13 : e * (lam 1 * lam 1) = 1 := by linear_combination hx13 - hx1 - hx3 + h0
  have q05 : e * (lam 0 * lam 2) = 1 := by linear_combination -(hx05 - hx0 - hx5 + h0)
  have q16 : b * (e * (lam 1 * lam 2) - 1) = 0 := by linear_combination hx16 - hx1 - hx6 + h0
  have q07 : b * (e * (lam 0 * lam 3) - 1) = 0 := by linear_combination -(hx07 - hx0 - hx7 + h0)
  have q16' : e * (lam 1 * lam 2) = 1 := by
    linear_combination (mul_eq_zero.mp q16).resolve_left hb
  have q07' : e * (lam 0 * lam 3) = 1 := by
    linear_combination (mul_eq_zero.mp q07).resolve_left hb
  have l1 : lam 1 = lam 0 := by
    have : e * lam 2 * (lam 1 - lam 0) = 0 := by linear_combination q16' - q05
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero he (hlam 2)))
  have l2 : lam 2 = lam 0 := by
    have : e * lam 1 * (lam 2 - lam 1) = 0 := by linear_combination q16' - q13
    rw [← l1]
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero he (hlam 1)))
  have l3 : lam 3 = lam 0 := by
    have : e * lam 0 * (lam 3 - lam 2) = 0 := by linear_combination q07' - q05
    rw [← l2]
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero he (hlam 0)))
  rw [l2] at q05
  rw [l2] at hx5
  rw [l1] at hx1
  have c1 : t 0 = lam 0 * c - c - b * t 1 := by
    linear_combination (-lam 0) * (hx5 - h0) - (t 0 + b * t 1 + c) * q05
  have c3 : t 1 = lam 0 * c - c - b * t 2 := by
    linear_combination (lam 0) * (hx1 - h0) - (t 1 + b * t 2 + c) * q05
  have hL := hlam 0
  have hT : cubePull (u0EdgeQuad 1 b c) (twistLift fun k ↦ (lam k, t k, 0, 1)) =
      C (lam 0 ^ 2) * u0EdgeQuad 1 (b * lam 0) (b * t 0 + c) := by
    refine MvPolynomial.funext fun x ↦ ?_
    rw [twistLift_aff, eval_cubePull_u0EdgeQuad]
    simp [edgeHom, u0EdgeQuad, twLam, twT, levelMap, nn, dd, l1, l2]
    rw [c1, c3]
    ring
  rw [hT]
  exact (twistOK_u0EdgeQuad one_ne_zero (mul_ne_zero hb hL) _).C_mul
    (polyMA_u0EdgeQuad _ _ _) (pow_ne_zero 2 hL)

/-- **`LevSym` completeness and twists for the edge quadrics.** -/
theorem levSymTwist_u0EdgeQuad [CharZero K] {b : K} (hb : b ≠ 0) (c : K) :
    LevSymTwist (u0EdgeQuad 1 b c) := by
  intro σ hdet e he hsym
  have hA : PolyMA (u0EdgeQuad (1 : K) b c) := polyMA_u0EdgeQuad 1 b c
  have H : EdgeSym b c e σ := fun x ↦ by
    have := congrArg (MvPolynomial.eval x) hsym
    rw [map_mul, eval_C] at this
    rw [this, eval_cubePull_u0EdgeQuad]; rfl
  have hw0 := edge_w0 H hb
  have hw1 := edge_w1 H
  have hw2 := edge_w2 H hb
  have hw3 := edge_w3 H hb
  refine twistOK_of_affine hA hdet (fun k ↦ ?_) he hsym fun lam t hlam e' he' H' ↦
    edge_norm hb lam t hlam e' he' H'
  fin_cases k
  exacts [hw0, hw1, hw2, hw3]

end

end IntegrableSystems.CubeType.O2Thm12LevSym
