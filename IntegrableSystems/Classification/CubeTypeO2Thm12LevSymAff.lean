module

public import IntegrableSystems.Classification.CubeTypeO2Thm12LevSymBase

/-!
# Level symmetries of the affine rank-one rules (T12.10, T12.11, kinds `.hom (.affine …)`, `.ess`)

Jet tower `docs/conjectures/o2-jet-tower.md` §13.4, row `L_{p,q,r}` of the `LevSym` table.

For `A = A_{1,p,q,r,c} = c + X₀ + pX₁ + … + pqrX₇` (`pqr ≠ 0`, any `c`):

* a level map with a pole raises the degree: every `σ_k` is affine (`pole` steps: two poles in
  one of the levels `1`, `2` kill the pullback; one pole at level `0` or `3` makes it independent
  of `X₁`);
* the linear coefficients force a common scaling `λ`;
* the twist `A^σ` is `A_{1,λp,λq,λr,c'}`, an affine rank-one rule, so it is in `IrrClass` and
  pole-rich: **`levSymTwist_u0AffPoly`**.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm12LevSym

open Function Finset MvPolynomial
open O2MainConditional O2Thm5Statement O2SepIrr O2Thm12 O2Thm12Close

noncomputable section

variable {K : Type*} [Field K]

theorem u0AffPoly_monoSum (p q r c : K) :
    u0AffPoly 1 p q r c = ∑ j : Fin 9, C (![c, 1, p, q, r, p * q, p * r, q * r, p * q * r] j) *
      ∏ k ∈ (![∅, {0}, {1}, {2}, {3}, {4}, {5}, {6}, {7}] j : Finset (Fin 8)), X k := by
  simp [Fin.sum_univ_succ, u0AffPoly]; ring

/-- The homogenised affine rule. -/
def affHom (p q r c : K) (n d : Fin 8 → K) : K :=
    c * (d 0 * d 1 * d 2 * d 3 * d 4 * d 5 * d 6 * d 7) +
    1 * (n 0 * d 1 * d 2 * d 3 * d 4 * d 5 * d 6 * d 7) +
    p * (d 0 * n 1 * d 2 * d 3 * d 4 * d 5 * d 6 * d 7) +
    q * (d 0 * d 1 * n 2 * d 3 * d 4 * d 5 * d 6 * d 7) +
    r * (d 0 * d 1 * d 2 * n 3 * d 4 * d 5 * d 6 * d 7) +
    (p * q) * (d 0 * d 1 * d 2 * d 3 * n 4 * d 5 * d 6 * d 7) +
    (p * r) * (d 0 * d 1 * d 2 * d 3 * d 4 * n 5 * d 6 * d 7) +
    (q * r) * (d 0 * d 1 * d 2 * d 3 * d 4 * d 5 * n 6 * d 7) +
    (p * q * r) * (d 0 * d 1 * d 2 * d 3 * d 4 * d 5 * d 6 * n 7)

theorem eval_cubePull_u0AffPoly (p q r c : K) (μ : Fin 8 → K × K × K × K) (x : Fin 8 → K) :
    eval x (cubePull (u0AffPoly 1 p q r c) μ) =
      affHom p q r c (fun k ↦ nn (μ k) (x k)) (fun k ↦ dd (μ k) (x k)) := by
  rw [u0AffPoly_monoSum, eval_cubePull_monoSum]
  simp [Fin.sum_univ_succ, Fin.prod_univ_eight, affHom]; ring

/-- The level symmetry equation, evaluated. -/
def AffSym (p q r c e : K) (σ : Fin 4 → K × K × K × K) : Prop :=
  ∀ x : Fin 8 → K, eval x (u0AffPoly 1 p q r c) =
    e * affHom p q r c (fun k ↦ nn (σ (levelMap k)) (x k)) (fun k ↦ dd (σ (levelMap k)) (x k))

theorem exists_dd_eq_zero {g : K × K × K × K} (hg : g.2.2.1 ≠ 0) : ∃ s, dd g s = 0 :=
  ⟨-g.2.2.2 / g.2.2.1, by simp only [dd]; field_simp; ring⟩

theorem aff_w1 {p q r c e : K} {σ : Fin 4 → K × K × K × K} (H : AffSym p q r c e σ) :
    (σ 1).2.2.1 = 0 := by
  by_contra hk
  obtain ⟨s, hs⟩ := exists_dd_eq_zero hk
  have h0 := H ![0, s, s, 0, 0, 0, 0, 0]
  have h1 := H ![1, s, s, 0, 0, 0, 0, 0]
  simp [affHom, levelMap, hs, u0AffPoly] at h0 h1
  exact one_ne_zero (by linear_combination h1 - h0 : (1 : K) = 0)

theorem aff_w2 {p q r c e : K} {σ : Fin 4 → K × K × K × K} (H : AffSym p q r c e σ) :
    (σ 2).2.2.1 = 0 := by
  by_contra hk
  obtain ⟨s, hs⟩ := exists_dd_eq_zero hk
  have h0 := H ![0, 0, 0, 0, s, s, 0, 0]
  have h1 := H ![1, 0, 0, 0, s, s, 0, 0]
  simp [affHom, levelMap, hs, u0AffPoly] at h0 h1
  exact one_ne_zero (by linear_combination h1 - h0 : (1 : K) = 0)

theorem aff_w0 {p q r c e : K} {σ : Fin 4 → K × K × K × K} (H : AffSym p q r c e σ)
    (hp : p ≠ 0) : (σ 0).2.2.1 = 0 := by
  have hw1 := aff_w1 H
  have hw2 := aff_w2 H
  by_contra hk
  obtain ⟨s, hs⟩ := exists_dd_eq_zero hk
  have h0 := H ![s, 0, 0, 0, 0, 0, 0, 0]
  have h1 := H ![s, 1, 0, 0, 0, 0, 0, 0]
  simp [affHom, levelMap, hs, u0AffPoly] at h0 h1
  simp only [dd, hw1, hw2, zero_mul, zero_add] at h0 h1
  exact hp (by linear_combination h1 - h0)

theorem aff_w3 {p q r c e : K} {σ : Fin 4 → K × K × K × K} (H : AffSym p q r c e σ)
    (hp : p ≠ 0) : (σ 3).2.2.1 = 0 := by
  have hw1 := aff_w1 H
  have hw2 := aff_w2 H
  by_contra hk
  obtain ⟨s, hs⟩ := exists_dd_eq_zero hk
  have h0 := H ![0, 0, 0, 0, 0, 0, 0, s]
  have h1 := H ![0, 1, 0, 0, 0, 0, 0, s]
  simp [affHom, levelMap, hs, u0AffPoly] at h0 h1
  simp only [dd, hw1, hw2, zero_mul, zero_add] at h0 h1
  exact hp (by linear_combination h1 - h0)

/-- The normalised affine case: common scaling, and the twist is affine rank one. -/
theorem aff_norm [Infinite K] {p q r c : K} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (lam t : Fin 4 → K) (_hlam : ∀ k, lam k ≠ 0) (e : K) (he : e ≠ 0)
    (H : ∀ x, eval x (u0AffPoly 1 p q r c) =
      e * eval (fun v ↦ lam (levelMap v) * x v + t (levelMap v)) (u0AffPoly 1 p q r c)) :
    TwistOK (cubePull (u0AffPoly 1 p q r c) (twistLift fun k ↦ (lam k, t k, 0, 1))) := by
  have h0 := H ![0, 0, 0, 0, 0, 0, 0, 0]
  have hx0 := H ![1, 0, 0, 0, 0, 0, 0, 0]
  have hx1 := H ![0, 1, 0, 0, 0, 0, 0, 0]
  have hx4 := H ![0, 0, 0, 0, 1, 0, 0, 0]
  have hx7 := H ![0, 0, 0, 0, 0, 0, 0, 1]
  simp [u0AffPoly, levelMap] at h0 hx0 hx1 hx4 hx7
  have e0 : e * lam 0 = 1 := by linear_combination h0 - hx0
  have e1 : p * (e * lam 1 - 1) = 0 := by linear_combination h0 - hx1
  have e2 : p * q * (e * lam 2 - 1) = 0 := by linear_combination h0 - hx4
  have e3 : p * q * r * (e * lam 3 - 1) = 0 := by linear_combination h0 - hx7
  have l1 : lam 1 = lam 0 := mul_left_cancel₀ he (by
    linear_combination (mul_eq_zero.mp e1).resolve_left hp - e0)
  have l2 : lam 2 = lam 0 := mul_left_cancel₀ he (by
    linear_combination (mul_eq_zero.mp e2).resolve_left (mul_ne_zero hp hq) - e0)
  have l3 : lam 3 = lam 0 := mul_left_cancel₀ he (by
    linear_combination (mul_eq_zero.mp e3).resolve_left (mul_ne_zero (mul_ne_zero hp hq) hr) - e0)
  have hl0 : lam 0 ≠ 0 := fun h ↦ by rw [h, mul_zero] at e0; exact zero_ne_one e0
  have hA := polyMA_u0AffPoly (K := K) 1 p q r c
  have hT : cubePull (u0AffPoly 1 p q r c) (twistLift fun k ↦ (lam k, t k, 0, 1)) =
      u0AffPoly 1 (lam 0 * p) (lam 0 * q) (lam 0 * r)
        (eval (fun v ↦ twT lam t (levelMap v)) (u0AffPoly 1 p q r c)) := by
    refine MvPolynomial.funext fun x ↦ ?_
    rw [twistLift_aff, eval_cubePull_aff hA]
    simp [u0AffPoly, twLam, twT, levelMap, l1, l2]
    ring
  rw [hT]
  exact twistOK_u0AffPoly (mul_ne_zero hl0 hp) (mul_ne_zero hl0 hq) (mul_ne_zero hl0 hr) _

/-- **`LevSym` completeness and twists for the affine rank-one rules.** -/
theorem levSymTwist_u0AffPoly [Infinite K] {p q r : K} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (c : K) : LevSymTwist (u0AffPoly 1 p q r c) := by
  intro σ hdet e he hsym
  have hA := polyMA_u0AffPoly (K := K) 1 p q r c
  have H : AffSym p q r c e σ := fun x ↦ by
    have := congrArg (MvPolynomial.eval x) hsym
    rw [map_mul, eval_C] at this
    rw [this, eval_cubePull_u0AffPoly]; rfl
  have hw0 := aff_w0 H hp
  have hw1 := aff_w1 H
  have hw2 := aff_w2 H
  have hw3 := aff_w3 H hp
  refine twistOK_of_affine hA hdet (fun k ↦ ?_) he hsym fun lam t hlam e' he' H' ↦
    aff_norm hp hq hr lam t hlam e' he' H'
  fin_cases k
  exacts [hw0, hw1, hw2, hw3]

end

end IntegrableSystems.CubeType.O2Thm12LevSym
