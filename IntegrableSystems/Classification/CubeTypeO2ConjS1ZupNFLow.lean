module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Zup
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Pair
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Thm48

/-!
# S1.8: the lower normal form at `Z_up = {1, …, 6}` (O2F-83d) and `PolyMA` of `bRule`

* `polyMA_bRule`: `bRule l e κ` is multiaffine (degree at most one in every variable).
* `lowNF` (O2F-83d): `LowNF`, the lower 2-jet is `bRule (lamAt a) (0, ψ′(a₁), 0) κ` (`hess_eq_bRule`
  of O2F-70 with `e = ψ(a₁)`).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower

noncomputable section

variable {K : Type*} [Field K]

private theorem nmv_add {v : Fin 8} {p q : MvPolynomial (Fin 8) K} (hp : v ∉ p.vars)
    (hq : v ∉ q.vars) : v ∉ (p + q).vars := notMem_vars_add hp hq

private theorem nmv_sub {v : Fin 8} {p q : MvPolynomial (Fin 8) K} (hp : v ∉ p.vars)
    (hq : v ∉ q.vars) : v ∉ (p - q).vars := notMem_vars_sub hp hq

private theorem nmv_mul {v : Fin 8} {p q : MvPolynomial (Fin 8) K} (hp : v ∉ p.vars)
    (hq : v ∉ q.vars) : v ∉ (p * q).vars := fun h ↦ by
  rcases Finset.mem_union.1 (vars_mul p q h) with h | h
  exacts [hp h, hq h]

private theorem nmv_C {v : Fin 8} (c : K) : v ∉ (C c : MvPolynomial (Fin 8) K).vars := by simp

private theorem nmv_neg {v : Fin 8} {p : MvPolynomial (Fin 8) K} (hp : v ∉ p.vars) :
    v ∉ (-p).vars := by rwa [vars_neg]

private theorem nmv_X {v w : Fin 8} (h : v ≠ w) : v ∉ (X w : MvPolynomial (Fin 8) K).vars := by
  rw [vars_X]; simpa using h

private theorem aff_add' {k : Fin 8} {p q : MvPolynomial (Fin 8) K} (hp : Aff k p) (hq : Aff k q) :
    Aff k (p + q) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hp
  obtain ⟨c, d, hc, hd, rfl⟩ := hq
  exact ⟨a + c, b + d, notMem_vars_add ha hc, notMem_vars_add hb hd, by ring⟩

private theorem aff_C_mul' {k : Fin 8} (c : K) {p : MvPolynomial (Fin 8) K} (hp : Aff k p) :
    Aff k (C c * p) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hp
  exact ⟨C c * a, C c * b, nmv_mul (nmv_C c) ha, nmv_mul (nmv_C c) hb, by ring⟩

private theorem aff_mul_free {k : Fin 8} {p q : MvPolynomial (Fin 8) K} (hp : Aff k p)
    (hq : k ∉ q.vars) : Aff k (p * q) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hp
  exact ⟨a * q, b * q, nmv_mul ha hq, nmv_mul hb hq, by ring⟩

private theorem aff_free_mul {k : Fin 8} {p q : MvPolynomial (Fin 8) K} (hp : k ∉ p.vars)
    (hq : Aff k q) : Aff k (p * q) := by
  rw [mul_comm]; exact aff_mul_free hq hp

private theorem aff_X' (k w : Fin 8) : Aff k (X w : MvPolynomial (Fin 8) K) := by
  by_cases h : k = w
  · subst h; exact ⟨1, 0, by simp, by simp, by simp⟩
  · exact aff_of_notMem (nmv_X h)

local macro "nmv" : tactic => `(tactic| ((repeat' (first
  | with_reducible apply nmv_add
  | with_reducible apply nmv_sub
  | with_reducible apply nmv_mul
  | with_reducible apply nmv_neg
  | with_reducible apply nmv_C
  | with_reducible exact nmv_X (by decide))); done))

local syntax "aff_tac" : tactic
local macro_rules
  | `(tactic| aff_tac) => `(tactic| first
    | (with_reducible apply aff_of_notMem; nmv)
    | (with_reducible apply aff_add' <;> aff_tac)
    | (with_reducible apply aff_sub <;> aff_tac)
    | (with_reducible apply aff_C_mul' <;> aff_tac)
    | (with_reducible refine aff_free_mul ?_ ?_ <;> (first | nmv | aff_tac))
    | (with_reducible refine aff_mul_free ?_ ?_ <;> (first | nmv | aff_tac))
    | with_reducible exact aff_X' _ _)

private theorem aff_bRule_0 (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) :
    Aff (0 : Fin 8) (bRule l e κ) := by
  simp only [bRule]
  aff_tac

private theorem aff_bRule_1 (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) :
    Aff (1 : Fin 8) (bRule l e κ) := by
  simp only [bRule]
  aff_tac

private theorem aff_bRule_2 (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) :
    Aff (2 : Fin 8) (bRule l e κ) := by
  simp only [bRule]
  aff_tac

private theorem aff_bRule_4 (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) :
    Aff (4 : Fin 8) (bRule l e κ) := by
  simp only [bRule]
  aff_tac

private theorem aff_bRule_5 (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) :
    Aff (5 : Fin 8) (bRule l e κ) := by
  simp only [bRule]
  aff_tac

private theorem aff_bRule_7 (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) :
    Aff (7 : Fin 8) (bRule l e κ) := by
  simp only [bRule]
  aff_tac

/-- `bRule` is multiaffine as a polynomial. -/
theorem polyMA_bRule (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) :
    PolyMA (bRule l e κ) := by
  intro v
  refine Aff.degreeOf_le ?_
  have hv : v = 3 ∨ v = 6 ∨ (v ≠ 3 ∧ v ≠ 6) := by tauto
  rcases hv with rfl | rfl | ⟨h3, h6⟩
  · refine ⟨-C (l 0 + l 1) * (X 7 - C (e 0) * X 0 - C (e 2) * X 6)
      - C (e 1) * (C (l 0) * X 1 + C (l 1) * X 2 + C (l 2) * (X 4 - X 6) + C (l 3) * (X 5 - X 6))
      + C (e 1 * (l 0 + l 1)) * (X 1 + X 2) - C (κ 0 0 + κ 1 0) * (X 4 - X 6)
      - C (κ 0 1 + κ 1 1) * (X 5 - X 6),
      (X 7 - C (e 0) * X 0 - C (e 2) * X 6) *
        (C (l 0) * X 1 + C (l 1) * X 2 + C (l 2) * (X 4 - X 6) + C (l 3) * (X 5 - X 6))
      - C (e 1 * (l 0 + l 1)) * X 1 * X 2 - C (e 2 * (l 2 + l 3)) * (X 4 - X 6) * (X 5 - X 6)
      + C (κ 0 0) * X 1 * (X 4 - X 6) + C (κ 0 1) * X 1 * (X 5 - X 6)
      + C (κ 1 0) * X 2 * (X 4 - X 6) + C (κ 1 1) * X 2 * (X 5 - X 6), ?_, ?_, ?_⟩
    · nmv
    · nmv
    · simp only [bRule, map_add, map_sub, C_mul, C_add, map_neg]
      ring
  · refine ⟨-C (l 2 + l 3) * (X 7 - C (e 0) * X 0 - C (e 1) * X 3)
      - C (e 2) * (C (l 0) * (X 1 - X 3) + C (l 1) * (X 2 - X 3) + C (l 2) * X 4 + C (l 3) * X 5)
      + C (e 2 * (l 2 + l 3)) * (X 4 + X 5) - C (κ 0 0 + κ 0 1) * (X 1 - X 3)
      - C (κ 1 0 + κ 1 1) * (X 2 - X 3),
      (X 7 - C (e 0) * X 0 - C (e 1) * X 3) *
        (C (l 0) * (X 1 - X 3) + C (l 1) * (X 2 - X 3) + C (l 2) * X 4 + C (l 3) * X 5)
      - C (e 1 * (l 0 + l 1)) * (X 1 - X 3) * (X 2 - X 3) - C (e 2 * (l 2 + l 3)) * X 4 * X 5
      + C (κ 0 0) * (X 1 - X 3) * X 4 + C (κ 0 1) * (X 1 - X 3) * X 5
      + C (κ 1 0) * (X 2 - X 3) * X 4 + C (κ 1 1) * (X 2 - X 3) * X 5, ?_, ?_, ?_⟩
    · nmv
    · nmv
    · simp only [bRule, map_add, map_sub, C_mul, map_neg]
      ring
  · have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 4 ∨ v = 5 ∨ v = 7 := by
      revert v; decide
    rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [aff_bRule_0 l e κ, aff_bRule_1 l e κ, aff_bRule_2 l e κ, aff_bRule_4 l e κ,
      aff_bRule_5 l e κ, aff_bRule_7 l e κ]

variable {R : MvPolynomial (Fin 8) K}

private theorem eval_isPsi {E : ExitData R} {m : Fin 4 → K} {c : K} (hD : E.eD = C c * (C (m 0) + C (m 1) * X 1))
    (hN : E.eN = C c * (C (m 2) + C (m 3) * X 1)) (a : Fin 3 → K) :
    eval a E.eD = c * (m 0 + m 1 * a 1) ∧ eval a E.eN = c * (m 2 + m 3 * a 1) := by
  rw [hD, hN]; simp

private theorem aux_grad (c m0 m1 m2 m3 x : K) (hc : c ≠ 0) (hd : m0 + m1 * x ≠ 0) :
    -(c * m3 + (-(m2 + m3 * x) / (m0 + m1 * x)) * (c * m1)) / (c * (m0 + m1 * x)) =
      (m1 * m2 - m0 * m3) / (m0 + m1 * x) ^ 2 := by
  rw [div_eq_div_iff (mul_ne_zero hc hd) (pow_ne_zero 2 hd)]
  have e : (-(m2 + m3 * x) / (m0 + m1 * x)) * (m0 + m1 * x) = -(m2 + m3 * x) :=
    div_mul_cancel₀ _ hd
  linear_combination (-(c * m1) * (m0 + m1 * x)) * e

variable [CharZero K] in
/-- At a point `a` with `ψ(a₁)` finite, the exit is `ψ(a₁)` and its gradient is `(0, ψ′(a₁), 0)`. -/
theorem exitAt_isPsi {E : ExitData R} {m : Fin 4 → K} (hS : E.IsPsi m) (a : Fin 3 → K)
    (ha : m 0 + m 1 * a 1 ≠ 0) :
    E.exitAt a = psiV m (a 1) ∧ E.exitGrad a = ![0, dpsi m (a 1), 0] := by
  obtain ⟨-, c, hc, hD, hN⟩ := hS
  obtain ⟨h1, h2⟩ := eval_isPsi hD hN a
  have hne : c * (m 0 + m 1 * a 1) ≠ 0 := mul_ne_zero hc ha
  have e1 : E.exitAt a = psiV m (a 1) := by
    rw [ExitData.exitAt, h1, h2, psiV]
    field_simp
  refine ⟨e1, ?_⟩
  have hd : ∀ i : Fin 3, eval a (pderiv i E.eD) = c * m 1 * (if i = 1 then 1 else 0) ∧
      eval a (pderiv i E.eN) = c * m 3 * (if i = 1 then 1 else 0) := fun i ↦ by
    rw [hD, hN]
    by_cases hi : i = 1
    · subst hi; simp [pderiv_C_mul]
    · simp [hi, pderiv_C_mul, pderiv_X, Pi.single_apply, Ne.symm hi]
  funext i
  simp only [ExitData.exitGrad, e1, (hd i).1, (hd i).2, h1]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  have hd0 : m 0 + m 1 * a 1 ≠ 0 := ha
  have hd1 : a 1 * m 1 + m 0 ≠ 0 := by rwa [add_comm, mul_comm]
  rcases hi with rfl | rfl | rfl
  · simp
  · rw [show (![0, dpsi m (a 1), 0] : Fin 3 → K) 1 = dpsi m (a 1) from rfl]
    simp only [dpsi, psiV, ite_true, mul_one]
    exact aux_grad c (m 0) (m 1) (m 2) (m 3) (a 1) hc hd0
  · simp

variable [CharZero K] in
/-- **O2F-83d. The lower 2-jet at `Z_up = {1, …, 6}`**: `bRule (lamAt a) (0, ψ′(a₁), 0) κ`
(`hess_eq_bRule` of O2F-70 with `e = ψ(a₁)`). -/
theorem lowNF : LowNF (K := K) := by
  intro R E m hS a ha
  obtain ⟨-, c, hc, hD, hN⟩ := hS.psi
  obtain ⟨h1, -⟩ := eval_isPsi hD hN a
  have hne : eval a E.eD ≠ 0 := by rw [h1]; exact mul_ne_zero hc ha
  obtain ⟨e1, e2⟩ := exitAt_isPsi hS.psi a ha
  obtain ⟨κ, hκ⟩ := (hess_eq_bRule hS.ma hS.ord.1 E a hne).2
  refine ⟨κ, ?_⟩
  have h2 : jet R a (psiV m (a 1)) 2 =
      homogeneousComponent 2 (trAt (loPt (a 0) (a 1) (a 2) (E.exitAt a)) R) := by
    rw [e1]; rfl
  rw [h2, hκ, e2]
  rfl

end

end IntegrableSystems.CubeType.O2ConjS1
