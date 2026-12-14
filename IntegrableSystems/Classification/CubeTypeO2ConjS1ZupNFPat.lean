module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18Rule
public import IntegrableSystems.Classification.CubeTypeO2ConjS1ZupNFLam

/-!
# S1.8: the zero patterns of `λ_a` and `μ_{a′}` at the generic point (O2F-83j)

Ticket `docs/formalization/o2-conjS-S18-tickets.md` §2 (83j). Jet tower
`docs/conjectures/o2-jet-tower.md` Remark 65.2, Proposition 65.8.

By Lemma 65.1 (2) (`lemma65_1b`, O2F-83c) `λ_v = N(a₀, a₂)·w_v`. At the upper point
`a′ = (a₁, a₂, ψ(a₁))` one has `N(a′₀, a′₂) = 0`, so `μ_v(a) = eD(a′)·γ(a₁)·w_v(a′)` and
`λ_v(a) = eD(a)·N(a₀, a₂)·w_v(a)`. The patterns therefore compare `w_v(a)` and `w_v(a′)`, which are
simultaneously zero or nonzero at the generic point:
* Möbius, `v ≤ 3`: `w_v(a₂)` and `w_v(ψ(a₁))` (finitely many bad values of `ψ(a₁)`);
* Möbius, `v ≥ 4`: `w_v(a₁)` and `w_v(a₂)`;
* constant, `v ≥ 4`: `w_v(a₀, a₁)` and `w_v(a₁, a₂)`.

* **`patGenericConst`**, **`patGenericMob`**, **`patGenericMob2`**: `PatGenericConst`,
  `PatGenericMob`, `PatGenericMob2` (`CubeTypeO2ConjS1S18Rule`), characteristic zero.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal

noncomputable section

variable {K : Type*} [Field K]

local notation "R3" => MvPolynomial (Fin 3) K

/-! ## Values of polynomials -/

theorem exists_eval_ne_zero [Infinite K] {q : R3} (h : q ≠ 0) : ∃ x : Fin 3 → K, eval x q ≠ 0 := by
  by_contra hc
  push Not at hc
  exact h (MvPolynomial.funext fun x ↦ by simp [hc x])

theorem eval_congr_vars {q : R3} {x y : Fin 3 → K} (h : ∀ i ∈ q.vars, x i = y i) :
    eval x q = eval y q :=
  eval₂Hom_congr' rfl (fun i hi _ ↦ h i hi) rfl

theorem eval_aeval_subst (a : Fin 3 → K) (σ : Fin 3 → R3) (q : R3) :
    eval a (aeval σ q) = eval (fun i ↦ eval a (σ i)) q := by
  have := aeval_bind₁ (R := K) a σ q
  simpa [coe_aeval_eq_eval] using this

/-- Pull back a nonzero polynomial along a substitution that hits every value on its variables. -/
theorem aeval_subst_ne_zero [Infinite K] {q : R3} (hq : q ≠ 0) (S : Finset (Fin 3)) (hv : q.vars ⊆ S)
    (σ : Fin 3 → R3) (hs : ∀ x : Fin 3 → K, ∃ a : Fin 3 → K, ∀ i ∈ S, eval a (σ i) = x i) :
    aeval σ q ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_eval_ne_zero hq
  obtain ⟨a, ha⟩ := hs x
  intro h
  have := eval_aeval_subst a σ q
  rw [h, map_zero] at this
  apply hx
  rw [← eval_congr_vars (x := fun i ↦ eval a (σ i)) (y := x) (fun i hi ↦ ha i (hv hi))]
  exact this.symm

/-! ## Generic non-vanishing of `w(a)` and `w(a′)` -/

theorem eval_aeval_polyX (x : K) (q : R3) :
    Polynomial.eval x (aeval (fun _ : Fin 3 ↦ (Polynomial.X : Polynomial K)) q) =
      eval (fun _ ↦ x) q := by
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add p r hp hr => simp only [map_add, Polynomial.eval_add, hp, hr]
  | mul_X p i hp => simp [hp]

variable [Infinite K]

/-- `q` free of `a₀, a₂`: `q(a)` and `q(a′) = q(a₂)` are nonzero at the generic point. -/
theorem generic_M2 (m : Fin 4 → K) {q : R3} (hq : q ≠ 0) (hv : q.vars ⊆ {1}) :
    Generic3 (fun a : Fin 3 → K ↦ eval a q ≠ 0 ∧ eval (upPt3 m a) q ≠ 0) := by
  have hs : ∀ x : Fin 3 → K, ∃ a : Fin 3 → K, ∀ i ∈ ({1} : Finset (Fin 3)),
      eval a (![X 0, X 2, X 2] i : R3) = x i := fun x ↦
    ⟨![0, 0, x 1], fun i hi ↦ by
      rw [Finset.mem_singleton] at hi; subst hi; simp⟩
  have hq' := aeval_subst_ne_zero hq {1} hv ![X 0, X 2, X 2] hs
  refine ⟨q * aeval ![X 0, X 2, X 2] q, mul_ne_zero hq hq', fun a ha ↦ ?_⟩
  rw [map_mul] at ha
  refine ⟨left_ne_zero_of_mul ha, ?_⟩
  have h2 := right_ne_zero_of_mul ha
  rw [eval_aeval_subst] at h2
  rwa [eval_congr_vars (y := fun i ↦ eval a (![X 0, X 2, X 2] i : R3)) (x := upPt3 m a)]
  intro i hi
  have := hv hi
  rw [Finset.mem_singleton] at this
  subst this
  simp [upPt3]

/-- `q` free of `a₂`: `q(a)` and `q(a′) = q(a₁, a₂)` are nonzero at the generic point. -/
theorem generic_C2 (m : Fin 4 → K) {q : R3} (hq : q ≠ 0) (hv : q.vars ⊆ {0, 1}) :
    Generic3 (fun a : Fin 3 → K ↦ eval a q ≠ 0 ∧ eval (upPt3 m a) q ≠ 0) := by
  have hs : ∀ x : Fin 3 → K, ∃ a : Fin 3 → K, ∀ i ∈ ({0, 1} : Finset (Fin 3)),
      eval a (![X 1, X 2, X 2] i : R3) = x i := fun x ↦
    ⟨![0, x 0, x 1], fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp⟩
  have hq' := aeval_subst_ne_zero hq {0, 1} hv ![X 1, X 2, X 2] hs
  refine ⟨q * aeval ![X 1, X 2, X 2] q, mul_ne_zero hq hq', fun a ha ↦ ?_⟩
  rw [map_mul] at ha
  refine ⟨left_ne_zero_of_mul ha, ?_⟩
  have h2 := right_ne_zero_of_mul ha
  rw [eval_aeval_subst] at h2
  rwa [eval_congr_vars (y := fun i ↦ eval a (![X 1, X 2, X 2] i : R3)) (x := upPt3 m a)]
  intro i hi
  have := hv hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with rfl | rfl <;> simp [upPt3]

/-- Möbius `ψ`, `q` free of `a₀, a₁`: `q(a) = q(a₂)` and `q(a′) = q(ψ(a₁))` are nonzero at the
generic point. -/
theorem generic_M1 {m : Fin 4 → K} (hmob : mobDet m ≠ 0) (hm : m 0 ≠ 0 ∨ m 1 ≠ 0) {q : R3}
    (hq : q ≠ 0) (hv : q.vars ⊆ {2}) :
    Generic3 (fun a : Fin 3 → K ↦ eval a q ≠ 0 ∧ eval (upPt3 m a) q ≠ 0) := by
  classical
  set Q : Polynomial K := aeval (fun _ : Fin 3 ↦ (Polynomial.X : Polynomial K)) q with hQ
  have hQe : ∀ x : K, Q.eval x = eval (fun _ ↦ x) q := fun x ↦ eval_aeval_polyX x q
  have hQa : ∀ a : Fin 3 → K, eval a q = Q.eval (a 2) := fun a ↦ by
    rw [hQe]
    exact eval_congr_vars fun i hi ↦ by
      have := hv hi; rw [Finset.mem_singleton] at this; subst this; rfl
  have hQ0 : Q ≠ 0 := by
    obtain ⟨x, hx⟩ := exists_eval_ne_zero hq
    intro h
    apply hx
    rw [hQa, h]; simp
  have hm13 : m 3 ≠ 0 ∨ m 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hmob (by simp [mobDet, h.1, h.2])
  set g : R3 := q * ((C (m 0) + C (m 1) * X 1) *
    ∏ r ∈ Q.roots.toFinset, (C (m 2 + r * m 0) + C (m 3 + r * m 1) * X 1)) with hg
  have hfac : ∀ r : K, (C (m 2 + r * m 0) + C (m 3 + r * m 1) * X 1 : R3) ≠ 0 := fun r ↦
    lin_ne_zero_of (by
      by_contra h
      push Not at h
      apply hmob
      unfold mobDet
      have e3 : m 3 = -(r * m 1) := by linear_combination h.2
      have e2 : m 2 = -(r * m 0) := by linear_combination h.1
      rw [e3, e2]; ring) 1
  refine ⟨g, mul_ne_zero hq (mul_ne_zero (lin_ne_zero_of hm 1)
    (Finset.prod_ne_zero_iff.2 fun r _ ↦ hfac r)), fun a ha ↦ ?_⟩
  simp only [hg, map_mul, map_prod, ne_eq, mul_eq_zero, not_or, Finset.prod_eq_zero_iff,
    not_exists] at ha
  obtain ⟨ha1, ha2, ha3⟩ := ha
  have hd : m 0 + m 1 * a 1 ≠ 0 := by simpa using ha2
  refine ⟨ha1, ?_⟩
  have : eval (upPt3 m a) q = Q.eval (psiV m (a 1)) := by
    rw [hQa]; rfl
  rw [this]
  intro h0
  have hmem : psiV m (a 1) ∈ Q.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ0]; exact h0
  refine ha3 _ ⟨hmem, ?_⟩
  have e : psiV m (a 1) * (m 0 + m 1 * a 1) = -(m 2 + m 3 * a 1) := by
    simp only [psiV]; exact div_mul_cancel₀ _ hd
  simp only [map_add, map_mul, eval_C, eval_X]
  linear_combination e


/-! ## Patterns from values -/

theorem geneq (m : Fin 4 → K) {q : R3}
    (h : q ≠ 0 → Generic3 (fun a : Fin 3 → K ↦ eval a q ≠ 0 ∧ eval (upPt3 m a) q ≠ 0)) :
    Generic3 (fun a : Fin 3 → K ↦ (eval a q = 0 ↔ eval (upPt3 m a) q = 0)) := by
  by_cases hq : q = 0
  · exact ⟨1, one_ne_zero, fun a _ ↦ by simp [hq]⟩
  · exact generic3_imp (fun a ha ↦ ⟨fun h1 ↦ absurd h1 ha.1, fun h2 ↦ absurd h2 ha.2⟩) (h hq)

/-- The level blocks: `w₄, w₅, w₄ + w₅` have the same zero pattern at `a` and `a′`, and neither
block vanishes. -/
theorem level_gen (m : Fin 4 → K) {w4 w5 : R3}
    (h4 : w4 ≠ 0 → Generic3 (fun a : Fin 3 → K ↦ eval a w4 ≠ 0 ∧ eval (upPt3 m a) w4 ≠ 0))
    (h5 : w5 ≠ 0 → Generic3 (fun a : Fin 3 → K ↦ eval a w5 ≠ 0 ∧ eval (upPt3 m a) w5 ≠ 0))
    (h45 : w4 + w5 ≠ 0 →
      Generic3 (fun a : Fin 3 → K ↦ eval a (w4 + w5) ≠ 0 ∧ eval (upPt3 m a) (w4 + w5) ≠ 0))
    (hne : w4 ≠ 0 ∨ w5 ≠ 0) :
    Generic3 (fun a : Fin 3 → K ↦
      (eval a w4 = 0 ↔ eval (upPt3 m a) w4 = 0) ∧ (eval a w5 = 0 ↔ eval (upPt3 m a) w5 = 0) ∧
      (eval a w4 + eval a w5 = 0 ↔ eval (upPt3 m a) w4 + eval (upPt3 m a) w5 = 0) ∧
      (eval a w4 ≠ 0 ∨ eval a w5 ≠ 0) ∧
      (eval (upPt3 m a) w4 ≠ 0 ∨ eval (upPt3 m a) w5 ≠ 0)) := by
  have e45 := geneq m h45
  simp only [map_add] at e45
  have hn : Generic3 (fun a : Fin 3 → K ↦ (eval a w4 ≠ 0 ∨ eval a w5 ≠ 0) ∧
      (eval (upPt3 m a) w4 ≠ 0 ∨ eval (upPt3 m a) w5 ≠ 0)) := by
    by_cases h : w4 = 0
    · have hw5 : w5 ≠ 0 := hne.resolve_left (not_not.2 h)
      exact generic3_imp (fun a ha ↦ ⟨Or.inr ha.1, Or.inr ha.2⟩) (h5 hw5)
    · exact generic3_imp (fun a ha ↦ ⟨Or.inl ha.1, Or.inl ha.2⟩) (h4 h)
  exact generic3_imp (fun a ha ↦ ⟨ha.1.1, ha.1.2.1, ha.1.2.2, ha.2⟩)
    (generic3_and (generic3_and (geneq m h4) (generic3_and (geneq m h5) e45)) hn)

/-- The level-one blocks (Möbius): `w₁, w₂, w₁ + w₂` have the same zero pattern. -/
theorem level_gen1 (m : Fin 4 → K) {w1 w2 : R3}
    (h1 : w1 ≠ 0 → Generic3 (fun a : Fin 3 → K ↦ eval a w1 ≠ 0 ∧ eval (upPt3 m a) w1 ≠ 0))
    (h2 : w2 ≠ 0 → Generic3 (fun a : Fin 3 → K ↦ eval a w2 ≠ 0 ∧ eval (upPt3 m a) w2 ≠ 0))
    (h12 : w1 + w2 ≠ 0 →
      Generic3 (fun a : Fin 3 → K ↦ eval a (w1 + w2) ≠ 0 ∧ eval (upPt3 m a) (w1 + w2) ≠ 0)) :
    Generic3 (fun a : Fin 3 → K ↦
      (eval a w1 = 0 ↔ eval (upPt3 m a) w1 = 0) ∧ (eval a w2 = 0 ↔ eval (upPt3 m a) w2 = 0) ∧
      (eval a w1 + eval a w2 = 0 ↔ eval (upPt3 m a) w1 + eval (upPt3 m a) w2 = 0)) := by
  have e12 := geneq m h12
  simp only [map_add] at e12
  exact generic3_and (geneq m h1) (generic3_and (geneq m h2) e12)

theorem pat2_of {P Q : K} (hP : P ≠ 0) (hQ : Q ≠ 0) {l μ : Fin 4 → K} {a4 a5 b4 b5 : K}
    (hl2 : l 2 = P * a4) (hl3 : l 3 = P * a5) (hm2 : μ 2 = Q * b4) (hm3 : μ 3 = Q * b5)
    (h4 : a4 = 0 ↔ b4 = 0) (h5 : a5 = 0 ↔ b5 = 0) (h45 : a4 + a5 = 0 ↔ b4 + b5 = 0)
    (hne : a4 ≠ 0 ∨ a5 ≠ 0) (hne' : b4 ≠ 0 ∨ b5 ≠ 0) : Pat2 l μ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hl2, hm2]; simpa [hP, hQ] using h4
  · rw [hl3, hm3]; simpa [hP, hQ] using h5
  · have e1 : l 2 + l 3 = P * (a4 + a5) := by rw [hl2, hl3]; ring
    have e2 : μ 2 + μ 3 = Q * (b4 + b5) := by rw [hm2, hm3]; ring
    rw [e1, e2]; simpa [hP, hQ] using h45
  · rcases hne with h | h
    · exact Or.inl (by rw [hl2]; exact mul_ne_zero hP h)
    · exact Or.inr (by rw [hl3]; exact mul_ne_zero hP h)
  · rcases hne' with h | h
    · exact Or.inl (by rw [hm2]; exact mul_ne_zero hQ h)
    · exact Or.inr (by rw [hm3]; exact mul_ne_zero hQ h)

theorem pat1_of {P Q : K} (hP : P ≠ 0) (hQ : Q ≠ 0) {l μ : Fin 4 → K} {a1 a2 b1 b2 : K}
    (hl0 : l 0 = P * a1) (hl1 : l 1 = P * a2) (hm0 : μ 0 = Q * b1) (hm1 : μ 1 = Q * b2)
    (h1 : a1 = 0 ↔ b1 = 0) (h2 : a2 = 0 ↔ b2 = 0) (h12 : a1 + a2 = 0 ↔ b1 + b2 = 0) :
    Pat1 l μ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hl0, hm0]; simpa [hP, hQ] using h1
  · rw [hl1, hm1]; simpa [hP, hQ] using h2
  · have e1 : l 0 + l 1 = P * (a1 + a2) := by rw [hl0, hl1]; ring
    have e2 : μ 0 + μ 1 = Q * (b1 + b2) := by rw [hm0, hm1]; ring
    rw [e1, e2]; simpa [hP, hQ] using h12

/-! ## The formulas for `λ_a` and `μ_{a′}` -/

variable [CharZero K]

private theorem nPoly_ne_zero {m : Fin 4 → K} (hm : m 0 ≠ 0 ∨ m 1 ≠ 0) : nPoly m ≠ 0 := by
  intro h
  have := congrArg (pderiv (2 : Fin 3)) h
  have e : pderiv (2 : Fin 3) (nPoly m) = C (m 1) * X 0 + C (m 0) := by
    simp [nPoly, pderiv_X]; ring
  rw [e, map_zero] at this
  have e1 := congrArg (eval fun _ ↦ (0 : K)) this
  have e2 := congrArg (eval fun j ↦ if j = (0 : Fin 3) then (1 : K) else 0) this
  simp at e1 e2
  rcases hm with h | h
  · exact h e1
  · exact h (by rw [e1] at e2; simpa using e2)

variable {R : MvPolynomial (Fin 8) K}

theorem lamAt_eq {E : ExitData R} {m : Fin 4 → K} {w : Fin 8 → R3}
    (hw : ∀ v ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)), E.lam v = nPoly m * w v) (a : Fin 3 → K)
    (i : Fin 4) : E.lamAt a i =
      (eval a E.eD * eval a (nPoly m)) * eval a (w (![1, 2, 4, 5] i)) := by
  have hv : (![1, 2, 4, 5] i : Fin 8) ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)) := by
    fin_cases i <;> simp
  simp only [ExitData.lamAt, hw _ hv, map_mul]
  ring

theorem muAt_eq {E : ExitData R} {m : Fin 4 → K} {w : Fin 8 → R3}
    (hw : ∀ v ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)), E.lam v = nPoly m * w v) (a : Fin 3 → K)
    (hd : m 0 + m 1 * a 1 ≠ 0) (i : Fin 4) : E.muAt (upPt3 m a) i =
      (eval (upPt3 m a) E.eD * (m 0 + m 1 * a 1)) * eval (upPt3 m a) (w (![1, 2, 4, 5] i)) := by
  have hv : (![1, 2, 4, 5] i : Fin 8) ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)) := by
    fin_cases i <;> simp
  have hN : eval (upPt3 m a) (nPoly m) = 0 := by
    have e : psiV m (a 1) * (m 0 + m 1 * a 1) = -(m 2 + m 3 * a 1) := by
      simp only [psiV]; exact div_mul_cancel₀ _ hd
    simp only [nPoly, upPt3, map_add, map_mul, eval_C, eval_X]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination e
  have hN' : eval (upPt3 m a) (pderiv 2 (nPoly m)) = m 0 + m 1 * a 1 := by
    simp [nPoly, pderiv_X, upPt3]
  simp only [ExitData.muAt, hw _ hv, Derivation.leibniz, smul_eq_mul, map_add, map_mul, hN, hN']
  ring

/-- The scalar factors of `λ_a` and `μ_{a′}` are nonzero at the generic point. -/
theorem patPP {E : ExitData R} {m : Fin 4 → K} (hS : S18Setting R E m) :
    Generic3 (fun a : Fin 3 → K ↦ eval a E.eD * eval a (nPoly m) ≠ 0 ∧
      eval (upPt3 m a) E.eD * (m 0 + m 1 * a 1) ≠ 0 ∧ m 0 + m 1 * a 1 ≠ 0) := by
  obtain ⟨hm, c, hc, hD, hN⟩ := hS.psi
  have hE : ∀ x : Fin 3 → K, eval x E.eD = c * (m 0 + m 1 * x 1) := fun x ↦ by rw [hD]; simp
  have hE' : ∀ a : Fin 3 → K, eval (upPt3 m a) E.eD = c * (m 0 + m 1 * a 2) := fun a ↦ by
    rw [hD]; simp [upPt3]
  have g1 := generic3_lin_ne m hm 1
  have g2 := generic3_lin_ne m hm 2
  have gN := generic3_ne_zero (nPoly_ne_zero hm)
  refine generic3_imp (fun a ha ↦ ?_) (generic3_and g1 (generic3_and g2 gN))
  obtain ⟨h1, h2, h3⟩ := ha
  refine ⟨?_, ?_, h1⟩
  · rw [hE]; exact mul_ne_zero (mul_ne_zero hc h1) h3
  · rw [hE']; exact mul_ne_zero (mul_ne_zero hc h2) h1

/-- `w₄ ≠ 0 ∨ w₅ ≠ 0` (the rule is not in sub-case (C)). -/
theorem w45_ne {E : ExitData R} {m : Fin 4 → K} (hS : S18Setting R E m) {w : Fin 8 → R3}
    (hw : ∀ v ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)), E.lam v = nPoly m * w v) :
    w 4 ≠ 0 ∨ w 5 ≠ 0 := by
  by_contra h
  push Not at h
  apply hS.notC
  refine ⟨?_, ?_⟩
  · rw [E.grad 4, hw 4 (by decide), h.1]; simp
  · rw [E.grad 5, hw 5 (by decide), h.2]; simp

private theorem vars_add_sub {S : Finset (Fin 3)} {p q : R3} (hp : p.vars ⊆ S) (hq : q.vars ⊆ S) :
    (p + q).vars ⊆ S := (vars_add_subset p q).trans (Finset.union_subset hp hq)

theorem patGenericMob : PatGenericMob (K := K) := by
  intro R E m hS hmob
  haveI : Infinite K := infinite_of_charZero'
  obtain ⟨w, hw, hwm, -⟩ := lemma65_1b R E m hS
  have hm := hS.psi.1
  have hlo := (hwm hmob).1
  have hhi := (hwm hmob).2
  have G1 := level_gen1 m (fun h ↦ generic_M1 hmob hm h (hlo 1 (by decide)).1)
    (fun h ↦ generic_M1 hmob hm h (hlo 2 (by decide)).1)
    (fun h ↦ generic_M1 hmob hm h (vars_add_sub (hlo 1 (by decide)).1 (hlo 2 (by decide)).1))
  have G2 := level_gen m (fun h ↦ generic_M2 m h (hhi 4 (by decide)).1)
    (fun h ↦ generic_M2 m h (hhi 5 (by decide)).1)
    (fun h ↦ generic_M2 m h (vars_add_sub (hhi 4 (by decide)).1 (hhi 5 (by decide)).1))
    (w45_ne hS hw)
  refine generic3_imp (fun a ha ↦ ?_) (generic3_and (patPP hS) (generic3_and G1 G2))
  obtain ⟨⟨hP, hQ, hd⟩, ⟨e1, e2, e12⟩, ⟨e4, e5, e45, n4, n4'⟩⟩ := ha
  exact ⟨pat1_of hP hQ (lamAt_eq hw a 0) (lamAt_eq hw a 1) (muAt_eq hw a hd 0)
      (muAt_eq hw a hd 1) e1 e2 e12,
    pat2_of hP hQ (lamAt_eq hw a 2) (lamAt_eq hw a 3) (muAt_eq hw a hd 2) (muAt_eq hw a hd 3)
      e4 e5 e45 n4 n4'⟩

theorem patGenericConst : PatGenericConst (K := K) := by
  intro R E m hS hmd
  haveI : Infinite K := infinite_of_charZero'
  obtain ⟨w, hw, -, hwc⟩ := lemma65_1b R E m hS
  have hvs := hwc hmd
  have G2 := level_gen m (fun h ↦ generic_C2 m h (hvs 4 (by decide)))
    (fun h ↦ generic_C2 m h (hvs 5 (by decide)))
    (fun h ↦ generic_C2 m h (by
      refine (vars_add_subset _ _).trans (Finset.union_subset (hvs 4 (by decide)) (hvs 5 (by decide)))))
    (w45_ne hS hw)
  have G0 : Generic3 (fun a : Fin 3 → K ↦ (eval a (w 1) = 0 ∧ eval a (w 2) = 0) →
      (eval (upPt3 m a) (w 1) = 0 ∧ eval (upPt3 m a) (w 2) = 0)) := by
    by_cases h : w 1 = 0 ∧ w 2 = 0
    · exact ⟨1, one_ne_zero, fun a _ _ ↦ by simp [h.1, h.2]⟩
    · rw [not_and_or] at h
      rcases h with h | h
      · exact generic3_imp (fun a ha hc ↦ absurd hc.1 ha) (generic3_ne_zero h)
      · exact generic3_imp (fun a ha hc ↦ absurd hc.2 ha) (generic3_ne_zero h)
  refine generic3_imp (fun a ha ↦ ?_) (generic3_and (patPP hS) (generic3_and G0 G2))
  obtain ⟨⟨hP, hQ, hd⟩, hG0, ⟨e4, e5, e45, n4, n4'⟩⟩ := ha
  refine ⟨fun ⟨h0, h1⟩ ↦ ?_, pat2_of hP hQ (lamAt_eq hw a 2) (lamAt_eq hw a 3)
    (muAt_eq hw a hd 2) (muAt_eq hw a hd 3) e4 e5 e45 n4 n4'⟩
  rw [lamAt_eq hw a 0] at h0
  rw [lamAt_eq hw a 1] at h1
  have z1 : eval a (w 1) = 0 := (mul_eq_zero.1 h0).resolve_left hP
  have z2 : eval a (w 2) = 0 := (mul_eq_zero.1 h1).resolve_left hP
  obtain ⟨y1, y2⟩ := hG0 ⟨z1, z2⟩
  rw [muAt_eq hw a hd 0, muAt_eq hw a hd 1]
  exact ⟨by simp [y1], by simp [y2]⟩

theorem patGenericMob2 : PatGenericMob2 (K := K) := by
  intro R E m hS hmob hnot
  haveI : Infinite K := infinite_of_charZero'
  have hmain := patGenericMob R E m hS hmob
  obtain ⟨w, hw, -, -⟩ := lemma65_1b R E m hS
  obtain ⟨x, hx⟩ := exists_eval_ne_zero hS.eD
  have h6 : E.lam 6 = -E.lam 4 - E.lam 5 := lam_six E hS.ord.1 x hx
  have hextra : Generic3 (fun a : Fin 3 → K ↦ eval a E.eD * eval a (nPoly m) ≠ 0 →
      ¬ ((E.lamAt a) 0 = 0 ∧ (E.lamAt a) 1 = 0 ∧
        ((E.lamAt a) 2 = 0 ∨ (E.lamAt a) 2 + (E.lamAt a) 3 = 0))) := by
    by_cases h1 : w 1 = 0 ∧ w 2 = 0
    · have hG : E.GZero := ⟨by rw [hw 1 (by decide), h1.1, mul_zero],
        by rw [hw 2 (by decide), h1.2, mul_zero]⟩
      have h4 : w 4 ≠ 0 := fun h ↦ hnot ⟨hG, Or.inl (by rw [hw 4 (by decide), h, mul_zero])⟩
      have h45 : w 4 + w 5 ≠ 0 := fun h ↦ hnot ⟨hG, Or.inr (by
        rw [h6, hw 4 (by decide), hw 5 (by decide)]
        have : nPoly m * w 4 + nPoly m * w 5 = 0 := by rw [← mul_add, h, mul_zero]
        linear_combination -this)⟩
      refine generic3_imp (fun a ha hP hcon ↦ ?_)
        (generic3_and (generic3_ne_zero h4) (generic3_ne_zero h45))
      obtain ⟨hc0, hc1, hc2⟩ := hcon
      rw [lamAt_eq hw a 2, lamAt_eq hw a 3] at hc2
      rcases hc2 with hc | hc
      · exact ha.1 ((mul_eq_zero.1 hc).resolve_left hP)
      · have : (eval a E.eD * eval a (nPoly m)) * (eval a (w 4) + eval a (w 5)) = 0 := by
          rw [mul_add]; exact hc
        exact ha.2 (by simpa using (mul_eq_zero.1 this).resolve_left hP)
    · rw [not_and_or] at h1
      rcases h1 with h | h
      · refine generic3_imp (fun a ha hP hcon ↦ ?_) (generic3_ne_zero h)
        have := hcon.1
        rw [lamAt_eq hw a 0] at this
        exact ha ((mul_eq_zero.1 this).resolve_left hP)
      · refine generic3_imp (fun a ha hP hcon ↦ ?_) (generic3_ne_zero h)
        have := hcon.2.1
        rw [lamAt_eq hw a 1] at this
        exact ha ((mul_eq_zero.1 this).resolve_left hP)
  exact generic3_imp (fun a ha ↦ ⟨ha.1.1, ha.1.2, ha.2.2 ha.2.1.1⟩)
    (generic3_and hmain (generic3_and (patPP hS) hextra))

end

end IntegrableSystems.CubeType.O2ConjS1

