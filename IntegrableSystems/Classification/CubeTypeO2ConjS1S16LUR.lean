module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S16LUK

/-!
# S1.6, case (U): Remark 47.1 and the second pair at the rule (lane L33, `SecondPairR`)

Jet tower `docs/conjectures/o2-jet-tower.md` §45 (the next order in case 2 of Proposition 45.2),
§47 (Remark 47.1).

Setting: constant exit `y*`, and `K(b₀, b₁, y*) = 0` for all `b` (case (U), `kapP_upper_zero`).
At the point `m = (b₀, b₁³, y*³, y*)` of `M`:

* `pderiv_aeval_chain`: the chain rule for a substitution.
* the third derivatives `∂_u∂_v∂_w R(m)` (`u, v, w ≤ 6`): zero unless one index is of level one and
  two are of level two, and `∂_v∂_r∂_t R(m) = −∂_{a₂}K_{vs}(b₀, b₁)` (`{r, s, t} = {4, 5, 6}`);
* **`rem47_1`** (Remark 47.1): the `X₇`-free part of the cubic Taylor form of `R` at `m` is
  `c0Form κ̃` with `κ̃ᵢⱼ = ∂_{a₂}κᵢⱼ(b₀, b₁)`;
* **`secondPairR`**: `SecondPairR` holds (pair tower at `(a, y*)`, `(a′, y*)`, `secondPairCons_of_tower`).

Hence **`thm57U_of_cor47`**: `Cor47_4` gives `Thm57U` (characteristic zero).

Not claimed: `Cor47_4` (lane L14).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower

noncomputable section

variable {K : Type*} [Field K]

local notation "R3" => MvPolynomial (Fin 3) K

/-- **The chain rule** for a substitution `σ`. -/
theorem pderiv_aeval_chain {n m : ℕ} (σ : Fin m → MvPolynomial (Fin n) K) (j : Fin n)
    (P : MvPolynomial (Fin m) K) :
    pderiv j (aeval σ P) = ∑ k, aeval σ (pderiv k P) * pderiv j (σ k) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n ih =>
    have e : ∀ k, aeval σ (pderiv k (p * X n)) * pderiv j (σ k) =
        σ n * (aeval σ (pderiv k p) * pderiv j (σ k)) +
          if k = n then aeval σ p * pderiv j (σ n) else 0 := by
      intro k
      rw [Derivation.leibniz, pderiv_X]
      by_cases h : k = n
      · subst h; simp; ring
      · simp [h, Pi.single_apply, Ne.symm h]; ring
    simp_rw [e]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← ih, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true, map_mul, aeval_X, Derivation.leibniz, smul_eq_mul]
    ring

/-- `X ↦ (b₀, b₁³, y³, y)`. -/
def lvlYY (y : K) : Fin 8 → R3 := ![X 0, X 1, X 1, X 1, C y, C y, C y, C y]

theorem eval_aeval_lvlYY (y : K) (b : Fin 3 → K) (P : MvPolynomial (Fin 8) K) :
    eval b (aeval (lvlYY y) P) = eval (loPt (b 0) (b 1) y y) P := by
  rw [eval_aeval_s16]
  congr 2
  funext i; fin_cases i <;> simp [lvlYY, loPt]

theorem pderiv_zero_aeval_lvlYY (y : K) (P : MvPolynomial (Fin 8) K) :
    pderiv 0 (aeval (lvlYY y) P) = aeval (lvlYY y) (pderiv 0 P) := by
  rw [pderiv_aeval_chain]
  simp [Fin.sum_univ_eight, lvlYY, Pi.single_apply]

theorem pderiv_one_aeval_lvlYY (y : K) (P : MvPolynomial (Fin 8) K) :
    pderiv 1 (aeval (lvlYY y) P) = aeval (lvlYY y) (pderiv 1 P + pderiv 2 P + pderiv 3 P) := by
  rw [pderiv_aeval_chain]
  simp [Fin.sum_univ_eight, lvlYY, Pi.single_apply]

/-! ## The derivatives of `R` at `m = (b₀, b₁³, y³, y)` -/

section Facts

variable [CharZero K] {R : MvPolynomial (Fin 8) K}

/-- The hypotheses: multiaffine, type (α), constant exit `y`, and `K(b₀, b₁, y) = 0`. -/
structure UData (R : MvPolynomial (Fin 8) K) (E : ExitData R) (y : K) : Prop where
  ma : PolyMA R
  alpha : TypeAlpha R
  eD : E.eD ≠ 0
  hc : ∀ i, pderiv i E.eN = 0 ∧ pderiv i E.eD = 0
  hy : ∀ a, E.exitAt a = y
  k0 : ∀ (b : Fin 3 → K) (i j : Fin 2), eval ![b 0, b 1, y] (kapP R y i j) = 0

private theorem s16r_polyMA_pderiv (hR : PolyMA R) (u : Fin 8) : PolyMA (pderiv u R) :=
  fun v ↦ (degreeOf_pderiv_le' v u R).trans (hR v)

/-- **`∂_{a₂}³ aeval (lvlY y) Q = 6·aeval (lvlY y) (∂₄∂₅∂₆Q)`** for multiaffine `Q`. -/
theorem cube_aeval_lvlY {Q : MvPolynomial (Fin 8) K} (hQ : PolyMA Q) (y : K) :
    pderiv 2 (pderiv 2 (pderiv 2 (aeval (lvlY y) Q))) =
      6 * aeval (lvlY y) (pderiv 4 (pderiv 5 (pderiv 6 Q))) := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := perm_triple Q
  have zz : ∀ a b c : Fin 8, a = b ∨ b = c ∨ a = c → pderiv a (pderiv b (pderiv c Q)) = 0 :=
    fun a b c h ↦ z3 hQ a b c h
  simp only [pderiv_two_aeval_lvlY, map_add, p1, p2, p3, p4, p5,
    zz 4 4 4 (by decide), zz 4 4 5 (by decide), zz 4 4 6 (by decide), zz 5 5 4 (by decide),
    zz 5 5 5 (by decide), zz 5 5 6 (by decide), zz 6 6 4 (by decide), zz 6 6 5 (by decide),
    zz 6 6 6 (by decide), zz 4 5 5 (by decide), zz 4 6 6 (by decide), zz 5 4 4 (by decide),
    zz 5 6 6 (by decide), zz 6 4 4 (by decide), zz 6 5 5 (by decide), zz 4 5 4 (by decide),
    zz 4 6 4 (by decide), zz 5 4 5 (by decide), zz 5 6 5 (by decide), zz 6 4 6 (by decide),
    zz 6 5 6 (by decide), map_zero, add_zero, zero_add]
  ring

/-- **`∂_{a₂}² aeval (lvlY y) Q = 2·aeval (lvlY y) (∂₄∂₅Q + ∂₄∂₆Q + ∂₅∂₆Q)`** for multiaffine `Q`. -/
theorem sq_aeval_lvlY {Q : MvPolynomial (Fin 8) K} (hQ : PolyMA Q) (y : K) :
    pderiv 2 (pderiv 2 (aeval (lvlY y) Q)) =
      2 * aeval (lvlY y) (pderiv 4 (pderiv 5 Q) + pderiv 4 (pderiv 6 Q) + pderiv 5 (pderiv 6 Q)) := by
  have h1 : pderiv 5 (pderiv 4 Q) = pderiv 4 (pderiv 5 Q) := pc 5 4 Q
  have h2 : pderiv 6 (pderiv 4 Q) = pderiv 4 (pderiv 6 Q) := pc 6 4 Q
  have h3 : pderiv 6 (pderiv 5 Q) = pderiv 5 (pderiv 6 Q) := pc 6 5 Q
  have z : ∀ a : Fin 8, pderiv a (pderiv a Q) = 0 := fun a ↦ pderiv_sq hQ a
  simp only [pderiv_two_aeval_lvlY, map_add, h1, h2, h3, z, add_zero, zero_add]
  ring

variable {E : ExitData R} {y : K}

theorem eval_lvlY_m (y b₀ b₁ : K) (P : MvPolynomial (Fin 8) K) :
    eval ![b₀, b₁, y] (aeval (lvlY y) P) = eval (loPt b₀ b₁ y y) P := by
  rw [eval_aeval_lvlY]; rfl

/-- At `m` the 2-jet is `X₇·λ`: second derivatives in `X₀, …, X₆` vanish, as polynomials in
`(b₀, b₁)`. -/
theorem aeval_lvlYY_dd (H : UData R E y) {p q : Fin 8} (hp : p ≠ 7) (hq : q ≠ 7) :
    aeval (lvlYY y) (pderiv p (pderiv q R)) = 0 := by
  haveI : Infinite K := Infinite.of_injective ((↑) : ℕ → K) Nat.cast_injective
  refine MvPolynomial.funext fun b ↦ ?_
  rw [eval_aeval_lvlYY, map_zero, eval_dd_eq_jet H.ma]
  have h1 := lowJet_eq_kapP H.ma H.alpha E H.hc H.hy ![b 0, b 1, y]
    (eval_ne_zero_of_const E H.eD H.hc _)
  have hk : (fun i j ↦ eval ![b 0, b 1, y] (kapP R y i j)) = 0 := by
    funext i j; exact H.k0 b i j
  rw [hk, s16k_bRule_zero_zero, lowJet, H.hy] at h1
  have e : loPt (![b 0, b 1, y] 0) (![b 0, b 1, y] 1) (![b 0, b 1, y] 2) y = loPt (b 0) (b 1) y y :=
    rfl
  rw [e] at h1
  rw [h1]
  have h7 : ∀ (w : Fin 8) (r : MvPolynomial (Fin 8) K), w ≠ 7 →
      pderiv w (X 7 * r) = X 7 * pderiv w r := fun w r hw ↦ by
    rw [pderiv_mul, pderiv_X_of_ne (Ne.symm hw)]; simp
  rw [h7 q _ hq, h7 p _ hp]
  simp

/-- `T(u, v, w) = ∂_u∂_v∂_w R(m)`. -/
def tri (R : MvPolynomial (Fin 8) K) (b₀ b₁ y : K) (u v w : Fin 8) : K :=
  eval (loPt b₀ b₁ y y) (pderiv u (pderiv v (pderiv w R)))

theorem tri_swap12 (b₀ b₁ : K) (u v w : Fin 8) : tri R b₀ b₁ y u v w = tri R b₀ b₁ y v u w := by
  rw [tri, tri, pc u v]

theorem tri_swap23 (b₀ b₁ : K) (u v w : Fin 8) : tri R b₀ b₁ y u v w = tri R b₀ b₁ y u w v := by
  rw [tri, tri, pc v w]

theorem tri_rep (hR : PolyMA R) (b₀ b₁ : K) (u v w : Fin 8) (h : u = v ∨ v = w ∨ u = w) :
    tri R b₀ b₁ y u v w = 0 := by
  rw [tri, z3 hR u v w h, map_zero]

/-- (a) A level-zero index: `∂₀∂_p∂_q R(m) = 0`. -/
theorem tri_zero (H : UData R E y) (b₀ b₁ : K) {p q : Fin 8} (hp : p ≠ 7) (hq : q ≠ 7) :
    tri R b₀ b₁ y 0 p q = 0 := by
  have h := congrArg (pderiv 0) (aeval_lvlYY_dd H hp hq)
  rw [pderiv_zero_aeval_lvlYY, map_zero] at h
  have := congrArg (eval ![b₀, b₁, 0]) h
  rw [eval_aeval_lvlYY, map_zero] at this
  exact this

/-- (b) The level-one sum: `Σ_{v ≤ 3} ∂_v∂_p∂_q R(m) = 0`. -/
theorem tri_sum1 (H : UData R E y) (b₀ b₁ : K) {p q : Fin 8} (hp : p ≠ 7) (hq : q ≠ 7) :
    tri R b₀ b₁ y 1 p q + tri R b₀ b₁ y 2 p q + tri R b₀ b₁ y 3 p q = 0 := by
  have h := congrArg (pderiv 1) (aeval_lvlYY_dd H hp hq)
  rw [pderiv_one_aeval_lvlYY, map_zero] at h
  have := congrArg (eval ![b₀, b₁, 0]) h
  rw [eval_aeval_lvlYY, map_zero, map_add, map_add] at this
  exact this

/-- (c) The level-two sum: `∂_p(∂₄∂₅ + ∂₄∂₆ + ∂₅∂₆)R(m) = 0`. -/
theorem tri_sum2 (H : UData R E y) (b₀ b₁ : K) (p : Fin 8) :
    tri R b₀ b₁ y 4 5 p + tri R b₀ b₁ y 4 6 p + tri R b₀ b₁ y 5 6 p = 0 := by
  have h := sq_aeval_lvlY (s16r_polyMA_pderiv H.ma p) y
  rw [aeval_lvlY_pderiv_eq_zero E H.eD H.hc H.hy, map_zero, map_zero] at h
  have h2 : (2 : R3) ≠ 0 := by
    rw [show (2 : R3) = C 2 from (map_ofNat C 2).symm, Ne, C_eq_zero]; norm_num
  have h3 := (mul_eq_zero.mp h.symm).resolve_left h2
  have := congrArg (eval ![b₀, b₁, y]) h3
  rw [eval_lvlY_m, map_zero, map_add, map_add] at this
  exact this

/-- (d) `∂₄∂₅∂₆R(m) = 0`. -/
theorem tri_456 (H : UData R E y) (b₀ b₁ : K) : tri R b₀ b₁ y 4 5 6 = 0 := by
  haveI : Infinite K := Infinite.of_injective ((↑) : ℕ → K) Nat.cast_injective
  have h := cube_aeval_lvlY H.ma y
  have h0 : aeval (lvlY y) R = 0 := MvPolynomial.funext fun a ↦ by
    rw [eval_aeval_lvlY, map_zero, eval_loPt_of_typeAlpha H.alpha]
  rw [h0, map_zero, map_zero, map_zero] at h
  have h6 : (6 : R3) ≠ 0 := by
    rw [show (6 : R3) = C 6 from (map_ofNat C 6).symm, Ne, C_eq_zero]; norm_num
  have h3 := (mul_eq_zero.mp h.symm).resolve_left h6
  have := congrArg (eval ![b₀, b₁, y]) h3
  rw [eval_lvlY_m, map_zero] at this
  exact this

/-- (e) `∂_{a₂}κ_{vs}(b₀, b₁) = Σ_{r ≥ 4} ∂_r∂_v∂_s R(m)`. -/
theorem kd_eq (b₀ b₁ : K) (i j : Fin 2) :
    eval ![b₀, b₁, y] (pderiv 2 (kapP R y i j)) =
      tri R b₀ b₁ y 4 ((![1, 2] : Fin 2 → Fin 8) i) ((![4, 5] : Fin 2 → Fin 8) j) +
      tri R b₀ b₁ y 5 ((![1, 2] : Fin 2 → Fin 8) i) ((![4, 5] : Fin 2 → Fin 8) j) +
      tri R b₀ b₁ y 6 ((![1, 2] : Fin 2 → Fin 8) i) ((![4, 5] : Fin 2 → Fin 8) j) := by
  rw [kapP, pderiv_two_aeval_lvlY, eval_lvlY_m, map_add, map_add]
  rfl

/-- **The mixed third derivatives at `m`** in terms of `K̃ = ∂_{a₂}K`. -/
theorem tri_mixed (H : UData R E y) (b₀ b₁ : K) :
    let k := fun i j ↦ eval ![b₀, b₁, y] (pderiv 2 (kapP R y i j))
    tri R b₀ b₁ y 1 4 5 = k 0 0 + k 0 1 ∧ tri R b₀ b₁ y 1 4 6 = -k 0 1 ∧
    tri R b₀ b₁ y 1 5 6 = -k 0 0 ∧
    tri R b₀ b₁ y 2 4 5 = k 1 0 + k 1 1 ∧ tri R b₀ b₁ y 2 4 6 = -k 1 1 ∧
    tri R b₀ b₁ y 2 5 6 = -k 1 0 ∧
    tri R b₀ b₁ y 3 4 5 = -(k 0 0 + k 0 1 + k 1 0 + k 1 1) ∧
    tri R b₀ b₁ y 3 4 6 = k 0 1 + k 1 1 ∧ tri R b₀ b₁ y 3 5 6 = k 0 0 + k 1 0 := by
  intro k
  have hR := H.ma
  have nrm : ∀ v r t : Fin 8, tri R b₀ b₁ y r v t = tri R b₀ b₁ y v r t ∧
      tri R b₀ b₁ y r t v = tri R b₀ b₁ y v r t := fun v r t ↦
    ⟨tri_swap12 _ _ _ _ _, by rw [tri_swap23, tri_swap12]⟩
  have rep : ∀ u v : Fin 8, tri R b₀ b₁ y u v u = 0 := fun u v ↦ tri_rep hR _ _ _ _ _ (by tauto)
  have k00 : k 0 0 = tri R b₀ b₁ y 1 4 5 + tri R b₀ b₁ y 1 4 6 := by
    show eval ![b₀, b₁, y] (pderiv 2 (kapP R y 0 0)) = _
    have := kd_eq (R := R) (y := y) b₀ b₁ 0 0
    simp only [Matrix.cons_val_zero] at this
    rw [this, rep, (nrm 1 5 4).1, tri_swap23 _ _ 1 5 4, (nrm 1 6 4).1, tri_swap23 _ _ 1 6 4]; ring
  have k01 : k 0 1 = tri R b₀ b₁ y 1 4 5 + tri R b₀ b₁ y 1 5 6 := by
    show eval ![b₀, b₁, y] (pderiv 2 (kapP R y 0 1)) = _
    have := kd_eq (R := R) (y := y) b₀ b₁ 0 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at this
    rw [this, (nrm 1 4 5).1, rep, (nrm 1 6 5).1, tri_swap23 _ _ 1 6 5]; ring
  have k10 : k 1 0 = tri R b₀ b₁ y 2 4 5 + tri R b₀ b₁ y 2 4 6 := by
    show eval ![b₀, b₁, y] (pderiv 2 (kapP R y 1 0)) = _
    have := kd_eq (R := R) (y := y) b₀ b₁ 1 0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at this
    rw [this, rep, (nrm 2 5 4).1, tri_swap23 _ _ 2 5 4, (nrm 2 6 4).1, tri_swap23 _ _ 2 6 4]; ring
  have k11 : k 1 1 = tri R b₀ b₁ y 2 4 5 + tri R b₀ b₁ y 2 5 6 := by
    show eval ![b₀, b₁, y] (pderiv 2 (kapP R y 1 1)) = _
    have := kd_eq (R := R) (y := y) b₀ b₁ 1 1
    simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one] at this
    rw [this, (nrm 2 4 5).1, rep, (nrm 2 6 5).1, tri_swap23 _ _ 2 6 5]; ring
  have s1 : ∀ v : Fin 8, tri R b₀ b₁ y v 4 5 + tri R b₀ b₁ y v 4 6 + tri R b₀ b₁ y v 5 6 = 0 :=
    fun v ↦ by
      have := tri_sum2 H b₀ b₁ v
      rwa [(nrm v 4 5).2, (nrm v 4 6).2, (nrm v 5 6).2] at this
  have b45 := tri_sum1 H b₀ b₁ (p := 4) (q := 5) (by decide) (by decide)
  have b46 := tri_sum1 H b₀ b₁ (p := 4) (q := 6) (by decide) (by decide)
  have b56 := tri_sum1 H b₀ b₁ (p := 5) (q := 6) (by decide) (by decide)
  have e1 := s1 1
  have e2 := s1 2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination -k00 - k01 - e1
  · linear_combination k01 + e1
  · linear_combination k00 + e1
  · linear_combination -k10 - k11 - e2
  · linear_combination k11 + e2
  · linear_combination k10 + e2
  · linear_combination b45 + e1 + e2 + k00 + k01 + k10 + k11
  · linear_combination b46 - e1 - e2 - k01 - k11
  · linear_combination b56 - e1 - e2 - k00 - k10

/-- The level-one pairs: `∂_v∂_w∂_s R(m) = 0` for `v ≠ w ≤ 3`, `s ≠ 7`. -/
theorem tri_two_level_one (H : UData R E y) (b₀ b₁ : K) {s : Fin 8} (hs : s ≠ 7) :
    tri R b₀ b₁ y 1 2 s = 0 ∧ tri R b₀ b₁ y 1 3 s = 0 ∧ tri R b₀ b₁ y 2 3 s = 0 := by
  have hR := H.ma
  have h1 := tri_sum1 H b₀ b₁ (p := 1) (q := s) (by decide) hs
  have h2 := tri_sum1 H b₀ b₁ (p := 2) (q := s) (by decide) hs
  have h3 := tri_sum1 H b₀ b₁ (p := 3) (q := s) (by decide) hs
  rw [tri_rep hR _ _ 1 1 s (by tauto), tri_swap12 _ _ 2 1 s, tri_swap12 _ _ 3 1 s] at h1
  rw [tri_rep hR _ _ 2 2 s (by tauto), tri_swap12 _ _ 3 2 s] at h2
  rw [tri_rep hR _ _ 3 3 s (by tauto)] at h3
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (h1 + h2 - h3) / 2
  · linear_combination (h1 - h2 + h3) / 2
  · linear_combination (-h1 + h2 + h3) / 2

theorem tri_123 (H : UData R E y) (b₀ b₁ : K) : tri R b₀ b₁ y 1 2 3 = 0 :=
  (tri_two_level_one H b₀ b₁ (s := 3) (by decide)).1

end Facts

/-! ## Cubic forms are determined by their third derivatives -/

section Cubic

theorem exists_single_add {e : Fin 8 →₀ ℕ} {n : ℕ} (he : e.degree = n + 1) :
    ∃ u e', e = Finsupp.single u 1 + e' ∧ e'.degree = n := by
  classical
  have hne : e ≠ 0 := by rintro rfl; simp at he
  obtain ⟨u, hu⟩ := Finsupp.ne_iff.mp hne
  have hu1 : 1 ≤ e u := by simp at hu; omega
  refine ⟨u, e - Finsupp.single u 1, ?_, ?_⟩
  · ext i
    by_cases h : i = u
    · subst h; simp; omega
    · simp [Finsupp.single_apply, Ne.symm h]
  · have e1 : e = Finsupp.single u 1 + (e - Finsupp.single u 1) := by
      ext i
      by_cases h : i = u
      · subst h; simp; omega
      · simp [Finsupp.single_apply, Ne.symm h]
    have := congrArg Finsupp.degree e1
    rw [map_add, he] at this
    simp at this
    omega

theorem exists_three {e : Fin 8 →₀ ℕ} (he : e.degree = 3) :
    ∃ u v w, e = Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1 := by
  obtain ⟨u, e1, rfl, h1⟩ := exists_single_add (n := 2) he
  obtain ⟨v, e2, rfl, h2⟩ := exists_single_add (n := 1) h1
  obtain ⟨w, e3, rfl, h3⟩ := exists_single_add (n := 0) h2
  have : e3 = 0 := by
    ext i
    have := (Finsupp.degree_eq_zero_iff e3).mp h3
    simp [this]
  subst this
  exact ⟨u, v, w, by rw [add_zero, add_assoc]⟩

theorem ddd_coeff [CharZero K] (u v w : Fin 8) :
    ∃ c : K, c ≠ 0 ∧ ∀ T : MvPolynomial (Fin 8) K,
      (pderiv u (pderiv v (pderiv w T))).coeff 0 =
        T.coeff (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1) * c := by
  refine ⟨(((Finsupp.single u 1 + Finsupp.single v 1 : Fin 8 →₀ ℕ) w : K) + 1) *
    (((Finsupp.single u 1 : Fin 8 →₀ ℕ) v : K) + 1), ?_, fun T ↦ ?_⟩
  · exact mul_ne_zero (Nat.cast_add_one_ne_zero _) (Nat.cast_add_one_ne_zero _)
  · rw [coeff_pderiv, coeff_pderiv, coeff_pderiv]
    simp only [zero_add, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero]
    ring

/-- **A cubic form is determined by its third derivatives at `0`.** -/
theorem eq_of_ddd [CharZero K] {P Q : MvPolynomial (Fin 8) K} (hP : P.IsHomogeneous 3)
    (hQ : Q.IsHomogeneous 3)
    (h : ∀ u v w, eval 0 (pderiv u (pderiv v (pderiv w P))) =
      eval 0 (pderiv u (pderiv v (pderiv w Q)))) : P = Q := by
  ext e
  by_cases he : e.degree = 3
  · obtain ⟨u, v, w, rfl⟩ := exists_three he
    obtain ⟨c, hc, hT⟩ := ddd_coeff (K := K) u v w
    have := h u v w
    simp only [eval_zero] at this
    rw [constantCoeff_eq, constantCoeff_eq, hT, hT] at this
    exact mul_right_cancel₀ hc this
  · rw [hP.coeff_eq_zero he, hQ.coeff_eq_zero he]

/-- Third derivatives at `0` only see the cubic component. -/
theorem eval_zero_ddd_hc [CharZero K] (u v w : Fin 8) (T : MvPolynomial (Fin 8) K) :
    eval (0 : Fin 8 → K) (pderiv u (pderiv v (pderiv w T))) =
      eval (0 : Fin 8 → K) (pderiv u (pderiv v (pderiv w (homogeneousComponent 3 T)))) := by
  obtain ⟨c, -, hT⟩ := ddd_coeff (K := K) u v w
  rw [eval_zero, constantCoeff_eq, constantCoeff_eq, hT, hT, coeff_homogeneousComponent]
  have : (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1 : Fin 8 →₀ ℕ).degree = 3 := by
    simp [map_add]
  rw [if_pos this]

/-- Third derivatives of `R` at a point are those of its cubic Taylor form. -/
theorem eval_ddd_eq_jet [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (x : Fin 8 → K)
    (u v w : Fin 8) :
    eval x (pderiv u (pderiv v (pderiv w R))) =
      eval (0 : Fin 8 → K) (pderiv u (pderiv v (pderiv w (homogeneousComponent 3 (trAt x R))))) := by
  rw [← eval_zero_ddd_hc, O2ConjS2.trAt_eq_aeval hR, s16k_pderiv_aeval_shift,
    s16k_pderiv_aeval_shift, s16k_pderiv_aeval_shift, s16k_eval_zero_aeval_shift]

end Cubic

/-! ## Remark 47.1 -/

section Rem

theorem pderiv_zs7 (a : Fin 8) (ha : a ≠ 7) (F : MvPolynomial (Fin 8) K) :
    pderiv a (zs 7 F) = zs 7 (pderiv a F) := by
  rw [zs, pderiv_aeval_chain, Finset.sum_eq_single a]
  · simp [Function.update, ha]
  · intro k _ hk
    by_cases h7 : k = 7
    · subst h7; simp
    · simp [Function.update, h7, pderiv_X, Pi.single_apply, Ne.symm hk]
  · simp

theorem pderiv_seven_zs7 (F : MvPolynomial (Fin 8) K) : pderiv 7 (zs 7 F) = 0 :=
  pderiv_eq_zero_of_notMem_vars (notMem_vars_zs_self 7 F)

theorem eval_zero_zs7 (F : MvPolynomial (Fin 8) K) : eval (0 : Fin 8 → K) (zs 7 F) = eval 0 F := by
  rw [zs, eval_aeval_s16]
  congr 2
  funext i
  by_cases h : i = 7
  · subst h; simp
  · simp [Function.update, h]

theorem isHomogeneous_c0Form (κt : Fin 2 → Fin 2 → K) : (c0Form κt).IsHomogeneous 3 := by
  have hX : ∀ i, (X i : MvPolynomial (Fin 8) K).IsHomogeneous 1 := isHomogeneous_X K
  have hC : ∀ a : K, (C a : MvPolynomial (Fin 8) K).IsHomogeneous 0 := isHomogeneous_C _
  have l1 : ∀ a b : K, (C a * (X 1 - X 3) + C b * (X 2 - X 3) :
      MvPolynomial (Fin 8) K).IsHomogeneous 1 := fun a b ↦ by
    simpa using ((hC a).mul ((hX 1).sub (hX 3))).add ((hC b).mul ((hX 2).sub (hX 3)))
  have q5 : (X 5 * (X 4 - X 6) : MvPolynomial (Fin 8) K).IsHomogeneous 2 :=
    (hX 5).mul ((hX 4).sub (hX 6))
  have q4 : (X 4 * (X 5 - X 6) : MvPolynomial (Fin 8) K).IsHomogeneous 2 :=
    (hX 4).mul ((hX 5).sub (hX 6))
  exact ((l1 _ _).mul q5).add ((l1 _ _).mul q4)

variable [CharZero K] {R : MvPolynomial (Fin 8) K} {E : ExitData R} {y : K}

theorem sym_reduce (t : Fin 8 → Fin 8 → Fin 8 → K) (h12 : ∀ u v w, t u v w = t v u w)
    (h23 : ∀ u v w, t u v w = t u w v) (hs : ∀ u v w, u ≤ v → v ≤ w → t u v w = 0) :
    ∀ u v w, t u v w = 0 := by
  intro u v w
  rcases le_total u v with huv | huv <;> rcases le_total v w with hvw | hvw <;>
    rcases le_total u w with huw | huw <;>
    first
    | exact hs u v w ‹_› ‹_›
    | (rw [h12]; exact hs v u w ‹_› ‹_›)
    | (rw [h23]; exact hs u w v ‹_› ‹_›)
    | (rw [h12, h23]; exact hs v w u ‹_› ‹_›)
    | (rw [h23, h12]; exact hs w u v ‹_› ‹_›)
    | (rw [h12, h23, h12]; exact hs w v u ‹_› ‹_›)

theorem lhs_tri (H : UData R E y) (b₀ b₁ : K) {u v w : Fin 8} (hu : u ≠ 7) (hv : v ≠ 7)
    (hw : w ≠ 7) :
    eval (0 : Fin 8 → K) (pderiv u (pderiv v (pderiv w
      (zs 7 (homogeneousComponent 3 (trAt (loPt b₀ b₁ y y) R)))))) = tri R b₀ b₁ y u v w := by
  rw [pderiv_zs7 w hw, pderiv_zs7 v hv, pderiv_zs7 u hu, eval_zero_zs7, tri, eval_ddd_eq_jet H.ma]

theorem lhs_seven (F : MvPolynomial (Fin 8) K) {u v w : Fin 8} (h : u = 7 ∨ v = 7 ∨ w = 7) :
    eval (0 : Fin 8 → K) (pderiv u (pderiv v (pderiv w (zs 7 F)))) = 0 := by
  have h0 : (7 : Fin 8) ∉ (zs 7 F).vars := notMem_vars_zs_self 7 F
  rcases h with rfl | rfl | rfl
  · rw [pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv _ (notMem_vars_pderiv _ h0))]; simp
  · rw [pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv _ h0)]; simp
  · rw [pderiv_eq_zero_of_notMem_vars h0]; simp

set_option maxHeartbeats 4000000 in
/-- The sorted third derivatives of Remark 47.1. -/
theorem rem47_sorted (H : UData R E y) (b₀ b₁ : K) (u v w : Fin 8) (huv : u ≤ v) (hvw : v ≤ w) :
    eval (0 : Fin 8 → K) (pderiv u (pderiv v (pderiv w
      (zs 7 (homogeneousComponent 3 (trAt (loPt b₀ b₁ y y) R)))))) -
    eval (0 : Fin 8 → K) (pderiv u (pderiv v (pderiv w
      (c0Form (fun i j ↦ eval ![b₀, b₁, y] (pderiv 2 (kapP R y i j))))))) = 0 := by
  have hR := H.ma
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := tri_mixed H b₀ b₁
  have t1 := tri_two_level_one H b₀ b₁ (s := 4) (by decide)
  have t2 := tri_two_level_one H b₀ b₁ (s := 5) (by decide)
  have t3 := tri_two_level_one H b₀ b₁ (s := 6) (by decide)
  have t0 := tri_123 H b₀ b₁
  have t6 := tri_456 H b₀ b₁
  fin_cases u <;> fin_cases v <;> (try (exfalso; revert huv; decide)) <;> fin_cases w <;>
    (try (exfalso; revert hvw; decide)) <;> simp only [Fin.reduceFinMk, Fin.isValue] <;>
    first
    | (rw [lhs_seven _ (by decide)]; simp [c0Form, pderiv_X, Pi.single_apply])
    | (rw [lhs_tri H b₀ b₁ (by decide) (by decide) (by decide)]
       first
       | rw [tri_rep hR _ _ _ _ _ (by decide)]
       | rw [tri_zero H _ _ (by decide) (by decide)]
       | rw [t0] | rw [t6] | rw [t1.1] | rw [t1.2.1] | rw [t1.2.2] | rw [t2.1] | rw [t2.2.1]
       | rw [t2.2.2] | rw [t3.1] | rw [t3.2.1] | rw [t3.2.2]
       | rw [m1] | rw [m2] | rw [m3] | rw [m4] | rw [m5] | rw [m6] | rw [m7] | rw [m8] | rw [m9]
       simp [c0Form, pderiv_X, Pi.single_apply]
       try ring)

/-- **Remark 47.1 at the rule**: at `m = (b₀, b₁³, y³, y)` the `X₇`-free part of the cubic Taylor
form is `c0Form κ̃`, `κ̃ᵢⱼ = ∂_{a₂}κᵢⱼ(b₀, b₁)`. -/
theorem rem47_1 (H : UData R E y) (b₀ b₁ : K) :
    zs 7 (homogeneousComponent 3 (trAt (loPt b₀ b₁ y y) R)) =
      c0Form (fun i j ↦ eval ![b₀, b₁, y] (pderiv 2 (kapP R y i j))) := by
  refine eq_of_ddd ?_ (isHomogeneous_c0Form _) ?_
  · have := (homogeneousComponent_isHomogeneous 3 (trAt (loPt b₀ b₁ y y) R)).aeval
      (Function.update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0) (n := 1) (fun i ↦ by
        by_cases h : i = 7
        · subst h; simp [isHomogeneous_zero]
        · simp [Function.update, h, isHomogeneous_X])
    rwa [one_mul] at this
  intro u v w
  rw [← sub_eq_zero]
  revert u v w
  refine sym_reduce _ (fun u v w ↦ by simp only [pc u v]) (fun u v w ↦ by simp only [pc v w]) ?_
  exact rem47_sorted H b₀ b₁

end Rem

/-! ## The second pair at the rule -/

section Pair

variable [CharZero K] {R : MvPolynomial (Fin 8) K}

theorem coeff_vTab0 (P : MvPolynomial (Fin 8) K) (S : Finset (Fin 8)) (k : ℕ) :
    (O2Thm5Segre.vTab P 0 S).coeff k = eval (boolVec S) (homogeneousComponent (k + 1) P) := by
  rw [O2Thm5Segre.vTab, Polynomial.coeff_divX, s18_coeff_linePoly_zero]

theorem eval_boolVec_zs7 (F : MvPolynomial (Fin 8) K) {S : Finset (Fin 8)} (hS : 7 ∉ S) :
    eval (boolVec S) (zs 7 F) = eval (boolVec S) F := by
  rw [zs, eval_aeval_s16]
  congr 2
  funext i
  by_cases h : i = 7
  · subst h; simp [boolVec, hS]
  · simp [Function.update, h]

/-- **The second pair from a vanishing tower and the jets** (`p = q = 1`). -/
theorem secondPairCons_of_jets {Plo Pup : MvPolynomial (Fin 8) K} (hT : PairTower Plo Pup)
    {l l' : Fin 4 → K} {κ κt : Fin 2 → Fin 2 → K}
    (h1lo : homogeneousComponent 1 Plo = 0) (h1up : homogeneousComponent 1 Pup = 0)
    (h2lo : homogeneousComponent 2 Plo = bRule l 0 κ)
    (h2up : homogeneousComponent 2 Pup = X 7 * lamForm l')
    (h3up : zs 7 (homogeneousComponent 3 Pup) = c0Form κt) :
    SecondPairCons l κ l' κt := by
  have hsplit : ∀ P : MvPolynomial (Fin 8) K, homogeneousComponent 1 P = 0 → ∀ S,
      O2Thm5Segre.vTab P 0 S = Polynomial.X ^ 1 * (O2Thm5Segre.vTab P 0 S).divX := by
    intro P h S
    have e := Polynomial.X_mul_divX_add (O2Thm5Segre.vTab P 0 S)
    rw [Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero, coeff_vTab0,
      zero_add, h, map_zero, Polynomial.C_0, add_zero] at e
    rw [pow_one, e]
  refine secondPairCons_of_tower (L := fun S ↦ (O2Thm5Segre.vTab Plo 0 S).divX)
    (U := fun S ↦ (O2Thm5Segre.vTab Pup 0 S).divX) (p := 1) (q := 1) (fun j ↦ ?_) (fun S ↦ ?_)
    (fun S ↦ ?_) (fun S hS ↦ ?_)
  · have := hT j
    rwa [show O2Thm5Segre.vTab Plo 0 = fun S ↦ Polynomial.X ^ 1 * (O2Thm5Segre.vTab Plo 0 S).divX
      from funext (hsplit Plo h1lo), show O2Thm5Segre.vTab Pup 0 = fun S ↦ Polynomial.X ^ 1 *
        (O2Thm5Segre.vTab Pup 0 S).divX from funext (hsplit Pup h1up)] at this
  · rw [Polynomial.coeff_divX, coeff_vTab0, h2lo]; rfl
  · rw [Polynomial.coeff_divX, coeff_vTab0, h2up]; rfl
  · rw [Polynomial.coeff_divX, coeff_vTab0, ← eval_boolVec_zs7 _ hS, h3up]; rfl

/-- **`SecondPairR`** (characteristic zero). -/
theorem secondPairR : SecondPairR (K := K) := by
  intro R E y hS hE4 hT hc hy
  haveI : Infinite K := Infinite.of_injective ((↑) : ℕ → K) Nat.cast_injective
  have H : UData R E y := ⟨hS.ma, hS.ord.1, hS.eD, hc, hy,
    fun b i j ↦ kapP_upper_zero hS hT hc hy i j b⟩
  have hD0 := eval_ne_zero_of_const E hS.eD hc
  refine ⟨1, one_ne_zero, fun a _ ↦ ?_⟩
  have hup : E.upA a = ![a 1, a 2, y] := by
    funext k; fin_cases k <;> simp [ExitData.upA, hy a]
  refine ⟨fun i j ↦ eval ![a 1, a 2, y] (pderiv 2 (kapP R y i j)), ?_, fun h i j ↦ ?_⟩
  swap
  · rw [hup]; exact congrFun (congrFun h i) j
  have hα := hS.ord.1
  have hT' : PairTower (trAt (loPt (a 0) (a 1) (a 2) y) R) (trAt (loPt (a 1) (a 2) y y) R) := by
    have e0 : eval (fun v ↦ (![a 0, a 1, a 2, y, y] : Fin 5 → K) (O2Thm12Pair.lvLo v)) R = 0 := by
      rw [← loPt_eq]; exact eval_loPt_of_typeAlpha hα _ _ _ _
    have e1 : eval (fun v ↦ (![a 0, a 1, a 2, y, y] : Fin 5 → K) (O2Thm12Pair.lvUp v)) R = 0 := by
      rw [← loPt_eq_up]; exact eval_loPt_of_typeAlpha hα _ _ _ _
    have h := pairTower_of_frame hS.ma hS.ga _ e0 e1
    rwa [← loPt_eq, ← loPt_eq_up] at h
  have h1 : ∀ b : Fin 3 → K, homogeneousComponent 1 (trAt (loPt (b 0) (b 1) (b 2) y) R) = 0 := by
    intro b
    rw [homogeneousComponent_one_trAt hS.ma]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [eval_pderiv_loPt E b y v]
    have := hy b
    rw [ExitData.exitAt] at this
    have hb := hD0 b
    have : y * eval b E.eD + eval b E.eN = 0 := by
      rw [← this]; field_simp; ring
    rw [this, zero_mul, C_0, zero_mul]
  have hlow := lowJet_eq_kapP hS.ma hα E hc hy a (hD0 a)
  rw [lowJet, hy a] at hlow
  have hupj := lowJet_eq_kapP hS.ma hα E hc hy ![a 1, a 2, y] (hD0 _)
  rw [lowJet, hy] at hupj
  have hk : (fun i j ↦ eval ![a 1, a 2, y] (kapP R y i j)) = 0 := by
    funext i j; exact H.k0 ![a 1, a 2, y] i j
  rw [hk, s16k_bRule_zero_zero] at hupj
  refine secondPairCons_of_jets hT' (h1 a) (h1 ![a 1, a 2, y]) hlow ?_ (rem47_1 H (a 1) (a 2))
  rw [hup]
  exact hupj

/-- **`Thm57U` from Corollary 47.4** (characteristic zero). -/
theorem thm57U_of_cor47 (hC : Cor47_4 (K := K)) : Thm57U (K := K) :=
  thm57U_of_pair secondPairR hC

end Pair

end

end IntegrableSystems.CubeType.O2ConjS1
