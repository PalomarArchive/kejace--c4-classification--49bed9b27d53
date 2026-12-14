module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Lemma651

/-!
# S1.8, constant exit: Remark 47.1 at the rule (O2F-86h)

Tickets `docs/formalization/o2-conjS-S18-tickets.md` §4 (86h). Jet tower
`docs/conjectures/o2-jet-tower.md` Remark 47.1, Theorem 86.6 (last step); review
`o2-jet-tower-review-63-70.md` note 7 (`K̃` does not depend on `a₂`).

* **`rem47_1c_of`** (char 0): `LowNF → Rem47_1c`. With a constant exit `y*`, `K′ = 0` and
  `C₀ ≡ 0` give `K ≡ 0`.

Proof. Write `F_{vs}(b) = ∂_s∂_vR(b₀; b₁³; b₂³; y*)` (`v ∈ {1, 2}`, `s ∈ {4, 5}`): by `LowNF` these
are the coefficients `κ` of the lower rule. `∂_{b₂}` acts as `ν = ∂₄ + ∂₅ + ∂₆`.
1. The row sums `Σ_s ∂_s∂_vR` vanish at every generic level point (`bRule`), so
   `0 = ∂²_{b₂}(row sum) = 6·∂₄∂₅∂₆∂_vR` on the level points, and `∂²_{b₂}F_{vs} = 2·∂₄∂₅∂₆∂_vR = 0`:
   `F_{vs}` is affine in `b₂` (this is "`K̃` does not depend on `a₂`").
2. `K′ = 0`: `F_{vs}(b₀, b₁, y*) = 0`.
3. `C₀ ≡ 0`: all third derivatives without `X₇` vanish at `(b₀; b₁³; (y*)³; y*)`, so
   `∂_{b₂}F_{vs}(b₀, b₁, y*) = 0`.
Hence `F_{vs} ≡ 0`, `κ = 0`, and the lower 2-jet is `X₇·λ`.

The only open input is `LowNF` (O2F-83d).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower O2Thm5Segre
open O2Thm12Pair

noncomputable section

variable {K : Type*} [Field K]

/-! ## Taylor coefficients of a translate -/

private theorem trAt_eq_aeval86h {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (x₀ : Fin 8 → K) :
    trAt x₀ R = aeval (fun v ↦ X v + C (x₀ v)) R := by
  conv_rhs => rw [← Multiaffine.polynomial_recover R hR]
  simp [trAt, cubePull, Multiaffine.polynomial, Multiaffine.recover, map_sum, map_prod]

private theorem pderiv_aeval_shift86h (x : Fin 8 → K) (u : Fin 8) (p : MvPolynomial (Fin 8) K) :
    pderiv u (aeval (fun i ↦ (X i + C (x i) : MvPolynomial (Fin 8) K)) p) =
      aeval (fun i ↦ (X i + C (x i) : MvPolynomial (Fin 8) K)) (pderiv u p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n ih =>
    simp only [map_mul, pderiv_mul, ih, aeval_X, map_add]
    by_cases hn : n = u
    · subst hn; simp
    · simp [pderiv_X_of_ne hn, Pi.single_apply, Ne.symm hn]

private theorem eval_zero_aeval_shift86h (x : Fin 8 → K) (p : MvPolynomial (Fin 8) K) :
    eval (0 : Fin 8 → K) (aeval (fun i ↦ (X i + C (x i) : MvPolynomial (Fin 8) K)) p) =
      eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n ih =>
    simp only [map_mul, aeval_X, map_add, eval_X, eval_C, Pi.zero_apply, zero_add]
    rw [ih]

private theorem eval_zero_d2 (u v : Fin 8) (T : MvPolynomial (Fin 8) K) :
    eval (0 : Fin 8 → K) (pderiv u (pderiv v T)) =
      eval (0 : Fin 8 → K) (pderiv u (pderiv v (homogeneousComponent 2 T))) := by
  simp only [eval_zero, constantCoeff_eq, coeff_pderiv, coeff_homogeneousComponent]
  rw [if_pos]
  simp [map_add]

private theorem eval_zero_d3 (u v w : Fin 8) (T : MvPolynomial (Fin 8) K) :
    eval (0 : Fin 8 → K) (pderiv u (pderiv v (pderiv w T))) =
      eval (0 : Fin 8 → K) (pderiv u (pderiv v (pderiv w (homogeneousComponent 3 T)))) := by
  simp only [eval_zero, constantCoeff_eq, coeff_pderiv, coeff_homogeneousComponent]
  rw [if_pos]
  simp [map_add]

/-- Second derivatives at `x` are read off the 2-jet at `x`. -/
theorem eval_dd_eq_jet2 {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (x : Fin 8 → K)
    (u v : Fin 8) : eval x (pderiv u (pderiv v R)) =
      eval (0 : Fin 8 → K) (pderiv u (pderiv v (homogeneousComponent 2 (trAt x R)))) := by
  rw [← eval_zero_d2, trAt_eq_aeval86h hR, pderiv_aeval_shift86h, pderiv_aeval_shift86h,
    eval_zero_aeval_shift86h]

/-- Third derivatives at `x` are read off the 3-jet at `x`. -/
theorem eval_ddd_eq_jet3 {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (x : Fin 8 → K)
    (u v w : Fin 8) : eval x (pderiv u (pderiv v (pderiv w R))) =
      eval (0 : Fin 8 → K)
        (pderiv u (pderiv v (pderiv w (homogeneousComponent 3 (trAt x R))))) := by
  rw [← eval_zero_d3, trAt_eq_aeval86h hR, pderiv_aeval_shift86h, pderiv_aeval_shift86h,
    pderiv_aeval_shift86h, eval_zero_aeval_shift86h]

/-! ## The level restriction with a fixed top -/

/-- `X₀ ↦ b₀`, `X₁, X₂, X₃ ↦ b₁`, `X₄, X₅, X₆ ↦ b₂`, `X₇ ↦ y`. -/
def lyV (y : K) : Fin 8 → MvPolynomial (Fin 3) K := ![X 0, X 1, X 1, X 1, X 2, X 2, X 2, C y]

/-- Restriction of `f` to the level points `(b₀; b₁³; b₂³; y)`, as a polynomial in `b`. -/
def lyR (y : K) (f : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 3) K := aeval (lyV y) f

private theorem eval_aeval86h {σ τ : Type*} (x : τ → K) (s : σ → MvPolynomial τ K)
    (p : MvPolynomial σ K) : eval x (aeval s p) = eval (fun i ↦ eval x (s i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n ih => simp only [map_mul, aeval_X, eval_X, ih]

theorem eval_lyR (y : K) (f : MvPolynomial (Fin 8) K) (b : Fin 3 → K) :
    eval b (lyR y f) = eval (loPt (b 0) (b 1) (b 2) y) f := by
  unfold lyR
  rw [eval_aeval86h]
  have e : (fun i ↦ eval b (lyV y i)) = loPt (b 0) (b 1) (b 2) y := by
    funext i; fin_cases i <;> simp [lyV, loPt]
  rw [e]

/-- `ν = ∂₄ + ∂₅ + ∂₆`. -/
def nuD (f : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  pderiv 4 f + pderiv 5 f + pderiv 6 f

/-- The chain rule: `∂_{b₂}` of the level restriction is the restriction of `ν`. -/
theorem pderiv_two_lyR (y : K) (f : MvPolynomial (Fin 8) K) :
    pderiv 2 (lyR y f) = lyR y (nuD f) := by
  unfold nuD lyR
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p n ih =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, ih, map_add, pderiv_X,
      Pi.single_apply]
    fin_cases n <;> simp [lyV, pderiv_X] <;> ring

/-! ## Generic vanishing -/

theorem eq_zero_of_generic3 [Infinite K] {f g : MvPolynomial (Fin 3) K} (hg : g ≠ 0)
    (h : ∀ a, eval a g ≠ 0 → eval a f = 0) : f = 0 := by
  have : g * f = 0 := MvPolynomial.funext fun a ↦ by
    by_cases ha : eval a g = 0
    · simp [ha]
    · simp [h a ha]
  exact (mul_eq_zero.mp this).resolve_left hg

/-- Vanishing at the generic upper points `(a₁, a₂, y)` gives vanishing on the plane `b₂ = y`. -/
theorem up_of_generic3 [Infinite K] {f g : MvPolynomial (Fin 3) K} (y : K) (hg : g ≠ 0)
    (h : ∀ a : Fin 3 → K, eval a g ≠ 0 → eval ![a 1, a 2, y] f = 0) (b₀ b₁ : K) :
    eval ![b₀, b₁, y] f = 0 := by
  set f' : MvPolynomial (Fin 3) K := aeval ![X 1, X 2, C y] f
  have hf' : ∀ a : Fin 3 → K, eval a f' = eval ![a 1, a 2, y] f := by
    intro a
    rw [eval_aeval86h]
    have e : (fun i ↦ eval a ((![X 1, X 2, C y] : Fin 3 → MvPolynomial (Fin 3) K) i)) =
        ![a 1, a 2, y] := by
      funext i; fin_cases i <;> simp
    rw [e]
  have h0 := eq_zero_of_generic3 hg (fun a ha ↦ by rw [hf']; exact h a ha)
  have := hf' ![0, b₀, b₁]
  rw [h0, map_zero] at this
  simpa using this.symm

/-! ## The third `ν`-derivatives of a multiaffine polynomial -/

private theorem pderiv_comm86h {σ : Type*} (i j : σ) (p : MvPolynomial σ K) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n h =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, pderiv_X, h, Pi.single_apply]
    split_ifs <;> simp only [pderiv_one, map_zero, mul_zero, add_zero, mul_one] <;> ring

private theorem pderiv_pderiv_self_of_aff86h {v : Fin 8} {F : MvPolynomial (Fin 8) K}
    (h : Aff v F) : pderiv v (pderiv v F) = 0 :=
  pderiv_eq_zero_of_notMem_vars h.eq.2

/-- `ν³q = 6·∂₄∂₅∂₆q` and `ν²∂_sq = 2·∂₄∂₅∂₆q` (`s = 4, 5`) for `q` affine in `X₄, X₅, X₆`. -/
theorem nu_table {q : MvPolynomial (Fin 8) K} (h4 : Aff 4 q) (h5 : Aff 5 q) (h6 : Aff 6 q) :
    nuD (nuD (nuD q)) = 6 * pderiv 4 (pderiv 5 (pderiv 6 q)) ∧
      nuD (nuD (pderiv 4 q)) = 2 * pderiv 4 (pderiv 5 (pderiv 6 q)) ∧
      nuD (nuD (pderiv 5 q)) = 2 * pderiv 4 (pderiv 5 (pderiv 6 q)) := by
  have hA : ∀ v : Fin 8, v ∈ ({4, 5, 6} : Finset (Fin 8)) → Aff v q := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    exacts [h4, h5, h6]
  have z1 : ∀ v ∈ ({4, 5, 6} : Finset (Fin 8)), pderiv v (pderiv v q) = 0 := fun v hv ↦
    pderiv_pderiv_self_of_aff86h (hA v hv)
  have z2 : ∀ v ∈ ({4, 5, 6} : Finset (Fin 8)), ∀ w, pderiv v (pderiv v (pderiv w q)) = 0 :=
    fun v hv w ↦ pderiv_pderiv_self_of_aff86h (aff_pderiv w (hA v hv))
  set T := pderiv 4 (pderiv 5 (pderiv 6 q)) with hT
  have m4 : (4 : Fin 8) ∈ ({4, 5, 6} : Finset (Fin 8)) := by decide
  have m5 : (5 : Fin 8) ∈ ({4, 5, 6} : Finset (Fin 8)) := by decide
  have m6 : (6 : Fin 8) ∈ ({4, 5, 6} : Finset (Fin 8)) := by decide
  have t444 : pderiv 4 (pderiv 4 (pderiv 4 q)) = 0 := z2 4 m4 4
  have t445 : pderiv 4 (pderiv 4 (pderiv 5 q)) = 0 := z2 4 m4 5
  have t446 : pderiv 4 (pderiv 4 (pderiv 6 q)) = 0 := z2 4 m4 6
  have t454 : pderiv 4 (pderiv 5 (pderiv 4 q)) = 0 := by rw [pderiv_comm86h 5 4, z2 4 m4 5]
  have t455 : pderiv 4 (pderiv 5 (pderiv 5 q)) = 0 := by rw [z1 5 m5, map_zero]
  have t456 : pderiv 4 (pderiv 5 (pderiv 6 q)) = T := rfl
  have t464 : pderiv 4 (pderiv 6 (pderiv 4 q)) = 0 := by rw [pderiv_comm86h 6 4, z2 4 m4 6]
  have t465 : pderiv 4 (pderiv 6 (pderiv 5 q)) = T := by rw [pderiv_comm86h 6 5]
  have t466 : pderiv 4 (pderiv 6 (pderiv 6 q)) = 0 := by rw [z1 6 m6, map_zero]
  have t544 : pderiv 5 (pderiv 4 (pderiv 4 q)) = 0 := by rw [z1 4 m4, map_zero]
  have t545 : pderiv 5 (pderiv 4 (pderiv 5 q)) = 0 := by rw [pderiv_comm86h 4 5, z2 5 m5 4]
  have t546 : pderiv 5 (pderiv 4 (pderiv 6 q)) = T := by rw [pderiv_comm86h 5 4]
  have t554 : pderiv 5 (pderiv 5 (pderiv 4 q)) = 0 := z2 5 m5 4
  have t555 : pderiv 5 (pderiv 5 (pderiv 5 q)) = 0 := z2 5 m5 5
  have t556 : pderiv 5 (pderiv 5 (pderiv 6 q)) = 0 := z2 5 m5 6
  have t564 : pderiv 5 (pderiv 6 (pderiv 4 q)) = T := by
    rw [pderiv_comm86h 6 4, pderiv_comm86h 5 4]
  have t565 : pderiv 5 (pderiv 6 (pderiv 5 q)) = 0 := by rw [pderiv_comm86h 6 5, z2 5 m5 6]
  have t566 : pderiv 5 (pderiv 6 (pderiv 6 q)) = 0 := by rw [z1 6 m6, map_zero]
  have t644 : pderiv 6 (pderiv 4 (pderiv 4 q)) = 0 := by rw [z1 4 m4, map_zero]
  have t645 : pderiv 6 (pderiv 4 (pderiv 5 q)) = T := by
    rw [pderiv_comm86h 6 4, pderiv_comm86h 6 5]
  have t646 : pderiv 6 (pderiv 4 (pderiv 6 q)) = 0 := by rw [pderiv_comm86h 4 6, z2 6 m6 4]
  have t654 : pderiv 6 (pderiv 5 (pderiv 4 q)) = T := by
    rw [pderiv_comm86h 6 5, pderiv_comm86h 6 4, pderiv_comm86h 5 4]
  have t655 : pderiv 6 (pderiv 5 (pderiv 5 q)) = 0 := by rw [z1 5 m5, map_zero]
  have t656 : pderiv 6 (pderiv 5 (pderiv 6 q)) = 0 := by rw [pderiv_comm86h 5 6, z2 6 m6 5]
  have t664 : pderiv 6 (pderiv 6 (pderiv 4 q)) = 0 := z2 6 m6 4
  have t665 : pderiv 6 (pderiv 6 (pderiv 5 q)) = 0 := z2 6 m6 5
  have t666 : pderiv 6 (pderiv 6 (pderiv 6 q)) = 0 := z2 6 m6 6
  have s44 : pderiv 4 (pderiv 4 q) = 0 := z1 4 m4
  have s55 : pderiv 5 (pderiv 5 q) = 0 := z1 5 m5
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [nuD, map_add, t444, t445, t446, t454, t455, t456, t464, t465, t466, t544, t545,
      t546, t554, t555, t556, t564, t565, t566, t644, t645, t646, t654, t655, t656, t664, t665,
      t666, s44, s55, map_zero, add_zero, zero_add]
    ring

/-! ## The constant exit -/

open scoped Classical in
/-- The constant exit value (for `mobDet m = 0`, `(m₀, m₁) ≠ 0`). -/
private def ystar86h (m : Fin 4 → K) : K := if m 1 ≠ 0 then -m 3 / m 1 else -m 2 / m 0

private theorem psiV_eq_ystar86h {m : Fin 4 → K} (hd : mobDet m = 0) (hm : m 0 ≠ 0 ∨ m 1 ≠ 0)
    {u : K} (hu : m 0 + m 1 * u ≠ 0) : psiV m u = ystar86h m := by
  classical
  unfold psiV ystar86h mobDet at *
  by_cases h1 : m 1 ≠ 0
  · rw [if_pos h1, div_eq_div_iff hu h1]
    linear_combination hd
  · push Not at h1
    have h0 : m 0 ≠ 0 := hm.resolve_right (not_not.mpr h1)
    rw [if_neg (not_not.mpr h1), div_eq_div_iff hu h0]
    have h3 : m 3 = 0 := by
      rw [h1] at hd
      have : m 0 * m 3 = 0 := by linear_combination hd
      exact (mul_eq_zero.mp this).resolve_left h0
    rw [h1, h3]; ring

theorem dpsi_of_mobDet {m : Fin 4 → K} (hd : mobDet m = 0) (u : K) : dpsi m u = 0 := by
  unfold dpsi
  rw [show m 1 * m 2 - m 0 * m 3 = -mobDet m by unfold mobDet; ring, hd]
  simp

theorem linPsi_ne_zero86 {m : Fin 4 → K} (hm : m 0 ≠ 0 ∨ m 1 ≠ 0) (i : Fin 3) :
    (C (m 0) + C (m 1) * X i : MvPolynomial (Fin 3) K) ≠ 0 := by
  intro h
  have h0 := congrArg (eval (fun _ ↦ (0 : K))) h
  have h1 := congrArg (eval (fun _ ↦ (1 : K))) h
  simp at h0 h1
  rcases hm with hm | hm
  · exact hm h0
  · rw [h0, zero_add] at h1; exact hm h1

/-- The second derivatives `∂_s∂_v` (`v ∈ {1, 2}`, `s ∈ {4, 5, 6}`) of the normal form with
`ε = 0` at the origin. -/
theorem bRule0_dd (l : Fin 4 → K) (κ : Fin 2 → Fin 2 → K) :
    eval (0 : Fin 8 → K) (pderiv 4 (pderiv 1 (bRule l ![0, 0, 0] κ))) = κ 0 0 ∧
    eval (0 : Fin 8 → K) (pderiv 5 (pderiv 1 (bRule l ![0, 0, 0] κ))) = κ 0 1 ∧
    eval (0 : Fin 8 → K) (pderiv 6 (pderiv 1 (bRule l ![0, 0, 0] κ))) = -κ 0 0 - κ 0 1 ∧
    eval (0 : Fin 8 → K) (pderiv 4 (pderiv 2 (bRule l ![0, 0, 0] κ))) = κ 1 0 ∧
    eval (0 : Fin 8 → K) (pderiv 5 (pderiv 2 (bRule l ![0, 0, 0] κ))) = κ 1 1 ∧
    eval (0 : Fin 8 → K) (pderiv 6 (pderiv 2 (bRule l ![0, 0, 0] κ))) = -κ 1 0 - κ 1 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp [bRule, pderiv_X, Pi.single_apply]
    try ring

private theorem pderiv_X7_mul {w : Fin 8} (hw : w ≠ 7) (p : MvPolynomial (Fin 8) K) :
    pderiv w (X 7 * p) = X 7 * pderiv w p := by
  rw [pderiv_mul, pderiv_X_of_ne (Ne.symm hw)]; simp

/-- **O2F-86h. Remark 47.1 at the rule** (char 0, from `LowNF`). -/
theorem rem47_1c_of [CharZero K] (hLow : LowNF (K := K)) : Rem47_1c (K := K) := by
  intro R E m S hd hKp hC0
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨hm, -⟩ := S.psi
  set y := ystar86h m with hy
  have hpsi : ∀ u, m 0 + m 1 * u ≠ 0 → psiV m u = y := fun u hu ↦ psiV_eq_ystar86h hd hm hu
  have hA : ∀ i, Aff i R := fun i ↦ aff_of_degreeOf_le (S.ma i)
  set lin1 : MvPolynomial (Fin 3) K := C (m 0) + C (m 1) * X 1
  set lin2 : MvPolynomial (Fin 3) K := C (m 0) + C (m 1) * X 2
  have hl1 : lin1 ≠ 0 := linPsi_ne_zero86 hm 1
  have hl2 : lin2 ≠ 0 := linPsi_ne_zero86 hm 2
  have ev1 : ∀ a : Fin 3 → K, eval a lin1 = m 0 + m 1 * a 1 := fun a ↦ by simp [lin1]
  have ev2 : ∀ a : Fin 3 → K, eval a lin2 = m 0 + m 1 * a 2 := fun a ↦ by simp [lin2]
  -- the lower normal form at a generic level point
  have low : ∀ a : Fin 3 → K, eval a lin1 ≠ 0 →
      ∃ κ, homogeneousComponent 2 (trAt (loPt (a 0) (a 1) (a 2) y) R) =
        bRule (E.lamAt a) ![0, 0, 0] κ := by
    intro a ha
    rw [ev1] at ha
    obtain ⟨κ, hκ⟩ := hLow R E m S a ha
    rw [hpsi _ ha, dpsi_of_mobDet hd] at hκ
    exact ⟨κ, hκ⟩
  -- `K′ = 0` and `C₀ ≡ 0` at the generic upper point
  obtain ⟨gK, hgK, hK⟩ := hKp
  obtain ⟨gC, hgC, hC⟩ := hC0
  have up2 : ∀ a : Fin 3 → K, eval a (gK * lin1 * lin2) ≠ 0 →
      homogeneousComponent 2 (trAt (loPt (a 1) (a 2) y y) R) = 0 := by
    intro a ha
    simp only [map_mul, ne_eq, mul_eq_zero, not_or] at ha
    obtain ⟨⟨h1, h2⟩, h3⟩ := ha
    have := hK a h1
    rw [ev1] at h2; rw [ev2] at h3
    simpa [jet, upPt3, hpsi _ h2, hpsi _ h3] using this
  have up3 : ∀ a : Fin 3 → K, eval a (gC * lin1 * lin2) ≠ 0 →
      homogeneousComponent 3 (trAt (loPt (a 1) (a 2) y y) R) =
        X 7 * pderiv 7 (homogeneousComponent 3 (trAt (loPt (a 1) (a 2) y y) R)) := by
    intro a ha
    simp only [map_mul, ne_eq, mul_eq_zero, not_or] at ha
    obtain ⟨⟨h1, h2⟩, h3⟩ := ha
    have := hC a h1
    rw [ev1] at h2; rw [ev2] at h3
    simpa [jet, upPt3, hpsi _ h2, hpsi _ h3] using this
  -- the coefficient polynomials vanish
  have key : ∀ v : Fin 8, (v = 1 ∨ v = 2) → ∀ s : Fin 8, (s = 4 ∨ s = 5) →
      ∀ b : Fin 3 → K, eval b (lyR y (pderiv s (pderiv v R))) = 0 := by
    intro v hv s hs b
    have hv7 : v ≠ 7 := by rcases hv with rfl | rfl <;> decide
    have hs7 : s ≠ 7 := by rcases hs with rfl | rfl <;> decide
    set q := pderiv v R with hq
    have hq4 : Aff 4 q := aff_pderiv v (hA 4)
    have hq5 : Aff 5 q := aff_pderiv v (hA 5)
    have hq6 : Aff 6 q := aff_pderiv v (hA 6)
    obtain ⟨t3, t4, t5⟩ := nu_table hq4 hq5 hq6
    -- the row sum vanishes
    have hG : lyR y (nuD q) = 0 := by
      refine eq_zero_of_generic3 hl1 fun a ha ↦ ?_
      obtain ⟨κ, hκ⟩ := low a ha
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := bRule0_dd (E.lamAt a) κ
      rw [eval_lyR, nuD, map_add, map_add, hq, eval_dd_eq_jet2 S.ma, eval_dd_eq_jet2 S.ma,
        eval_dd_eq_jet2 S.ma, hκ]
      rcases hv with rfl | rfl
      · rw [e1, e2, e3]; ring
      · rw [e4, e5, e6]; ring
    have hT : lyR y (pderiv 4 (pderiv 5 (pderiv 6 q))) = 0 := by
      have e := congrArg (fun f ↦ pderiv 2 (pderiv 2 f)) hG
      simp only [pderiv_two_lyR, t3, map_zero] at e
      unfold lyR at e
      rw [map_mul, map_ofNat] at e
      have h6 : (6 : MvPolynomial (Fin 3) K) ≠ 0 := by
        rw [show (6 : MvPolynomial (Fin 3) K) = C 6 from rfl]
        exact (C_ne_zero).mpr (by norm_num)
      exact (mul_eq_zero.mp e).resolve_left h6
    set F := lyR y (pderiv s q) with hF
    have hF2 : pderiv 2 (pderiv 2 F) = 0 := by
      rw [hF, pderiv_two_lyR, pderiv_two_lyR]
      rcases hs with rfl | rfl
      · rw [t4]; unfold lyR at hT ⊢; rw [map_mul, hT, mul_zero]
      · rw [t5]; unfold lyR at hT ⊢; rw [map_mul, hT, mul_zero]
    have hdeg : F.degreeOf 2 ≤ 1 := degreeOf_le_one_of_pderiv_pderiv 2 hF2
    obtain ⟨hFe, hF1v⟩ := (aff_of_degreeOf_le hdeg).eq
    -- values on the plane `b₂ = y`
    have v0 : ∀ b₀ b₁, eval ![b₀, b₁, y] F = 0 := by
      refine up_of_generic3 y (mul_ne_zero (mul_ne_zero hgK hl1) hl2) fun a ha ↦ ?_
      rw [hF, eval_lyR, hq, eval_dd_eq_jet2 S.ma]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [up2 a ha]; simp
    have v1 : ∀ b₀ b₁, eval ![b₀, b₁, y] (pderiv 2 F) = 0 := by
      refine up_of_generic3 y (mul_ne_zero (mul_ne_zero hgC hl1) hl2) fun a ha ↦ ?_
      rw [hF, pderiv_two_lyR, eval_lyR, nuD, map_add, map_add, hq, eval_ddd_eq_jet3 S.ma,
        eval_ddd_eq_jet3 S.ma, eval_ddd_eq_jet3 S.ma]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [up3 a ha]
      simp only [pderiv_X7_mul hv7, pderiv_X7_mul hs7, pderiv_X7_mul (show (4 : Fin 8) ≠ 7 by decide),
        pderiv_X7_mul (show (5 : Fin 8) ≠ 7 by decide),
        pderiv_X7_mul (show (6 : Fin 8) ≠ 7 by decide)]
      simp
    -- affine in `b₂`
    have hfree : ∀ p : MvPolynomial (Fin 3) K, (2 : Fin 3) ∉ p.vars →
        eval b p = eval ![b 0, b 1, y] p := by
      intro p hp
      show eval₂ (RingHom.id K) b p = eval₂ (RingHom.id K) ![b 0, b 1, y] p
      refine eval₂_congr (f := RingHom.id K) (p := p) b _ ?_
      intro i c hi hc
      fin_cases i
      · rfl
      · rfl
      · exact absurd ((mem_vars_iff_mem_support _).mpr ⟨c, mem_support_iff.mpr hc, hi⟩) hp
    have hz : (2 : Fin 3) ∉ (zs 2 F).vars := notMem_vars_zs_self 2 F
    have e0 := v0 (b 0) (b 1)
    have e1 := v1 (b 0) (b 1)
    rw [hFe] at e0 ⊢
    simp only [map_add, map_mul, eval_X] at e0 ⊢
    rw [hfree _ hF1v, hfree _ hz, e1]
    rw [e1] at e0
    simpa using e0
  -- conclusion
  refine ⟨lin1, hl1, fun a ha ↦ ?_⟩
  obtain ⟨κ, hκ⟩ := low a ha
  have ha' : m 0 + m 1 * a 1 ≠ 0 := by rwa [ev1] at ha
  obtain ⟨e1, e2, -, e4, e5, -⟩ := bRule0_dd (E.lamAt a) κ
  have cκ : ∀ v s, (v = 1 ∨ v = 2) → (s = 4 ∨ s = 5) →
      eval (0 : Fin 8 → K) (pderiv s (pderiv v (bRule (E.lamAt a) ![0, 0, 0] κ))) = 0 := by
    intro v s hv hs
    rw [← hκ, ← eval_dd_eq_jet2 S.ma, ← key v hv s hs a, eval_lyR]
  have k00 := cκ 1 4 (Or.inl rfl) (Or.inl rfl)
  have k01 := cκ 1 5 (Or.inl rfl) (Or.inr rfl)
  have k10 := cκ 2 4 (Or.inr rfl) (Or.inl rfl)
  have k11 := cκ 2 5 (Or.inr rfl) (Or.inr rfl)
  rw [e1] at k00; rw [e2] at k01; rw [e4] at k10; rw [e5] at k11
  show homogeneousComponent 2 (trAt (loPt (a 0) (a 1) (a 2) (psiV m (a 1))) R) = _
  rw [hpsi _ ha', hκ]
  simp [bRule, lamF, k00, k01, k10, k11]

end

end IntegrableSystems.CubeType.O2ConjS1
