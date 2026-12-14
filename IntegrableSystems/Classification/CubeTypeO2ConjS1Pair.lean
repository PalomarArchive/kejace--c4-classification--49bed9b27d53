module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1ExitData
public import IntegrableSystems.Classification.CubeTypeO2ConjSLead
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Exit

/-!
# S1 sub-case (B): the Hessian normal form at `Φ` and the first pair (O2F-70, O2F-71)

Tickets `docs/formalization/o2-conjS-tickets.md` §7 (O2F-70, O2F-71); jet tower
`docs/conjectures/o2-jet-tower.md` end of §40 (normal form of the (B) blow-up rules) and §24 (B).

For exit data `E` of a multiaffine rule `R` of type (α), `e(a) = −eN(a)/eD(a)` (`ExitData.exitAt`)
is the exit at a point `a` with `eD(a) ≠ 0`, and `ε = ∇e(a)` (`ExitData.exitGrad`,
`−(∂ᵢeN + e·∂ᵢeD)(a)/eD(a)`).

* `shiftAlg`, `pderiv_shiftAlg`, `eval_shiftAlg`, `trAt_eq_shiftAlg`: translation commutes with `∂`.
* `homogeneousComponent_polyMA`, `sqc_empty`, `sqc_single`, `sqc_pair`: the Taylor coefficients of a
  multiaffine polynomial at `0` (degree ≤ 2).
* `core_quadratic`: the pure linear algebra of the row relations `H·t = λ_v·(Z-form)`.
* **`hess_eq_bRule`** (O2F-70, characteristic zero): for `eD(a) ≠ 0`, the translate of `R` to the
  level point `(a, e(a))` has vanishing components of degree `< 2`, and its quadratic part is
  `bRule (eD(a)·λ_v(a))_{v = 1,2,4,5} (∇e(a)) κ` for some `κ` (the `λ_v` satisfy
  `λ₃ = −λ₁ − λ₂`, `λ₆ = −λ₄ − λ₅`, `λ₀ = λ₇ = 0`, `lam_three`, `lam_six`).
* **`firstPair_cons_at`, `firstPair_cons`, `firstPair_cons_bRule`** (O2F-71): the quadratic parts of
  the lower translate (at `a`) and the upper translate (at `a′ = (a₁, a₂, e(a))`) form a pair in
  cleared form (`PairCons`) for generic `a`. The lower and upper level points are exactly those of
  `pairTower_of_frame` (`R(β_lo) = R(β_up) = 0` holds for every `β` of type (α)), and
  `pairTower_leading` (O2F-25) with `m = n = 2` gives `PairCons`.
  The hypothesis `hup : aeval E.upPt E.eD ≠ 0` says that the upper exit is finite; when it fails
  the pair is not available in this form.

Not claimed: any classification of the pairs (Thm 48.2, 55.1) and the second pair.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTower

noncomputable section

variable {K : Type*} [Field K]

/-- The translation `X ↦ X + p` as an algebra homomorphism. -/
def shiftAlg (p : Fin 8 → K) : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 8) K :=
  aeval fun v ↦ X v + C (p v)

theorem shiftAlg_X (p : Fin 8 → K) (j : Fin 8) : shiftAlg p (X j) = X j + C (p j) := by
  simp [shiftAlg]

theorem pderiv_shiftAlg (p : Fin 8 → K) (u : Fin 8) (R : MvPolynomial (Fin 8) K) :
    pderiv u (shiftAlg p R) = shiftAlg p (pderiv u R) := by
  induction R using MvPolynomial.induction_on with
  | C a => simp [shiftAlg]
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | mul_X f j hf =>
    have h1 : pderiv u (f * X j) = pderiv u f * X j + f * (if u = j then 1 else 0) := by
      rw [pderiv_mul, pderiv_X]; by_cases h : u = j <;> simp [h] <;> ring
    rw [h1, map_mul, shiftAlg_X, pderiv_mul, hf]
    simp only [map_add, map_mul, shiftAlg_X, pderiv_X, pderiv_C]
    by_cases h : u = j
    · subst h; simp [shiftAlg_X]
    · simp [h, Pi.single_apply, Ne.symm h]

theorem eval_shiftAlg (p x : Fin 8 → K) (R : MvPolynomial (Fin 8) K) :
    eval x (shiftAlg p R) = eval (fun v ↦ x v + p v) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp [shiftAlg]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
  | mul_X f j hf => rw [map_mul, map_mul, hf, shiftAlg_X, map_add, eval_X, eval_C, map_mul, eval_X]

theorem trAt_eq_shiftAlg [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (p : Fin 8 → K) :
    trAt p R = shiftAlg p R := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [eval_trAt hR, eval_shiftAlg]

/-! ## Homogeneous components of a multiaffine polynomial -/

/-- The squarefree coefficient of a support. -/
def sqc (Q : MvPolynomial (Fin 8) K) (S : Finset (Fin 8)) : K :=
  Q.coeff (Multiaffine.squarefreeExponent S)

theorem homogeneousComponent_polyMA {Q : MvPolynomial (Fin 8) K} (hQ : PolyMA Q) (k : ℕ) :
    homogeneousComponent k Q =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 8) ↦ S.card = k),
        C (sqc Q S) * ∏ v ∈ S, X v := by
  conv_lhs => rw [← Multiaffine.polynomial_recover Q hQ]
  unfold Multiaffine.polynomial
  rw [map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hh : (C (Multiaffine.recover Q S) * ∏ v ∈ S, X v : MvPolynomial (Fin 8) K).IsHomogeneous S.card := by
    have h1 := (isHomogeneous_C (Fin 8) (Multiaffine.recover Q S)).mul
      (IsHomogeneous.prod S (fun v ↦ (X v : MvPolynomial (Fin 8) K)) (fun _ ↦ 1)
        fun v _ ↦ isHomogeneous_X K v)
    simpa using h1
  rw [homogeneousComponent_of_mem hh]
  by_cases hk : S.card = k
  · rw [if_pos hk, if_pos hk.symm]; rfl
  · rw [if_neg hk, if_neg (Ne.symm hk)]

theorem eval_zero_eq_coeff (q : MvPolynomial (Fin 8) K) : eval 0 q = q.coeff 0 := by
  rw [eval_zero]; rfl

theorem sqc_empty (Q : MvPolynomial (Fin 8) K) : sqc Q ∅ = eval 0 Q := by
  rw [eval_zero_eq_coeff, sqc]
  have : Multiaffine.squarefreeExponent (∅ : Finset (Fin 8)) = 0 := by
    ext w; simp [Multiaffine.squarefreeExponent_apply]
  rw [this]

theorem sqc_single (Q : MvPolynomial (Fin 8) K) (v : Fin 8) : sqc Q {v} = eval 0 (pderiv v Q) := by
  rw [eval_zero_eq_coeff, coeff_pderiv, sqc]
  simp only [Finsupp.coe_zero, Pi.zero_apply, zero_add, Nat.cast_zero, mul_one]
  congr 1
  ext w; simp [Multiaffine.squarefreeExponent_apply, Finsupp.single_apply, eq_comm]

theorem sqc_pair (Q : MvPolynomial (Fin 8) K) {u v : Fin 8} (huv : u ≠ v) :
    sqc Q {u, v} = eval 0 (pderiv u (pderiv v Q)) := by
  rw [eval_zero_eq_coeff, coeff_pderiv, coeff_pderiv, sqc]
  have e : Multiaffine.squarefreeExponent ({u, v} : Finset (Fin 8)) =
      0 + Finsupp.single u 1 + Finsupp.single v 1 := by
    ext w
    by_cases h1 : w = u
    · subst h1; simp [Multiaffine.squarefreeExponent_apply, Finsupp.single_apply, huv, Ne.symm huv]
    · by_cases h2 : w = v
      · subst h2; simp [Multiaffine.squarefreeExponent_apply, Finsupp.single_apply, huv, Ne.symm huv]
      · simp [Multiaffine.squarefreeExponent_apply, Finsupp.single_apply, h1, h2]
  rw [e]
  simp [Finsupp.single_apply, huv]

theorem core_quadratic [CharZero K] (h : Fin 8 → Fin 8 → K) (hsym : ∀ u v, h u v = h v u)
    (hdiag : ∀ u, h u u = 0) (ℓ : Fin 8 → K) (c : K) (ε : Fin 3 → K) (hℓ0 : ℓ 0 = 0)
    (hℓ7 : ℓ 7 = 0) (hℓ3 : ℓ 3 = -ℓ 1 - ℓ 2) (hℓ6 : ℓ 6 = -ℓ 4 - ℓ 5)
    (hr0 : ∀ v, h v 0 = ℓ v * (-(c * ε 0)))
    (hr1 : ∀ v, h v 1 + h v 2 + h v 3 = ℓ v * (-(c * ε 1)))
    (hr2 : ∀ v, h v 4 + h v 5 + h v 6 = ℓ v * (-(c * ε 2)))
    (hr3 : ∀ v, h v 7 = ℓ v * c) :
    ∃ κ : Fin 2 → Fin 2 → K, C (h 0 1) * (X 0 * X 1) + C (h 0 2) * (X 0 * X 2) + C (h 0 3) * (X 0 * X 3) + C (h 0 4) * (X 0 * X 4) + C (h 0 5) * (X 0 * X 5) + C (h 0 6) * (X 0 * X 6) + C (h 0 7) * (X 0 * X 7) + C (h 1 2) * (X 1 * X 2) + C (h 1 3) * (X 1 * X 3) + C (h 1 4) * (X 1 * X 4) + C (h 1 5) * (X 1 * X 5) + C (h 1 6) * (X 1 * X 6) + C (h 1 7) * (X 1 * X 7) + C (h 2 3) * (X 2 * X 3) + C (h 2 4) * (X 2 * X 4) + C (h 2 5) * (X 2 * X 5) + C (h 2 6) * (X 2 * X 6) + C (h 2 7) * (X 2 * X 7) + C (h 3 4) * (X 3 * X 4) + C (h 3 5) * (X 3 * X 5) + C (h 3 6) * (X 3 * X 6) + C (h 3 7) * (X 3 * X 7) + C (h 4 5) * (X 4 * X 5) + C (h 4 6) * (X 4 * X 6) + C (h 4 7) * (X 4 * X 7) + C (h 5 6) * (X 5 * X 6) + C (h 5 7) * (X 5 * X 7) + C (h 6 7) * (X 6 * X 7) =
      bRule ![c * ℓ 1, c * ℓ 2, c * ℓ 4, c * ℓ 5] ε κ := by
  have r0 := hr0 0
  have r1 := hr1 0
  have r2 := hr2 0
  have r3 := hr3 0
  have r4 := hr0 1
  have r5 := hr1 1
  have r6 := hr2 1
  have r7 := hr3 1
  have r8 := hr0 2
  have r9 := hr1 2
  have r10 := hr2 2
  have r11 := hr3 2
  have r12 := hr0 3
  have r13 := hr1 3
  have r14 := hr2 3
  have r15 := hr3 3
  have r16 := hr0 4
  have r17 := hr1 4
  have r18 := hr2 4
  have r19 := hr3 4
  have r20 := hr0 5
  have r21 := hr1 5
  have r22 := hr2 5
  have r23 := hr3 5
  have r24 := hr0 6
  have r25 := hr1 6
  have r26 := hr2 6
  have r27 := hr3 6
  have r28 := hr0 7
  have r29 := hr1 7
  have r30 := hr2 7
  have r31 := hr3 7
  simp only [hsym 1 0, hsym 2 0, hsym 3 0, hsym 4 0, hsym 5 0, hsym 6 0, hsym 7 0, hsym 2 1, hsym 3 1, hsym 4 1, hsym 5 1, hsym 6 1, hsym 7 1, hsym 3 2, hsym 4 2, hsym 5 2, hsym 6 2, hsym 7 2, hsym 4 3, hsym 5 3, hsym 6 3, hsym 7 3, hsym 5 4, hsym 6 4, hsym 7 4, hsym 6 5, hsym 7 5, hsym 7 6, hdiag 0, hdiag 1, hdiag 2, hdiag 3, hdiag 4, hdiag 5, hdiag 6, hdiag 7, hℓ0, hℓ3, hℓ6, hℓ7] at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31
  have e01 : h 0 1 = (ℓ 1)*(-(c * ε 0)) := by
    linear_combination (1 : K) * r4
  have e02 : h 0 2 = (ℓ 2)*(-(c * ε 0)) := by
    linear_combination (1 : K) * r8
  have e03 : h 0 3 = -(ℓ 1)*(-(c * ε 0)) - (ℓ 2)*(-(c * ε 0)) := by
    linear_combination (1 : K) * r1 + (-1 : K) * r4 + (-1 : K) * r8
  have e04 : h 0 4 = (ℓ 4)*(-(c * ε 0)) := by
    linear_combination (1 : K) * r16
  have e05 : h 0 5 = (ℓ 5)*(-(c * ε 0)) := by
    linear_combination (1 : K) * r20
  have e06 : h 0 6 = -(ℓ 4)*(-(c * ε 0)) - (ℓ 5)*(-(c * ε 0)) := by
    linear_combination (1 : K) * r2 + (-1 : K) * r16 + (-1 : K) * r20
  have e07 : h 0 7 = 0 := by
    linear_combination (1 : K) * r3
  have e12 : h 1 2 = (ℓ 1)*(-(c * ε 1)) + (ℓ 2)*(-(c * ε 1)) := by
    linear_combination (1/2 : K) * r5 + (1/2 : K) * r9 + (-1/2 : K) * r13
  have e13 : h 1 3 = -(ℓ 2)*(-(c * ε 1)) := by
    linear_combination (1/2 : K) * r5 + (-1/2 : K) * r9 + (1/2 : K) * r13
  have e16 : h 1 6 = -(h 1 4) - (h 1 5) + (ℓ 1)*(-(c * ε 2)) := by
    linear_combination (1 : K) * r6
  have e17 : h 1 7 = c*(ℓ 1) := by
    linear_combination (1 : K) * r7
  have e23 : h 2 3 = -(ℓ 1)*(-(c * ε 1)) := by
    linear_combination (-1/2 : K) * r5 + (1/2 : K) * r9 + (1/2 : K) * r13
  have e26 : h 2 6 = -(h 2 4) - (h 2 5) + (ℓ 2)*(-(c * ε 2)) := by
    linear_combination (1 : K) * r10
  have e27 : h 2 7 = c*(ℓ 2) := by
    linear_combination (1 : K) * r11
  have e34 : h 3 4 = -(h 1 4) - (h 2 4) + (ℓ 4)*(-(c * ε 1)) := by
    linear_combination (1 : K) * r17
  have e35 : h 3 5 = -(h 1 5) - (h 2 5) + (ℓ 5)*(-(c * ε 1)) := by
    linear_combination (1 : K) * r21
  have e36 : h 3 6 = (h 1 4) + (h 1 5) + (h 2 4) + (h 2 5) - (ℓ 1)*(-(c * ε 2)) - (ℓ 2)*(-(c * ε 2)) - (ℓ 4)*(-(c * ε 1)) - (ℓ 5)*(-(c * ε 1)) := by
    linear_combination (1 : K) * r14 + (-1 : K) * r17 + (-1 : K) * r21
  have e37 : h 3 7 = -c*(ℓ 1) - c*(ℓ 2) := by
    linear_combination (1 : K) * r15
  have e45 : h 4 5 = (ℓ 4)*(-(c * ε 2)) + (ℓ 5)*(-(c * ε 2)) := by
    linear_combination (1/2 : K) * r18 + (1/2 : K) * r22 + (-1/2 : K) * r26
  have e46 : h 4 6 = -(ℓ 5)*(-(c * ε 2)) := by
    linear_combination (1/2 : K) * r18 + (-1/2 : K) * r22 + (1/2 : K) * r26
  have e47 : h 4 7 = c*(ℓ 4) := by
    linear_combination (1 : K) * r19
  have e56 : h 5 6 = -(ℓ 4)*(-(c * ε 2)) := by
    linear_combination (-1/2 : K) * r18 + (1/2 : K) * r22 + (1/2 : K) * r26
  have e57 : h 5 7 = c*(ℓ 5) := by
    linear_combination (1 : K) * r23
  have e67 : h 6 7 = -c*(ℓ 4) - c*(ℓ 5) := by
    linear_combination (1 : K) * r27
  refine ⟨![![h 1 4, h 1 5], ![h 2 4, h 2 5]], ?_⟩
  rw [e01, e02, e03, e04, e05, e06, e07, e12, e13, e16, e17, e23, e26, e27, e34, e35, e36, e37, e45, e46, e47, e56, e57, e67]
  simp only [bRule, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_mul, map_neg, map_add, map_sub, map_zero]
  ring

/-! ## The vanishing order and the Hessian at the exit point -/

local notation "R3" => MvPolynomial (Fin 3) K

theorem pderiv_last_rename (q : R3) : pderiv (3 : Fin 4) (rename Fin.castSucc q) = 0 := by
  rw [pderiv_rename_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [if_neg]
  fin_cases i <;> decide

theorem pderiv_castSucc_rename (q : R3) (i : Fin 3) :
    pderiv (Fin.castSucc i) (rename Fin.castSucc q) = rename Fin.castSucc (pderiv i q) := by
  rw [pderiv_rename_sum, Finset.sum_eq_single i]
  · rw [if_pos rfl]
  · intro b _ hb
    rw [if_neg]
    intro h
    exact hb (Fin.castSucc_injective _ h)
  · simp

/-- The exit value at `a`: `e(a) = −eN(a)/eD(a)`. -/
def ExitData.exitAt {R : MvPolynomial (Fin 8) K} (E : ExitData R) (a : Fin 3 → K) : K :=
  -(eval a E.eN) / eval a E.eD

/-- The gradient of the exit at `a`: `∂ᵢe(a) = −(∂ᵢeN + e·∂ᵢeD)(a) / eD(a)`. -/
def ExitData.exitGrad {R : MvPolynomial (Fin 8) K} (E : ExitData R) (a : Fin 3 → K) (i : Fin 3) :
    K :=
  -(eval a (pderiv i E.eN) + E.exitAt a * eval a (pderiv i E.eD)) / eval a E.eD

/-- The numbers `eD(a)·λ_v(a)` of the normal form. -/
def ExitData.lamPt {R : MvPolynomial (Fin 8) K} (E : ExitData R) (a : Fin 3 → K) (v : Fin 8) : K :=
  eval a E.eD * eval a (E.lam v)

/-- The linear factor `y·eD + eN` of the exit data, as a polynomial in `(a₀, a₁, a₂, y)`. -/
def ExitData.lin {R : MvPolynomial (Fin 8) K} (E : ExitData R) : MvPolynomial (Fin 4) K :=
  X 3 * rename Fin.castSucc E.eD + rename Fin.castSucc E.eN

theorem loPt_eq_zlev (a : Fin 3 → K) (s : K) :
    loPt (a 0) (a 1) (a 2) s = zlev a s ∘ levelMap := by
  funext v; fin_cases v <;> rfl

theorem eval_zlev_rename (a : Fin 3 → K) (s : K) (q : R3) :
    eval (zlev a s) (rename Fin.castSucc q) = eval a q := by
  rw [eval_rename, zlev_comp_castSucc]

theorem eval_lin_exit {R : MvPolynomial (Fin 8) K} (E : ExitData R) (a : Fin 3 → K)
    (ha : eval a E.eD ≠ 0) : eval (zlev a (E.exitAt a)) E.lin = 0 := by
  rw [ExitData.lin, map_add, map_mul, eval_X, eval_zlev_rename, eval_zlev_rename]
  show E.exitAt a * _ + _ = 0
  rw [ExitData.exitAt]
  field_simp
  ring

theorem lin_ne_zero {R : MvPolynomial (Fin 8) K} (E : ExitData R) (a : Fin 3 → K)
    (ha : eval a E.eD ≠ 0) : E.lin ≠ 0 := by
  intro h
  have h1 := congrArg (pderiv (3 : Fin 4)) h
  rw [ExitData.lin, map_add, pderiv_mul, pderiv_X_self, pderiv_last_rename, pderiv_last_rename,
    map_zero] at h1
  have h2 : E.eD = 0 := rename_injective _ (Fin.castSucc_injective _) (by simpa using h1)
  exact ha (by rw [h2, map_zero])

theorem lam_eq_zero_of {R : MvPolynomial (Fin 8) K} (E : ExitData R) (a : Fin 3 → K)
    (ha : eval a E.eD ≠ 0) {v : Fin 8} (hv : lgrad R v = 0) : E.lam v = 0 := by
  have h := E.grad v
  rw [hv] at h
  have h2 := (mul_eq_zero.mp h.symm).resolve_left (lin_ne_zero E a ha)
  exact rename_injective _ (Fin.castSucc_injective _) (by simpa using h2)

section Hessian

variable [CharZero K] {R : MvPolynomial (Fin 8) K}

theorem eval_R_exit (hα : TypeAlpha R) (a : Fin 3 → K) (s : K) :
    eval (loPt (a 0) (a 1) (a 2) s) R = 0 := by
  rw [loPt_eq_zlev, ← eval_rename, show rename levelMap R = 0 from hα, map_zero]

theorem eval_pderiv_exit (E : ExitData R) (a : Fin 3 → K) (ha : eval a E.eD ≠ 0) (v : Fin 8) :
    eval (loPt (a 0) (a 1) (a 2) (E.exitAt a)) (pderiv v R) = 0 := by
  have h : eval (zlev a (E.exitAt a)) (lgrad R v) = 0 := by
    rw [E.grad v]
    show eval _ (E.lin * _) = 0
    rw [map_mul, eval_lin_exit E a ha, zero_mul]
  rw [loPt_eq_zlev, ← eval_rename]
  exact h

theorem row_sum (E : ExitData R) (a : Fin 3 → K) (ha : eval a E.eD ≠ 0) (v : Fin 8) (j : Fin 4) :
    ∑ u : Fin 8, (if levelMap u = j then
      eval (loPt (a 0) (a 1) (a 2) (E.exitAt a)) (pderiv u (pderiv v R)) else 0) =
      eval a (E.lam v) * eval (zlev a (E.exitAt a)) (pderiv j E.lin) := by
  have e1 : pderiv j (lgrad R v) =
      ∑ u : Fin 8, if levelMap u = j then rename levelMap (pderiv u (pderiv v R)) else 0 :=
    pderiv_rename_sum levelMap j (pderiv v R)
  have e2 : eval (zlev a (E.exitAt a)) (pderiv j (E.lin * rename Fin.castSucc (E.lam v))) =
      eval (zlev a (E.exitAt a))
        (∑ u : Fin 8, if levelMap u = j then rename levelMap (pderiv u (pderiv v R)) else 0) := by
    rw [← e1]
    exact congrArg (fun q ↦ eval (zlev a (E.exitAt a)) (pderiv j q)) (E.grad v).symm
  have e3 : eval (zlev a (E.exitAt a))
      (pderiv j (E.lin * rename Fin.castSucc (E.lam v))) =
      eval a (E.lam v) * eval (zlev a (E.exitAt a)) (pderiv j E.lin) := by
    rw [pderiv_mul, map_add, map_mul, map_mul, eval_lin_exit E a ha, zero_mul, add_zero,
      eval_zlev_rename, mul_comm]
  rw [e3, map_sum] at e2
  rw [e2]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  split_ifs
  · rw [eval_rename, ← loPt_eq_zlev]
  · rw [map_zero]

theorem eval_pderiv_lin_last (E : ExitData R) (a : Fin 3 → K) :
    eval (zlev a (E.exitAt a)) (pderiv (3 : Fin 4) E.lin) = eval a E.eD := by
  rw [ExitData.lin, map_add, pderiv_mul, pderiv_X_self, pderiv_last_rename, pderiv_last_rename]
  simp [eval_zlev_rename]

theorem eval_pderiv_lin_castSucc (E : ExitData R) (a : Fin 3 → K) (ha : eval a E.eD ≠ 0)
    (i : Fin 3) :
    eval (zlev a (E.exitAt a)) (pderiv (Fin.castSucc i) E.lin) =
      -(eval a E.eD * E.exitGrad a i) := by
  have hne : (Fin.castSucc i : Fin 4) ≠ 3 := by fin_cases i <;> decide
  rw [ExitData.lin, map_add, pderiv_mul, pderiv_X_of_ne hne.symm, pderiv_castSucc_rename,
    pderiv_castSucc_rename]
  simp only [map_add, map_mul, eval_X, eval_zlev_rename, map_zero, zero_mul, zero_add]
  have h3 : zlev a (E.exitAt a) 3 = E.exitAt a := rfl
  rw [h3, ExitData.exitGrad]
  field_simp
  ring

theorem sum_card_two {M : Type*} [AddCommMonoid M] (f : Finset (Fin 8) → M) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 8) ↦ S.card = 2), f S = f {0, 1} + f {0, 2} + f {0, 3} + f {0, 4} + f {0, 5} + f {0, 6} + f {0, 7} + f {1, 2} + f {1, 3} + f {1, 4} + f {1, 5} + f {1, 6} + f {1, 7} + f {2, 3} + f {2, 4} + f {2, 5} + f {2, 6} + f {2, 7} + f {3, 4} + f {3, 5} + f {3, 6} + f {3, 7} + f {4, 5} + f {4, 6} + f {4, 7} + f {5, 6} + f {5, 7} + f {6, 7} := by
  have h : (Finset.univ.filter (fun S : Finset (Fin 8) ↦ S.card = 2)) =
      ({{0, 1},{0, 2},{0, 3},{0, 4},{0, 5},{0, 6},{0, 7},{1, 2},{1, 3},{1, 4},{1, 5},{1, 6},{1, 7},{2, 3},{2, 4},{2, 5},{2, 6},{2, 7},{3, 4},{3, 5},{3, 6},{3, 7},{4, 5},{4, 6},{4, 7},{5, 6},{5, 7},{6, 7}} : Finset (Finset (Fin 8))) := by
    decide +kernel
  rw [h]
  rw [Finset.sum_insert (by decide +kernel)]
  repeat rw [Finset.sum_insert (by decide +kernel)]
  rw [Finset.sum_singleton]
  abel

theorem lam_three (E : ExitData R) (hα : TypeAlpha R) (a : Fin 3 → K) (ha : eval a E.eD ≠ 0) :
    E.lam 3 = -E.lam 1 - E.lam 2 := by
  have h := lgrad_three hα
  rw [E.grad 3, E.grad 1, E.grad 2] at h
  have h2 : E.lin * rename Fin.castSucc (E.lam 3 + E.lam 1 + E.lam 2) = 0 := by
    rw [map_add, map_add, ExitData.lin]; linear_combination h
  have h3 := (mul_eq_zero.mp h2).resolve_left (lin_ne_zero E a ha)
  have h4 : E.lam 3 + E.lam 1 + E.lam 2 = 0 :=
    rename_injective _ (Fin.castSucc_injective _) (by simpa using h3)
  linear_combination h4

theorem lam_six (E : ExitData R) (hα : TypeAlpha R) (a : Fin 3 → K) (ha : eval a E.eD ≠ 0) :
    E.lam 6 = -E.lam 4 - E.lam 5 := by
  have h := lgrad_six hα
  rw [E.grad 6, E.grad 4, E.grad 5] at h
  have h2 : E.lin * rename Fin.castSucc (E.lam 6 + E.lam 4 + E.lam 5) = 0 := by
    rw [map_add, map_add, ExitData.lin]; linear_combination h
  have h3 := (mul_eq_zero.mp h2).resolve_left (lin_ne_zero E a ha)
  have h4 : E.lam 6 + E.lam 4 + E.lam 5 = 0 :=
    rename_injective _ (Fin.castSucc_injective _) (by simpa using h3)
  linear_combination h4

/-- **The (B) normal form at `Φ` (end of §40).** At a point `a` with `eD(a) ≠ 0`, the translate of
`R` to the level point `(a, e(a))` vanishes to order two at `0`, and its quadratic part is the
`bRule` with `λ_v = eD(a)·λ_v(a)` (for `v = 1, 2, 4, 5`), `ε = ∇e(a)` and some bilinear part `κ`. -/
theorem hess_eq_bRule (hR : PolyMA R) (hα : TypeAlpha R) (E : ExitData R) (a : Fin 3 → K)
    (ha : eval a E.eD ≠ 0) :
    (∀ k < 2, homogeneousComponent k (trAt (loPt (a 0) (a 1) (a 2) (E.exitAt a)) R) = 0) ∧
    ∃ κ : Fin 2 → Fin 2 → K,
      homogeneousComponent 2 (trAt (loPt (a 0) (a 1) (a 2) (E.exitAt a)) R) =
        bRule (fun i ↦ E.lamPt a (![1, 2, 4, 5] i)) (E.exitGrad a) κ := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  set p := loPt (a 0) (a 1) (a 2) (E.exitAt a) with hp
  have hQ : trAt p R = shiftAlg p R := trAt_eq_shiftAlg hR p
  have hpoly : PolyMA (trAt p R) := polyMA_trAt p R
  -- the Taylor data of the translate
  have sq0 : sqc (trAt p R) ∅ = 0 := by
    rw [sqc_empty, hQ, eval_shiftAlg]
    simpa using eval_R_exit hα a (E.exitAt a)
  have sq1 : ∀ v, sqc (trAt p R) {v} = 0 := fun v ↦ by
    rw [sqc_single, hQ, pderiv_shiftAlg, eval_shiftAlg]
    simpa using eval_pderiv_exit E a ha v
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [homogeneousComponent_polyMA hpoly]
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hc := (Finset.mem_filter.mp hS).2
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl
    · rw [Finset.card_eq_zero.mp hc, sq0, map_zero, zero_mul]
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
      rw [sq1, map_zero, zero_mul]
  · -- the Hessian
    set h : Fin 8 → Fin 8 → K := fun v u ↦ eval p (pderiv u (pderiv v R)) with hh
    have hsym : ∀ u v, h u v = h v u := fun u v ↦ by
      simp only [hh]
      rw [IntegrableSystems.CubeType.ParityPencil.pderiv_comm]
    have hdiag : ∀ u, h u u = 0 := fun u ↦ by
      simp only [hh]
      rw [pderiv_eq_zero_of_notMem_vars (aff_of_degreeOf_le (hR u)).eq.2, map_zero]
    have hsq : ∀ u v : Fin 8, u ≠ v → sqc (trAt p R) {u, v} = h u v := fun u v huv ↦ by
      rw [sqc_pair _ huv, hQ, pderiv_shiftAlg, pderiv_shiftAlg, eval_shiftAlg]
      simp only [hh, Pi.zero_apply, zero_add]
      rw [IntegrableSystems.CubeType.ParityPencil.pderiv_comm]
    have hl0 : E.lam 0 = 0 := lam_eq_zero_of E a ha (lgrad_zero hα)
    have hl7 : E.lam 7 = 0 := lam_eq_zero_of E a ha (lgrad_seven hα)
    have hl3 := lam_three E hα a ha
    have hl6 := lam_six E hα a ha
    have e0 : eval (zlev a (E.exitAt a)) (pderiv (0 : Fin 4) E.lin) =
        -(eval a E.eD * E.exitGrad a 0) := eval_pderiv_lin_castSucc E a ha 0
    have e1 : eval (zlev a (E.exitAt a)) (pderiv (1 : Fin 4) E.lin) =
        -(eval a E.eD * E.exitGrad a 1) := eval_pderiv_lin_castSucc E a ha 1
    have e2 : eval (zlev a (E.exitAt a)) (pderiv (2 : Fin 4) E.lin) =
        -(eval a E.eD * E.exitGrad a 2) := eval_pderiv_lin_castSucc E a ha 2
    have e3 : eval (zlev a (E.exitAt a)) (pderiv (3 : Fin 4) E.lin) = eval a E.eD :=
      eval_pderiv_lin_last E a
    obtain ⟨κ, hκ⟩ := core_quadratic h hsym hdiag (fun v ↦ eval a (E.lam v)) (eval a E.eD)
      (E.exitGrad a) (by simp [hl0]) (by simp [hl7]) (by simp [hl3]) (by simp [hl6])
      (fun v ↦ by
        have := row_sum E a ha v 0
        simp [Fin.sum_univ_eight, levelMap] at this
        rw [e0] at this
        exact this)
      (fun v ↦ by
        have := row_sum E a ha v 1
        simp [Fin.sum_univ_eight, levelMap] at this
        rw [e1] at this
        linear_combination this)
      (fun v ↦ by
        have := row_sum E a ha v 2
        simp [Fin.sum_univ_eight, levelMap] at this
        rw [e2] at this
        linear_combination this)
      (fun v ↦ by
        have := row_sum E a ha v 3
        simp [Fin.sum_univ_eight, levelMap] at this
        rw [e3] at this
        linear_combination this)
    refine ⟨κ, ?_⟩
    rw [homogeneousComponent_polyMA hpoly, sum_card_two]
    rw [hsq 0 1 (by decide), Finset.prod_pair (show (0 : Fin 8) ≠ 1 by decide), hsq 0 2 (by decide), Finset.prod_pair (show (0 : Fin 8) ≠ 2 by decide), hsq 0 3 (by decide), Finset.prod_pair (show (0 : Fin 8) ≠ 3 by decide), hsq 0 4 (by decide), Finset.prod_pair (show (0 : Fin 8) ≠ 4 by decide), hsq 0 5 (by decide), Finset.prod_pair (show (0 : Fin 8) ≠ 5 by decide), hsq 0 6 (by decide), Finset.prod_pair (show (0 : Fin 8) ≠ 6 by decide), hsq 0 7 (by decide), Finset.prod_pair (show (0 : Fin 8) ≠ 7 by decide), hsq 1 2 (by decide), Finset.prod_pair (show (1 : Fin 8) ≠ 2 by decide), hsq 1 3 (by decide), Finset.prod_pair (show (1 : Fin 8) ≠ 3 by decide), hsq 1 4 (by decide), Finset.prod_pair (show (1 : Fin 8) ≠ 4 by decide), hsq 1 5 (by decide), Finset.prod_pair (show (1 : Fin 8) ≠ 5 by decide), hsq 1 6 (by decide), Finset.prod_pair (show (1 : Fin 8) ≠ 6 by decide), hsq 1 7 (by decide), Finset.prod_pair (show (1 : Fin 8) ≠ 7 by decide), hsq 2 3 (by decide), Finset.prod_pair (show (2 : Fin 8) ≠ 3 by decide), hsq 2 4 (by decide), Finset.prod_pair (show (2 : Fin 8) ≠ 4 by decide), hsq 2 5 (by decide), Finset.prod_pair (show (2 : Fin 8) ≠ 5 by decide), hsq 2 6 (by decide), Finset.prod_pair (show (2 : Fin 8) ≠ 6 by decide), hsq 2 7 (by decide), Finset.prod_pair (show (2 : Fin 8) ≠ 7 by decide), hsq 3 4 (by decide), Finset.prod_pair (show (3 : Fin 8) ≠ 4 by decide), hsq 3 5 (by decide), Finset.prod_pair (show (3 : Fin 8) ≠ 5 by decide), hsq 3 6 (by decide), Finset.prod_pair (show (3 : Fin 8) ≠ 6 by decide), hsq 3 7 (by decide), Finset.prod_pair (show (3 : Fin 8) ≠ 7 by decide), hsq 4 5 (by decide), Finset.prod_pair (show (4 : Fin 8) ≠ 5 by decide), hsq 4 6 (by decide), Finset.prod_pair (show (4 : Fin 8) ≠ 6 by decide), hsq 4 7 (by decide), Finset.prod_pair (show (4 : Fin 8) ≠ 7 by decide), hsq 5 6 (by decide), Finset.prod_pair (show (5 : Fin 8) ≠ 6 by decide), hsq 5 7 (by decide), Finset.prod_pair (show (5 : Fin 8) ≠ 7 by decide), hsq 6 7 (by decide), Finset.prod_pair (show (6 : Fin 8) ≠ 7 by decide)]
    rw [hκ]
    congr 1
    funext i
    fin_cases i <;> rfl

end Hessian

/-! ## O2F-71: the first pair at a generic point -/

section FirstPair

variable [CharZero K]

local notation "Fr" => FractionRing (MvPolynomial (Fin 3) K)

/-- Evaluation of `aeval` at a point, through a polynomial in the third variable. -/
theorem eval₂_aeval_eval {n : ℕ} (a : Fin 3 → K) (v : Fin n → Polynomial R3) (x : K)
    (F : MvPolynomial (Fin n) K) :
    (aeval v F).eval₂ (eval a : R3 →+* K) x = eval (fun j ↦ (v j).eval₂ (eval a : R3 →+* K) x) F := by
  induction F using MvPolynomial.induction_on with
  | C r =>
    simp only [aeval_C, Polynomial.algebraMap_apply, Polynomial.eval₂_C, eval_C,
      MvPolynomial.algebraMap_eq, RingHom.coe_coe]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p j hp => rw [map_mul, Polynomial.eval₂_mul, hp, aeval_X, map_mul, eval_X]

/-- **Clearing the denominators at a generic point**: if `F(a₁, a₂, e)` is nonzero in `K(a)`, then
for `a` off a nonzero polynomial, `eD(a) ≠ 0` and `F(a₁, a₂, e(a)) ≠ 0`. -/
theorem exists_generic_exit {R : MvPolynomial (Fin 8) K} (E : ExitData R) (hD : E.eD ≠ 0) (F : R3)
    (hF : aeval E.upPt F ≠ 0) :
    ∃ g : R3, g ≠ 0 ∧ ∀ a : Fin 3 → K, eval a g ≠ 0 →
      eval a E.eD ≠ 0 ∧ eval ![a 1, a 2, E.exitAt a] F ≠ 0 := by
  set v : Fin 3 → Polynomial R3 := ![Polynomial.C (X 1), Polynomial.C (X 2), Polynomial.X] with hv
  set P : Polynomial R3 := aeval v F with hP
  set n := P.natDegree
  have hinj := IsFractionRing.injective R3 Fr
  have hD' : algebraMap R3 Fr E.eD ≠ 0 := fun h ↦ hD (hinj (by rw [h, map_zero]))
  have hc := eval_mul_pow_eq_clearHom (algebraMap R3 Fr) (-E.eN) E.eD hD' (le_refl n)
  have hev : P.eval₂ (algebraMap R3 Fr) (algebraMap R3 Fr (-E.eN) / algebraMap R3 Fr E.eD) =
      aeval E.upPt F := by
    rw [hP, eval₂_aeval]
    refine congrArg (fun f : Fin 3 → Fr ↦ (aeval f) F) (funext fun j ↦ ?_)
    fin_cases j <;> simp [hv, ExitData.upPt, ExitData.exit, neg_div]
  have hne : clearHom (-E.eN) E.eD n P ≠ 0 := by
    intro h0
    rw [h0, map_zero, hev] at hc
    exact (mul_ne_zero hF (pow_ne_zero _ hD')) hc
  refine ⟨E.eD * clearHom (-E.eN) E.eD n P, mul_ne_zero hD hne, fun a ha ↦ ?_⟩
  rw [map_mul] at ha
  have h1 : eval a E.eD ≠ 0 := left_ne_zero_of_mul ha
  have h2 : eval a (clearHom (-E.eN) E.eD n P) ≠ 0 := right_ne_zero_of_mul ha
  refine ⟨h1, fun h0 ↦ h2 ?_⟩
  have hc' := eval_mul_pow_eq_clearHom (eval a : R3 →+* K) (-E.eN) E.eD h1 (le_refl n)
  have hev' : P.eval₂ (eval a : R3 →+* K) ((eval a : R3 →+* K) (-E.eN) / (eval a : R3 →+* K) E.eD) =
      eval ![a 1, a 2, E.exitAt a] F := by
    rw [hP, eval₂_aeval_eval]
    refine congrArg (fun f : Fin 3 → K ↦ (eval f) F) (funext fun j ↦ ?_)
    fin_cases j
    · simp [hv]
    · simp [hv]
    · simp [hv, ExitData.exitAt, neg_div]
  rw [hev', h0, zero_mul] at hc'
  exact hc'.symm

open O2PairTower O2Thm12Pair in
/-- **The first pair at a point** (O2F-71): if `eD(a) ≠ 0` and `eD(a′) ≠ 0` for `a′ = (a₁, a₂, e(a))`,
the quadratic parts of the translates of `R` to the lower and upper level points of `Φ` form a
consistent pair in cleared form. -/
theorem firstPair_cons_at [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hG : GenericAgree (evalP R)) (hα : TypeAlpha R) (E : ExitData R) (a : Fin 3 → K)
    (h1 : eval a E.eD ≠ 0) (h2 : eval ![a 1, a 2, E.exitAt a] E.eD ≠ 0) :
    PairCons (homogeneousComponent 2 (trAt (loPt (a 0) (a 1) (a 2) (E.exitAt a)) R))
      (homogeneousComponent 2 (trAt (loPt (a 1) (a 2) (E.exitAt a)
        (E.exitAt ![a 1, a 2, E.exitAt a])) R)) := by
  have hlow := (hess_eq_bRule hR hα E a h1).1
  have hupp := (hess_eq_bRule hR hα E ![a 1, a 2, E.exitAt a] h2).1
  set e := E.exitAt a with he
  set e' := E.exitAt ![a 1, a 2, e] with he'
  have hlo : eval (fun v ↦ (![a 0, a 1, a 2, e, e'] : Fin 5 → K) (lvLo v)) R = 0 := by
    rw [← loPt_eq]; exact eval_R_exit hα a e
  have hup : eval (fun v ↦ (![a 0, a 1, a 2, e, e'] : Fin 5 → K) (lvUp v)) R = 0 := by
    rw [← loPt_eq_up]; exact eval_R_exit hα ![a 1, a 2, e] e'
  have hT := pairTower_of_frame hR hG (![a 0, a 1, a 2, e, e'] : Fin 5 → K) hlo hup
  rw [← loPt_eq, ← loPt_eq_up] at hT
  intro j
  exact O2ConjSInfra.pairTower_leading (polyMA_trAt _ R) (polyMA_trAt _ R) (by norm_num)
    (by norm_num) hlow hupp hT j

/-- **O2F-71.** For generic `a ∈ K³`, the first pair is consistent
(`eD(a₁, a₂, e(a)) ≢ 0` is the hypothesis `hup`, the upper exit is finite). -/
theorem firstPair_cons [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hG : GenericAgree (evalP R)) (hα : TypeAlpha R) (E : ExitData R) (hD : E.eD ≠ 0)
    (hup : aeval E.upPt E.eD ≠ 0) :
    Generic3 (fun a : Fin 3 → K ↦
      PairCons (homogeneousComponent 2 (trAt (loPt (a 0) (a 1) (a 2) (E.exitAt a)) R))
        (homogeneousComponent 2 (trAt (loPt (a 1) (a 2) (E.exitAt a)
          (E.exitAt ![a 1, a 2, E.exitAt a])) R))) := by
  obtain ⟨g, hg, hgen⟩ := exists_generic_exit E hD E.eD hup
  exact ⟨g, hg, fun a ha ↦ firstPair_cons_at hR hG hα E a (hgen a ha).1 (hgen a ha).2⟩

/-- **O2F-71 in the normal form of O2F-70**: for generic `a`, the lower and upper `bRule`s of the
first pair (with `λ = eD·λ_v`, `ε = ∇e`, at `a` and at `a′ = (a₁, a₂, e(a))`) are a consistent pair
for some bilinear parts. -/
theorem firstPair_cons_bRule [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hG : GenericAgree (evalP R)) (hα : TypeAlpha R) (E : ExitData R) (hD : E.eD ≠ 0)
    (hup : aeval E.upPt E.eD ≠ 0) :
    Generic3 (fun a : Fin 3 → K ↦ ∃ κ κ' : Fin 2 → Fin 2 → K,
      PairCons (bRule (fun i ↦ E.lamPt a (![1, 2, 4, 5] i)) (E.exitGrad a) κ)
        (bRule (fun i ↦ E.lamPt ![a 1, a 2, E.exitAt a] (![1, 2, 4, 5] i))
          (E.exitGrad ![a 1, a 2, E.exitAt a]) κ')) := by
  obtain ⟨g, hg, hgen⟩ := exists_generic_exit E hD E.eD hup
  refine ⟨g, hg, fun a ha ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hgen a ha
  have h := firstPair_cons_at hR hG hα E a h1 h2
  obtain ⟨κ, hκ⟩ := (hess_eq_bRule hR hα E a h1).2
  obtain ⟨κ', hκ'⟩ := (hess_eq_bRule hR hα E ![a 1, a 2, E.exitAt a] h2).2
  have hκ'' : homogeneousComponent 2 (trAt (loPt (a 1) (a 2) (E.exitAt a)
      (E.exitAt ![a 1, a 2, E.exitAt a])) R) =
      bRule (fun i ↦ E.lamPt ![a 1, a 2, E.exitAt a] (![1, 2, 4, 5] i))
        (E.exitGrad ![a 1, a 2, E.exitAt a]) κ' := hκ'
  rw [hκ, hκ''] at h
  exact ⟨κ, κ', h⟩

end FirstPair

end

end IntegrableSystems.CubeType.O2ConjS1
