module

public import IntegrableSystems.Classification.CubeTypeO2Thm5Normal
public import IntegrableSystems.Classification.CubeTypeO2Thm5Statement

/-!
# Theorem 5: the list members of the sign-character cases in `IrrClass`

Notes `docs/conjectures/o2-thm5-lean.md` §5 (item 4).

For a sign character with first jet `L = ∑ c_v X_v` (`c_v = ±1`, `c_7 = 1`):

* **`linP`**: `L`; **`irrClass_linP`**: `L = A_{pqr,p,q,r,0}` is an affine member.
* **`oddP σ`** `= ∑_{|T| odd} σ^{|T|−1} ∏_{v∈T} c_v X_v` `= M_{−σ}(B_{2σ})`, with
  `2σ · oddP σ (x) = ∏(1 + σ c_v x_v) − ∏(1 − σ c_v x_v)` (`eval_two_mul_oddP`); it is the pullback
  of the binomial `X_A − X_B` (`A = {c_v = 1}`) by `x ↦ (σx + 1)/(1 − σx)`
  (`C (2σ) * oddP σ = cubePull (binomialPoly i 1) (σ, 1, −σ, 1)`), so
  **`irrClass_oddP`**: `oddP σ ∈ IrrClass` (`σ = 0` is `L`).
* At `(−1, 1, −1)`: **`irrClass_miwaCand`** `L + a·Miwa = u0Transl (1/a) (u0MiwaPoly a (−a))`, and
  **`irrClass_edgeCand`** `L + b·Q_e(1) = b·u0EdgeQuad(1, 1, 1/b)`.

The declared steps use the zero datum as pole witness (`O2Thm5Normal.u0DeclEquiv_cubePull_zero`).
Not claimed: any case of Theorem 5 (see `CubeTypeO2Thm5CaseD`).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm5Ident

open Function Finset MvPolynomial
open O2MainConditional O2Thm5Segre O2Thm5Cases O2Thm5Family O2Thm5Normal O2Thm5Statement
  O2SepIrr QuarticBinomials

noncomputable section

variable {K : Type*} [Field K]

/-! ## The linear first jet -/

/-- The linear rule `∑ c_v X_v`. -/
def linP (cZ : Fin 8 → ℤ) : MvPolynomial (Fin 8) K := ∑ v, C (cZ v : K) * X v

theorem eval_linP (cZ : Fin 8 → ℤ) (x : Fin 8 → K) :
    MvPolynomial.eval x (linP cZ) = ∑ v, (cZ v : K) * x v := by
  simp [linP]

/-- A sign character is an affine member: `L_{p,q,r} = A_{pqr, p, q, r, 0}` for `p, q, r = ±1`. -/
theorem linP_eq_u0AffPoly {cZ : Fin 8 → ℤ} {p q r : ℤ} (hp : p * p = 1) (hq : q * q = 1)
    (hr : r * r = 1) (hc : cZ = ![p * q * r, q * r, p * r, p * q, r, q, p, 1]) :
    (linP cZ : MvPolynomial (Fin 8) K) = u0AffPoly (p * q * r : K) p q r 0 := by
  have cst : ∀ z : ℤ, z * z = 1 → (C (z : K) : MvPolynomial (Fin 8) K) * C (z : K) = 1 := by
    intro z hz
    have := congrArg (fun t : ℤ ↦ (C (t : K) : MvPolynomial (Fin 8) K)) hz
    simpa using this
  have hP := cst p hp
  have hQ := cst q hq
  have hR := cst r hr
  subst hc
  simp only [linP, u0AffPoly, Fin.sum_univ_eight, map_zero, add_zero]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ, Int.cast_mul, Int.cast_one, map_mul, C_1,
    Function.comp]
  linear_combination (-(X 1 * C (q : K) * C (r : K)) - X 2 * C (q : K) * C (r : K) * 0) * hP
    - X 2 * C (p : K) * C (r : K) * hQ - X 3 * C (p : K) * C (q : K) * hR
    - X 4 * C (r : K) * (C (q : K) * C (q : K) * hP + hQ)
    - X 5 * C (q : K) * (C (r : K) * C (r : K) * hP + hR)
    - X 6 * C (p : K) * (C (r : K) * C (r : K) * hQ + hR)
    - X 7 * (C (q : K) * C (q : K) * C (r : K) * C (r : K) * hP + C (r : K) * C (r : K) * hQ + hR)

theorem irrClass_of_u0DeclAlt {R : MvPolynomial (Fin 8) K} {i : Fin 5}
    (h : u0DeclAlt (evalP R) i) : IrrClass R := by
  fin_cases i
  · obtain ⟨r, hr, h⟩ := h
    exact ⟨.hom (.miwa r), ⟨hr, Or.inl rfl⟩, h⟩
  · exact ⟨.excEdge, trivial, h⟩
  · obtain ⟨r, hr, h⟩ := h
    exact ⟨.hom (.edge r), ⟨hr, Or.inr (Or.inl rfl)⟩, h⟩
  · obtain ⟨p, q, r, hp, hq, hr, h⟩ := h
    exact ⟨.hom (.affine p q r), ⟨⟨hp, hq, hr⟩, Or.inr (Or.inr rfl)⟩, h⟩
  · obtain ⟨p, q, r, hp, hq, hr, hσ, h⟩ := h
    exact ⟨.ess p q r, ⟨hp, hq, hr, hσ⟩, h⟩

/-- **Members of the three `U₀` families are in `IrrClass`.** -/
theorem irrClass_of_u0Family {k : U0Kind} {R : MvPolynomial (Fin 8) K} (h : U0Family k R) :
    IrrClass R := by
  obtain ⟨i, hi⟩ := u0DeclAlt_of_u0Family h
  exact irrClass_of_u0DeclAlt hi

theorem irrClass_linP {cZ : Fin 8 → ℤ} {p q r : ℤ} (hp : p * p = 1) (hq : q * q = 1)
    (hr : r * r = 1) (hc : cZ = ![p * q * r, q * r, p * r, p * q, r, q, p, 1]) :
    IrrClass (linP cZ : MvPolynomial (Fin 8) K) := by
  have h1 : ∀ z : ℤ, z * z = 1 → (z : K) ≠ 0 := fun z hz h ↦ by
    have := congrArg (Int.cast : ℤ → K) hz
    push_cast at this
    rw [h, zero_mul] at this; exact zero_ne_one this
  rw [linP_eq_u0AffPoly hp hq hr hc]
  refine irrClass_of_u0Family (k := .affine) (u0Family_affine_iff.mpr ⟨_, _, _, _, 0, ?_,
    h1 p hp, h1 q hq, h1 r hr, rfl⟩)
  exact mul_ne_zero (mul_ne_zero (h1 p hp) (h1 q hq)) (h1 r hr)

/-! ## The odd rule `oddP σ = M_{−σ}(B_{2σ})` -/

/-- Its coefficients. -/
def oddCoef (cZ : Fin 8 → ℤ) (σ : K) (T : Finset (Fin 8)) : K :=
  if Odd T.card then σ ^ (T.card - 1) * ∏ v ∈ T, (cZ v : K) else 0

/-- `∑_{|T| odd} σ^{|T|−1} ∏_{v∈T} c_v X_v`. -/
def oddP (cZ : Fin 8 → ℤ) (σ : K) : MvPolynomial (Fin 8) K :=
  Multiaffine.polynomial (oddCoef cZ σ)

theorem polyMA_oddP (cZ : Fin 8 → ℤ) (σ : K) : PolyMA (oddP cZ σ) :=
  Multiaffine.degreeOf_polynomial_le_one _

theorem cf_oddP (cZ : Fin 8 → ℤ) (σ : K) (T : Finset (Fin 8)) :
    cf (oddP cZ σ) T = oddCoef cZ σ T :=
  Multiaffine.coeff_polynomial_squarefree _ _

theorem eval_two_mul_oddP (cZ : Fin 8 → ℤ) (σ : K) (x : Fin 8 → K) :
    2 * σ * MvPolynomial.eval x (oddP cZ σ) =
      ∏ v, (σ * cZ v * x v + 1) - ∏ v, (-(σ * cZ v * x v) + 1) := by
  rw [Finset.prod_add, Finset.prod_add, oddP, Multiaffine.eval_polynomial, Multiaffine.residual,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [Finset.prod_const_one, mul_one, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [Finset.prod_neg, Multiaffine.monomial, oddCoef]
  simp only [Finset.prod_mul_distrib, Finset.prod_const]
  split_ifs with h
  · obtain ⟨m, hm⟩ := h
    rw [hm, show 2 * m + 1 - 1 = 2 * m by omega, (Odd.neg_one_pow ⟨m, rfl⟩)]
    rw [pow_succ]
    ring
  · rw [Nat.not_odd_iff_even] at h
    rw [Even.neg_one_pow h]
    ring

theorem sum_card_one {M : Type*} [AddCommMonoid M] (F : Finset (Fin 8) → M) :
    ∑ T ∈ univ.filter (fun T : Finset (Fin 8) ↦ T.card = 1), F T = ∑ v, F {v} := by
  rw [show univ.filter (fun T : Finset (Fin 8) ↦ T.card = 1) = univ.map
      ⟨fun v ↦ {v}, Finset.singleton_injective⟩ by
        ext T; simp only [mem_filter, mem_univ, true_and, mem_map, Embedding.coeFn_mk,
          Finset.card_eq_one]; exact ⟨fun ⟨a, h⟩ ↦ ⟨a, h.symm⟩, fun ⟨a, h⟩ ↦ ⟨a, h.symm⟩⟩]
  rw [Finset.sum_map]
  rfl

theorem oddP_zero [Infinite K] (cZ : Fin 8 → ℤ) : oddP cZ (0 : K) = linP cZ := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [eval_linP, oddP, Multiaffine.eval_polynomial, Multiaffine.residual]
  have e : ∀ T : Finset (Fin 8), oddCoef cZ (0 : K) T * Multiaffine.monomial T x =
      if T.card = 1 then (∏ v ∈ T, (cZ v : K)) * ∏ v ∈ T, x v else 0 := by
    intro T
    rw [oddCoef, Multiaffine.monomial]
    by_cases h1 : T.card = 1
    · rw [if_pos h1, if_pos (by rw [h1]; decide), h1]; simp
    · rw [if_neg h1]
      split_ifs with ho
      · rw [zero_pow (by obtain ⟨m, hm⟩ := ho; omega), zero_mul, zero_mul]
      · rw [zero_mul]
  simp_rw [e]
  rw [← Finset.sum_filter, sum_card_one]
  simp [mul_comm]

/-! ## The binomial pullback -/

theorem coeff_binom (i : Fin 35) (S : Finset (Fin 8)) :
    (binomialPoly i (1 : K)).coeff (Multiaffine.squarefreeExponent S) =
      (if S = support i then 1 else 0) - (if S = complement i then 1 else 0) := by
  rw [binomialPoly, Multiaffine.prod_X_eq_monomial, Multiaffine.prod_X_eq_monomial, C_1, one_mul,
    coeff_sub, coeff_monomial, coeff_monomial]
  simp only [Multiaffine.squarefreeExponent_injective.eq_iff, eq_comm]

theorem eval_cubePull_binom (i : Fin 35) (σ : K) (x : Fin 8 → K) :
    MvPolynomial.eval x (cubePull (binomialPoly i (1 : K)) (fun _ ↦ (σ, 1, -σ, 1))) =
      (∏ v ∈ support i, (σ * x v + 1)) * ∏ v ∈ (support i)ᶜ, (-σ * x v + 1) -
        (∏ v ∈ complement i, (σ * x v + 1)) * ∏ v ∈ (complement i)ᶜ, (-σ * x v + 1) := by
  rw [eval_cubePull, homogC]
  simp_rw [coeff_binom, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The sign hypothesis: `c_v = 1` on the support `A` of the binomial, `−1` off it. -/
def SignOf (cZ : Fin 8 → ℤ) (i : Fin 35) : Prop := ∀ v, cZ v = if v ∈ support i then 1 else -1

instance (cZ : Fin 8 → ℤ) (i : Fin 35) : Decidable (SignOf cZ i) := by
  unfold SignOf; infer_instance

theorem two_mul_oddP_eq_cubePull [Infinite K] {cZ : Fin 8 → ℤ} {i : Fin 35} (hs : SignOf cZ i)
    (σ : K) : C (2 * σ) * oddP cZ σ = cubePull (binomialPoly i (1 : K)) (fun _ ↦ (σ, 1, -σ, 1)) := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [map_mul, eval_C, eval_two_mul_oddP, eval_cubePull_binom, (support_complement i).2.2,
    compl_compl]
  have h1 : ∀ v, (σ * (cZ v : K) * x v + 1) =
      if v ∈ support i then σ * x v + 1 else -σ * x v + 1 := fun v ↦ by
    rw [hs v]; split_ifs <;> push_cast <;> ring
  have h2 : ∀ v, (-(σ * (cZ v : K) * x v) + 1) =
      if v ∈ support i then -σ * x v + 1 else σ * x v + 1 := fun v ↦ by
    rw [hs v]; split_ifs <;> push_cast <;> ring
  simp_rw [h1, h2]
  rw [Finset.prod_ite, Finset.prod_ite]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [show univ.filter (fun v ↦ v ∉ QuarticBinomials.support i) =
    (QuarticBinomials.support i)ᶜ by ext; simp]
  ring

theorem cubePull_scalar [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (w : K) :
    cubePull P (fun _ ↦ (w, 0, 0, w)) = C (w ^ 8) * P := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [eval_cubePull, homogC, map_mul, eval_C, eval_eq_sum_coeff hP, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp only [add_zero, zero_mul, zero_add, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_compl, Fintype.card_fin]
  have : w ^ 8 = w ^ S.card * w ^ (8 - S.card) := by
    rw [← pow_add]; congr 1; have := S.card_le_univ; simp at this; omega
  rw [this]; ring

/-- **The odd rule is in `IrrClass`** (`σ ≠ 0`; the binomial `X_A − X_B`, `A` the support of
`binomialPoly i`, agreeing). -/
theorem irrClass_oddP [Infinite K] [CharZero K] {cZ : Fin 8 → ℤ} {i : Fin 35}
    (hi : i ∈ agreeingIndices) (hs : SignOf cZ i) {σ : K} (hσ : σ ≠ 0) :
    IrrClass (oddP cZ σ) := by
  set B : MvPolynomial (Fin 8) K := binomialPoly i 1
  set Q := cubePull B (fun _ ↦ (σ, 1, -σ, 1))
  have hB : PolyMA B := polyMA_irrPoly (.binom i 1)
  have hQ : PolyMA Q := polyMA_cubePull _ _
  have hQe : Q = C (2 * σ) * oddP cZ σ := (two_mul_oddP_eq_cubePull hs σ).symm
  have h2σ : (2 : K) * σ ≠ 0 := mul_ne_zero two_ne_zero hσ
  have e1 : U0DeclEquiv (evalP (oddP cZ σ)) (evalP Q) := by
    rw [hQe]; exact O2SepLevelTwist.u0DeclEquiv_C_mul (polyMA_oddP cZ σ) h2σ
  have hQ0 : MvPolynomial.eval (fun _ ↦ (0 : K)) Q = 0 := by
    rw [eval_zero_eq_cf hQ, hQe, cf, coeff_C_mul, ← cf, cf_oddP, oddCoef]
    simp
  have h7 : grad Q 0 7 ≠ 0 := by
    rw [grad_zero_eq_coeff, hQe, coeff_C_mul, ← cf, cf_oddP, oddCoef]
    have h7s : (7 : Fin 8) ∈ support i := (support_complement i).2.1
    have : cZ 7 = 1 := by rw [hs 7, if_pos h7s]
    simp [this, h2σ]
  have e2 := u0DeclEquiv_cubePull_zero hQ hQ0 h7 (g := ((1 : K), -1, σ, σ))
    (by simp only [gdet]; intro h; apply h2σ; linear_combination h) one_ne_zero
  have hg : (fun _ : Fin 8 ↦ gmul ((σ : K), (1 : K), -σ, (1 : K)) (1, -1, σ, σ)) =
      fun _ ↦ (2 * σ, 0, 0, 2 * σ) := by
    funext _; simp only [gmul, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩
  have hQQ : cubePull Q (fun _ ↦ ((1 : K), -1, σ, σ)) = C ((2 * σ) ^ 8) * B := by
    rw [cubePull_cubePull hB, hg, cubePull_scalar hB]
  rw [hQQ] at e2
  have e3 := O2SepLevelTwist.u0DeclEquiv_C_mul hB (pow_ne_zero 8 h2σ)
  exact ⟨.binom i 1, ⟨hi, one_ne_zero⟩, Relation.EqvGen.trans _ _ _ e1
    (Relation.EqvGen.trans _ _ _ e2 (Relation.EqvGen.symm _ _ e3))⟩

theorem irrClass_oddP' [Infinite K] [CharZero K] {cZ : Fin 8 → ℤ} {i : Fin 35}
    (hi : i ∈ agreeingIndices) (hs : SignOf cZ i) {p q r : ℤ} (hp : p * p = 1) (hq : q * q = 1)
    (hr : r * r = 1) (hc : cZ = ![p * q * r, q * r, p * r, p * q, r, q, p, 1]) (σ : K) :
    IrrClass (oddP cZ σ) := by
  by_cases hσ : σ = 0
  · subst hσ; rw [oddP_zero]; exact irrClass_linP hp hq hr hc
  · exact irrClass_oddP hi hs hσ

theorem eval_zero_oddP (cZ : Fin 8 → ℤ) (σ : K) :
    MvPolynomial.eval (fun _ ↦ (0 : K)) (oddP cZ σ) = 0 := by
  rw [eval_zero_eq_cf (polyMA_oddP cZ σ), cf_oddP, oddCoef]
  simp

theorem grad_oddP (cZ : Fin 8 → ℤ) (σ : K) (v : Fin 8) : grad (oddP cZ σ) 0 v = cZ v := by
  rw [grad_zero_eq_coeff, ← cf, cf_oddP, oddCoef]
  simp

/-! ## The quadrics at `(−1, 1, −1)` -/

/-- The first jet at `(−1, 1, −1)`. -/
def cZd : Fin 8 → ℤ := ![1, -1, 1, -1, -1, 1, -1, 1]

/-- `Miwa = X₀X₇ − X₁X₆ + X₂X₅ − X₃X₄`. -/
def miwaP : MvPolynomial (Fin 8) K := X 0 * X 7 - X 1 * X 6 + X 2 * X 5 - X 3 * X 4

/-- `R = Q_e(1) − Miwa = X₀X₅ + X₂X₇ − X₁X₃ − X₄X₆`. -/
def rP : MvPolynomial (Fin 8) K := X 0 * X 5 + X 2 * X 7 - X 1 * X 3 - X 4 * X 6

theorem linP_cZd : (linP cZd : MvPolynomial (Fin 8) K) =
    X 0 - X 1 + X 2 - X 3 - X 4 + X 5 - X 6 + X 7 := by
  simp [linP, cZd, Fin.sum_univ_eight]; ring

theorem miwaCand_eq {a : K} (ha : a ≠ 0) :
    linP cZd + C a * miwaP = u0Transl (1 / a) (u0MiwaPoly a (-a)) := by
  have h : (C a : MvPolynomial (Fin 8) K) * C (1 / a) = 1 := by
    rw [← C_mul, mul_one_div_cancel ha, C_1]
  rw [linP_cZd]
  simp only [miwaP, u0Transl, u0MiwaPoly, map_add, map_sub, map_mul, aeval_C, aeval_X,
    algebraMap_eq, map_neg]
  linear_combination (-(X 0 - X 1 + X 2 - X 3 - X 4 + X 5 - X 6 + X 7)) * h

theorem irrClass_miwaCand {a : K} (ha : a ≠ 0) : IrrClass (linP cZd + C a * miwaP) := by
  rw [miwaCand_eq ha]
  exact irrClass_of_u0Family (k := .miwa) ⟨1 / a, a, -a, ha, neg_ne_zero.mpr ha, rfl⟩

theorem edgeCand_eq {b : K} (hb : b ≠ 0) :
    linP cZd + C b * (miwaP + rP) = C b * u0EdgeQuad 1 1 (1 / b) := by
  have h : (C b : MvPolynomial (Fin 8) K) * C (1 / b) = 1 := by
    rw [← C_mul, mul_one_div_cancel hb, C_1]
  rw [linP_cZd]
  simp only [miwaP, rP, u0EdgeQuad, C_1, one_mul]
  linear_combination (-(X 0 - X 1 + X 2 - X 3 - X 4 + X 5 - X 6 + X 7)) * h

theorem irrClass_edgeCand {b : K} (hb : b ≠ 0) : IrrClass (linP cZd + C b * (miwaP + rP)) := by
  rw [edgeCand_eq hb]
  exact irrClass_of_u0Family (k := .edge) ⟨b, 1, 1, 1 / b, hb, one_ne_zero, one_ne_zero, rfl⟩

end

end IntegrableSystems.CubeType.O2Thm5Ident
