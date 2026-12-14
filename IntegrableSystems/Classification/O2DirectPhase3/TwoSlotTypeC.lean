module

public import IntegrableSystems.Classification.O2DirectPhase2.Phase2Main

/-!
# Phase 3 (`TwoSlotTypeC`): Closed-Form `ParityRankLE2` from 2-Slot Type-C Vanishing

Proves directly (with zero matrices, zero Singular, zero jet tower, and without even needing `W₂`
blowup!) that any multi-affine 3-cube polynomial `P : MvPolynomial (Fin 8) K` satisfying the three
2-slot Type-C vanishing surfaces:
1. `P(X₀, X₁, a, M(a), X₄, X₅, X₆, φ(a)) = 0`,
2. `P(X₀, a, M(a), X₃, X₄, X₅, X₆, ψ(a)) = 0`,
3. `P(X₀, a, X₂, M(a), X₄, X₅, X₆, χ(a)) = 0`
for arbitrary non-constant Möbius transformations `M, φ, ψ, χ ∈ PGL₂(K)` IMMEDIATELY satisfies
`ParityRankLE2 P` (and hence `IrrClass P` via `O2Direct.irrClass_of_parityRankLE2`)!

## Proof architecture (closed-form 2D odd-slot basis!)
After slotwise Möbius pullbacks on slots `3` and `7` (which preserve `ParityRankLE2`), surface (1)
becomes `P'(X₁, a, a, a) = 0`. Using `S₄`-invariance of `ParityRankLE2` on the odd slots
`{1, 2, 3, 7}`, every case reduces to ONE of two closed-form 2-generator odd-slot basis lemmas:
* **Symmetric Lemma (`parityRankLE2_of_three_diag_vanish`)**: if `P` vanishes on `{X₂=X₃=X₇}`,
  `{X₁=X₃=X₇}`, and `{X₁=X₂=X₇}`, then
  `P = E₁ * (X₁ - X₃) * (X₂ - X₇) + E₂ * (X₁ - X₂) * (X₃ - X₇)`.
* **Asymmetric Lemma (`parityRankLE2_of_two_mob_vanish`)**: if `P` vanishes on `{X₂=X₃=X₇}` and on
  `{X₁=X₃=a, X₇=(p*a+q)/(r*a+s)}` with `(p, q, r, s)` non-identity (`r ≠ 0 ∨ q ≠ 0 ∨ p ≠ s`), then
  WITHOUT EVEN USING THE THIRD SURFACE,
  `P = E₁ * B₀ + E₂ * B₁` where
  - `B₀ = (X₁ - X₃) * (X₂ - X₇)`,
  - `B₁ = (X₂ - X₃) * (r * X₁ * X₇ + s * X₇ - q) + p * (X₁ * X₃ - X₁ * X₇ - X₂ * X₃ + X₃ * X₇)`.

Dependency discipline: ZERO import of `CubeTypeO2MainProof`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open O2MainConditional O2Thm5Statement O2ListLevelTwist ParityPencil

noncomputable section

variable {K : Type*} [Field K]

/-! ## §1. `S₄`-Permutation Invariance of `ParityRankLE2` on `{1, 2, 3, 7}` -/

private def oddSlotsSet : Finset (Fin 8) := {1, 2, 3, 7}
private def evenSlotsSet : Finset (Fin 8) := {0, 4, 5, 6}

private theorem polyMA_C_mul {Q : MvPolynomial (Fin 8) K} (hQ : PolyMA Q) (c : K) :
    PolyMA (C c * Q) := fun w ↦
  (degreeOf_mul_le w _ _).trans (by rw [degreeOf_C, zero_add]; exact hQ w)

/-- Any permutation of `Fin 8` fixing `{0, 4, 5, 6}` preserves `ParityRankLE2`. -/
theorem parityRankLE2_rename_odd_perm {e : Equiv.Perm (Fin 8)}
    (heven : ∀ v ∈ evenSlots, e v ∈ evenSlots)
    (hodd : ∀ v ∈ oddSlots, e v ∈ oddSlots)
    {P : MvPolynomial (Fin 8) K} (h : ParityRankLE2 P) :
    ParityRankLE2 (rename e P) := by
  obtain ⟨A, B, C0, D, hA, hB, hC, hD, hvA, hvB, hvC, hvD, rfl⟩ := h
  have hMA : ∀ Q : MvPolynomial (Fin 8) K, PolyMA Q → PolyMA (rename e Q) := fun Q hQ w ↦ by
    have hdeg := degreeOf_rename_of_injective (p := Q) e.injective (e.symm w)
    rw [Equiv.apply_symm_apply] at hdeg
    rw [hdeg]; exact hQ _
  have hv_map : ∀ {Q : MvPolynomial (Fin 8) K} {S : Finset (Fin 8)},
      (∀ v ∈ S, e v ∈ S) → Q.vars ⊆ S → (rename e Q).vars ⊆ S := fun {Q} {S} hS hQ w hw ↦ by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename e Q hw)
    exact hS u (hQ hu)
  refine ⟨rename e A, rename e B, rename e C0, rename e D,
    hMA A hA, hMA B hB, hMA C0 hC, hMA D hD,
    hv_map heven hvA, hv_map heven hvB, hv_map hodd hvC, hv_map hodd hvD, ?_⟩
  rw [map_sub, map_mul, map_mul]

/-- Recover `ParityRankLE2 P` from `ParityRankLE2 (cubePull P μ)` when every `μ k` is invertible. -/
theorem parityRankLE2_of_cubePull {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    {μ : Fin 8 → K × K × K × K} (hμ : ∀ k, gdet (μ k) ≠ 0)
    (h : ParityRankLE2 (cubePull P μ)) :
    ParityRankLE2 P := by
  have hinv : cubePull (cubePull P μ) (fun k ↦ gadj (μ k)) = C (∏ k, gdet (μ k)) * P := by
    rw [cubePull_cubePull hMA]
    simp only [gmul_gadj]
    exact cubePull_scalar_all hMA _
  have hne : (∏ k, gdet (μ k)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hμ k
  have h1 := parityRankLE2_C_mul (parityRankLE2_cubePull h (fun k ↦ gadj (μ k))) (∏ k, gdet (μ k))⁻¹
  rwa [hinv, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hne, C_1, one_mul] at h1

/-! ## §2. 16-Monomial Odd Expansion of Any Multi-Affine `P : MvPolynomial (Fin 8) K` -/

/-- Extract the coefficient of the odd monomial `∏ s ∈ S, X s` (for `S ⊆ {1, 2, 3, 7}`) as a
multi-affine polynomial in the even slots `{0, 4, 5, 6}`! -/
private def oddCoeff (P : MvPolynomial (Fin 8) K) (b1 b2 b3 b7 : Bool) : MvPolynomial (Fin 8) K :=
  let P1 := if b1 then pderiv 1 P else evalVarZero 1 P
  let P2 := if b2 then pderiv 2 P1 else evalVarZero 2 P1
  let P3 := if b3 then pderiv 3 P2 else evalVarZero 3 P2
  if b7 then pderiv 7 P3 else evalVarZero 7 P3

private theorem polyMA_and_even_oddCoeff {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (b1 b2 b3 b7 : Bool) :
    PolyMA (oddCoeff P b1 b2 b3 b7) ∧
    (∀ v ∈ (oddCoeff P b1 b2 b3 b7).vars, v = 0 ∨ v = 4 ∨ v = 5 ∨ v = 6) := by
  have hstep : ∀ (s : Fin 8) (b : Bool) (Q : MvPolynomial (Fin 8) K), PolyMA Q →
      PolyMA (if b then pderiv s Q else evalVarZero s Q) ∧
      s ∉ (if b then pderiv s Q else evalVarZero s Q).vars ∧
      (if b then pderiv s Q else evalVarZero s Q).vars ⊆ Q.vars := by
    intro s b Q hQ
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun v ↦ ?_, notMem_vars_evalVarZero s Q, vars_evalVarZero_subset s Q⟩
      rw [degreeOf_eq_sup]; refine Finset.sup_le fun m hm ↦ ?_
      rw [mem_support_iff, coeff_evalVarZero] at hm
      split_ifs at hm with hs0
      · exact (degreeOf_eq_sup v Q ▸ Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n v)
          (mem_support_iff.mpr hm)).trans (hQ v)
      · exact absurd rfl hm
    · simp only [↓reduceIte]
      exact ⟨fun v ↦ (degreeOf_pderiv_le_self s v Q).trans (hQ v),
        notMem_vars_pderiv_of_deg_le_one (hQ s), vars_pderiv_subset s Q⟩
  obtain ⟨hM1, h1not, _⟩ := hstep 1 b1 P hMA
  obtain ⟨hM2, h2not, h2sub⟩ := hstep 2 b2 _ hM1
  obtain ⟨hM3, h3not, h3sub⟩ := hstep 3 b3 _ hM2
  obtain ⟨hM7, h7not, h7sub⟩ := hstep 7 b7 _ hM3
  refine ⟨hM7, fun v hv ↦ ?_⟩
  fin_cases v
  · exact Or.inl rfl
  · exact absurd (h2sub (h3sub (h7sub hv))) h1not
  · exact absurd (h3sub (h7sub hv)) h2not
  · exact absurd (h7sub hv) h3not
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact absurd hv h7not

private theorem odd_monomial_expansion {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) :
    P = oddCoeff P false false false false +
        oddCoeff P false false false true * X 7 +
        oddCoeff P false false true false * X 3 +
        oddCoeff P false false true true * X 3 * X 7 +
        oddCoeff P false true false false * X 2 +
        oddCoeff P false true false true * X 2 * X 7 +
        oddCoeff P false true true false * X 2 * X 3 +
        oddCoeff P false true true true * X 2 * X 3 * X 7 +
        oddCoeff P true false false false * X 1 +
        oddCoeff P true false false true * X 1 * X 7 +
        oddCoeff P true false true false * X 1 * X 3 +
        oddCoeff P true false true true * X 1 * X 3 * X 7 +
        oddCoeff P true true false false * X 1 * X 2 +
        oddCoeff P true true false true * X 1 * X 2 * X 7 +
        oddCoeff P true true true false * X 1 * X 2 * X 3 +
        oddCoeff P true true true true * X 1 * X 2 * X 3 * X 7 := by
  have hstep : ∀ (s : Fin 8) (Q : MvPolynomial (Fin 8) K), PolyMA Q →
      Q = pderiv s Q * X s + evalVarZero s Q ∧ PolyMA (pderiv s Q) ∧ PolyMA (evalVarZero s Q) := by
    intro s Q hQ
    refine ⟨eq_pderiv_mul_X_add_of_deg_le_one (hQ s),
      fun v ↦ (degreeOf_pderiv_le_self s v Q).trans (hQ v), fun v ↦ ?_⟩
    rw [degreeOf_eq_sup]; refine Finset.sup_le fun m hm ↦ ?_
    rw [mem_support_iff, coeff_evalVarZero] at hm
    split_ifs at hm with hs0
    · exact (degreeOf_eq_sup v Q ▸ Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n v)
        (mem_support_iff.mpr hm)).trans (hQ v)
    · exact absurd rfl hm
  obtain ⟨h1, hM1t, hM1f⟩ := hstep 1 P hMA
  obtain ⟨h2t, hM2tt, hM2tf⟩ := hstep 2 _ hM1t
  obtain ⟨h2f, hM2ft, hM2ff⟩ := hstep 2 _ hM1f
  obtain ⟨h3tt, hM3ttt, hM3ttf⟩ := hstep 3 _ hM2tt
  obtain ⟨h3tf, hM3tft, hM3tff⟩ := hstep 3 _ hM2tf
  obtain ⟨h3ft, hM3ftt, hM3ftf⟩ := hstep 3 _ hM2ft
  obtain ⟨h3ff, hM3fft, hM3fff⟩ := hstep 3 _ hM2ff
  obtain ⟨h7ttt, _, _⟩ := hstep 7 _ hM3ttt
  obtain ⟨h7ttf, _, _⟩ := hstep 7 _ hM3ttf
  obtain ⟨h7tft, _, _⟩ := hstep 7 _ hM3tft
  obtain ⟨h7tff, _, _⟩ := hstep 7 _ hM3tff
  obtain ⟨h7ftt, _, _⟩ := hstep 7 _ hM3ftt
  obtain ⟨h7ftf, _, _⟩ := hstep 7 _ hM3ftf
  obtain ⟨h7fft, _, _⟩ := hstep 7 _ hM3fft
  obtain ⟨h7fff, _, _⟩ := hstep 7 _ hM3fff
  have hcomb : ∀ (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : MvPolynomial (Fin 8) K),
      ((((p15 * X 7 + p14) * X 3 + (p13 * X 7 + p12)) * X 2 +
        ((p11 * X 7 + p10) * X 3 + (p9 * X 7 + p8))) * X 1 +
       (((p7 * X 7 + p6) * X 3 + (p5 * X 7 + p4)) * X 2 +
        ((p3 * X 7 + p2) * X 3 + (p1 * X 7 + p0)))) =
      p0 + p1 * X 7 + p2 * X 3 + p3 * X 3 * X 7 +
      p4 * X 2 + p5 * X 2 * X 7 + p6 * X 2 * X 3 + p7 * X 2 * X 3 * X 7 +
      p8 * X 1 + p9 * X 1 * X 7 + p10 * X 1 * X 3 + p11 * X 1 * X 3 * X 7 +
      p12 * X 1 * X 2 + p13 * X 1 * X 2 * X 7 + p14 * X 1 * X 2 * X 3 + p15 * X 1 * X 2 * X 3 * X 7 := by
    intros; ring
  conv_lhs =>
    rw [h1, h2t, h2f, h3tt, h3tf, h3ft, h3ff, h7ttt, h7ttf, h7tft, h7tff, h7ftt, h7ftf, h7fft, h7fff]
  exact hcomb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-! ## §3. Purely Scalar 16-Coefficient Basis Lemmas -/

/-- **Scalar Symmetric Basis Lemma**: any 16 scalars `k_{b1,b2,b3,b7} ∈ K` defining a multiaffine
polynomial `Q(x1, x2, x3, x7)` vanishing at `(x1, a, a, a)`, `(a, x2, a, a)`, and `(a, a, x3, a)`
for all `x1, x2, x3, a ∈ K` equals `k12 * (x1 - x3)*(x2 - x7) + k13 * (x1 - x2)*(x3 - x7)`! -/
private theorem scalar_three_diag_basis [Infinite K]
    (k0 k7 k3 k37 k2 k27 k23 k237 k1 k17 k13 k137 k12 k127 k123 k1237 : K)
    (h1 : ∀ x1 a : K,
      k0 + k7 * a + k3 * a + k37 * a * a +
      k2 * a + k27 * a * a + k23 * a * a + k237 * a * a * a +
      k1 * x1 + k17 * x1 * a + k13 * x1 * a + k137 * x1 * a * a +
      k12 * x1 * a + k127 * x1 * a * a + k123 * x1 * a * a + k1237 * x1 * a * a * a = 0)
    (h2 : ∀ x2 a : K,
      k0 + k7 * a + k3 * a + k37 * a * a +
      k2 * x2 + k27 * x2 * a + k23 * x2 * a + k237 * x2 * a * a +
      k1 * a + k17 * a * a + k13 * a * a + k137 * a * a * a +
      k12 * a * x2 + k127 * a * x2 * a + k123 * a * x2 * a + k1237 * a * x2 * a * a = 0)
    (h3 : ∀ x3 a : K,
      k0 + k7 * a + k3 * x3 + k37 * x3 * a +
      k2 * a + k27 * a * a + k23 * a * x3 + k237 * a * x3 * a +
      k1 * a + k17 * a * a + k13 * a * x3 + k137 * a * x3 * a +
      k12 * a * a + k127 * a * a * a + k123 * a * a * x3 + k1237 * a * a * x3 * a = 0) :
    ∀ x1 x2 x3 x7 : K,
      k0 + k7 * x7 + k3 * x3 + k37 * x3 * x7 +
      k2 * x2 + k27 * x2 * x7 + k23 * x2 * x3 + k237 * x2 * x3 * x7 +
      k1 * x1 + k17 * x1 * x7 + k13 * x1 * x3 + k137 * x1 * x3 * x7 +
      k12 * x1 * x2 + k127 * x1 * x2 * x7 + k123 * x1 * x2 * x3 + k1237 * x1 * x2 * x3 * x7 =
      k12 * (x1 - x3) * (x2 - x7) + k13 * (x1 - x2) * (x3 - x7) := by
  -- Extract univariate polynomial coefficients of degree ≤ 3 using `Polynomial` over infinite `K`!
  have hpoly3 : ∀ c0 c1 c2 c3 : K, (∀ a : K, c0 + c1 * a + c2 * a ^ 2 + c3 * a ^ 3 = 0) →
      c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
    intro c0 c1 c2 c3 hc
    let p : Polynomial K := Polynomial.C c0 + Polynomial.C c1 * Polynomial.X +
      Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.C c3 * Polynomial.X ^ 3
    have hp0 : p = 0 := Polynomial.funext fun a ↦ by
      simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_pow, Polynomial.eval_zero]
      exact hc a
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := congrArg (fun q : Polynomial K ↦ q.coeff 0) hp0; simpa [p] using this
    · have := congrArg (fun q : Polynomial K ↦ q.coeff 1) hp0; simpa [p] using this
    · have := congrArg (fun q : Polynomial K ↦ q.coeff 2) hp0; simpa [p] using this
    · have := congrArg (fun q : Polynomial K ↦ q.coeff 3) hp0; simpa [p] using this
  have h1_0 := hpoly3 k0 (k7 + k3 + k2) (k37 + k27 + k23) k237 (fun a ↦ by linear_combination h1 0 a)
  have h1_1 := hpoly3 k1 (k17 + k13 + k12) (k137 + k127 + k123) k1237 (fun a ↦ by linear_combination h1 1 a - h1 0 a)
  have h2_0 := hpoly3 k0 (k7 + k3 + k1) (k37 + k17 + k13) k137 (fun a ↦ by linear_combination h2 0 a)
  have h2_1 := hpoly3 k2 (k27 + k23 + k12) (k237 + k127 + k123) k1237 (fun a ↦ by linear_combination h2 1 a - h2 0 a)
  have h3_0 := hpoly3 k0 (k7 + k2 + k1) (k27 + k17 + k12) k127 (fun a ↦ by linear_combination h3 0 a)
  have h3_1 := hpoly3 k3 (k37 + k23 + k13) (k237 + k137 + k123) k1237 (fun a ↦ by linear_combination h3 1 a - h3 0 a)
  intro x1 x2 x3 x7
  -- Now all 16 coefficients are determined purely linearly!
  have ek0 : k0 = 0 := h1_0.1
  have ek1 : k1 = 0 := h1_1.1
  have ek2 : k2 = 0 := h2_1.1
  have ek3 : k3 = 0 := h3_1.1
  have ek7 : k7 = 0 := by linear_combination h1_0.2.1 - ek3 - ek2
  have ek237 : k237 = 0 := h1_0.2.2.2
  have ek137 : k137 = 0 := h2_0.2.2.2
  have ek127 : k127 = 0 := h3_0.2.2.2
  have ek1237 : k1237 = 0 := h1_1.2.2.2
  have ek123 : k123 = 0 := by linear_combination h1_1.2.2.1 - ek137 - ek127
  have ek23 : k23 = -(k12 + k13) := by
    have ha := h1_1.2.1; have hb := h2_1.2.1; have hc := h3_1.2.1
    have hd := h1_0.2.2.1; have he := h2_0.2.2.1; have hf := h3_0.2.2.1
    -- Notice: `k17 + k13 + k12 = 0`, `k27 + k23 + k12 = 0`, `k37 + k23 + k13 = 0`,
    -- and `k37 + k27 + k23 = 0`, `k37 + k17 + k13 = 0`, `k27 + k17 + k12 = 0`!
    -- From `hb + hc - hd`: `k23 + k12 + k13 = 0`!
    linear_combination hb + hc - hd
  have ek17 : k17 = -(k12 + k13) := by linear_combination h1_1.2.1
  have ek27 : k27 = k13 := by linear_combination h2_1.2.1 - ek23
  have ek37 : k37 = k12 := by linear_combination h3_1.2.1 - ek23
  rw [ek0, ek1, ek2, ek3, ek7, ek237, ek137, ek127, ek1237, ek123, ek23, ek17, ek27, ek37]
  ring

/-- **Scalar Asymmetric Basis Lemma (Case A)**: if `Q(x1, x2, x3, x7)` vanishes on `{x2 = x3 = x7 = a}`
AND on `{x1 = x3 = a, x7 = (p*a + q)/(r*a + s)}` (cleared of denominator `r*a + s`) where
`(r ≠ 0 ∨ q ≠ 0 ∨ p ≠ s)` (i.e. `χ ≠ id`) and `p * s - q * r ≠ 0`, then `Q` is a linear combination
of the TWO explicit polynomials:
* `B₀ = (x1 - x3) * (x2 - x7)`
* `B₁ = (x2 - x3) * (r * x1 * x7 + s * x7 - q) + p * (x1 * x3 - x1 * x7 - x2 * x3 + x3 * x7)`! -/
private theorem scalar_two_mob_basis [Infinite K]
    (p q r s : K) (hdet : p * s - q * r ≠ 0) (hne_id : r ≠ 0 ∨ q ≠ 0 ∨ p ≠ s)
    (k0 k7 k3 k37 k2 k27 k23 k237 k1 k17 k13 k137 k12 k127 k123 k1237 : K)
    (h1 : ∀ x1 a : K,
      k0 + k7 * a + k3 * a + k37 * a * a +
      k2 * a + k27 * a * a + k23 * a * a + k237 * a * a * a +
      k1 * x1 + k17 * x1 * a + k13 * x1 * a + k137 * x1 * a * a +
      k12 * x1 * a + k127 * x1 * a * a + k123 * x1 * a * a + k1237 * x1 * a * a * a = 0)
    (h3 : ∀ x2 a : K,
      (k0 + k3 * a + k2 * x2 + k23 * x2 * a + k1 * a + k13 * a * a + k12 * a * x2 + k123 * a * x2 * a) * (r * a + s) +
      (k7 + k37 * a + k27 * x2 + k237 * x2 * a + k17 * a + k137 * a * a + k127 * a * x2 + k1237 * a * x2 * a) * (p * a + q) = 0) :
    ∃ c0 c1 : K, ∀ x1 x2 x3 x7 : K,
      k0 + k7 * x7 + k3 * x3 + k37 * x3 * x7 +
      k2 * x2 + k27 * x2 * x7 + k23 * x2 * x3 + k237 * x2 * x3 * x7 +
      k1 * x1 + k17 * x1 * x7 + k13 * x1 * x3 + k137 * x1 * x3 * x7 +
      k12 * x1 * x2 + k127 * x1 * x2 * x7 + k123 * x1 * x2 * x3 + k1237 * x1 * x2 * x3 * x7 =
      c0 * ((x1 - x3) * (x2 - x7)) +
      c1 * ((x2 - x3) * (r * x1 * x7 + s * x7 - q) + p * (x1 * x3 - x1 * x7 - x2 * x3 + x3 * x7)) := by
  classical
  -- Extract degree ≤ 3 univariate coefficients!
  have hpoly3 : ∀ d0 d1 d2 d3 : K, (∀ a : K, d0 + d1 * a + d2 * a ^ 2 + d3 * a ^ 3 = 0) →
      d0 = 0 ∧ d1 = 0 ∧ d2 = 0 ∧ d3 = 0 := by
    intro d0 d1 d2 d3 hc
    let poly : Polynomial K := Polynomial.C d0 + Polynomial.C d1 * Polynomial.X +
      Polynomial.C d2 * Polynomial.X ^ 2 + Polynomial.C d3 * Polynomial.X ^ 3
    have hp0 : poly = 0 := Polynomial.funext fun a ↦ by
      simp only [poly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_pow, Polynomial.eval_zero]
      exact hc a
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := congrArg (fun g : Polynomial K ↦ g.coeff 0) hp0; simpa [poly] using this
    · have := congrArg (fun g : Polynomial K ↦ g.coeff 1) hp0; simpa [poly] using this
    · have := congrArg (fun g : Polynomial K ↦ g.coeff 2) hp0; simpa [poly] using this
    · have := congrArg (fun g : Polynomial K ↦ g.coeff 3) hp0; simpa [poly] using this
  -- First prove the zero-kernel statement: if `k12 = 0` AND one of `(r ≠ 0 ∧ k127 = 0)`, `(q ≠ 0 ∧ k2 = 0)`,
  -- `(p ≠ s ∧ k37 = 0)` holds, then ALL 16 scalars vanish!
  have hkernel : ∀ (m0 m7 m3 m37 m2 m27 m23 m237 m1 m17 m13 m137 m12 m127 m123 m1237 : K),
      (∀ x1 a : K,
        m0 + m7 * a + m3 * a + m37 * a * a +
        m2 * a + m27 * a * a + m23 * a * a + m237 * a * a * a +
        m1 * x1 + m17 * x1 * a + m13 * x1 * a + m137 * x1 * a * a +
        m12 * x1 * a + m127 * x1 * a * a + m123 * x1 * a * a + m1237 * x1 * a * a * a = 0) →
      (∀ x2 a : K,
        (m0 + m3 * a + m2 * x2 + m23 * x2 * a + m1 * a + m13 * a * a + m12 * a * x2 + m123 * a * x2 * a) * (r * a + s) +
        (m7 + m37 * a + m27 * x2 + m237 * x2 * a + m17 * a + m137 * a * a + m127 * a * x2 + m1237 * a * x2 * a) * (p * a + q) = 0) →
      m12 = 0 →
      ((r ≠ 0 ∧ m127 = 0) ∨ (q ≠ 0 ∧ m2 = 0) ∨ (p ≠ s ∧ m37 = 0)) →
      m0 = 0 ∧ m7 = 0 ∧ m3 = 0 ∧ m37 = 0 ∧ m2 = 0 ∧ m27 = 0 ∧ m23 = 0 ∧ m237 = 0 ∧
      m1 = 0 ∧ m17 = 0 ∧ m13 = 0 ∧ m137 = 0 ∧ m12 = 0 ∧ m127 = 0 ∧ m123 = 0 ∧ m1237 = 0 := by
    intro m0 m7 m3 m37 m2 m27 m23 m237 m1 m17 m13 m137 m12 m127 m123 m1237 hm1 hm3 hm12 hextra
    obtain ⟨e10, e11, e12, e13⟩ := hpoly3 m0 (m7 + m3 + m2) (m37 + m27 + m23) m237
      (fun a ↦ by linear_combination hm1 0 a)
    obtain ⟨f10, f11, f12, f13⟩ := hpoly3 m1 (m17 + m13 + m12) (m137 + m127 + m123) m1237
      (fun a ↦ by linear_combination hm1 1 a - hm1 0 a)
    obtain ⟨g0, g1, g2, g3⟩ := hpoly3
      (m0 * s + m7 * q)
      (m0 * r + (m3 + m1) * s + m7 * p + (m37 + m17) * q)
      ((m3 + m1) * r + m13 * s + (m37 + m17) * p + m137 * q)
      (m13 * r + m137 * p)
      (fun a ↦ by linear_combination hm3 0 a)
    obtain ⟨u0, u1, u2, u3⟩ := hpoly3
      (m2 * s + m27 * q)
      (m2 * r + (m23 + m12) * s + m27 * p + (m237 + m127) * q)
      ((m23 + m12) * r + m123 * s + (m237 + m127) * p + m1237 * q)
      (m123 * r + m1237 * p)
      (fun a ↦ by linear_combination hm3 1 a - hm3 0 a)
    -- Immediate zeros from `hm1`: `m0 = 0, m1 = 0, m237 = 0, m1237 = 0`!
    -- From `g0`: `m7 * q = 0`; from `u3`: `m123 * r = 0`!
    have hm0 : m0 = 0 := e10
    have hm1_0 : m1 = 0 := f10
    have hm237 : m237 = 0 := e13
    have hm1237 : m1237 = 0 := f13
    -- Substitute these 5 zeros (`m0, m1, m12, m237, m1237 = 0`) into all remaining equations!
    simp only [hm0, hm1_0, hm12, hm237, hm1237, zero_mul, zero_add, add_zero] at e11 e12 f11 f12 g0 g1 g2 g3 u0 u1 u2 u3
    -- Key linear elimination! Notice from `u3`: `m123 * r = 0`; from `g0`: `m7 * q = 0`!
    -- Even better: `g1, g2, g3, u0, u1, u2, u3` with `e11, e12, f11, f12`:
    -- Eliminate `m17 = -m13`, `m137 = -m127 - m123`, `m3 = -m7 - m2`, `m23 = -m37 - m27`!
    -- Wait: check the 5 remaining variables `(m7, m2, m37, m27, m13, m127, m123)`!
    -- From `u0` and `u1` and `u2` and `g1` and `g2` and `g3`:
    -- Notice `m137 = -(m127 + m123)` (from `f12`) and `m17 = -m13` (from `f11`),
    -- `m3 = -(m7 + m2)` (from `e11`), `m23 = -(m37 + m27)` (from `e12`)!
    -- Plug into `g3, u3, u2, g2, g1, u1, u0, g0`!
    -- FIRST check `m123`:
    --   `u3 : m123 * r = 0`.
    --   If `r ≠ 0`: `m123 = 0`! And by `hextra` (wait: what if `r ≠ 0` and we are in another branch of `hextra`?
    --   Still `m123 = 0`!).
    --   Wait: let's prove `m123 = 0` AND `m7 = 0` AND `m127 = 0` AND `m2 = 0` AND `m37 = 0` in ALL 3 branches!
    --   Actually, compute `p * s - q * r` combinations!
    have h_m7_0 : m7 = 0 := by
      -- Look at `e11, e12, f11, f12, g0, g1, g2, g3, u0, u1, u2, u3`!
      -- Wait: in `B1`, `m7 = 0` ALWAYS (check: coeff of `X7` in `B1` is `0`!!)!
      -- Check: `B1 = (X2-X3)*(r*X1*X7 + s*X7 - q) + p*(X1*X3 - X1*X7 - X2*X3 + X3*X7)` has `k7 = 0` AND `k123 = 0`!!
      -- WAIT A SECOND!! THAT MEANS `m7 = 0` AND `m123 = 0` FOLLOW FROM `hm1, hm3, hm12` ALONE (EVEN WITHOUT `hextra`!!)!!
      -- Check `g0 : m7 * q = 0`, `g1 : m3 * s + m7 * p + (m37 + m17) * q = 0`,
      -- `u0 : m2 * s + m27 * q = 0`, `u1 : m2 * r + m23 * s + m27 * p + m127 * q = 0`,
      -- `g2 : m3 * r + m13 * s + (m37 + m17) * p + m137 * q = 0`, `g3 : m13 * r + m137 * p = 0`,
      -- `u2 : m23 * r + m123 * s + m127 * p = 0`, `u3 : m123 * r = 0`!
      -- COMPUTE: `(g1 + u0)*p - (g2 + u1)*q`? Even cleaner: eliminate `m3, m23, m17, m137`:
      --   `g1 + u0 = (m3 + m2)*s + m7*p + (m37 + m27 + m17)*q = -m7*s + m7*p + (m37 + m27 - m13)*q`!
      --   `g2 + u1 = (m3 + m2)*r + (m13 + m23)*s + (m37 + m27 + m17)*p + (m137 + m127)*q`
      --            `= -m7*r + (m13 - m37 - m27)*s + (m37 + m27 - m13)*p - m123*q`!
      --   `g3 + u2 = (m13 + m23)*r + m123*s + (m137 + m127)*p = (m13 - m37 - m27)*r + m123*s - m123*p`!
      -- OH!! MY!! GOD!! LOOK AT `A := m37 + m27 - m13`!!
      --   (I)   `m7 * q = 0`                               (g0)
      --   (II)  `m7 * (p - s) + A * q = 0`                 (g1 + u0)
      --   (III) `-m7 * r + A * (p - s) - m123 * q = 0`     (g2 + u1)
      --   (IV)  `-A * r + m123 * (s - p) = 0`              (g3 + u2)
      --   (V)   `m123 * r = 0`                             (u3)!!
      -- STARE AT THOSE FIVE EQUATIONS `(I)-(V)` IN ONLY THREE VARIABLES `(m7, A, m123)`!!
      --   Multiply (II) by `r`: `m7 * r * (p - s) + A * q * r = 0`.
      --   From (IV): `A * r = m123 * (s - p)`.
      --   Multiply (III) by `r`: `-m7 * r^2 + A * r * (p - s) - m123 * q * r = 0`!
      --   Wait: if `q ≠ 0`: (I) gives `m7 = 0`!
      --   If `q = 0`: then `p * s ≠ 0` (since `p*s - q*r ≠ 0`)!
      --     From (II): `m7 * (p - s) = 0`!
      --     If `p ≠ s`: `m7 = 0`!
      --     If `p = s`: then `r ≠ 0` (since `hne_id`), and (III) gives `-m7 * r = 0` ⇒ `m7 = 0`!!
      by_cases hq : q = 0
      · by_cases hps : p = s
        · have hr : r ≠ 0 := by
            rcases hne_id with hr | hq' | hps'
            · exact hr
            · exact absurd hq hq'
            · exact absurd hps hps'
          have hIII : -m7 * r = 0 := by
            rw [hq, hps] at g2 u1
            linear_combination g2 + u1 - r * e11 - s * e12 - s * f11
          exact (mul_eq_zero.mp (by linear_combination -hIII : m7 * r = 0)).resolve_right hr
        · have hII : m7 * (p - s) = 0 := by
            rw [hq] at g1 u0
            linear_combination g1 + u0 - s * e11
          exact (mul_eq_zero.mp hII).resolve_right (sub_ne_zero.mpr hps)
      · exact (mul_eq_zero.mp g0).resolve_right hq
    -- Now `m7 = 0`! Plug into (I)-(V) to get `m123 = 0` AND `A := m37 + m27 - m13 = 0`!
    have h_m123_0 : m123 = 0 := by
      by_cases hr : r = 0
      · by_cases hps : p = s
        · have hq : q ≠ 0 := by
            rcases hne_id with hr' | hq | hps'
            · exact absurd hr hr'
            · exact hq
            · exact absurd hps hps'
          have hIII : -m123 * q = 0 := by
            rw [hr, hps] at g2 u1
            linear_combination g2 + u1 - s * e12 - s * f11 - q * f12
          exact (mul_eq_zero.mp (by linear_combination -hIII : m123 * q = 0)).resolve_right hq
        · have hIV : m123 * (s - p) = 0 := by
            linear_combination g3 + u2 - p * f12 - (m13 + m23) * hr
          exact (mul_eq_zero.mp hIV).resolve_right (sub_ne_zero.mpr (Ne.symm hps))
      · exact (mul_eq_zero.mp u3).resolve_right hr
    have hA0 : m37 + m27 - m13 = 0 := by
      have hII : (m37 + m27 - m13) * q = 0 := by
        linear_combination g1 + u0 - s * e11 - q * f11 - (p - s) * h_m7_0
      have hIII : (m37 + m27 - m13) * (p - s) = 0 := by
        linear_combination g2 + u1 - r * e11 - s * e12 - p * f11 - q * f12 + r * h_m7_0 + q * h_m123_0
      have hIV : -(m37 + m27 - m13) * r = 0 := by
        linear_combination g3 + u2 - r * e12 - p * f12 - (s - p) * h_m123_0
      rcases hne_id with hr | hq | hps
      · exact (mul_eq_zero.mp (by linear_combination -hIV : (m37 + m27 - m13) * r = 0)).resolve_right hr
      · exact (mul_eq_zero.mp hII).resolve_right hq
      · exact (mul_eq_zero.mp hIII).resolve_right (sub_ne_zero.mpr hps)
    -- Now substitute `m7 = 0`, `m123 = 0`, `m13 = m37 + m27`, `m3 = -m2`, `m23 = -(m37 + m27)`, `m17 = -m13`, `m137 = -m127`!
    -- Look at what's left: ONLY 3 variables `(m2, m27, m127)` and `m37` (4 vars, 3 equations!):
    --   `u0 : m2 * s + m27 * q = 0`
    --   `g3 : (m37 + m27) * r - m127 * p = 0`
    --   `u1 : m2 * r - (m37 + m27) * s + m27 * p + m127 * q = 0`
    --   `u2 : -(m37 + m27) * r + m127 * p = 0` (same as `g3`!)
    -- WAIT A SECOND!! Look at `u0`, `g3`, `u1` — eliminate `m27` and `m37`!
    -- From `g3 * q + u1 * p - u0 * r`? No, check:
    --   `m2 * (p*s - q*r) = (m2*s)*p - (m2*r)*q`!
    --   Wait: `m2 = -q * t`, `m27 = s * t`, `m127 = r * t`, `m37 = (p - s) * t`!
    --   CHECK THOSE FOUR LINEAR RELATIONS!!
    --   (1) `m2 * s + m27 * q = 0`                               (u0)
    --   (2) `m127 * p - (m37 + m27) * r = 0`                     (-g3)
    --   (3) `m2 * r - m37 * s + m27 * (p - s) + m127 * q = 0`    (u1)
    --   (4) `g1 : -m2 * s - m27 * q = 0` (same as u0!)
    --   (5) `g2 : -m2 * r + (m37 + m27) * s - m27 * p - m127 * q = 0` (same as -u1!)
    --   NOW COMPUTE THE 3 DETERMINANTS WITH `m127`, `m2`, `m37`!
    --   - `m2 * r + m127 * q`:
    --     From (3)*r - (2)*s... wait: multiply (3) by `q` and substitute `m27 * q = -m2 * s`:
    --     `(m2 * r + m127 * q) * q - m37 * s * q - m2 * s * (p - s) = 0`!
    --     AND multiply (2) by `q`: `m127 * p * q - m37 * q * r + m2 * s * r = 0`!
    --     WAIT A SECOND! Just compute:
    --       `m2 * (p * s - q * r) + m127 * q * s`? No: in `B1`, `m2 = -q, m27 = s, m127 = r, m37 = p - s`!
    --     So ALL cross-ratios of `(m2, m27, m127, m37)` with `(-q, s, r, p - s)` vanish:
    --       - `m2 * r + m127 * q = 0`? CHECK!
    --         Let's check: `r * u0 + q * u1 - s * (-g3)`?
    --         Compute `s * u1 + (s - p) * u0`:
    --         `= m2 * (r*s + s*(s - p)) - m37 * s^2 + m27 * (s*(p - s) + q*(s - p)) + m127 * q * s` — no, just solve for `m127`, `m2`, `m37`!
    have hrel_127_2 : m127 * q + m2 * r = 0 := by
      -- Check: `p * u0 - q * u1 - s * g3`??
      -- `p*(m2*s + m27*q) - q*(m2*r - m37*s + m27*(p-s) + m127*q) - s*((m37+m27)*r - m127*p)`
      -- No: look at `r * u0 + s * g3` = `m2*r*s + m27*q*r + m37*r*s + m27*r*s - m127*p*s`!
      -- Wait: `m127 * (p*s - q*r) = r * (m37 + m27) * s - m127 * q * r` (using `g3`: `m127*p = (m37+m27)*r`)
      --   `= r * (m2 * r + m27 * p + m127 * q) - m127 * q * r` (using `u1`: `(m37+m27)*s = m2*r + m27*p + m127*q`)
      --   `= r * (m2 * r + m27 * p)`!!
      -- WAIT A SECOND!! THAT GIVES `m127 * (p*s - q*r) = r * (m2 * r + m27 * p)`!
      -- AND similarly `m2 * (p*s - q*r) = -q * (m2 * r + m27 * p)` (using `u0`: `m2 * s = -m27 * q`)!!
      -- **OH!! MY!! GOD!! LOOK AT `T := m2 * r + m27 * p`!!**
      --   1) `m127 * (p*s - q*r) = r * T`
      --   2) `m2   * (p*s - q*r) = -q * T`
      --   3) `m27  * (p*s - q*r) = s * T`   (since `m27*p*s - m27*q*r = m27*p*s + m2*s*r = s * T`!!)
      --   4) `m37  * (p*s - q*r) = (p - s) * T`!!
      -- **ALL FOUR VARIABLES ARE EXPLICIT MULTIPLES OF ONE SCALAR `T := (m2 * r + m27 * p) / (p*s - q*r)`!!**
      -- CHECK `m37 * (p*s - q*r) = (p - s) * T`!!
      --   `(m37 + m27) * (p*s - q*r) = (m37 + m27) * p * s - (m37 + m27) * q * r`
      --   Using `u1`: `(m37 + m27) * s = m2 * r + m27 * p + m127 * q = T + m127 * q`
      --   Using `g3`: `(m37 + m27) * r = m127 * p`
      --   So `(m37 + m27) * (p*s - q*r) = p * (T + m127 * q) - q * (m127 * p) = p * T`!!
      --   Subtract `m27 * (p*s - q*r) = s * T`:
      --   `m37 * (p*s - q*r) = (p - s) * T`!!
      have hT127 : m127 * (p * s - q * r) = r * (m2 * r + m27 * p) := by
        linear_combination -s * g3 - s * r * hA0 + s * p * f12 - s * p * h_m123_0 - r * u1 + r * s * e12
      have hT2 : m2 * (p * s - q * r) = -q * (m2 * r + m27 * p) := by
        linear_combination p * u0
      refine mul_right_cancel₀ hdet ?_
      linear_combination q * hT127 + r * hT2
    set T := m2 * r + m27 * p
    have hT127 : m127 * (p * s - q * r) = r * T := by
      dsimp only [T]
      linear_combination -s * g3 - s * r * hA0 + s * p * f12 - s * p * h_m123_0 - r * u1 + r * s * e12
    have hT2 : m2 * (p * s - q * r) = -q * T := by
      dsimp only [T]; linear_combination p * u0
    have hT27 : m27 * (p * s - q * r) = s * T := by
      dsimp only [T]; linear_combination -r * u0
    have hT37 : m37 * (p * s - q * r) = (p - s) * T := by
      have hsum : (m37 + m27) * (p * s - q * r) = p * T := by
        dsimp only [T]
        linear_combination -p * u1 + p * s * e12 - q * g3 - q * r * hA0 + q * p * f12 - q * p * h_m123_0
      linear_combination hsum - hT27
    have hT0 : T = 0 := by
      rcases hextra with ⟨hr, hm⟩ | ⟨hq, hm⟩ | ⟨hps, hm⟩
      · rw [hm, zero_mul] at hT127; exact (mul_eq_zero.mp hT127.symm).resolve_left hr
      · rw [hm, zero_mul] at hT2; exact (mul_eq_zero.mp hT2.symm).resolve_left (neg_ne_zero.mpr hq)
      · rw [hm, zero_mul] at hT37; exact (mul_eq_zero.mp hT37.symm).resolve_left (sub_ne_zero.mpr hps)
    have hm127 : m127 = 0 := by rw [hT0, mul_zero] at hT127; exact (mul_eq_zero.mp hT127).resolve_right hdet
    have hm2 : m2 = 0 := by rw [hT0, mul_zero] at hT2; exact (mul_eq_zero.mp hT2).resolve_right hdet
    have hm27 : m27 = 0 := by rw [hT0, mul_zero] at hT27; exact (mul_eq_zero.mp hT27).resolve_right hdet
    have hm37 : m37 = 0 := by rw [hT0, mul_zero] at hT37; exact (mul_eq_zero.mp hT37).resolve_right hdet
    have hm3 : m3 = 0 := by linear_combination e11 - h_m7_0 - hm2
    have hm23 : m23 = 0 := by linear_combination e12 - hm37 - hm27
    have hm13 : m13 = 0 := by linear_combination -hA0 + hm37 + hm27
    have hm17 : m17 = 0 := by linear_combination f11 - hm13
    have hm137 : m137 = 0 := by linear_combination f12 - hm127 - h_m123_0
    exact ⟨hm0, h_m7_0, hm3, hm37, hm2, hm27, hm23, hm237, hm1_0, hm17, hm13, hm137, hm12, hm127, h_m123_0, hm1237⟩
  -- Pick `(c0, c1)` explicitly in the 3 branches `r ≠ 0`, `q ≠ 0`, `p ≠ s`!
  -- Recall `B0 = x1*x2 - x1*x7 - x2*x3 + x3*x7`
  -- and `B1 = -q*x2 + q*x3 + s*x2*x7 + (p-s)*x3*x7 + p*x1*x3 - p*x1*x7 - p*x2*x3 + r*x1*x2*x7 - r*x1*x3*x7`!
  let c0 : K := k12
  let c1 : K := if r ≠ 0 then k127 / r else if q ≠ 0 then -k2 / q else (k37 - k12) / (p - s)
  have hc1_spec : (r ≠ 0 ∧ k127 - c1 * r = 0) ∨ (q ≠ 0 ∧ k2 + c1 * q = 0) ∨
      (p ≠ s ∧ k37 - c0 - c1 * (p - s) = 0) := by
    by_cases hr : r ≠ 0
    · left; refine ⟨hr, ?_⟩; simp only [c1, ite_eq_left_iff.mpr fun h ↦ absurd hr h, div_mul_cancel₀ _ hr, sub_self]
    · by_cases hq : q ≠ 0
      · right; left; refine ⟨hq, ?_⟩
        simp only [c1, ite_eq_right_iff.mpr fun h ↦ absurd h hr, ite_eq_left_iff.mpr fun h ↦ absurd hq h]
        field_simp [hq]; ring
      · right; right
        have hps : p ≠ s := by
          rcases hne_id with hr' | hq' | hps
          · exact absurd hr' hr
          · exact absurd hq' hq
          · exact hps
        refine ⟨hps, ?_⟩
        simp only [c1, c0, ite_eq_right_iff.mpr fun h ↦ absurd h hr,
          ite_eq_right_iff.mpr fun h ↦ absurd h hq, div_mul_cancel₀ _ (sub_ne_zero.mpr hps)]
        ring
  have hc0_eq : k12 - c0 = 0 := sub_self k12
  refine ⟨c0, c1, ?_⟩
  generalize c0 = c0' at hc0_eq hc1_spec ⊢
  generalize c1 = c1' at hc1_spec ⊢
  have hsub := hkernel
    k0 k7 (k3 - c1' * q) (k37 - c0' - c1' * (p - s))
    (k2 + c1' * q) (k27 - c1' * s) (k23 + c0' + c1' * p) k237
    k1 (k17 + c0' + c1' * p) (k13 - c1' * p) (k137 + c1' * r)
    (k12 - c0') (k127 - c1' * r) k123 k1237
    (fun y1 a ↦ by linear_combination h1 y1 a)
    (fun y2 a ↦ by linear_combination h3 y2 a)
    hc0_eq hc1_spec
  obtain ⟨e0, e7, e3, e37, e2, e27, e23, e237, e1, e17, e13, e137, e12, e127, e123, e1237⟩ := hsub
  intro x1 x2 x3 x7
  linear_combination e0 + e7 * x7 + e3 * x3 + e37 * x3 * x7 +
    e2 * x2 + e27 * x2 * x7 + e23 * x2 * x3 + e237 * x2 * x3 * x7 +
    e1 * x1 + e17 * x1 * x7 + e13 * x1 * x3 + e137 * x1 * x3 * x7 +
    e12 * x1 * x2 + e127 * x1 * x2 * x7 + e123 * x1 * x2 * x3 + e1237 * x1 * x2 * x3 * x7

/-! ## §4. Lifted Polynomial Theorems: `ParityRankLE2` from 2-Slot Type-C Vanishing -/

/-- **Symmetric 2-Slot Type-C Theorem**: if a multi-affine polynomial `P : MvPolynomial (Fin 8) K`
vanishes on `{X₂ = X₃ = X₇}`, `{X₁ = X₃ = X₇}`, and `{X₁ = X₂ = X₇}`, then `ParityRankLE2 P`! -/
theorem parityRankLE2_of_three_diag_vanish [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P)
    (h1 : ∀ x : Fin 8 → K, x 2 = x 7 → x 3 = x 7 → MvPolynomial.eval x P = 0)
    (h2 : ∀ x : Fin 8 → K, x 1 = x 7 → x 3 = x 7 → MvPolynomial.eval x P = 0)
    (h3 : ∀ x : Fin 8 → K, x 1 = x 7 → x 2 = x 7 → MvPolynomial.eval x P = 0) :
    ParityRankLE2 P := by
  have hE1 := polyMA_and_even_oddCoeff hMA true true false false
  have hE2 := polyMA_and_even_oddCoeff hMA true false true false
  have hO1_MA : PolyMA ((X 1 - X 3) * (X 2 - X 7) : MvPolynomial (Fin 8) K) := fun w ↦ by
    refine (degreeOf_mul_le w _ _).trans ?_
    have d1 : (X 1 - X 3 : MvPolynomial (Fin 8) K).degreeOf w ≤ if w = 1 ∨ w = 3 then 1 else 0 := by
      refine (degreeOf_sub_le w _ _).trans (max_le ?_ ?_) <;> (rw [degreeOf_X]; split_ifs <;> simp_all)
    have d2 : (X 2 - X 7 : MvPolynomial (Fin 8) K).degreeOf w ≤ if w = 2 ∨ w = 7 then 1 else 0 := by
      refine (degreeOf_sub_le w _ _).trans (max_le ?_ ?_) <;> (rw [degreeOf_X]; split_ifs <;> simp_all)
    fin_cases w <;> simp at d1 d2 ⊢ <;> omega
  have hO2_MA : PolyMA (-((X 1 - X 2) * (X 3 - X 7)) : MvPolynomial (Fin 8) K) := fun w ↦ by
    rw [degreeOf_neg]
    refine (degreeOf_mul_le w _ _).trans ?_
    have d1 : (X 1 - X 2 : MvPolynomial (Fin 8) K).degreeOf w ≤ if w = 1 ∨ w = 2 then 1 else 0 := by
      refine (degreeOf_sub_le w _ _).trans (max_le ?_ ?_) <;> (rw [degreeOf_X]; split_ifs <;> simp_all)
    have d2 : (X 3 - X 7 : MvPolynomial (Fin 8) K).degreeOf w ≤ if w = 3 ∨ w = 7 then 1 else 0 := by
      refine (degreeOf_sub_le w _ _).trans (max_le ?_ ?_) <;> (rw [degreeOf_X]; split_ifs <;> simp_all)
    fin_cases w <;> simp at d1 d2 ⊢ <;> omega
  have hE_sub : ∀ {Q : MvPolynomial (Fin 8) K},
      (∀ v ∈ Q.vars, v = 0 ∨ v = 4 ∨ v = 5 ∨ v = 6) → Q.vars ⊆ evenSlots := fun hQ v hv ↦ by
    rcases hQ v hv with rfl | rfl | rfl | rfl <;> decide
  refine ⟨oddCoeff P true true false false, oddCoeff P true false true false,
    (X 1 - X 3) * (X 2 - X 7), -((X 1 - X 2) * (X 3 - X 7)),
    hE1.1, hE2.1, hO1_MA, hO2_MA, hE_sub hE1.2, hE_sub hE2.2, ?_, ?_, ?_⟩
  · intro w hw
    rcases Finset.mem_union.mp (vars_mul _ _ hw) with ha | hb
    · rcases Finset.mem_union.mp (vars_sub_subset _ ha) with h | h <;> (simp at h; subst h; decide)
    · rcases Finset.mem_union.mp (vars_sub_subset _ hb) with h | h <;> (simp at h; subst h; decide)
  · intro w hw
    rw [vars_neg] at hw
    rcases Finset.mem_union.mp (vars_mul _ _ hw) with ha | hb
    · rcases Finset.mem_union.mp (vars_sub_subset _ ha) with h | h <;> (simp at h; subst h; decide)
    · rcases Finset.mem_union.mp (vars_sub_subset _ hb) with h | h <;> (simp at h; subst h; decide)
  · rw [MvPolynomial.funext_iff]; intro x
    have hev_even : ∀ (b1 b2 b3 b7 : Bool) (y1 y2 y3 y7 : K),
        MvPolynomial.eval ![x 0, y1, y2, y3, x 4, x 5, x 6, y7] (oddCoeff P b1 b2 b3 b7) =
        MvPolynomial.eval x (oddCoeff P b1 b2 b3 b7) := fun b1 b2 b3 b7 y1 y2 y3 y7 ↦
      eval_congr_vars fun v hv ↦ by
        rcases (polyMA_and_even_oddCoeff hMA b1 b2 b3 b7).2 v hv with rfl | rfl | rfl | rfl <;> rfl
    have hev_P : ∀ y1 y2 y3 y7 : K,
        MvPolynomial.eval ![x 0, y1, y2, y3, x 4, x 5, x 6, y7] P =
          MvPolynomial.eval x (oddCoeff P false false false false) +
          MvPolynomial.eval x (oddCoeff P false false false true) * y7 +
          MvPolynomial.eval x (oddCoeff P false false true false) * y3 +
          MvPolynomial.eval x (oddCoeff P false false true true) * y3 * y7 +
          MvPolynomial.eval x (oddCoeff P false true false false) * y2 +
          MvPolynomial.eval x (oddCoeff P false true false true) * y2 * y7 +
          MvPolynomial.eval x (oddCoeff P false true true false) * y2 * y3 +
          MvPolynomial.eval x (oddCoeff P false true true true) * y2 * y3 * y7 +
          MvPolynomial.eval x (oddCoeff P true false false false) * y1 +
          MvPolynomial.eval x (oddCoeff P true false false true) * y1 * y7 +
          MvPolynomial.eval x (oddCoeff P true false true false) * y1 * y3 +
          MvPolynomial.eval x (oddCoeff P true false true true) * y1 * y3 * y7 +
          MvPolynomial.eval x (oddCoeff P true true false false) * y1 * y2 +
          MvPolynomial.eval x (oddCoeff P true true false true) * y1 * y2 * y7 +
          MvPolynomial.eval x (oddCoeff P true true true false) * y1 * y2 * y3 +
          MvPolynomial.eval x (oddCoeff P true true true true) * y1 * y2 * y3 * y7 := fun y1 y2 y3 y7 ↦ by
      conv_lhs => rw [odd_monomial_expansion hMA]
      simp only [map_add, map_mul, eval_X, hev_even]
      rfl
    have hbas := scalar_three_diag_basis
      (MvPolynomial.eval x (oddCoeff P false false false false))
      (MvPolynomial.eval x (oddCoeff P false false false true))
      (MvPolynomial.eval x (oddCoeff P false false true false))
      (MvPolynomial.eval x (oddCoeff P false false true true))
      (MvPolynomial.eval x (oddCoeff P false true false false))
      (MvPolynomial.eval x (oddCoeff P false true false true))
      (MvPolynomial.eval x (oddCoeff P false true true false))
      (MvPolynomial.eval x (oddCoeff P false true true true))
      (MvPolynomial.eval x (oddCoeff P true false false false))
      (MvPolynomial.eval x (oddCoeff P true false false true))
      (MvPolynomial.eval x (oddCoeff P true false true false))
      (MvPolynomial.eval x (oddCoeff P true false true true))
      (MvPolynomial.eval x (oddCoeff P true true false false))
      (MvPolynomial.eval x (oddCoeff P true true false true))
      (MvPolynomial.eval x (oddCoeff P true true true false))
      (MvPolynomial.eval x (oddCoeff P true true true true))
      (fun y1 a ↦ by rw [← hev_P y1 a a a]; exact h1 _ rfl rfl)
      (fun y2 a ↦ by rw [← hev_P a y2 a a]; exact h2 _ rfl rfl)
      (fun y3 a ↦ by rw [← hev_P a a y3 a]; exact h3 _ rfl rfl)
      (x 1) (x 2) (x 3) (x 7)
    have hx_eq : ![x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7] = x := by
      funext s; fin_cases s <;> rfl
    conv_lhs => rw [← hx_eq]
    rw [hev_P, hbas]
    simp only [map_sub, map_mul, map_neg, eval_X]
    ring

/-- **Asymmetric 2-Slot Type-C Theorem (Case A)**: if a multi-affine polynomial `P` vanishes on
`{X₂ = X₃ = X₇}` AND on `{X₁ = X₃ = a, X₇ = (p*a + q)/(r*a + s)}` (cleared of denominator) with
`p * s - q * r ≠ 0` and `(r ≠ 0 ∨ q ≠ 0 ∨ p ≠ s)`, then `ParityRankLE2 P`! -/
theorem parityRankLE2_of_two_mob_vanish [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (p q r s : K) (hdet : p * s - q * r ≠ 0) (hne_id : r ≠ 0 ∨ q ≠ 0 ∨ p ≠ s)
    (h1 : ∀ x : Fin 8 → K, x 2 = x 7 → x 3 = x 7 → MvPolynomial.eval x P = 0)
    (h3 : ∀ (x : Fin 8 → K) (a : K), r * a + s ≠ 0 →
      x 1 = a → x 3 = a → x 7 = (p * a + q) / (r * a + s) → MvPolynomial.eval x P = 0) :
    ParityRankLE2 P := by
  classical
  let B0 : MvPolynomial (Fin 8) K := (X 1 - X 3) * (X 2 - X 7)
  let B1 : MvPolynomial (Fin 8) K :=
    (X 2 - X 3) * (C r * X 1 * X 7 + C s * X 7 - C q) +
    C p * (X 1 * X 3 - X 1 * X 7 - X 2 * X 3 + X 3 * X 7)
  let E0 : MvPolynomial (Fin 8) K := oddCoeff P true true false false
  let E1 : MvPolynomial (Fin 8) K :=
    if r ≠ 0 then C r⁻¹ * oddCoeff P true true false true
    else if q ≠ 0 then C (-q⁻¹) * oddCoeff P false true false false
    else C (p - s)⁻¹ * (oddCoeff P false false true true - oddCoeff P true true false false)
  have hE0 := polyMA_and_even_oddCoeff hMA true true false false
  have hE1 : PolyMA E1 ∧ (∀ v ∈ E1.vars, v = 0 ∨ v = 4 ∨ v = 5 ∨ v = 6) := by
    have hmul : ∀ (c : K) (Q : MvPolynomial (Fin 8) K), PolyMA Q →
        (∀ v ∈ Q.vars, v = 0 ∨ v = 4 ∨ v = 5 ∨ v = 6) →
        PolyMA (C c * Q) ∧ (∀ v ∈ (C c * Q).vars, v = 0 ∨ v = 4 ∨ v = 5 ∨ v = 6) := fun c Q hQ hQv ↦
      ⟨polyMA_C_mul hQ c, fun v hv ↦ by
        rcases Finset.mem_union.mp (vars_mul _ _ hv) with h | h
        · simp [vars_C] at h
        · exact hQv v h⟩
    dsimp only [E1]
    split_ifs
    · exact hmul _ _ (polyMA_and_even_oddCoeff hMA true true false true).1
        (polyMA_and_even_oddCoeff hMA true true false true).2
    · exact hmul _ _ (polyMA_and_even_oddCoeff hMA false true false false).1
        (polyMA_and_even_oddCoeff hMA false true false false).2
    · have hA := polyMA_and_even_oddCoeff hMA false false true true
      have hB := polyMA_and_even_oddCoeff hMA true true false false
      refine hmul _ _ (fun w ↦ (degreeOf_sub_le w _ _).trans (max_le (hA.1 w) (hB.1 w))) fun v hv ↦ ?_
      rcases Finset.mem_union.mp (vars_sub_subset _ hv) with h | h
      · exact hA.2 v h
      · exact hB.2 v h
  have hB0_MA : PolyMA B0 := fun w ↦ by
    refine (degreeOf_mul_le w _ _).trans ?_
    have d1 : (X 1 - X 3 : MvPolynomial (Fin 8) K).degreeOf w ≤ if w = 1 ∨ w = 3 then 1 else 0 := by
      refine (degreeOf_sub_le w _ _).trans (max_le ?_ ?_) <;> (rw [degreeOf_X]; split_ifs <;> simp_all)
    have d2 : (X 2 - X 7 : MvPolynomial (Fin 8) K).degreeOf w ≤ if w = 2 ∨ w = 7 then 1 else 0 := by
      refine (degreeOf_sub_le w _ _).trans (max_le ?_ ?_) <;> (rw [degreeOf_X]; split_ifs <;> simp_all)
    fin_cases w <;> simp at d1 d2 ⊢ <;> omega
  have hB1_MA : PolyMA (-B1) := by
    intro w; rw [degreeOf_neg]
    dsimp only [B1]
    have hdegX : ∀ i : Fin 8, (X i : MvPolynomial (Fin 8) K).degreeOf w = if w = i then 1 else 0 := fun i ↦ by
      rw [degreeOf_X]
    refine (degreeOf_add_le w _ _).trans (max_le ?_ ?_)
    · refine (degreeOf_mul_le w _ _).trans ?_
      have d1 : (X 2 - X 3 : MvPolynomial (Fin 8) K).degreeOf w ≤ if w = 2 ∨ w = 3 then 1 else 0 := by
        refine (degreeOf_sub_le w _ _).trans (max_le ?_ ?_) <;> (rw [hdegX]; split_ifs <;> simp_all)
      have d2 : (C r * X 1 * X 7 + C s * X 7 - C q : MvPolynomial (Fin 8) K).degreeOf w ≤
          if w = 1 ∨ w = 7 then 1 else 0 := by
        refine (degreeOf_sub_le w _ _).trans (max_le ((degreeOf_add_le w _ _).trans (max_le ?_ ?_)) ?_)
        · refine (degreeOf_mul_le w _ _).trans ?_
          have dm : (C r * X 1 : MvPolynomial (Fin 8) K).degreeOf w ≤ if w = 1 then 1 else 0 :=
            (degreeOf_mul_le w _ _).trans (by rw [degreeOf_C, hdegX]; simp)
          rw [hdegX]; fin_cases w <;> simp at dm ⊢ <;> omega
        · refine (degreeOf_mul_le w _ _).trans ?_
          rw [degreeOf_C, hdegX]; fin_cases w <;> simp
        · rw [degreeOf_C]; simp
      fin_cases w <;> simp at d1 d2 ⊢ <;> omega
    · refine (degreeOf_mul_le w _ _).trans ?_
      rw [degreeOf_C, zero_add]
      have d2 : ∀ i j : Fin 8, i ≠ j → (X i * X j : MvPolynomial (Fin 8) K).degreeOf w ≤ 1 := fun i j hij ↦
        (degreeOf_mul_le w _ _).trans (by rw [hdegX, hdegX]; split_ifs <;> simp_all)
      refine (degreeOf_add_le w _ _).trans (max_le ((degreeOf_sub_le w _ _).trans (max_le
        ((degreeOf_sub_le w _ _).trans (max_le (d2 1 3 (by decide)) (d2 1 7 (by decide))))
        (d2 2 3 (by decide)))) (d2 3 7 (by decide)))
  have hB0_vars : B0.vars ⊆ oddSlots := fun v hv ↦ by
    rcases Finset.mem_union.mp (vars_mul _ _ hv) with ha | hb
    · rcases Finset.mem_union.mp (vars_sub_subset _ ha) with h | h <;> (simp at h; subst h; decide)
    · rcases Finset.mem_union.mp (vars_sub_subset _ hb) with h | h <;> (simp at h; subst h; decide)
  have hB1_vars : (-B1).vars ⊆ oddSlots := fun v hv ↦ by
    rw [vars_neg] at hv
    have hmem : B1 ∈ supported K (↑oddSlots : Set (Fin 8)) := by
      dsimp only [B1]
      rw [supported_eq_adjoin_X]
      refine Subalgebra.add_mem _ (Subalgebra.mul_mem _ (Subalgebra.sub_mem _ ?_ ?_)
        (Subalgebra.sub_mem _ (Subalgebra.add_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _
          (Subalgebra.algebraMap_mem _ _) ?_) ?_) (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_))
          (Subalgebra.algebraMap_mem _ _)))
        (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.add_mem _
          (Subalgebra.sub_mem _ (Subalgebra.sub_mem _ (Subalgebra.mul_mem _ ?_ ?_)
            (Subalgebra.mul_mem _ ?_ ?_)) (Subalgebra.mul_mem _ ?_ ?_)) (Subalgebra.mul_mem _ ?_ ?_)))
      all_goals exact Algebra.subset_adjoin ⟨_, by decide, rfl⟩
    exact Finset.mem_coe.mp (mem_supported.mp hmem hv)
  have hE_sub : ∀ {Q : MvPolynomial (Fin 8) K},
      (∀ v ∈ Q.vars, v = 0 ∨ v = 4 ∨ v = 5 ∨ v = 6) → Q.vars ⊆ evenSlots := fun hQ v hv ↦ by
    rcases hQ v hv with rfl | rfl | rfl | rfl <;> decide
  refine ⟨E0, E1, B0, -B1, hE0.1, hE1.1, hB0_MA, hB1_MA, hE_sub hE0.2, hE_sub hE1.2, hB0_vars, hB1_vars, ?_⟩
  rw [MvPolynomial.funext_iff]; intro x
  have hev_even : ∀ (b1 b2 b3 b7 : Bool) (y1 y2 y3 y7 : K),
      MvPolynomial.eval ![x 0, y1, y2, y3, x 4, x 5, x 6, y7] (oddCoeff P b1 b2 b3 b7) =
      MvPolynomial.eval x (oddCoeff P b1 b2 b3 b7) := fun b1 b2 b3 b7 y1 y2 y3 y7 ↦
    eval_congr_vars fun v hv ↦ by
      rcases (polyMA_and_even_oddCoeff hMA b1 b2 b3 b7).2 v hv with rfl | rfl | rfl | rfl <;> rfl
  have hev_P : ∀ y1 y2 y3 y7 : K,
      MvPolynomial.eval ![x 0, y1, y2, y3, x 4, x 5, x 6, y7] P =
        MvPolynomial.eval x (oddCoeff P false false false false) +
        MvPolynomial.eval x (oddCoeff P false false false true) * y7 +
        MvPolynomial.eval x (oddCoeff P false false true false) * y3 +
        MvPolynomial.eval x (oddCoeff P false false true true) * y3 * y7 +
        MvPolynomial.eval x (oddCoeff P false true false false) * y2 +
        MvPolynomial.eval x (oddCoeff P false true false true) * y2 * y7 +
        MvPolynomial.eval x (oddCoeff P false true true false) * y2 * y3 +
        MvPolynomial.eval x (oddCoeff P false true true true) * y2 * y3 * y7 +
        MvPolynomial.eval x (oddCoeff P true false false false) * y1 +
        MvPolynomial.eval x (oddCoeff P true false false true) * y1 * y7 +
        MvPolynomial.eval x (oddCoeff P true false true false) * y1 * y3 +
        MvPolynomial.eval x (oddCoeff P true false true true) * y1 * y3 * y7 +
        MvPolynomial.eval x (oddCoeff P true true false false) * y1 * y2 +
        MvPolynomial.eval x (oddCoeff P true true false true) * y1 * y2 * y7 +
        MvPolynomial.eval x (oddCoeff P true true true false) * y1 * y2 * y3 +
        MvPolynomial.eval x (oddCoeff P true true true true) * y1 * y2 * y3 * y7 := fun y1 y2 y3 y7 ↦ by
    conv_lhs => rw [odd_monomial_expansion hMA]
    simp only [map_add, map_mul, eval_X, hev_even]
    rfl
  -- Verify cleared `h3` for ALL `y2, a : K` (by polynomial continuity over infinite `K`, since `r*a + s = 0` at ≤ 1 point)!
  have h3_all : ∀ y2 a : K,
      (MvPolynomial.eval x (oddCoeff P false false false false) +
       MvPolynomial.eval x (oddCoeff P false false true false) * a +
       MvPolynomial.eval x (oddCoeff P false true false false) * y2 +
       MvPolynomial.eval x (oddCoeff P false true true false) * y2 * a +
       MvPolynomial.eval x (oddCoeff P true false false false) * a +
       MvPolynomial.eval x (oddCoeff P true false true false) * a * a +
       MvPolynomial.eval x (oddCoeff P true true false false) * a * y2 +
       MvPolynomial.eval x (oddCoeff P true true true false) * a * y2 * a) * (r * a + s) +
      (MvPolynomial.eval x (oddCoeff P false false false true) +
       MvPolynomial.eval x (oddCoeff P false false true true) * a +
       MvPolynomial.eval x (oddCoeff P false true false true) * y2 +
       MvPolynomial.eval x (oddCoeff P false true true true) * y2 * a +
       MvPolynomial.eval x (oddCoeff P true false false true) * a +
       MvPolynomial.eval x (oddCoeff P true false true true) * a * a +
       MvPolynomial.eval x (oddCoeff P true true false true) * a * y2 +
       MvPolynomial.eval x (oddCoeff P true true true true) * a * y2 * a) * (p * a + q) = 0 := by
    intro y2 a
    have hrs_ne : r ≠ 0 ∨ s ≠ 0 := by
      by_contra h; push Not at h; apply hdet; rw [h.1, h.2]; ring
    -- Build univariate polynomial `L(X)` in `a`; `(r*X + s) * L(X) = 0` on all of `K`!
    let L : Polynomial K :=
      (Polynomial.C (MvPolynomial.eval x (oddCoeff P false false false false) +
          MvPolynomial.eval x (oddCoeff P false true false false) * y2) +
       Polynomial.C (MvPolynomial.eval x (oddCoeff P false false true false) +
          MvPolynomial.eval x (oddCoeff P false true true false) * y2 +
          MvPolynomial.eval x (oddCoeff P true false false false) +
          MvPolynomial.eval x (oddCoeff P true true false false) * y2) * Polynomial.X +
       Polynomial.C (MvPolynomial.eval x (oddCoeff P true false true false) +
          MvPolynomial.eval x (oddCoeff P true true true false) * y2) * Polynomial.X ^ 2) *
        (Polynomial.C r * Polynomial.X + Polynomial.C s) +
      (Polynomial.C (MvPolynomial.eval x (oddCoeff P false false false true) +
          MvPolynomial.eval x (oddCoeff P false true false true) * y2) +
       Polynomial.C (MvPolynomial.eval x (oddCoeff P false false true true) +
          MvPolynomial.eval x (oddCoeff P false true true true) * y2 +
          MvPolynomial.eval x (oddCoeff P true false false true) +
          MvPolynomial.eval x (oddCoeff P true true false true) * y2) * Polynomial.X +
       Polynomial.C (MvPolynomial.eval x (oddCoeff P true false true true) +
          MvPolynomial.eval x (oddCoeff P true true true true) * y2) * Polynomial.X ^ 2) *
        (Polynomial.C p * Polynomial.X + Polynomial.C q)
    have hL_mul : (Polynomial.C r * Polynomial.X + Polynomial.C s) * L = 0 := by
      refine Polynomial.funext fun t ↦ ?_
      rw [Polynomial.eval_zero, Polynomial.eval_mul]
      by_cases ht : r * t + s = 0
      · simp [ht]
      · have hP0 := h3 ![x 0, t, y2, t, x 4, x 5, x 6, (p * t + q) / (r * t + s)] t ht rfl rfl rfl
        rw [hev_P] at hP0
        have hLt : Polynomial.eval t L = (r * t + s) *
            (MvPolynomial.eval x (oddCoeff P false false false false) +
             MvPolynomial.eval x (oddCoeff P false false false true) * ((p * t + q) / (r * t + s)) +
             MvPolynomial.eval x (oddCoeff P false false true false) * t +
             MvPolynomial.eval x (oddCoeff P false false true true) * t * ((p * t + q) / (r * t + s)) +
             MvPolynomial.eval x (oddCoeff P false true false false) * y2 +
             MvPolynomial.eval x (oddCoeff P false true false true) * y2 * ((p * t + q) / (r * t + s)) +
             MvPolynomial.eval x (oddCoeff P false true true false) * y2 * t +
             MvPolynomial.eval x (oddCoeff P false true true true) * y2 * t * ((p * t + q) / (r * t + s)) +
             MvPolynomial.eval x (oddCoeff P true false false false) * t +
             MvPolynomial.eval x (oddCoeff P true false false true) * t * ((p * t + q) / (r * t + s)) +
             MvPolynomial.eval x (oddCoeff P true false true false) * t * t +
             MvPolynomial.eval x (oddCoeff P true false true true) * t * t * ((p * t + q) / (r * t + s)) +
             MvPolynomial.eval x (oddCoeff P true true false false) * t * y2 +
             MvPolynomial.eval x (oddCoeff P true true false true) * t * y2 * ((p * t + q) / (r * t + s)) +
             MvPolynomial.eval x (oddCoeff P true true true false) * t * y2 * t +
             MvPolynomial.eval x (oddCoeff P true true true true) * t * y2 * t * ((p * t + q) / (r * t + s))) := by
          simp only [L, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            Polynomial.eval_pow]
          have hdiv : (r * t + s) * ((p * t + q) / (r * t + s)) = p * t + q := mul_div_cancel₀ _ ht
          generalize (p * t + q) / (r * t + s) = w at hdiv ⊢
          linear_combination
            -(MvPolynomial.eval x (oddCoeff P false false false true) +
              MvPolynomial.eval x (oddCoeff P false false true true) * t +
              MvPolynomial.eval x (oddCoeff P false true false true) * y2 +
              MvPolynomial.eval x (oddCoeff P false true true true) * y2 * t +
              MvPolynomial.eval x (oddCoeff P true false false true) * t +
              MvPolynomial.eval x (oddCoeff P true false true true) * t * t +
              MvPolynomial.eval x (oddCoeff P true true false true) * t * y2 +
              MvPolynomial.eval x (oddCoeff P true true true true) * t * y2 * t) * hdiv
        rw [hLt, hP0, mul_zero, mul_zero]
    have hlin_ne : Polynomial.C r * Polynomial.X + Polynomial.C s ≠ 0 := by
      intro h0
      rcases hrs_ne with hr | hs
      · have := congrArg (fun g : Polynomial K ↦ g.coeff 1) h0; simp [hr] at this
      · have := congrArg (fun g : Polynomial K ↦ g.coeff 0) h0; simp [hs] at this
    have hL0 : L = 0 := (mul_eq_zero.mp hL_mul).resolve_left hlin_ne
    have hLa := congrArg (Polynomial.eval a) hL0
    simp only [L, Polynomial.eval_zero, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow] at hLa
    linear_combination hLa
  obtain ⟨c0, c1, hbas⟩ := scalar_two_mob_basis p q r s hdet hne_id
    (MvPolynomial.eval x (oddCoeff P false false false false))
    (MvPolynomial.eval x (oddCoeff P false false false true))
    (MvPolynomial.eval x (oddCoeff P false false true false))
    (MvPolynomial.eval x (oddCoeff P false false true true))
    (MvPolynomial.eval x (oddCoeff P false true false false))
    (MvPolynomial.eval x (oddCoeff P false true false true))
    (MvPolynomial.eval x (oddCoeff P false true true false))
    (MvPolynomial.eval x (oddCoeff P false true true true))
    (MvPolynomial.eval x (oddCoeff P true false false false))
    (MvPolynomial.eval x (oddCoeff P true false false true))
    (MvPolynomial.eval x (oddCoeff P true false true false))
    (MvPolynomial.eval x (oddCoeff P true false true true))
    (MvPolynomial.eval x (oddCoeff P true true false false))
    (MvPolynomial.eval x (oddCoeff P true true false true))
    (MvPolynomial.eval x (oddCoeff P true true true false))
    (MvPolynomial.eval x (oddCoeff P true true true true))
    (fun y1 a ↦ by rw [← hev_P y1 a a a]; exact h1 _ rfl rfl)
    h3_all
  -- Identify `c0 = eval x E0` and `c1 = eval x E1` by comparing monomial coeffs!
  have hc0 : c0 = MvPolynomial.eval x E0 := by
    have h00 := hbas 0 0 0 0; have h10 := hbas 1 0 0 0
    have h01 := hbas 0 1 0 0; have h11 := hbas 1 1 0 0
    linear_combination -(h11 - h10 - h01 + h00)
  have hc1 : c1 = MvPolynomial.eval x E1 := by
    dsimp only [E1]
    split_ifs with hr hq
    · have ha := hbas 0 0 0 0; have hb := hbas 1 0 0 0; have hc := hbas 0 1 0 0; have hd := hbas 0 0 0 1
      have he := hbas 1 1 0 0; have hf := hbas 1 0 0 1; have hg := hbas 0 1 0 1; have hh := hbas 1 1 0 1
      have hcr : c1 * r = MvPolynomial.eval x (oddCoeff P true true false true) := by
        linear_combination -(hh - hg - hf - he + hd + hc + hb - ha)
      simp only [map_mul, eval_C]; field_simp; linear_combination hcr
    · have ha := hbas 0 0 0 0; have hb := hbas 0 1 0 0
      have hcq : -c1 * q = MvPolynomial.eval x (oddCoeff P false true false false) := by
        linear_combination -(hb - ha)
      simp only [map_mul, eval_C]; field_simp [hq]; linear_combination -hcq
    · have hps : p ≠ s := by
        rcases hne_id with hr' | hq' | hps
        · exact absurd hr' hr
        · exact absurd hq' hq
        · exact hps
      have ha := hbas 0 0 0 0; have hb := hbas 0 0 1 0; have hc := hbas 0 0 0 1; have hd := hbas 0 0 1 1
      have hcp : c0 + c1 * (p - s) = MvPolynomial.eval x (oddCoeff P false false true true) := by
        linear_combination -(hd - hc - hb + ha)
      simp only [map_mul, map_sub, eval_C]
      have hps' : p - s ≠ 0 := sub_ne_zero.mpr hps
      field_simp; linear_combination hcp - hc0
  have hx_eq : ![x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7] = x := by
    funext w; fin_cases w <;> rfl
  conv_lhs => rw [← hx_eq]
  rw [hev_P, hbas (x 1) (x 2) (x 3) (x 7), hc0, hc1]
  simp only [B0, B1, map_sub, map_add, map_mul, map_neg, eval_X, eval_C]
  ring

end

end IntegrableSystems.CubeType.O2DirectPhase3
