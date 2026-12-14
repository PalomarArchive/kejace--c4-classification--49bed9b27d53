module

public import IntegrableSystems.Classification.O2DirectPhase2.Edge2PairQ

/-!
# Phase 2 (`O2-EDGE2-PAIR`): Reduction of `Edge2PairRankLE2` to Uniform Canonical Form

Proves the three structural reduction steps of `O2-EDGE2-PAIR`:
1. **`equalSpan02_of_ratio_eq`**: pure 4-variable polynomial theorem showing that if an irreducible
   multiaffine full-support `Q(Y₀, Y₁, Y₂, Y₃)` satisfies `Q ∣ D(Y₀,Y₂) Q₀ - N(Y₀,Y₂) Q₂` and
   `Q ∣ D(Y₁,Y₃) Q₁ - N(Y₁,Y₃) Q₃` for the SAME nonzero `(D, N)`, then `EqualSpan02 Q`.
2. **`edge2_step1_wronsk` & `edge2_step2_uniform`**: differentiating Cubes 1, 2, 4, 5, 6, 7 w.r.t.
   `x₁₄` (`pderivFrac 7`) + corner reversal `revPoly` forces all four edge-2 pencils to have
   proportional Wronskians `W₁^{(k)} = λ_k W₁^{(3)}`, `W₂^{(k)} = λ_k W₂^{(3)}`, and `W₁^{(3)} = c W₂^{(3)}`.
   One common Möbius pullback `β` then puts ALL FOUR edge-2 pairs simultaneously into canonical
   **Case P** `(C c * X_{i_k} + X_{j_k}, 1)`, **Case H+** `(X_{i_k} * X_{j_k}, 1)`, or
   **Case H-** `(X_{i_k}, X_{j_k})`.
3. **`edge2_step3_canonical_Q`**: using the explicit 4-cube derivations `D₂` and `D_u` on Cubes 2, 4, 5
   plus `Symmetry.gen 2` and `Edge2PairQ.edge2_Q_linear_or_binomial`, `Q` is transformed by a single
   invertible Möbius map `γ` on all 4 `Y`-slots into either a Linear or a Complementary Binomial rule.

Dependency discipline: ZERO import of `CubeTypeO2MainProof`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase2

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open O2MainConditional O2SepIrr O2Thm5Statement O2ListLevelTwist O2ListEdgeQuad CornerReversal

noncomputable section

variable {K : Type*} [Field K]

/-! ## Pure 2-variable kernel dimension & span uniqueness -/

/-- The `4`-tuple of coefficients `(a11, a10, a01, a00)` of a 2-variable multiaffine polynomial. -/
private def ma2Vec (P : MvPolynomial (Fin 2) K) : K × K × K × K :=
  (P.coeff (Finsupp.single 0 1 + Finsupp.single 1 1),
   P.coeff (Finsupp.single 0 1),
   P.coeff (Finsupp.single 1 1),
   P.coeff 0)

private theorem eq_ma2_ma2Vec {P : MvPolynomial (Fin 2) K}
    (h0 : P.degreeOf 0 ≤ 1) (h1 : P.degreeOf 1 ≤ 1) :
    let v := ma2Vec P
    P = ma2 v.1 v.2.1 v.2.2.1 v.2.2.2 := by
  obtain ⟨a11, a10, a01, a00, rfl⟩ := eq_ma2_of_deg_le_one h0 h1
  have h11 : (ma2 a11 a10 a01 a00).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = a11 := by
    simp only [ma2, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, X, monomial_mul_monomial, C_mul_monomial, mul_one, coeff_monomial]
    have e1 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := fun h ↦ by
      have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this
    have e2 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := fun h ↦ by
      have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
    have e3 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := fun h ↦ by
      have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
    simp [e1, e2, e3]
  have h10 : (ma2 a11 a10 a01 a00).coeff (Finsupp.single 0 1) = a10 := by
    simp only [ma2, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, X, monomial_mul_monomial, C_mul_monomial, mul_one, coeff_monomial]
    have e1 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 ≠ Finsupp.single 0 1 := fun h ↦ by
      have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this
    have e2 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := fun h ↦ by
      have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
    have e3 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h ↦ by
      have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
    simp [e1, e2, e3]
  have h01 : (ma2 a11 a10 a01 a00).coeff (Finsupp.single 1 1) = a01 := by
    simp only [ma2, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, X, monomial_mul_monomial, C_mul_monomial, mul_one, coeff_monomial]
    have e1 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 ≠ Finsupp.single 1 1 := fun h ↦ by
      have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
    have e2 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := fun h ↦ by
      have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
    have e3 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
      have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this
    simp [e1, e2, e3]
  have h00 : (ma2 a11 a10 a01 a00).coeff 0 = a00 := by
    simp only [ma2, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, X, monomial_mul_monomial, C_mul_monomial, mul_one, coeff_monomial]
    have e1 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 ≠ 0 := fun h ↦ by
      have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
    have e2 : Finsupp.single (0 : Fin 2) 1 ≠ 0 := fun h ↦ by
      have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
    have e3 : Finsupp.single (1 : Fin 2) 1 ≠ 0 := fun h ↦ by
      have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this
    simp [e1, e2, e3]
  simp only [ma2Vec, h11, h10, h01, h00]

/-- Elementary linear algebra in `K⁴`: any 3 elements of a 2-variable multiaffine kernel
`{V = ma2 ... | D * ∂_x V - N * ∂_y V = C * V}` (`D, N ≠ 0`) are linearly dependent over `K`. -/
theorem ker_deriv_dim_le_two {D N C_ : MvPolynomial (Fin 2) K} (hD : D ≠ 0) (hN : N ≠ 0)
    (V : Fin 3 → MvPolynomial (Fin 2) K)
    (hMA : ∀ k, (V k).degreeOf 0 ≤ 1 ∧ (V k).degreeOf 1 ≤ 1)
    (hker : ∀ k, D * pderiv 0 (V k) - N * pderiv 1 (V k) = C_ * V k) :
    ∃ s : Fin 3 → K, (s 0 ≠ 0 ∨ s 1 ≠ 0 ∨ s 2 ≠ 0) ∧
      C (s 0) * V 0 + C (s 1) * V 1 + C (s 2) * V 2 = 0 := by
  by_contra h_indep
  push Not at h_indep
  -- Any nonzero linear combination of `V 0, V 1, V 2` is still multiaffine and in the kernel!
  have hcomb : ∀ s : Fin 3 → K,
      let W := C (s 0) * V 0 + C (s 1) * V 1 + C (s 2) * V 2
      (W.degreeOf 0 ≤ 1 ∧ W.degreeOf 1 ≤ 1) ∧
      (D * pderiv 0 W - N * pderiv 1 W = C_ * W) := by
    intro s
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · refine (degreeOf_add_le 0 _ _).trans (max_le ((degreeOf_add_le 0 _ _).trans
        (max_le ((degreeOf_C_mul_le _ 0 _).trans (hMA 0).1)
          ((degreeOf_C_mul_le _ 0 _).trans (hMA 1).1)))
        ((degreeOf_C_mul_le _ 0 _).trans (hMA 2).1))
    · refine (degreeOf_add_le 1 _ _).trans (max_le ((degreeOf_add_le 1 _ _).trans
        (max_le ((degreeOf_C_mul_le _ 1 _).trans (hMA 0).2)
          ((degreeOf_C_mul_le _ 1 _).trans (hMA 1).2)))
        ((degreeOf_C_mul_le _ 1 _).trans (hMA 2).2))
    · simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, mul_zero]
      linear_combination C (s 0) * hker 0 + C (s 1) * hker 1 + C (s 2) * hker 2
  -- Helper: given any 2 linear functionals `L1, L2 : Fin 3 → K`, there exists a nonzero `s : Fin 3 → K`
  -- with `∑ s_i L1_i = 0` and `∑ s_i L2_i = 0` (cross product in `K³`!).
  have exists_null2 : ∀ L1 L2 : Fin 3 → K,
      ∃ s : Fin 3 → K, (s 0 ≠ 0 ∨ s 1 ≠ 0 ∨ s 2 ≠ 0) ∧
        s 0 * L1 0 + s 1 * L1 1 + s 2 * L1 2 = 0 ∧
        s 0 * L2 0 + s 1 * L2 1 + s 2 * L2 2 = 0 := by
    intro L1 L2
    let c0 := L1 1 * L2 2 - L1 2 * L2 1
    let c1 := L1 2 * L2 0 - L1 0 * L2 2
    let c2 := L1 0 * L2 1 - L1 1 * L2 0
    by_cases hc : c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0
    · exact ⟨![c0, c1, c2], hc, by simp [c0, c1, c2]; ring, by simp [c0, c1, c2]; ring⟩
    · push Not at hc
      by_cases hL1 : L1 0 ≠ 0 ∨ L1 1 ≠ 0 ∨ L1 2 ≠ 0
      · rcases hL1 with h0 | h1 | h2
        · exact ⟨![L1 1, -L1 0, 0], Or.inr (Or.inl (neg_ne_zero.mpr h0)),
            by simp; ring, by simp only [Matrix.cons_val]; linear_combination -hc.2.2⟩
        · exact ⟨![-L1 1, L1 0, 0], Or.inl (neg_ne_zero.mpr h1),
            by simp; ring, by simp only [Matrix.cons_val]; linear_combination hc.2.2⟩
        · exact ⟨![L1 2, 0, -L1 0], Or.inl h2,
            by simp; ring, by simp only [Matrix.cons_val]; linear_combination hc.2.1⟩
      · push Not at hL1
        by_cases hL2 : L2 0 ≠ 0 ∨ L2 1 ≠ 0 ∨ L2 2 ≠ 0
        · rcases hL2 with h0 | h1 | h2
          · exact ⟨![L2 1, -L2 0, 0], Or.inr (Or.inl (neg_ne_zero.mpr h0)),
              by simp [hL1.1, hL1.2.1, hL1.2.2], by simp; ring⟩
          · exact ⟨![-L2 1, L2 0, 0], Or.inl (neg_ne_zero.mpr h1),
              by simp [hL1.1, hL1.2.1, hL1.2.2], by simp; ring⟩
          · exact ⟨![L2 2, 0, -L2 0], Or.inl h2,
              by simp [hL1.1, hL1.2.1, hL1.2.2], by simp; ring⟩
        · push Not at hL2
          exact ⟨![1, 0, 0], Or.inl one_ne_zero, by simp [hL1.1], by simp [hL2.1]⟩
  -- Find nonzero `U = u10 X 0 + u00` (`a11 = a01 = 0`) and `W = w01 X 1 + w00` (`a11 = a10 = 0`) in `span{V}`!
  obtain ⟨su, hsu_ne, hsu11, hsu01⟩ := exists_null2 (fun k ↦ (ma2Vec (V k)).1) (fun k ↦ (ma2Vec (V k)).2.2.1)
  obtain ⟨sw, hsw_ne, hsw11, hsw10⟩ := exists_null2 (fun k ↦ (ma2Vec (V k)).1) (fun k ↦ (ma2Vec (V k)).2.1)
  set U := C (su 0) * V 0 + C (su 1) * V 1 + C (su 2) * V 2
  set W := C (sw 0) * V 0 + C (sw 1) * V 1 + C (sw 2) * V 2
  have hU_ne : U ≠ 0 := h_indep su hsu_ne
  have hW_ne : W ≠ 0 := h_indep sw hsw_ne
  set u10 := (ma2Vec U).2.1; set u00 := (ma2Vec U).2.2.2
  set w01 := (ma2Vec W).2.2.1; set w00 := (ma2Vec W).2.2.2
  have hU_eq : U = C u10 * X 0 + C u00 := by
    have h : U = ma2 (ma2Vec U).1 (ma2Vec U).2.1 (ma2Vec U).2.2.1 (ma2Vec U).2.2.2 :=
      eq_ma2_ma2Vec (hcomb su).1.1 (hcomb su).1.2
    have h1 : (ma2Vec U).1 = 0 := by
      simp only [U, ma2Vec, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul]; exact hsu11
    have h2 : (ma2Vec U).2.2.1 = 0 := by
      simp only [U, ma2Vec, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul]; exact hsu01
    rw [h, h1, h2, ma2]; simp [u10, u00]
  have hW_eq : W = C w01 * X 1 + C w00 := by
    have h : W = ma2 (ma2Vec W).1 (ma2Vec W).2.1 (ma2Vec W).2.2.1 (ma2Vec W).2.2.2 :=
      eq_ma2_ma2Vec (hcomb sw).1.1 (hcomb sw).1.2
    have h1 : (ma2Vec W).1 = 0 := by
      simp only [W, ma2Vec, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul]; exact hsw11
    have h2 : (ma2Vec W).2.1 = 0 := by
      simp only [W, ma2Vec, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul]; exact hsw10
    rw [h, h1, h2, ma2]; simp [w01, w00]
  have hU_ker : D * C u10 = C_ * (C u10 * X 0 + C u00) := by
    have h : D * pderiv 0 U - N * pderiv 1 U = C_ * U := (hcomb su).2
    rw [hU_eq] at h
    simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X, Pi.single_apply,
      ↓reduceIte, mul_one, mul_zero, add_zero, Fin.reduceEq, sub_zero] at h
    exact h
  have hW_ker : -N * C w01 = C_ * (C w01 * X 1 + C w00) := by
    have h : D * pderiv 0 W - N * pderiv 1 W = C_ * W := (hcomb sw).2
    rw [hW_eq] at h
    simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X, Pi.single_apply,
      ↓reduceIte, mul_one, mul_zero, add_zero, Fin.reduceEq, zero_sub] at h
    linear_combination h
  -- Case split: `C_ = 0` vs `C_ ≠ 0`!
  by_cases hC0 : C_ = 0
  · -- If `C_ = 0`: `D * ∂_x V_k = N * ∂_y V_k` for all `k`!
    -- Find a nonzero linear combo `P = p10 X 0 + p01 X 1` (`a11 = a00 = 0`):
    obtain ⟨sp, hsp_ne, hsp11, hsp00⟩ :=
      exists_null2 (fun k ↦ (ma2Vec (V k)).1) (fun k ↦ (ma2Vec (V k)).2.2.2)
    set P := C (sp 0) * V 0 + C (sp 1) * V 1 + C (sp 2) * V 2
    have hP_ne : P ≠ 0 := h_indep sp hsp_ne
    set p10 := (ma2Vec P).2.1; set p01 := (ma2Vec P).2.2.1
    have hP_eq : P = C p10 * X 0 + C p01 * X 1 := by
      have h : P = ma2 (ma2Vec P).1 (ma2Vec P).2.1 (ma2Vec P).2.2.1 (ma2Vec P).2.2.2 :=
        eq_ma2_ma2Vec (hcomb sp).1.1 (hcomb sp).1.2
      have h1 : (ma2Vec P).1 = 0 := by simp only [P, ma2Vec, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul]; exact hsp11
      have h2 : (ma2Vec P).2.2.2 = 0 := by simp only [P, ma2Vec, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul]; exact hsp00
      rw [h, h1, h2, ma2]; simp [p10, p01]
    have hP_ker : D * C p10 = N * C p01 := by
      have h : D * pderiv 0 P - N * pderiv 1 P = C_ * P := (hcomb sp).2
      rw [hP_eq, hC0, zero_mul] at h
      simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X, Pi.single_apply,
        ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, Fin.reduceEq] at h
      linear_combination h
    have hp10_ne : p10 ≠ 0 := by
      intro hp0
      have hp01 : p01 = 0 := by
        rw [hp0, map_zero, mul_zero] at hP_ker
        have hC : (C p01 : MvPolynomial (Fin 2) K) = 0 := (mul_eq_zero.mp hP_ker.symm).resolve_left hN
        simpa using congrArg (MvPolynomial.eval (0 : Fin 2 → K)) hC
      exact hP_ne (by simp [hP_eq, hp0, hp01])
    have hp01_ne : p01 ≠ 0 := by
      intro hp0
      rw [hp0, map_zero, mul_zero] at hP_ker
      have hC : (C p10 : MvPolynomial (Fin 2) K) = 0 := (mul_eq_zero.mp hP_ker).resolve_left hD
      exact hp10_ne (by simpa using congrArg (MvPolynomial.eval (0 : Fin 2 → K)) hC)
    -- For ANY `k`, `D * ∂_x (V k) = N * ∂_y (V k)` ⇒ `p01 * ∂_x (V k) = p10 * ∂_y (V k)`!
    -- That means `a11 = 0` AND `p01 * a10 = p10 * a01` for EVERY `V k`!
    have hVk_span : ∀ k : Fin 3,
        (ma2Vec (V k)).1 = 0 ∧ p01 * (ma2Vec (V k)).2.1 = p10 * (ma2Vec (V k)).2.2.1 := by
      intro k
      have hk := hker k
      rw [hC0, zero_mul] at hk
      have hVeq := eq_ma2_ma2Vec (hMA k).1 (hMA k).2
      set v := ma2Vec (V k)
      have hpd : D * (C v.1 * X 1 + C v.2.1) - N * (C v.1 * X 0 + C v.2.2.1) = 0 := by
        rw [hVeq] at hk
        simp only [ma2, map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X,
          Pi.single_apply, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, Fin.reduceEq] at hk
        linear_combination hk
      have hmul : N * (C p01 * (C v.1 * X 1 + C v.2.1) - C p10 * (C v.1 * X 0 + C v.2.2.1)) = 0 := by
        linear_combination C p10 * hpd - (C v.1 * X 1 + C v.2.1) * hP_ker
      have hlin := (mul_eq_zero.mp hmul).resolve_left hN
      have e0 := congrArg (MvPolynomial.eval (![0, 0] : Fin 2 → K)) hlin
      have e1 := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → K)) hlin
      simp only [map_sub, map_add, map_mul, eval_C, eval_X, map_zero, Matrix.cons_val] at e0 e1
      have hv1 : v.1 = 0 := by
        have : p10 * v.1 = 0 := by linear_combination e0 - e1
        exact (mul_eq_zero.mp this).resolve_left hp10_ne
      exact ⟨hv1, by linear_combination e0⟩
    -- So ALL THREE `V 0, V 1, V 2` lie in the 2-dimensional space `span{C p10 * X 0 + C p01 * X 1, 1}`!
    obtain ⟨st, hst_ne, hst1, hst2⟩ :=
      exists_null2 (fun k ↦ (ma2Vec (V k)).2.1) (fun k ↦ (ma2Vec (V k)).2.2.2)
    apply h_indep st hst_ne
    have h0 := eq_ma2_ma2Vec (hMA 0).1 (hMA 0).2
    have h1 := eq_ma2_ma2Vec (hMA 1).1 (hMA 1).2
    have h2 := eq_ma2_ma2Vec (hMA 2).1 (hMA 2).2
    have hv0 := hVk_span 0; have hv1 := hVk_span 1; have hv2 := hVk_span 2
    have hst_a01 : st 0 * (ma2Vec (V 0)).2.2.1 + st 1 * (ma2Vec (V 1)).2.2.1 +
        st 2 * (ma2Vec (V 2)).2.2.1 = 0 := by
      have : p10 * (st 0 * (ma2Vec (V 0)).2.2.1 + st 1 * (ma2Vec (V 1)).2.2.1 +
          st 2 * (ma2Vec (V 2)).2.2.1) = 0 := by
        linear_combination p01 * hst1 - st 0 * hv0.2 - st 1 * hv1.2 - st 2 * hv2.2
      exact (mul_eq_zero.mp this).resolve_left hp10_ne
    rw [h0, h1, h2, hv0.1, hv1.1, hv2.1]
    simp only [ma2, map_zero, zero_mul, zero_add]
    have hc1 : (C (st 0) * C (ma2Vec (V 0)).2.1 + C (st 1) * C (ma2Vec (V 1)).2.1 +
        C (st 2) * C (ma2Vec (V 2)).2.1 : MvPolynomial (Fin 2) K) = 0 := by
      simp only [← C_mul, ← C_add, hst1, map_zero]
    have hc2 : (C (st 0) * C (ma2Vec (V 0)).2.2.1 + C (st 1) * C (ma2Vec (V 1)).2.2.1 +
        C (st 2) * C (ma2Vec (V 2)).2.2.1 : MvPolynomial (Fin 2) K) = 0 := by
      simp only [← C_mul, ← C_add, hst_a01, map_zero]
    have hc3 : (C (st 0) * C (ma2Vec (V 0)).2.2.2 + C (st 1) * C (ma2Vec (V 1)).2.2.2 +
        C (st 2) * C (ma2Vec (V 2)).2.2.2 : MvPolynomial (Fin 2) K) = 0 := by
      simp only [← C_mul, ← C_add, hst2, map_zero]
    linear_combination X 0 * hc1 + X 1 * hc2 + hc3
  · -- If `C_ ≠ 0`: then `u10 ≠ 0` and `w01 ≠ 0`!
    have hu10_ne : u10 ≠ 0 := by
      intro hu0
      rw [hu0, map_zero, mul_zero, zero_mul, zero_add] at hU_ker
      have hC : (C u00 : MvPolynomial (Fin 2) K) = 0 := (mul_eq_zero.mp hU_ker.symm).resolve_left hC0
      have hu00 : u00 = 0 := by simpa using congrArg (MvPolynomial.eval (0 : Fin 2 → K)) hC
      exact hU_ne (by simp [hU_eq, hu0, hu00])
    have hw01_ne : w01 ≠ 0 := by
      intro hw0
      rw [hw0, map_zero, mul_zero, zero_mul, zero_add] at hW_ker
      have hC : (C w00 : MvPolynomial (Fin 2) K) = 0 := (mul_eq_zero.mp hW_ker.symm).resolve_left hC0
      have hw00 : w00 = 0 := by simpa using congrArg (MvPolynomial.eval (0 : Fin 2 → K)) hC
      exact hW_ne (by simp [hW_eq, hw0, hw00])
    set α := u00 / u10
    set β := w00 / w01
    have hD_eq : D = C_ * (X 0 + C α) := by
      have : D * C u10 = C_ * (X 0 + C α) * C u10 := by
        rw [hU_ker]
        have h1 : ((X 0 + C α) * C u10 : MvPolynomial (Fin 2) K) = C u10 * X 0 + C u00 := by
          rw [add_mul, ← C_mul, show α * u10 = u00 from div_mul_cancel₀ _ hu10_ne]; ring
        rw [mul_assoc, h1]
      exact mul_right_cancel₀ (C_ne_zero.mpr hu10_ne) this
    have hN_eq : N = -C_ * (X 1 + C β) := by
      have : -N * C w01 = C_ * (X 1 + C β) * C w01 := by
        rw [hW_ker]
        have h1 : ((X 1 + C β) * C w01 : MvPolynomial (Fin 2) K) = C w01 * X 1 + C w00 := by
          rw [add_mul, ← C_mul, show β * w01 = w00 from div_mul_cancel₀ _ hw01_ne]; ring
        rw [mul_assoc, h1]
      have h1 := mul_right_cancel₀ (C_ne_zero.mpr hw01_ne) this
      linear_combination -h1
    -- For EVERY `k : Fin 3`, `(X 0 + C α) ∂_x (V k) + (X 1 + C β) ∂_y (V k) = V k`!
    -- That forces `v11 = 0` AND `v00 = α * v10 + β * v01`!
    have hVk_span : ∀ k : Fin 3,
        (ma2Vec (V k)).1 = 0 ∧
        (ma2Vec (V k)).2.2.2 = α * (ma2Vec (V k)).2.1 + β * (ma2Vec (V k)).2.2.1 := by
      intro k
      have hk := hker k
      rw [hD_eq, hN_eq] at hk
      have hfac : C_ * ((X 0 + C α) * pderiv 0 (V k) + (X 1 + C β) * pderiv 1 (V k) - V k) = 0 := by
        linear_combination hk
      have hlin := (mul_eq_zero.mp hfac).resolve_left hC0
      have hVeq := eq_ma2_ma2Vec (hMA k).1 (hMA k).2
      set v := ma2Vec (V k)
      rw [hVeq] at hlin
      simp only [ma2, map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X,
        Pi.single_apply, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, Fin.reduceEq] at hlin
      have e0 := congrArg (MvPolynomial.eval (![-α, -β] : Fin 2 → K)) hlin
      have e1 := congrArg (MvPolynomial.eval (![1 - α, 1 - β] : Fin 2 → K)) hlin
      simp only [map_sub, map_add, map_mul, eval_C, eval_X, map_zero, Matrix.cons_val] at e0 e1
      have hv1 : v.1 = 0 := by linear_combination e1 - e0
      exact ⟨hv1, by rw [hv1] at e0; linear_combination -e0⟩
    -- So ALL THREE `V 0, V 1, V 2` lie in the 2D space `span{X 0 + C α, X 1 + C β}`!
    obtain ⟨st, hst_ne, hst1, hst2⟩ :=
      exists_null2 (fun k ↦ (ma2Vec (V k)).2.1) (fun k ↦ (ma2Vec (V k)).2.2.1)
    apply h_indep st hst_ne
    have h0 := eq_ma2_ma2Vec (hMA 0).1 (hMA 0).2
    have h1 := eq_ma2_ma2Vec (hMA 1).1 (hMA 1).2
    have h2 := eq_ma2_ma2Vec (hMA 2).1 (hMA 2).2
    have hv0 := hVk_span 0; have hv1 := hVk_span 1; have hv2 := hVk_span 2
    have hst_00 : st 0 * (ma2Vec (V 0)).2.2.2 + st 1 * (ma2Vec (V 1)).2.2.2 +
        st 2 * (ma2Vec (V 2)).2.2.2 = 0 := by
      rw [hv0.2, hv1.2, hv2.2]; linear_combination α * hst1 + β * hst2
    rw [h0, h1, h2, hv0.1, hv1.1, hv2.1]
    simp only [ma2, map_zero, zero_mul, zero_add]
    have hc1 : (C (st 0) * C (ma2Vec (V 0)).2.1 + C (st 1) * C (ma2Vec (V 1)).2.1 +
        C (st 2) * C (ma2Vec (V 2)).2.1 : MvPolynomial (Fin 2) K) = 0 := by
      simp only [← C_mul, ← C_add, hst1, map_zero]
    have hc2 : (C (st 0) * C (ma2Vec (V 0)).2.2.1 + C (st 1) * C (ma2Vec (V 1)).2.2.1 +
        C (st 2) * C (ma2Vec (V 2)).2.2.1 : MvPolynomial (Fin 2) K) = 0 := by
      simp only [← C_mul, ← C_add, hst2, map_zero]
    have hc3 : (C (st 0) * C (ma2Vec (V 0)).2.2.2 + C (st 1) * C (ma2Vec (V 1)).2.2.2 +
        C (st 2) * C (ma2Vec (V 2)).2.2.2 : MvPolynomial (Fin 2) K) = 0 := by
      simp only [← C_mul, ← C_add, hst_00, map_zero]
    linear_combination X 0 * hc1 + X 1 * hc2 + hc3

set_option maxHeartbeats 800000 in
/-- **Span uniqueness for 2-variable multiaffine pencils with equal Wronskian ratio**:
if two non-degenerate 2-variable multiaffine pencils `(V₁, V₀)` and `(W₁, W₀)` satisfy
`W_x(V₁, V₀) * W_y(W₁, W₀) = W_y(V₁, V₀) * W_x(W₁, W₀)` (same ratio `N/D`!), then
`W₁, W₀ ∈ span_K{V₁, V₀}` (over `[IsAlgClosed K] [CharZero K]`). -/
theorem span_eq_of_wronsk_ratio_eq [IsAlgClosed K] [CharZero K]
    (a11 a10 a01 a00 b11 b10 b01 b00 c11 c10 c01 c00 d11 d10 d01 d00 : K)
    (hWxV : wronskX a11 a10 a01 a00 b11 b10 b01 b00 ≠ (0, 0, 0))
    (hWyV : wronskY a11 a10 a01 a00 b11 b10 b01 b00 ≠ (0, 0, 0))
    (hWxW : wronskX c11 c10 c01 c00 d11 d10 d01 d00 ≠ (0, 0, 0))
    (hWyW : wronskY c11 c10 c01 c00 d11 d10 d01 d00 ≠ (0, 0, 0))
    (hratio :
      (pderiv 0 (ma2 a11 a10 a01 a00) * ma2 b11 b10 b01 b00 -
        ma2 a11 a10 a01 a00 * pderiv 0 (ma2 b11 b10 b01 b00)) *
      (pderiv 1 (ma2 c11 c10 c01 c00) * ma2 d11 d10 d01 d00 -
        ma2 c11 c10 c01 c00 * pderiv 1 (ma2 d11 d10 d01 d00)) =
      (pderiv 1 (ma2 a11 a10 a01 a00) * ma2 b11 b10 b01 b00 -
        ma2 a11 a10 a01 a00 * pderiv 1 (ma2 b11 b10 b01 b00)) *
      (pderiv 0 (ma2 c11 c10 c01 c00) * ma2 d11 d10 d01 d00 -
        ma2 c11 c10 c01 c00 * pderiv 0 (ma2 d11 d10 d01 d00))) :
    ∃ (u11 u12 u21 u22 : K), u11 * u22 - u12 * u21 ≠ 0 ∧
      ma2 c11 c10 c01 c00 = C u11 * ma2 a11 a10 a01 a00 + C u12 * ma2 b11 b10 b01 b00 ∧
      ma2 d11 d10 d01 d00 = C u21 * ma2 a11 a10 a01 a00 + C u22 * ma2 b11 b10 b01 b00 := by
  have _ := hWxW
  have _ : Infinite K := IsAlgClosed.instInfinite
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  -- Step 1: First show `wronskX W = lam • wronskX V` and `wronskY W = lam • wronskY V` for some `lam ≠ 0`!
  set wxV := wronskX a11 a10 a01 a00 b11 b10 b01 b00
  set wyV := wronskY a11 a10 a01 a00 b11 b10 b01 b00
  set wxW := wronskX c11 c10 c01 c00 d11 d10 d01 d00
  set wyW := wronskY c11 c10 c01 c00 d11 d10 d01 d00
  have hpoly_W : ∀ (p11 p10 p01 p00 q11 q10 q01 q00 : K),
      (pderiv 0 (ma2 p11 p10 p01 p00) * ma2 q11 q10 q01 q00 -
        ma2 p11 p10 p01 p00 * pderiv 0 (ma2 q11 q10 q01 q00) =
        let w := wronskX p11 p10 p01 p00 q11 q10 q01 q00
        C w.1 * X 1 ^ 2 + C w.2.1 * X 1 + C w.2.2) ∧
      (pderiv 1 (ma2 p11 p10 p01 p00) * ma2 q11 q10 q01 q00 -
        ma2 p11 p10 p01 p00 * pderiv 1 (ma2 q11 q10 q01 q00) =
        let w := wronskY p11 p10 p01 p00 q11 q10 q01 q00
        C w.1 * X 0 ^ 2 + C w.2.1 * X 0 + C w.2.2) := by
    intro p11 p10 p01 p00 q11 q10 q01 q00
    simp only [ma2, wronskX, wronskY, map_add, map_sub, map_mul, Derivation.leibniz, smul_eq_mul,
      pderiv_C, pderiv_X, Pi.single_apply, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add,
      Fin.reduceEq]
    constructor <;> ring
  rw [(hpoly_W a11 a10 a01 a00 b11 b10 b01 b00).1, (hpoly_W a11 a10 a01 a00 b11 b10 b01 b00).2,
      (hpoly_W c11 c10 c01 c00 d11 d10 d01 d00).1, (hpoly_W c11 c10 c01 c00 d11 d10 d01 d00).2] at hratio
  -- Pick `y0` with `wxV(y0) ≠ 0`, and `x0` with `wyV(x0) ≠ 0`!
  have hex_quad : ∀ w : K × K × K, w ≠ (0, 0, 0) → ∃ t : K, w.1 * t ^ 2 + w.2.1 * t + w.2.2 ≠ 0 := by
    intro ⟨w2, w1, w0⟩ hw
    by_contra hall; push Not at hall
    have e0 := hall 0; have e1 := hall 1; have em1 := hall (-1)
    have hw0 : w0 = 0 := by linear_combination e0
    have hw2 : w2 = 0 := by
      have : 2 * w2 = 0 := by linear_combination e1 + em1 - 2 * e0
      exact (mul_eq_zero.mp this).resolve_left h2
    have hw1 : w1 = 0 := by linear_combination e1 - hw2 - hw0
    exact hw (by simp [hw2, hw1, hw0])
  obtain ⟨y0, hy0⟩ := hex_quad wxV hWxV
  obtain ⟨x0, hx0⟩ := hex_quad wyV hWyV
  have hWxW_ne : wxW.1 * y0 ^ 2 + wxW.2.1 * y0 + wxW.2.2 ≠ 0 := by
    intro h0
    obtain ⟨x1, hx1⟩ := hex_quad wyW hWyW
    have hev := congrArg (MvPolynomial.eval ![x1, y0]) hratio
    simp only [map_mul, map_add, map_pow, eval_C, eval_X, Matrix.cons_val] at hev
    rw [h0, mul_zero] at hev
    exact mul_ne_zero hy0 hx1 hev
  set lam := (wxW.1 * y0 ^ 2 + wxW.2.1 * y0 + wxW.2.2) / (wxV.1 * y0 ^ 2 + wxV.2.1 * y0 + wxV.2.2)
  have hlam : lam ≠ 0 := div_ne_zero hWxW_ne hy0
  have hlam_y : ∀ t : K, wyW.1 * t ^ 2 + wyW.2.1 * t + wyW.2.2 =
      lam * (wyV.1 * t ^ 2 + wyV.2.1 * t + wyV.2.2) := by
    intro t
    have hev := congrArg (MvPolynomial.eval ![t, y0]) hratio
    simp only [map_mul, map_add, map_pow, eval_C, eval_X, Matrix.cons_val] at hev
    simp only [lam]; rw [div_mul_eq_mul_div, eq_div_iff hy0]; linear_combination hev
  have hlam_x : ∀ t : K, wxW.1 * t ^ 2 + wxW.2.1 * t + wxW.2.2 =
      lam * (wxV.1 * t ^ 2 + wxV.2.1 * t + wxV.2.2) := by
    intro t
    have hev := congrArg (MvPolynomial.eval ![x0, t]) hratio
    simp only [map_mul, map_add, map_pow, eval_C, eval_X, Matrix.cons_val] at hev
    have hwy0 : wyW.1 * x0 ^ 2 + wyW.2.1 * x0 + wyW.2.2 =
        lam * (wyV.1 * x0 ^ 2 + wyV.2.1 * x0 + wyV.2.2) := hlam_y x0
    rw [hwy0] at hev
    have : (wxW.1 * t ^ 2 + wxW.2.1 * t + wxW.2.2 - lam * (wxV.1 * t ^ 2 + wxV.2.1 * t + wxV.2.2)) *
        (wyV.1 * x0 ^ 2 + wyV.2.1 * x0 + wyV.2.2) = 0 := by linear_combination -hev
    linear_combination (mul_eq_zero.mp this).resolve_right hx0
  have hcoeff_eq : ∀ u v : K × K × K, (∀ t : K, u.1 * t ^ 2 + u.2.1 * t + u.2.2 =
      lam * (v.1 * t ^ 2 + v.2.1 * t + v.2.2)) →
      u.1 = lam * v.1 ∧ u.2.1 = lam * v.2.1 ∧ u.2.2 = lam * v.2.2 := by
    intro ⟨u2, u1, u0⟩ ⟨v2, v1, v0⟩ hall
    have e0 := hall 0; have e1 := hall 1; have em1 := hall (-1)
    have h0 : u0 = lam * v0 := by linear_combination e0
    have h2' : u2 = lam * v2 := by
      have : 2 * (u2 - lam * v2) = 0 := by linear_combination e1 + em1 - 2 * e0
      linear_combination (mul_eq_zero.mp this).resolve_left h2
    exact ⟨h2', by linear_combination e1 - h2' - h0, h0⟩
  have hwx_eq := hcoeff_eq wxW wxV hlam_x
  have hwy_eq := hcoeff_eq wyW wyV hlam_y
  -- Step 2: Apply `pair_pencil_dichotomy` to `(V₁, V₀)`!
  obtain ⟨β, h, hβ, hh, α, γ₀, δ, ε, hαε, hcase⟩ :=
    pair_pencil_dichotomy h2 a11 a10 a01 a00 b11 b10 b01 b00 hWxV hWyV
  -- Pull `(W₁, W₀)` back by the SAME `β`!
  -- Show `mobPull2 β c` and `mobPull2 β d` lie in `span{A', B'}` where `A' = h11 V_β + h12 V0_β`, etc.!
  let A' := C h.1 * mobPull2 β a11 a10 a01 a00 + C h.2.1 * mobPull2 β b11 b10 b01 b00
  let B' := C h.2.2.1 * mobPull2 β a11 a10 a01 a00 + C h.2.2.2 * mobPull2 β b11 b10 b01 b00
  let Cβ := mobPull2 β c11 c10 c01 c00
  let Dβ := mobPull2 β d11 d10 d01 d00
  -- Note `W_x(Cβ, Dβ) = (lam / gdet h) * W_x(A', B')` and `W_y(Cβ, Dβ) = (lam / gdet h) * W_y(A', B')`!
  set μ := lam / gdet h
  have hμ : μ ≠ 0 := div_ne_zero hlam hh
  have hp00 : pderiv (0 : Fin 2) (X 0 : MvPolynomial (Fin 2) K) = 1 := by simp [pderiv_X]
  have hp01 : pderiv (0 : Fin 2) (X 1 : MvPolynomial (Fin 2) K) = 0 := by simp [pderiv_X]
  have hp10 : pderiv (1 : Fin 2) (X 0 : MvPolynomial (Fin 2) K) = 0 := by simp [pderiv_X]
  have hp11 : pderiv (1 : Fin 2) (X 1 : MvPolynomial (Fin 2) K) = 1 := by simp [pderiv_X]
  have hW_CD :
      pderiv 0 Cβ * Dβ - Cβ * pderiv 0 Dβ = C μ * (pderiv 0 A' * B' - A' * pderiv 0 B') ∧
      pderiv 1 Cβ * Dβ - Cβ * pderiv 1 Dβ = C μ * (pderiv 1 A' * B' - A' * pderiv 1 B') := by
    have hpull_W : ∀ (p11 p10 p01 p00 q11 q10 q01 q00 : K) (z : Fin 2 → K),
        let wX := wronskX p11 p10 p01 p00 q11 q10 q01 q00
        let wY := wronskY p11 p10 p01 p00 q11 q10 q01 q00
        let lx := β.1 * z 0 + β.2.1; let dx := β.2.2.1 * z 0 + β.2.2.2
        let ly := β.1 * z 1 + β.2.1; let dy := β.2.2.1 * z 1 + β.2.2.2
        eval z (pderiv 0 (mobPull2 β p11 p10 p01 p00) * mobPull2 β q11 q10 q01 q00 -
          mobPull2 β p11 p10 p01 p00 * pderiv 0 (mobPull2 β q11 q10 q01 q00)) =
          gdet β * (wX.1 * ly ^ 2 + wX.2.1 * ly * dy + wX.2.2 * dy ^ 2) ∧
        eval z (pderiv 1 (mobPull2 β p11 p10 p01 p00) * mobPull2 β q11 q10 q01 q00 -
          mobPull2 β p11 p10 p01 p00 * pderiv 1 (mobPull2 β q11 q10 q01 q00)) =
          gdet β * (wY.1 * lx ^ 2 + wY.2.1 * lx * dx + wY.2.2 * dx ^ 2) := by
      intro p11 p10 p01 p00 q11 q10 q01 q00 z
      simp only [mobPull2, gdet, wronskX, wronskY, map_sub, map_mul, map_add, Derivation.leibniz,
        smul_eq_mul, pderiv_C, hp00, hp01, hp10, hp11, eval_C, eval_X, map_one, map_zero]
      constructor <;> ring
    have hlin_W : ∀ (F G : MvPolynomial (Fin 2) K) (s : Fin 2),
        pderiv s (C h.1 * F + C h.2.1 * G) * (C h.2.2.1 * F + C h.2.2.2 * G) -
          (C h.1 * F + C h.2.1 * G) * pderiv s (C h.2.2.1 * F + C h.2.2.2 * G) =
          C (gdet h) * (pderiv s F * G - F * pderiv s G) := by
      intro F G s
      simp only [gdet, map_add, map_sub, map_mul, Derivation.leibniz, smul_eq_mul, pderiv_C,
        mul_zero]
      ring
    dsimp only [wxW, wxV, wyW, wyV] at hwx_eq hwy_eq
    constructor
    · refine MvPolynomial.funext fun z ↦ ?_
      dsimp only [A', B', Cβ, Dβ]
      rw [hlin_W _ _ 0]
      simp only [map_mul, eval_C, (hpull_W _ _ _ _ _ _ _ _ z).1, hwx_eq.1, hwx_eq.2.1, hwx_eq.2.2, μ]
      field_simp [hh]
    · refine MvPolynomial.funext fun z ↦ ?_
      dsimp only [A', B', Cβ, Dβ]
      rw [hlin_W _ _ 1]
      simp only [map_mul, eval_C, (hpull_W _ _ _ _ _ _ _ _ z).2, hwy_eq.1, hwy_eq.2.1, hwy_eq.2.2, μ]
      field_simp [hh]
  -- Express `Cβ = ma2 p11 p10 p01 p00`, `Dβ = ma2 q11 q10 q01 q00`:
  have hCD_deg : (Cβ.degreeOf 0 ≤ 1 ∧ Cβ.degreeOf 1 ≤ 1) ∧ (Dβ.degreeOf 0 ≤ 1 ∧ Dβ.degreeOf 1 ≤ 1) := by
    have hdeg_mob : ∀ u11 u10 u01 u00 : K,
        (mobPull2 β u11 u10 u01 u00).degreeOf 0 ≤ 1 ∧ (mobPull2 β u11 u10 u01 u00).degreeOf 1 ≤ 1 := by
      intro u11 u10 u01 u00
      have h1 : ∀ a b : K, (C a * X 0 + C b : MvPolynomial (Fin 2) K).degreeOf 0 ≤ 1 ∧
          (C a * X 0 + C b : MvPolynomial (Fin 2) K).degreeOf 1 = 0 := fun a b ↦
        ⟨(degreeOf_add_le 0 _ _).trans (max_le ((degreeOf_C_mul_le _ 0 _).trans (by simp [])) (by simp)),
         Nat.eq_zero_of_le_zero ((degreeOf_add_le 1 _ _).trans (max_le ((degreeOf_C_mul_le _ 1 _).trans (by simp [degreeOf_X])) (by simp)))⟩
      have h2' : ∀ a b : K, (C a * X 1 + C b : MvPolynomial (Fin 2) K).degreeOf 0 = 0 ∧
          (C a * X 1 + C b : MvPolynomial (Fin 2) K).degreeOf 1 ≤ 1 := fun a b ↦
        ⟨Nat.eq_zero_of_le_zero ((degreeOf_add_le 0 _ _).trans (max_le ((degreeOf_C_mul_le _ 0 _).trans (by simp [degreeOf_X])) (by simp))),
         (degreeOf_add_le 1 _ _).trans (max_le ((degreeOf_C_mul_le _ 1 _).trans (by simp [])) (by simp))⟩
      have hprod : ∀ (c a b a' b' : K),
          (C c * (C a * X 0 + C b) * (C a' * X 1 + C b') : MvPolynomial (Fin 2) K).degreeOf 0 ≤ 1 ∧
          (C c * (C a * X 0 + C b) * (C a' * X 1 + C b') : MvPolynomial (Fin 2) K).degreeOf 1 ≤ 1 := by
        intro c a b a' b'
        constructor
        · refine (degreeOf_mul_le 0 _ _).trans ?_
          have p1 := (degreeOf_C_mul_le _ 0 c).trans (h1 a b).1
          have p2 := (h2' a' b').1; omega
        · refine (degreeOf_mul_le 1 _ _).trans ?_
          have p1 := (degreeOf_C_mul_le _ 1 c).trans (le_of_eq (h1 a b).2)
          have p2 := (h2' a' b').2; omega
      constructor <;>
      · unfold mobPull2
        refine (degreeOf_add_le _ _ _).trans (max_le ?_ (by first | exact (hprod _ _ _ _ _).1 | exact (hprod _ _ _ _ _).2))
        refine (degreeOf_add_le _ _ _).trans (max_le ?_ (by first | exact (hprod _ _ _ _ _).1 | exact (hprod _ _ _ _ _).2))
        exact (degreeOf_add_le _ _ _).trans (max_le (by first | exact (hprod _ _ _ _ _).1 | exact (hprod _ _ _ _ _).2)
          (by first | exact (hprod _ _ _ _ _).1 | exact (hprod _ _ _ _ _).2))
    exact ⟨hdeg_mob _ _ _ _, hdeg_mob _ _ _ _⟩
  obtain ⟨p11, p10, p01, p00, hCβ_eq⟩ := eq_ma2_of_deg_le_one hCD_deg.1.1 hCD_deg.1.2
  obtain ⟨q11, q10, q01, q00, hDβ_eq⟩ := eq_ma2_of_deg_le_one hCD_deg.2.1 hCD_deg.2.2
  -- Show `Cβ, Dβ ∈ span{A', B'}` in both Case H and Case P!
  suffices hspan' : ∃ (r11 r12 r21 r22 : K), r11 * r22 - r12 * r21 ≠ 0 ∧
      Cβ = C r11 * A' + C r12 * B' ∧ Dβ = C r21 * A' + C r22 * B' by
    obtain ⟨r11, r12, r21, r22, hrdet, hC_sp, hD_sp⟩ := hspan'
    -- Un-pullback `β` by `mobPull2 (gadj β)` (which multiplies by `gdet β ^ 2`)!
    let u11 := r11 * h.1 + r12 * h.2.2.1
    let u12 := r11 * h.2.1 + r12 * h.2.2.2
    let u21 := r21 * h.1 + r22 * h.2.2.1
    let u22 := r21 * h.2.1 + r22 * h.2.2.2
    have hu_det : u11 * u22 - u12 * u21 ≠ 0 := by
      have : u11 * u22 - u12 * u21 = (r11 * r22 - r12 * r21) * gdet h := by
        simp only [u11, u12, u21, u22, gdet]; ring
      rw [this]; exact mul_ne_zero hrdet hh
    -- Check `mobPull2 β (c - u11 a - u12 b) = 0` ⇒ `ma2 c = u11 ma2 a + u12 ma2 b`!
    have hinj_mob2 : ∀ (x11 x10 x01 x00 : K), mobPull2 β x11 x10 x01 x00 = 0 →
        ma2 x11 x10 x01 x00 = 0 := by
      intro x11 x10 x01 x00 h0
      refine MvPolynomial.funext fun z ↦ ?_
      -- Evaluate at `mobAct (gadj β) z` when denominators are nonzero!
      -- Even simpler: direct 4×4 linear inversion of `coeffOf β`!
      have hev := fun u v ↦ congrArg (MvPolynomial.eval ![u, v]) h0
      have hsub : (ma2 x11 x10 x01 x00) *
          ((-C β.2.2.1 * X 0 + C β.1) * (-C β.2.2.1 * X 1 + C β.1)) = 0 := by
        refine MvPolynomial.funext fun z ↦ ?_
        simp only [map_mul, map_add, map_neg, eval_C, eval_X, map_zero]
        by_cases hd0 : -β.2.2.1 * z 0 + β.1 = 0
        · rw [hd0, zero_mul, mul_zero]
        by_cases hd1 : -β.2.2.1 * z 1 + β.1 = 0
        · rw [hd1, mul_zero, mul_zero]
        have h := hev ((β.2.2.2 * z 0 - β.2.1) / (-β.2.2.1 * z 0 + β.1))
          ((β.2.2.2 * z 1 - β.2.1) / (-β.2.2.1 * z 1 + β.1))
        simp only [eval_mobPull2, Matrix.cons_val, map_zero] at h
        have h1 : β.1 * ((β.2.2.2 * z 0 - β.2.1) / (-β.2.2.1 * z 0 + β.1)) + β.2.1 =
            gdet β * z 0 / (-β.2.2.1 * z 0 + β.1) := by
          rw [eq_div_iff hd0, add_mul, mul_assoc, div_mul_cancel₀ _ hd0]; simp only [gdet]; ring
        have h2' : β.2.2.1 * ((β.2.2.2 * z 0 - β.2.1) / (-β.2.2.1 * z 0 + β.1)) + β.2.2.2 =
            gdet β / (-β.2.2.1 * z 0 + β.1) := by
          rw [eq_div_iff hd0, add_mul, mul_assoc, div_mul_cancel₀ _ hd0]; simp only [gdet]; ring
        have h3 : β.1 * ((β.2.2.2 * z 1 - β.2.1) / (-β.2.2.1 * z 1 + β.1)) + β.2.1 =
            gdet β * z 1 / (-β.2.2.1 * z 1 + β.1) := by
          rw [eq_div_iff hd1, add_mul, mul_assoc, div_mul_cancel₀ _ hd1]; simp only [gdet]; ring
        have h4 : β.2.2.1 * ((β.2.2.2 * z 1 - β.2.1) / (-β.2.2.1 * z 1 + β.1)) + β.2.2.2 =
            gdet β / (-β.2.2.1 * z 1 + β.1) := by
          rw [eq_div_iff hd1, add_mul, mul_assoc, div_mul_cancel₀ _ hd1]; simp only [gdet]; ring
        rw [h1, h2', h3, h4] at h
        have hnz : gdet β ^ 2 / ((-β.2.2.1 * z 0 + β.1) * (-β.2.2.1 * z 1 + β.1)) ≠ 0 :=
          div_ne_zero (pow_ne_zero 2 hβ) (mul_ne_zero hd0 hd1)
        have hm : eval z (ma2 x11 x10 x01 x00) = 0 := by
          have : gdet β ^ 2 / ((-β.2.2.1 * z 0 + β.1) * (-β.2.2.1 * z 1 + β.1)) *
              eval z (ma2 x11 x10 x01 x00) = 0 := by
            rw [eval_ma2]; field_simp [hd0, hd1] at h ⊢; linear_combination h
          exact (mul_eq_zero.mp this).resolve_left hnz
        rw [hm, zero_mul]
      have hden_ne : (-C β.2.2.1 * X 0 + C β.1 : MvPolynomial (Fin 2) K) *
          (-C β.2.2.1 * X 1 + C β.1) ≠ 0 := by
        refine mul_ne_zero ?_ ?_
        · intro h'; have e0 := congrArg (MvPolynomial.eval (![0, 0] : Fin 2 → K)) h'
          have e1 := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → K)) h'
          simp only [map_add, map_mul, map_neg, eval_C, eval_X, map_zero, Matrix.cons_val] at e0 e1
          exact hβ (by simp [gdet, show β.1 = 0 by linear_combination e0,
            show β.2.2.1 = 0 by linear_combination -e1 + e0])
        · intro h'; have e0 := congrArg (MvPolynomial.eval (![0, 0] : Fin 2 → K)) h'
          have e1 := congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → K)) h'
          simp only [map_add, map_mul, map_neg, eval_C, eval_X, map_zero, Matrix.cons_val] at e0 e1
          exact hβ (by simp [gdet, show β.1 = 0 by linear_combination e0,
            show β.2.2.1 = 0 by linear_combination -e1 + e0])
      rw [(mul_eq_zero.mp hsub).resolve_right hden_ne, map_zero]
    refine ⟨u11, u12, u21, u22, hu_det, ?_, ?_⟩
    · have h0 : mobPull2 β (c11 - u11 * a11 - u12 * b11) (c10 - u11 * a10 - u12 * b10)
          (c01 - u11 * a01 - u12 * b01) (c00 - u11 * a00 - u12 * b00) = 0 := by
        have hlin : mobPull2 β (c11 - u11 * a11 - u12 * b11) (c10 - u11 * a10 - u12 * b10)
            (c01 - u11 * a01 - u12 * b01) (c00 - u11 * a00 - u12 * b00) =
            Cβ - C u11 * mobPull2 β a11 a10 a01 a00 - C u12 * mobPull2 β b11 b10 b01 b00 := by
          simp only [Cβ, mobPull2, map_sub, map_mul]; ring
        rw [hlin, hC_sp]; simp only [A', B', u11, u12, map_add, map_mul]; ring
      have hma0 := hinj_mob2 _ _ _ _ h0
      have : ma2 (c11 - u11 * a11 - u12 * b11) (c10 - u11 * a10 - u12 * b10)
          (c01 - u11 * a01 - u12 * b01) (c00 - u11 * a00 - u12 * b00) =
          ma2 c11 c10 c01 c00 - (C u11 * ma2 a11 a10 a01 a00 + C u12 * ma2 b11 b10 b01 b00) := by
        simp only [ma2, map_sub, map_mul]; ring
      rw [this] at hma0; exact sub_eq_zero.mp hma0
    · have h0 : mobPull2 β (d11 - u21 * a11 - u22 * b11) (d10 - u21 * a10 - u22 * b10)
          (d01 - u21 * a01 - u22 * b01) (d00 - u21 * a00 - u22 * b00) = 0 := by
        have hlin : mobPull2 β (d11 - u21 * a11 - u22 * b11) (d10 - u21 * a10 - u22 * b10)
            (d01 - u21 * a01 - u22 * b01) (d00 - u21 * a00 - u22 * b00) =
            Dβ - C u21 * mobPull2 β a11 a10 a01 a00 - C u22 * mobPull2 β b11 b10 b01 b00 := by
          simp only [Dβ, mobPull2, map_sub, map_mul]; ring
        rw [hlin, hD_sp]; simp only [A', B', u21, u22, map_add, map_mul]; ring
      have hma0 := hinj_mob2 _ _ _ _ h0
      have : ma2 (d11 - u21 * a11 - u22 * b11) (d10 - u21 * a10 - u22 * b10)
          (d01 - u21 * a01 - u22 * b01) (d00 - u21 * a00 - u22 * b00) =
          ma2 d11 d10 d01 d00 - (C u21 * ma2 a11 a10 a01 a00 + C u22 * ma2 b11 b10 b01 b00) := by
        simp only [ma2, map_sub, map_mul]; ring
      rw [this] at hma0; exact sub_eq_zero.mp hma0
  -- Now prove `hspan'` in Case H and Case P using `hW_CD`!
  rcases hcase with ⟨hA', hB'⟩ | ⟨hA', hB'⟩
  · -- Case H: `A' = X 1 * (C α * X 0 + C γ₀)`, `B' = C δ * X 0 + C ε`!
    -- `W_x(Cβ, Dβ) = μ * (α ε - γ₀ δ) * X 1`
    -- `W_y(Cβ, Dβ) = μ * (α X 0 + γ₀)(δ X 0 + ε)`
    dsimp only [A', B'] at hW_CD
    rw [hCβ_eq, hDβ_eq, hA', hB'] at hW_CD
    have hWx_CD : wronskX p11 p10 p01 p00 q11 q10 q01 q00 = (0, μ * (α * ε - γ₀ * δ), 0) := by
      have h1 := hW_CD.1
      rw [(hpoly_W p11 p10 p01 p00 q11 q10 q01 q00).1] at h1
      have hR : (C μ * (pderiv 0 (X 1 * (C α * X 0 + C γ₀)) * (C δ * X 0 + C ε) -
          X 1 * (C α * X 0 + C γ₀) * pderiv 0 (C δ * X 0 + C ε)) : MvPolynomial (Fin 2) K) =
          C (μ * (α * ε - γ₀ * δ)) * X 1 := by
        simp only [map_add, map_sub, map_mul, Derivation.leibniz, smul_eq_mul, pderiv_C,
          hp00, hp01, mul_one, mul_zero, add_zero]; ring
      rw [hR] at h1
      have e0 := congrArg (MvPolynomial.eval (![0, 0] : Fin 2 → K)) h1
      have e1 := congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → K)) h1
      have em1 := congrArg (MvPolynomial.eval (![0, -1] : Fin 2 → K)) h1
      simp only [map_add, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val] at e0 e1 em1
      ext
      · have : 2 * (wronskX p11 p10 p01 p00 q11 q10 q01 q00).1 = 0 := by linear_combination e1 + em1 - 2 * e0
        exact (mul_eq_zero.mp this).resolve_left h2
      · have : 2 * ((wronskX p11 p10 p01 p00 q11 q10 q01 q00).2.1 - μ * (α * ε - γ₀ * δ)) = 0 := by
          linear_combination e1 - em1
        linear_combination (mul_eq_zero.mp this).resolve_left h2
      · linear_combination e0
    have hWy_CD : wronskY p11 p10 p01 p00 q11 q10 q01 q00 =
        (μ * (α * δ), μ * (α * ε + γ₀ * δ), μ * (γ₀ * ε)) := by
      have h1 := hW_CD.2
      rw [(hpoly_W p11 p10 p01 p00 q11 q10 q01 q00).2] at h1
      have hR : (C μ * (pderiv 1 (X 1 * (C α * X 0 + C γ₀)) * (C δ * X 0 + C ε) -
          X 1 * (C α * X 0 + C γ₀) * pderiv 1 (C δ * X 0 + C ε)) : MvPolynomial (Fin 2) K) =
          C (μ * (α * δ)) * X 0 ^ 2 + C (μ * (α * ε + γ₀ * δ)) * X 0 + C (μ * (γ₀ * ε)) := by
        simp only [map_add, map_mul, Derivation.leibniz, smul_eq_mul, pderiv_C,
          hp10, hp11, mul_one, mul_zero, add_zero, zero_add]; ring
      rw [hR] at h1
      have e0 := congrArg (MvPolynomial.eval (![0, 0] : Fin 2 → K)) h1
      have e1 := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → K)) h1
      have em1 := congrArg (MvPolynomial.eval (![-1, 0] : Fin 2 → K)) h1
      simp only [map_add, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val] at e0 e1 em1
      ext
      · have : 2 * ((wronskY p11 p10 p01 p00 q11 q10 q01 q00).1 - μ * (α * δ)) = 0 := by
          linear_combination e1 + em1 - 2 * e0
        linear_combination (mul_eq_zero.mp this).resolve_left h2
      · have : 2 * ((wronskY p11 p10 p01 p00 q11 q10 q01 q00).2.1 - μ * (α * ε + γ₀ * δ)) = 0 := by
          linear_combination e1 - em1
        linear_combination (mul_eq_zero.mp this).resolve_left h2
      · linear_combination e0
    simp only [wronskX, wronskY, Prod.mk.injEq] at hWx_CD hWy_CD
    obtain ⟨hx2, hx1, hx0⟩ := hWx_CD
    obtain ⟨hy2, hy1, hy0⟩ := hWy_CD
    -- From `hx2 = 0` and `hx0 = 0`, pick `(s11, s12)` killing `(p10, p00)/(q10, q00)` and `(s21, s22)` killing `(p11, p01)/(q11, q01)`!
    obtain ⟨s11, s12, hs1_ne, hs1_10, hs1_00⟩ : ∃ u v : K, (u ≠ 0 ∨ v ≠ 0) ∧
        u * p10 + v * q10 = 0 ∧ u * p00 + v * q00 = 0 := by
      by_cases h1 : p10 ≠ 0
      · exact ⟨q10, -p10, Or.inr (neg_ne_zero.mpr h1), by ring, by linear_combination -hx0⟩
      · push Not at h1
        by_cases h2' : p00 ≠ 0
        · exact ⟨q00, -p00, Or.inr (neg_ne_zero.mpr h2'), by rw [h1] at hx0 ⊢; linear_combination hx0, by ring⟩
        · push Not at h2'; exact ⟨1, 0, Or.inl one_ne_zero, by simp [h1], by simp [h2']⟩
    obtain ⟨s21, s22, hs2_ne, hs2_11, hs2_01⟩ : ∃ u v : K, (u ≠ 0 ∨ v ≠ 0) ∧
        u * p11 + v * q11 = 0 ∧ u * p01 + v * q01 = 0 := by
      by_cases h1 : p11 ≠ 0
      · exact ⟨q11, -p11, Or.inr (neg_ne_zero.mpr h1), by ring, by linear_combination -hx2⟩
      · push Not at h1
        by_cases h2' : p01 ≠ 0
        · exact ⟨q01, -p01, Or.inr (neg_ne_zero.mpr h2'), by rw [h1] at hx2 ⊢; linear_combination hx2, by ring⟩
        · push Not at h2'; exact ⟨1, 0, Or.inl one_ne_zero, by simp [h1], by simp [h2']⟩
    have hs_det : s11 * s22 - s12 * s21 ≠ 0 := by
      intro hd0
      have hk11 : s11 * p11 + s12 * q11 = 0 := hs2_ne.elim
        (fun h ↦ (mul_eq_zero.mp (by linear_combination s11 * hs2_11 - q11 * hd0 : s21 * _ = 0)).resolve_left h)
        (fun h ↦ (mul_eq_zero.mp (by linear_combination s12 * hs2_11 + p11 * hd0 : s22 * _ = 0)).resolve_left h)
      have hk01 : s11 * p01 + s12 * q01 = 0 := hs2_ne.elim
        (fun h ↦ (mul_eq_zero.mp (by linear_combination s11 * hs2_01 - q01 * hd0 : s21 * _ = 0)).resolve_left h)
        (fun h ↦ (mul_eq_zero.mp (by linear_combination s12 * hs2_01 + p01 * hd0 : s22 * _ = 0)).resolve_left h)
      have hmid_ne : μ * (α * ε - γ₀ * δ) ≠ 0 := mul_ne_zero hμ hαε
      rcases hs1_ne with hu | hv
      · apply hmid_ne
        have : s11 * (μ * (α * ε - γ₀ * δ)) = 0 := by
          rw [← hx1]; linear_combination q00 * hk11 + q01 * hs1_10 - q10 * hk01 - q11 * hs1_00
        exact (mul_eq_zero.mp this).resolve_left hu
      · apply hmid_ne
        have : s12 * (μ * (α * ε - γ₀ * δ)) = 0 := by
          rw [← hx1]; linear_combination -p00 * hk11 - p01 * hs1_10 + p10 * hk01 + p11 * hs1_00
        exact (mul_eq_zero.mp this).resolve_left hv
    -- Let `P₁ = s11 Cβ + s12 Dβ = X 1 * (C a' * X 0 + C g')`, `P₀ = s21 Cβ + s22 Dβ = C d' * X 0 + C e'`!
    set a' := s11 * p11 + s12 * q11; set g' := s11 * p01 + s12 * q01
    set d' := s21 * p10 + s22 * q10; set e' := s21 * p00 + s22 * q00
    have hdet_agde : a' * e' - g' * d' = (s11 * s22 - s12 * s21) * (μ * (α * ε - γ₀ * δ)) := by
      simp only [a', g', d', e']
      rw [← hx1]
      linear_combination (s11 * p00 + s12 * q00) * hs2_11 - (s11 * p10 + s12 * q10) * hs2_01
    have hprod_eq : a' * d' = (s11 * s22 - s12 * s21) * (μ * (α * δ)) ∧
        a' * e' + g' * d' = (s11 * s22 - s12 * s21) * (μ * (α * ε + γ₀ * δ)) ∧
        g' * e' = (s11 * s22 - s12 * s21) * (μ * (γ₀ * ε)) := by
      refine ⟨?_, ?_, ?_⟩
      · simp only [a', d']; rw [← hy2]
        linear_combination (s11 * p10 + s12 * q10) * hs2_11
      · simp only [a', g', d', e']; rw [← hy1]
        linear_combination (s11 * p00 + s12 * q00) * hs2_11 + (s11 * p10 + s12 * q10) * hs2_01
      · simp only [g', e']; rw [← hy0]
        linear_combination (s11 * p00 + s12 * q00) * hs2_01
    -- Subtract `hdet_agde` from `hprod_eq.2.1` to get `a' * e' = ν * (α * ε)` and `g' * d' = ν * (γ₀ * δ)`!
    set ν := (s11 * s22 - s12 * s21) * μ
    have hν : ν ≠ 0 := mul_ne_zero hs_det hμ
    have hae : a' * e' = ν * (α * ε) := by
      have : 2 * (a' * e' - ν * (α * ε)) = 0 := by
        linear_combination hprod_eq.2.1 + hdet_agde
      linear_combination (mul_eq_zero.mp this).resolve_left h2
    have hgd : g' * d' = ν * (γ₀ * δ) := by
      have : 2 * (g' * d' - ν * (γ₀ * δ)) = 0 := by
        linear_combination hprod_eq.2.1 - hdet_agde
      linear_combination (mul_eq_zero.mp this).resolve_left h2
    -- From `a'*e' = ν*α*ε`, `g'*d' = ν*γ₀*δ`, `a'*d' = ν*α*δ`, `g'*e' = ν*γ₀*ε`:
    -- `(a', g') = t1 * (α, γ₀)` and `(d', e') = t2 * (δ, ε)` with `t1 * t2 = ν ≠ 0`!
    obtain ⟨t1, t2, ht1, ht2, ha'_eq, hg'_eq, hd'_eq, he'_eq⟩ :
        ∃ t1 t2 : K, t1 ≠ 0 ∧ t2 ≠ 0 ∧ a' = t1 * α ∧ g' = t1 * γ₀ ∧ d' = t2 * δ ∧ e' = t2 * ε := by
      have hα_or_γ : α ≠ 0 ∨ γ₀ ≠ 0 := by
        by_contra h0; push Not at h0; exact hαε (by simp [h0.1, h0.2])
      have hδ_or_ε : δ ≠ 0 ∨ ε ≠ 0 := by
        by_contra h0; push Not at h0; exact hαε (by simp [h0.1, h0.2])
      have h1 : a' * γ₀ - g' * α = 0 := by
        rcases hδ_or_ε with hδ | hε
        · have : (a' * γ₀ - g' * α) * d' = 0 := by
            linear_combination γ₀ * hprod_eq.1 - α * hgd
          -- Check if `d' = 0`! If `d' = 0`, then `ν * α * δ = 0` and `ν * γ₀ * δ = 0` ⇒ `α = γ₀ = 0`!
          have hd' : d' ≠ 0 := fun hd0 ↦ hα_or_γ.elim
            (fun hα ↦ mul_ne_zero (mul_ne_zero hν hα) hδ (by linear_combination -hprod_eq.1 + a' * hd0))
            (fun hγ ↦ mul_ne_zero (mul_ne_zero hν hγ) hδ (by linear_combination -hgd + g' * hd0))
          exact (mul_eq_zero.mp this).resolve_right hd'
        · have : (a' * γ₀ - g' * α) * e' = 0 := by
            linear_combination γ₀ * hae - α * hprod_eq.2.2
          have he' : e' ≠ 0 := fun he0 ↦ hα_or_γ.elim
            (fun hα ↦ mul_ne_zero (mul_ne_zero hν hα) hε (by linear_combination -hae + a' * he0))
            (fun hγ ↦ mul_ne_zero (mul_ne_zero hν hγ) hε (by linear_combination -hprod_eq.2.2 + g' * he0))
          exact (mul_eq_zero.mp this).resolve_right he'
      obtain ⟨t1, ha1, hg1⟩ : ∃ t1 : K, a' = t1 * α ∧ g' = t1 * γ₀ := by
        rcases hα_or_γ with hα | hγ
        · exact ⟨a' / α, by field_simp, by field_simp; linear_combination -h1⟩
        · exact ⟨g' / γ₀, by field_simp; linear_combination h1, by field_simp⟩
      have ht1_ne : t1 ≠ 0 := fun ht0 ↦ by
        rw [ht0, zero_mul] at ha1 hg1
        have := hdet_agde; rw [ha1, hg1] at this
        exact mul_ne_zero hν hαε (by linear_combination -this)
      refine ⟨t1, ν / t1, ht1_ne, div_ne_zero hν ht1_ne, ha1, hg1, ?_, ?_⟩
      · rcases hα_or_γ with hα | hγ
        · have : (t1 * α) * d' = ν * (α * δ) := by rw [← ha1]; linear_combination hprod_eq.1
          field_simp [ht1_ne]
          have : α * (t1 * d' - ν * δ) = 0 := by linear_combination this
          linear_combination (mul_eq_zero.mp this).resolve_left hα
        · have : (t1 * γ₀) * d' = ν * (γ₀ * δ) := by rw [← hg1]; exact hgd
          field_simp [ht1_ne]
          have : γ₀ * (t1 * d' - ν * δ) = 0 := by linear_combination this
          linear_combination (mul_eq_zero.mp this).resolve_left hγ
      · rcases hα_or_γ with hα | hγ
        · have : (t1 * α) * e' = ν * (α * ε) := by rw [← ha1]; exact hae
          field_simp [ht1_ne]
          have : α * (t1 * e' - ν * ε) = 0 := by linear_combination this
          linear_combination (mul_eq_zero.mp this).resolve_left hα
        · have : (t1 * γ₀) * e' = ν * (γ₀ * ε) := by rw [← hg1]; linear_combination hprod_eq.2.2
          field_simp [ht1_ne]
          have : γ₀ * (t1 * e' - ν * ε) = 0 := by linear_combination this
          linear_combination (mul_eq_zero.mp this).resolve_left hγ
    -- So `s11 Cβ + s12 Dβ = t1 A'` and `s21 Cβ + s22 Dβ = t2 B'`! Invert `s`!
    have hP1 : C s11 * Cβ + C s12 * Dβ = C t1 * A' := by
      dsimp only [A']; rw [hCβ_eq, hDβ_eq, hA']
      simp only [ma2]
      have h1 : (C s11 * C p11 + C s12 * C q11 : MvPolynomial (Fin 2) K) = C (t1 * α) := by
        rw [← C_mul, ← C_mul, ← C_add, ← ha'_eq]
      have h2' : (C s11 * C p01 + C s12 * C q01 : MvPolynomial (Fin 2) K) = C (t1 * γ₀) := by
        rw [← C_mul, ← C_mul, ← C_add, ← hg'_eq]
      have h3 : (C s11 * C p10 + C s12 * C q10 : MvPolynomial (Fin 2) K) = 0 := by
        rw [← C_mul, ← C_mul, ← C_add, hs1_10, map_zero]
      have h4 : (C s11 * C p00 + C s12 * C q00 : MvPolynomial (Fin 2) K) = 0 := by
        rw [← C_mul, ← C_mul, ← C_add, hs1_00, map_zero]
      simp only [map_mul] at h1 h2' ⊢
      linear_combination (X 0 * X 1) * h1 + X 1 * h2' + X 0 * h3 + h4
    have hP0 : C s21 * Cβ + C s22 * Dβ = C t2 * B' := by
      dsimp only [B']; rw [hCβ_eq, hDβ_eq, hB']
      simp only [ma2]
      have h1 : (C s21 * C p11 + C s22 * C q11 : MvPolynomial (Fin 2) K) = 0 := by
        rw [← C_mul, ← C_mul, ← C_add, hs2_11, map_zero]
      have h2' : (C s21 * C p01 + C s22 * C q01 : MvPolynomial (Fin 2) K) = 0 := by
        rw [← C_mul, ← C_mul, ← C_add, hs2_01, map_zero]
      have h3 : (C s21 * C p10 + C s22 * C q10 : MvPolynomial (Fin 2) K) = C (t2 * δ) := by
        rw [← C_mul, ← C_mul, ← C_add, ← hd'_eq]
      have h4 : (C s21 * C p00 + C s22 * C q00 : MvPolynomial (Fin 2) K) = C (t2 * ε) := by
        rw [← C_mul, ← C_mul, ← C_add, ← he'_eq]
      simp only [map_mul] at h3 h4 ⊢
      linear_combination (X 0 * X 1) * h1 + X 1 * h2' + X 0 * h3 + h4
    let r11 := s22 * t1 / (s11 * s22 - s12 * s21)
    let r12 := -s12 * t2 / (s11 * s22 - s12 * s21)
    let r21 := -s21 * t1 / (s11 * s22 - s12 * s21)
    let r22 := s11 * t2 / (s11 * s22 - s12 * s21)
    refine ⟨r11, r12, r21, r22, ?_, ?_, ?_⟩
    · have : r11 * r22 - r12 * r21 = t1 * t2 / (s11 * s22 - s12 * s21) := by
        simp only [r11, r12, r21, r22]; field_simp [hs_det]
      rw [this]; exact div_ne_zero (mul_ne_zero ht1 ht2) hs_det
    · have : C (s11 * s22 - s12 * s21) * Cβ = C (s22 * t1) * A' + C (-s12 * t2) * B' := by
        simp only [map_sub, map_mul, map_neg]; linear_combination C s22 * hP1 - C s12 * hP0
      have hdiv := congrArg (C (s11 * s22 - s12 * s21)⁻¹ * ·) this
      simp only [mul_add, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hs_det, map_one, one_mul] at hdiv
      rw [show (s11 * s22 - s12 * s21)⁻¹ * s22 * t1 = r11 by simp only [r11]; ring,
        show (s11 * s22 - s12 * s21)⁻¹ * -s12 * t2 = r12 by simp only [r12]; ring] at hdiv
      exact hdiv
    · have : C (s11 * s22 - s12 * s21) * Dβ = C (-s21 * t1) * A' + C (s11 * t2) * B' := by
        simp only [map_sub, map_mul, map_neg]; linear_combination -C s21 * hP1 + C s11 * hP0
      have hdiv := congrArg (C (s11 * s22 - s12 * s21)⁻¹ * ·) this
      simp only [mul_add, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hs_det, map_one, one_mul] at hdiv
      rw [show (s11 * s22 - s12 * s21)⁻¹ * -s21 * t1 = r21 by simp only [r21]; ring,
        show (s11 * s22 - s12 * s21)⁻¹ * s11 * t2 = r22 by simp only [r22]; ring] at hdiv
      exact hdiv
  · -- Case P: `A' = X 1 * (C δ * X 0 + C ε) + (C α * X 0 + C γ₀)`, `B' = C δ * X 0 + C ε`!
    -- `W_x(Cβ, Dβ) = μ * (α ε - γ₀ δ)` (constant!), `W_y(Cβ, Dβ) = μ * (δ X 0 + ε)²`!
    dsimp only [A', B'] at hW_CD
    rw [hCβ_eq, hDβ_eq, hA', hB'] at hW_CD
    have hWx_CD : wronskX p11 p10 p01 p00 q11 q10 q01 q00 = (0, 0, μ * (α * ε - γ₀ * δ)) := by
      have h1 := hW_CD.1
      rw [(hpoly_W p11 p10 p01 p00 q11 q10 q01 q00).1] at h1
      have hR : (C μ * (pderiv 0 (X 1 * (C δ * X 0 + C ε) + (C α * X 0 + C γ₀)) * (C δ * X 0 + C ε) -
          (X 1 * (C δ * X 0 + C ε) + (C α * X 0 + C γ₀)) * pderiv 0 (C δ * X 0 + C ε)) : MvPolynomial (Fin 2) K) =
          C (μ * (α * ε - γ₀ * δ)) := by
        simp only [map_add, map_sub, map_mul, Derivation.leibniz, smul_eq_mul, pderiv_C,
          hp00, hp01, mul_one, mul_zero, add_zero]; ring
      rw [hR] at h1
      have e0 := congrArg (MvPolynomial.eval (![0, 0] : Fin 2 → K)) h1
      have e1 := congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → K)) h1
      have em1 := congrArg (MvPolynomial.eval (![0, -1] : Fin 2 → K)) h1
      simp only [map_add, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val] at e0 e1 em1
      ext
      · have : 2 * (wronskX p11 p10 p01 p00 q11 q10 q01 q00).1 = 0 := by linear_combination e1 + em1 - 2 * e0
        exact (mul_eq_zero.mp this).resolve_left h2
      · have : 2 * (wronskX p11 p10 p01 p00 q11 q10 q01 q00).2.1 = 0 := by linear_combination e1 - em1
        exact (mul_eq_zero.mp this).resolve_left h2
      · linear_combination e0
    have hWy_CD : wronskY p11 p10 p01 p00 q11 q10 q01 q00 =
        (μ * δ ^ 2, μ * (2 * δ * ε), μ * ε ^ 2) := by
      have h1 := hW_CD.2
      rw [(hpoly_W p11 p10 p01 p00 q11 q10 q01 q00).2] at h1
      have hR : (C μ * (pderiv 1 (X 1 * (C δ * X 0 + C ε) + (C α * X 0 + C γ₀)) * (C δ * X 0 + C ε) -
          (X 1 * (C δ * X 0 + C ε) + (C α * X 0 + C γ₀)) * pderiv 1 (C δ * X 0 + C ε)) : MvPolynomial (Fin 2) K) =
          C (μ * δ ^ 2) * X 0 ^ 2 + C (μ * (2 * δ * ε)) * X 0 + C (μ * ε ^ 2) := by
        simp only [map_add, map_mul, map_pow, map_ofNat, Derivation.leibniz, smul_eq_mul, pderiv_C,
          hp10, hp11, mul_one, mul_zero, add_zero, zero_add]; ring
      rw [hR] at h1
      have e0 := congrArg (MvPolynomial.eval (![0, 0] : Fin 2 → K)) h1
      have e1 := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → K)) h1
      have em1 := congrArg (MvPolynomial.eval (![-1, 0] : Fin 2 → K)) h1
      simp only [map_add, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val] at e0 e1 em1
      ext
      · have : 2 * ((wronskY p11 p10 p01 p00 q11 q10 q01 q00).1 - μ * δ ^ 2) = 0 := by
          linear_combination e1 + em1 - 2 * e0
        linear_combination (mul_eq_zero.mp this).resolve_left h2
      · have : 2 * ((wronskY p11 p10 p01 p00 q11 q10 q01 q00).2.1 - μ * (2 * δ * ε)) = 0 := by
          linear_combination e1 - em1
        linear_combination (mul_eq_zero.mp this).resolve_left h2
      · linear_combination e0
    simp only [wronskX, wronskY, Prod.mk.injEq] at hWx_CD hWy_CD
    obtain ⟨hx2, hx1, hx0⟩ := hWx_CD
    obtain ⟨hy2, hy1, hy0⟩ := hWy_CD
    -- Pick `(s21, s22) ≠ (0, 0)` killing `(p11, p01)/(q11, q01)`, and complete to `(s11, s12; s21, s22)` with `det = 1`!
    obtain ⟨s21, s22, hs2_ne, hs2_11, hs2_01⟩ : ∃ u v : K, (u ≠ 0 ∨ v ≠ 0) ∧
        u * p11 + v * q11 = 0 ∧ u * p01 + v * q01 = 0 := by
      by_cases h1 : p11 ≠ 0
      · exact ⟨q11, -p11, Or.inr (neg_ne_zero.mpr h1), by ring, by linear_combination -hx2⟩
      · push Not at h1
        by_cases h2' : p01 ≠ 0
        · exact ⟨q01, -p01, Or.inr (neg_ne_zero.mpr h2'), by rw [h1] at hx2 ⊢; linear_combination hx2, by ring⟩
        · push Not at h2'; exact ⟨1, 0, Or.inl one_ne_zero, by simp [h1], by simp [h2']⟩
    obtain ⟨s11, s12, hs_det1⟩ : ∃ u1 u2 : K, u1 * s22 - u2 * s21 = 1 :=
      hs2_ne.elim
        (fun h ↦ ⟨0, -s21⁻¹, by rw [zero_mul, zero_sub, neg_mul, neg_neg, inv_mul_cancel₀ h]⟩)
        (fun h ↦ ⟨s22⁻¹, 0, by rw [zero_mul, sub_zero, inv_mul_cancel₀ h]⟩)
    set a1 := s11 * p11 + s12 * q11; set a0 := s11 * p01 + s12 * q01
    set b1 := s11 * p10 + s12 * q10; set b0 := s11 * p00 + s12 * q00
    set d1 := s21 * p10 + s22 * q10; set d0 := s21 * p00 + s22 * q00
    have hmid1 : a1 * d0 - a0 * d1 = 0 := by
      have hid : a1 * d0 - a0 * d1 = (s11 * s22 - s12 * s21) *
          (p11 * q00 + p10 * q01 - p01 * q10 - p00 * q11) := by
        simp only [a1, a0, d1, d0]
        linear_combination s11 * p00 * hs2_11 + s12 * q00 * hs2_11 - s11 * p10 * hs2_01 - s12 * q10 * hs2_01
      rw [hid, hx1, mul_zero]
    have hbot1 : b1 * d0 - b0 * d1 = μ * (α * ε - γ₀ * δ) := by
      have hid : b1 * d0 - b0 * d1 = (s11 * s22 - s12 * s21) * (p10 * q00 - p00 * q10) := by
        simp only [b1, b0, d1, d0]; ring
      rw [hid, hs_det1, one_mul, hx0]
    have hy_new : a1 * d1 = μ * δ ^ 2 ∧ a1 * d0 + a0 * d1 = μ * (2 * δ * ε) ∧ a0 * d0 = μ * ε ^ 2 := by
      refine ⟨?_, ?_, ?_⟩
      · have hid : a1 * d1 = (s11 * s22 - s12 * s21) * (p11 * q10 - p10 * q11) := by
          simp only [a1, d1]; linear_combination s11 * p10 * hs2_11 + s12 * q10 * hs2_11
        rw [hid, hs_det1, one_mul, hy2]
      · have hid : a1 * d0 + a0 * d1 = (s11 * s22 - s12 * s21) *
            (p11 * q00 + p01 * q10 - p10 * q01 - p00 * q11) := by
          simp only [a1, a0, d1, d0]
          linear_combination s11 * p00 * hs2_11 + s12 * q00 * hs2_11 + s11 * p10 * hs2_01 + s12 * q10 * hs2_01
        rw [hid, hs_det1, one_mul, hy1]
      · have hid : a0 * d0 = (s11 * s22 - s12 * s21) * (p01 * q00 - p00 * q01) := by
          simp only [a0, d0]; linear_combination s11 * p00 * hs2_01 + s12 * q00 * hs2_01
        rw [hid, hs_det1, one_mul, hy0]
    -- From `a1*d0 = a0*d1` and `a1*d0 + a0*d1 = 2 μ δ ε`, we get `a1*d0 = μ δ ε = a0*d1`!
    have had0 : a1 * d0 = μ * (δ * ε) := by
      have : 2 * (a1 * d0 - μ * (δ * ε)) = 0 := by linear_combination hy_new.2.1 + hmid1
      linear_combination (mul_eq_zero.mp this).resolve_left h2
    -- Hence `(a1, a0) = t1 * (δ, ε)` and `(d1, d0) = t2 * (δ, ε)` with `t1 * t2 = μ ≠ 0`!
    have hδ_or_ε : δ ≠ 0 ∨ ε ≠ 0 := by
      by_contra h0; push Not at h0; exact hαε (by simp [h0.1, h0.2])
    have hd_prop : d1 * ε - d0 * δ = 0 := by
      rcases hδ_or_ε with hδ | hε
      · have ha1_ne : a1 ≠ 0 := fun ha0 ↦ mul_ne_zero hμ (pow_ne_zero 2 hδ) (by simpa [ha0] using hy_new.1.symm)
        have : a1 * (d1 * ε - d0 * δ) = 0 := by linear_combination ε * hy_new.1 - δ * had0
        exact (mul_eq_zero.mp this).resolve_left ha1_ne
      · have ha0_ne : a0 ≠ 0 := fun ha0 ↦ mul_ne_zero hμ (pow_ne_zero 2 hε) (by simpa [ha0] using hy_new.2.2.symm)
        have : a0 * (d1 * ε - d0 * δ) = 0 := by
          linear_combination ε * (by linear_combination had0 - hmid1 : a0 * d1 = μ * (δ * ε)) - δ * hy_new.2.2
        exact (mul_eq_zero.mp this).resolve_left ha0_ne
    obtain ⟨t2, hd1_eq, hd0_eq⟩ : ∃ t2 : K, d1 = t2 * δ ∧ d0 = t2 * ε := by
      rcases hδ_or_ε with hδ | hε
      · exact ⟨d1 / δ, by field_simp, by field_simp; linear_combination -hd_prop⟩
      · exact ⟨d0 / ε, by field_simp; linear_combination hd_prop, by field_simp⟩
    have ht2_ne : t2 ≠ 0 := fun ht0 ↦ by
      rw [ht0, zero_mul] at hd1_eq hd0_eq
      exact mul_ne_zero hμ hαε (by rw [← hbot1, hd1_eq, hd0_eq]; ring)
    set t1 := μ / t2
    have ht1_ne : t1 ≠ 0 := div_ne_zero hμ ht2_ne
    have ha1_eq : a1 = t1 * δ := by
      rcases hδ_or_ε with hδ | hε
      · have : (t2 * δ) * a1 = μ * δ ^ 2 := by rw [← hd1_eq]; linear_combination hy_new.1
        have : δ * (t2 * a1 - μ * δ) = 0 := by linear_combination this
        have h' := (mul_eq_zero.mp this).resolve_left hδ
        simp only [t1]; field_simp [ht2_ne]; linear_combination h'
      · have : (t2 * ε) * a1 = μ * (δ * ε) := by rw [← hd0_eq]; linear_combination had0
        have : ε * (t2 * a1 - μ * δ) = 0 := by linear_combination this
        have h' := (mul_eq_zero.mp this).resolve_left hε
        simp only [t1]; field_simp [ht2_ne]; linear_combination h'
    have ha0_eq : a0 = t1 * ε := by
      rcases hδ_or_ε with hδ | hε
      · have : (t2 * δ) * a0 = μ * (δ * ε) := by rw [← hd1_eq]; linear_combination had0 - hmid1
        have : δ * (t2 * a0 - μ * ε) = 0 := by linear_combination this
        have h' := (mul_eq_zero.mp this).resolve_left hδ
        simp only [t1]; field_simp [ht2_ne]; linear_combination h'
      · have : (t2 * ε) * a0 = μ * ε ^ 2 := by rw [← hd0_eq]; linear_combination hy_new.2.2
        have : ε * (t2 * a0 - μ * ε) = 0 := by linear_combination this
        have h' := (mul_eq_zero.mp this).resolve_left hε
        simp only [t1]; field_simp [ht2_ne]; linear_combination h'
    -- From `b1 * (t2 ε) - b0 * (t2 δ) = (t1 * t2) * (α ε - γ₀ δ)`, `(b1 - t1 α) ε - (b0 - t1 γ₀) δ = 0`,
    -- so `(b1, b0) = t1 (α, γ₀) + k * (δ, ε)` for some `k : K`!
    have hb_diff : (b1 - t1 * α) * ε - (b0 - t1 * γ₀) * δ = 0 := by
      have : t2 * ((b1 - t1 * α) * ε - (b0 - t1 * γ₀) * δ) = 0 := by
        rw [hd1_eq, hd0_eq] at hbot1
        have htt : t1 * t2 = μ := by simp only [t1]; field_simp [ht2_ne]
        linear_combination hbot1 - (α * ε - γ₀ * δ) * htt
      exact (mul_eq_zero.mp this).resolve_left ht2_ne
    obtain ⟨k, hb1_eq, hb0_eq⟩ : ∃ k : K, b1 = t1 * α + k * δ ∧ b0 = t1 * γ₀ + k * ε := by
      rcases hδ_or_ε with hδ | hε
      · refine ⟨(b1 - t1 * α) / δ, by field_simp; ring, ?_⟩
        field_simp; linear_combination -hb_diff
      · refine ⟨(b0 - t1 * γ₀) / ε, ?_, by field_simp; ring⟩
        field_simp; linear_combination hb_diff
    -- So `s11 Cβ + s12 Dβ = t1 A' + k B'` and `s21 Cβ + s22 Dβ = t2 B'`! Invert `s` (det = 1)!
    have hP1 : C s11 * Cβ + C s12 * Dβ = C t1 * A' + C k * B' := by
      dsimp only [A', B']; rw [hCβ_eq, hDβ_eq, hA', hB']
      simp only [ma2]
      have h1 : (C s11 * C p11 + C s12 * C q11 : MvPolynomial (Fin 2) K) = C (t1 * δ) := by
        rw [← C_mul, ← C_mul, ← C_add, ← ha1_eq]
      have h2' : (C s11 * C p01 + C s12 * C q01 : MvPolynomial (Fin 2) K) = C (t1 * ε) := by
        rw [← C_mul, ← C_mul, ← C_add, ← ha0_eq]
      have h3 : (C s11 * C p10 + C s12 * C q10 : MvPolynomial (Fin 2) K) = C (t1 * α + k * δ) := by
        rw [← C_mul, ← C_mul, ← C_add, ← hb1_eq]
      have h4 : (C s11 * C p00 + C s12 * C q00 : MvPolynomial (Fin 2) K) = C (t1 * γ₀ + k * ε) := by
        rw [← C_mul, ← C_mul, ← C_add, ← hb0_eq]
      simp only [map_add, map_mul] at h1 h2' h3 h4 ⊢
      linear_combination (X 0 * X 1) * h1 + X 1 * h2' + X 0 * h3 + h4
    have hP0 : C s21 * Cβ + C s22 * Dβ = C t2 * B' := by
      dsimp only [B']; rw [hCβ_eq, hDβ_eq, hB']
      simp only [ma2]
      have h1 : (C s21 * C p11 + C s22 * C q11 : MvPolynomial (Fin 2) K) = 0 := by
        rw [← C_mul, ← C_mul, ← C_add, hs2_11, map_zero]
      have h2' : (C s21 * C p01 + C s22 * C q01 : MvPolynomial (Fin 2) K) = 0 := by
        rw [← C_mul, ← C_mul, ← C_add, hs2_01, map_zero]
      have h3 : (C s21 * C p10 + C s22 * C q10 : MvPolynomial (Fin 2) K) = C (t2 * δ) := by
        rw [← C_mul, ← C_mul, ← C_add, ← hd1_eq]
      have h4 : (C s21 * C p00 + C s22 * C q00 : MvPolynomial (Fin 2) K) = C (t2 * ε) := by
        rw [← C_mul, ← C_mul, ← C_add, ← hd0_eq]
      simp only [map_mul] at h3 h4 ⊢
      linear_combination (X 0 * X 1) * h1 + X 1 * h2' + X 0 * h3 + h4
    refine ⟨s22 * t1, s22 * k - s12 * t2, -s21 * t1, -s21 * k + s11 * t2, ?_, ?_, ?_⟩
    · have : (s22 * t1) * (-s21 * k + s11 * t2) - (s22 * k - s12 * t2) * (-s21 * t1) =
          (s11 * s22 - s12 * s21) * (t1 * t2) := by ring
      rw [this, hs_det1, one_mul]; exact mul_ne_zero ht1_ne ht2_ne
    · have h1 : C (s11 * s22 - s12 * s21) * Cβ = C (s22 * t1) * A' + C (s22 * k - s12 * t2) * B' := by
        simp only [map_sub, map_mul]; linear_combination C s22 * hP1 - C s12 * hP0
      rwa [hs_det1, map_one, one_mul] at h1
    · have h1 : C (s11 * s22 - s12 * s21) * Dβ = C (-s21 * t1) * A' + C (-s21 * k + s11 * t2) * B' := by
        simp only [map_sub, map_add, map_mul, map_neg]; linear_combination -C s21 * hP1 + C s11 * hP0
      rwa [hs_det1, map_one, one_mul] at h1

end

end IntegrableSystems.CubeType.O2DirectPhase2
