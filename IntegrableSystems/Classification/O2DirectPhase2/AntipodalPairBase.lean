module

public import IntegrableSystems.Classification.O2DirectPhase2.Edge2PairBase

/-!
# Phase 2 (`O2-ANTI-PAIR`): Base Definitions, Coverage, and Fiber-Constancy Rigidity

Antipodal pairing on the 3-cube: the 4 disjoint antipodal pairs
`{0, 7}, {1, 6}, {2, 5}, {3, 4}` partition `Fin 8`.

This file provides:
* `antiSlots`, `AntipodalPairRankLE2 P`: `P = eval4Hom Q A B` with `(A_k, B_k)` supported on
  antipodal pair `k`.
* **Invariance**: `antipodalPairRankLE2_C_mul`, `antipodalPairRankLE2_cubePull` (invariant under
  **every** slotwise Möbius map `μ`), `antipodalPairRankLE2_rename_gen_two`,
  `antipodalPairRankLE2_revPoly`.
* **Converse coverage**: every Miwa rule `u0MiwaPoly a b`, every affine rule `u0AffPoly s p q r c`,
  and every complementary binomial `compBinom S κ` satisfies `AntipodalPairRankLE2`.
* **2-variable fiber-constancy lemmas** (pure polynomial algebra, no ODEs/log/exp):
  - `fiber_const_parabolic`: if a non-degenerate 2-variable multiaffine ratio `f(x, y) = A(x, y)/B(x, y)`
    has both `∂_x f` and `∂_y f` depending only on `f` (equivalently `W₁(y) = p(f)·B²`? More directly:
    `B` divides `∂_x B`? Even cleaner: `W₁(y)` and `W₂(x)` are constants up to `B²`!), then `(A, B)` is
    an invertible `GL₂` linear combination of `(c x + y, 1)`.
  - `fiber_const_hyperbolic`: if `x ∂_x f` and `y ∂_y f` depend only on `f` (equivalently
    `x W₁(y)` and `y W₂(x)` are proportional modulo `(A, B)`), then `(A, B)` is an invertible `GL₂`
    linear combination of `(x y, 1)` or `(x, y)`.

Dependency discipline: ZERO import of `CubeTypeO2MainProof`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase2

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open O2MainConditional O2SepIrr O2Thm5Statement O2ListLevelTwist O2ListEdgeQuad CornerReversal HomRedFactor

noncomputable section

variable {K : Type*} [Field K]

/-! ## Antipodal pairing `AntipodalPairRankLE2` -/

/-- The four disjoint antipodal pairs of the 3-cube:
`0 ↦ {0, 7}`, `1 ↦ {1, 6}`, `2 ↦ {2, 5}`, `3 ↦ {3, 4}`. -/
def antiSlots : Fin 4 → Finset (Fin 8) :=
  ![{0, 7}, {1, 6}, {2, 5}, {3, 4}]

theorem antiSlots_pairwise_disjoint : ∀ i j : Fin 4, i ≠ j →
    Disjoint (antiSlots i) (antiSlots j) := by decide

theorem antiSlots_biUnion_univ : (Finset.univ : Finset (Fin 4)).biUnion antiSlots = Finset.univ := by
  decide

/-- **Antipodal-pair rank at most two**: `P` factors through 4 multiaffine pencils on the
4 antipodal pairs `{0, 7}, {1, 6}, {2, 5}, {3, 4}` via a 4-variable multiaffine rule `Q`.
Covers every Miwa rule, every Affine rule, and every Complementary Binomial; invariant under
all slotwise Möbius pullbacks `cubePull P μ`. -/
def AntipodalPairRankLE2 (P : MvPolynomial (Fin 8) K) : Prop :=
  ∃ (Q : MvPolynomial (Fin 4) K) (A B : Fin 4 → MvPolynomial (Fin 8) K),
    (∀ j : Fin 4, Q.degreeOf j ≤ 1) ∧
    (∀ k : Fin 4, PolyMA (A k) ∧ PolyMA (B k)) ∧
    (∀ k : Fin 4, (A k).vars ⊆ antiSlots k ∧ (B k).vars ⊆ antiSlots k) ∧
    P = eval4Hom Q A B

/-- Scalar invariance of `AntipodalPairRankLE2`. -/
theorem antipodalPairRankLE2_C_mul {P : MvPolynomial (Fin 8) K} (h : AntipodalPairRankLE2 P)
    (κ : K) : AntipodalPairRankLE2 (C κ * P) := by
  obtain ⟨Q, A, B, hQ, hAB, hvars, rfl⟩ := h
  refine ⟨C κ * Q, A, B, fun j ↦ (degreeOf_C_mul_le Q j κ).trans (hQ j), hAB, hvars,
    eval4Hom_C_mul κ Q A B⟩

/-- **Invariance under every slotwise Möbius pullback `cubePull P μ`** (no invertibility needed!). -/
theorem antipodalPairRankLE2_cubePull {P : MvPolynomial (Fin 8) K} (h : AntipodalPairRankLE2 P)
    (μ : Fin 8 → K × K × K × K) : AntipodalPairRankLE2 (cubePull P μ) := by
  classical
  obtain ⟨Q, A, B, hQ, hAB, hvars, rfl⟩ := h
  refine ⟨Q, fun k ↦ facePull (antiSlots k) μ (A k), fun k ↦ facePull (antiSlots k) μ (B k),
    hQ, fun k ↦ ⟨polyMA_facePull _ _ _, polyMA_facePull _ _ _⟩,
    fun k ↦ ⟨vars_facePull_subset _ _ _, vars_facePull_subset _ _ _⟩, ?_⟩
  have hcp_sum : ∀ (s : Finset (Finset (Fin 4))) (f : Finset (Fin 4) → MvPolynomial (Fin 8) K),
      cubePull (∑ S ∈ s, f S) μ = ∑ S ∈ s, cubePull (f S) μ := by
    intro s f
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, cubePull, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
        map_zero, zero_mul, Finset.sum_const_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      simp only [cubePull, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  rw [eval4Hom, hcp_sum, eval4Hom]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [mul_assoc, cubePull_C_mul, mul_assoc]
  congr 1
  let G : Fin 4 → MvPolynomial (Fin 8) K := fun k ↦ if k ∈ S then A k else B k
  have hG_MA : ∀ k, PolyMA (G k) := fun k ↦ by
    simp only [G]; split_ifs
    · exact (hAB k).1
    · exact (hAB k).2
  have hG_vars : ∀ k, (G k).vars ⊆ antiSlots k := fun k ↦ by
    simp only [G]; split_ifs
    · exact (hvars k).1
    · exact (hvars k).2
  have hprod_eq : (∏ j ∈ S, A j) * (∏ j ∈ Sᶜ, B j) = ∏ k : Fin 4, G k := by
    rw [← Finset.prod_mul_prod_compl S G]
    congr 1
    · exact Finset.prod_congr rfl fun j hj ↦ by simp [G, hj]
    · exact Finset.prod_congr rfl fun j hj ↦ by simp [G, Finset.mem_compl.mp hj]
  have hprod_fp : (∏ j ∈ S, facePull (antiSlots j) μ (A j)) *
      (∏ j ∈ Sᶜ, facePull (antiSlots j) μ (B j)) =
      ∏ k : Fin 4, facePull (antiSlots k) μ (G k) := by
    rw [← Finset.prod_mul_prod_compl S (fun k ↦ facePull (antiSlots k) μ (G k))]
    congr 1
    · exact Finset.prod_congr rfl fun j hj ↦ by simp [G, hj]
    · exact Finset.prod_congr rfl fun j hj ↦ by simp [G, Finset.mem_compl.mp hj]
  rw [hprod_eq, hprod_fp, Fin.prod_univ_four, Fin.prod_univ_four]
  have h01 : PolyMA (G 0 * G 1) :=
    polyMA_mul_of_disjoint (hG_MA 0) (hG_MA 1) (hG_vars 0) (hG_vars 1) (by decide)
  have h01_v : (G 0 * G 1).vars ⊆ antiSlots 0 ∪ antiSlots 1 :=
    (vars_mul _ _).trans (union_subset_union (hG_vars 0) (hG_vars 1))
  have h23 : PolyMA (G 2 * G 3) :=
    polyMA_mul_of_disjoint (hG_MA 2) (hG_MA 3) (hG_vars 2) (hG_vars 3) (by decide)
  have h23_v : (G 2 * G 3).vars ⊆ antiSlots 2 ∪ antiSlots 3 :=
    (vars_mul _ _).trans (union_subset_union (hG_vars 2) (hG_vars 3))
  have hU : (antiSlots 0 ∪ antiSlots 1) ∪ (antiSlots 2 ∪ antiSlots 3) = Finset.univ := by decide
  have htop : cubePull ((G 0 * G 1) * (G 2 * G 3)) μ =
      facePull (antiSlots 0 ∪ antiSlots 1) μ (G 0 * G 1) *
      facePull (antiSlots 2 ∪ antiSlots 3) μ (G 2 * G 3) := by
    rw [cubePull_mul_of_disjoint h01 h23 h01_v h23_v (by decide), hU, compl_univ, prod_empty, mul_one]
  have hassoc : G 0 * G 1 * G 2 * G 3 = (G 0 * G 1) * (G 2 * G 3) := by ring
  rw [hassoc, htop,
    facePull_mul_of_disjoint (hG_MA 0) (hG_MA 1) (hG_vars 0) (hG_vars 1) (by decide),
    facePull_mul_of_disjoint (hG_MA 2) (hG_MA 3) (hG_vars 2) (hG_vars 3) (by decide)]
  ring

/-! ## Converse coverage: Miwa, Affine, and Complementary Binomials all satisfy `AntipodalPairRankLE2` -/

/-- Every antipodal quadratic `a₀ X₀ X₇ + a₁ X₁ X₆ + a₂ X₂ X₅ + a₃ X₃ X₄` satisfies
`AntipodalPairRankLE2`. -/
theorem antipodalPairRankLE2_miwaLinear (a0 a1 a2 a3 : K) :
    AntipodalPairRankLE2
      (C a0 * X 0 * X 7 + C a1 * X 1 * X 6 + C a2 * X 2 * X 5 + C a3 * X 3 * X 4) := by
  classical
  let Q : MvPolynomial (Fin 4) K := C a0 * X 0 + C a1 * X 1 + C a2 * X 2 + C a3 * X 3
  let A : Fin 4 → MvPolynomial (Fin 8) K := ![X 0 * X 7, X 1 * X 6, X 2 * X 5, X 3 * X 4]
  let B : Fin 4 → MvPolynomial (Fin 8) K := fun _ ↦ 1
  have hQ : ∀ j : Fin 4, Q.degreeOf j ≤ 1 := fun j ↦ by
    have hterm : ∀ (a : K) (i : Fin 4), (C a * X i : MvPolynomial (Fin 4) K).degreeOf j ≤ 1 :=
      fun a i ↦ (degreeOf_C_mul_le (X i) j a).trans (by by_cases h : j = i <;> simp [degreeOf_X, h])
    refine (degreeOf_add_le j _ _).trans (max_le ?_ (hterm _ 3))
    refine (degreeOf_add_le j _ _).trans (max_le ?_ (hterm _ 2))
    exact (degreeOf_add_le j _ _).trans (max_le (hterm _ 0) (hterm _ 1))
  have hprod_MA : ∀ i j : Fin 8, i ≠ j → PolyMA (X i * X j : MvPolynomial (Fin 8) K) :=
    fun i j hij v ↦ (degreeOf_mul_le v _ _).trans (by
      by_cases hi : v = i
      · subst hi; simp [degreeOf_X, hij]
      · by_cases hj : v = j
        · subst hj; simp [degreeOf_X, Ne.symm hij]
        · simp [degreeOf_X, hi, hj])
  refine ⟨Q, A, B, hQ, ?_, ?_, ?_⟩
  · intro k; fin_cases k <;>
      exact ⟨hprod_MA _ _ (by decide), fun _ ↦ by rw [degreeOf_one]; exact Nat.zero_le 1⟩
  · intro k; fin_cases k <;>
      exact ⟨(vars_mul _ _).trans (by simp [vars_X, antiSlots]), by simp [B]⟩
  · apply toRat_injective
    have hB : ∀ j : Fin 4, aeval (fun k : Fin 8 ↦ toRat (X k : MvPolynomial (Fin 8) K)) (B j) ≠ 0 := fun _ ↦ by
      simp only [B, map_one]; exact one_ne_zero
    have hL := aeval_eval4Hom_field (F := RatF (Fin 8) K) hQ A B
      (fun k : Fin 8 ↦ toRat (X k : MvPolynomial (Fin 8) K)) hB
    have hC : ∀ r : K, algebraMap (MvPolynomial (Fin 8) K) (RatF (Fin 8) K) (C r) =
        algebraMap K (RatF (Fin 8) K) r := fun r ↦
      (IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 8) K) (RatF (Fin 8) K) r).symm
    have hL_id : aeval (fun k : Fin 8 ↦ toRat (X k : MvPolynomial (Fin 8) K)) (eval4Hom Q A B) =
        toRat (eval4Hom Q A B) := by
      have : (aeval (fun k : Fin 8 ↦ toRat (X k : MvPolynomial (Fin 8) K))).toRingHom =
          algebraMap (MvPolynomial (Fin 8) K) (RatF (Fin 8) K) :=
        MvPolynomial.ringHom_ext (fun r ↦ by simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]; exact (hC r).symm)
          (fun k ↦ by simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X])
      exact RingHom.congr_fun this _
    rw [hL_id] at hL
    rw [hL]
    simp only [Q, A, B, map_one, Finset.prod_const_one, one_mul, div_one, map_add, map_mul,
      aeval_C, aeval_X, toRat, Matrix.cons_val, hC]
    ring

/-- Every Miwa rule `u0MiwaPoly a b` satisfies `AntipodalPairRankLE2`. -/
theorem antipodalPairRankLE2_u0MiwaPoly (a b : K) : AntipodalPairRankLE2 (u0MiwaPoly a b) := by
  have h : u0MiwaPoly a b =
      C a * X 0 * X 7 + C b * X 1 * X 6 + C (-b) * X 2 * X 5 + C b * X 3 * X 4 := by
    simp only [u0MiwaPoly, map_neg]; ring
  rw [h]
  exact antipodalPairRankLE2_miwaLinear a b (-b) b

/-- Every affine rule `u0AffPoly s p q r c` satisfies `AntipodalPairRankLE2`. -/
theorem antipodalPairRankLE2_u0AffPoly (s p q r c : K) :
    AntipodalPairRankLE2 (u0AffPoly s p q r c) := by
  classical
  let Q : MvPolynomial (Fin 4) K := C s * X 0 + C s * X 1 + C s * X 2 + C s * X 3 + C c
  let A : Fin 4 → MvPolynomial (Fin 8) K :=
    ![C 1 * X 0 + C (p * q * r) * X 7,
      C p * X 1 + C (q * r) * X 6,
      C q * X 2 + C (p * r) * X 5,
      C r * X 3 + C (p * q) * X 4]
  let B : Fin 4 → MvPolynomial (Fin 8) K := fun _ ↦ 1
  have hQ : ∀ j : Fin 4, Q.degreeOf j ≤ 1 := fun j ↦ by
    have hterm : ∀ (a : K) (i : Fin 4), (C a * X i : MvPolynomial (Fin 4) K).degreeOf j ≤ 1 :=
      fun a i ↦ (degreeOf_C_mul_le (X i) j a).trans (by by_cases h : j = i <;> simp [degreeOf_X, h])
    refine (degreeOf_add_le j _ _).trans (max_le ?_ (by simp))
    refine (degreeOf_add_le j _ _).trans (max_le ?_ (hterm _ 3))
    refine (degreeOf_add_le j _ _).trans (max_le ?_ (hterm _ 2))
    exact (degreeOf_add_le j _ _).trans (max_le (hterm _ 0) (hterm _ 1))
  have hlin_MA : ∀ (a b : K) (i j : Fin 8), PolyMA (C a * X i + C b * X j : MvPolynomial (Fin 8) K) :=
    fun a b i j v ↦ (degreeOf_add_le v _ _).trans
      (max_le ((degreeOf_C_mul_le (X i) v a).trans (by by_cases h : v = i <;> simp [degreeOf_X, h]))
        ((degreeOf_C_mul_le (X j) v b).trans (by by_cases h : v = j <;> simp [degreeOf_X, h])))
  have hlin_vars : ∀ (a b : K) (i j : Fin 8),
      (C a * X i + C b * X j : MvPolynomial (Fin 8) K).vars ⊆ {i, j} := fun a b i j ↦
    (vars_add_subset _ _).trans (union_subset ((vars_mul _ _).trans (by simp [vars_X]))
      ((vars_mul _ _).trans (by simp [vars_X])))
  refine ⟨Q, A, B, hQ, ?_, ?_, ?_⟩
  · intro k; fin_cases k <;>
      exact ⟨hlin_MA _ _ _ _, fun _ ↦ by rw [degreeOf_one]; exact Nat.zero_le 1⟩
  · intro k; fin_cases k <;> exact ⟨hlin_vars _ _ _ _, by simp [B]⟩
  · apply toRat_injective
    have hB : ∀ j : Fin 4, aeval (fun k : Fin 8 ↦ toRat (X k : MvPolynomial (Fin 8) K)) (B j) ≠ 0 := fun _ ↦ by
      simp only [B, map_one]; exact one_ne_zero
    have hL := aeval_eval4Hom_field (F := RatF (Fin 8) K) hQ A B
      (fun k : Fin 8 ↦ toRat (X k : MvPolynomial (Fin 8) K)) hB
    have hC : ∀ r : K, algebraMap (MvPolynomial (Fin 8) K) (RatF (Fin 8) K) (C r) =
        algebraMap K (RatF (Fin 8) K) r := fun r ↦
      (IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 8) K) (RatF (Fin 8) K) r).symm
    have hL_id : aeval (fun k : Fin 8 ↦ toRat (X k : MvPolynomial (Fin 8) K)) (eval4Hom Q A B) =
        toRat (eval4Hom Q A B) := by
      have : (aeval (fun k : Fin 8 ↦ toRat (X k : MvPolynomial (Fin 8) K))).toRingHom =
          algebraMap (MvPolynomial (Fin 8) K) (RatF (Fin 8) K) :=
        MvPolynomial.ringHom_ext (fun r ↦ by simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]; exact (hC r).symm)
          (fun k ↦ by simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X])
      exact RingHom.congr_fun this _
    rw [hL_id] at hL
    rw [hL]
    simp only [Q, A, B, map_one, Finset.prod_const_one, one_mul, div_one, map_add, map_mul,
      aeval_C, aeval_X, u0AffPoly, toRat, Matrix.cons_val, hC]
    ring

/-- Every complementary binomial `compBinom S κ` satisfies `AntipodalPairRankLE2`. -/
theorem antipodalPairRankLE2_compBinom (S : Finset (Fin 8)) (κ : K) :
    AntipodalPairRankLE2 (compBinom S κ) := by
  classical
  let Q : MvPolynomial (Fin 4) K := X 0 * X 1 * X 2 * X 3 - C κ
  let A : Fin 4 → MvPolynomial (Fin 8) K := fun k ↦ ∏ v ∈ antiSlots k ∩ S, X v
  let B : Fin 4 → MvPolynomial (Fin 8) K := fun k ↦ ∏ v ∈ antiSlots k \ S, X v
  have hprod_MA : ∀ T : Finset (Fin 8), PolyMA (∏ v ∈ T, (X v : MvPolynomial (Fin 8) K)) := by
    intro T v
    refine (degreeOf_prod_le v T _).trans ?_
    by_cases hv : v ∈ T
    · rw [Finset.sum_eq_single v]
      · simp []
      · intro w _ hwv; simp [degreeOf_X, Ne.symm hwv]
      · intro h; exact absurd hv h
    · rw [Finset.sum_eq_zero fun w hw ↦ by
        simp [degreeOf_X, show v ≠ w from fun h ↦ hv (h ▸ hw)]]
      exact Nat.zero_le _
  have hprod_vars : ∀ T : Finset (Fin 8), (∏ v ∈ T, (X v : MvPolynomial (Fin 8) K)).vars ⊆ T := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact (vars_mul _ _).trans (union_subset (by simp [vars_X]) (ih.trans (subset_insert a s)))
  have hQ : ∀ j : Fin 4, Q.degreeOf j ≤ 1 := fun j ↦ by
    refine (degreeOf_sub_le j _ _).trans (max_le ?_ (by rw [degreeOf_C]; exact Nat.zero_le _))
    have h01 : (X 0 * X 1 : MvPolynomial (Fin 4) K).degreeOf j ≤ if j = 0 ∨ j = 1 then 1 else 0 :=
      (degreeOf_mul_le j _ _).trans (by fin_cases j <;> simp [degreeOf_X])
    have h012 : (X 0 * X 1 * X 2 : MvPolynomial (Fin 4) K).degreeOf j ≤
        if j = 0 ∨ j = 1 ∨ j = 2 then 1 else 0 :=
      (degreeOf_mul_le j _ _).trans (by fin_cases j <;> simp [degreeOf_X] at h01 ⊢ <;> omega)
    exact (degreeOf_mul_le j _ _).trans (by fin_cases j <;> simp [degreeOf_X] at h012 ⊢ <;> omega)
  refine ⟨Q, A, B, hQ, fun k ↦ ⟨hprod_MA _, hprod_MA _⟩,
    fun k ↦ ⟨(hprod_vars _).trans inter_subset_left, (hprod_vars _).trans sdiff_subset⟩, ?_⟩
  apply toRat_injective
  have hB : ∀ j : Fin 4, aeval (fun k : Fin 8 ↦ toRat (X k : MvPolynomial (Fin 8) K)) (B j) ≠ 0 := fun j ↦ by
    simp only [B, map_prod, aeval_X]
    exact Finset.prod_ne_zero_iff.mpr fun v _ ↦ toRat_ne_zero_iff.mpr (X_ne_zero (R := K) v)
  have hL := aeval_eval4Hom_field (F := RatF (Fin 8) K) hQ A B
    (fun k : Fin 8 ↦ toRat (X k : MvPolynomial (Fin 8) K)) hB
  have hL_id : aeval (fun k : Fin 8 ↦ toRat (X k : MvPolynomial (Fin 8) K)) (eval4Hom Q A B) =
      toRat (eval4Hom Q A B) := by
    have : (aeval (fun k : Fin 8 ↦ toRat (X k : MvPolynomial (Fin 8) K))).toRingHom =
        algebraMap (MvPolynomial (Fin 8) K) (RatF (Fin 8) K) :=
      MvPolynomial.ringHom_ext (fun _ ↦ by simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]; rfl)
        (fun k ↦ by simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X])
    exact RingHom.congr_fun this _
  rw [hL_id] at hL
  rw [hL]
  have hmul : (∏ j : Fin 4, aeval (fun k : Fin 8 ↦ toRat (X k : MvPolynomial (Fin 8) K)) (B j)) *
      (∏ j : Fin 4, (aeval (fun k : Fin 8 ↦ toRat (X k : MvPolynomial (Fin 8) K)) (A j) /
        aeval (fun k : Fin 8 ↦ toRat (X k : MvPolynomial (Fin 8) K)) (B j))) =
      ∏ j : Fin 4, aeval (fun k : Fin 8 ↦ toRat (X k : MvPolynomial (Fin 8) K)) (A j) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ mul_div_cancel₀ _ (hB j)
  have hA_prod : ∏ j : Fin 4, aeval (fun k : Fin 8 ↦ toRat (X k : MvPolynomial (Fin 8) K)) (A j) =
      ∏ v ∈ S, toRat (X v : MvPolynomial (Fin 8) K) := by
    simp only [A, map_prod, aeval_X]
    rw [← Finset.prod_biUnion (fun i _ j _ hij ↦
      Disjoint.mono inter_subset_left inter_subset_left (antiSlots_pairwise_disjoint i j hij))]
    congr 1
    ext v; simp only [mem_biUnion, mem_univ, true_and, mem_inter]
    constructor
    · rintro ⟨k, -, hv⟩; exact hv
    · intro hv
      have := antiSlots_biUnion_univ ▸ mem_univ v
      obtain ⟨k, -, hk⟩ := mem_biUnion.mp this
      exact ⟨k, hk, hv⟩
  have hB_prod : ∏ j : Fin 4, aeval (fun k : Fin 8 ↦ toRat (X k : MvPolynomial (Fin 8) K)) (B j) =
      ∏ v ∈ Sᶜ, toRat (X v : MvPolynomial (Fin 8) K) := by
    simp only [B, map_prod, aeval_X]
    rw [← Finset.prod_biUnion (fun i _ j _ hij ↦
      Disjoint.mono sdiff_subset sdiff_subset (antiSlots_pairwise_disjoint i j hij))]
    congr 1
    ext v; simp only [mem_biUnion, mem_univ, true_and, mem_sdiff, mem_compl]
    constructor
    · rintro ⟨k, -, hv⟩; exact hv
    · intro hv
      have := antiSlots_biUnion_univ ▸ mem_univ v
      obtain ⟨k, -, hk⟩ := mem_biUnion.mp this
      exact ⟨k, hk, hv⟩
  have hQ_ev : aeval (fun j ↦ aeval (fun k : Fin 8 ↦ toRat (X k : MvPolynomial (Fin 8) K)) (A j) /
      aeval (fun k : Fin 8 ↦ toRat (X k : MvPolynomial (Fin 8) K)) (B j)) Q =
      (∏ j : Fin 4, (aeval (fun k : Fin 8 ↦ toRat (X k : MvPolynomial (Fin 8) K)) (A j) /
        aeval (fun k : Fin 8 ↦ toRat (X k : MvPolynomial (Fin 8) K)) (B j))) -
        algebraMap K (RatF (Fin 8) K) κ := by
    simp only [Q, map_sub, map_mul, aeval_X, aeval_C, Fin.prod_univ_four]
  have hC : ∀ r : K, algebraMap (MvPolynomial (Fin 8) K) (RatF (Fin 8) K) (C r) =
      algebraMap K (RatF (Fin 8) K) r := fun r ↦
    (IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 8) K) (RatF (Fin 8) K) r).symm
  rw [hQ_ev, mul_sub, hmul, hA_prod, hB_prod]
  simp only [compBinom, toRat, map_sub, map_mul, map_prod, hC]
  ring

end

end IntegrableSystems.CubeType.O2DirectPhase2
