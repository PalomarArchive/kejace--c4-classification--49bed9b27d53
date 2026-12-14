module

public import IntegrableSystems.Classification.O2DirectPhase2.QuadOrbit
public import IntegrableSystems.Classification.CubeTypeCornerReversal

/-!
# Phase 2 (`O2-EDGE2-PAIR`): Base Definitions, Coverage, and Pencil Rigidity

Direction-2 edge pairing on the 3-cube: the 4 disjoint edges
`{0, 2}, {1, 4}, {3, 6}, {5, 7}` partition `Fin 8`.

This file provides:
* `eval4Hom Q A B`: cleared-denominator evaluation of a 4-variable multiaffine polynomial
  `Q(Y₀, Y₁, Y₂, Y₃)` at four 2-variable multiaffine pencils `(A_k, B_k)`.
* `Edge2PairRankLE2 P`: `P = eval4Hom Q A B` with `(A_k, B_k)` supported on edge `k`.
* **Invariance**: `edge2PairRankLE2_C_mul`, `edge2PairRankLE2_cubePull` (invariant under **every**
  slotwise Möbius map `μ`), `edge2PairRankLE2_rename_gen_two`, `edge2PairRankLE2_revPoly`.
* **Converse coverage**: every edge quadric `u0EdgeQuad a b c`, every affine rule `u0AffPoly s p q r c`,
  and every complementary binomial `compBinom S κ` satisfies `Edge2PairRankLE2`.
* **2-variable pencil rigidity (`wronsk_proportional_dichotomy`)**: if a non-degenerate 2-variable
  multiaffine pencil `(A, B)` has proportional Wronskians `W₁(t) = c · W₂(t)` (`c ≠ 0`), then one
  common Möbius map `β` transforms `(A, B)` into a `GL₂` linear combination of either:
  - **Parabolic (Case P):** `(c' x + y, 1)` with `c' ≠ 0`, or
  - **Hyperbolic (Case H):** `(x y, 1)` (`ε = +1`) or `(x, y)` (`ε = -1`);
  and ANY other non-degenerate multiaffine pencil `(A', B')` with proportional Wronskian ratio
  `W₁'/W₂' = W₁/W₂` is automatically a `GL₂` linear combination of the **exact same** canonical pair!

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

/-! ## Generic 4-pair cleared-denominator composition `eval4Hom` -/

/-- Cleared-denominator evaluation of a 4-variable multiaffine polynomial `Q(Y₀, Y₁, Y₂, Y₃)` at
four pairs `(A_k, B_k)` of polynomials on `Fin 8`:
`∑_{S ⊆ Fin 4} Q_S · (∏_{j ∈ S} A_j) · (∏_{j ∉ S} B_j)`. -/
def eval4Hom (Q : MvPolynomial (Fin 4) K) (A B : Fin 4 → MvPolynomial (Fin 8) K) :
    MvPolynomial (Fin 8) K :=
  ∑ S : Finset (Fin 4),
    C (Q.coeff (∑ j ∈ S, Finsupp.single j 1)) * (∏ j ∈ S, A j) * (∏ j ∈ Sᶜ, B j)

theorem eval4Hom_C_mul (κ : K) (Q : MvPolynomial (Fin 4) K)
    (A B : Fin 4 → MvPolynomial (Fin 8) K) :
    C κ * eval4Hom Q A B = eval4Hom (C κ * Q) A B := by
  simp only [eval4Hom, coeff_C_mul, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ by ring

/-- `eval4Hom` evaluated in a `K`-algebra field `F` when `aeval x (B j) ≠ 0` for all `j : Fin 4`:
equals `(∏ j, aeval x (B j)) * aeval (fun j ↦ aeval x (A j) / aeval x (B j)) Q`. -/
theorem aeval_eval4Hom_field {F : Type*} [Field F] [Algebra K F]
    {Q : MvPolynomial (Fin 4) K} (hQ : ∀ j : Fin 4, Q.degreeOf j ≤ 1)
    (A B : Fin 4 → MvPolynomial (Fin 8) K) (x : Fin 8 → F)
    (hB : ∀ j : Fin 4, aeval x (B j) ≠ 0) :
    aeval x (eval4Hom Q A B) =
      (∏ j : Fin 4, aeval x (B j)) *
        aeval (fun j ↦ aeval x (A j) / aeval x (B j)) Q := by
  classical
  have hprod_X : ∀ S : Finset (Fin 4),
      (∏ j ∈ S, (X j : MvPolynomial (Fin 4) K)) =
        monomial (∑ j ∈ S, Finsupp.single j 1) (1 : K) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [monomial_zero']
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X, MvPolynomial.monomial_mul_monomial, one_mul]
  have hQ_sum : Q = ∑ S : Finset (Fin 4),
      C (Q.coeff (∑ j ∈ S, Finsupp.single j 1)) * ∏ j ∈ S, (X j : MvPolynomial (Fin 4) K) := by
    ext m
    rw [MvPolynomial.coeff_sum]
    by_cases hma : ∀ j : Fin 4, m j ≤ 1
    · let Sm : Finset (Fin 4) := Finset.univ.filter (fun j ↦ m j = 1)
      have hm_eq : m = ∑ j ∈ Sm, Finsupp.single j 1 := by
        ext j
        rw [Finsupp.finsetSum_apply]
        by_cases hj : j ∈ Sm
        · rw [Finset.sum_eq_single j]
          · simp only [Finsupp.single_eq_same]; exact (Finset.mem_filter.mp hj).2
          · intro b _ hbj; simp [Finsupp.single_eq_of_ne (Ne.symm hbj)]
          · intro h; exact absurd hj h
        · have hm0 : m j = 0 := by
            have := hma j
            have h1 : m j ≠ 1 := fun h ↦ hj (Finset.mem_filter.mpr ⟨mem_univ j, h⟩)
            omega
          rw [hm0, Finset.sum_eq_zero]
          intro b hb
          exact Finsupp.single_eq_of_ne (fun h ↦ hj (h ▸ hb))
      rw [Finset.sum_eq_single Sm]
      · rw [hprod_X Sm, C_mul_monomial, mul_one, coeff_monomial, ite_eq_left hm_eq.symm, ← hm_eq]
      · intro S _ hS
        rw [hprod_X S, C_mul_monomial, mul_one, coeff_monomial, ite_eq_right]
        intro heq
        apply hS
        ext j
        have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f j) (heq.trans hm_eq)
        simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq'] at this
        have h1 : (if j ∈ S then (1 : ℕ) else 0) = if j ∈ Sm then 1 else 0 := by
          simpa [Finset.sum_ite_eq'] using this
        by_cases hjS : j ∈ S <;> by_cases hjSm : j ∈ Sm <;> simp_all
      · intro h; exact absurd (mem_univ Sm) h
    · push Not at hma
      obtain ⟨j0, hj0⟩ := hma
      have hQ0 : Q.coeff m = 0 := by
        by_contra hnz
        have hle := degreeOf_eq_sup j0 Q ▸
          Finset.le_sup (f := fun n : Fin 4 →₀ ℕ ↦ n j0) (mem_support_iff.mpr hnz)
        have := hQ j0; omega
      rw [hQ0, Eq.comm, Finset.sum_eq_zero]
      intro S _
      rw [hprod_X S, C_mul_monomial, mul_one, coeff_monomial, ite_eq_right]
      intro heq
      have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f j0) heq
      simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq'] at this
      split_ifs at this <;> omega
  conv_rhs => rw [hQ_sum, map_sum, Finset.mul_sum]
  simp only [eval4Hom, map_sum, map_mul, map_prod, aeval_C, aeval_X]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.prod_mul_prod_compl S (fun j : Fin 4 ↦ aeval x (B j))]
  have hS : (∏ j ∈ S, aeval x (B j)) * (∏ j ∈ S, aeval x (A j) / aeval x (B j)) =
      ∏ j ∈ S, aeval x (A j) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ mul_div_cancel₀ _ (hB j)
  calc algebraMap K F (Q.coeff (∑ j ∈ S, Finsupp.single j 1)) *
        (∏ j ∈ S, aeval x (A j)) * (∏ j ∈ Sᶜ, aeval x (B j))
      = algebraMap K F (Q.coeff (∑ j ∈ S, Finsupp.single j 1)) *
        ((∏ j ∈ S, aeval x (B j)) * (∏ j ∈ S, aeval x (A j) / aeval x (B j))) *
        (∏ j ∈ Sᶜ, aeval x (B j)) := by rw [hS]
    _ = (∏ j ∈ S, aeval x (B j)) * (∏ j ∈ Sᶜ, aeval x (B j)) *
        (algebraMap K F (Q.coeff (∑ j ∈ S, Finsupp.single j 1)) *
          ∏ j ∈ S, aeval x (A j) / aeval x (B j)) := by ring

/-- Slotwise Möbius pullback of `Q : MvPolynomial (Fin 4) K` by 4 matrices `h : Fin 4 → GL₂(K)`. -/
def mobPull4 (Q : MvPolynomial (Fin 4) K) (h : Fin 4 → K × K × K × K) : MvPolynomial (Fin 4) K :=
  ∑ S : Finset (Fin 4),
    C (Q.coeff (∑ j ∈ S, Finsupp.single j 1)) *
      (∏ j ∈ S, (C (h j).1 * X j + C (h j).2.1)) *
      (∏ j ∈ Sᶜ, (C (h j).2.2.1 * X j + C (h j).2.2.2))

theorem mobPull4_deg_le_one (Q : MvPolynomial (Fin 4) K) (h : Fin 4 → K × K × K × K)
    (v : Fin 4) : (mobPull4 Q h).degreeOf v ≤ 1 := by
  classical
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun S _ ↦ ?_)
  have hlin : ∀ (a b : K) (j : Fin 4),
      (C a * X j + C b : MvPolynomial (Fin 4) K).degreeOf v ≤ if v = j then 1 else 0 := fun a b j ↦ by
    refine (degreeOf_add_le v _ _).trans (max_le ((degreeOf_C_mul_le (X j) v a).trans ?_)
      (by rw [degreeOf_C]; exact Nat.zero_le _))
    rw [degreeOf_X]
  have hprod : ∀ (T : Finset (Fin 4)) (f : Fin 4 → K × K),
      (∏ j ∈ T, (C (f j).1 * X j + C (f j).2 : MvPolynomial (Fin 4) K)).degreeOf v ≤
        if v ∈ T then 1 else 0 := fun T f ↦ by
    refine (degreeOf_prod_le v T _).trans ?_
    refine (Finset.sum_le_sum fun j _ ↦ hlin (f j).1 (f j).2 j).trans ?_
    by_cases hv : v ∈ T
    · rw [Finset.sum_eq_single v]
      · simp [hv]
      · intro j _ hjv; simp [Ne.symm hjv]
      · intro h'; exact absurd hv h'
    · rw [Finset.sum_eq_zero fun j hj ↦ by simp [show v ≠ j from fun h' ↦ hv (h' ▸ hj)]]
      simp [hv]
  refine (degreeOf_mul_le v _ _).trans ?_
  have h1 : (C (Q.coeff (∑ j ∈ S, Finsupp.single j 1)) *
      ∏ j ∈ S, (C (h j).1 * X j + C (h j).2.1)).degreeOf v ≤ if v ∈ S then 1 else 0 :=
    (degreeOf_C_mul_le _ v _).trans (hprod S (fun j ↦ ((h j).1, (h j).2.1)))
  have h2 := hprod Sᶜ (fun j ↦ ((h j).2.2.1, (h j).2.2.2))
  by_cases hv : v ∈ S <;> simp [hv] at h1 h2 ⊢ <;> omega

/-- Replacing each pair `(A_j, B_j)` by a linear combination `(h_j.1 A_j + h_j.2.1 B_j, h_j.2.2.1 A_j + h_j.2.2.2 B_j)`
corresponds to `mobPull4 Q h`! -/
theorem eval4Hom_mobPull4 {Q : MvPolynomial (Fin 4) K}
    (_hQ : ∀ j : Fin 4, Q.degreeOf j ≤ 1)
    (A B : Fin 4 → MvPolynomial (Fin 8) K) (h : Fin 4 → K × K × K × K) :
    eval4Hom (mobPull4 Q h) A B =
      eval4Hom Q
        (fun j ↦ C (h j).1 * A j + C (h j).2.1 * B j)
        (fun j ↦ C (h j).2.2.1 * A j + C (h j).2.2.2 * B j) := by
  have heval_sum : ∀ (s : Finset (Finset (Fin 4))) (f : Finset (Fin 4) → MvPolynomial (Fin 4) K),
      eval4Hom (∑ S ∈ s, f S) A B = ∑ S ∈ s, eval4Hom (f S) A B := by
    intro s f
    simp only [eval4Hom, MvPolynomial.coeff_sum, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hprodX : ∀ U : Finset (Fin 4),
      ∏ j ∈ U, (X j : MvPolynomial (Fin 4) K) = monomial (∑ j ∈ U, Finsupp.single j 1) 1 := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp [monomial_zero']
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X, MvPolynomial.monomial_mul_monomial, one_mul]
  have heval_prod : ∀ (α β : Fin 4 → K),
      eval4Hom (∏ j : Fin 4, (C (α j) * X j + C (β j) : MvPolynomial (Fin 4) K)) A B =
        ∏ j : Fin 4, (C (α j) * A j + C (β j) * B j) := by
    intro α β
    have hexp : (∏ j : Fin 4, (C (α j) * X j + C (β j) : MvPolynomial (Fin 4) K)) =
        ∑ T : Finset (Fin 4), C ((∏ j ∈ T, α j) * (∏ j ∈ Tᶜ, β j)) *
          monomial (∑ j ∈ T, Finsupp.single j 1) 1 := by
      rw [Fintype.prod_add]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      have h1 : ∏ j ∈ T, (C (α j) * X j : MvPolynomial (Fin 4) K) =
          C (∏ j ∈ T, α j) * monomial (∑ j ∈ T, Finsupp.single j 1) 1 := by
        rw [Finset.prod_mul_distrib, map_prod, hprodX T]
      have h2 : ∏ j ∈ Tᶜ, (C (β j) : MvPolynomial (Fin 4) K) = C (∏ j ∈ Tᶜ, β j) :=
        (map_prod C β Tᶜ).symm
      rw [h1, h2, map_mul]; ring
    have hcoeff : ∀ S : Finset (Fin 4),
        (∏ j : Fin 4, (C (α j) * X j + C (β j) : MvPolynomial (Fin 4) K)).coeff
          (∑ j ∈ S, Finsupp.single j 1) = (∏ j ∈ S, α j) * (∏ j ∈ Sᶜ, β j) := by
      intro S
      rw [hexp, MvPolynomial.coeff_sum, Finset.sum_eq_single S]
      · simp only [coeff_C_mul, coeff_monomial, ↓reduceIte, mul_one]
      · intro T _ hTS
        simp only [coeff_C_mul, coeff_monomial]
        have hne : ∑ j ∈ T, Finsupp.single j 1 ≠ ∑ j ∈ S, Finsupp.single j 1 := by
          intro heq; apply hTS; ext j
          have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f j) heq
          simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole,
            Finset.filter_eq'] at this
          by_cases hT : j ∈ T <;> by_cases hS : j ∈ S <;> simp [hT, hS] at this ⊢
        simp [hne]
      · intro h; exact absurd (mem_univ S) h
    rw [eval4Hom]
    conv_rhs => rw [Fintype.prod_add]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [hcoeff S, map_mul, map_prod, map_prod, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  rw [mobPull4, heval_sum, eval4Hom]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [mul_assoc, ← eval4Hom_C_mul]
  let α : Fin 4 → K := fun j ↦ if j ∈ S then (h j).1 else (h j).2.2.1
  let β : Fin 4 → K := fun j ↦ if j ∈ S then (h j).2.1 else (h j).2.2.2
  have hL : (∏ j ∈ S, (C (h j).1 * X j + C (h j).2.1)) *
      (∏ j ∈ Sᶜ, (C (h j).2.2.1 * X j + C (h j).2.2.2)) =
      ∏ j : Fin 4, (C (α j) * X j + C (β j)) := by
    rw [← Finset.prod_mul_prod_compl S (fun j : Fin 4 ↦ C (α j) * X j + C (β j))]
    congr 1
    · exact Finset.prod_congr rfl fun j hj ↦ by simp [α, β, hj]
    · exact Finset.prod_congr rfl fun j hj ↦ by simp [α, β, Finset.mem_compl.mp hj]
  have hR : (∏ j ∈ S, (C (h j).1 * A j + C (h j).2.1 * B j)) *
      (∏ j ∈ Sᶜ, (C (h j).2.2.1 * A j + C (h j).2.2.2 * B j)) =
      ∏ j : Fin 4, (C (α j) * A j + C (β j) * B j) := by
    rw [← Finset.prod_mul_prod_compl S (fun j : Fin 4 ↦ C (α j) * A j + C (β j) * B j)]
    congr 1
    · exact Finset.prod_congr rfl fun j hj ↦ by simp [α, β, hj]
    · exact Finset.prod_congr rfl fun j hj ↦ by simp [α, β, Finset.mem_compl.mp hj]
  rw [hL, heval_prod α β, ← hR, mul_assoc]

/-! ## Direction-2 edge pairing `Edge2PairRankLE2` -/

/-- The four disjoint direction-2 edges of the 3-cube:
`0 ↦ {0, 2}`, `1 ↦ {1, 4}`, `2 ↦ {3, 6}`, `3 ↦ {5, 7}`. -/
def edge2Slots : Fin 4 → Finset (Fin 8) :=
  ![{0, 2}, {1, 4}, {3, 6}, {5, 7}]

/-- The two ordered endpoints `(first, second)` of each direction-2 edge. -/
def edge2Pair : Fin 4 → Fin 8 × Fin 8 :=
  ![(0, 2), (1, 4), (3, 6), (5, 7)]

theorem edge2Slots_pairwise_disjoint : ∀ i j : Fin 4, i ≠ j →
    Disjoint (edge2Slots i) (edge2Slots j) := by decide

theorem edge2Slots_biUnion_univ : (Finset.univ : Finset (Fin 4)).biUnion edge2Slots = Finset.univ := by
  decide

/-- **Direction-2 edge-pair rank at most two**: `P` factors through 4 multiaffine pencils on the
4 direction-2 edges `{0, 2}, {1, 4}, {3, 6}, {5, 7}` via a 4-variable multiaffine rule `Q`.
Covers every Edge Quadric, every Affine rule, and every Complementary Binomial; invariant under
all slotwise Möbius pullbacks `cubePull P μ`. -/
def Edge2PairRankLE2 (P : MvPolynomial (Fin 8) K) : Prop :=
  ∃ (Q : MvPolynomial (Fin 4) K) (A B : Fin 4 → MvPolynomial (Fin 8) K),
    (∀ j : Fin 4, Q.degreeOf j ≤ 1) ∧
    (∀ k : Fin 4, PolyMA (A k) ∧ PolyMA (B k)) ∧
    (∀ k : Fin 4, (A k).vars ⊆ edge2Slots k ∧ (B k).vars ⊆ edge2Slots k) ∧
    P = eval4Hom Q A B

/-- Scalar invariance of `Edge2PairRankLE2`. -/
theorem edge2PairRankLE2_C_mul {P : MvPolynomial (Fin 8) K} (h : Edge2PairRankLE2 P) (κ : K) :
    Edge2PairRankLE2 (C κ * P) := by
  obtain ⟨Q, A, B, hQ, hAB, hvars, rfl⟩ := h
  refine ⟨C κ * Q, A, B, fun j ↦ (degreeOf_C_mul_le Q j κ).trans (hQ j), hAB, hvars,
    eval4Hom_C_mul κ Q A B⟩

/-- Helper: `facePull (U ∪ V) μ (F * H) = facePull U μ F * facePull V μ H` for disjoint `U, V`. -/
theorem facePull_mul_of_disjoint {U V : Finset (Fin 8)} {F H : MvPolynomial (Fin 8) K}
    (hF : PolyMA F) (hH : PolyMA H) (hFv : F.vars ⊆ U) (hHv : H.vars ⊆ V)
    (hdisj : Disjoint U V) (μ : Fin 8 → K × K × K × K) :
    facePull (U ∪ V) μ (F * H) = facePull U μ F * facePull V μ H := by
  have _ := hF
  have _ := hH
  simp only [facePull]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  refine (Finset.sum_bij (fun (p : Finset (Fin 8) × Finset (Fin 8)) _ ↦ p.1 ∪ p.2)
    ?_ ?_ ?_ ?_).symm
  · intro ⟨S1, S2⟩ hp
    simp only [mem_product, mem_powerset] at hp ⊢
    exact union_subset_union hp.1 hp.2
  · intro ⟨S1, S2⟩ hp ⟨T1, T2⟩ hq heq
    simp only [mem_product, mem_powerset] at hp hq
    refine Prod.ext ?_ ?_ <;> (dsimp only; ext v)
    · constructor <;> intro hv
      · have : v ∈ T1 ∪ T2 := heq ▸ mem_union_left S2 hv
        exact (mem_union.mp this).resolve_right fun h2 ↦
          Finset.disjoint_left.mp hdisj (hp.1 hv) (hq.2 h2)
      · have : v ∈ S1 ∪ S2 := heq.symm ▸ mem_union_left T2 hv
        exact (mem_union.mp this).resolve_right fun h2 ↦
          Finset.disjoint_left.mp hdisj (hq.1 hv) (hp.2 h2)
    · constructor <;> intro hv
      · have : v ∈ T1 ∪ T2 := heq ▸ mem_union_right S1 hv
        exact (mem_union.mp this).resolve_left fun h1 ↦
          Finset.disjoint_left.mp hdisj (hq.1 h1) (hp.2 hv)
      · have : v ∈ S1 ∪ S2 := heq.symm ▸ mem_union_right T1 hv
        exact (mem_union.mp this).resolve_left fun h1 ↦
          Finset.disjoint_left.mp hdisj (hp.1 h1) (hq.2 hv)
  · intro S hS
    rw [mem_powerset] at hS
    refine ⟨(S ∩ U, S ∩ V), mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩, ?_⟩
    ext v; simp only [mem_union, mem_inter]
    constructor
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
    · intro hv
      rcases mem_union.mp (hS hv) with hU | hV
      · exact Or.inl ⟨hv, hU⟩
      · exact Or.inr ⟨hv, hV⟩
  · intro ⟨S1, S2⟩ hp
    simp only [mem_product, mem_powerset] at hp
    have hSdisj : Disjoint S1 S2 := Disjoint.mono hp.1 hp.2 hdisj
    have hsq : Multiaffine.squarefreeExponent (S1 ∪ S2) =
        Multiaffine.squarefreeExponent S1 + Multiaffine.squarefreeExponent S2 := by
      ext v; simp only [Multiaffine.squarefreeExponent, Finsupp.add_apply, Finsupp.indicator_apply]
      by_cases h1 : v ∈ S1 <;> by_cases h2 : v ∈ S2
      · exact (Finset.disjoint_left.mp hSdisj h1 h2).elim
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    have hcoeff : (F * H).coeff (Multiaffine.squarefreeExponent (S1 ∪ S2)) =
        F.coeff (Multiaffine.squarefreeExponent S1) *
        H.coeff (Multiaffine.squarefreeExponent S2) := by
      rw [hsq, coeff_mul]
      generalize he1 : Multiaffine.squarefreeExponent S1 = e1
      generalize he2 : Multiaffine.squarefreeExponent S2 = e2
      rw [Finset.sum_eq_single (e1, e2)]
      · intro ⟨m1, m2⟩ hm hne
        rw [Finset.mem_antidiagonal] at hm
        by_contra hnz
        have hm1 : m1 ∈ F.support := mem_support_iff.mpr (left_ne_zero_of_mul hnz)
        have hm2 : m2 ∈ H.support := mem_support_iff.mpr (right_ne_zero_of_mul hnz)
        apply hne; refine Prod.ext ?_ ?_ <;> (dsimp only; ext v)
        · have hsum := congrArg (fun f : Fin 8 →₀ ℕ ↦ f v) hm
          simp only [Finsupp.add_apply] at hsum
          by_cases hvU : v ∈ U
          · have hvV : v ∉ V := Finset.disjoint_left.mp hdisj hvU
            have hm2v : m2 v = 0 := by
              by_contra h0
              exact hvV (hHv ((mem_vars_iff_mem_support v).mpr ⟨m2, hm2, Finsupp.mem_support_iff.mpr h0⟩))
            have hS2v : e2 v = 0 := by
              rw [← he2]; simp [Multiaffine.squarefreeExponent, show v ∉ S2 from fun h ↦ hvV (hp.2 h)]
            omega
          · have hm1v : m1 v = 0 := by
              by_contra h0
              exact hvU (hFv ((mem_vars_iff_mem_support v).mpr ⟨m1, hm1, Finsupp.mem_support_iff.mpr h0⟩))
            have hS1v : e1 v = 0 := by
              rw [← he1]; simp [Multiaffine.squarefreeExponent, show v ∉ S1 from fun h ↦ hvU (hp.1 h)]
            omega
        · have hsum := congrArg (fun f : Fin 8 →₀ ℕ ↦ f v) hm
          simp only [Finsupp.add_apply] at hsum
          by_cases hvV : v ∈ V
          · have hvU : v ∉ U := Finset.disjoint_right.mp hdisj hvV
            have hm1v : m1 v = 0 := by
              by_contra h0
              exact hvU (hFv ((mem_vars_iff_mem_support v).mpr ⟨m1, hm1, Finsupp.mem_support_iff.mpr h0⟩))
            have hS1v : e1 v = 0 := by
              rw [← he1]; simp [Multiaffine.squarefreeExponent, show v ∉ S1 from fun h ↦ hvU (hp.1 h)]
            omega
          · have hm2v : m2 v = 0 := by
              by_contra h0
              exact hvV (hHv ((mem_vars_iff_mem_support v).mpr ⟨m2, hm2, Finsupp.mem_support_iff.mpr h0⟩))
            have hS2v : e2 v = 0 := by
              rw [← he2]; simp [Multiaffine.squarefreeExponent, show v ∉ S2 from fun h ↦ hvV (hp.2 h)]
            omega
      · intro h; rw [Finset.mem_antidiagonal] at h; exact (h rfl).elim
    have hdiff : (U ∪ V) \ (S1 ∪ S2) = (U \ S1) ∪ (V \ S2) := by
      ext v; simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hU | hV, hnot⟩
        · exact Or.inl ⟨hU, fun h ↦ hnot (Or.inl h)⟩
        · exact Or.inr ⟨hV, fun h ↦ hnot (Or.inr h)⟩
      · rintro (⟨hU, h1⟩ | ⟨hV, h2⟩)
        · exact ⟨Or.inl hU, fun h ↦ h.elim h1 (fun h' ↦ Finset.disjoint_left.mp hdisj hU (hp.2 h'))⟩
        · exact ⟨Or.inr hV, fun h ↦ h.elim (fun h' ↦ Finset.disjoint_left.mp hdisj (hp.1 h') hV) h2⟩
    have hddisj : Disjoint (U \ S1) (V \ S2) :=
      Disjoint.mono sdiff_subset sdiff_subset hdisj
    rw [hcoeff, map_mul, Finset.prod_union hSdisj, hdiff, Finset.prod_union hddisj]
    ring

/-- **Invariance under every slotwise Möbius pullback `cubePull P μ`** (no invertibility needed!). -/
theorem edge2PairRankLE2_cubePull {P : MvPolynomial (Fin 8) K} (h : Edge2PairRankLE2 P)
    (μ : Fin 8 → K × K × K × K) : Edge2PairRankLE2 (cubePull P μ) := by
  classical
  obtain ⟨Q, A, B, hQ, hAB, hvars, rfl⟩ := h
  refine ⟨Q, fun k ↦ facePull (edge2Slots k) μ (A k), fun k ↦ facePull (edge2Slots k) μ (B k),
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
  have hG_vars : ∀ k, (G k).vars ⊆ edge2Slots k := fun k ↦ by
    simp only [G]; split_ifs
    · exact (hvars k).1
    · exact (hvars k).2
  have hprod_eq : (∏ j ∈ S, A j) * (∏ j ∈ Sᶜ, B j) = ∏ k : Fin 4, G k := by
    rw [← Finset.prod_mul_prod_compl S G]
    congr 1
    · exact Finset.prod_congr rfl fun j hj ↦ by simp [G, hj]
    · exact Finset.prod_congr rfl fun j hj ↦ by simp [G, Finset.mem_compl.mp hj]
  have hprod_fp : (∏ j ∈ S, facePull (edge2Slots j) μ (A j)) *
      (∏ j ∈ Sᶜ, facePull (edge2Slots j) μ (B j)) =
      ∏ k : Fin 4, facePull (edge2Slots k) μ (G k) := by
    rw [← Finset.prod_mul_prod_compl S (fun k ↦ facePull (edge2Slots k) μ (G k))]
    congr 1
    · exact Finset.prod_congr rfl fun j hj ↦ by simp [G, hj]
    · exact Finset.prod_congr rfl fun j hj ↦ by simp [G, Finset.mem_compl.mp hj]
  rw [hprod_eq, hprod_fp, Fin.prod_univ_four, Fin.prod_univ_four]
  have h01 : PolyMA (G 0 * G 1) :=
    polyMA_mul_of_disjoint (hG_MA 0) (hG_MA 1) (hG_vars 0) (hG_vars 1) (by decide)
  have h01_v : (G 0 * G 1).vars ⊆ edge2Slots 0 ∪ edge2Slots 1 :=
    (vars_mul _ _).trans (union_subset_union (hG_vars 0) (hG_vars 1))
  have h23 : PolyMA (G 2 * G 3) :=
    polyMA_mul_of_disjoint (hG_MA 2) (hG_MA 3) (hG_vars 2) (hG_vars 3) (by decide)
  have h23_v : (G 2 * G 3).vars ⊆ edge2Slots 2 ∪ edge2Slots 3 :=
    (vars_mul _ _).trans (union_subset_union (hG_vars 2) (hG_vars 3))
  have hU : (edge2Slots 0 ∪ edge2Slots 1) ∪ (edge2Slots 2 ∪ edge2Slots 3) = Finset.univ := by decide
  have htop : cubePull ((G 0 * G 1) * (G 2 * G 3)) μ =
      facePull (edge2Slots 0 ∪ edge2Slots 1) μ (G 0 * G 1) *
      facePull (edge2Slots 2 ∪ edge2Slots 3) μ (G 2 * G 3) := by
    rw [cubePull_mul_of_disjoint h01 h23 h01_v h23_v (by decide), hU, compl_univ, prod_empty, mul_one]
  have hassoc : G 0 * G 1 * G 2 * G 3 = (G 0 * G 1) * (G 2 * G 3) := by ring
  rw [hassoc, htop,
    facePull_mul_of_disjoint (hG_MA 0) (hG_MA 1) (hG_vars 0) (hG_vars 1) (by decide),
    facePull_mul_of_disjoint (hG_MA 2) (hG_MA 3) (hG_vars 2) (hG_vars 3) (by decide)]
  ring

/-- Invariance of `Edge2PairRankLE2` under `Symmetry.gen 2` (swaps edges 1 and 2). -/
theorem edge2PairRankLE2_rename_gen_two {P : MvPolynomial (Fin 8) K} (h : Edge2PairRankLE2 P) :
    Edge2PairRankLE2 (rename (Symmetry.gen 2) P) := by
  classical
  obtain ⟨Q, A, B, hQ, hAB, hvars, rfl⟩ := h
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  refine ⟨rename σ Q, fun k ↦ rename (Symmetry.gen 2) (A (σ k)),
    fun k ↦ rename (Symmetry.gen 2) (B (σ k)), ?_, ?_, ?_, ?_⟩
  · intro j
    have := degreeOf_rename_of_injective (p := Q) σ.injective (σ j)
    rw [Equiv.swap_apply_self] at this
    -- Wait: `σ (σ j) = j`!
    have hss : σ (σ j) = j := Equiv.swap_apply_self _ _ _
    have hdeg := degreeOf_rename_of_injective (p := Q) σ.injective (σ j)
    rw [hss] at hdeg
    rw [hdeg]; exact hQ (σ j)
  · intro k
    exact ⟨polyMA_rename_gen_two (hAB (σ k)).1, polyMA_rename_gen_two (hAB (σ k)).2⟩
  · intro k
    have hmap : ∀ v ∈ edge2Slots (σ k), Symmetry.gen 2 v ∈ edge2Slots k := by
      fin_cases k <;> decide
    exact ⟨(vars_rename _ _).trans (fun w hw ↦ by
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hw; exact hmap v ((hvars (σ k)).1 hv)),
      (vars_rename _ _).trans (fun w hw ↦ by
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hw; exact hmap v ((hvars (σ k)).2 hv))⟩
  · simp only [eval4Hom, map_sum, map_mul, map_prod, rename_C]
    refine Finset.sum_bij (fun S _ ↦ S.image σ) (fun _ _ ↦ mem_univ _)
      (fun S _ T _ hST ↦ Finset.image_injective σ.injective hST)
      (fun T _ ↦ ⟨T.image σ, mem_univ _, by
        ext j; simp only [mem_image]
        exact ⟨fun ⟨a, ⟨b, hb, hab⟩, hba⟩ ↦ by
            have hss : σ (σ b) = b := Equiv.swap_apply_self 1 2 b
            rw [← hba, ← hab, hss]; exact hb,
          fun hj ↦ ⟨σ j, ⟨j, hj, rfl⟩, Equiv.swap_apply_self 1 2 j⟩⟩⟩) ?_
    intro S _
    have hcoeff : (rename σ Q).coeff (∑ j ∈ S.image σ, Finsupp.single j 1) =
        Q.coeff (∑ j ∈ S, Finsupp.single j 1) := by
      have hmap : ∀ T : Finset (Fin 4), Finsupp.mapDomain σ (∑ j ∈ T, Finsupp.single j 1) =
          ∑ j ∈ T.image σ, Finsupp.single j 1 := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | insert a T ha ih =>
          rw [Finset.sum_insert ha, Finset.image_insert,
            Finset.sum_insert (fun h ↦ ha (by
              obtain ⟨b, hb, hba⟩ := mem_image.mp h; exact σ.injective hba ▸ hb)),
            Finsupp.mapDomain_add, Finsupp.mapDomain_single, ih]
      rw [← hmap S, MvPolynomial.coeff_rename_mapDomain _ σ.injective]
    rw [hcoeff]
    congr 1
    · congr 1
      rw [Finset.prod_image (fun a _ b _ h ↦ σ.injective h)]
      refine Finset.prod_congr rfl fun j _ ↦ by rw [Equiv.swap_apply_self]
    · have hcompl : (S.image σ)ᶜ = Sᶜ.image σ := by
        ext j; simp only [mem_compl, mem_image]
        constructor
        · intro hj
          refine ⟨σ j, fun hS ↦ hj ⟨σ j, hS, Equiv.swap_apply_self _ _ _⟩,
            Equiv.swap_apply_self _ _ _⟩
        · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
          exact ha (σ.injective hba ▸ hb)
      rw [hcompl, Finset.prod_image (fun a _ b _ h ↦ σ.injective h)]
      refine Finset.prod_congr rfl fun j _ ↦ by rw [Equiv.swap_apply_self]

/-- Invariance of `Edge2PairRankLE2` under corner reversal `revPoly` (reverses the 4 edges
`0 ↔ 3`, `1 ↔ 2`). -/
theorem edge2PairRankLE2_revPoly {P : MvPolynomial (Fin 8) K} (h : Edge2PairRankLE2 P) :
    Edge2PairRankLE2 (revPoly P) := by
  classical
  obtain ⟨Q, A, B, hQ, hAB, hvars, rfl⟩ := h
  let σ : Equiv.Perm (Fin 4) := Fin.revPerm
  refine ⟨rename σ Q, fun k ↦ revPoly (A (σ k)), fun k ↦ revPoly (B (σ k)), ?_, ?_, ?_, ?_⟩
  · intro j
    have hss : σ (σ j) = j := Fin.rev_rev j
    have hdeg := degreeOf_rename_of_injective (p := Q) σ.injective (σ j)
    rw [hss] at hdeg
    rw [hdeg]; exact hQ (σ j)
  · intro k
    exact ⟨polyMA_revPoly (hAB (σ k)).1, polyMA_revPoly (hAB (σ k)).2⟩
  · intro k
    have hmap : ∀ v ∈ edge2Slots (σ k), Fin.rev v ∈ edge2Slots k := by
      fin_cases k <;> decide
    exact ⟨(vars_rename _ _).trans (fun w hw ↦ by
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hw; exact hmap v ((hvars (σ k)).1 hv)),
      (vars_rename _ _).trans (fun w hw ↦ by
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hw; exact hmap v ((hvars (σ k)).2 hv))⟩
  · simp only [revPoly, eval4Hom, map_sum, map_mul, map_prod, rename_C]
    refine Finset.sum_bij (fun S _ ↦ S.image σ) (fun _ _ ↦ mem_univ _)
      (fun S _ T _ hST ↦ Finset.image_injective σ.injective hST)
      (fun T _ ↦ ⟨T.image σ, mem_univ _, by
        ext j; simp only [mem_image]
        exact ⟨fun ⟨a, ⟨b, hb, hab⟩, hba⟩ ↦ by
            have hss : σ (σ b) = b := Fin.rev_rev b
            rw [← hba, ← hab, hss]; exact hb,
          fun hj ↦ ⟨σ j, ⟨j, hj, rfl⟩, Fin.rev_rev j⟩⟩⟩) ?_
    intro S _
    have hcoeff : (rename σ Q).coeff (∑ j ∈ S.image σ, Finsupp.single j 1) =
        Q.coeff (∑ j ∈ S, Finsupp.single j 1) := by
      have hmap : ∀ T : Finset (Fin 4), Finsupp.mapDomain σ (∑ j ∈ T, Finsupp.single j 1) =
          ∑ j ∈ T.image σ, Finsupp.single j 1 := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | insert a T ha ih =>
          rw [Finset.sum_insert ha, Finset.image_insert,
            Finset.sum_insert (fun h ↦ ha (by
              obtain ⟨b, hb, hba⟩ := mem_image.mp h; exact σ.injective hba ▸ hb)),
            Finsupp.mapDomain_add, Finsupp.mapDomain_single, ih]
      rw [← hmap S, MvPolynomial.coeff_rename_mapDomain _ σ.injective]
    rw [hcoeff]
    congr 1
    · congr 1
      rw [Finset.prod_image (fun a _ b _ h ↦ σ.injective h)]
      refine Finset.prod_congr rfl fun j _ ↦ by rw [show σ (σ j) = j from Fin.rev_rev j]
    · have hcompl : (S.image σ)ᶜ = Sᶜ.image σ := by
        ext j; simp only [mem_compl, mem_image]
        constructor
        · intro hj
          refine ⟨σ j, fun hS ↦ hj ⟨σ j, hS, Fin.rev_rev j⟩, Fin.rev_rev j⟩
        · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
          exact ha (σ.injective hba ▸ hb)
      rw [hcompl, Finset.prod_image (fun a _ b _ h ↦ σ.injective h)]
      refine Finset.prod_congr rfl fun j _ ↦ by rw [show σ (σ j) = j from Fin.rev_rev j]

/-! ## Converse coverage: EdgeQuad, Affine, and Complementary Binomials all satisfy `Edge2PairRankLE2` -/

private theorem vars_lin_pair (a b c : K) (i j : Fin 8) :
    (C a * X i + C b * X j + C c : MvPolynomial (Fin 8) K).vars ⊆ {i, j} := by
  classical
  refine (vars_add_subset _ _).trans (union_subset ?_ (by simp))
  refine (vars_add_subset _ _).trans (union_subset ?_ ?_)
  · exact (vars_mul _ _).trans (by simp [vars_X])
  · exact (vars_mul _ _).trans (by simp [vars_X])

private theorem polyMA_lin_pair (a b c : K) (i j : Fin 8) (hij : i ≠ j) :
    PolyMA (C a * X i + C b * X j + C c : MvPolynomial (Fin 8) K) := fun v ↦ by
  have _ := hij
  refine (degreeOf_add_le v _ _).trans (max_le ?_ (by rw [degreeOf_C]; exact Nat.zero_le _))
  refine (degreeOf_add_le v _ _).trans (max_le ?_ ?_)
  · exact (degreeOf_C_mul_le (X i) v a).trans (by rw [degreeOf_X]; split_ifs <;> omega)
  · exact (degreeOf_C_mul_le (X j) v b).trans (by rw [degreeOf_X]; split_ifs <;> omega)

/-- Every edge quadric `u0EdgeQuad a b c` satisfies `Edge2PairRankLE2`. -/
theorem edge2PairRankLE2_u0EdgeQuad (a b c : K) : Edge2PairRankLE2 (u0EdgeQuad a b c) := by
  classical
  let Q : MvPolynomial (Fin 4) K := X 0 * X 3 - X 1 * X 2
  let A : Fin 4 → MvPolynomial (Fin 8) K :=
    ![C a * X 0 + C b * X 2 + C c,
      C a * X 1 + C b * X 4 + C c,
      C a * X 3 + C b * X 6 + C c,
      C a * X 5 + C b * X 7 + C c]
  let B : Fin 4 → MvPolynomial (Fin 8) K := fun _ ↦ 1
  refine ⟨Q, A, B, ?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;>
      refine (degreeOf_sub_le _ _ _).trans (max_le ((degreeOf_mul_le _ _ _).trans (by simp [degreeOf_X]))
        ((degreeOf_mul_le _ _ _).trans (by simp [degreeOf_X])))
  · intro k; fin_cases k <;>
      exact ⟨polyMA_lin_pair a b c _ _ (by decide), fun _ ↦ by rw [degreeOf_one]; exact Nat.zero_le 1⟩
  · intro k; fin_cases k <;>
      exact ⟨vars_lin_pair a b c _ _, by simp [B]⟩
  · -- Direct expansion of the 16 terms of `eval4Hom Q A B`!
    have hcoeff : ∀ S : Finset (Fin 4),
        Q.coeff (∑ j ∈ S, Finsupp.single j 1) =
          if S = {0, 3} then 1 else if S = {1, 2} then -1 else 0 := by
      intro S
      have hQ0 : (X 0 * X 3 : MvPolynomial (Fin 4) K) =
          monomial (Finsupp.single 0 1 + Finsupp.single 3 1) (1 : K) := by
        simp [X]
      have hQ1 : (X 1 * X 2 : MvPolynomial (Fin 4) K) =
          monomial (Finsupp.single 1 1 + Finsupp.single 2 1) (1 : K) := by
        simp [X]
      simp only [Q, coeff_sub, hQ0, hQ1, coeff_monomial]
      have h03 : (Finsupp.single (0 : Fin 4) 1 + Finsupp.single 3 1 = ∑ j ∈ S, Finsupp.single j 1) ↔
          S = {0, 3} := by
        constructor
        · intro heq; ext j
          have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f j) heq
          fin_cases j <;> simp [Finsupp.finsetSum_apply, Finsupp.single_apply] at this ⊢ <;> omega
        · rintro rfl; simp []
      have h12 : (Finsupp.single (1 : Fin 4) 1 + Finsupp.single 2 1 = ∑ j ∈ S, Finsupp.single j 1) ↔
          S = {1, 2} := by
        constructor
        · intro heq; ext j
          have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f j) heq
          fin_cases j <;> simp [Finsupp.finsetSum_apply, Finsupp.single_apply] at this ⊢ <;> omega
        · rintro rfl; simp []
      by_cases h1 : S = {0, 3}
      · have h2 : S ≠ {1, 2} := by rw [h1]; decide
        rw [ite_eq_left (h03.mpr h1), ite_eq_right (mt h12.mp h2), ite_eq_left h1]; ring
      · by_cases h2 : S = {1, 2}
        · rw [ite_eq_right (mt h03.mp h1), ite_eq_left (h12.mpr h2), ite_eq_right h1, ite_eq_left h2]; ring
        · rw [ite_eq_right (mt h03.mp h1), ite_eq_right (mt h12.mp h2), ite_eq_right h1, ite_eq_right h2]; ring
    rw [eval4Hom]
    simp_rw [hcoeff]
    have hsplit : ∑ S : Finset (Fin 4),
        C (if S = {0, 3} then (1 : K) else if S = {1, 2} then -1 else 0) *
          (∏ j ∈ S, A j) * (∏ j ∈ Sᶜ, B j) =
        A 0 * A 3 - A 1 * A 2 := by
      have hne : ({0, 3} : Finset (Fin 4)) ≠ {1, 2} := by decide
      rw [Finset.sum_eq_add ({0, 3} : Finset (Fin 4)) ({1, 2} : Finset (Fin 4)) hne
        (fun S _ ⟨hS1, hS2⟩ ↦ by simp [hS1, hS2])
        (fun h ↦ absurd (mem_univ _) h)
        (fun h ↦ absurd (mem_univ _) h)]
      simp only [↓reduceIte, hne.symm, map_one, one_mul, map_neg, neg_mul, B,
        Finset.prod_const_one, mul_one,
        Finset.prod_pair (by decide : (0 : Fin 4) ≠ 3),
        Finset.prod_pair (by decide : (1 : Fin 4) ≠ 2)]
      ring
    rw [hsplit]
    simp only [u0EdgeQuad, A, Matrix.cons_val]
    ring

/-- Every affine rule `u0AffPoly s p q r c` satisfies `Edge2PairRankLE2`. -/
theorem edge2PairRankLE2_u0AffPoly (s p q r c : K) : Edge2PairRankLE2 (u0AffPoly s p q r c) := by
  classical
  let Q : MvPolynomial (Fin 4) K :=
    C s * X 0 + C (s * p) * X 1 + C (s * r) * X 2 + C (s * p * r) * X 3 + C c
  let A : Fin 4 → MvPolynomial (Fin 8) K :=
    ![C 1 * X 0 + C q * X 2 + C 0,
      C 1 * X 1 + C q * X 4 + C 0,
      C 1 * X 3 + C q * X 6 + C 0,
      C 1 * X 5 + C q * X 7 + C 0]
  let B : Fin 4 → MvPolynomial (Fin 8) K := fun _ ↦ 1
  refine ⟨Q, A, B, ?_, ?_, ?_, ?_⟩
  · intro j
    have hterm : ∀ (a : K) (i : Fin 4), (C a * X i : MvPolynomial (Fin 4) K).degreeOf j ≤ 1 :=
      fun a i ↦ (degreeOf_C_mul_le (X i) j a).trans (by by_cases h : j = i <;> simp [degreeOf_X, h])
    refine (degreeOf_add_le j _ _).trans (max_le ?_ (by simp))
    refine (degreeOf_add_le j _ _).trans (max_le ?_ (hterm _ 3))
    refine (degreeOf_add_le j _ _).trans (max_le ?_ (hterm _ 2))
    exact (degreeOf_add_le j _ _).trans (max_le (hterm _ 0) (hterm _ 1))
  · intro k; fin_cases k <;>
      exact ⟨polyMA_lin_pair 1 q 0 _ _ (by decide), fun _ ↦ by rw [degreeOf_one]; exact Nat.zero_le 1⟩
  · intro k; fin_cases k <;>
      exact ⟨vars_lin_pair 1 q 0 _ _, by simp [B]⟩
  · -- Verify via `eval4Hom` over `RatF (Fin 8) K` using `aeval_eval4Hom_field` (2 lines!)!
    apply toRat_injective
    have hB : ∀ j : Fin 4, aeval (fun k : Fin 8 ↦ toRat (X k : MvPolynomial (Fin 8) K)) (B j) ≠ 0 := fun _ ↦ by
      simp only [B, map_one]; exact one_ne_zero
    have hQ : ∀ j : Fin 4, Q.degreeOf j ≤ 1 := fun j ↦ by
      have hterm : ∀ (a : K) (i : Fin 4), (C a * X i : MvPolynomial (Fin 4) K).degreeOf j ≤ 1 :=
        fun a i ↦ (degreeOf_C_mul_le (X i) j a).trans (by by_cases h : j = i <;> simp [degreeOf_X, h])
      refine (degreeOf_add_le j _ _).trans (max_le ?_ (by simp))
      refine (degreeOf_add_le j _ _).trans (max_le ?_ (hterm _ 3))
      refine (degreeOf_add_le j _ _).trans (max_le ?_ (hterm _ 2))
      exact (degreeOf_add_le j _ _).trans (max_le (hterm _ 0) (hterm _ 1))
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
      aeval_C, aeval_X, u0AffPoly, toRat, Matrix.cons_val, map_zero, add_zero, hC]
    ring

/-- Every complementary binomial `compBinom S κ` satisfies `Edge2PairRankLE2`. -/
theorem edge2PairRankLE2_compBinom (S : Finset (Fin 8)) (κ : K) :
    Edge2PairRankLE2 (compBinom S κ) := by
  classical
  let Q : MvPolynomial (Fin 4) K := X 0 * X 1 * X 2 * X 3 - C κ
  let A : Fin 4 → MvPolynomial (Fin 8) K := fun k ↦
    ∏ v ∈ edge2Slots k ∩ S, X v
  let B : Fin 4 → MvPolynomial (Fin 8) K := fun k ↦
    ∏ v ∈ edge2Slots k \ S, X v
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
      Disjoint.mono inter_subset_left inter_subset_left (edge2Slots_pairwise_disjoint i j hij))]
    congr 1
    ext v; simp only [mem_biUnion, mem_univ, true_and, mem_inter]
    constructor
    · rintro ⟨k, -, hv⟩; exact hv
    · intro hv
      have := edge2Slots_biUnion_univ ▸ mem_univ v
      obtain ⟨k, -, hk⟩ := mem_biUnion.mp this
      exact ⟨k, hk, hv⟩
  have hB_prod : ∏ j : Fin 4, aeval (fun k : Fin 8 ↦ toRat (X k : MvPolynomial (Fin 8) K)) (B j) =
      ∏ v ∈ Sᶜ, toRat (X v : MvPolynomial (Fin 8) K) := by
    simp only [B, map_prod, aeval_X]
    rw [← Finset.prod_biUnion (fun i _ j _ hij ↦
      Disjoint.mono sdiff_subset sdiff_subset (edge2Slots_pairwise_disjoint i j hij))]
    congr 1
    ext v; simp only [mem_biUnion, mem_univ, true_and, mem_sdiff, mem_compl]
    constructor
    · rintro ⟨k, -, hv⟩; exact hv
    · intro hv
      have := edge2Slots_biUnion_univ ▸ mem_univ v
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

/-! ## 2-Variable Pencil Rigidity for Proportional Wronskians (`W₁ = c · W₂`) -/

/-- If a non-degenerate 2-variable multiaffine pencil `(A, B)` has `W₁(t) = c · W₂(t)` (`c ≠ 0`),
then one common Möbius map `β` transforms `(A, B)` into a `GL₂` basis of either:
* **Case P:** `(C c * X 0 + X 1, 1)` (parabolic, `c ≠ 0`), or
* **Case H (`ε = +1`):** `(X 0 * X 1, 1)` (hyperbolic, forcing `c = 1`), or
* **Case H (`ε = -1`):** `(X 0, X 1)` (hyperbolic, forcing `c = -1`). -/
theorem wronsk_proportional_normal [IsAlgClosed K] (h2 : (2 : K) ≠ 0)
    (a11 a10 a01 a00 b11 b10 b01 b00 c : K) (hc : c ≠ 0)
    (hWx : wronskX a11 a10 a01 a00 b11 b10 b01 b00 ≠ (0, 0, 0))
    (hWy : wronskY a11 a10 a01 a00 b11 b10 b01 b00 ≠ (0, 0, 0))
    (hprop : let wx := wronskX a11 a10 a01 a00 b11 b10 b01 b00
             let wy := wronskY a11 a10 a01 a00 b11 b10 b01 b00
             wx.1 = c * wy.1 ∧ wx.2.1 = c * wy.2.1 ∧ wx.2.2 = c * wy.2.2) :
    ∃ β h : K × K × K × K, gdet β ≠ 0 ∧ gdet h ≠ 0 ∧
      let A' := C h.1 * mobPull2 β a11 a10 a01 a00 + C h.2.1 * mobPull2 β b11 b10 b01 b00
      let B' := C h.2.2.1 * mobPull2 β a11 a10 a01 a00 + C h.2.2.2 * mobPull2 β b11 b10 b01 b00
      (A' = C c * X 0 + X 1 ∧ B' = 1) ∨
      (c = 1 ∧ A' = X 0 * X 1 ∧ B' = 1) ∨
      (c = -1 ∧ A' = X 0 ∧ B' = X 1) := by
  obtain ⟨β, h, hβ, hh, α, γ, δ, ε, hαε, hcase⟩ :=
    pair_pencil_dichotomy h2 a11 a10 a01 a00 b11 b10 b01 b00 hWx hWy
  set A' := C h.1 * mobPull2 β a11 a10 a01 a00 + C h.2.1 * mobPull2 β b11 b10 b01 b00
  set B' := C h.2.2.1 * mobPull2 β a11 a10 a01 a00 + C h.2.2.2 * mobPull2 β b11 b10 b01 b00
  -- Note: `W₁(A', B')` and `W₂(A', B')` STILL satisfy `W₁'(t) = c · W₂'(t)` because BOTH transform by
  -- `gdet h * gdet β * mobPull2_quad β W`!
  have hprop' :
      pderiv 0 A' * B' - A' * pderiv 0 B' =
        C c * rename (Equiv.swap 0 1) (pderiv 1 A' * B' - A' * pderiv 1 B') := by
    -- Prove by `MvPolynomial.funext` directly from `hprop` and `mobPull2`!
    refine MvPolynomial.funext fun z ↦ ?_
    -- Compute Wronskian of `A', B'` at `z` directly via `eval_mobPull2` and `hprop`:
    have hlin_W : ∀ (F G : MvPolynomial (Fin 2) K) (s : Fin 2),
        pderiv s (C h.1 * F + C h.2.1 * G) * (C h.2.2.1 * F + C h.2.2.2 * G) -
          (C h.1 * F + C h.2.1 * G) * pderiv s (C h.2.2.1 * F + C h.2.2.2 * G) =
          C (gdet h) * (pderiv s F * G - F * pderiv s G) := by
      intro F G s
      simp only [gdet, map_add, map_sub, map_mul, Derivation.leibniz, smul_eq_mul, pderiv_C,
        mul_zero]
      ring
    have hW_rel : ∀ u v : K,
        let p := β.1; let q := β.2.1; let r := β.2.2.1; let s := β.2.2.2
        let lx := p * u + q; let dx := r * u + s
        let ly := p * v + q; let dy := r * v + s
        let wx := wronskX a11 a10 a01 a00 b11 b10 b01 b00
        let wy := wronskY a11 a10 a01 a00 b11 b10 b01 b00
        eval ![u, v] (pderiv 0 A' * B' - A' * pderiv 0 B') =
          gdet h * gdet β * (wx.1 * ly ^ 2 + wx.2.1 * ly * dy + wx.2.2 * dy ^ 2) ∧
        eval ![u, v] (pderiv 1 A' * B' - A' * pderiv 1 B') =
          gdet h * gdet β * (wy.1 * lx ^ 2 + wy.2.1 * lx * dx + wy.2.2 * dx ^ 2) := by
      intro u v
      dsimp only [A', B']
      rw [hlin_W _ _ 0, hlin_W _ _ 1]
      simp only [mobPull2, gdet, wronskX, wronskY, map_sub, map_mul, map_add,
        Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X, Pi.single_apply,
        eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceEq, ↓reduceIte,
        mul_one, mul_zero, add_zero, zero_add]
      constructor <;> ring
    have hz : z = ![z 0, z 1] := by funext i; fin_cases i <;> rfl
    have h0 := (hW_rel (z 0) (z 1)).1
    have h1 := (hW_rel (z 1) (z 0)).2
    rw [hz]
    simp only [map_mul, eval_C, eval_rename]
    have hsw : ![z 0, z 1] ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = ![z 1, z 0] := by
      funext i; fin_cases i <;> rfl
    rw [hsw, h0, h1, hprop.1, hprop.2.1, hprop.2.2]
    ring
  rcases hcase with ⟨hA', hB'⟩ | ⟨hA', hB'⟩
  · -- Case H: `A' = X 1 * (C α * X 0 + C γ)`, `B' = C δ * X 0 + C ε`
    rw [hA', hB'] at hprop'
    -- Compute LHS = `C (α * ε - γ * δ) * X 1` and RHS = `C c * (C (α * δ) * X 1 ^ 2 + C (α * ε + γ * δ) * X 1 + C (γ * ε))`
    have hev0 := congrArg (MvPolynomial.eval (![0, 0] : Fin 2 → K)) hprop'
    have hev1 := congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → K)) hprop'
    have hev2 := congrArg (MvPolynomial.eval (![0, -1] : Fin 2 → K)) hprop'
    simp only [map_sub, map_mul, map_add, map_one, map_zero, Derivation.leibniz, smul_eq_mul,
      pderiv_C, pderiv_X, Pi.single_apply, eval_C, eval_X, eval_rename, Function.comp_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceEq, ↓reduceIte] at hev0 hev1 hev2
    have hge : γ * ε = 0 := by
      have : c * (γ * ε) = 0 := by linear_combination -hev0
      exact (mul_eq_zero.mp this).resolve_left hc
    have had : α * δ = 0 := by
      have : 2 * c * (α * δ) = 0 := by linear_combination -(hev1 + hev2) + 2 * hev0
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h2 hc)
    have hmid : α * ε - γ * δ = c * (α * ε + γ * δ) := by
      have : 2 * (α * ε - γ * δ) = 2 * c * (α * ε + γ * δ) := by linear_combination hev1 - hev2
      have : 2 * ((α * ε - γ * δ) - c * (α * ε + γ * δ)) = 0 := by linear_combination this
      linear_combination (mul_eq_zero.mp this).resolve_left h2
    rcases mul_eq_zero.mp hge with hγ0 | hε0
    · -- `γ = 0`, so `α * ε ≠ 0`, hence `δ = 0`!
      have hαε' : α * ε ≠ 0 := by simpa [hγ0] using hαε
      have hα : α ≠ 0 := left_ne_zero_of_mul hαε'
      have hε : ε ≠ 0 := right_ne_zero_of_mul hαε'
      have hδ0 : δ = 0 := (mul_eq_zero.mp had).resolve_left hα
      have hc1 : c = 1 := by
        have : (1 - c) * (α * ε) = 0 := by rw [hγ0, hδ0] at hmid; linear_combination hmid
        linear_combination -(mul_eq_zero.mp this).resolve_right hαε'
      refine ⟨β, (α⁻¹ * h.1, α⁻¹ * h.2.1, ε⁻¹ * h.2.2.1, ε⁻¹ * h.2.2.2), hβ, ?_,
        Or.inr (Or.inl ⟨hc1, ?_, ?_⟩)⟩
      · simp only [gdet]
        have : α⁻¹ * h.1 * (ε⁻¹ * h.2.2.2) - α⁻¹ * h.2.1 * (ε⁻¹ * h.2.2.1) =
            (α * ε)⁻¹ * gdet h := by simp only [gdet]; field_simp
        rw [this]; exact mul_ne_zero (inv_ne_zero hαε') hh
      · have : C (α⁻¹ * h.1) * mobPull2 β a11 a10 a01 a00 +
            C (α⁻¹ * h.2.1) * mobPull2 β b11 b10 b01 b00 = C α⁻¹ * A' := by
          simp only [A', map_mul]; ring
        rw [this, hA', hγ0, map_zero, add_zero]
        have h1 : (C α⁻¹ * (X 1 * (C α * X 0)) : MvPolynomial (Fin 2) K) = C (α⁻¹ * α) * (X 0 * X 1) := by
          simp only [map_mul]; ring
        rw [h1, inv_mul_cancel₀ hα, map_one, one_mul]
      · have : C (ε⁻¹ * h.2.2.1) * mobPull2 β a11 a10 a01 a00 +
            C (ε⁻¹ * h.2.2.2) * mobPull2 β b11 b10 b01 b00 = C ε⁻¹ * B' := by
          simp only [B', map_mul]; ring
        rw [this, hB', hδ0, map_zero, zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hε, map_one]
    · -- `ε = 0`, so `-γ * δ ≠ 0`, hence `α = 0`!
      have hγδ' : γ * δ ≠ 0 := neg_ne_zero.mp (by simpa [hε0] using hαε)
      have hγ : γ ≠ 0 := left_ne_zero_of_mul hγδ'
      have hδ : δ ≠ 0 := right_ne_zero_of_mul hγδ'
      have hα0 : α = 0 := (mul_eq_zero.mp had).resolve_right hδ
      have hcm1 : c = -1 := by
        have : (1 + c) * (γ * δ) = 0 := by rw [hε0, hα0] at hmid; linear_combination -hmid
        linear_combination (mul_eq_zero.mp this).resolve_right hγδ'
      -- Swap rows so `A'' = X 0` (`δ⁻¹ * B'`) and `B'' = X 1` (`γ⁻¹ * A'`)!
      refine ⟨β, (δ⁻¹ * h.2.2.1, δ⁻¹ * h.2.2.2, γ⁻¹ * h.1, γ⁻¹ * h.2.1), hβ, ?_,
        Or.inr (Or.inr ⟨hcm1, ?_, ?_⟩)⟩
      · simp only [gdet]
        have : δ⁻¹ * h.2.2.1 * (γ⁻¹ * h.2.1) - δ⁻¹ * h.2.2.2 * (γ⁻¹ * h.1) =
            -(γ * δ)⁻¹ * gdet h := by simp only [gdet]; field_simp; ring
        rw [this]; exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hγδ')) hh
      · have : C (δ⁻¹ * h.2.2.1) * mobPull2 β a11 a10 a01 a00 +
            C (δ⁻¹ * h.2.2.2) * mobPull2 β b11 b10 b01 b00 = C δ⁻¹ * B' := by
          simp only [B', map_mul]; ring
        rw [this, hB', hε0, map_zero, add_zero, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hδ,
          map_one, one_mul]
      · have : C (γ⁻¹ * h.1) * mobPull2 β a11 a10 a01 a00 +
            C (γ⁻¹ * h.2.1) * mobPull2 β b11 b10 b01 b00 = C γ⁻¹ * A' := by
          simp only [A', map_mul]; ring
        rw [this, hA', hα0, map_zero, zero_mul, zero_add]
        have h1 : (C γ⁻¹ * (X 1 * C γ) : MvPolynomial (Fin 2) K) = C (γ⁻¹ * γ) * X 1 := by simp only [map_mul]; ring
        rw [h1, inv_mul_cancel₀ hγ, map_one, one_mul]
  · -- Case P: `A' = X 1 * (C δ * X 0 + C ε) + (C α * X 0 + C γ)`, `B' = C δ * X 0 + C ε`
    rw [hA', hB'] at hprop'
    -- LHS = `C (α * ε - γ * δ)` (constant!), RHS = `C c * (C δ * X 1 + C ε)^2`!
    have hev0 := congrArg (MvPolynomial.eval (![0, 0] : Fin 2 → K)) hprop'
    have hev1 := congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → K)) hprop'
    have hev2 := congrArg (MvPolynomial.eval (![0, -1] : Fin 2 → K)) hprop'
    simp only [map_sub, map_mul, map_add, map_one, map_zero, Derivation.leibniz, smul_eq_mul,
      pderiv_C, pderiv_X, Pi.single_apply, eval_C, eval_X, eval_rename, Function.comp_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceEq, ↓reduceIte] at hev0 hev1 hev2
    have hδ0 : δ = 0 := by
      have : 2 * c * δ ^ 2 = 0 := by linear_combination -(hev1 + hev2) + 2 * hev0
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp this).resolve_left (mul_ne_zero h2 hc))
    have hε : ε ≠ 0 := fun h0 ↦ hαε (by simp [hδ0, h0])
    have hα_eq : α = c * ε := by
      have : α * ε = c * ε ^ 2 := by rw [hδ0] at hev0; linear_combination hev0
      have : (α - c * ε) * ε = 0 := by linear_combination this
      linear_combination (mul_eq_zero.mp this).resolve_right hε
    -- Subtract `(γ / ε) * B'` from `A'` and divide both by `ε`!
    refine ⟨β, (ε⁻¹ * h.1 - (γ / ε ^ 2) * h.2.2.1, ε⁻¹ * h.2.1 - (γ / ε ^ 2) * h.2.2.2,
      ε⁻¹ * h.2.2.1, ε⁻¹ * h.2.2.2), hβ, ?_, Or.inl ⟨?_, ?_⟩⟩
    · simp only [gdet]
      have : (ε⁻¹ * h.1 - γ / ε ^ 2 * h.2.2.1) * (ε⁻¹ * h.2.2.2) -
          (ε⁻¹ * h.2.1 - γ / ε ^ 2 * h.2.2.2) * (ε⁻¹ * h.2.2.1) = (ε ^ 2)⁻¹ * gdet h := by
        simp only [gdet]; field_simp; ring
      rw [this]; exact mul_ne_zero (inv_ne_zero (pow_ne_zero 2 hε)) hh
    · have : C (ε⁻¹ * h.1 - γ / ε ^ 2 * h.2.2.1) * mobPull2 β a11 a10 a01 a00 +
          C (ε⁻¹ * h.2.1 - γ / ε ^ 2 * h.2.2.2) * mobPull2 β b11 b10 b01 b00 =
          C ε⁻¹ * A' - C (γ / ε ^ 2) * B' := by
        simp only [A', B', map_sub, map_mul]; ring
      rw [this, hA', hB', hδ0, hα_eq]
      simp only [map_zero, zero_mul, zero_add, map_mul]
      have h1 : (C ε⁻¹ * (X 1 * C ε + (C c * C ε * X 0 + C γ)) - C (γ / ε ^ 2) * C ε : MvPolynomial (Fin 2) K) =
          C (ε⁻¹ * ε) * (C c * X 0 + X 1) + C (ε⁻¹ * γ - γ / ε ^ 2 * ε) := by
        simp only [map_sub, map_mul]; ring
      rw [h1, inv_mul_cancel₀ hε, show ε⁻¹ * γ - γ / ε ^ 2 * ε = 0 by field_simp; ring,
        map_one, one_mul, map_zero, add_zero]
    · have : C (ε⁻¹ * h.2.2.1) * mobPull2 β a11 a10 a01 a00 +
          C (ε⁻¹ * h.2.2.2) * mobPull2 β b11 b10 b01 b00 = C ε⁻¹ * B' := by
        simp only [B', map_mul]; ring
      rw [this, hB', hδ0, map_zero, zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hε, map_one]

/-- **Companion rigidity (Parabolic)**: any non-degenerate 2-variable multiaffine pair `(A, B)`
with Wronskians `(0, 0, lam * c)` and `(0, 0, lam)` (`c, lam ≠ 0`) is an invertible `GL₂` linear
combination of `(C c * X 0 + X 1, 1)`. -/
theorem companion_pencil_parabolic (h2 : (2 : K) ≠ 0) {a11 a10 a01 a00 b11 b10 b01 b00 c lam : K}
    (hc : c ≠ 0) (hlam : lam ≠ 0)
    (hWx : wronskX a11 a10 a01 a00 b11 b10 b01 b00 = (0, 0, lam * c))
    (hWy : wronskY a11 a10 a01 a00 b11 b10 b01 b00 = (0, 0, lam)) :
    ∃ h : K × K × K × K, gdet h ≠ 0 ∧
      ma2 a11 a10 a01 a00 = C h.1 * (C c * X 0 + X 1) + C h.2.1 * 1 ∧
      ma2 b11 b10 b01 b00 = C h.2.2.1 * (C c * X 0 + X 1) + C h.2.2.2 * 1 := by
  have _ := hc
  simp only [wronskX, wronskY, Prod.mk.injEq] at hWx hWy
  obtain ⟨hx2, hx1, hx0⟩ := hWx
  obtain ⟨hy2, hy1, hy0⟩ := hWy
  have hmid : a11 * b00 - a00 * b11 = 0 := by
    have : 2 * (a11 * b00 - a00 * b11) = 0 := by linear_combination hx1 + hy1
    exact (mul_eq_zero.mp this).resolve_left h2
  have h11 : a11 = 0 ∧ b11 = 0 := by
    have ha : a11 = 0 := by
      have : a11 * lam = 0 := by linear_combination -a11 * hy0 + a01 * hmid - a00 * hx2
      exact (mul_eq_zero.mp this).resolve_right hlam
    have hb : b11 = 0 := by
      have : b11 * lam = 0 := by linear_combination -b11 * hy0 + b01 * hmid - b00 * hx2
      exact (mul_eq_zero.mp this).resolve_right hlam
    exact ⟨ha, hb⟩
  have h10_01 : a10 * b01 - a01 * b10 = 0 := by
    have : 2 * (a10 * b01 - a01 * b10) = 0 := by linear_combination hx1 - hy1
    exact (mul_eq_zero.mp this).resolve_left h2
  have ha10 : a10 = c * a01 := by
    have hdiff : a10 * b00 - a00 * b10 - c * (a01 * b00 - a00 * b01) = 0 := by
      rw [hx0, hy0]; ring
    have : (a10 - c * a01) * lam = 0 := by
      rw [← hy0]; linear_combination a01 * hdiff - a00 * h10_01
    linear_combination (mul_eq_zero.mp this).resolve_right hlam
  have hb10 : b10 = c * b01 := by
    have hdiff : a10 * b00 - a00 * b10 - c * (a01 * b00 - a00 * b01) = 0 := by
      rw [hx0, hy0]; ring
    have : (b10 - c * b01) * lam = 0 := by
      rw [← hy0]; linear_combination b01 * hdiff - b00 * h10_01
    linear_combination (mul_eq_zero.mp this).resolve_right hlam
  refine ⟨(a01, a00, b01, b00), by simp [gdet, hy0, hlam], ?_, ?_⟩
  · simp only [ma2, h11.1, ha10, map_zero, zero_mul, zero_add, map_mul]; ring
  · simp only [ma2, h11.2, hb10, map_zero, zero_mul, zero_add, map_mul]; ring

/-- **Companion rigidity (Hyperbolic `ε = +1`)**: any non-degenerate 2-variable multiaffine pair
`(A, B)` with Wronskians `(0, lam, 0)` and `(0, lam, 0)` (`lam ≠ 0`) is an invertible `GL₂` linear
combination of `(X 0 * X 1, 1)`. -/
theorem companion_pencil_hyp_pos (h2 : (2 : K) ≠ 0) {a11 a10 a01 a00 b11 b10 b01 b00 lam : K}
    (hlam : lam ≠ 0)
    (hWx : wronskX a11 a10 a01 a00 b11 b10 b01 b00 = (0, lam, 0))
    (hWy : wronskY a11 a10 a01 a00 b11 b10 b01 b00 = (0, lam, 0)) :
    ∃ h : K × K × K × K, gdet h ≠ 0 ∧
      ma2 a11 a10 a01 a00 = C h.1 * (X 0 * X 1) + C h.2.1 * 1 ∧
      ma2 b11 b10 b01 b00 = C h.2.2.1 * (X 0 * X 1) + C h.2.2.2 * 1 := by
  simp only [wronskX, wronskY, Prod.mk.injEq] at hWx hWy
  obtain ⟨hx2, hx1, hx0⟩ := hWx
  obtain ⟨hy2, hy1, hy0⟩ := hWy
  have h1100 : a11 * b00 - a00 * b11 = lam := by
    have : 2 * (a11 * b00 - a00 * b11 - lam) = 0 := by linear_combination hx1 + hy1
    linear_combination (mul_eq_zero.mp this).resolve_left h2
  have ha10 : a10 = 0 := by
    have : a10 * lam = 0 := by rw [← h1100]; linear_combination a11 * hx0 + a00 * hy2
    exact (mul_eq_zero.mp this).resolve_right hlam
  have hb10 : b10 = 0 := by
    have : b10 * lam = 0 := by rw [← h1100]; linear_combination b11 * hx0 + b00 * hy2
    exact (mul_eq_zero.mp this).resolve_right hlam
  have ha01 : a01 = 0 := by
    have : a01 * lam = 0 := by rw [← h1100]; linear_combination a11 * hy0 + a00 * hx2
    exact (mul_eq_zero.mp this).resolve_right hlam
  have hb01 : b01 = 0 := by
    have : b01 * lam = 0 := by rw [← h1100]; linear_combination b11 * hy0 + b00 * hx2
    exact (mul_eq_zero.mp this).resolve_right hlam
  refine ⟨(a11, a00, b11, b00), by simp [gdet, h1100, hlam], ?_, ?_⟩
  · simp only [ma2, ha10, ha01, map_zero, zero_mul, add_zero]; ring
  · simp only [ma2, hb10, hb01, map_zero, zero_mul, add_zero]; ring

/-- **Companion rigidity (Hyperbolic `ε = -1`)**: any non-degenerate 2-variable multiaffine pair
`(A, B)` with Wronskians `(0, -lam, 0)` and `(0, lam, 0)` (`lam ≠ 0`) is an invertible `GL₂` linear
combination of `(X 0, X 1)`. -/
theorem companion_pencil_hyp_neg (h2 : (2 : K) ≠ 0) {a11 a10 a01 a00 b11 b10 b01 b00 lam : K}
    (hlam : lam ≠ 0)
    (hWx : wronskX a11 a10 a01 a00 b11 b10 b01 b00 = (0, -lam, 0))
    (hWy : wronskY a11 a10 a01 a00 b11 b10 b01 b00 = (0, lam, 0)) :
    ∃ h : K × K × K × K, gdet h ≠ 0 ∧
      ma2 a11 a10 a01 a00 = C h.1 * X 0 + C h.2.1 * X 1 ∧
      ma2 b11 b10 b01 b00 = C h.2.2.1 * X 0 + C h.2.2.2 * X 1 := by
  simp only [wronskX, wronskY, Prod.mk.injEq] at hWx hWy
  obtain ⟨hx2, hx1, hx0⟩ := hWx
  obtain ⟨hy2, hy1, hy0⟩ := hWy
  have h0110 : a01 * b10 - a10 * b01 = lam := by
    have : 2 * (a01 * b10 - a10 * b01 - lam) = 0 := by linear_combination hy1 - hx1
    linear_combination (mul_eq_zero.mp this).resolve_left h2
  have ha11 : a11 = 0 := by
    have : a11 * lam = 0 := by rw [← h0110]; linear_combination a01 * hy2 - a10 * hx2
    exact (mul_eq_zero.mp this).resolve_right hlam
  have hb11 : b11 = 0 := by
    have : b11 * lam = 0 := by rw [← h0110]; linear_combination b01 * hy2 - b10 * hx2
    exact (mul_eq_zero.mp this).resolve_right hlam
  have ha00 : a00 = 0 := by
    have : a00 * lam = 0 := by rw [← h0110]; linear_combination -a01 * hx0 + a10 * hy0
    exact (mul_eq_zero.mp this).resolve_right hlam
  have hb00 : b00 = 0 := by
    have : b00 * lam = 0 := by rw [← h0110]; linear_combination -b01 * hx0 + b10 * hy0
    exact (mul_eq_zero.mp this).resolve_right hlam
  refine ⟨(a10, a01, b10, b01), fun h0 ↦ hlam (by simp only [gdet] at h0; linear_combination -h0110 - h0), ?_, ?_⟩
  · simp only [ma2, ha11, ha00, map_zero, zero_mul, zero_add, add_zero]
  · simp only [ma2, hb11, hb00, map_zero, zero_mul, zero_add, add_zero]

end

end IntegrableSystems.CubeType.O2DirectPhase2
