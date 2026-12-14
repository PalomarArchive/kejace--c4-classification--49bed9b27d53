module

public import IntegrableSystems.Classification.CubeTypeO2SepFamilies

/-!
# Rank-one affine rules are not declared equivalent to binomials

Notes `docs/conjectures/o2-mixed-content-cover.md` §16; blueprint `thm:o2e_families`.

Declared equivalence is contained in `ParOrbit` (`parOrbit_of_u0DeclEquiv`): a parity pullback by
data `A` (even slots) and `B` (odd slots). A parity pullback of a rule of total degree `≤ 1`
vanishes wherever two slots sit at the pole of their data (`eval_cubePull_eq_zero_of_two_poles`),
and is affine when neither datum has a pole (`affine_eval_cubePull`). A GA binomial does neither
(explicit points, `exists_even_triple`, `exists_odd_triple`).

* `not_u0DeclEquiv_affine_binomialPoly`: no member of the affine family is declared equivalent to
  a GA binomial;
* `not_u0DeclEquiv_affine_prodPoly`: nor to `∏X − κ` (through the merge of `CubeTypeO2ProdMerge`).

Not claimed: O2, BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2SepAffine

open Function Finset MvPolynomial
open O2MainConditional QuarticBinomials O2SepFamilies

noncomputable section

variable {K : Type*} [Field K]

private theorem card_le_one_of_coeff {R : MvPolynomial (Fin 8) K} (hd : R.totalDegree ≤ 1)
    {S : Finset (Fin 8)} (hc : R.coeff (Multiaffine.squarefreeExponent S) ≠ 0) : S.card ≤ 1 := by
  have h := le_totalDegree (mem_support_iff.mpr hc)
  have e : (Multiaffine.squarefreeExponent S).sum (fun _ e ↦ e) = S.card := by
    rw [Finsupp.sum, Multiaffine.squarefreeExponent_support]
    simp [Multiaffine.squarefreeExponent_apply]
  omega

/-- A pullback of a rule of total degree `≤ 1` vanishes where two slots sit at their poles. -/
theorem eval_cubePull_eq_zero_of_two_poles {R : MvPolynomial (Fin 8) K} (hd : R.totalDegree ≤ 1)
    (μ : Fin 8 → K × K × K × K) (x : Fin 8 → K) {k l : Fin 8} (hkl : k ≠ l)
    (hk : (μ k).2.2.1 * x k + (μ k).2.2.2 = 0) (hl : (μ l).2.2.1 * x l + (μ l).2.2.2 = 0) :
    eval x (cubePull R μ) = 0 := by
  rw [eval_cubePull]
  unfold homogC
  refine sum_eq_zero fun S _ ↦ ?_
  by_cases hc : R.coeff (Multiaffine.squarefreeExponent S) = 0
  · simp [hc]
  have hcard := card_le_one_of_coeff hd hc
  have hkS : k ∉ S ∨ l ∉ S := by
    by_contra h
    push Not at h
    have := card_le_card (show ({k, l} : Finset (Fin 8)) ⊆ S by
      intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact h.1
      · rw [mem_singleton.mp ha]; exact h.2)
    rw [card_pair hkl] at this
    omega
  rcases hkS with h | h
  · rw [prod_eq_zero (mem_compl.mpr h) hk]; ring
  · rw [prod_eq_zero (mem_compl.mpr h) hl]; ring

/-- Without poles, a pullback of a rule of total degree `≤ 1` is affine. -/
theorem affine_eval_cubePull {R : MvPolynomial (Fin 8) K} (hd : R.totalDegree ≤ 1)
    (μ : Fin 8 → K × K × K × K) (hw : ∀ k, (μ k).2.2.1 = 0) (x y : Fin 8 → K) :
    eval (x + y) (cubePull R μ) + eval 0 (cubePull R μ) =
      eval x (cubePull R μ) + eval y (cubePull R μ) := by
  simp only [eval_cubePull, homogC, ← sum_add_distrib]
  refine sum_congr rfl fun S _ ↦ ?_
  by_cases hc : R.coeff (Multiaffine.squarefreeExponent S) = 0
  · simp [hc]
  have hcard := card_le_one_of_coeff hd hc
  have hz : ∀ v : Fin 8 → K, ∏ k ∈ Sᶜ, ((μ k).2.2.1 * v k + (μ k).2.2.2) =
      ∏ k ∈ Sᶜ, (μ k).2.2.2 := fun v ↦ prod_congr rfl fun k _ ↦ by simp [hw k]
  simp only [hz]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · rw [card_eq_zero.mp h0]; simp
  · obtain ⟨a, rfl⟩ := card_eq_one.mp h1
    simp only [prod_singleton, Pi.add_apply, Pi.zero_apply]
    ring

/-- The even (resp. odd) slots. -/
def evenSlots : Finset (Fin 8) := {0, 4, 5, 6}
def oddSlots : Finset (Fin 8) := {1, 2, 3, 7}

/-- Three distinct slots on one side of the binomial, two of them in the class `P`. -/
def SameSideTriple (i : Fin 35) (P : Finset (Fin 8)) (k l m : Fin 8) : Prop :=
  k ≠ l ∧ m ≠ k ∧ m ≠ l ∧ k ∈ P ∧ l ∈ P ∧
    ((k ∈ support i ∧ l ∈ support i ∧ m ∈ support i) ∨
      (k ∈ complement i ∧ l ∈ complement i ∧ m ∈ complement i))

instance (i : Fin 35) (P : Finset (Fin 8)) (k l m : Fin 8) :
    Decidable (SameSideTriple i P k l m) := by
  unfold SameSideTriple; infer_instance

theorem exists_triple (P : Finset (Fin 8)) (hP : P = evenSlots ∨ P = oddSlots) {i : Fin 35}
    (hi : i ∈ agreeingIndices) : ∃ k l m, SameSideTriple i P k l m := by
  simp only [agreeingIndices, mem_insert, mem_singleton] at hi
  rcases hP with rfl | rfl <;>
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The point `p` at `k, l`, `0` at `m`, `1` elsewhere. -/
def triplePt (k l m : Fin 8) (p : K) : Fin 8 → K :=
  fun j ↦ if j = m then 0 else if j = k ∨ j = l then p else 1

theorem eval_triplePt_ne_zero {i : Fin 35} {P : Finset (Fin 8)} {k l m : Fin 8}
    (h : SameSideTriple i P k l m) {κ : K} (hκ : κ ≠ 0) (p : K) :
    eval (triplePt k l m p) (binomialPoly i κ) ≠ 0 := by
  obtain ⟨hkl, hmk, hml, -, -, hs⟩ := h
  have hc := (support_complement i).2.2
  have one : ∀ T : Finset (Fin 8), k ∉ T → l ∉ T → m ∉ T → ∏ j ∈ T, triplePt k l m p j = 1 :=
    fun T hk hl hm ↦ prod_eq_one fun j hj ↦ by
      have h1 : j ≠ m := fun e ↦ hm (e ▸ hj)
      have h2 : j ≠ k := fun e ↦ hk (e ▸ hj)
      have h3 : j ≠ l := fun e ↦ hl (e ▸ hj)
      simp [triplePt, h1, h2, h3]
  have zero : ∀ T : Finset (Fin 8), m ∈ T → ∏ j ∈ T, triplePt k l m p j = 0 :=
    fun T hm ↦ prod_eq_zero hm (by simp [triplePt])
  simp only [binomialPoly, map_sub, map_mul, eval_C, map_prod, eval_X]
  rcases hs with ⟨hk, hl, hm⟩ | ⟨hk, hl, hm⟩
  · rw [zero _ hm, one (complement i) (by rw [hc]; simpa using hk) (by rw [hc]; simpa using hl)
      (by rw [hc]; simpa using hm)]
    simpa using hκ
  · rw [zero _ hm, one (support i) (by rw [hc] at hk; simpa using hk)
      (by rw [hc] at hl; simpa using hl) (by rw [hc] at hm; simpa using hm)]
    simp

/-- A slot of the support other than `7`, and a slot of the complement. -/
theorem exists_aux {i : Fin 35} (hi : i ∈ agreeingIndices) :
    ∃ b d : Fin 8, b ∈ support i ∧ b ≠ 7 ∧ d ∈ complement i := by
  simp only [agreeingIndices, mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **No rank-one affine rule of the degree-`≤ 2` list is declared equivalent to a GA binomial.** -/
theorem not_u0DeclEquiv_affine_binomialPoly [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hR : U0Family .affine R) {i : Fin 35} (hi : i ∈ agreeingIndices) {κ : K} (hκ : κ ≠ 0) :
    ¬ U0DeclEquiv (evalP R) (evalP (binomialPoly i κ)) := by
  intro h
  obtain ⟨c, hc, e, A, B, hA, hB, heq⟩ :=
    parOrbit_of_u0DeclEquiv hR.polyMA (polyMA_binomialPoly i κ) h
  set R' := cond e (rename (Symmetry.gen 2) R) R
  have hd : R'.totalDegree ≤ 1 := by
    cases e
    · exact hR.1
    · exact (totalDegree_rename_le _ _).trans hR.1
  have hev : ∀ x, eval x (binomialPoly i κ) = c * eval x (cubePull R' (parMu A B)) := fun x ↦ by
    rw [heq, map_mul, eval_C]
  by_cases hAw : A.2.2.1 ≠ 0
  · obtain ⟨k, l, m, ht⟩ := exists_triple evenSlots (Or.inl rfl) hi
    have hpk : (parMu A B k) = A := by
      have := ht.2.2.2.1; simp [evenSlots] at this
      rcases this with rfl | rfl | rfl | rfl <;> rfl
    have hpl : (parMu A B l) = A := by
      have := ht.2.2.2.2.1; simp [evenSlots] at this
      rcases this with rfl | rfl | rfl | rfl <;> rfl
    have := eval_triplePt_ne_zero ht hκ (-A.2.2.2 / A.2.2.1)
    rw [hev, eval_cubePull_eq_zero_of_two_poles hd _ _ ht.1, mul_zero] at this
    · exact this rfl
    · rw [hpk]; simp [triplePt, ht.2.1.symm]; field_simp; ring
    · rw [hpl]; simp [triplePt, ht.2.2.1.symm]; field_simp; ring
  push Not at hAw
  by_cases hBw : B.2.2.1 ≠ 0
  · obtain ⟨k, l, m, ht⟩ := exists_triple oddSlots (Or.inr rfl) hi
    have hpk : (parMu A B k) = B := by
      have := ht.2.2.2.1; simp [oddSlots] at this
      rcases this with rfl | rfl | rfl | rfl <;> rfl
    have hpl : (parMu A B l) = B := by
      have := ht.2.2.2.2.1; simp [oddSlots] at this
      rcases this with rfl | rfl | rfl | rfl <;> rfl
    have := eval_triplePt_ne_zero ht hκ (-B.2.2.2 / B.2.2.1)
    rw [hev, eval_cubePull_eq_zero_of_two_poles hd _ _ ht.1, mul_zero] at this
    · exact this rfl
    · rw [hpk]; simp [triplePt, ht.2.1.symm]; field_simp; ring
    · rw [hpl]; simp [triplePt, ht.2.2.1.symm]; field_simp; ring
  push Not at hBw
  -- no poles: the target would be affine
  have hw : ∀ k, (parMu A B k).2.2.1 = 0 := fun k ↦ by
    fin_cases k <;> simp [parMu, hAw, hBw]
  obtain ⟨b, d, hb, hb7, hd'⟩ := exists_aux hi
  have h7 : (7 : Fin 8) ∈ support i := (support_complement i).2.1
  have hc' := (support_complement i).2.2
  set S := support i
  let x : Fin 8 → K := fun j ↦ if j ∈ S ∧ j ≠ 7 then 1 else 0
  let y : Fin 8 → K := fun j ↦ if j = 7 then 1 else 0
  have aff := affine_eval_cubePull hd _ hw x y
  rw [← mul_right_inj' hc, mul_add, mul_add, ← hev, ← hev, ← hev, ← hev] at aff
  have hdS : d ∉ S := by rw [hc'] at hd'; simpa using hd'
  have e1 : eval (x + y) (binomialPoly i κ) = 1 := by
    simp only [binomialPoly, map_sub, map_mul, eval_C, map_prod, eval_X]
    rw [prod_eq_one fun j hj ↦ ?_, prod_eq_zero hd' ?_]
    · ring
    · simp [x, y, hdS]; intro h; exact hdS (h ▸ h7)
    · by_cases h : j = 7 <;> simp [x, y, h] <;> exact hj
  have e0 : ∀ v : Fin 8 → K, v d = 0 → (∃ j ∈ S, v j = 0) →
      eval v (binomialPoly i κ) = 0 := fun v hvd ⟨j, hj, hvj⟩ ↦ by
    simp only [binomialPoly, map_sub, map_mul, eval_C, map_prod, eval_X]
    rw [prod_eq_zero hj hvj, prod_eq_zero hd' hvd]; ring
  rw [e1, e0 x (by simp [x, hdS]) ⟨7, h7, by simp [x]⟩,
    e0 y (by simp [y]; intro h; exact hdS (h ▸ h7)) ⟨b, hb, by simp [y, hb7]⟩,
    e0 0 rfl ⟨7, h7, rfl⟩] at aff
  norm_num at aff

/-- **No rank-one affine rule of the list is declared equivalent to `∏ X − κ`.** -/
theorem not_u0DeclEquiv_affine_prodPoly [IsAlgClosed K] [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hR : U0Family .affine R) {κ : K} (hκ : κ ≠ 0) :
    ¬ U0DeclEquiv (evalP R) (evalP (prodPoly κ)) := fun h ↦
  not_u0DeclEquiv_affine_binomialPoly (i := 15) hR (by decide) one_ne_zero
    (Relation.EqvGen.trans _ _ _ h (O2ProdMerge.u0DeclEquiv_prodPoly_binom1237 hκ))

end

end IntegrableSystems.CubeType.O2SepAffine
