/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.BranchBOneSlot

/-!
# Extracting the univariate factors in the one-slot regime

Unique factorization turns the actual `OneSlotSplitDets` hypothesis into a
product of nonzero one-coordinate polynomials, with the inherited degree-two
bounds. This is the factorization input to reviewed dossier §10.1–§10.5.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotFactors

open Function Finset MvPolynomial O2Direct

noncomputable section

variable {K : Type*} [Field K]

/-- Group all irreducible one-coordinate factors by their coordinate. -/
theorem exists_separated_product {P : MvPolynomial (Fin 8) K} (hP : P ≠ 0)
    (hfactor : ∀ h : MvPolynomial (Fin 8) K, Irreducible h → h ∣ P → h.vars.card ≤ 1) :
    ∃ c : K, ∃ f : Fin 8 → MvPolynomial (Fin 8) K,
      c ≠ 0 ∧ (∀ i, (f i).vars ⊆ {i}) ∧ P = C c * ∏ i, f i := by
  classical
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hP rfl).elim
  | unit u hu =>
    have heq : u = C (u.coeff 0) := eq_C_of_vars_empty (vars_eq_empty_of_isUnit hu)
    refine ⟨u.coeff 0, fun _ ↦ 1, ?_, ?_, ?_⟩
    · intro h; exact hP (by simpa [h] using heq)
    · intro i; simp
    · simpa using heq
  | mul a p ha hp ih =>
    have hafactor : ∀ h : MvPolynomial (Fin 8) K, Irreducible h → h ∣ a → h.vars.card ≤ 1 :=
      fun h hh hd ↦ hfactor h hh (hd.trans (dvd_mul_left a p))
    obtain ⟨c, f, hc, hf, heq⟩ := ih ha hafactor
    obtain ⟨k, hk⟩ := Finset.card_le_one_iff_subset_singleton.mp
      (hfactor p hp (dvd_mul_right p a))
    refine ⟨c, fun i ↦ (if i = k then p else 1) * f i, hc, ?_, ?_⟩
    · intro i
      apply (vars_mul _ _).trans
      apply union_subset
      · by_cases hi : i = k
        · subst hi; simpa using hk
        · simp [hi]
      · exact hf i
    · rw [Finset.prod_mul_distrib]
      simp only [Finset.prod_ite_eq', mem_univ, ite_true]
      rw [heq]
      ring

/-- Every grouped factor divides the full product. -/
theorem grouped_dvd {P : MvPolynomial (Fin 8) K} {c : K}
    {f : Fin 8 → MvPolynomial (Fin 8) K} (heq : P = C c * ∏ i, f i) (j : Fin 8) :
    f j ∣ P := by
  refine ⟨C c * ∏ i ∈ univ.erase j, f i, ?_⟩
  rw [heq, ← Finset.mul_prod_erase univ f (mem_univ j)]
  ring

/-- A grouped factor is nonzero when the original polynomial is nonzero. -/
theorem grouped_ne_zero {P : MvPolynomial (Fin 8) K} (hP : P ≠ 0) {c : K}
    {f : Fin 8 → MvPolynomial (Fin 8) K} (heq : P = C c * ∏ i, f i) (j : Fin 8) :
    f j ≠ 0 := ne_zero_of_dvd_ne_zero hP (grouped_dvd heq j)

/-- Grouping by coordinate does not increase the degree in that coordinate. -/
theorem grouped_degree_le {P : MvPolynomial (Fin 8) K} (hP : P ≠ 0) {c : K}
    {f : Fin 8 → MvPolynomial (Fin 8) K} (heq : P = C c * ∏ i, f i) (j : Fin 8) :
    (f j).degreeOf j ≤ P.degreeOf j := degreeOf_le_of_dvd (grouped_dvd heq j) hP j

/-- Extract the nonzero degree-at-most-two one-coordinate factors of an actual split determinant. -/
theorem splitDet_separated_product {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hslot : OneSlotSplitDets P) {j : Fin 8} (hj : j ∈ ({4, 5, 6} : Finset (Fin 8))) :
    ∃ c : K, ∃ f : Fin 8 → MvPolynomial (Fin 8) K,
      c ≠ 0 ∧ (∀ i, f i ≠ 0) ∧ (∀ i, (f i).vars ⊆ {i}) ∧
      (∀ i, (f i).degreeOf i ≤ 2) ∧
      (f j).vars = ∅ ∧ (f 7).vars = ∅ ∧ splitDet P j = C c * ∏ i, f i := by
  have hj7 : j ≠ 7 := by intro h; simp [h] at hj
  have hD := splitDet_ne_zero_of_irrFull hirr hMA hvars hj7
  obtain ⟨c, f, hc, hf, heq⟩ := exists_separated_product hD (hslot j hj)
  have hdeg : ∀ i, (f i).degreeOf i ≤ 2 := fun i ↦
    (grouped_degree_le hD heq i).trans (degreeOf_splitDet_le_two hMA j i)
  have hempty : ∀ i, i ∉ (splitDet P j).vars → (f i).vars = ∅ := by
    intro i hi
    have hdi : (splitDet P j).degreeOf i = 0 := by
      simpa only [mem_vars_iff_degreeOf_ne_zero, not_not] using hi
    have hfi : (f i).degreeOf i = 0 := by
      have h := grouped_degree_le hD heq i
      omega
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k hk
    have hki : k = i := mem_singleton.mp (hf i hk)
    subst hki
    exact (mem_vars_iff_degreeOf_ne_zero.mp hk) hfi
  exact ⟨c, f, hc, grouped_ne_zero hD heq, hf, hdeg,
    hempty j (notMem_vars_splitDet_self hMA j),
    hempty 7 (notMem_vars_splitDet_seven hMA j), heq⟩
/-- A supported quadratic has exactly its three one-variable coefficients. -/
theorem eq_quadratic_of_vars_subset {P : MvPolynomial (Fin 8) K} {i : Fin 8}
    (hv : P.vars ⊆ {i}) (hd : P.degreeOf i ≤ 2) :
    P = C (P.coeff (Finsupp.single i 2)) * X i ^ 2 +
      C (P.coeff (Finsupp.single i 1)) * X i + C (P.coeff 0) := by
  classical
  have hs : ∀ m ∈ P.support, m = 0 ∨ m = Finsupp.single i 1 ∨ m = Finsupp.single i 2 := by
    intro m hm
    have hmvars : m.support ⊆ {i} := fun k hk ↦
      hv ((mem_vars_iff_mem_support k).mpr ⟨m, hm, hk⟩)
    have heq := Finsupp.support_subset_singleton.mp hmvars
    have hmi : m i ≤ 2 := (MvPolynomial.le_degreeOf_of_mem_support i hm).trans hd
    have hcases : m i = 0 ∨ m i = 1 ∨ m i = 2 := by omega
    rcases hcases with h | h | h
    · exact Or.inl (by simpa [h] using heq)
    · exact Or.inr (Or.inl (by simpa [h] using heq))
    · exact Or.inr (Or.inr (by simpa [h] using heq))
  ext m
  by_cases h0 : m = 0
  · subst h0; simp [coeff_X_pow]
  by_cases h1 : m = Finsupp.single i 1
  · subst h1; simp [coeff_X_pow, coeff_X, Finsupp.single_eq_single_iff, Ne.symm h0]
  by_cases h2 : m = Finsupp.single i 2
  · subst h2; simp [coeff_X_pow, coeff_X, Finsupp.single_eq_single_iff, Ne.symm h0]
  have hm : m ∉ P.support := fun h ↦ by
    rcases hs m h with h | h | h
    · exact h0 h
    · exact h1 h
    · exact h2 h
  rw [notMem_support_iff.mp hm]
  simp [Ne.symm h0, Ne.symm h1, Ne.symm h2, coeff_X_pow, coeff_X]

/-- The actual one-slot hypothesis supplies an explicit product of scalar quadratics. -/
theorem splitDet_quadratic_product {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hslot : OneSlotSplitDets P) {j : Fin 8} (hj : j ∈ ({4, 5, 6} : Finset (Fin 8))) :
    ∃ c : K, ∃ a b d : Fin 8 → K, c ≠ 0 ∧
      (∀ i, (C (a i) * X i ^ 2 + C (b i) * X i + C (d i) : MvPolynomial (Fin 8) K) ≠ 0) ∧
      a j = 0 ∧ b j = 0 ∧ a 7 = 0 ∧ b 7 = 0 ∧
      splitDet P j = C c * ∏ i, (C (a i) * X i ^ 2 + C (b i) * X i + C (d i)) := by
  obtain ⟨c, f, hc, hf0, hfv, hfd, hfj, hf7, heq⟩ :=
    splitDet_separated_product hirr hMA hvars hslot hj
  let a := fun i ↦ (f i).coeff (Finsupp.single i 2)
  let b := fun i ↦ (f i).coeff (Finsupp.single i 1)
  let d := fun i ↦ (f i).coeff 0
  have hf : ∀ i, f i = C (a i) * X i ^ 2 + C (b i) * X i + C (d i) :=
    fun i ↦ eq_quadratic_of_vars_subset (hfv i) (hfd i)
  refine ⟨c, a, b, d, hc, (fun i ↦ hf i ▸ hf0 i), ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [a]
    rw [eq_C_of_vars_empty hfj]
    simp [eq_comm]
  · dsimp only [b]
    rw [eq_C_of_vars_empty hfj]
    simp [eq_comm]
  · dsimp only [a]
    rw [eq_C_of_vars_empty hf7]
    simp [eq_comm]
  · dsimp only [b]
    rw [eq_C_of_vars_empty hf7]
    simp [eq_comm]
  · simpa only [hf] using heq


end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotFactors
