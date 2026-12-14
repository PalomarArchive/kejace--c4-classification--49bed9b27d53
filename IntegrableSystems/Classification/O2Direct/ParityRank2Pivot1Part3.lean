module

public import IntegrableSystems.Classification.O2Direct.ParityRank2Pivot1Part2

/-!
# Homogeneous polynomial and monomial classification

Part 3 of `ParityRank2Pivot1`. Helpers live in `ParityRank2Pivot1Proof`; the original public theorem
retains its namespace and signature.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Direct

open Function Finset MvPolynomial Matrix
open ParityPencil ParityPencilData CornerReversal O2ListLevelTwist HomRedFactor O2Thm5Statement

noncomputable section

variable {K : Type*} [Field K]

namespace ParityRank2Pivot1Proof

/-! ## 5. Step 5B (`Mul_e × Mul_o` ⇒ complementary binomial ⇒ `IrrClass P`) -/

/-- Euler operator on `{4, 5, 6}`: `E(Q) = X 4 * ∂₄ Q + X 5 * ∂₅ Q + X 6 * ∂₆ Q`. -/
def euler456 (Q : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  X 4 * pderiv 4 Q + X 5 * pderiv 5 Q + X 6 * pderiv 6 Q

theorem coeff_euler456 (Q : MvPolynomial (Fin 8) K) (m : Fin 8 →₀ ℕ) :
    (euler456 Q).coeff m = ((m 4 + m 5 + m 6 : ℕ) : K) * Q.coeff m := by
  have hterm : ∀ v : Fin 8, (X v * pderiv v Q).coeff m = (m v : K) * Q.coeff m := fun v ↦ by
    rw [show (X v : MvPolynomial (Fin 8) K) = monomial (Finsupp.single v 1) 1 from rfl,
      coeff_monomial_mul']
    split_ifs with hle
    · rw [one_mul, coeff_pderiv]
      have hmv : (m - Finsupp.single v 1 : Fin 8 →₀ ℕ) v + 1 = m v := by
        have h1 := hle v; simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at h1 ⊢; omega
      have heq : m - Finsupp.single v 1 + Finsupp.single v 1 = m := tsub_add_cancel_of_le hle
      rw [heq, ← hmv]; push_cast; ring
    · have hm0 : m v = 0 := by
        by_contra hne; apply hle; intro w; simp only [Finsupp.single_apply]
        split_ifs with hw
        · subst hw; omega
        · exact Nat.zero_le _
      rw [hm0, Nat.cast_zero, zero_mul]
  simp only [euler456, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hterm, Nat.cast_add]; ring

theorem totalDegree_euler456_le (Q : MvPolynomial (Fin 8) K) :
    (euler456 Q).totalDegree ≤ Q.totalDegree := by
  rw [MvPolynomial.totalDegree]; refine Finset.sup_le fun m hm ↦ ?_
  rw [mem_support_iff, coeff_euler456] at hm
  exact Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n.sum fun _ e ↦ e) (mem_support_iff.mpr (right_ne_zero_of_mul hm))

/-- If `Q ≠ 0` has `PolyMA Q`, `Q.vars ⊆ {4, 5, 6}`, and `Q ∣ euler456 Q` over `CharZero K`,
then `Q` is homogeneous of some degree `d ∈ {0, 1, 2, 3}` (every `m ∈ Q.support` has `m 4 + m 5 + m 6 = d`)! -/
theorem isHomog_of_dvd_euler456 [CharZero K] {Q : MvPolynomial (Fin 8) K}
    (hQMA : PolyMA Q) (hQv : Q.vars ⊆ {4, 5, 6}) (hQ0 : Q ≠ 0) (hdvd : Q ∣ euler456 Q) :
    ∃ d : ℕ, d ≤ 3 ∧ ∀ m ∈ Q.support, m 4 + m 5 + m 6 = d := by
  have _ := hQv
  obtain ⟨U, hU⟩ := hdvd
  have hU_C : ∃ c : K, U = C c := by
    by_cases hU0 : U = 0
    · exact ⟨0, by rw [hU0, map_zero]⟩
    · have htd : U.totalDegree = 0 := by
        have h1 := totalDegree_euler456_le Q
        rw [hU, totalDegree_mul_eq_add hQ0 hU0] at h1; omega
      exact ⟨MvPolynomial.eval 0 U, by rw [totalDegree_eq_zero_iff_eq_C.mp htd, eval_C]⟩
  obtain ⟨c, rfl⟩ := hU_C
  obtain ⟨m₀, hm₀⟩ := Finset.nonempty_of_ne_empty (MvPolynomial.support_eq_empty.not.mpr hQ0)
  have hm₀_eq : ((m₀ 4 + m₀ 5 + m₀ 6 : ℕ) : K) = c := by
    have h := congrArg (fun R : MvPolynomial (Fin 8) K ↦ R.coeff m₀) hU
    rw [coeff_euler456, mul_comm Q (C c), coeff_C_mul] at h
    exact mul_right_cancel₀ (mem_support_iff.mp hm₀) h
  refine ⟨m₀ 4 + m₀ 5 + m₀ 6, ?_, fun m hm ↦ ?_⟩
  · have h4 : m₀ 4 ≤ 1 := (degreeOf_eq_sup 4 Q ▸ Finset.le_sup hm₀).trans (hQMA 4)
    have h5 : m₀ 5 ≤ 1 := (degreeOf_eq_sup 5 Q ▸ Finset.le_sup hm₀).trans (hQMA 5)
    have h6 : m₀ 6 ≤ 1 := (degreeOf_eq_sup 6 Q ▸ Finset.le_sup hm₀).trans (hQMA 6)
    omega
  · have h := congrArg (fun R : MvPolynomial (Fin 8) K ↦ R.coeff m) hU
    rw [coeff_euler456, mul_comm Q (C c), coeff_C_mul] at h
    have hcast : ((m 4 + m 5 + m 6 : ℕ) : K) = ((m₀ 4 + m₀ 5 + m₀ 6 : ℕ) : K) :=
      (mul_right_cancel₀ (mem_support_iff.mp hm) h).trans hm₀_eq.symm
    exact Nat.cast_injective hcast

/-- Classify every nonzero homogeneous multi-affine polynomial `Q` in `{4, 5, 6}` such that
`Q(x, x, c)` and `Q(a, y, y)` are both monomials (i.e., have at most one nonzero coefficient):
`Q` is a nonzero scalar multiple of either a squarefree monomial `∏ v ∈ S, X v` (`S ⊆ {4, 5, 6}`),
or `S₁ = X 4 - X 5 + X 6`, or `S₂ = X 4 * X 5 - X 4 * X 6 + X 5 * X 6`! -/
theorem classify_homog_monomial_diag {Q : MvPolynomial (Fin 8) K}
    (hQMA : PolyMA Q) (hQv : Q.vars ⊆ {4, 5, 6}) (hQ0 : Q ≠ 0)
    {d : ℕ} (hd : d ≤ 3) (hhom : ∀ m ∈ Q.support, m 4 + m 5 + m 6 = d)
    (hdiag1 : (Q.coeff (Multiaffine.squarefreeExponent {4}) + Q.coeff (Multiaffine.squarefreeExponent {5}) = 0 ∨
               Q.coeff (Multiaffine.squarefreeExponent {6}) = 0) ∧
              (Q.coeff (Multiaffine.squarefreeExponent {4, 6}) + Q.coeff (Multiaffine.squarefreeExponent {5, 6}) = 0 ∨
               Q.coeff (Multiaffine.squarefreeExponent {4, 5}) = 0))
    (hdiag2 : (Q.coeff (Multiaffine.squarefreeExponent {4}) = 0 ∨
               Q.coeff (Multiaffine.squarefreeExponent {5}) + Q.coeff (Multiaffine.squarefreeExponent {6}) = 0) ∧
              (Q.coeff (Multiaffine.squarefreeExponent {5, 6}) = 0 ∨
               Q.coeff (Multiaffine.squarefreeExponent {4, 5}) + Q.coeff (Multiaffine.squarefreeExponent {4, 6}) = 0)) :
    (∃ (α : K) (S : Finset (Fin 8)), α ≠ 0 ∧ S ⊆ {4, 5, 6} ∧ Q = C α * ∏ v ∈ S, X v) ∨
    (∃ α : K, α ≠ 0 ∧ Q = C α * (X 4 - X 5 + X 6)) ∨
    (∃ α : K, α ≠ 0 ∧ Q = C α * (X 4 * X 5 - X 4 * X 6 + X 5 * X 6)) := by
  let c : Finset (Fin 8) → K := fun S ↦ Q.coeff (Multiaffine.squarefreeExponent S)
  change (c {4} + c {5} = 0 ∨ c {6} = 0) ∧ (c {4, 6} + c {5, 6} = 0 ∨ c {4, 5} = 0) at hdiag1
  change (c {4} = 0 ∨ c {5} + c {6} = 0) ∧ (c {5, 6} = 0 ∨ c {4, 5} + c {4, 6} = 0) at hdiag2
  have hQ_supp : ∀ m ∈ Q.support, m = Multiaffine.squarefreeExponent m.support ∧ m.support ⊆ ({4, 5, 6} : Finset (Fin 8)) := by
    intro m hm
    have hsub : m.support ⊆ ({4, 5, 6} : Finset (Fin 8)) := fun v hv ↦
      hQv ((mem_vars_iff_mem_support v).mpr ⟨m, hm, hv⟩)
    refine ⟨?_, hsub⟩
    ext v; simp only [Multiaffine.squarefreeExponent, Finsupp.indicator_apply]
    by_cases hv : v ∈ m.support
    · simp only [hv, ↓reduceDIte]
      have := (degreeOf_eq_sup v Q ▸ Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n v) hm).trans (hQMA v)
      have := Finsupp.mem_support_iff.mp hv; omega
    · simp only [hv, ↓reduceDIte]; exact Finsupp.notMem_support_iff.mp hv
  have hcoeff_card : ∀ S : Finset (Fin 8), S ⊆ {4, 5, 6} → S.card ≠ d → c S = 0 := fun S hS hcd ↦ by
    by_contra hne
    have h := hhom _ (mem_support_iff.mpr hne)
    have h456 : Multiaffine.squarefreeExponent S 4 + Multiaffine.squarefreeExponent S 5 +
        Multiaffine.squarefreeExponent S 6 = S.card := by
      have hpow : S ∈ ({4, 5, 6} : Finset (Fin 8)).powerset := mem_powerset.mpr hS
      have hp : ({4, 5, 6} : Finset (Fin 8)).powerset =
          {∅, {4}, {5}, {6}, {4, 5}, {4, 6}, {5, 6}, {4, 5, 6}} := by decide
      rw [hp] at hpow; simp only [Finset.mem_insert, Finset.mem_singleton] at hpow
      rcases hpow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [Multiaffine.squarefreeExponent, Finsupp.indicator_apply]
    omega
  have hQ_sum : Q = ∑ S ∈ ({4, 5, 6} : Finset (Fin 8)).powerset, C (c S) * ∏ v ∈ S, X v := by
    ext m; rw [MvPolynomial.coeff_sum]
    have hprod_mon : ∀ S : Finset (Fin 8), (∏ v ∈ S, (X v : MvPolynomial (Fin 8) K)) =
        monomial (Multiaffine.squarefreeExponent S) 1 := fun S ↦ by
      simp only [Multiaffine.squarefreeExponent, monomial_eq, map_one, one_mul, Finsupp.prod]
      have hsup : (Finsupp.indicator S fun _ _ ↦ (1 : ℕ)).support = S := by
        ext v; simp [Finsupp.mem_support_iff, Finsupp.indicator_apply]
      rw [hsup]; exact Finset.prod_congr rfl fun v hv ↦ by simp [Finsupp.indicator_apply, hv]
    by_cases hm : m ∈ Q.support
    · obtain ⟨hmeq, hsub⟩ := hQ_supp m hm
      rw [Finset.sum_eq_single m.support]
      · rw [coeff_C_mul, hprod_mon, coeff_monomial, ite_eq_left hmeq.symm, mul_one]; simp [c, ← hmeq]
      · intro T _ hTm; rw [coeff_C_mul, hprod_mon, coeff_monomial, ite_eq_right, mul_zero]
        intro heq; apply hTm; ext v; have hv := congrFun (congrArg DFunLike.coe (heq.trans hmeq)) v
        simp only [Multiaffine.squarefreeExponent, Finsupp.indicator_apply] at hv
        by_cases h1 : v ∈ T <;> by_cases h2 : v ∈ m.support <;> simp only [h1, h2, ↓reduceDIte] at hv <;>
          first | exact iff_of_true h1 h2 | exact iff_of_false h1 h2 | exact absurd hv (by decide)
      · intro h; exact absurd (mem_powerset.mpr hsub) h
    · rw [MvPolynomial.notMem_support_iff.mp hm]; symm; refine Finset.sum_eq_zero fun S hS ↦ ?_
      rw [coeff_C_mul, hprod_mon, coeff_monomial]; split_ifs with heq
      · rw [mul_one, show c S = Q.coeff m from by simp [c, heq], MvPolynomial.notMem_support_iff.mp hm]
      · exact mul_zero _
  have hpow : ({4, 5, 6} : Finset (Fin 8)).powerset =
      {∅, {4}, {5}, {6}, {4, 5}, {4, 6}, {5, 6}, {4, 5, 6}} := by decide
  rw [hpow] at hQ_sum
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Finset.prod_empty, Finset.prod_insert, Finset.prod_singleton, mul_one,
    show (∅ : Finset (Fin 8)) ≠ {4} by decide, show (∅ : Finset (Fin 8)) ≠ {5} by decide,
    show (∅ : Finset (Fin 8)) ≠ {6} by decide, show (∅ : Finset (Fin 8)) ≠ {4, 5} by decide,
    show (∅ : Finset (Fin 8)) ≠ {4, 6} by decide, show (∅ : Finset (Fin 8)) ≠ {5, 6} by decide,
    show (∅ : Finset (Fin 8)) ≠ {4, 5, 6} by decide,
    show ({4} : Finset (Fin 8)) ≠ {5} by decide, show ({4} : Finset (Fin 8)) ≠ {6} by decide,
    show ({4} : Finset (Fin 8)) ≠ {4, 5} by decide, show ({4} : Finset (Fin 8)) ≠ {4, 6} by decide,
    show ({4} : Finset (Fin 8)) ≠ {5, 6} by decide, show ({4} : Finset (Fin 8)) ≠ {4, 5, 6} by decide,
    show ({5} : Finset (Fin 8)) ≠ {6} by decide, show ({5} : Finset (Fin 8)) ≠ {4, 5} by decide,
    show ({5} : Finset (Fin 8)) ≠ {4, 6} by decide, show ({5} : Finset (Fin 8)) ≠ {5, 6} by decide,
    show ({5} : Finset (Fin 8)) ≠ {4, 5, 6} by decide,
    show ({6} : Finset (Fin 8)) ≠ {4, 5} by decide, show ({6} : Finset (Fin 8)) ≠ {4, 6} by decide,
    show ({6} : Finset (Fin 8)) ≠ {5, 6} by decide, show ({6} : Finset (Fin 8)) ≠ {4, 5, 6} by decide,
    show ({4, 5} : Finset (Fin 8)) ≠ {4, 6} by decide, show ({4, 5} : Finset (Fin 8)) ≠ {5, 6} by decide,
    show ({4, 5} : Finset (Fin 8)) ≠ {4, 5, 6} by decide,
    show ({4, 6} : Finset (Fin 8)) ≠ {5, 6} by decide, show ({4, 6} : Finset (Fin 8)) ≠ {4, 5, 6} by decide,
    show ({5, 6} : Finset (Fin 8)) ≠ {4, 5, 6} by decide,
    show (4 : Fin 8) ∉ ({5} : Finset (Fin 8)) by decide, show (4 : Fin 8) ∉ ({6} : Finset (Fin 8)) by decide,
    show (5 : Fin 8) ∉ ({6} : Finset (Fin 8)) by decide, show (4 : Fin 8) ∉ ({5, 6} : Finset (Fin 8)) by decide,
    or_self, not_false_eq_true] at hQ_sum
  have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hd_cases with rfl | rfl | rfl | rfl
  · -- `d = 0`: `Q = C (c ∅)`!
    have hQ : Q = C (c ∅) * ∏ v ∈ (∅ : Finset (Fin 8)), X v := by
      rw [hQ_sum, hcoeff_card {4} (by decide) (by decide), hcoeff_card {5} (by decide) (by decide),
        hcoeff_card {6} (by decide) (by decide), hcoeff_card {4, 5} (by decide) (by decide),
        hcoeff_card {4, 6} (by decide) (by decide), hcoeff_card {5, 6} (by decide) (by decide),
        hcoeff_card {4, 5, 6} (by decide) (by decide)]; simp
    exact Or.inl ⟨c ∅, ∅, fun h0 ↦ hQ0 (by rw [hQ, h0, map_zero, zero_mul]), by decide, hQ⟩
  · -- `d = 1`: `Q = c4 X4 + c5 X5 + c6 X6`!
    have hQ1 : Q = C (c {4}) * X 4 + C (c {5}) * X 5 + C (c {6}) * X 6 := by
      rw [hQ_sum, hcoeff_card ∅ (by decide) (by decide), hcoeff_card {4, 5} (by decide) (by decide),
        hcoeff_card {4, 6} (by decide) (by decide), hcoeff_card {5, 6} (by decide) (by decide),
        hcoeff_card {4, 5, 6} (by decide) (by decide)]; simp; ring
    rcases hdiag1.1 with h45 | h6 <;> rcases hdiag2.1 with h4 | h56
    · have h5 : c {5} = 0 := by linear_combination h45 - h4
      have hQ : Q = C (c {6}) * ∏ v ∈ ({6} : Finset (Fin 8)), X v := by rw [hQ1, h4, h5]; simp
      exact Or.inl ⟨c {6}, {6}, fun h0 ↦ hQ0 (by rw [hQ, h0, map_zero, zero_mul]), by decide, hQ⟩
    · have h5 : c {5} = -c {4} := by linear_combination h45
      have h6 : c {6} = c {4} := by linear_combination h56 - h5
      have hQ : Q = C (c {4}) * (X 4 - X 5 + X 6) := by rw [hQ1, h5, h6, map_neg]; ring
      exact Or.inr (Or.inl ⟨c {4}, fun h0 ↦ hQ0 (by rw [hQ, h0, map_zero, zero_mul]), hQ⟩)
    · have hQ : Q = C (c {5}) * ∏ v ∈ ({5} : Finset (Fin 8)), X v := by rw [hQ1, h4, h6]; simp
      exact Or.inl ⟨c {5}, {5}, fun h0 ↦ hQ0 (by rw [hQ, h0, map_zero, zero_mul]), by decide, hQ⟩
    · have h5 : c {5} = 0 := by linear_combination h56 - h6
      have hQ : Q = C (c {4}) * ∏ v ∈ ({4} : Finset (Fin 8)), X v := by rw [hQ1, h5, h6]; simp
      exact Or.inl ⟨c {4}, {4}, fun h0 ↦ hQ0 (by rw [hQ, h0, map_zero, zero_mul]), by decide, hQ⟩
  · -- `d = 2`: `Q = c45 X4 X5 + c46 X4 X6 + c56 X5 X6`!
    have hQ2 : Q = C (c {4, 5}) * (X 4 * X 5) + C (c {4, 6}) * (X 4 * X 6) + C (c {5, 6}) * (X 5 * X 6) := by
      rw [hQ_sum, hcoeff_card ∅ (by decide) (by decide), hcoeff_card {4} (by decide) (by decide),
        hcoeff_card {5} (by decide) (by decide), hcoeff_card {6} (by decide) (by decide),
        hcoeff_card {4, 5, 6} (by decide) (by decide)]; simp; ring
    rcases hdiag1.2 with h4656 | h45 <;> rcases hdiag2.2 with h56 | h4546
    · have h46 : c {4, 6} = 0 := by linear_combination h4656 - h56
      have hQ : Q = C (c {4, 5}) * ∏ v ∈ ({4, 5} : Finset (Fin 8)), X v := by
        rw [hQ2, h46, h56]; simp [Finset.prod_insert]
      exact Or.inl ⟨c {4, 5}, {4, 5}, fun h0 ↦ hQ0 (by rw [hQ, h0, map_zero, zero_mul]), by decide, hQ⟩
    · have h46 : c {4, 6} = -c {4, 5} := by linear_combination h4546
      have h56 : c {5, 6} = c {4, 5} := by linear_combination h4656 - h46
      have hQ : Q = C (c {4, 5}) * (X 4 * X 5 - X 4 * X 6 + X 5 * X 6) := by rw [hQ2, h46, h56, map_neg]; ring
      exact Or.inr (Or.inr ⟨c {4, 5}, fun h0 ↦ hQ0 (by rw [hQ, h0, map_zero, zero_mul]), hQ⟩)
    · have hQ : Q = C (c {4, 6}) * ∏ v ∈ ({4, 6} : Finset (Fin 8)), X v := by
        rw [hQ2, h45, h56]; simp [Finset.prod_insert]
      exact Or.inl ⟨c {4, 6}, {4, 6}, fun h0 ↦ hQ0 (by rw [hQ, h0, map_zero, zero_mul]), by decide, hQ⟩
    · have h46 : c {4, 6} = 0 := by linear_combination h4546 - h45
      have hQ : Q = C (c {5, 6}) * ∏ v ∈ ({5, 6} : Finset (Fin 8)), X v := by
        rw [hQ2, h45, h46]; simp [Finset.prod_insert]
      exact Or.inl ⟨c {5, 6}, {5, 6}, fun h0 ↦ hQ0 (by rw [hQ, h0, map_zero, zero_mul]), by decide, hQ⟩
  · -- `d = 3`: `Q = C (c {4, 5, 6}) * X 4 * X 5 * X 6`!
    have hQ : Q = C (c {4, 5, 6}) * ∏ v ∈ ({4, 5, 6} : Finset (Fin 8)), X v := by
      rw [hQ_sum, hcoeff_card ∅ (by decide) (by decide), hcoeff_card {4} (by decide) (by decide),
        hcoeff_card {5} (by decide) (by decide), hcoeff_card {6} (by decide) (by decide),
        hcoeff_card {4, 5} (by decide) (by decide), hcoeff_card {4, 6} (by decide) (by decide),
        hcoeff_card {5, 6} (by decide) (by decide)]; simp [Finset.prod_insert]
    exact Or.inl ⟨c {4, 5, 6}, {4, 5, 6}, fun h0 ↦ hQ0 (by rw [hQ, h0, map_zero, zero_mul]), by decide, hQ⟩

theorem phi1_zero_form [CharZero K] {Q : MvPolynomial (Fin 8) K} {dQ' : ℕ}
    (hQMA : PolyMA Q) (hQv : Q.vars ⊆ {4, 5, 6}) (hQ0 : Q ≠ 0)
    (hQhom : ∀ m ∈ Q.support, m 4 + m 5 + m 6 = dQ')
    (h0 : aeval (fun i : Fin 8 ↦ if i = 5 then (X 4 : MvPolynomial (Fin 8) K) else X i) Q = 0) :
    ∃ α : K, α ≠ 0 ∧ (Q = C α * (X 4 - X 5) ∨ Q = C α * (X 4 - X 5) * X 6) := by
  have heval_aeval : ∀ (g : Fin 8 → K) (f : Fin 8 → MvPolynomial (Fin 8) K) (T : MvPolynomial (Fin 8) K),
      MvPolynomial.eval g (aeval f T) = MvPolynomial.eval (fun i ↦ MvPolynomial.eval g (f i)) T := by
    intro g f T
    induction T using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p v hp => rw [map_mul, map_mul, map_mul, aeval_X, eval_X, hp]
  have hcoeff_phi1 : ∀ v4 v6 : K,
      MvPolynomial.eval (fun i : Fin 8 ↦ if i = 4 then v4 else if i = 5 then v4 else if i = 6 then v6 else 0) Q = 0 := by
    intro v4 v6
    have h := congrArg (MvPolynomial.eval (fun i : Fin 8 ↦ if i = 4 then v4 else if i = 6 then v6 else 0)) h0
    rw [map_zero, heval_aeval] at h
    have hfn : (fun i : Fin 8 ↦ MvPolynomial.eval (fun j : Fin 8 ↦ if j = 4 then v4 else if j = 6 then v6 else 0)
        (if i = 5 then (X 4 : MvPolynomial (Fin 8) K) else X i)) =
        (fun i : Fin 8 ↦ if i = 4 then v4 else if i = 5 then v4 else if i = 6 then v6 else 0) := by
      ext i; fin_cases i <;> simp
    rwa [hfn] at h
  have hsub : Q.support ⊆ ({4, 5, 6} : Finset (Fin 8)).powerset.image Multiaffine.squarefreeExponent := by
    intro m hm; refine Finset.mem_image.mpr ⟨m.support, mem_powerset.mpr fun v hv ↦
      hQv ((mem_vars_iff_mem_support v).mpr ⟨m, hm, hv⟩), ?_⟩
    ext v; simp only [Multiaffine.squarefreeExponent, Finsupp.indicator_apply]
    by_cases hv : v ∈ m.support
    · rw [dite_eq_left hv]; have := (degreeOf_eq_sup v Q ▸ Finset.le_sup hm).trans (hQMA v)
      have := Finsupp.mem_support_iff.mp hv; omega
    · rw [dite_eq_right hv]; exact (Finsupp.notMem_support_iff.mp hv).symm
  have hinj : Set.InjOn Multiaffine.squarefreeExponent (({4, 5, 6} : Finset (Fin 8)).powerset : Set (Finset (Fin 8))) := by
    intro S _ T _ hST; ext v; have hv := congrFun (congrArg DFunLike.coe hST) v
    simp only [Multiaffine.squarefreeExponent, Finsupp.indicator_apply] at hv
    by_cases h1 : v ∈ S <;> by_cases h2 : v ∈ T <;> simp [h1, h2] at hv ⊢
  have hp : ({4, 5, 6} : Finset (Fin 8)).powerset = {∅, {4}, {5}, {6}, {4, 5}, {4, 6}, {5, 6}, {4, 5, 6}} := by decide
  have hQ_exp : Q = C (Q.coeff (Multiaffine.squarefreeExponent ∅)) +
      C (Q.coeff (Multiaffine.squarefreeExponent {4})) * X 4 +
      C (Q.coeff (Multiaffine.squarefreeExponent {5})) * X 5 +
      C (Q.coeff (Multiaffine.squarefreeExponent {6})) * X 6 +
      C (Q.coeff (Multiaffine.squarefreeExponent {4, 5})) * (X 4 * X 5) +
      C (Q.coeff (Multiaffine.squarefreeExponent {4, 6})) * (X 4 * X 6) +
      C (Q.coeff (Multiaffine.squarefreeExponent {5, 6})) * (X 5 * X 6) +
      C (Q.coeff (Multiaffine.squarefreeExponent {4, 5, 6})) * (X 4 * X 5 * X 6) := by
    conv_lhs => rw [Q.as_sum]
    rw [Finset.sum_subset hsub (fun m _ hm ↦ by rw [MvPolynomial.notMem_support_iff.mp hm, map_zero]),
      Finset.sum_image (fun S hS T hT ↦ hinj hS hT), hp]
    have hmon : ∀ S : Finset (Fin 8), ∀ k : K,
        monomial (Multiaffine.squarefreeExponent S) k = C k * ∏ v ∈ S, X v := fun S k ↦ by
      rw [monomial_eq, Finsupp.prod_of_support_subset _ (fun x hx ↦ by simp [Multiaffine.squarefreeExponent, Finsupp.indicator_apply] at hx; exact hx)
        _ (fun _ _ ↦ pow_zero _)]
      congr 1; refine Finset.prod_congr rfl fun x hx ↦ by simp [Multiaffine.squarefreeExponent, Finsupp.indicator_apply, hx]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      or_self, not_false_eq_true, hmon, Finset.prod_empty, Finset.prod_insert, Finset.prod_singleton,
      show (∅ : Finset (Fin 8)) ≠ {4} by decide, show (∅ : Finset (Fin 8)) ≠ {5} by decide,
      show (∅ : Finset (Fin 8)) ≠ {6} by decide, show (∅ : Finset (Fin 8)) ≠ {4, 5} by decide,
      show (∅ : Finset (Fin 8)) ≠ {4, 6} by decide, show (∅ : Finset (Fin 8)) ≠ {5, 6} by decide,
      show (∅ : Finset (Fin 8)) ≠ {4, 5, 6} by decide,
      show ({4} : Finset (Fin 8)) ≠ {5} by decide, show ({4} : Finset (Fin 8)) ≠ {6} by decide,
      show ({4} : Finset (Fin 8)) ≠ {4, 5} by decide, show ({4} : Finset (Fin 8)) ≠ {4, 6} by decide,
      show ({4} : Finset (Fin 8)) ≠ {5, 6} by decide, show ({4} : Finset (Fin 8)) ≠ {4, 5, 6} by decide,
      show ({5} : Finset (Fin 8)) ≠ {6} by decide, show ({5} : Finset (Fin 8)) ≠ {4, 5} by decide,
      show ({5} : Finset (Fin 8)) ≠ {4, 6} by decide, show ({5} : Finset (Fin 8)) ≠ {5, 6} by decide,
      show ({5} : Finset (Fin 8)) ≠ {4, 5, 6} by decide,
      show ({6} : Finset (Fin 8)) ≠ {4, 5} by decide, show ({6} : Finset (Fin 8)) ≠ {4, 6} by decide,
      show ({6} : Finset (Fin 8)) ≠ {5, 6} by decide, show ({6} : Finset (Fin 8)) ≠ {4, 5, 6} by decide,
      show ({4, 5} : Finset (Fin 8)) ≠ {4, 6} by decide, show ({4, 5} : Finset (Fin 8)) ≠ {5, 6} by decide,
      show ({4, 5} : Finset (Fin 8)) ≠ {4, 5, 6} by decide,
      show ({4, 6} : Finset (Fin 8)) ≠ {5, 6} by decide, show ({4, 6} : Finset (Fin 8)) ≠ {4, 5, 6} by decide,
      show ({5, 6} : Finset (Fin 8)) ≠ {4, 5, 6} by decide,
      show (4 : Fin 8) ≠ 5 by decide, show (4 : Fin 8) ≠ 6 by decide, show (5 : Fin 8) ≠ 6 by decide,
      mul_one]; ring
  have hd1 : (Q.coeff (Multiaffine.squarefreeExponent {4}) + Q.coeff (Multiaffine.squarefreeExponent {5}) = 0 ∧
      Q.coeff (Multiaffine.squarefreeExponent {6}) = 0) ∧
      (Q.coeff (Multiaffine.squarefreeExponent {4, 6}) + Q.coeff (Multiaffine.squarefreeExponent {5, 6}) = 0 ∧
      Q.coeff (Multiaffine.squarefreeExponent {4, 5}) = 0) := by
    have hev_Q : ∀ v4 v6 : K,
        Q.coeff (Multiaffine.squarefreeExponent ∅) +
        (Q.coeff (Multiaffine.squarefreeExponent {4}) + Q.coeff (Multiaffine.squarefreeExponent {5})) * v4 +
        Q.coeff (Multiaffine.squarefreeExponent {6}) * v6 +
        Q.coeff (Multiaffine.squarefreeExponent {4, 5}) * v4 ^ 2 +
        (Q.coeff (Multiaffine.squarefreeExponent {4, 6}) + Q.coeff (Multiaffine.squarefreeExponent {5, 6})) * v4 * v6 +
        Q.coeff (Multiaffine.squarefreeExponent {4, 5, 6}) * v4 ^ 2 * v6 = 0 := fun v4 v6 ↦ by
      have h := hcoeff_phi1 v4 v6
      rw [hQ_exp] at h
      simp only [map_add, map_mul, eval_C, eval_X,
        show (5 : Fin 8) ≠ 4 by decide, show (6 : Fin 8) ≠ 4 by decide, show (6 : Fin 8) ≠ 5 by decide,
        ↓reduceIte] at h
      linear_combination h
    have e00 := hev_Q 0 0; have e10 := hev_Q 1 0; have e01 := hev_Q 0 1
    have e20 := hev_Q 2 0; have e11 := hev_Q 1 1; have e21 := hev_Q 2 1
    have ha : Q.coeff (Multiaffine.squarefreeExponent {4, 5}) = 0 := by
      have h2 : (2 : K) * Q.coeff (Multiaffine.squarefreeExponent {4, 5}) = 0 := by linear_combination e20 - 2 * e10 + e00
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hb : Q.coeff (Multiaffine.squarefreeExponent {4}) + Q.coeff (Multiaffine.squarefreeExponent {5}) = 0 := by
      linear_combination e10 - e00 - ha
    have hc : Q.coeff (Multiaffine.squarefreeExponent {6}) = 0 := by linear_combination e01 - e00
    have hd : Q.coeff (Multiaffine.squarefreeExponent {4, 5, 6}) = 0 := by
      have h2 : (2 : K) * Q.coeff (Multiaffine.squarefreeExponent {4, 5, 6}) = 0 := by
        linear_combination (e21 - e20) - 2 * (e11 - e10) + (e01 - e00)
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have he : Q.coeff (Multiaffine.squarefreeExponent {4, 6}) + Q.coeff (Multiaffine.squarefreeExponent {5, 6}) = 0 := by
      linear_combination (e11 - e10) - (e01 - e00) - hd
    exact ⟨⟨hb, hc⟩, ⟨he, ha⟩⟩
  have hd_le : dQ' ≤ 3 := by
    obtain ⟨m₀, hm₀⟩ := Finset.nonempty_of_ne_empty (MvPolynomial.support_eq_empty.not.mpr hQ0)
    have h4 := (degreeOf_eq_sup 4 Q ▸ Finset.le_sup hm₀).trans (hQMA 4)
    have h5 := (degreeOf_eq_sup 5 Q ▸ Finset.le_sup hm₀).trans (hQMA 5)
    have h6 := (degreeOf_eq_sup 6 Q ▸ Finset.le_sup hm₀).trans (hQMA 6)
    have := hQhom m₀ hm₀; omega
  have hcoeff_card : ∀ S : Finset (Fin 8), S ⊆ {4, 5, 6} → S.card ≠ dQ' →
      Q.coeff (Multiaffine.squarefreeExponent S) = 0 := fun S hS hne ↦ by
    by_contra hnz
    have h := hQhom _ (mem_support_iff.mpr hnz)
    have hpow : S ∈ ({4, 5, 6} : Finset (Fin 8)).powerset := mem_powerset.mpr hS
    rw [hp] at hpow; simp only [Finset.mem_insert, Finset.mem_singleton] at hpow
    rcases hpow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp [Multiaffine.squarefreeExponent] at h hne; omega)
  have hd_cases : dQ' = 0 ∨ dQ' = 1 ∨ dQ' = 2 ∨ dQ' = 3 := by omega
  rcases hd_cases with rfl | rfl | rfl | rfl
  · exfalso; have h := hcoeff_phi1 0 0
    rw [hcoeff_card {4} (by decide) (by decide), hcoeff_card {5} (by decide) (by decide),
      hcoeff_card {6} (by decide) (by decide), hcoeff_card {4, 5} (by decide) (by decide),
      hcoeff_card {4, 6} (by decide) (by decide), hcoeff_card {5, 6} (by decide) (by decide),
      hcoeff_card {4, 5, 6} (by decide) (by decide)] at hQ_exp
    rw [hQ_exp] at h; simp at h
    rw [h] at hQ_exp; simp only [map_zero, zero_mul, add_zero] at hQ_exp
    exact hQ0 hQ_exp
  · have h5 : Q.coeff (Multiaffine.squarefreeExponent {5}) = -Q.coeff (Multiaffine.squarefreeExponent {4}) := by
      linear_combination hd1.1.1
    have hQ1 : Q = C (Q.coeff (Multiaffine.squarefreeExponent {4})) * (X 4 - X 5) := by
      conv_lhs => rw [hQ_exp]
      rw [hcoeff_card ∅ (by decide) (by decide), hcoeff_card {4, 5} (by decide) (by decide),
        hcoeff_card {4, 6} (by decide) (by decide), hcoeff_card {5, 6} (by decide) (by decide),
        hcoeff_card {4, 5, 6} (by decide) (by decide), hd1.1.2, h5, map_neg]
      simp only [map_zero, zero_mul, add_zero, zero_add]; ring
    exact ⟨_, fun h0 ↦ hQ0 (by rw [hQ1, h0, map_zero, zero_mul]), Or.inl hQ1⟩
  · have h56 : Q.coeff (Multiaffine.squarefreeExponent {5, 6}) = -Q.coeff (Multiaffine.squarefreeExponent {4, 6}) := by
      linear_combination hd1.2.1
    have hQ2 : Q = C (Q.coeff (Multiaffine.squarefreeExponent {4, 6})) * (X 4 - X 5) * X 6 := by
      conv_lhs => rw [hQ_exp]
      rw [hcoeff_card ∅ (by decide) (by decide), hcoeff_card {4} (by decide) (by decide),
        hcoeff_card {5} (by decide) (by decide), hcoeff_card {6} (by decide) (by decide),
        hcoeff_card {4, 5, 6} (by decide) (by decide), hd1.2.2, h56, map_neg]
      simp only [map_zero, zero_mul, add_zero, zero_add]; ring
    exact ⟨_, fun h0 ↦ hQ0 (by rw [hQ2, h0, map_zero, zero_mul, zero_mul]), Or.inr hQ2⟩
  · exfalso; have h := hcoeff_phi1 1 1
    rw [hcoeff_card ∅ (by decide) (by decide), hcoeff_card {4} (by decide) (by decide),
      hcoeff_card {5} (by decide) (by decide), hcoeff_card {6} (by decide) (by decide),
      hcoeff_card {4, 5} (by decide) (by decide), hcoeff_card {4, 6} (by decide) (by decide),
      hcoeff_card {5, 6} (by decide) (by decide)] at hQ_exp
    rw [hQ_exp] at h; simp at h
    rw [h] at hQ_exp; simp only [map_zero, zero_mul, add_zero] at hQ_exp
    exact hQ0 hQ_exp

set_option maxHeartbeats 2400000 in
theorem mul_mul_PQ_mon [CharZero K] {P_e Q_e : MvPolynomial (Fin 8) K}
    (hPe_MA : PolyMA P_e) (hQe_MA : PolyMA Q_e)
    (hPe_v : P_e.vars ⊆ {4, 5, 6}) (hQe_v : Q_e.vars ⊆ {4, 5, 6})
    (hPe_ne : P_e ≠ 0) (hQe_ne : Q_e ≠ 0) (hRP_e : IsRelPrime P_e Q_e)
    (dP dQ : ℕ) (hdP_le : dP ≤ 3) (hdQ_le : dQ ≤ 3)
    (hP_hom : ∀ m ∈ P_e.support, m 4 + m 5 + m 6 = dP)
    (hQ_hom : ∀ m ∈ Q_e.support, m 4 + m 5 + m 6 = dQ)
    (hR_rn_ne : ∀ u : Fin 4, toRat (rename (oddCubeMap ⟨4 + u.val, by omega⟩) (P_e * Q_e)) ≠ 0)
    (heq_c : (pderiv 4 (rename (oddCubeMap ⟨4 + (0 : Fin 4).val, by omega⟩) (P_e * Q_e)) *
        rename (oddCubeMap ⟨4 + (1 : Fin 4).val, by omega⟩) (P_e * Q_e) -
      rename (oddCubeMap ⟨4 + (0 : Fin 4).val, by omega⟩) (P_e * Q_e) *
        pderiv 4 (rename (oddCubeMap ⟨4 + (1 : Fin 4).val, by omega⟩) (P_e * Q_e))) *
        rename (oddCubeMap ⟨4 + (2 : Fin 4).val, by omega⟩) (P_e * Q_e) +
      (pderiv 5 (rename (oddCubeMap ⟨4 + (0 : Fin 4).val, by omega⟩) (P_e * Q_e)) *
        rename (oddCubeMap ⟨4 + (1 : Fin 4).val, by omega⟩) (P_e * Q_e) -
      rename (oddCubeMap ⟨4 + (0 : Fin 4).val, by omega⟩) (P_e * Q_e) *
        pderiv 5 (rename (oddCubeMap ⟨4 + (1 : Fin 4).val, by omega⟩) (P_e * Q_e))) *
        rename (oddCubeMap ⟨4 + (3 : Fin 4).val, by omega⟩) (P_e * Q_e) = 0)
    (heq_a : (pderiv 6 (rename (oddCubeMap ⟨4 + (2 : Fin 4).val, by omega⟩) (P_e * Q_e)) *
        rename (oddCubeMap ⟨4 + (3 : Fin 4).val, by omega⟩) (P_e * Q_e) -
      rename (oddCubeMap ⟨4 + (2 : Fin 4).val, by omega⟩) (P_e * Q_e) *
        pderiv 6 (rename (oddCubeMap ⟨4 + (3 : Fin 4).val, by omega⟩) (P_e * Q_e))) *
        rename (oddCubeMap ⟨4 + (0 : Fin 4).val, by omega⟩) (P_e * Q_e) +
      (pderiv 7 (rename (oddCubeMap ⟨4 + (2 : Fin 4).val, by omega⟩) (P_e * Q_e)) *
        rename (oddCubeMap ⟨4 + (3 : Fin 4).val, by omega⟩) (P_e * Q_e) -
      rename (oddCubeMap ⟨4 + (2 : Fin 4).val, by omega⟩) (P_e * Q_e) *
        pderiv 7 (rename (oddCubeMap ⟨4 + (3 : Fin 4).val, by omega⟩) (P_e * Q_e))) *
        rename (oddCubeMap ⟨4 + (1 : Fin 4).val, by omega⟩) (P_e * Q_e) = 0) :
    (∃ (α : K) (S_P : Finset (Fin 8)), α ≠ 0 ∧ S_P ⊆ {4, 5, 6} ∧ P_e = C α * ∏ v ∈ S_P, X v) ∧
    (∃ (β : K) (S_Q : Finset (Fin 8)), β ≠ 0 ∧ S_Q ⊆ {4, 5, 6} ∧ Q_e = C β * ∏ v ∈ S_Q, X v) := by
  let rn : Fin 4 → MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 8) K :=
    fun u ↦ rename (oddCubeMap ⟨4 + u.val, by omega⟩)
  let R : MvPolynomial (Fin 8) K := P_e * Q_e
  have hR_ne : R ≠ 0 := mul_ne_zero hPe_ne hQe_ne
  have hR_v : R.vars ⊆ {4, 5, 6} := by
    classical exact (vars_mul P_e Q_e).trans (union_subset hPe_v hQe_v)
  -- Step 5: Diagonal monomials from `heq_c` (`X 5 := X 4`) and `heq_a` (`X 7 := X 6`)!
  have hR_hom : ∀ m ∈ R.support, m 4 + m 5 + m 6 = dP + dQ := fun m hm ↦ by
    rw [mem_support_iff, MvPolynomial.coeff_mul] at hm
    obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have ha := hP_hom a (mem_support_iff.mpr (left_ne_zero_of_mul hne))
    have hb := hQ_hom b (mem_support_iff.mpr (right_ne_zero_of_mul hne))
    have hm_eq := Finset.mem_antidiagonal.mp hab
    rw [← hm_eq]; simp only [Finsupp.add_apply]; omega
  -- Helper: if `g` is homogeneous of degree `d` in `{a, b}` and satisfies
  -- `pderiv a g * rename (Equiv.swap b c) g = g * pderiv a (rename (Equiv.swap b c) g)` (with `a, b, c` distinct),
  -- then `g` has at most ONE nonzero monomial (`∀ m₁ m₂ ∈ g.support, m₁ = m₂`)!
  have hhom_wronsk_mon : ∀ (a b c : Fin 8) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (d : ℕ)
      (g : MvPolynomial (Fin 8) K), g.vars ⊆ {a, b} → (∀ m ∈ g.support, m a + m b = d) →
      pderiv a g * rename (Equiv.swap b c) g = g * pderiv a (rename (Equiv.swap b c) g) →
      ∀ m₁ ∈ g.support, ∀ m₂ ∈ g.support, m₁ = m₂ := by
    intro a b c hab hac hbc d g hgv hghom hW m₁ hm₁ m₂ hm₂
    let e : Fin 8 ≃ Fin 8 := Equiv.swap b c
    have he_a : e a = a := Equiv.swap_apply_of_ne_of_ne hab hac
    have he_b : e b = c := Equiv.swap_apply_left b c
    have he_c : e c = b := Equiv.swap_apply_right b c
    have hsupp_ab : ∀ m ∈ g.support, m = Finsupp.single a (m a) + Finsupp.single b (m b) := fun m hm ↦ by
      ext v; simp only [Finsupp.add_apply, Finsupp.single_apply]
      by_cases hva : v = a
      · subst hva; simp [hab.symm]
      · by_cases hvb : v = b
        · subst hvb; simp [hab]
        · simp only [ite_eq_right (Ne.symm hva), ite_eq_right (Ne.symm hvb), add_zero]
          by_contra hmv
          have hv := hgv ((mem_vars_iff_mem_support v).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hmv⟩)
          simp at hv; tauto
    have hcoeff_e : ∀ (f : MvPolynomial (Fin 8) K) (n : Fin 8 →₀ ℕ),
        (rename e f).coeff n = f.coeff (Finsupp.equivMapDomain e.symm n) := by
      intro f n
      have h1 : n = Finsupp.mapDomain (e : Fin 8 → Fin 8) (Finsupp.equivMapDomain e.symm n) := by
        rw [← Finsupp.equivMapDomain_eq_mapDomain]
        ext v; rw [Finsupp.equivMapDomain_apply, Finsupp.equivMapDomain_apply]; simp
      conv_lhs => rw [h1]
      rw [MvPolynomial.coeff_rename_mapDomain _ e.injective]
    have hpd_e : pderiv a (rename e g) = rename e (pderiv a g) := by
      have h := pderiv_rename_of_injOn (fun x _ y _ hxy ↦ e.injective hxy) (Finset.subset_univ g.vars) a
      rw [Finset.sum_eq_single a (fun x _ hxa ↦ ite_eq_right_iff.mpr fun hx ↦ absurd (e.injective (hx.trans he_a.symm)) hxa)
        (fun ha ↦ absurd (Finset.mem_univ a) ha)] at h
      simpa [he_a] using h
    by_contra hne
    have hma_ne : m₁ a ≠ m₂ a := fun ha_eq ↦ hne (by
      have hb_eq : m₁ b = m₂ b := by have := hghom m₁ hm₁; have := hghom m₂ hm₂; omega
      rw [hsupp_ab m₁ hm₁, hsupp_ab m₂ hm₂, ha_eq, hb_eq])
    -- Pick target monomial `m = single a (m₁ a + m₂ a - 1) + single b (m₁ b) + single c (m₂ b)` (note `m₁ a + m₂ a ≥ 1`)!
    let m : Fin 8 →₀ ℕ := Finsupp.single a (m₁ a + m₂ a - 1) + Finsupp.single b (m₁ b) + Finsupp.single c (m₂ b)
    have hsum_pos : 1 ≤ m₁ a + m₂ a := by omega
    have hmb : m b = m₁ b := by simp [m, hab, hbc.symm]
    have hmc : m c = m₂ b := by simp [m, hac, hbc]
    have hma : m a = m₁ a + m₂ a - 1 := by simp [m, hab.symm, hac.symm]
    have hmv_other : ∀ v, v ≠ a → v ≠ b → v ≠ c → m v = 0 := fun v hva hvb hvc ↦ by
      simp [m, hva.symm, hvb.symm, hvc.symm]
    have hW_m := congrArg (fun R : MvPolynomial (Fin 8) K ↦ R.coeff m) hW
    rw [hpd_e, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul] at hW_m
    -- Compute LHS sum: only `(p, q)` with `p = m₁ - single a 1` (when `m₁ a ≥ 1`) and `q = equivMapDomain e m₂` can be nonzero!
    have hLHS : (∑ x ∈ Finset.antidiagonal m, (pderiv a g).coeff x.1 * (rename e g).coeff x.2) =
        (m₁ a : K) * g.coeff m₁ * g.coeff m₂ := by
      have hvanish : ∀ x ∈ Finset.antidiagonal m,
          (pderiv a g).coeff x.1 * (rename e g).coeff x.2 ≠ 0 →
          1 ≤ m₁ a ∧ x = (Finsupp.single a (m₁ a - 1) + Finsupp.single b (m₁ b),
            Finsupp.equivMapDomain e m₂) := by
        intro ⟨p, q⟩ hxpq hnz
        have hp_nz : (pderiv a g).coeff p ≠ 0 := left_ne_zero_of_mul hnz
        have hq_nz : (rename e g).coeff q ≠ 0 := right_ne_zero_of_mul hnz
        rw [coeff_pderiv] at hp_nz
        have hp1_mem : p + Finsupp.single a 1 ∈ g.support := mem_support_iff.mpr (left_ne_zero_of_mul hp_nz)
        rw [hcoeff_e] at hq_nz
        have hqe_mem : Finsupp.equivMapDomain e.symm q ∈ g.support := mem_support_iff.mpr hq_nz
        have hpq_eq : p + q = m := Finset.mem_antidiagonal.mp hxpq
        have hpc : p c = 0 := by
          have h1 := hsupp_ab _ hp1_mem
          have h2 := congrFun (congrArg DFunLike.coe h1) c
          simp only [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right hac, ite_eq_right hbc] at h2
          omega
        have hqb : q b = 0 := by
          have h1 := hsupp_ab _ hqe_mem
          have h2 := congrFun (congrArg DFunLike.coe h1) c
          have h3 : (Finsupp.equivMapDomain e.symm q) c = q b := by
            rw [Finsupp.equivMapDomain_apply]; simp [e, Equiv.swap_apply_right]
          simp only [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right hac, ite_eq_right hbc] at h2
          omega
        have hpb : p b = m₁ b := by
          have := congrFun (congrArg DFunLike.coe hpq_eq) b; simp only [Finsupp.add_apply] at this; omega
        have hqc : q c = m₂ b := by
          have := congrFun (congrArg DFunLike.coe hpq_eq) c; simp only [Finsupp.add_apply] at this; omega
        have hpa : p a + 1 = m₁ a := by
          have h1 := hghom _ hp1_mem; have h2 := hghom _ hm₁
          simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hab.symm, add_zero] at h1
          omega
        have hqa : q a = m₂ a := by
          have h1 := hghom _ hqe_mem; have h2 := hghom _ hm₂
          have ha_e : (Finsupp.equivMapDomain e.symm q) a = q a := by
            rw [Finsupp.equivMapDomain_apply]; simp [e, Equiv.swap_apply_of_ne_of_ne hab hac]
          have hb_e : (Finsupp.equivMapDomain e.symm q) b = q c := by
            rw [Finsupp.equivMapDomain_apply]; simp [e, Equiv.swap_apply_left]
          omega
        refine ⟨by omega, Prod.ext ?_ ?_⟩
        · ext v
          have h1 := congrFun (congrArg DFunLike.coe (hsupp_ab _ hp1_mem)) v
          simp only [Finsupp.add_apply, Finsupp.single_apply] at h1 ⊢
          by_cases hva : v = a
          · rw [hva]; simp [hab.symm]; omega
          · by_cases hvb : v = b
            · rw [hvb]; simp [hab, hpb]
            · simp only [ite_eq_right (Ne.symm hva), ite_eq_right (Ne.symm hvb), add_zero] at h1 ⊢; exact h1
        · have hqe_eq : Finsupp.equivMapDomain e.symm q = m₂ := by
            rw [hsupp_ab _ hqe_mem, hsupp_ab m₂ hm₂]
            have ha_e : (Finsupp.equivMapDomain e.symm q) a = m₂ a := by
              rw [Finsupp.equivMapDomain_apply]; simp [e, Equiv.swap_apply_of_ne_of_ne hab hac, hqa]
            have hb_e : (Finsupp.equivMapDomain e.symm q) b = m₂ b := by
              rw [Finsupp.equivMapDomain_apply]; simp [e, Equiv.swap_apply_left, hqc]
            rw [ha_e, hb_e]
          rw [← hqe_eq]; ext v; rw [Finsupp.equivMapDomain_apply, Finsupp.equivMapDomain_apply]; simp
      by_cases hm1a : m₁ a = 0
      · rw [hm1a, Nat.cast_zero, zero_mul, zero_mul]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        by_contra hnz; exact absurd (hvanish x hx hnz).1 (by omega)
      · let x₀ : (Fin 8 →₀ ℕ) × (Fin 8 →₀ ℕ) :=
          (Finsupp.single a (m₁ a - 1) + Finsupp.single b (m₁ b), Finsupp.equivMapDomain e m₂)
        have hx₀_mem : x₀ ∈ Finset.antidiagonal m := by
          rw [Finset.mem_antidiagonal]; ext v
          have hm2s := hsupp_ab m₂ hm₂
          simp only [x₀, m, Finsupp.add_apply, Finsupp.single_apply]
          rw [Finsupp.equivMapDomain_apply]
          by_cases hva : v = a
          · rw [hva]; simp [e, Equiv.swap_apply_of_ne_of_ne hab hac, hab.symm, hac.symm]; omega
          · by_cases hvb : v = b
            · rw [hvb]
              have hm2c : m₂ c = 0 := by
                have := congrFun (congrArg DFunLike.coe hm2s) c
                simp [hac.symm, hbc.symm] at this; exact this
              simp [e, Equiv.swap_apply_left, hab, hbc.symm, hm2c]
            · by_cases hvc : v = c
              · rw [hvc]; simp [e, Equiv.swap_apply_right, hac, hbc]
              · have hm2v : m₂ v = 0 := by
                  have := congrFun (congrArg DFunLike.coe hm2s) v
                  simp [hva, hvb] at this; exact this
                simp [e, Equiv.swap_apply_of_ne_of_ne hvb hvc, Ne.symm hva, Ne.symm hvb, Ne.symm hvc, hm2v]
        rw [Finset.sum_eq_single x₀
          (fun x hx hne ↦ by by_contra hnz; exact hne (hvanish x hx hnz).2)
          (fun h ↦ absurd hx₀_mem h)]
        rw [coeff_pderiv, hcoeff_e]
        have hx1_eq : x₀.1 + Finsupp.single a 1 = m₁ := by
          rw [hsupp_ab m₁ hm₁]; ext v
          simp only [x₀, Finsupp.add_apply, Finsupp.single_apply]
          by_cases hva : v = a
          · rw [hva]; simp [hab.symm]; omega
          · by_cases hvb : v = b
            · rw [hvb]; simp [hab]
            · simp [Ne.symm hva, Ne.symm hvb]
        have hx1_a : x₀.1 a + 1 = m₁ a := by
          simp only [x₀, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hab, add_zero]; omega
        have hx2_eq : Finsupp.equivMapDomain e.symm x₀.2 = m₂ := by
          ext v; simp only [x₀]; rw [Finsupp.equivMapDomain_apply, Finsupp.equivMapDomain_apply]; simp
        rw [hx1_eq, ← hx1_a, hx2_eq]; push_cast; ring
    -- Symmetrically, RHS sum = `(m₂ a : K) * g.coeff m₁ * g.coeff m₂`!
    have hRHS : (∑ x ∈ Finset.antidiagonal m, g.coeff x.1 * (rename e (pderiv a g)).coeff x.2) =
        (m₂ a : K) * g.coeff m₁ * g.coeff m₂ := by
      have hvanish : ∀ x ∈ Finset.antidiagonal m,
          g.coeff x.1 * (rename e (pderiv a g)).coeff x.2 ≠ 0 →
          1 ≤ m₂ a ∧ x = (m₁, Finsupp.equivMapDomain e (Finsupp.single a (m₂ a - 1) + Finsupp.single b (m₂ b))) := by
        intro ⟨p, q⟩ hxpq hnz
        have hp_nz : g.coeff p ≠ 0 := left_ne_zero_of_mul hnz
        have hq_nz : (rename e (pderiv a g)).coeff q ≠ 0 := right_ne_zero_of_mul hnz
        have hp_mem : p ∈ g.support := mem_support_iff.mpr hp_nz
        rw [hcoeff_e (pderiv a g) q, coeff_pderiv] at hq_nz
        have hq1_mem : Finsupp.equivMapDomain e.symm q + Finsupp.single a 1 ∈ g.support :=
          mem_support_iff.mpr (left_ne_zero_of_mul hq_nz)
        have hpq_eq : p + q = m := Finset.mem_antidiagonal.mp hxpq
        have hpc : p c = 0 := by
          have := congrFun (congrArg DFunLike.coe (hsupp_ab p hp_mem)) c
          simp [hac.symm, hbc.symm] at this; exact this
        have hqb : q b = 0 := by
          have h1 := congrFun (congrArg DFunLike.coe (hsupp_ab _ hq1_mem)) c
          have h3 : (Finsupp.equivMapDomain e.symm q) c = q b := by
            rw [Finsupp.equivMapDomain_apply]; simp [e, Equiv.swap_apply_right]
          simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hac.symm, Finsupp.single_eq_of_ne hbc.symm, add_zero] at h1; omega
        have hpb : p b = m₁ b := by
          have := congrFun (congrArg DFunLike.coe hpq_eq) b; simp only [Finsupp.add_apply] at this; omega
        have hqc : q c = m₂ b := by
          have := congrFun (congrArg DFunLike.coe hpq_eq) c; simp only [Finsupp.add_apply] at this; omega
        have hpa : p a = m₁ a := by have := hghom p hp_mem; have := hghom m₁ hm₁; omega
        have hqa : q a + 1 = m₂ a := by
          have h1 := hghom _ hq1_mem; have h2 := hghom m₂ hm₂
          have ha_e : (Finsupp.equivMapDomain e.symm q) a = q a := by
            rw [Finsupp.equivMapDomain_apply]; simp [e, Equiv.swap_apply_of_ne_of_ne hab hac]
          have hb_e : (Finsupp.equivMapDomain e.symm q) b = q c := by
            rw [Finsupp.equivMapDomain_apply]; simp [e, Equiv.swap_apply_left]
          simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hab.symm, add_zero] at h1; omega
        refine ⟨by omega, Prod.ext ?_ ?_⟩
        · rw [hsupp_ab p hp_mem, hsupp_ab m₁ hm₁, hpa, hpb]
        · have hqe_eq : Finsupp.equivMapDomain e.symm q = Finsupp.single a (m₂ a - 1) + Finsupp.single b (m₂ b) := by
            ext v
            have h1 := congrFun (congrArg DFunLike.coe (hsupp_ab _ hq1_mem)) v
            simp only [Finsupp.add_apply, Finsupp.single_apply] at h1 ⊢
            by_cases hva : v = a
            · rw [hva]
              have ha_e : (Finsupp.equivMapDomain e.symm q) a = q a := by
                rw [Finsupp.equivMapDomain_apply]; simp [e, Equiv.swap_apply_of_ne_of_ne hab hac]
              simp [hab.symm, ha_e]; omega
            · by_cases hvb : v = b
              · rw [hvb]
                have hb_e : (Finsupp.equivMapDomain e.symm q) b = q c := by
                  rw [Finsupp.equivMapDomain_apply]; simp [e, Equiv.swap_apply_left]
                simp [hab, hb_e, hqc]
              · simp only [ite_eq_right (Ne.symm hva), ite_eq_right (Ne.symm hvb), add_zero] at h1 ⊢; exact h1
          rw [← hqe_eq]; ext v; rw [Finsupp.equivMapDomain_apply, Finsupp.equivMapDomain_apply]; simp
      by_cases hm2a : m₂ a = 0
      · rw [hm2a, Nat.cast_zero, zero_mul, zero_mul]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        by_contra hnz; exact absurd (hvanish x hx hnz).1 (by omega)
      · let x₀ : (Fin 8 →₀ ℕ) × (Fin 8 →₀ ℕ) :=
          (m₁, Finsupp.equivMapDomain e (Finsupp.single a (m₂ a - 1) + Finsupp.single b (m₂ b)))
        have hx₀_mem : x₀ ∈ Finset.antidiagonal m := by
          rw [Finset.mem_antidiagonal]; ext v
          have hm1s := hsupp_ab m₁ hm₁
          simp only [x₀, m, Finsupp.add_apply, Finsupp.single_apply]
          rw [Finsupp.equivMapDomain_apply]
          by_cases hva : v = a
          · rw [hva]; simp [e, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hab hac, hab, hab.symm, hac.symm]; omega
          · by_cases hvb : v = b
            · rw [hvb]; simp [e, Equiv.symm_swap, Equiv.swap_apply_left, hab, hac.symm, hbc.symm]
            · by_cases hvc : v = c
              · rw [hvc]
                have hm1c : m₁ c = 0 := by
                  have := congrFun (congrArg DFunLike.coe hm1s) c; simp [hac.symm, hbc.symm] at this; exact this
                simp [e, Equiv.symm_swap, Equiv.swap_apply_right, hab.symm, hac, hbc, hm1c]
              · have hm1v : m₁ v = 0 := by
                  have := congrFun (congrArg DFunLike.coe hm1s) v
                  simp [hva, hvb] at this; exact this
                simp [e, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hvb hvc, hva, Ne.symm hva, hvb, Ne.symm hvb, Ne.symm hvc, hm1v]
        rw [Finset.sum_eq_single x₀
          (fun x hx hne ↦ by by_contra hnz; exact hne (hvanish x hx hnz).2)
          (fun h ↦ absurd hx₀_mem h)]
        rw [hcoeff_e (pderiv a g) x₀.2, coeff_pderiv]
        have hx2_e : Finsupp.equivMapDomain e.symm x₀.2 = Finsupp.single a (m₂ a - 1) + Finsupp.single b (m₂ b) := by
          ext v; simp only [x₀]; rw [Finsupp.equivMapDomain_apply, Finsupp.equivMapDomain_apply]; simp
        rw [hx2_e]
        have hx2_eq : Finsupp.single a (m₂ a - 1) + Finsupp.single b (m₂ b) + Finsupp.single a 1 = m₂ := by
          rw [hsupp_ab m₂ hm₂]; ext v; simp only [Finsupp.add_apply, Finsupp.single_apply]
          by_cases hva : v = a
          · rw [hva]; simp [hab.symm]; omega
          · by_cases hvb : v = b
            · rw [hvb]; simp [hab]
            · simp [Ne.symm hva, Ne.symm hvb]
        have hx2_a : (Finsupp.single a (m₂ a - 1) + Finsupp.single b (m₂ b)) a + 1 = m₂ a := by
          simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hab, add_zero]; omega
        have hx2_a' : ((Finsupp.single a (m₂ a - 1) + Finsupp.single b (m₂ b)) a : K) + 1 = (m₂ a : K) := by
          exact_mod_cast hx2_a
        dsimp only [x₀]
        rw [hx2_eq, hx2_a']; ring
    rw [hLHS, hRHS] at hW_m
    have hdiff : ((m₁ a : K) - (m₂ a : K)) * (g.coeff m₁ * g.coeff m₂) = 0 := by linear_combination hW_m
    have hne_c : (m₁ a : K) - (m₂ a : K) ≠ 0 := sub_ne_zero.mpr (fun h ↦ hma_ne (Nat.cast_injective h))
    exact mul_ne_zero (mem_support_iff.mp hm₁) (mem_support_iff.mp hm₂) ((mul_eq_zero.mp hdiff).resolve_left hne_c)
  -- Apply `hhom_wronsk_mon` to `R(X 4, X 4, X 6)` (from `heq_c`) and `R(X 4, X 6, X 6)` (from `heq_a`)!
  let φ1 : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 8) K :=
    aeval (fun i : Fin 8 ↦ if i = 5 then (X 4 : MvPolynomial (Fin 8) K) else X i)
  let φ2 : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 8) K :=
    aeval (fun i : Fin 8 ↦ if i = 7 then (X 6 : MvPolynomial (Fin 8) K) else X i)
  have hφ1_R_mon : ∀ m₁ ∈ (φ1 R).support, ∀ m₂ ∈ (φ1 R).support, m₁ = m₂ := by
    have h1 := congrArg φ1 heq_c
    have hmatch23 : φ1 (rn 3 R) = rn 2 R := by
      simp only [φ1, rn, aeval_rename]
      rw [rename_eq_aeval]
      refine aeval_congr_vars fun s hs ↦ ?_
      have : s = 4 ∨ s = 5 ∨ s = 6 := by have := hR_v hs; simp at this; tauto
      simp only [Function.comp_apply, oddCubeMap, oddCubeSlot]
      rcases this with rfl | rfl | rfl <;> simp
    have hfix2 : φ1 (rn 2 R) = rn 2 R := by
      simp only [φ1, rn, aeval_rename]
      rw [rename_eq_aeval]
      refine aeval_congr_vars fun s hs ↦ ?_
      have : s = 4 ∨ s = 5 ∨ s = 6 := by have := hR_v hs; simp at this; tauto
      simp only [Function.comp_apply, oddCubeMap, oddCubeSlot]
      rcases this with rfl | rfl | rfl <;> simp
    have h0_eq : φ1 (rn 0 R) = φ1 R := by
      simp only [φ1, rn, aeval_rename]
      refine aeval_congr_vars fun s hs ↦ ?_
      have : s = 4 ∨ s = 5 ∨ s = 6 := by have := hR_v hs; simp at this; tauto
      simp only [Function.comp_apply, oddCubeMap, oddCubeSlot]
      rcases this with rfl | rfl | rfl <;> simp
    have h1_eq : φ1 (rn 1 R) = rename (Equiv.swap (6 : Fin 8) 7) (φ1 R) := by
      simp only [φ1, rn, aeval_rename]
      rw [rename_aeval_eq]
      refine aeval_congr_vars fun s hs ↦ ?_
      have : s = 4 ∨ s = 5 ∨ s = 6 := by have := hR_v hs; simp at this; tauto
      simp only [Function.comp_apply]
      rcases this with rfl | rfl | rfl <;> simp [oddCubeMap, oddCubeSlot, Equiv.swap_apply_def]
    have hpd_φ1 : ∀ (u : Fin 4) (hu : u = 0 ∨ u = 1),
        φ1 (pderiv 4 (rn u R) + pderiv 5 (rn u R)) = pderiv 4 (φ1 (rn u R)) := fun u hu ↦ by
      have hch : ∀ Q : MvPolynomial (Fin 8) K, φ1 (pderiv 4 Q + pderiv 5 Q) = pderiv 4 (φ1 Q) := fun Q ↦ by
        induction Q using MvPolynomial.induction_on with
        | C c => simp [φ1]
        | add p q hp hq => simp only [map_add] at hp hq ⊢; linear_combination hp + hq
        | mul_X p v hp =>
          simp only [map_add, map_mul, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_apply,
            φ1, aeval_X] at hp ⊢
          by_cases hv4 : v = 4
          · subst hv4; simp only [↓reduceIte, show (4 : Fin 8) ≠ 5 by decide, map_one, map_zero,
              pderiv_X, Pi.single_eq_same, mul_zero, mul_one]
            linear_combination X 4 * hp
          · by_cases hv5 : v = 5
            · subst hv5; simp only [↓reduceIte, show (5 : Fin 8) ≠ 4 by decide, map_one, map_zero,
                pderiv_X, Pi.single_eq_same, mul_zero, mul_one]
              linear_combination X 4 * hp
            · simp only [ite_eq_right hv4, ite_eq_right hv5, map_zero, pderiv_X, Pi.single_eq_of_ne hv4,
                mul_zero]
              linear_combination X v * hp
      exact hch (rn u R)
    simp only [map_add φ1, map_sub φ1, map_mul φ1, map_zero φ1] at h1
    change ((φ1 (pderiv 4 (rn 0 R)) * φ1 (rn 1 R) - φ1 (rn 0 R) * φ1 (pderiv 4 (rn 1 R))) * φ1 (rn 2 R) +
        (φ1 (pderiv 5 (rn 0 R)) * φ1 (rn 1 R) - φ1 (rn 0 R) * φ1 (pderiv 5 (rn 1 R))) * φ1 (rn 3 R)) = 0 at h1
    rw [hmatch23, hfix2] at h1
    have hfac : rn 2 R * (φ1 (pderiv 4 (rn 0 R) + pderiv 5 (rn 0 R)) * φ1 (rn 1 R) -
        φ1 (rn 0 R) * φ1 (pderiv 4 (rn 1 R) + pderiv 5 (rn 1 R))) = 0 := by
      rw [map_add φ1, map_add φ1]; linear_combination h1
    have hW : pderiv 4 (φ1 R) * rename (Equiv.swap (6 : Fin 8) 7) (φ1 R) =
        φ1 R * pderiv 4 (rename (Equiv.swap (6 : Fin 8) 7) (φ1 R)) := by
      have h0 := (mul_eq_zero.mp hfac).resolve_left (toRat_ne_zero_iff.mp (hR_rn_ne 2))
      rw [hpd_φ1 0 (Or.inl rfl), hpd_φ1 1 (Or.inr rfl), h0_eq, h1_eq] at h0
      linear_combination h0
    have hφ1_v : (φ1 R).vars ⊆ {4, 6} := by
      intro v hv; obtain ⟨s, hs, hvs⟩ := mem_vars_aeval hv
      have : s = 4 ∨ s = 5 ∨ s = 6 := by have := hR_v hs; simp at this; tauto
      rcases this with rfl | rfl | rfl <;> simp [] at hvs <;> subst hvs <;> decide
    have hφ1_hom : ∀ m ∈ (φ1 R).support, m 4 + m 6 = dP + dQ := by
      intro m hm
      -- `φ1` maps `X 4 ↦ X 4`, `X 5 ↦ X 4`, `X 6 ↦ X 6`, preserving `m 4 + m 5 + m 6`!
      rw [mem_support_iff] at hm
      have hsum_eq : φ1 R = ∑ n ∈ R.support, C (R.coeff n) * X 4 ^ (n 4 + n 5) * X 6 ^ (n 6) := by
        conv_lhs => rw [R.as_sum]
        rw [map_sum]; refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [monomial_eq, map_mul, aeval_C, MvPolynomial.algebraMap_eq, map_finsuppProd]
        have hsub : n.support ⊆ ({4, 5, 6} : Finset (Fin 8)) := fun v hv ↦
          hR_v ((mem_vars_iff_mem_support v).mpr ⟨n, hn, hv⟩)
        rw [Finsupp.prod_of_support_subset _ hsub (fun a b ↦ φ1 (X a ^ b)) (fun _ _ ↦ by simp)]
        simp [φ1, Finset.prod_insert, pow_add, mul_assoc]
      rw [hsum_eq, coeff_sum] at hm
      obtain ⟨n, hn, hcn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      have hmon : (C (R.coeff n) * X 4 ^ (n 4 + n 5) * X 6 ^ (n 6) : MvPolynomial (Fin 8) K) =
          monomial (Finsupp.single 4 (n 4 + n 5) + Finsupp.single 6 (n 6)) (R.coeff n) := by
        rw [X_pow_eq_monomial, X_pow_eq_monomial, mul_assoc, monomial_mul_monomial, one_mul, C_mul_monomial, mul_one]
      rw [hmon, coeff_monomial] at hcn
      split_ifs at hcn with heq
      · rw [← heq]; simp only [Finsupp.add_apply, Finsupp.single_apply, show (6 : Fin 8) ≠ 4 by decide, show (4 : Fin 8) ≠ 6 by decide, ↓reduceIte, add_zero, zero_add]
        exact hR_hom n hn
      · exact absurd rfl hcn
    exact hhom_wronsk_mon 4 6 7 (by decide) (by decide) (by decide) (dP + dQ) (φ1 R) hφ1_v hφ1_hom hW
  have hφ2_R_mon : ∀ m₁ ∈ (φ2 (rn 2 R)).support, ∀ m₂ ∈ (φ2 (rn 2 R)).support, m₁ = m₂ := by
    have h1 := congrArg φ2 heq_a
    have hmatch01 : φ2 (rn 1 R) = rn 0 R := by
      simp only [φ2, rn, aeval_rename]
      rw [rename_eq_aeval]
      refine aeval_congr_vars fun s hs ↦ ?_
      have : s = 4 ∨ s = 5 ∨ s = 6 := by have := hR_v hs; simp at this; tauto
      rcases this with rfl | rfl | rfl <;> simp [oddCubeMap, oddCubeSlot]
    have hfix0 : φ2 (rn 0 R) = rn 0 R := by
      simp only [φ2, rn, aeval_rename]
      rw [rename_eq_aeval]
      refine aeval_congr_vars fun s hs ↦ ?_
      have : s = 4 ∨ s = 5 ∨ s = 6 := by have := hR_v hs; simp at this; tauto
      rcases this with rfl | rfl | rfl <;> simp [oddCubeMap, oddCubeSlot]
    have h3_eq : φ2 (rn 3 R) = rename (Equiv.swap (4 : Fin 8) 5) (φ2 (rn 2 R)) := by
      simp only [φ2, rn, aeval_rename]
      rw [rename_aeval_eq]
      refine aeval_congr_vars fun s hs ↦ ?_
      have : s = 4 ∨ s = 5 ∨ s = 6 := by have := hR_v hs; simp at this; tauto
      rcases this with rfl | rfl | rfl <;> simp [oddCubeMap, oddCubeSlot, Equiv.swap_apply_def]
    have hpd_φ2 : ∀ (u : Fin 4) (hu : u = 2 ∨ u = 3),
        φ2 (pderiv 6 (rn u R) + pderiv 7 (rn u R)) = pderiv 6 (φ2 (rn u R)) := fun u hu ↦ by
      have hch : ∀ Q : MvPolynomial (Fin 8) K, φ2 (pderiv 6 Q + pderiv 7 Q) = pderiv 6 (φ2 Q) := fun Q ↦ by
        induction Q using MvPolynomial.induction_on with
        | C c => simp [φ2]
        | add p q hp hq => simp only [map_add] at hp hq ⊢; linear_combination hp + hq
        | mul_X p v hp =>
          simp only [map_add, map_mul, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_apply,
            φ2, aeval_X] at hp ⊢
          by_cases hv6 : v = 6
          · subst hv6; simp only [↓reduceIte, show (6 : Fin 8) ≠ 7 by decide, map_one, map_zero,
              pderiv_X, Pi.single_eq_same, mul_zero, mul_one]
            linear_combination X 6 * hp
          · by_cases hv7 : v = 7
            · subst hv7; simp only [↓reduceIte, show (7 : Fin 8) ≠ 6 by decide, map_one, map_zero,
                pderiv_X, Pi.single_eq_same, mul_zero, mul_one]
              linear_combination X 6 * hp
            · simp only [ite_eq_right hv6, ite_eq_right hv7, map_zero, pderiv_X, Pi.single_eq_of_ne hv6,
                mul_zero]
              linear_combination X v * hp
      exact hch (rn u R)
    simp only [map_add φ2, map_sub φ2, map_mul φ2, map_zero φ2] at h1
    change ((φ2 (pderiv 6 (rn 2 R)) * φ2 (rn 3 R) - φ2 (rn 2 R) * φ2 (pderiv 6 (rn 3 R))) * φ2 (rn 0 R) +
        (φ2 (pderiv 7 (rn 2 R)) * φ2 (rn 3 R) - φ2 (rn 2 R) * φ2 (pderiv 7 (rn 3 R))) * φ2 (rn 1 R)) = 0 at h1
    rw [hmatch01, hfix0] at h1
    have hfac : rn 0 R * (φ2 (pderiv 6 (rn 2 R) + pderiv 7 (rn 2 R)) * φ2 (rn 3 R) -
        φ2 (rn 2 R) * φ2 (pderiv 6 (rn 3 R) + pderiv 7 (rn 3 R))) = 0 := by
      rw [map_add φ2, map_add φ2]; linear_combination h1
    have hW : pderiv 6 (φ2 (rn 2 R)) * rename (Equiv.swap (4 : Fin 8) 5) (φ2 (rn 2 R)) =
        φ2 (rn 2 R) * pderiv 6 (rename (Equiv.swap (4 : Fin 8) 5) (φ2 (rn 2 R))) := by
      have h0 := (mul_eq_zero.mp hfac).resolve_left (toRat_ne_zero_iff.mp (hR_rn_ne 0))
      rw [hpd_φ2 2 (Or.inl rfl), hpd_φ2 3 (Or.inr rfl), h3_eq] at h0
      linear_combination h0
    have hφ2_v : (φ2 (rn 2 R)).vars ⊆ {6, 4} := by
      intro v hv; obtain ⟨s, hs, hvs⟩ := mem_vars_aeval hv
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hs)
      have : t = 4 ∨ t = 5 ∨ t = 6 := by have := hR_v ht; simp at this; tauto
      rcases this with rfl | rfl | rfl <;> simp [oddCubeMap, oddCubeSlot] at hvs <;> subst hvs <;> decide
    have hφ2_hom : ∀ m ∈ (φ2 (rn 2 R)).support, m 6 + m 4 = dP + dQ := by
      intro m hm; rw [mem_support_iff] at hm
      have hsum_eq : φ2 (rn 2 R) = ∑ n ∈ R.support, C (R.coeff n) * X 4 ^ (n 4) * X 6 ^ (n 5 + n 6) := by
        conv_lhs => rw [R.as_sum]
        rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [monomial_eq, map_mul, map_mul, rename_C, aeval_C, MvPolynomial.algebraMap_eq,
          map_finsuppProd, map_finsuppProd]
        have hsub : n.support ⊆ ({4, 5, 6} : Finset (Fin 8)) := fun v hv ↦
          hR_v ((mem_vars_iff_mem_support v).mpr ⟨n, hn, hv⟩)
        rw [Finsupp.prod_of_support_subset _ hsub (fun a b ↦ φ2 ((rn 2) (X a ^ b))) (fun _ _ ↦ by simp)]
        simp [rn, φ2, oddCubeMap, oddCubeSlot, Finset.prod_insert, pow_add, mul_assoc]
      rw [hsum_eq, coeff_sum] at hm
      obtain ⟨n, hn, hcn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      have hmon : (C (R.coeff n) * X 4 ^ (n 4) * X 6 ^ (n 5 + n 6) : MvPolynomial (Fin 8) K) =
          monomial (Finsupp.single 4 (n 4) + Finsupp.single 6 (n 5 + n 6)) (R.coeff n) := by
        rw [X_pow_eq_monomial, X_pow_eq_monomial, mul_assoc, monomial_mul_monomial, one_mul, C_mul_monomial, mul_one]
      rw [hmon, coeff_monomial] at hcn
      split_ifs at hcn with heq
      · rw [← heq]; simp only [Finsupp.add_apply, Finsupp.single_apply, show (6 : Fin 8) ≠ 4 by decide, show (4 : Fin 8) ≠ 6 by decide, ↓reduceIte, add_zero, zero_add]
        have := hR_hom n hn; omega
      · exact absurd rfl hcn
    exact hhom_wronsk_mon 6 4 5 (by decide) (by decide) (by decide) (dP + dQ) (φ2 (rn 2 R)) hφ2_v hφ2_hom hW
  -- Step 6: Deduce BOTH `P_e` and `Q_e` are monomials!
  -- First, rule out `φ1 R = 0 ∨ φ2 (rn 2 R) = 0`, and then rule out `S₁, S₂` using `heq_c` at `(2, 1, 3, 5)`!
  have heval_c_zero : MvPolynomial.eval ![0, 0, 0, 0, (2 : K), 1, 3, 5]
      ((pderiv 4 (rn 0 R) * rn 1 R - rn 0 R * pderiv 4 (rn 1 R)) * rn 2 R +
       (pderiv 5 (rn 0 R) * rn 1 R - rn 0 R * pderiv 5 (rn 1 R)) * rn 3 R) = 0 := by
    rw [heq_c, map_zero]
  -- Helper: if `A * B` has `≤ 1` monomial in its support and `A * B ≠ 0`, then BOTH `A` and `B` have `≤ 1` monomial!
  -- (Because in `K[X_4, X_6]`, if `A` has two distinct monomials `a₁ < a₂` lex and `B` has `b_min ≤ b_max`,
  --  then `a₁ + b_min < a₂ + b_max` are BOTH in `(A * B).support`!)
  have hmul_single_supp : ∀ (A B : MvPolynomial (Fin 8) K), A * B ≠ 0 →
      (∀ m₁ ∈ (A * B).support, ∀ m₂ ∈ (A * B).support, m₁ = m₂) →
      (∀ m₁ ∈ A.support, ∀ m₂ ∈ A.support, m₁ = m₂) ∧
      (∀ m₁ ∈ B.support, ∀ m₂ ∈ B.support, m₁ = m₂) :=
    fun _ _ hAB hsing ↦ mul_single_supp_of_prod hAB hsing
  -- Helper: characterize homogeneous multi-affine `Q` in `{4, 5, 6}` with `φ1 Q = 0` or `φ2 (rn 2 Q) = 0`:
  have hφ1_zero_form : ∀ (Q : MvPolynomial (Fin 8) K) (dQ' : ℕ), PolyMA Q → Q.vars ⊆ {4, 5, 6} → Q ≠ 0 →
      (∀ m ∈ Q.support, m 4 + m 5 + m 6 = dQ') → φ1 Q = 0 →
      ∃ α : K, α ≠ 0 ∧ (Q = C α * (X 4 - X 5) ∨ Q = C α * (X 4 - X 5) * X 6) :=
    fun _ _ hQMA hQv hQ0 hQhom h0 ↦ phi1_zero_form hQMA hQv hQ0 hQhom h0
  have hφ2_zero_form : ∀ (Q : MvPolynomial (Fin 8) K) (dQ' : ℕ), PolyMA Q → Q.vars ⊆ {4, 5, 6} → Q ≠ 0 →
      (∀ m ∈ Q.support, m 4 + m 5 + m 6 = dQ') → φ2 (rn 2 Q) = 0 →
      ∃ α : K, α ≠ 0 ∧ (Q = C α * (X 5 - X 6) ∨ Q = C α * X 4 * (X 5 - X 6)) := by
    -- Exact symmetry via swapping `4 ↔ 6`!
    intro Q dQ' hQMA hQv hQ0 hQhom h0
    let σ46 : Fin 8 ≃ Fin 8 := Equiv.swap 4 6
    let Q' := rename σ46 Q
    have hcoeff_σ46 : ∀ m : Fin 8 →₀ ℕ, Q'.coeff m = Q.coeff (Finsupp.equivMapDomain σ46.symm m) := fun m ↦ by
      have hm_eq : Finsupp.mapDomain (σ46 : Fin 8 → Fin 8) (Finsupp.equivMapDomain σ46.symm m) = m := by
        rw [← Finsupp.equivMapDomain_eq_mapDomain]; ext i; simp [Finsupp.equivMapDomain_apply]
      conv_lhs => rw [← hm_eq]
      exact MvPolynomial.coeff_rename_mapDomain _ σ46.injective _ _
    have hQ'MA : PolyMA Q' := fun v ↦ by
      have h : Q'.degreeOf v ≤ Q.degreeOf (σ46.symm v) := by
        rw [degreeOf_eq_sup, degreeOf_eq_sup]
        refine Finset.sup_le fun m hm ↦ ?_
        rw [mem_support_iff, hcoeff_σ46] at hm
        have hle := Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n (σ46.symm v)) (mem_support_iff.mpr hm)
        rw [Finsupp.equivMapDomain_apply, Equiv.symm_symm, Equiv.apply_symm_apply] at hle
        exact hle
      exact h.trans (hQMA _)
    have hQ'v : Q'.vars ⊆ {4, 5, 6} := fun v hv ↦ by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hv)
      have : s = 4 ∨ s = 5 ∨ s = 6 := by have := hQv hs; simp at this; tauto
      rcases this with rfl | rfl | rfl <;> decide
    have hQ'0 : Q' ≠ 0 := fun hz ↦ hQ0 ((renameEquiv K σ46).injective (by simpa [Q'] using hz))
    have hQ'hom : ∀ m ∈ Q'.support, m 4 + m 5 + m 6 = dQ' := fun m hm ↦ by
      rw [mem_support_iff, hcoeff_σ46] at hm
      have h := hQhom _ (mem_support_iff.mpr hm)
      simp only [Finsupp.equivMapDomain_apply, Equiv.symm_symm, σ46, Equiv.swap_apply_left,
        Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by decide : (5 : Fin 8) ≠ 4) (by decide : (5 : Fin 8) ≠ 6)] at h
      omega
    have hφ1_Q' : φ1 Q' = 0 := by
      have h2 := congrArg (rename σ46) h0
      rw [map_zero] at h2
      refine Eq.trans ?_ h2
      simp only [Q', φ1, φ2, rn, aeval_rename]
      rw [rename_aeval_eq]
      refine aeval_congr_vars fun s hs ↦ ?_
      have : s = 4 ∨ s = 5 ∨ s = 6 := by have := hQv hs; simp at this; tauto
      rcases this with rfl | rfl | rfl <;> simp [σ46, oddCubeMap, oddCubeSlot, Equiv.swap_apply_def]
    obtain ⟨α, hα, hform⟩ := hφ1_zero_form Q' dQ' hQ'MA hQ'v hQ'0 hQ'hom hφ1_Q'
    have hinv : rename σ46 Q' = Q := by
      simp only [Q', rename_rename, show (σ46 : Fin 8 → Fin 8) ∘ σ46 = id from funext fun i ↦ Equiv.swap_apply_self _ _ _,
        rename_id, AlgHom.id_apply]
    rcases hform with h1 | h2
    · refine ⟨-α, neg_ne_zero.mpr hα, Or.inl ?_⟩
      have hb := congrArg (rename σ46) h1
      rw [hinv] at hb; simp only [map_mul, map_sub, rename_C, rename_X, σ46, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (by decide : (5 : Fin 8) ≠ 4) (by decide : (5 : Fin 8) ≠ 6)] at hb
      rw [hb, map_neg]; ring
    · refine ⟨-α, neg_ne_zero.mpr hα, Or.inr ?_⟩
      have hb := congrArg (rename σ46) h2
      rw [hinv] at hb; simp only [map_mul, map_sub, rename_C, rename_X, σ46, Equiv.swap_apply_left,
        Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by decide : (5 : Fin 8) ≠ 4) (by decide : (5 : Fin 8) ≠ 6)] at hb
      rw [hb, map_neg]; ring
  -- Helper: evaluate `heq_c` at `![0, 0, 0, 0, 2, 1, 3, 5]` on a specific factorized `R = C α * M * R₀`!
  have hkill_at_2135 : ∀ (R₀ : MvPolynomial (Fin 8) K) (M : MvPolynomial (Fin 8) K),
      R = M * R₀ →
      (∃ (α : K) (e4 e5 e6 : ℕ), α ≠ 0 ∧ M = C α * X 4 ^ e4 * X 5 ^ e5 * X 6 ^ e6) →
      MvPolynomial.eval ![0, 0, 0, 0, (2 : K), 1, 3, 5]
        ((pderiv 4 (rn 0 (X 4 ^ (M.degreeOf 4) * R₀)) * rn 1 (X 4 ^ (M.degreeOf 4) * R₀) -
          rn 0 (X 4 ^ (M.degreeOf 4) * R₀) * pderiv 4 (rn 1 (X 4 ^ (M.degreeOf 4) * R₀))) *
          rn 2 (X 4 ^ (M.degreeOf 4) * R₀) +
         (pderiv 5 (rn 0 (X 4 ^ (M.degreeOf 4) * R₀)) * rn 1 (X 4 ^ (M.degreeOf 4) * R₀) -
          rn 0 (X 4 ^ (M.degreeOf 4) * R₀) * pderiv 5 (rn 1 (X 4 ^ (M.degreeOf 4) * R₀))) *
          rn 3 (X 4 ^ (M.degreeOf 4) * R₀)) = 0 := by
    intro R₀ M hRM ⟨α, e4, e5, e6, hα, hM⟩
    -- Direct algebraic cancellation of `C α * X 5 ^ e5 * X 6 ^ e6` from `heq_c`!
    let N : MvPolynomial (Fin 8) K := C α * X 5 ^ e5 * X 6 ^ e6
    have hdeg4 : M.degreeOf 4 = e4 := by
      have hmon : (C α * (X (4 : Fin 8) : MvPolynomial (Fin 8) K) ^ e4 * X 5 ^ e5 * X 6 ^ e6 : MvPolynomial (Fin 8) K) =
          monomial (Finsupp.single (4 : Fin 8) e4 + Finsupp.single 5 e5 + Finsupp.single 6 e6) α := by
        rw [X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial, mul_assoc, mul_assoc,
          monomial_mul_monomial, one_mul, monomial_mul_monomial, one_mul, C_mul_monomial, mul_one, ← add_assoc]
      rw [hM, hmon, degreeOf_monomial_eq _ _ hα]; simp
    rw [hdeg4]
    let R1 : MvPolynomial (Fin 8) K := X 4 ^ e4 * R₀
    have hRN : R = N * R1 := by rw [hRM, hM]; simp only [N, R1]; ring
    have hval := heval_c_zero
    rw [hRN] at hval
    have hN_rn : ∀ u : Fin 4, rn u N = C α * X (oddCubeMap ⟨4 + u.val, by omega⟩ 5) ^ e5 *
        X (oddCubeMap ⟨4 + u.val, by omega⟩ 6) ^ e6 := fun u ↦ by
      simp only [N, rn, map_mul, map_pow, rename_C, rename_X]
    have h05 : oddCubeMap ⟨4 + (0 : Fin 4).val, by omega⟩ 5 = 5 := rfl
    have h06 : oddCubeMap ⟨4 + (0 : Fin 4).val, by omega⟩ 6 = 6 := rfl
    have h15 : oddCubeMap ⟨4 + (1 : Fin 4).val, by omega⟩ 5 = 5 := rfl
    have h16 : oddCubeMap ⟨4 + (1 : Fin 4).val, by omega⟩ 6 = 7 := rfl
    have h25 : oddCubeMap ⟨4 + (2 : Fin 4).val, by omega⟩ 5 = 6 := rfl
    have h26 : oddCubeMap ⟨4 + (2 : Fin 4).val, by omega⟩ 6 = 7 := rfl
    have hN0_d4 : pderiv 4 (rn 0 N) = 0 := by
      rw [hN_rn 0, h05, h06]; simp [Derivation.leibniz, pderiv_X]
    have hN1_d4 : pderiv 4 (rn 1 N) = 0 := by
      rw [hN_rn 1, h15, h16]; simp [Derivation.leibniz, pderiv_X]
    have hN23 : rn 2 N = rn 3 N := by rw [hN_rn 2, hN_rn 3]; simp [oddCubeMap, oddCubeSlot]
    have hN01_d5 : pderiv 5 (rn 0 N) * rn 1 N = rn 0 N * pderiv 5 (rn 1 N) := by
      rw [hN_rn 0, hN_rn 1, h05, h06, h15, h16]
      have hd6 : pderiv (5 : Fin 8) ((X 6 : MvPolynomial (Fin 8) K) ^ e6) = 0 :=
        pderiv_eq_zero_of_notMem_vars fun h ↦ absurd (vars_pow _ _ h) (by simp)
      have hd7 : pderiv (5 : Fin 8) ((X 7 : MvPolynomial (Fin 8) K) ^ e6) = 0 :=
        pderiv_eq_zero_of_notMem_vars fun h ↦ absurd (vars_pow _ _ h) (by simp)
      simp only [Derivation.leibniz, smul_eq_mul, pderiv_C, hd6, hd7, mul_zero, add_zero, zero_add]
      ring
    have hfac_pol : ((pderiv 4 (rn 0 (N * R1)) * rn 1 (N * R1) - rn 0 (N * R1) * pderiv 4 (rn 1 (N * R1))) * rn 2 (N * R1) +
        (pderiv 5 (rn 0 (N * R1)) * rn 1 (N * R1) - rn 0 (N * R1) * pderiv 5 (rn 1 (N * R1))) * rn 3 (N * R1)) =
        (rn 0 N * rn 1 N * rn 2 N) *
        ((pderiv 4 (rn 0 R1) * rn 1 R1 - rn 0 R1 * pderiv 4 (rn 1 R1)) * rn 2 R1 +
         (pderiv 5 (rn 0 R1) * rn 1 R1 - rn 0 R1 * pderiv 5 (rn 1 R1)) * rn 3 R1) := by
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, hN0_d4, hN1_d4, hN23, mul_zero, add_zero]
      linear_combination rn 0 R1 * rn 1 R1 * rn 3 N * rn 3 R1 * hN01_d5
    rw [hfac_pol, map_mul] at hval
    have hN_eval_ne : MvPolynomial.eval ![0, 0, 0, 0, (2 : K), 1, 3, 5] (rn 0 N * rn 1 N * rn 2 N) ≠ 0 := by
      rw [hN_rn 0, hN_rn 1, hN_rn 2, h05, h06, h15, h16, h25, h26]
      simp only [map_mul, map_pow, eval_C, eval_X, Matrix.cons_val, one_pow, mul_one]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hα (pow_ne_zero _ (by norm_num)))
        (mul_ne_zero hα (pow_ne_zero _ (by norm_num))))
        (mul_ne_zero (mul_ne_zero hα (pow_ne_zero _ (by norm_num))) (pow_ne_zero _ (by norm_num)))
    exact (mul_eq_zero.mp hval).resolve_left hN_eval_ne
  -- Rule out `φ1 R = 0` and `φ2 (rn 2 R) = 0`!
  have hφ12_ne : φ1 R ≠ 0 ∧ φ2 (rn 2 R) ≠ 0 := by
    have hboth_zero : φ1 R = 0 → φ2 (rn 2 R) = 0 → False := fun h1 h2 ↦ by
      have hPQ1 : φ1 P_e = 0 ∨ φ1 Q_e = 0 := mul_eq_zero.mp (by rwa [← map_mul])
      have hPQ2 : φ2 (rn 2 P_e) = 0 ∨ φ2 (rn 2 Q_e) = 0 := mul_eq_zero.mp (by rw [← map_mul, ← map_mul]; exact h2)
      -- Notice a polynomial of form `α (X 4 - X 5) X 6^e` CANNOT have `φ2 (rn 2 _) = 0` (at `(1, 0, 0)` it is `α ≠ 0` or at `(2, 1, 1)` it is `α ≠ 0`)!
      have hno_both : ∀ (Q : MvPolynomial (Fin 8) K) (d' : ℕ), PolyMA Q → Q.vars ⊆ {4, 5, 6} → Q ≠ 0 →
          (∀ m ∈ Q.support, m 4 + m 5 + m 6 = d') → φ1 Q = 0 → φ2 (rn 2 Q) = 0 → False := by
        intro Q d' hQMA hQv hQ0 hQhom hq1 hq2
        obtain ⟨α, hα, hform⟩ := hφ1_zero_form Q d' hQMA hQv hQ0 hQhom hq1
        have hev := congrArg (MvPolynomial.eval ![0, 0, 0, 0, (2 : K), 0, 1, 0]) hq2
        rcases hform with rfl | rfl <;>
          (simp [φ2, rn, oddCubeMap, oddCubeSlot] at hev; exact hα (hev.resolve_right (by norm_num)))
      have hformR : ∃ (α : K) (e4 e6 : ℕ), α ≠ 0 ∧ (e4 = 0 ∨ e4 = 1) ∧ (e6 = 0 ∨ e6 = 1) ∧
          R = (C α * X 4 ^ e4 * X 5 ^ 0 * X 6 ^ e6) * ((X 4 - X 5) * (X 5 - X 6)) := by
        rcases hPQ1 with hP1 | hQ1 <;> rcases hPQ2 with hP2 | hQ2
        · exact absurd hP2 (fun h ↦ hno_both P_e dP hPe_MA hPe_v hPe_ne hP_hom hP1 h)
        · obtain ⟨α, hα, hA⟩ := hφ1_zero_form P_e dP hPe_MA hPe_v hPe_ne hP_hom hP1
          obtain ⟨β, hβ, hB⟩ := hφ2_zero_form Q_e dQ hQe_MA hQe_v hQe_ne hQ_hom hQ2
          rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
          · exact ⟨α * β, 0, 0, mul_ne_zero hα hβ, Or.inl rfl, Or.inl rfl, by simp [R, map_mul]; ring⟩
          · exact ⟨α * β, 1, 0, mul_ne_zero hα hβ, Or.inr rfl, Or.inl rfl, by simp [R, map_mul]; ring⟩
          · exact ⟨α * β, 0, 1, mul_ne_zero hα hβ, Or.inl rfl, Or.inr rfl, by simp [R, map_mul]; ring⟩
          · exact ⟨α * β, 1, 1, mul_ne_zero hα hβ, Or.inr rfl, Or.inr rfl, by simp [R, map_mul]; ring⟩
        · obtain ⟨α, hα, hA⟩ := hφ1_zero_form Q_e dQ hQe_MA hQe_v hQe_ne hQ_hom hQ1
          obtain ⟨β, hβ, hB⟩ := hφ2_zero_form P_e dP hPe_MA hPe_v hPe_ne hP_hom hP2
          rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
          · exact ⟨α * β, 0, 0, mul_ne_zero hα hβ, Or.inl rfl, Or.inl rfl, by simp [R, map_mul]; ring⟩
          · exact ⟨α * β, 1, 0, mul_ne_zero hα hβ, Or.inr rfl, Or.inl rfl, by simp [R, map_mul]; ring⟩
          · exact ⟨α * β, 0, 1, mul_ne_zero hα hβ, Or.inl rfl, Or.inr rfl, by simp [R, map_mul]; ring⟩
          · exact ⟨α * β, 1, 1, mul_ne_zero hα hβ, Or.inr rfl, Or.inr rfl, by simp [R, map_mul]; ring⟩
        · exact absurd hQ2 (fun h ↦ hno_both Q_e dQ hQe_MA hQe_v hQe_ne hQ_hom hQ1 h)
      obtain ⟨α, e4, e6, hα, he4, he6, hRform⟩ := hformR
      have hk := hkill_at_2135 ((X 4 - X 5) * (X 5 - X 6)) (C α * X 4 ^ e4 * X 5 ^ 0 * X 6 ^ e6) hRform
        ⟨α, e4, 0, e6, hα, rfl⟩
      have hdeg4 : (C α * X 4 ^ e4 * X 5 ^ 0 * X 6 ^ e6 : MvPolynomial (Fin 8) K).degreeOf 4 = e4 := by
        have hmon : (C α * X 4 ^ e4 * X 5 ^ 0 * X 6 ^ e6 : MvPolynomial (Fin 8) K) =
            monomial (Finsupp.single 4 e4 + Finsupp.single 6 e6) α := by
          rw [pow_zero, mul_one, X_pow_eq_monomial, X_pow_eq_monomial, mul_assoc,
            monomial_mul_monomial, one_mul, C_mul_monomial, mul_one]
        rw [hmon, degreeOf_monomial_eq _ _ hα]; simp
      rw [hdeg4] at hk
      rcases he4 with rfl | rfl
      · simp [rn, oddCubeMap, oddCubeSlot, Derivation.leibniz, pderiv_X] at hk; norm_num at hk
      · simp [rn, oddCubeMap, oddCubeSlot, Derivation.leibniz, pderiv_X] at hk; norm_num at hk
    constructor
    · intro h1
      by_cases h2 : φ2 (rn 2 R) = 0
      · exact hboth_zero h1 h2
      · -- `φ1 R = 0` gives `P_e` or `Q_e` = `α (X 4 - X 5) X 6^e`, so `φ2 (rn 2 R)` vanishes at `X 4 = X 6 = 1`,
        -- contradicting `φ2 (rn 2 R)` being a nonzero monomial!
        obtain ⟨m₀, hm₀⟩ := Finset.nonempty_of_ne_empty (MvPolynomial.support_eq_empty.not.mpr h2)
        have hmon : φ2 (rn 2 R) = monomial m₀ ((φ2 (rn 2 R)).coeff m₀) := by
          ext m; rw [coeff_monomial]; split_ifs with heq
          · subst heq; rfl
          · by_contra hne; exact heq (hφ2_R_mon m₀ hm₀ m (mem_support_iff.mpr hne))
        have hev11_ne : MvPolynomial.eval (fun _ : Fin 8 ↦ (1 : K)) (φ2 (rn 2 R)) ≠ 0 := by
          rw [hmon, eval_monomial]; simp [mem_support_iff.mp hm₀]
        have hPQ1 : φ1 P_e = 0 ∨ φ1 Q_e = 0 := mul_eq_zero.mp (by rwa [← map_mul])
        have hev11_0 : MvPolynomial.eval (fun _ : Fin 8 ↦ (1 : K)) (φ2 (rn 2 R)) = 0 := by
          rcases hPQ1 with hP1 | hQ1
          · obtain ⟨α, -, hA⟩ := hφ1_zero_form P_e dP hPe_MA hPe_v hPe_ne hP_hom hP1
            rcases hA with rfl | rfl <;> simp [R, φ2, rn, oddCubeMap, oddCubeSlot]
          · obtain ⟨α, -, hB⟩ := hφ1_zero_form Q_e dQ hQe_MA hQe_v hQe_ne hQ_hom hQ1
            rcases hB with rfl | rfl <;> simp [R, φ2, rn, oddCubeMap, oddCubeSlot]
        exact hev11_ne hev11_0
    · intro h2
      by_cases h1 : φ1 R = 0
      · exact hboth_zero h1 h2
      · obtain ⟨m₀, hm₀⟩ := Finset.nonempty_of_ne_empty (MvPolynomial.support_eq_empty.not.mpr h1)
        have hmon : φ1 R = monomial m₀ ((φ1 R).coeff m₀) := by
          ext m; rw [coeff_monomial]; split_ifs with heq
          · subst heq; rfl
          · by_contra hne; exact heq (hφ1_R_mon m₀ hm₀ m (mem_support_iff.mpr hne))
        have hev11_ne : MvPolynomial.eval (fun _ : Fin 8 ↦ (1 : K)) (φ1 R) ≠ 0 := by
          rw [hmon, eval_monomial]; simp [mem_support_iff.mp hm₀]
        have hPQ2 : φ2 (rn 2 P_e) = 0 ∨ φ2 (rn 2 Q_e) = 0 := mul_eq_zero.mp (by rw [← map_mul, ← map_mul]; exact h2)
        have hev11_0 : MvPolynomial.eval (fun _ : Fin 8 ↦ (1 : K)) (φ1 R) = 0 := by
          rcases hPQ2 with hP2 | hQ2
          · obtain ⟨α, -, hA⟩ := hφ2_zero_form P_e dP hPe_MA hPe_v hPe_ne hP_hom hP2
            rcases hA with rfl | rfl <;> simp [R, φ1]
          · obtain ⟨α, -, hB⟩ := hφ2_zero_form Q_e dQ hQe_MA hQe_v hQe_ne hQ_hom hQ2
            rcases hB with rfl | rfl <;> simp [R, φ1]
        exact hev11_ne hev11_0
  -- Extract single-monomial supports for `φ1 P_e, φ1 Q_e, φ2 (rn 2 P_e), φ2 (rn 2 Q_e)`!
  obtain ⟨hφ1_P, hφ1_Q⟩ := hmul_single_supp (φ1 P_e) (φ1 Q_e) (by rw [← map_mul]; exact hφ12_ne.1) (by rw [← map_mul]; exact hφ1_R_mon)
  obtain ⟨hφ2_P, hφ2_Q⟩ := hmul_single_supp (φ2 (rn 2 P_e)) (φ2 (rn 2 Q_e))
    (by rw [← map_mul, ← map_mul]; exact hφ12_ne.2) (by rw [← map_mul, ← map_mul]; exact hφ2_R_mon)
  -- Convert single-monomial support of `φ1 Q` / `φ2 (rn 2 Q)` into `hdiag1` / `hdiag2` for `classify_homog_monomial_diag`!
  have hdiag1_of : ∀ Q : MvPolynomial (Fin 8) K, PolyMA Q → Q.vars ⊆ {4, 5, 6} →
      (∀ m₁ ∈ (φ1 Q).support, ∀ m₂ ∈ (φ1 Q).support, m₁ = m₂) →
      (Q.coeff (Multiaffine.squarefreeExponent {4}) + Q.coeff (Multiaffine.squarefreeExponent {5}) = 0 ∨
       Q.coeff (Multiaffine.squarefreeExponent {6}) = 0) ∧
      (Q.coeff (Multiaffine.squarefreeExponent {4, 6}) + Q.coeff (Multiaffine.squarefreeExponent {5, 6}) = 0 ∨
       Q.coeff (Multiaffine.squarefreeExponent {4, 5}) = 0) := by
    intro Q hQMA hQv hsing
    have hcoeff : ∀ (a b : ℕ), (φ1 Q).coeff (Finsupp.single 4 a + Finsupp.single 6 b) =
        ∑ S ∈ ({4, 5, 6} : Finset (Fin 8)).powerset,
          if (S ∩ {4, 5}).card = a ∧ (S ∩ {6}).card = b then Q.coeff (Multiaffine.squarefreeExponent S) else 0 := by
      intro a b
      have hsub : Q.support ⊆ ({4, 5, 6} : Finset (Fin 8)).powerset.image Multiaffine.squarefreeExponent := by
        intro m hm; refine Finset.mem_image.mpr ⟨m.support, mem_powerset.mpr fun v hv ↦
          hQv ((mem_vars_iff_mem_support v).mpr ⟨m, hm, hv⟩), ?_⟩
        ext v; simp only [Multiaffine.squarefreeExponent, Finsupp.indicator_apply]
        by_cases hv : v ∈ m.support
        · rw [dite_eq_left hv]; have := (degreeOf_eq_sup v Q ▸ Finset.le_sup hm).trans (hQMA v)
          have := Finsupp.mem_support_iff.mp hv; omega
        · rw [dite_eq_right hv]; exact (Finsupp.notMem_support_iff.mp hv).symm
      conv_lhs => rw [Q.as_sum]
      rw [Finset.sum_subset hsub (fun m _ hm ↦ by rw [MvPolynomial.notMem_support_iff.mp hm, map_zero])]
      have hinj : Set.InjOn Multiaffine.squarefreeExponent (({4, 5, 6} : Finset (Fin 8)).powerset : Set (Finset (Fin 8))) := by
        intro S _ T _ hST; ext v; have hv := congrFun (congrArg DFunLike.coe hST) v
        simp only [Multiaffine.squarefreeExponent, Finsupp.indicator_apply] at hv
        by_cases h1 : v ∈ S <;> by_cases h2 : v ∈ T <;> simp [h1, h2] at hv ⊢
      rw [Finset.sum_image (fun S hS T hT ↦ hinj hS hT), map_sum, coeff_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hp : ({4, 5, 6} : Finset (Fin 8)).powerset = {∅, {4}, {5}, {6}, {4, 5}, {4, 6}, {5, 6}, {4, 5, 6}} := by decide
      have hmon : ∀ (p q : ℕ) (k : K), (C k * X 4 ^ p * X 6 ^ q : MvPolynomial (Fin 8) K).coeff
          (Finsupp.single 4 a + Finsupp.single 6 b) = if p = a ∧ q = b then k else 0 := fun p q k ↦ by
        have hmq : (C k * (X (4 : Fin 8) : MvPolynomial (Fin 8) K) ^ p * X 6 ^ q : MvPolynomial (Fin 8) K) =
            monomial (Finsupp.single (4 : Fin 8) p + Finsupp.single 6 q) k := by
          rw [X_pow_eq_monomial, X_pow_eq_monomial, mul_assoc, monomial_mul_monomial, one_mul, C_mul_monomial, mul_one]
        rw [hmq, coeff_monomial]
        have heq : (Finsupp.single (4 : Fin 8) p + Finsupp.single 6 q = Finsupp.single 4 a + Finsupp.single 6 b) ↔
            (p = a ∧ q = b) := by
          constructor
          · intro h; exact ⟨by simpa using congrFun (congrArg DFunLike.coe h) 4,
              by simpa using congrFun (congrArg DFunLike.coe h) 6⟩
          · rintro ⟨rfl, rfl⟩; rfl
        simp [heq]
      have hterm : φ1 (monomial (Multiaffine.squarefreeExponent S) (Q.coeff (Multiaffine.squarefreeExponent S))) =
          C (Q.coeff (Multiaffine.squarefreeExponent S)) * X 4 ^ (S ∩ {4, 5}).card * X 6 ^ (S ∩ {6}).card := by
        have hprod_S : φ1 (monomial (Multiaffine.squarefreeExponent S) (Q.coeff (Multiaffine.squarefreeExponent S))) =
            C (Q.coeff (Multiaffine.squarefreeExponent S)) * ∏ v ∈ S, φ1 (X v) := by
          rw [monomial_eq, map_mul, aeval_C, MvPolynomial.algebraMap_eq, map_finsuppProd,
            Finsupp.prod_of_support_subset _ (fun x hx ↦ by simp [Multiaffine.squarefreeExponent, Finsupp.indicator_apply] at hx; exact hx)
              _ (fun _ _ ↦ by simp)]
          congr 1; refine Finset.prod_congr rfl fun x hx ↦ by simp [Multiaffine.squarefreeExponent, Finsupp.indicator_apply, hx]
        rw [hprod_S]; rw [hp] at hS; simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp [φ1, Finset.prod_insert, sq, mul_assoc])
      rw [hterm, hmon]
    have hsum_pow : ∀ f : Finset (Fin 8) → K, ∑ S ∈ ({4, 5, 6} : Finset (Fin 8)).powerset, f S =
        f ∅ + f {4} + f {5} + f {6} + f {4, 5} + f {4, 6} + f {5, 6} + f {4, 5, 6} := fun f ↦ by
      have hp : ({4, 5, 6} : Finset (Fin 8)).powerset = {∅, {4}, {5}, {6}, {4, 5}, {4, 6}, {5, 6}, {4, 5, 6}} := by decide
      rw [hp, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]; ring
    have hc10 : (φ1 Q).coeff (Finsupp.single 4 1 + Finsupp.single 6 0) =
        Q.coeff (Multiaffine.squarefreeExponent {4}) + Q.coeff (Multiaffine.squarefreeExponent {5}) := by
      rw [hcoeff 1 0, hsum_pow]; simp
    have hc01 : (φ1 Q).coeff (Finsupp.single 4 0 + Finsupp.single 6 1) = Q.coeff (Multiaffine.squarefreeExponent {6}) := by
      rw [hcoeff 0 1, hsum_pow]; simp
    have hc11 : (φ1 Q).coeff (Finsupp.single 4 1 + Finsupp.single 6 1) =
        Q.coeff (Multiaffine.squarefreeExponent {4, 6}) + Q.coeff (Multiaffine.squarefreeExponent {5, 6}) := by
      rw [hcoeff 1 1, hsum_pow]; simp
    have hc20 : (φ1 Q).coeff (Finsupp.single 4 2 + Finsupp.single 6 0) = Q.coeff (Multiaffine.squarefreeExponent {4, 5}) := by
      rw [hcoeff 2 0, hsum_pow]; simp
    constructor
    · by_contra h; push Not at h
      have heq := hsing _ (mem_support_iff.mpr (by rw [hc10]; exact h.1)) _ (mem_support_iff.mpr (by rw [hc01]; exact h.2))
      have h4 := congrFun (congrArg DFunLike.coe heq) 4; simp at h4
    · by_contra h; push Not at h
      have heq := hsing _ (mem_support_iff.mpr (by rw [hc11]; exact h.1)) _ (mem_support_iff.mpr (by rw [hc20]; exact h.2))
      have h4 := congrFun (congrArg DFunLike.coe heq) 4; simp at h4
  have hdiag2_of : ∀ Q : MvPolynomial (Fin 8) K, PolyMA Q → Q.vars ⊆ {4, 5, 6} →
      (∀ m₁ ∈ (φ2 (rn 2 Q)).support, ∀ m₂ ∈ (φ2 (rn 2 Q)).support, m₁ = m₂) →
      (Q.coeff (Multiaffine.squarefreeExponent {4}) = 0 ∨
       Q.coeff (Multiaffine.squarefreeExponent {5}) + Q.coeff (Multiaffine.squarefreeExponent {6}) = 0) ∧
      (Q.coeff (Multiaffine.squarefreeExponent {5, 6}) = 0 ∨
       Q.coeff (Multiaffine.squarefreeExponent {4, 5}) + Q.coeff (Multiaffine.squarefreeExponent {4, 6}) = 0) := by
    intro Q hQMA hQv hsing
    have hcoeff : ∀ (a b : ℕ), (φ2 (rn 2 Q)).coeff (Finsupp.single 4 a + Finsupp.single 6 b) =
        ∑ S ∈ ({4, 5, 6} : Finset (Fin 8)).powerset,
          if (S ∩ {4}).card = a ∧ (S ∩ {5, 6}).card = b then Q.coeff (Multiaffine.squarefreeExponent S) else 0 := by
      intro a b
      have hsub : Q.support ⊆ ({4, 5, 6} : Finset (Fin 8)).powerset.image Multiaffine.squarefreeExponent := by
        intro m hm; refine Finset.mem_image.mpr ⟨m.support, mem_powerset.mpr fun v hv ↦
          hQv ((mem_vars_iff_mem_support v).mpr ⟨m, hm, hv⟩), ?_⟩
        ext v; simp only [Multiaffine.squarefreeExponent, Finsupp.indicator_apply]
        by_cases hv : v ∈ m.support
        · rw [dite_eq_left hv]; have := (degreeOf_eq_sup v Q ▸ Finset.le_sup hm).trans (hQMA v)
          have := Finsupp.mem_support_iff.mp hv; omega
        · rw [dite_eq_right hv]; exact (Finsupp.notMem_support_iff.mp hv).symm
      conv_lhs => rw [Q.as_sum]
      rw [Finset.sum_subset hsub (fun m _ hm ↦ by rw [MvPolynomial.notMem_support_iff.mp hm, map_zero])]
      have hinj : Set.InjOn Multiaffine.squarefreeExponent (({4, 5, 6} : Finset (Fin 8)).powerset : Set (Finset (Fin 8))) := by
        intro S _ T _ hST; ext v; have hv := congrFun (congrArg DFunLike.coe hST) v
        simp only [Multiaffine.squarefreeExponent, Finsupp.indicator_apply] at hv
        by_cases h1 : v ∈ S <;> by_cases h2 : v ∈ T <;> simp [h1, h2] at hv ⊢
      rw [Finset.sum_image (fun S hS T hT ↦ hinj hS hT), map_sum, map_sum, coeff_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hp : ({4, 5, 6} : Finset (Fin 8)).powerset = {∅, {4}, {5}, {6}, {4, 5}, {4, 6}, {5, 6}, {4, 5, 6}} := by decide
      have hmon : ∀ (p q : ℕ) (k : K), (C k * X 4 ^ p * X 6 ^ q : MvPolynomial (Fin 8) K).coeff
          (Finsupp.single 4 a + Finsupp.single 6 b) = if p = a ∧ q = b then k else 0 := fun p q k ↦ by
        have hmq : (C k * (X (4 : Fin 8) : MvPolynomial (Fin 8) K) ^ p * X 6 ^ q : MvPolynomial (Fin 8) K) =
            monomial (Finsupp.single (4 : Fin 8) p + Finsupp.single 6 q) k := by
          rw [X_pow_eq_monomial, X_pow_eq_monomial, mul_assoc, monomial_mul_monomial, one_mul, C_mul_monomial, mul_one]
        rw [hmq, coeff_monomial]
        have heq : (Finsupp.single (4 : Fin 8) p + Finsupp.single 6 q = Finsupp.single 4 a + Finsupp.single 6 b) ↔
            (p = a ∧ q = b) := by
          constructor
          · intro h; exact ⟨by simpa using congrFun (congrArg DFunLike.coe h) 4,
              by simpa using congrFun (congrArg DFunLike.coe h) 6⟩
          · rintro ⟨rfl, rfl⟩; rfl
        simp [heq]
      have hterm : φ2 (rn 2 (monomial (Multiaffine.squarefreeExponent S) (Q.coeff (Multiaffine.squarefreeExponent S)))) =
          C (Q.coeff (Multiaffine.squarefreeExponent S)) * X 4 ^ (S ∩ {4}).card * X 6 ^ (S ∩ {5, 6}).card := by
        have hprod_S : φ2 (rn 2 (monomial (Multiaffine.squarefreeExponent S) (Q.coeff (Multiaffine.squarefreeExponent S)))) =
            C (Q.coeff (Multiaffine.squarefreeExponent S)) * ∏ v ∈ S, φ2 (rn 2 (X v)) := by
          rw [monomial_eq, map_mul, map_mul, rename_C, aeval_C, MvPolynomial.algebraMap_eq,
            map_finsuppProd, map_finsuppProd,
            Finsupp.prod_of_support_subset _ (fun x hx ↦ by simp [Multiaffine.squarefreeExponent, Finsupp.indicator_apply] at hx; exact hx)
              _ (fun _ _ ↦ by simp)]
          congr 1; refine Finset.prod_congr rfl fun x hx ↦ by simp [Multiaffine.squarefreeExponent, Finsupp.indicator_apply, hx]
        rw [hprod_S]; rw [hp] at hS; simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp [φ2, rn, oddCubeMap, oddCubeSlot, Finset.prod_insert, sq, mul_assoc])
      rw [hterm, hmon]
    have hsum_pow : ∀ f : Finset (Fin 8) → K, ∑ S ∈ ({4, 5, 6} : Finset (Fin 8)).powerset, f S =
        f ∅ + f {4} + f {5} + f {6} + f {4, 5} + f {4, 6} + f {5, 6} + f {4, 5, 6} := fun f ↦ by
      have hp : ({4, 5, 6} : Finset (Fin 8)).powerset = {∅, {4}, {5}, {6}, {4, 5}, {4, 6}, {5, 6}, {4, 5, 6}} := by decide
      rw [hp, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]; ring
    have hc10 : (φ2 (rn 2 Q)).coeff (Finsupp.single 4 1 + Finsupp.single 6 0) = Q.coeff (Multiaffine.squarefreeExponent {4}) := by
      rw [hcoeff 1 0, hsum_pow]; simp
    have hc01 : (φ2 (rn 2 Q)).coeff (Finsupp.single 4 0 + Finsupp.single 6 1) =
        Q.coeff (Multiaffine.squarefreeExponent {5}) + Q.coeff (Multiaffine.squarefreeExponent {6}) := by
      rw [hcoeff 0 1, hsum_pow]; simp
    have hc02 : (φ2 (rn 2 Q)).coeff (Finsupp.single 4 0 + Finsupp.single 6 2) = Q.coeff (Multiaffine.squarefreeExponent {5, 6}) := by
      rw [hcoeff 0 2, hsum_pow]; simp
    have hc11 : (φ2 (rn 2 Q)).coeff (Finsupp.single 4 1 + Finsupp.single 6 1) =
        Q.coeff (Multiaffine.squarefreeExponent {4, 5}) + Q.coeff (Multiaffine.squarefreeExponent {4, 6}) := by
      rw [hcoeff 1 1, hsum_pow]; simp
    constructor
    · by_contra h; push Not at h
      have heq := hsing _ (mem_support_iff.mpr (by rw [hc10]; exact h.1)) _ (mem_support_iff.mpr (by rw [hc01]; exact h.2))
      have h4 := congrFun (congrArg DFunLike.coe heq) 4; simp at h4
    · by_contra h; push Not at h
      have heq := hsing _ (mem_support_iff.mpr (by rw [hc02]; exact h.1)) _ (mem_support_iff.mpr (by rw [hc11]; exact h.2))
      have h4 := congrFun (congrArg DFunLike.coe heq) 4; simp at h4
  have hP_cls := classify_homog_monomial_diag hPe_MA hPe_v hPe_ne hdP_le hP_hom
    (hdiag1_of P_e hPe_MA hPe_v hφ1_P) (hdiag2_of P_e hPe_MA hPe_v hφ2_P)
  have hQ_cls := classify_homog_monomial_diag hQe_MA hQe_v hQe_ne hdQ_le hQ_hom
    (hdiag1_of Q_e hQe_MA hQe_v hφ1_Q) (hdiag2_of Q_e hQe_MA hQe_v hφ2_Q)
  -- Kill all non-monomial cases (`S₁, S₂, S₁*S₂`) via `hkill_at_2135`!
  have hmon_of_sub : ∀ (α : K) (S : Finset (Fin 8)), α ≠ 0 → S ⊆ {4, 5, 6} →
      ∃ (e4 e5 e6 : ℕ), (e4 = 0 ∨ e4 = 1) ∧
        C α * ∏ v ∈ S, X v = C α * X 4 ^ e4 * X 5 ^ e5 * X 6 ^ e6 := fun α S _ hS ↦ by
    have hp : ({4, 5, 6} : Finset (Fin 8)).powerset = {∅, {4}, {5}, {6}, {4, 5}, {4, 6}, {5, 6}, {4, 5, 6}} := by decide
    have hmem : S ∈ ({4, 5, 6} : Finset (Fin 8)).powerset := mem_powerset.mpr hS
    rw [hp] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, 0, 0, Or.inl rfl, by simp⟩
    · exact ⟨1, 0, 0, Or.inr rfl, by simp⟩
    · exact ⟨0, 1, 0, Or.inl rfl, by simp⟩
    · exact ⟨0, 0, 1, Or.inl rfl, by simp⟩
    · exact ⟨1, 1, 0, Or.inr rfl, by simp [Finset.prod_insert]; ring⟩
    · exact ⟨1, 0, 1, Or.inr rfl, by simp [Finset.prod_insert]; ring⟩
    · exact ⟨0, 1, 1, Or.inl rfl, by simp [Finset.prod_insert]; ring⟩
    · exact ⟨1, 1, 1, Or.inr rfl, by simp [Finset.prod_insert]; ring⟩
  have hkill_S1 : ∀ (M : MvPolynomial (Fin 8) K), R = M * (X 4 - X 5 + X 6) →
      (∃ (α : K) (e4 e5 e6 : ℕ), α ≠ 0 ∧ (e4 = 0 ∨ e4 = 1) ∧ M = C α * X 4 ^ e4 * X 5 ^ e5 * X 6 ^ e6) → False := by
    intro M hRM ⟨α, e4, e5, e6, hα, he4, hM⟩
    have hk := hkill_at_2135 (X 4 - X 5 + X 6) M hRM ⟨α, e4, e5, e6, hα, hM⟩
    have hdeg4 : M.degreeOf 4 = e4 := by
      have hmon : (C α * (X (4 : Fin 8) : MvPolynomial (Fin 8) K) ^ e4 * X 5 ^ e5 * X 6 ^ e6 : MvPolynomial (Fin 8) K) =
          monomial (Finsupp.single (4 : Fin 8) e4 + Finsupp.single 5 e5 + Finsupp.single 6 e6) α := by
        rw [X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial, mul_assoc, mul_assoc,
          monomial_mul_monomial, one_mul, monomial_mul_monomial, one_mul, C_mul_monomial, mul_one, ← add_assoc]
      rw [hM, hmon, degreeOf_monomial_eq _ _ hα]; simp
    rw [hdeg4] at hk
    rcases he4 with rfl | rfl <;> (simp [rn, oddCubeMap, oddCubeSlot, Derivation.leibniz, pderiv_X] at hk; norm_num at hk)
  have hkill_S2 : ∀ (M : MvPolynomial (Fin 8) K), R = M * (X 4 * X 5 - X 4 * X 6 + X 5 * X 6) →
      (∃ (α : K) (e4 e5 e6 : ℕ), α ≠ 0 ∧ (e4 = 0 ∨ e4 = 1) ∧ M = C α * X 4 ^ e4 * X 5 ^ e5 * X 6 ^ e6) → False := by
    intro M hRM ⟨α, e4, e5, e6, hα, he4, hM⟩
    have hk := hkill_at_2135 (X 4 * X 5 - X 4 * X 6 + X 5 * X 6) M hRM ⟨α, e4, e5, e6, hα, hM⟩
    have hdeg4 : M.degreeOf 4 = e4 := by
      have hmon : (C α * (X (4 : Fin 8) : MvPolynomial (Fin 8) K) ^ e4 * X 5 ^ e5 * X 6 ^ e6 : MvPolynomial (Fin 8) K) =
          monomial (Finsupp.single (4 : Fin 8) e4 + Finsupp.single 5 e5 + Finsupp.single 6 e6) α := by
        rw [X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial, mul_assoc, mul_assoc,
          monomial_mul_monomial, one_mul, monomial_mul_monomial, one_mul, C_mul_monomial, mul_one, ← add_assoc]
      rw [hM, hmon, degreeOf_monomial_eq _ _ hα]; simp
    rw [hdeg4] at hk
    rcases he4 with rfl | rfl <;> (simp [rn, oddCubeMap, oddCubeSlot, Derivation.leibniz, pderiv_X] at hk; norm_num at hk)
  have hkill_S12 : ∀ α : K, α ≠ 0 →
      R = C α * ((X 4 - X 5 + X 6) * (X 4 * X 5 - X 4 * X 6 + X 5 * X 6)) → False := by
    intro α hα hR12
    have hk := hkill_at_2135 ((X 4 - X 5 + X 6) * (X 4 * X 5 - X 4 * X 6 + X 5 * X 6)) (C α) hR12
      ⟨α, 0, 0, 0, hα, by simp⟩
    have hdeg4 : (C α : MvPolynomial (Fin 8) K).degreeOf 4 = 0 := by simp
    rw [hdeg4] at hk
    simp [rn, oddCubeMap, oddCubeSlot, Derivation.leibniz, pderiv_X] at hk; norm_num at hk
  have hPQ_mon : (∃ (α : K) (S_P : Finset (Fin 8)), α ≠ 0 ∧ S_P ⊆ {4, 5, 6} ∧ P_e = C α * ∏ v ∈ S_P, X v) ∧
      (∃ (β : K) (S_Q : Finset (Fin 8)), β ≠ 0 ∧ S_Q ⊆ {4, 5, 6} ∧ Q_e = C β * ∏ v ∈ S_Q, X v) := by
    rcases hP_cls with hPm | ⟨α, hα, hP1⟩ | ⟨α, hα, hP2⟩
    · rcases hQ_cls with hQm | ⟨β, hβ, hQ1⟩ | ⟨β, hβ, hQ2⟩
      · exact ⟨hPm, hQm⟩
      · exfalso; obtain ⟨α, S, hα, hS, hPe⟩ := hPm
        obtain ⟨e4, e5, e6, he4, hM⟩ := hmon_of_sub (α * β) S (mul_ne_zero hα hβ) hS
        exact hkill_S1 _ (by rw [show R = P_e * Q_e from rfl, hPe, hQ1, map_mul]; ring)
          ⟨α * β, e4, e5, e6, mul_ne_zero hα hβ, he4, hM⟩
      · exfalso; obtain ⟨α, S, hα, hS, hPe⟩ := hPm
        obtain ⟨e4, e5, e6, he4, hM⟩ := hmon_of_sub (α * β) S (mul_ne_zero hα hβ) hS
        exact hkill_S2 _ (by rw [show R = P_e * Q_e from rfl, hPe, hQ2, map_mul]; ring)
          ⟨α * β, e4, e5, e6, mul_ne_zero hα hβ, he4, hM⟩
    · rcases hQ_cls with ⟨β, S, hβ, hS, hQe⟩ | ⟨β, hβ, hQ1⟩ | ⟨β, hβ, hQ2⟩
      · exfalso
        obtain ⟨e4, e5, e6, he4, hM⟩ := hmon_of_sub (α * β) S (mul_ne_zero hα hβ) hS
        exact hkill_S1 _ (by rw [show R = P_e * Q_e from rfl, hP1, hQe, map_mul]; ring)
          ⟨α * β, e4, e5, e6, mul_ne_zero hα hβ, he4, hM⟩
      · exfalso -- Both `P_e` and `Q_e` are multiples of `X 4 - X 5 + X 6`, contradicting `IsRelPrime P_e Q_e`!
        have hu := hRP_e (d := X 4 - X 5 + X 6) ⟨C α, by rw [hP1, mul_comm]⟩ ⟨C β, by rw [hQ1, mul_comm]⟩
        obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
        have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (0 : K))) hv
        simp at e0
      · exact absurd (by rw [show R = P_e * Q_e from rfl, hP1, hQ2, map_mul]; ring) (hkill_S12 (α * β) (mul_ne_zero hα hβ))
    · rcases hQ_cls with ⟨β, S, hβ, hS, hQe⟩ | ⟨β, hβ, hQ1⟩ | ⟨β, hβ, hQ2⟩
      · exfalso
        obtain ⟨e4, e5, e6, he4, hM⟩ := hmon_of_sub (α * β) S (mul_ne_zero hα hβ) hS
        exact hkill_S2 _ (by rw [show R = P_e * Q_e from rfl, hP2, hQe, map_mul]; ring)
          ⟨α * β, e4, e5, e6, mul_ne_zero hα hβ, he4, hM⟩
      · exact absurd (by rw [show R = P_e * Q_e from rfl, hP2, hQ1, map_mul]; ring) (hkill_S12 (α * β) (mul_ne_zero hα hβ))
      · exfalso
        have hu := hRP_e (d := X 4 * X 5 - X 4 * X 6 + X 5 * X 6) ⟨C α, by rw [hP2, mul_comm]⟩ ⟨C β, by rw [hQ2, mul_comm]⟩
        obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
        have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (0 : K))) hv
        simp at e0
  exact hPQ_mon


end ParityRank2Pivot1Proof

end

end IntegrableSystems.CubeType.O2Direct
