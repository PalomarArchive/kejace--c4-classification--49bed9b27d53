module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Lin56

/-!
# S1 sub-case (B): the Möbius part of Lemma 56.5 (O2F-80)

Jet tower `docs/conjectures/o2-jet-tower.md` §56, Lemma 56.5 (last sentence).

* `pderiv_two_rename`: `∂_{a₂}` of a level pullback is the pullback of `∂₄ + ∂₅ + ∂₆`.
* `lgrad_degreeOf_two`: for a multiaffine rule of type (α), in characteristic zero, `lgrad R 4` and
  `lgrad R 5` have degree `≤ 1` in `a₂` (the `a₂²` coefficient is `∂₄∂₅∂₆R` on `Λ̃`, which vanishes
  since `R|Λ̃ = 0` has no `a₂³` term).
* **`lemma56_5Mob`**: `Lemma56_5Mob` (characteristic zero): `eN` and `eD` have degree `≤ 1` in `a₂`.

Not claimed: the other statements of §56.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS

noncomputable section

variable {K : Type*} [Field K]

theorem pderiv_two_rename (p : MvPolynomial (Fin 8) K) :
    pderiv (2 : Fin 4) (rename levelMap p) =
      rename levelMap (pderiv 4 p + pderiv 5 p + pderiv 6 p) := by
  rw [pderiv_rename_sum]
  simp [Fin.sum_univ_eight, levelMap]

section Triple

variable [CharZero K] {R : MvPolynomial (Fin 8) K}

/-- `∂_a ∂_a ∂_b R = 0` for multiaffine `R`. -/
theorem pderiv_sq_pderiv (hR : PolyMA R) (a b : Fin 8) :
    pderiv a (pderiv a (pderiv b R)) = 0 :=
  pderiv_eq_zero_of_notMem_vars (aff_pderiv b (aff_of_degreeOf_le (hR a))).eq.2

theorem pderiv_sq (hR : PolyMA R) (a : Fin 8) : pderiv a (pderiv a R) = 0 :=
  pderiv_eq_zero_of_notMem_vars (aff_of_degreeOf_le (hR a)).eq.2

theorem pc (i j : Fin 8) (p : MvPolynomial (Fin 8) K) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) :=
  IntegrableSystems.CubeType.ParityPencil.pderiv_comm i j p

theorem z3 (hR : PolyMA R) (a b c : Fin 8) (h : a = b ∨ b = c ∨ a = c) :
    pderiv a (pderiv b (pderiv c R)) = 0 := by
  rcases h with rfl | rfl | rfl
  · exact pderiv_sq_pderiv hR _ _
  · rw [pderiv_sq hR, map_zero]
  · rw [pc a b (pderiv a R), pderiv_sq hR, map_zero]

/-- All six orderings of `∂₄∂₅∂₆R` agree. -/
theorem perm_triple (R : MvPolynomial (Fin 8) K) :
    pderiv 4 (pderiv 6 (pderiv 5 R)) = pderiv 4 (pderiv 5 (pderiv 6 R)) ∧
    pderiv 5 (pderiv 4 (pderiv 6 R)) = pderiv 4 (pderiv 5 (pderiv 6 R)) ∧
    pderiv 5 (pderiv 6 (pderiv 4 R)) = pderiv 4 (pderiv 5 (pderiv 6 R)) ∧
    pderiv 6 (pderiv 4 (pderiv 5 R)) = pderiv 4 (pderiv 5 (pderiv 6 R)) ∧
    pderiv 6 (pderiv 5 (pderiv 4 R)) = pderiv 4 (pderiv 5 (pderiv 6 R)) := by
  refine ⟨?_, pc 5 4 (pderiv 6 R), ?_, ?_, ?_⟩
  · rw [pc 6 5 R]
  · rw [pc 6 4 R, pc 5 4 (pderiv 6 R)]
  · rw [pc 6 4 (pderiv 5 R), pc 6 5 R]
  · rw [pc 6 5 (pderiv 4 R), pc 6 4 R, pc 5 4 (pderiv 6 R)]

/-- `Δ = ∂₄ + ∂₅ + ∂₆`. -/
def delta456 (p : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  pderiv 4 p + pderiv 5 p + pderiv 6 p

/-- `Δ³R = 6·∂₄∂₅∂₆R`. -/
theorem delta_cube (hR : PolyMA R) :
    delta456 (delta456 (delta456 R)) = 6 * pderiv 4 (pderiv 5 (pderiv 6 R)) := by
  obtain ⟨q465, q546, q564, q645, q654⟩ := perm_triple R
  simp only [delta456, map_add, z3 hR 4 4 4 (by decide), z3 hR 4 4 5 (by decide), z3 hR 4 4 6 (by decide), z3 hR 4 5 4 (by decide), z3 hR 4 5 5 (by decide), z3 hR 4 6 4 (by decide), q465, z3 hR 4 6 6 (by decide), z3 hR 5 4 4 (by decide), z3 hR 5 4 5 (by decide), q546, z3 hR 5 5 4 (by decide), z3 hR 5 5 5 (by decide), z3 hR 5 5 6 (by decide), q564, z3 hR 5 6 5 (by decide), z3 hR 5 6 6 (by decide), z3 hR 6 4 4 (by decide), q645, z3 hR 6 4 6 (by decide), q654, z3 hR 6 5 5 (by decide), z3 hR 6 5 6 (by decide), z3 hR 6 6 4 (by decide), z3 hR 6 6 5 (by decide), z3 hR 6 6 6 (by decide)]
  ring

/-- `Δ²∂₄R = 2·∂₄∂₅∂₆R`. -/
theorem delta_sq_four (hR : PolyMA R) :
    delta456 (delta456 (pderiv 4 R)) = 2 * pderiv 4 (pderiv 5 (pderiv 6 R)) := by
  obtain ⟨q465, q546, q564, q645, q654⟩ := perm_triple R
  simp only [delta456, map_add, z3 hR 4 4 4 (by decide), z3 hR 4 5 4 (by decide), z3 hR 4 6 4 (by decide), z3 hR 5 4 4 (by decide), z3 hR 5 5 4 (by decide), q564, z3 hR 6 4 4 (by decide), q654, z3 hR 6 6 4 (by decide)]
  ring

/-- `Δ²∂₅R = 2·∂₄∂₅∂₆R`. -/
theorem delta_sq_five (hR : PolyMA R) :
    delta456 (delta456 (pderiv 5 R)) = 2 * pderiv 4 (pderiv 5 (pderiv 6 R)) := by
  obtain ⟨q465, q546, q564, q645, q654⟩ := perm_triple R
  simp only [delta456, map_add, z3 hR 4 4 5 (by decide), z3 hR 4 5 5 (by decide), q465, z3 hR 5 4 5 (by decide), z3 hR 5 5 5 (by decide), z3 hR 5 6 5 (by decide), q645, z3 hR 6 5 5 (by decide), z3 hR 6 6 5 (by decide)]
  ring

theorem pderiv_two_rename' (p : MvPolynomial (Fin 8) K) :
    pderiv (2 : Fin 4) (rename levelMap p) = rename levelMap (delta456 p) :=
  pderiv_two_rename p

/-- The `a₂³` coefficient: `∂₄∂₅∂₆R` pulled back to `Λ̃` vanishes for a type (α) rule. -/
theorem rename_triple_eq_zero (hR : PolyMA R) (hα : TypeAlpha R) :
    rename levelMap (pderiv 4 (pderiv 5 (pderiv 6 R))) = 0 := by
  have step : ∀ p : MvPolynomial (Fin 8) K, rename levelMap p = 0 →
      rename levelMap (delta456 p) = 0 := fun p hp ↦ by
    rw [← pderiv_two_rename', hp, map_zero]
  have h3 := step _ (step _ (step _ (show rename levelMap R = 0 from hα)))
  rw [delta_cube hR, map_mul] at h3
  have h6 : (rename levelMap (6 : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 4) K) ≠ 0 := by
    simp only [map_ofNat]; norm_num
  exact (mul_eq_zero.mp h3).resolve_left h6

/-- In characteristic zero, a vanishing second derivative bounds the degree by one. -/
theorem degreeOf_le_one_of_pderiv_sq {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin n) K)
    (h : pderiv i (pderiv i p) = 0) : p.degreeOf i ≤ 1 := by
  rw [degreeOf_le_iff]
  intro m hm
  by_contra hlt
  push Not at hlt
  have hmi : 2 ≤ m i := hlt
  set m' : Fin n →₀ ℕ := m - Finsupp.single i 2 with hm'
  have hm2 : m' + Finsupp.single i 1 + Finsupp.single i 1 = m := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [hm']; omega
    · simp [hm', Finsupp.single_apply, Ne.symm hj]
  have h1 := congrArg (fun q ↦ q.coeff m') h
  simp only [coeff_pderiv, hm2] at h1
  rw [show (0 : MvPolynomial (Fin n) K).coeff m' = 0 from rfl] at h1
  have hc : p.coeff m ≠ 0 := mem_support_iff.mp hm
  rcases mul_eq_zero.mp h1 with h2 | h2
  · rcases mul_eq_zero.mp h2 with h3 | h3
    · exact hc h3
    · exact Nat.cast_add_one_ne_zero _ h3
  · exact Nat.cast_add_one_ne_zero _ h2

/-- Differentiation does not raise the degree in a variable. -/
theorem degreeOf_pderiv_le' {σ : Type*} (i j : σ) (p : MvPolynomial σ K) :
    (pderiv j p).degreeOf i ≤ p.degreeOf i := by
  classical
  rw [degreeOf_le_iff]
  intro m hm
  have hc : (pderiv j p).coeff m ≠ 0 := mem_support_iff.mp hm
  rw [coeff_pderiv] at hc
  have hp : m + Finsupp.single j 1 ∈ p.support :=
    mem_support_iff.mpr (left_ne_zero_of_mul hc)
  have := monomial_le_degreeOf i hp
  have h2 : m i ≤ (m + Finsupp.single j 1 : σ →₀ ℕ) i := by simp
  omega

/-- **Level gradients of a type (α) rule are affine in `a₂`** (characteristic zero). -/
theorem lgrad_degreeOf_two (hR : PolyMA R) (hα : TypeAlpha R) {v : Fin 8}
    (hv : v = 4 ∨ v = 5) : (lgrad R v).degreeOf 2 ≤ 1 := by
  refine degreeOf_le_one_of_pderiv_sq (2 : Fin 4) _ ?_
  unfold lgrad
  rw [pderiv_two_rename', pderiv_two_rename']
  have h0 := rename_triple_eq_zero hR hα
  rcases hv with rfl | rfl
  · rw [delta_sq_four hR, map_mul, h0, mul_zero]
  · rw [delta_sq_five hR, map_mul, h0, mul_zero]

theorem pderiv_lin_last {R' : MvPolynomial (Fin 8) K} (E : ExitData R') :
    pderiv (3 : Fin 4) E.lin = rename Fin.castSucc E.eD := by
  rw [ExitData.lin, map_add, pderiv_mul, pderiv_X_self, pderiv_last_rename, pderiv_last_rename]
  simp

theorem degreeOf_rename_castSucc_two (p : MvPolynomial (Fin 3) K) :
    (rename Fin.castSucc p : MvPolynomial (Fin 4) K).degreeOf 2 = p.degreeOf 2 :=
  degreeOf_rename_of_injective (Fin.castSucc_injective 3) 2

end Triple

theorem lemma56_5Mob [CharZero K] : Lemma56_5Mob (K := K) := by
  intro R hR h1 hnC E _ _ _ _ _
  have hα := h1.1
  obtain ⟨v, hv, hlv⟩ : ∃ v : Fin 8, (v = 4 ∨ v = 5) ∧ lgrad R v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hnC ⟨hcon 4 (Or.inl rfl), hcon 5 (Or.inr rfl)⟩
  have hdeg := lgrad_degreeOf_two hR hα hv
  have hg := E.grad v
  have hne := hlv
  rw [hg] at hne
  have hl : E.lin ≠ 0 := left_ne_zero_of_mul hne
  have hr : rename Fin.castSucc (E.lam v) ≠ 0 := right_ne_zero_of_mul hne
  have hmul : (lgrad R v).degreeOf 2 = E.lin.degreeOf 2 +
      (rename Fin.castSucc (E.lam v) : MvPolynomial (Fin 4) K).degreeOf 2 := by
    rw [hg]; exact degreeOf_mul_eq hl hr
  have hlin : E.lin.degreeOf 2 ≤ 1 := by omega
  have hD : E.eD.degreeOf 2 ≤ 1 := by
    rw [← degreeOf_rename_castSucc_two, ← pderiv_lin_last]
    exact (degreeOf_pderiv_le' _ _ _).trans hlin
  refine ⟨?_, hD⟩
  have hN : (rename Fin.castSucc E.eN : MvPolynomial (Fin 4) K) =
      E.lin - rename Fin.castSucc E.eD * X 3 := by
    rw [ExitData.lin]; ring
  rw [← degreeOf_rename_castSucc_two, hN]
  refine (degreeOf_sub_le _ _ _).trans (max_le hlin ?_)
  rw [degreeOf_mul_X_of_ne _ (by decide), degreeOf_rename_castSucc_two]
  exact hD


end

end IntegrableSystems.CubeType.O2ConjS1
