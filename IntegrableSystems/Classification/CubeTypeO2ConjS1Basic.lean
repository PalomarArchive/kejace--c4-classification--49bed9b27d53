module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Defs
public import IntegrableSystems.Classification.CubeTypeO2Residual

/-!
# S1 (`ConjS1`): basic lemmas (O2F-61, O2F-62, O2F-64, O2F-72)

* `pderiv_rename_sum`: the chain rule for `rename`.
* `inW2_iff_lgrad` (O2F-61): for a multiaffine rule of type (α), order two along `Λ̃` is the
  vanishing of all transverse gradients `lgrad R v`.
* O2F-62, the corner reversal `ρ`: `inW2_revPoly_iff`, `lgrad_revPoly`, `orderOne_revPoly_iff`,
  `not_subC_revPoly` (Proposition 24.2 (C)).
* `false_of_dvd_missing` (O2F-64): a non-unit factor missing a variable contradicts irreducible
  and full support.
* `eq_zero_of_noX7_mem_pow_three` (O2F-72, Lemma 45.1).

Not claimed: `ConjS1`, any of the named Props of `CubeTypeO2ConjS1`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS CornerReversal

noncomputable section

/-- The chain rule for `rename`. -/
theorem pderiv_rename_sum {σ τ K : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq τ] [CommRing K]
    (f : σ → τ) (j : τ) (p : MvPolynomial σ K) :
    pderiv j (rename f p) = ∑ i, if f i = j then rename f (pderiv i p) else 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  | mul_X p i hp =>
    have h1 : ∀ i' : σ, pderiv i' (p * X i) = p * (if i' = i then 1 else 0) + X i * pderiv i' p := by
      intro i'
      rw [pderiv_mul, pderiv_X]
      by_cases h : i' = i <;> simp [h] <;> ring
    rw [map_mul, rename_X, pderiv_mul, hp, pderiv_X]
    simp only [h1, map_add, map_mul, rename_X]
    have h2 : ∀ i' : σ, (if f i' = j then rename f p * rename f (if i' = i then (1 : MvPolynomial σ K) else 0) +
        X (f i) * rename f (pderiv i' p) else 0) =
        (if i' = i then (if f i = j then rename f p else 0) else 0) +
        X (f i) * (if f i' = j then rename f (pderiv i' p) else 0) := by
      intro i'
      by_cases h : i' = i
      · subst h; by_cases h' : f i' = j <;> simp [h']
      · by_cases h' : f i' = j <;> simp [h, h']
    simp only [h2, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Pi.single_apply]
    rw [mul_comm, add_comm]
    by_cases h : f i = j <;> simp [h, eq_comm]

variable {K : Type*} [Field K]

/-! ## O2F-61 -/

/-- `rename levelSec` of the level polynomial is the double block collapse. -/
theorem tauB_tauB_eq_rename_levelSec (p : MvPolynomial (Fin 8) K) :
    tauB 1 2 3 (tauB 4 5 6 p) = rename levelSec (rename levelMap p) := by
  rw [← rename_levelSec_levelMap, rename_rename]

/-- **Order two along `Λ̃` is the vanishing of the transverse gradient** (for multiaffine rules
of type (α)). -/
theorem inW2_iff_lgrad {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (hα : TypeAlpha R) :
    InW2 R ↔ ∀ v, lgrad R v = 0 := by
  constructor
  · intro h v
    have := pderiv_mem_pow (I := levelIdeal (K := K)) v 1 R (by simpa [InW2] using h)
    exact rename_levelMap_eq_zero_of_mem (by simpa using this)
  · intro hg
    have hA : ∀ v, Aff v R := fun v => aff_of_degreeOf_le (hR v)
    have h0 : tauB 1 2 3 (tauB 4 5 6 R) = 0 :=
      tauB_tauB_eq_zero_of_mem (typeAlpha_iff_mem_levelIdeal.mp hα)
    have hd : ∀ k, tauB 1 2 3 (tauB 4 5 6 (pderiv k R)) = 0 := fun k => by
      rw [tauB_tauB_eq_rename_levelSec]
      have : rename levelMap (pderiv k R) = 0 := hg k
      rw [this, map_zero]
    have t1 := tauB_one_eq_zero hA h0 (hd 4) (hd 5)
    have t2 := tauB_two_eq_zero hA h0 (hd 1) (hd 2)
    have hdec := block_decomp (i := 1) (j := 2) (c := 3) (by decide) (by decide) (by decide)
      (hA 1) (hA 2) (hA 3) t1
    have tα : tauB 4 5 6 (cA 1 2 3 R) = 0 := by
      rw [tauB_two_cA, t2]; simp [cA, d00, d11]
    have tβ : tauB 4 5 6 (cB 1 2 3 R) = 0 := by
      rw [tauB_two_cB, t2]; simp [cB, d10, d01]
    have αA : ∀ v : Fin 8, v ≠ 1 → v ≠ 2 → v ≠ 3 → Aff v (cA 1 2 3 R) := fun v h1 h2 h3 =>
      cA_aff h1.symm h2.symm h3.symm (hA v)
    have βA : ∀ v : Fin 8, v ≠ 1 → v ≠ 2 → v ≠ 3 → Aff v (cB 1 2 3 R) := fun v h1 h2 h3 =>
      cB_aff h1.symm h2.symm h3.symm (hA v)
    have hα' := block_decomp (i := 4) (j := 5) (c := 6) (by decide) (by decide) (by decide)
      (αA 4 (by decide) (by decide) (by decide)) (αA 5 (by decide) (by decide) (by decide))
      (αA 6 (by decide) (by decide) (by decide)) tα
    have hβ' := block_decomp (i := 4) (j := 5) (c := 6) (by decide) (by decide) (by decide)
      (βA 4 (by decide) (by decide) (by decide)) (βA 5 (by decide) (by decide) (by decide))
      (βA 6 (by decide) (by decide) (by decide)) tβ
    have mI : ∀ (i j : Fin 8), (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) ∨ (i = 4 ∧ j = 6) ∨
        (i = 5 ∧ j = 6) → (X i - X j : MvPolynomial (Fin 8) K) ∈ levelIdeal (K := K) := by
      intro i j h
      refine Ideal.subset_span ?_
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    have mA : cA 1 2 3 R ∈ levelIdeal (K := K) := by
      rw [hα']
      exact add_mem (Ideal.mul_mem_right _ _ (mI 4 6 (by simp)))
        (Ideal.mul_mem_right _ _ (mI 5 6 (by simp)))
    have mB : cB 1 2 3 R ∈ levelIdeal (K := K) := by
      rw [hβ']
      exact add_mem (Ideal.mul_mem_right _ _ (mI 4 6 (by simp)))
        (Ideal.mul_mem_right _ _ (mI 5 6 (by simp)))
    unfold InW2
    rw [hdec, pow_two]
    exact add_mem (Ideal.mul_mem_mul (mI 1 3 (by simp)) mA) (Ideal.mul_mem_mul (mI 2 3 (by simp)) mB)

/-! ## O2F-62: the corner reversal -/

/-- The corner reversal preserves the level ideal. -/
theorem rename_rev_mem_levelIdeal_pow {R : MvPolynomial (Fin 8) K} {n : ℕ}
    (h : R ∈ levelIdeal (K := K) ^ n) : rename Fin.rev R ∈ levelIdeal (K := K) ^ n := by
  have hle : Ideal.map (rename Fin.rev : MvPolynomial (Fin 8) K →ₐ[K] _) (levelIdeal (K := K)) ≤
      levelIdeal (K := K) := by
    rw [levelIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨x, hx, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    have m1 : (X 4 - X 6 : MvPolynomial (Fin 8) K) ∈ levelIdeal (K := K) :=
      Ideal.subset_span (by simp)
    have m2 : (X 5 - X 6 : MvPolynomial (Fin 8) K) ∈ levelIdeal (K := K) :=
      Ideal.subset_span (by simp)
    have m3 : (X 1 - X 3 : MvPolynomial (Fin 8) K) ∈ levelIdeal (K := K) :=
      Ideal.subset_span (by simp)
    have m4 : (X 2 - X 3 : MvPolynomial (Fin 8) K) ∈ levelIdeal (K := K) :=
      Ideal.subset_span (by simp)
    rcases hx with rfl | rfl | rfl | rfl
    · have : (rename Fin.rev (X 1 - X 3 : MvPolynomial (Fin 8) K)) = -(X 4 - X 6) := by
        simp [Fin.rev]
      rw [SetLike.mem_coe, this]; exact neg_mem m1
    · have : (rename Fin.rev (X 2 - X 3 : MvPolynomial (Fin 8) K)) = (X 5 - X 6) - (X 4 - X 6) := by
        simp [Fin.rev]
      rw [SetLike.mem_coe, this]; exact sub_mem m2 m1
    · have : (rename Fin.rev (X 4 - X 6 : MvPolynomial (Fin 8) K)) = -(X 1 - X 3) := by
        simp [Fin.rev]
      rw [SetLike.mem_coe, this]; exact neg_mem m3
    · have : (rename Fin.rev (X 5 - X 6 : MvPolynomial (Fin 8) K)) = (X 2 - X 3) - (X 1 - X 3) := by
        simp [Fin.rev]
      rw [SetLike.mem_coe, this]; exact sub_mem m4 m3
  have := Ideal.mem_map_of_mem (rename Fin.rev : MvPolynomial (Fin 8) K →ₐ[K] _) h
  rw [Ideal.map_pow] at this
  exact Ideal.pow_right_mono hle n this
  
/-- `InW2` is invariant under the corner reversal. -/
theorem inW2_revPoly_iff (R : MvPolynomial (Fin 8) K) :
    InW2 (revPoly R) ↔ InW2 R := by
  unfold InW2 revPoly
  refine ⟨fun h => ?_, rename_rev_mem_levelIdeal_pow⟩
  have := rename_rev_mem_levelIdeal_pow h
  rwa [rename_rename, show (Fin.rev ∘ Fin.rev : Fin 8 → Fin 8) = id from
    funext fun i => Fin.rev_rev i, rename_id_apply] at this

/-- Transverse gradient of the reversed rule. -/
theorem lgrad_revPoly (R : MvPolynomial (Fin 8) K) (v : Fin 8) :
    lgrad (revPoly R) v = rename Fin.rev (lgrad R (Fin.rev v)) := by
  unfold lgrad revPoly
  rw [pderiv_rename_sum, Finset.sum_eq_single (Fin.rev v)]
  · rw [if_pos (Fin.rev_rev v), rename_rename, rename_rename, O2Residual.levelMap_comp_rev]
  · intro b _ hb
    rw [if_neg]
    intro h
    exact hb (by rw [← h, Fin.rev_rev])
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The transverse gradients of a type (α) rule satisfy the level relations. -/
theorem lgrad_sum_eq_zero {R : MvPolynomial (Fin 8) K} (hα : TypeAlpha R) (j : Fin 4) :
    ∑ v, (if levelMap v = j then lgrad R v else 0) = 0 := by
  have := pderiv_rename_sum levelMap j R
  rw [show rename levelMap R = 0 from hα, map_zero] at this
  exact this.symm

/-- Order one is invariant under the corner reversal. -/
theorem orderOne_revPoly_iff {R : MvPolynomial (Fin 8) K} :
    OrderOne (revPoly R) ↔ OrderOne R := by
  unfold OrderOne
  rw [O2Residual.typeAlpha_revPoly_iff, inW2_revPoly_iff]

/-- **Proposition 24.2 (C)**: if `H ≡ 0` for `R`, then not for `ρR`. -/
theorem not_subC_revPoly {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (h1 : OrderOne R)
    (hC : SubC R) : ¬ SubC (revPoly R) := by
  rintro ⟨h4, h5⟩
  rw [lgrad_revPoly] at h4 h5
  have g3 : lgrad R 3 = 0 := rename_injective _ (Fin.rev_injective) (by simpa using h4)
  have g2 : lgrad R 2 = 0 := rename_injective _ (Fin.rev_injective) (by simpa using h5)
  obtain ⟨g4, g5⟩ := hC
  have e0 := lgrad_sum_eq_zero h1.1 0
  have e1 := lgrad_sum_eq_zero h1.1 1
  have e2 := lgrad_sum_eq_zero h1.1 2
  have e3 := lgrad_sum_eq_zero h1.1 3
  simp [Fin.sum_univ_succ, levelMap] at e0 e1 e2 e3
  apply h1.2
  rw [inW2_iff_lgrad hR h1.1]
  intro v
  fin_cases v <;> simp_all
  
/-! ## O2F-64 -/

/-- A non-unit factor missing a variable contradicts irreducibility and full support. -/
theorem false_of_dvd_missing {R f : MvPolynomial (Fin 8) K} (hf : f ∣ R) (hu : ¬ IsUnit f)
    (hv : ∃ v, v ∉ f.vars) (hirr : Irreducible R) (hfull : R.vars = Finset.univ) : False := by
  obtain ⟨g, rfl⟩ := hf
  rcases hirr.isUnit_or_isUnit rfl with h | h
  · exact hu h
  · obtain ⟨c, -, rfl⟩ := (isUnit_iff_eq_C_of_isReduced).mp h
    obtain ⟨v, hv⟩ := hv
    have : v ∈ (f * C c).vars := by rw [hfull]; exact Finset.mem_univ v
    have h2 := vars_mul f (C c)
    rw [vars_C] at h2
    exact hv (by simpa using h2 this)

/-! ## O2F-72 -/

/-- **Lemma 45.1**: a multiaffine polynomial in `levelIdeal ^ 3` is zero (no `X₇` hypothesis is
needed). -/
theorem eq_zero_of_noX7_mem_pow_three {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (_h7 : (7 : Fin 8) ∉ R.vars) (h : R ∈ levelIdeal (K := K) ^ 3) : R = 0 :=
  eq_zero_of_mem_levelIdeal_pow_three hR h

end

end IntegrableSystems.CubeType.O2ConjS1
