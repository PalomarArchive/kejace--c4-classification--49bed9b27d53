/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotPrivateRootPair

/-!
# Cancelling common projective quadratic roots

The finite case split for reviewed Lemma 10.3: equal root pairs give a
constant ratio, a common factor gives a linear ratio, and disjoint pairs
use the uncancelled prime-divisor argument. Output points are selected
once and work simultaneously for every private coordinate.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotQuadraticCancellation

open Function Finset MvPolynomial O2Direct OneSlotQuadratics
open OneSlotPrivateRoots OneSlotProjectiveFibres OneSlotQuadraticRootFactors
open OneSlotPrivateRootPair OneSlotSeparatedProducts OneSlotPrivateQuadratic

noncomputable section

variable {K : Type*} [Field K] {σ : Type*} [DecidableEq σ]

/-- The unordered projective root pairs coincide, counting multiplicity. -/
def Matches (u v s r : Option K) : Prop := (u = s ∧ v = r) ∨ (u = r ∧ v = s)

/-- Distinct pairs either have a single cancellable factor, or are disjoint. -/
theorem cancel_or_disjoint {u v s r : Option K} (h : ¬ Matches u v s r) :
    (u = s ∧ v ≠ r) ∨ (u = r ∧ v ≠ s) ∨ (v = s ∧ u ≠ r) ∨ (v = r ∧ u ≠ s) ∨
      (u ≠ s ∧ u ≠ r ∧ v ≠ s ∧ v ≠ r) := by
  unfold Matches at h
  by_cases h1 : u = s
  · exact Or.inl ⟨h1, fun h2 ↦ h (Or.inl ⟨h1, h2⟩)⟩
  by_cases h2 : u = r
  · exact Or.inr (Or.inl ⟨h2, fun h3 ↦ h (Or.inr ⟨h2, h3⟩)⟩)
  by_cases h3 : v = s
  · exact Or.inr (Or.inr (Or.inl ⟨h3, h2⟩))
  by_cases h4 : v = r
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, h1⟩)))
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4⟩)))

/-- One choice of two output fibres works for every private coordinate. -/
theorem factored_private_preimages [Fintype σ] [CharZero K] {P : MvPolynomial σ K}
    (hirr : Irreducible P) {o : σ} (ho : P.degreeOf o ≤ 1) (hov : o ∈ P.vars)
    (T : Finset σ) (hT : ∀ t ∈ T, P.degreeOf t ≤ 1 ∧ t ∈ P.vars ∧ t ≠ o)
    {u v s r : Option K} (hm : ¬ Matches u v s r)
    {H : RatF σ K} (hH : H ≠ 0) (hHt : ∀ t ∈ T, pderivFrac t H = 0)
    (hs : Separated (toRat (OneSlotQuadraticRootFactors.linear (pderiv o P) (evalVarZero o P) u *
        OneSlotQuadraticRootFactors.linear (pderiv o P) (evalVarZero o P) v) /
      toRat (OneSlotQuadraticRootFactors.linear (pderiv o P) (evalVarZero o P) s *
        OneSlotQuadraticRootFactors.linear (pderiv o P) (evalVarZero o P) r) * H)) :
    ∃ a b : Option K, a ≠ b ∧ ∀ t ∈ T, ∃ e f : Option K, e ≠ f ∧
      RootAt (OneSlotQuadraticRootFactors.linear (pderiv o P) (evalVarZero o P) a) t e ∧
      RootAt (OneSlotQuadraticRootFactors.linear (pderiv o P) (evalVarZero o P) b) t f := by
  let L := OneSlotQuadraticRootFactors.linear (pderiv o P) (evalVarZero o P)
  change Separated (toRat (L u * L v) / toRat (L s * L r) * H) at hs
  have hcancel {a b c : Option K} (hab : b ≠ c)
      (hsep : Separated (toRat (L a * L b) / toRat (L a * L c) * H)) :
      ∀ t ∈ T, ∃ e f : Option K, e ≠ f ∧ RootAt (L b) t e ∧ RootAt (L c) t f := by
    intro t ht
    obtain ⟨hdeg, htv, hto⟩ := hT t ht
    have hn : toRat (L a) ≠ 0 := toRat_ne_zero_iff.mpr (linear_ne_zero hirr ho hov htv hto a)
    have hsep' : Separated (toRat (L b) / toRat (L c) * H) := by
      simpa only [map_mul, mul_div_mul_left _ _ hn] using hsep
    exact linear_ratio_roots hirr ho hdeg hov htv hto hab hH (hHt t ht) hsep'
  rcases cancel_or_disjoint hm with ⟨h, hne⟩ | ⟨h, hne⟩ | ⟨h, hne⟩ | ⟨h, hne⟩ | ⟨h1,h2,h3,h4⟩
  · subst s
    exact ⟨v, r, hne, hcancel hne hs⟩
  · subst r
    refine ⟨v, s, hne, hcancel (a := u) hne ?_⟩
    simpa only [mul_comm (L s) (L u)] using hs
  · subst s
    refine ⟨u, r, hne, hcancel (a := v) hne ?_⟩
    simpa only [mul_comm (L u) (L v)] using hs
  · subst r
    refine ⟨u, s, hne, hcancel (a := v) hne ?_⟩
    simpa only [mul_comm (L u) (L v), mul_comm (L s) (L v)] using hs
  · refine ⟨u, s, h1, ?_⟩
    intro t ht
    obtain ⟨hdeg, htv, hto⟩ := hT t ht
    exact disjoint_quadratic_roots hirr ho hdeg hov htv hto h1 h2 h3 h4 hH (hHt t ht) hs

/-- Clearing with slope one and intercept `-X` recovers the scalar affine quadratic. -/
theorem numerator_one_neg_X (q : Quad K) (i : σ) :
    numerator q (1 : MvPolynomial σ K) (-X i) = rename (fun _ : Fin 1 ↦ i) (poly q) := by
  simp [numerator, poly, form]

/-- Equal projective root pairs force the scalar quadratics to be proportional. -/
theorem proportional_of_matches {i : σ} {q q' : Quad K} {c d : K} (hd : d ≠ 0)
    {u v s r : Option K} (hm : Matches u v s r)
    (hf : numerator q (1 : MvPolynomial σ K) (-X i) = C c *
      OneSlotQuadraticRootFactors.linear 1 (-X i) u * OneSlotQuadraticRootFactors.linear 1 (-X i) v)
    (hg : numerator q' (1 : MvPolynomial σ K) (-X i) = C d *
      OneSlotQuadraticRootFactors.linear 1 (-X i) s * OneSlotQuadraticRootFactors.linear 1 (-X i) r) :
    ∃ a : K, poly q = C a * poly q' := by
  refine ⟨c / d, ?_⟩
  have hcd : (C (c / d) : MvPolynomial σ K) * C d = C c := by
    rw [← map_mul, div_mul_cancel₀ _ hd]
  apply rename_injective (fun _ : Fin 1 ↦ i) (fun _ _ _ ↦ Subsingleton.elim _ _)
  rw [map_mul, rename_C, ← numerator_one_neg_X q i, ← numerator_one_neg_X q' i, hf, hg]
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [← mul_assoc, ← mul_assoc, hcd]
  · calc
      _ = C c * (OneSlotQuadraticRootFactors.linear 1 (-X i) u *
          OneSlotQuadraticRootFactors.linear 1 (-X i) v) := by ring
      _ = _ := by rw [← hcd]; ring

/-- The private-coordinate conclusion of reviewed Lemma 10.3 for every nonconstant
ratio of scalar binary quadratics, including common factors and infinity. -/
theorem quadratic_private_preimages [Fintype σ] [CharZero K] [IsAlgClosed K]
    {P : MvPolynomial σ K} (hirr : Irreducible P) {o : σ}
    (ho : P.degreeOf o ≤ 1) (hov : o ∈ P.vars)
    (T : Finset σ) (hT : ∀ t ∈ T, P.degreeOf t ≤ 1 ∧ t ∈ P.vars ∧ t ≠ o)
    {q q' : Quad K} (hq : poly q ≠ 0) (hq' : poly q' ≠ 0)
    (hnc : ¬ ∃ a : K, poly q = C a * poly q')
    {H : RatF σ K} (hH : H ≠ 0) (hHt : ∀ t ∈ T, pderivFrac t H = 0)
    (hs : Separated (form q (-toRat (evalVarZero o P) / toRat (pderiv o P)) /
      form q' (-toRat (evalVarZero o P) / toRat (pderiv o P)) * H)) :
    ∃ a b : Option K, a ≠ b ∧ ∀ t ∈ T, ∃ e f : Option K, e ≠ f ∧
      RootAt (OneSlotQuadraticRootFactors.linear (pderiv o P) (evalVarZero o P) a) t e ∧
      RootAt (OneSlotQuadraticRootFactors.linear (pderiv o P) (evalVarZero o P) b) t f := by
  obtain ⟨c, u, v, hc, hf⟩ := exists_projective_factors hq
  obtain ⟨d, s, r, hd, hg⟩ := exists_projective_factors hq'
  have hm : ¬ Matches u v s r := fun hm ↦ hnc (proportional_of_matches (i := o) hd hm (hf 1 (-X o)) (hg 1 (-X o)))
  let H' : RatF σ K := algebraMap K (RatF σ K) (c / d) * H
  have hcdr : algebraMap K (RatF σ K) (c / d) ≠ 0 := by
    intro hz
    exact div_ne_zero hc hd ((algebraMap K (RatF σ K)).injective (by simpa only [map_zero] using hz))
  have hH' : H' ≠ 0 := mul_ne_zero hcdr hH
  have hHt' : ∀ t ∈ T, pderivFrac t H' = 0 := by
    intro t ht
    simp only [H', pderivFrac_mul, pderivFrac_C, hHt t ht, zero_mul, mul_zero, add_zero]
  apply factored_private_preimages hirr ho hov T hT hm hH' hHt'
  have hA := slope_ne_zero ho hov
  have hnum : Separated (toRat (numerator q (pderiv o P) (evalVarZero o P)) /
      toRat (numerator q' (pderiv o P) (evalVarZero o P)) * H) := by
    simpa only [numerator_ratio q q' hA] using hs
  rw [hf, hg] at hnum
  have hC (a : K) : toRat (C a : MvPolynomial σ K) = algebraMap K (RatF σ K) a := rfl
  convert hnum using 1
  simp only [map_mul, hC, H', map_div₀, div_eq_mul_inv, mul_inv_rev, map_inv₀]
  ring

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotQuadraticCancellation
