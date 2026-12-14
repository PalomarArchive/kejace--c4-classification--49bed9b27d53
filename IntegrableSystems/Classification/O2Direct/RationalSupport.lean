/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2Direct.FracPDeriv

/-!
# Renaming and variable support of rational functions

Elementary support tools for the reviewed O2 one-slot separation argument.
Injective coordinate renamings extend to fraction fields, commute with the
corresponding partial derivatives, and omit all other coordinates. In
characteristic zero, vanishing derivatives recover the smaller rational
function field. No consistency or classification conclusion is asserted here.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Direct.RationalSupport

open Function Finset MvPolynomial

noncomputable section

variable {K : Type*} [Field K] {σ τ υ : Type*}

/-- Injective coordinate renaming extended to rational function fields. -/
def ratRename (f : σ ↪ τ) : RatF σ K →ₐ[K] RatF τ K := by
  classical
  exact IsFractionRing.liftAlgHom
    (g := (IsScalarTower.toAlgHom K (MvPolynomial τ K) (RatF τ K)).comp (rename f))
    (fun _ _ h ↦ rename_injective f f.injective (toRat_injective h))

/-- Rational renaming agrees with polynomial renaming on the polynomial subring. -/
@[simp] theorem ratRename_toRat (f : σ ↪ τ) (P : MvPolynomial σ K) :
    ratRename f (toRat P) = toRat (rename f P) := by
  classical
  unfold ratRename
  exact IsFractionRing.lift_algebraMap
    (fun _ _ h ↦ rename_injective f f.injective (toRat_injective h)) P

/-- An injective coordinate renaming remains injective on fraction fields. -/
theorem ratRename_injective (f : σ ↪ τ) : Function.Injective (ratRename (K := K) f) :=
  (ratRename f).toRingHom.injective

/-- Successive rational coordinate renamings compose as their coordinate embeddings do. -/
theorem ratRename_comp (f : σ ↪ τ) (g : τ ↪ υ) (r : RatF σ K) :
    ratRename g (ratRename f r) = ratRename (f.trans g) r := by
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial σ K) r
  change ratRename g (ratRename f (toRat p / toRat q)) = _
  simp only [map_div₀, ratRename_toRat, rename_rename]
  rfl

variable [DecidableEq σ] [DecidableEq τ]

/-- Rational renaming commutes with a partial derivative in a retained coordinate. -/
theorem pderivFrac_ratRename (f : σ ↪ τ) (i : σ) (r : RatF σ K) :
    pderivFrac (f i) (ratRename f r) = ratRename f (pderivFrac i r) := by
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial σ K) r
  change pderivFrac (f i) (ratRename f (toRat p / toRat q)) = _
  simp only [map_div₀, ratRename_toRat, pderivFrac_div, pderivFrac_toRat,
    pderiv_rename f.injective, map_sub, map_mul, map_pow]

omit [DecidableEq σ] in
private theorem pderiv_rename_omitted (f : σ ↪ τ) {j : τ} (hj : j ∉ Set.range f)
    (P : MvPolynomial σ K) : pderiv j (rename f P) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename f P h)
  exact hj ⟨i, hi⟩

omit [DecidableEq σ] in
/-- Renamed rational functions are independent of coordinates outside the embedding. -/
theorem pderivFrac_ratRename_omitted (f : σ ↪ τ) {j : τ} (hj : j ∉ Set.range f)
    (r : RatF σ K) : pderivFrac j (ratRename f r) = 0 := by
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial σ K) r
  change pderivFrac j (ratRename f (toRat p / toRat q)) = 0
  simp only [map_div₀, ratRename_toRat, pderivFrac_div, pderivFrac_toRat,
    pderiv_rename_omitted f hj, toRat_zero, zero_mul, mul_zero, sub_zero, zero_div]

/-- A zero derivative in a retained coordinate can be pulled back through renaming. -/
theorem pderivFrac_ratRename_eq_zero_iff (f : σ ↪ τ) (i : σ) (r : RatF σ K) :
    pderivFrac (f i) (ratRename f r) = 0 ↔ pderivFrac i r = 0 := by
  rw [pderivFrac_ratRename]
  exact map_eq_zero_iff _ (ratRename_injective f)

omit [DecidableEq σ] in
/-- In characteristic zero, derivative support inside a finite coordinate embedding
places a rational function in the image of the smaller rational function field. -/
theorem exists_ratRename_of_derivatives_eq_zero [CharZero K] [Fintype σ]
    (f : σ ↪ τ) {r : RatF τ K} (hr : ∀ j, j ∉ Set.range f → pderivFrac j r = 0) :
    ∃ s : RatF σ K, ratRename f s = r := by
  obtain ⟨p, q, _, _, hp, hq, hrpq⟩ :=
    exists_vars_subset_of_pderivFrac_eq_zero (S := univ.map f) (by
      intro j hj
      apply hr j
      simpa only [Finset.mem_map, Finset.mem_univ, true_and, Set.mem_range] using hj)
  have hrange : ∀ P : MvPolynomial τ K, P.vars ⊆ univ.map f →
      ↑P.vars ⊆ Set.range f := by
    intro P hP j hj
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp (hP hj)
    exact ⟨i, hi⟩
  obtain ⟨p', hp'⟩ := exists_rename_eq_of_vars_subset_range p f f.injective (hrange p hp)
  obtain ⟨q', hq'⟩ := exists_rename_eq_of_vars_subset_range q f f.injective (hrange q hq)
  refine ⟨toRat p' / toRat q', ?_⟩
  rw [map_div₀, ratRename_toRat, ratRename_toRat, hp', hq', ← hrpq]

/-- A rational function whose every partial derivative vanishes is a field constant. -/
theorem exists_const_of_derivatives_eq_zero [CharZero K] {r : RatF σ K}
    (hr : ∀ i, pderivFrac i r = 0) : ∃ c : K, r = algebraMap K (RatF σ K) c := by
  obtain ⟨p, q, _, _, hp, hq, hrpq⟩ :=
    exists_vars_subset_of_pderivFrac_eq_zero (S := ∅) (fun i _ ↦ hr i)
  have hp' : p = C (p.coeff 0) := vars_eq_empty_iff_eq_C.mp (Finset.subset_empty.mp hp)
  have hq' : q = C (q.coeff 0) := vars_eq_empty_iff_eq_C.mp (Finset.subset_empty.mp hq)
  refine ⟨p.coeff 0 / q.coeff 0, ?_⟩
  rw [hrpq, map_div₀]
  conv_lhs => rw [hp', hq']
  rfl

/-- A one-variable rational function with zero second derivative is affine. -/
theorem exists_affine_of_second_derivative_eq_zero [CharZero K] (v : σ) {r : RatF σ K}
    (hother : ∀ j, j ≠ v → pderivFrac j r = 0)
    (h2 : pderivFrac v (pderivFrac v r) = 0) :
    ∃ a b : K, r = algebraMap K (RatF σ K) a * toRat (X v) +
      algebraMap K (RatF σ K) b := by
  obtain ⟨a, ha⟩ := exists_const_of_derivatives_eq_zero (r := pderivFrac v r) (by
    intro j
    by_cases hj : j = v
    · subst j; exact h2
    · rw [pderivFrac_comm, hother j hj, pderivFrac_zero])
  obtain ⟨b, hb⟩ := exists_const_of_derivatives_eq_zero
    (r := r - algebraMap K (RatF σ K) a * toRat (X v)) (by
      intro j
      rw [pderivFrac_sub, pderivFrac_mul, pderivFrac_C, pderivFrac_X]
      by_cases hj : j = v
      · subst j; simp [ha]
      · simp [Ne.symm hj, hother j hj])
  exact ⟨a, b, by linear_combination hb⟩

end

end IntegrableSystems.CubeType.O2Direct.RationalSupport
