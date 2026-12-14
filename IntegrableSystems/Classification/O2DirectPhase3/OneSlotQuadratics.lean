/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotFactors
public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotClearedPaths

/-!
# Scalar quadratic factors of the actual split determinants

Nonzero one-variable factors stay nonzero on a moving lower solve. This
justifies the cancellations in the reviewed square identities (§10.3).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotQuadratics

open Function Finset MvPolynomial O2Direct

noncomputable section

variable {K : Type*} [Field K]

/-- Coefficients of a binary quadratic, in descending affine degree. -/
abbrev Quad (K : Type*) := Fin 3 → K

/-- Evaluate the affine chart of a binary quadratic in a K-algebra. -/
def form {R : Type*} [CommRing R] [Algebra K R] (q : Quad K) (x : R) : R :=
  algebraMap K R (q 0) * x ^ 2 + algebraMap K R (q 1) * x + algebraMap K R (q 2)

/-- The one-variable polynomial of the same quadratic. -/
def poly (q : Quad K) : MvPolynomial (Fin 1) K := form q (X 0)

/-- Evaluation at one coordinate is an injective renaming of `poly`. -/
theorem form_X_eq_rename {σ : Type*} (q : Quad K) (i : σ) :
    form q (X i : MvPolynomial σ K) = rename (fun _ : Fin 1 ↦ i) (poly q) := by
  simp [form, poly]

/-- Quadratic evaluation commutes with algebra homomorphisms. -/
theorem map_form {R S : Type*} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (φ : R →ₐ[K] S) (q : Quad K) (x : R) : φ (form q x) = form q (φ x) := by
  simp [form]

/-- Passing to the fraction field commutes with quadratic evaluation. -/
theorem toRat_form {σ : Type*} (q : Quad K) (x : MvPolynomial σ K) :
    toRat (form q x) = form q (toRat x) :=
  map_form (IsScalarTower.toAlgHom K (MvPolynomial σ K) (RatF σ K)) q x

/-- A nonzero quadratic remains nonzero at an independent coordinate. -/
theorem form_X_ne_zero {σ : Type*} (i : σ) {q : Quad K} (hq : poly q ≠ 0) :
    form q (X i : MvPolynomial σ K) ≠ 0 := by
  rw [form_X_eq_rename]
  exact fun h ↦ hq (rename_injective _ (fun _ _ _ ↦ Subsingleton.elim _ _) (by simpa using h))

/-- A moving rational function cannot satisfy a nonzero scalar quadratic in characteristic zero. -/
theorem form_ne_zero_of_derivative [CharZero K] {σ : Type*} [DecidableEq σ]
    {y : RatF σ K} {j : σ} (hy : pderivFrac j y ≠ 0) {q : Quad K} (hq : poly q ≠ 0) :
    form q y ≠ 0 := by
  intro h
  have hd : (2 * algebraMap K (RatF σ K) (q 0) * y + algebraMap K (RatF σ K) (q 1)) *
      pderivFrac j y = 0 := by
    have hh := congrArg (pderivFrac j) h
    simp only [form, pow_two, pderivFrac_add, pderivFrac_mul,
      pderivFrac_C, pderivFrac_zero, zero_mul, zero_add, add_zero] at hh
    linear_combination hh
  have hl := (mul_eq_zero.mp hd).resolve_right hy
  have hdd := congrArg (pderivFrac j) hl
  have hconst : pderivFrac j (2 : RatF σ K) = 0 := by
    rw [show (2 : RatF σ K) = 1 + 1 by ring, pderivFrac_add, pderivFrac_one]
    simp
  simp only [pderivFrac_add, pderivFrac_mul, pderivFrac_C, hconst,
    pderivFrac_zero, zero_mul, mul_zero, zero_add, add_zero] at hdd
  have h0 : q 0 = 0 := by
    have hh := (mul_eq_zero.mp ((mul_eq_zero.mp hdd).resolve_right hy)).resolve_left (by norm_num)
    exact (algebraMap K (RatF σ K)).injective (by simpa using hh)
  have h1 : q 1 = 0 := by
    simp only [h0, map_zero, mul_zero, zero_mul, zero_add] at hl
    exact (algebraMap K (RatF σ K)).injective (by simpa using hl)
  have h2 : q 2 = 0 := by
    simp only [form, h0, h1, map_zero, zero_mul, zero_add] at h
    exact (algebraMap K (RatF σ K)).injective (by simpa using h)
  exact hq (by simp [poly, form, h0, h1, h2])

/-- Every scalar quadratic factor stays nonzero at every actual lower solve. -/
theorem form_lower_ne_zero [Infinite K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hreg : regPoly (evalP P) ≠ 0) (l : Fin 4) {q : Quad K} (hq : poly q ≠ 0) :
    form q (solCoord P ⟨11 + l.val, by omega⟩) ≠ 0 := by
  exact form_ne_zero_of_derivative
    (pderivFrac_solCoord_lower_ne_zero hirr hMA hvars hreg l (s := 4) (by decide)) hq

/-- The six coordinates on which a split determinant can depend. -/
def active (j : Fin 8) : Finset (Fin 8) := (univ.erase j).erase 7

/-- Factored determinant data with the two omitted constant factors absorbed in the scalar. -/
def Factored (P : MvPolynomial (Fin 8) K) (c : Fin 3 → K) (q : Fin 3 → Fin 8 → Quad K) : Prop :=
  (∀ j, c j ≠ 0) ∧ (∀ j i, poly (q j i) ≠ 0) ∧
    ∀ j, splitDet P (OneSlotClearedPaths.high j) = C (c j) *
      ∏ i ∈ active (OneSlotClearedPaths.high j), form (q j i) (X i)

/-- Remove the two factors in the omitted coordinates from a separated product. -/
theorem product_active (f : Fin 8 → MvPolynomial (Fin 8) K) {j : Fin 8} (hj : j ≠ 7) :
    ∏ i, f i = f j * f 7 * ∏ i ∈ active j, f i := by
  rw [← mul_prod_erase univ f (mem_univ j)]
  rw [← mul_prod_erase (univ.erase j) f (show 7 ∈ univ.erase j by simp [Ne.symm hj])]
  simp only [active, mul_assoc]

/-- The actual one-slot hypothesis supplies normalized scalar quadratic factors. -/
theorem exists_factored {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
    (hMA : PolyMA P) (hvars : P.vars = univ) (hslot : OneSlotSplitDets P) :
    ∃ c q, Factored P c q := by
  have hex : ∀ j : Fin 3, ∃ c : K, ∃ q : Fin 8 → Quad K, c ≠ 0 ∧
      (∀ i, poly (q i) ≠ 0) ∧ splitDet P (OneSlotClearedPaths.high j) =
        C c * ∏ i ∈ active (OneSlotClearedPaths.high j), form (q i) (X i) := by
    intro j
    let s := OneSlotClearedPaths.high j
    have hs : s ∈ ({4, 5, 6} : Finset (Fin 8)) := by fin_cases j <;> decide
    have hs7 : s ≠ 7 := by fin_cases j <;> decide
    obtain ⟨c, a, b, d, hc, hn, has, hbs, ha7, hb7, hD⟩ :=
      OneSlotFactors.splitDet_quadratic_product hirr hMA hvars hslot hs
    let q : Fin 8 → Quad K := fun i ↦ ![a i, b i, d i]
    have he (i : Fin 8) : form (q i) (X i : MvPolynomial (Fin 8) K) =
        C (a i) * X i ^ 2 + C (b i) * X i + C (d i) := rfl
    have hpoly : ∀ i, poly (q i) ≠ 0 := by
      intro i hz
      apply hn i
      rw [← he, form_X_eq_rename, hz, map_zero]
    have hds : d s ≠ 0 := by
      intro hz
      exact hn s (by simp [has, hbs, hz])
    have hd7 : d 7 ≠ 0 := by
      intro hz
      exact hn 7 (by simp [ha7, hb7, hz])
    refine ⟨c * d s * d 7, q, mul_ne_zero (mul_ne_zero hc hds) hd7, hpoly, ?_⟩
    simp only [← he] at hD
    rw [product_active _ hs7] at hD
    simpa only [form, q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, has, hbs, ha7, hb7, map_zero, zero_mul, zero_add,
      MvPolynomial.algebraMap_eq, map_mul, mul_assoc] using hD
  choose c q hc hq hD using hex
  exact ⟨c, q, hc, hq, hD⟩

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotQuadratics
