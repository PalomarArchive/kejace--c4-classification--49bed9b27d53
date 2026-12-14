/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotFrobenius
public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotCommonFrame
public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotDoubleFrames

/-!
# Excluding the two-distinct-double-root additive pattern

A single common Möbius frame places the two double roots at zero and infinity.
The actual split determinants then contradict their Frobenius identity.
This implements the final algebraic contradiction of reviewed §10.5(b).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotAdditiveConflict

open Function Finset MvPolynomial O2Direct OneSlotQuadratics OneSlotPairDiscriminants
open OneSlotQuadraticFrames OneSlotQuadraticProportional OneSlotCommonFrame OneSlotClearedPaths

noncomputable section

variable {K : Type*} [Field K]

/-- The four low-coordinate scalar factors, including the transformed scalar. -/
def lowProduct (c : Fin 3 → K) (q : Fin 3 → Fin 8 → Quad K) (g : K × K × K × K)
    (j : Fin 3) : MvPolynomial (Fin 8) K :=
  C (gdet g ^ 2 * c j) * ∏ i ∈ ({0, 1, 2, 3} : Finset (Fin 8)), form (pull (q j i) g) (X i)

/-- The low-coordinate product is free of every high coordinate. -/
theorem lowProduct_free (c : Fin 3 → K) (q : Fin 3 → Fin 8 → Quad K)
    (g : K × K × K × K) (j : Fin 3) {t : Fin 8} (ht : 4 ≤ t.val) :
    pderiv t (lowProduct c q g j) = 0 := by
  unfold lowProduct
  rw [pderiv_mul, pderiv_C, zero_mul, zero_add]
  suffices h : pderiv t (∏ i ∈ ({0, 1, 2, 3} : Finset (Fin 8)), form (pull (q j i) g) (X i)) = 0 by
    rw [h, mul_zero]
  apply pderiv_prod_zero
  intro i hi
  have hi4 : i.val < 4 := by fin_cases i <;> simp_all
  have hit : i ≠ t := by intro he; subst i; omega
  simp [form, pderiv_X_of_ne hit]

/-- The active six-factor product splits into four low factors and the other two high factors. -/
theorem active_product (q : Fin 8 → Quad K) (j : Fin 3) :
    (∏ i ∈ active (high j), form (q i) (X i : MvPolynomial (Fin 8) K)) =
      (∏ i ∈ ({0, 1, 2, 3} : Finset (Fin 8)), form (q i) (X i)) *
        form (q (![5, 4, 4] j)) (X (![5, 4, 4] j)) *
        form (q (![6, 6, 5] j)) (X (![6, 6, 5] j)) := by
  have h4 : active 4 = {0, 1, 2, 3, 5, 6} := by decide
  have h5 : active 5 = {0, 1, 2, 3, 4, 6} := by decide
  have h6 : active 6 = {0, 1, 2, 3, 4, 5} := by decide
  fin_cases j <;> simp [high, h4, h5, h6] <;> ring

/-- The affine chart of a double root at zero. -/
theorem form_square (a : K) {R : Type*} [CommRing R] [Algebra K R] (x : R) :
    form (![a, 0, 0] : Quad K) x = algebraMap K R a * x ^ 2 := by simp [form]

/-- The six proposed pulled quadratic shapes are incompatible with the actual polynomial. -/
theorem normalized_conflict [Infinite K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    {c : Fin 3 → K} {q : Fin 3 → Fin 8 → Quad K} (hF : Factored P c q)
    {g : K × K × K × K} (hg : gdet g ≠ 0) {a05 a06 a14 a16 a24 a25 : K}
    (h05 : pull (q 0 5) g = ![a05, 0, 0]) (h06 : pull (q 0 6) g = ![0, 0, a06])
    (h14 : pull (q 1 4) g = ![a14, 0, 0]) (h16 : pull (q 1 6) g = ![0, 0, a16])
    (h24 : pull (q 2 4) g = ![a24, 0, 0]) (h25 : pull (q 2 5) g = ![0, 0, a25]) : False := by
  let Q := cubePull P (fun _ ↦ g)
  have hQi := irreducible_cubePull_of_det_ne_zero hirr hMA hvars (fun _ ↦ hg)
  have hQm := polyMA_cubePull P (fun _ ↦ g)
  have hQv := vars_cubePull_of_det_ne_zero hirr hMA hvars (fun _ ↦ hg)
  let A := lowProduct c q g 0 * C (a05 * a06)
  let B := lowProduct c q g 1 * C (a14 * a16)
  let C' := lowProduct c q g 2 * C (a24 * a25)
  have hfree (j : Fin 3) (a : K) (t : Fin 8) (ht : t ∈ ({4, 5, 6} : Finset (Fin 8))) :
      pderiv t (lowProduct c q g j * C a) = 0 := by
    have ht4 : 4 ≤ t.val := by fin_cases t <;> simp_all
    simp [pderiv_mul, lowProduct_free c q g j ht4]
  apply OneSlotFrobenius.incompatible_pattern
    (P := Q) (A := A) (B := B) (C' := C')
    (splitDet_ne_zero_of_irrFull hQi hQm hQv (by decide : (4 : Fin 8) ≠ 7))
    (splitDet_ne_zero_of_irrFull hQi hQm hQv (by decide : (6 : Fin 8) ≠ 7))
    (hfree 0 _) (hfree 1 _) (hfree 2 _)
  · have he := splitDet_factored_pull hMA hF hg 0
    rw [active_product] at he
    change splitDet Q 4 = _ at he
    simp only [Matrix.cons_val_zero] at he
    rw [h05, h06, form_square, form_constant] at he
    dsimp only [A, lowProduct]
    rw [he]
    simp only [map_mul, MvPolynomial.algebraMap_eq]
    ring
  · have he := splitDet_factored_pull hMA hF hg 1
    rw [active_product] at he
    change splitDet Q 5 = _ at he
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons] at he
    rw [h14, h16, form_square, form_constant] at he
    dsimp only [B, lowProduct]
    rw [he]
    simp only [map_mul, MvPolynomial.algebraMap_eq]
    ring
  · have he := splitDet_factored_pull hMA hF hg 2
    rw [active_product] at he
    change splitDet Q 6 = _ at he
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at he
    rw [h24, h25, form_square, form_constant] at he
    dsimp only [C', lowProduct]
    rw [he]
    simp only [map_mul, MvPolynomial.algebraMap_eq]
    ring

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotAdditiveConflict
