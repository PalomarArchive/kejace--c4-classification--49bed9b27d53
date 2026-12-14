/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotQuadraticFrames
public import IntegrableSystems.Classification.O2DirectPhase3.SplitDetMobius
public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotMultiplicativeEnd
public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotAdditiveEnd

/-!
# Applying a common frame to the actual one-slot factors

The factor-by-factor form of the reviewed covariance law (dossier §10.1).
It connects scalar quadratic normalization to the two checked endgames.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotCommonFrame

open Function Finset MvPolynomial O2Direct
open OneSlotQuadratics OneSlotQuadraticFrames OneSlotClearedPaths SplitDetMobius

noncomputable section

variable {K : Type*} [Field K]

/-- The two reviewed coordinate enumerations agree. -/
theorem high_eq (j : Fin 3) : OneSlotAdditiveForm.high j = high j := by fin_cases j <;> rfl

/-- A binary quadratic pullback is denominator-cleared affine composition. -/
theorem pull_form {F : Type*} [Field F] [Algebra K F] (q : Quad K) (g : K × K × K × K)
    (x : F) (hd : den g x ≠ 0) : form (pull q g) x = den g x ^ 2 * form q (val g x) := by
  simp only [form, pull, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, map_add, map_mul, map_pow, map_ofNat, SplitDetMobius.val]
  field_simp
  simp only [den]
  ring

/-- Exact covariance of all six scalar factors of an actual split determinant. -/
theorem splitDet_factored_pull [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) {c : Fin 3 → K} {q : Fin 3 → Fin 8 → Quad K} (hF : Factored P c q)
    {g : K × K × K × K} (hg : gdet g ≠ 0) (j : Fin 3) :
    splitDet (cubePull P (fun _ ↦ g)) (high j) =
      C (gdet g ^ 2 * c j) * ∏ i ∈ active (high j), form (pull (q j i) g) (X i) := by
  let : Infinite (RatF (Fin 8) K) := Infinite.of_injective
    (algebraMap K (RatF (Fin 8) K)) (algebraMap K (RatF (Fin 8) K)).injective
  have hden : ∀ i : Fin 8, den g (toRat (X i)) ≠ 0 := fun i ↦ by
    rw [← toRat_denPoly]
    exact toRat_ne_zero_iff.mpr (denPoly_ne_zero hg i)
  have hj : high j ≠ 7 := by fin_cases j <;> decide
  have heval (Q : MvPolynomial (Fin 8) K) : aeval (fun i ↦ toRat (X i)) Q = toRat Q := by
    simpa only [rename_id, AlgHom.id_apply, id_eq] using (toRat_rename id Q).symm
  have he := aeval_splitDet_cubePull hMA g hj (fun i ↦ toRat (X i)) hden
  rw [heval, hF.2.2 j] at he
  simp only [map_mul, map_prod, aeval_C, map_form, aeval_X] at he
  apply toRat_injective
  rw [he]
  have hC (a : K) : toRat (C a : MvPolynomial (Fin 8) K) = algebraMap K (RatF (Fin 8) K) a := rfl
  simp only [map_mul, map_prod, toRat_form, hC, map_pow, pull_form _ _ _ (hden _),
    prod_mul_distrib, prod_pow, active]
  ring

/-- Pulling a scalar multiple of a linear affine quadratic keeps its explicit normal form. -/
theorem form_linear (a : K) {R : Type*} [CommRing R] [Algebra K R] (x : R) :
    form (![0, a, 0] : Quad K) x = algebraMap K R a * x := by simp [form]

/-- Pulling a scalar multiple of a constant affine quadratic keeps its explicit normal form. -/
theorem form_constant (a : K) {R : Type*} [CommRing R] [Algebra K R] (x : R) :
    form (![0, 0, a] : Quad K) x = algebraMap K R a := by simp [form]

/-- The active coordinate monomial is exactly the multiplicative frame monomial. -/
theorem active_X_product (j : Fin 3) :
    (∏ i ∈ active (high j), (X i : MvPolynomial (Fin 8) K)) =
      OneSlotMultiplicativeFrame.baseProduct * OneSlotMultiplicativeFrame.otherProduct j := by
  have h4 : active 4 = {0, 1, 2, 3, 5, 6} := by decide
  have h5 : active 5 = {0, 1, 2, 3, 4, 6} := by decide
  have h6 : active 6 = {0, 1, 2, 3, 4, 5} := by decide
  fin_cases j <;> simp [high, h4, h5, h6, OneSlotMultiplicativeFrame.baseProduct,
    OneSlotMultiplicativeFrame.otherProduct] <;> ring

/-- A common linear normalization of all active quadratics is the actual multiplicative frame. -/
theorem multiplicative_of_pulls [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) {c : Fin 3 → K} {q : Fin 3 → Fin 8 → Quad K} (hF : Factored P c q)
    {g : K × K × K × K} (hg : gdet g ≠ 0)
    (hpull : ∀ j i, i ∈ active (high j) → ∃ a : K, pull (q j i) g = ![0, a, 0]) :
    OneSlotMultiplicativeFrame.Frame (cubePull P (fun _ ↦ g)) := by
  let a := fun j i ↦ pull (q j i) g 1
  have hf j i (hi : i ∈ active (high j)) :
      form (pull (q j i) g) (X i : MvPolynomial (Fin 8) K) = C (a j i) * X i := by
    obtain ⟨b, hb⟩ := hpull j i hi
    simp [a, hb, form]
  refine ⟨fun j ↦ gdet g ^ 2 * c j * ∏ i ∈ active (high j), a j i, ?_⟩
  intro j
  rw [high_eq]
  rw [splitDet_factored_pull hMA hF hg j]
  rw [Finset.prod_congr rfl (hf j), prod_mul_distrib, ← map_prod,
    active_X_product, map_mul]
  simp only [map_mul]
  ring

/-- A finite product with every partial derivative zero has zero partial derivative. -/
theorem pderiv_prod_zero {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 8) K)
    (t : Fin 8) (hf : ∀ i ∈ s, pderiv t (f i) = 0) : pderiv t (∏ i ∈ s, f i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, pderiv_mul, hf i (mem_insert_self i s),
      ih (fun j hj ↦ hf j (mem_insert_of_mem hj)), zero_mul, mul_zero, add_zero]

/-- A common constant normalization of the high-coordinate factors is the actual additive frame. -/
theorem additive_of_pulls [Infinite K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) {c : Fin 3 → K} {q : Fin 3 → Fin 8 → Quad K} (hF : Factored P c q)
    {g : K × K × K × K} (hg : gdet g ≠ 0)
    (hpull : ∀ j k, high k ∈ active (high j) → ∃ a : K, pull (q j (high k)) g = ![0, 0, a]) :
    ∀ j k : Fin 3, (splitDet (cubePull P (fun _ ↦ g)) (high j)).degreeOf (high k) = 0 := by
  intro j k
  have hd : pderiv (high k) (splitDet (cubePull P (fun _ ↦ g)) (high j)) = 0 := by
    rw [splitDet_factored_pull hMA hF hg j, pderiv_mul, pderiv_C, zero_mul, zero_add]
    suffices h : pderiv (high k) (∏ i ∈ active (high j), form (pull (q j i) g) (X i)) = 0 by
      rw [h, mul_zero]
    apply pderiv_prod_zero
    intro i hi
    by_cases hik : i = high k
    · subst i
      obtain ⟨a, ha⟩ := hpull j k hi
      simp [ha, form]
    · simp [form, pderiv_X, hik]
  simpa only [mem_vars_iff_degreeOf_ne_zero, not_not] using notMem_vars_of_pderiv_eq_zero hd

/-- Globally proportional nonsquare factors admit one common multiplicative frame. -/
theorem multiplicative_of_proportional [Infinite K] [CharZero K] [IsAlgClosed K]
    {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) {c : Fin 3 → K}
    {q : Fin 3 → Fin 8 → Quad K} (hF : Factored P c q) {Q : Quad K}
    (hQ : OneSlotPairDiscriminants.discr Q ≠ 0)
    (hprop : ∀ j i, i ∈ active (high j) → ∃ a : K, q j i = fun k ↦ a * Q k) :
    ∃ g : K × K × K × K, gdet g ≠ 0 ∧ OneSlotMultiplicativeFrame.Frame (cubePull P (fun _ ↦ g)) := by
  obtain ⟨g, b, hg, _, hb⟩ := exists_multiplicative_frame hQ
  refine ⟨g, hg, multiplicative_of_pulls hMA hF hg ?_⟩
  intro j i hi
  obtain ⟨a, ha⟩ := hprop j i hi
  refine ⟨a * b, ?_⟩
  rw [ha, pull_smul, hb]
  funext k
  fin_cases k <;> simp

/-- Globally proportional double-root high factors admit one common additive frame. -/
theorem additive_of_proportional [Infinite K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) {c : Fin 3 → K}
    {q : Fin 3 → Fin 8 → Quad K} (hF : Factored P c q) {Q : Quad K}
    (hQ : poly Q ≠ 0) (hdisc : OneSlotPairDiscriminants.discr Q = 0)
    (hprop : ∀ j k, high k ∈ active (high j) → ∃ a : K, q j (high k) = fun i ↦ a * Q i) :
    ∃ g : K × K × K × K, gdet g ≠ 0 ∧ ∀ j k : Fin 3,
      (splitDet (cubePull P (fun _ ↦ g)) (high j)).degreeOf (high k) = 0 := by
  obtain ⟨g, b, hg, _, hb⟩ := exists_additive_frame hQ hdisc
  refine ⟨g, hg, additive_of_pulls hMA hF hg ?_⟩
  intro j k hk
  obtain ⟨a, ha⟩ := hprop j k hk
  refine ⟨a * b, ?_⟩
  rw [ha, pull_smul, hb]
  funext i
  fin_cases i <;> simp

/-- The multiplicative proportional-factor outcome closes with the actual E2 conclusion. -/
theorem escapeE2_of_proportional [Infinite K] [CharZero K] [IsAlgClosed K]
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (hGA : GenericAgree (evalP P)) {c : Fin 3 → K}
    {q : Fin 3 → Fin 8 → Quad K} (hF : Factored P c q) {Q : Quad K}
    (hQ : OneSlotPairDiscriminants.discr Q ≠ 0)
    (hprop : ∀ j i, i ∈ active (high j) → ∃ a : K, q j i = fun k ↦ a * Q k) : EscapeE2_12_24 P := by
  obtain ⟨g, hg, hframe⟩ := multiplicative_of_proportional hMA hF hQ hprop
  exact OneSlotMultiplicativeEnd.escapeE2_of_common_frame hirr hMA hvars hGA hg hframe

/-- The additive proportional-factor outcome closes the direct classification outside E2. -/
theorem irrClass_of_proportional [Infinite K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (hGA : GenericAgree (evalP P)) (hNE2 : ¬ EscapeE2 P)
    {c : Fin 3 → K} {q : Fin 3 → Fin 8 → Quad K} (hF : Factored P c q) {Q : Quad K}
    (hQ : poly Q ≠ 0) (hdisc : OneSlotPairDiscriminants.discr Q = 0)
    (hprop : ∀ j k, high k ∈ active (high j) → ∃ a : K, q j (high k) = fun i ↦ a * Q i) :
    O2Thm5Statement.IrrClass P := by
  obtain ⟨g, hg, hfree⟩ := additive_of_proportional hMA hF hQ hdisc hprop
  exact OneSlotAdditiveEnd.irrClass_of_additive_frame hirr hMA hvars hGA hNE2 hg (by simpa only [high_eq] using hfree)

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotCommonFrame
