/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotPairCoefficients
public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotQuadratics

/-!
# Equal pair discriminants for actual one-slot factor data

The first assertion of the reviewed pair lemma (§10.4): a double root on
one side occurs exactly when it occurs on the other. The comparison is
made for the actual split determinants and the extracted scalar factors.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotPairDiscriminants

open Function Finset MvPolynomial O2Direct
open OneSlotPair OneSlotAdditivePair OneSlotPairCoefficients OneSlotQuadratics

noncomputable section

variable {K : Type*} [Field K]

/-- Discriminant in one coordinate, written without coefficient extraction. -/
def delta (j : Fin 8) (D : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  pderiv j D ^ 2 - 2 * D * pderiv j (pderiv j D)

/-- Scalar discriminant of a binary quadratic. -/
def discr (q : Quad K) : K := q 1 ^ 2 - 4 * q 0 * q 2

/-- A quadratic with free coefficients has its ordinary discriminant. -/
theorem delta_neg_quadratic (j : Fin 8) {A B C' : MvPolynomial (Fin 8) K}
    (hA : pderiv j A = 0) (hB : pderiv j B = 0) (hC : pderiv j C' = 0) :
    delta j (-(A + B * X j + C' * X j ^ 2)) = B ^ 2 - 4 * A * C' := by
  simp only [delta, pow_two, map_neg, map_add, pderiv_mul, hA, hB, hC,
    pderiv_X_self, zero_mul, mul_zero, zero_add, add_zero, mul_one, one_mul]
  ring

/-- The two actual pair discriminants coincide by the Plücker relation. -/
theorem pair_delta_eq {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    {j k : Fin 8} (hjk : j ≠ k) (hj7 : j ≠ 7) (hk7 : k ≠ 7) :
    delta k (splitDet P j) = delta j (splitDet P k) := by
  obtain ⟨q, hform, hf⟩ := exists_rule hMA j k
  rw [splitDet_first hMA hjk hj7 hk7 hform (fun i ↦ (hf i).1),
    splitDet_second hMA hjk hj7 hk7 hform (fun i ↦ (hf i).2)]
  have hwj (a b : Fin 4) := pderiv_wronskian_eq_zero (hf a).1 (hf b).1
  have hwk (a b : Fin 4) := pderiv_wronskian_eq_zero (hf a).2 (hf b).2
  rw [delta_neg_quadratic k (hwk 0 1) (by simp only [map_add, hwk, zero_add]) (hwk 2 3),
    delta_neg_quadratic j (hwj 0 2) (by simp only [map_sub, hwj, sub_zero]) (hwj 1 3)]
  exact discriminants_eq (jet (q 0)) (jet (q 1)) (jet (q 2)) (jet (q 3))

/-- Multiplying a scalar quadratic by a free coefficient squares that coefficient in the discriminant. -/
theorem delta_mul_form (k : Fin 8) {R : MvPolynomial (Fin 8) K}
    (hR : pderiv k R = 0) (q : Quad K) :
    delta k (R * form q (X k)) = R ^ 2 * C (discr q) := by
  simp only [delta, form, discr, MvPolynomial.algebraMap_eq, pow_two,
    map_sub, map_add, map_mul, map_ofNat, pderiv_mul, pderiv_C, pderiv_X_self,
    hR, zero_mul, mul_zero, zero_add, add_zero, mul_one, one_mul]
  ring

/-- Product of all scalar factors except one, including the overall scalar. -/
def rest (c : K) (q : Fin 8 → Quad K) (j k : Fin 8) : MvPolynomial (Fin 8) K :=
  C c * ∏ i ∈ (active j).erase k, form (q i) (X i)

/-- The omitted-factor product is nonzero. -/
theorem rest_ne_zero {c : K} (hc : c ≠ 0) {q : Fin 8 → Quad K}
    (hq : ∀ i, poly (q i) ≠ 0) (j k : Fin 8) : rest c q j k ≠ 0 := by
  apply mul_ne_zero (C_ne_zero.mpr hc)
  exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ form_X_ne_zero i (hq i))

/-- The omitted-factor product is independent of its omitted coordinate. -/
theorem rest_free (c : K) (q : Fin 8 → Quad K) (j k : Fin 8) : k ∉ (rest c q j k).vars := by
  intro h
  have hp : k ∈ (∏ i ∈ (active j).erase k, form (q i) (X i : MvPolynomial (Fin 8) K)).vars := by
    have hh := vars_mul (C c) (∏ i ∈ (active j).erase k, form (q i) (X i)) h
    simpa only [vars_C, empty_union] using hh
  obtain ⟨i, hi, hki⟩ := mem_biUnion.mp (vars_prod (fun i ↦ form (q i) (X i)) hp)
  rw [form_X_eq_rename] at hki
  obtain ⟨_, _, he⟩ := mem_image.mp (vars_rename (fun _ : Fin 1 ↦ i) (poly (q i)) hki)
  exact (mem_erase.mp hi).1 he

/-- Isolate one scalar quadratic in an actual split determinant. -/
theorem splitDet_eq_rest {P : MvPolynomial (Fin 8) K} {c : Fin 3 → K}
    {q : Fin 3 → Fin 8 → Quad K} (hF : Factored P c q) (j : Fin 3) {k : Fin 8}
    (hk : k ∈ active (OneSlotClearedPaths.high j)) :
    splitDet P (OneSlotClearedPaths.high j) =
      rest (c j) (q j) (OneSlotClearedPaths.high j) k * form (q j k) (X k) := by
  rw [hF.2.2 j, ← mul_prod_erase _ _ hk]
  simp only [rest]
  ring

/-- The actual factored determinant has its scalar quadratic discriminant times a nonzero square. -/
theorem delta_factored {P : MvPolynomial (Fin 8) K} {c : Fin 3 → K}
    {q : Fin 3 → Fin 8 → Quad K} (hF : Factored P c q) (j : Fin 3) {k : Fin 8}
    (hk : k ∈ active (OneSlotClearedPaths.high j)) :
    delta k (splitDet P (OneSlotClearedPaths.high j)) =
      rest (c j) (q j) (OneSlotClearedPaths.high j) k ^ 2 * C (discr (q j k)) := by
  rw [splitDet_eq_rest hF j hk]
  exact delta_mul_form k (pderiv_eq_zero_of_notMem_vars (rest_free _ _ _ _)) _

/-- Double-root status agrees across every actual high-coordinate pair. -/
theorem pair_discr_zero_iff {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    {c : Fin 3 → K} {q : Fin 3 → Fin 8 → Quad K} (hF : Factored P c q)
    {j k : Fin 3} (hjk : j ≠ k) :
    discr (q j (OneSlotClearedPaths.high k)) = 0 ↔
      discr (q k (OneSlotClearedPaths.high j)) = 0 := by
  have hhigh : OneSlotClearedPaths.high j ≠ OneSlotClearedPaths.high k := by
    intro h
    apply hjk
    apply Fin.ext
    have hh := congrArg Fin.val h
    simp only [OneSlotClearedPaths.high] at hh
    omega
  have hj7 : OneSlotClearedPaths.high j ≠ 7 := by fin_cases j <;> decide
  have hk7 : OneSlotClearedPaths.high k ≠ 7 := by fin_cases k <;> decide
  have hkj : OneSlotClearedPaths.high k ∈ active (OneSlotClearedPaths.high j) := by
    simp [active, hk7, Ne.symm hhigh]
  have hjk' : OneSlotClearedPaths.high j ∈ active (OneSlotClearedPaths.high k) := by
    simp [active, hj7, hhigh]
  have hd := pair_delta_eq hMA hhigh hj7 hk7
  rw [delta_factored hF j hkj, delta_factored hF k hjk'] at hd
  have hz := discriminant_zero_iff (rest_ne_zero (hF.1 j) (hF.2.1 j) _ _)
    (rest_ne_zero (hF.1 k) (hF.2.1 k) _ _) hd
  simpa only [C_eq_zero] using hz

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotPairDiscriminants
