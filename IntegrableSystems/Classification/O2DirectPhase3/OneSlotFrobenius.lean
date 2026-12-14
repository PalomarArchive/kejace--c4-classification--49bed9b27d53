/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotPairDiscriminants

/-!
# The Frobenius identity for actual split determinants

The elementary identity for the one-form A dB - B dA supplies a short
algebraic implementation of the reviewed additive alignment step §10.5(b).
The incompatible zero/infinity root pattern violates this identity.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotFrobenius

open Function Finset MvPolynomial O2Direct ParityPencil

noncomputable section

variable {K : Type*} [Field K]

/-- Cyclic Frobenius identity for the actual derivative numerators. -/
theorem splitDet_frobenius (P : MvPolynomial (Fin 8) K) (i j k : Fin 8) :
    splitDet P i * (pderiv j (splitDet P k) - pderiv k (splitDet P j)) +
      splitDet P j * (pderiv k (splitDet P i) - pderiv i (splitDet P k)) +
      splitDet P k * (pderiv i (splitDet P j) - pderiv j (splitDet P i)) = 0 := by
  have hd (a b : Fin 8) : pderiv a (splitDet P b) - pderiv b (splitDet P a) =
      2 * (pderiv a (pderiv 7 P) * pderiv b (evalVarZero 7 P) -
        pderiv b (pderiv 7 P) * pderiv a (evalVarZero 7 P)) := by
    simp only [splitDet, map_sub, pderiv_mul]
    rw [MvPolynomial.pderiv_comm a b (evalVarZero 7 P),
      MvPolynomial.pderiv_comm a b (pderiv 7 P)]
    ring
  rw [hd j k, hd k i, hd i j]
  simp only [splitDet]
  ring

/-- The two-distinct-double-root pattern contradicts nonzero actual split determinants. -/
theorem incompatible_pattern [CharZero K] {P A B C' : MvPolynomial (Fin 8) K}
    (hD4 : splitDet P 4 ≠ 0) (hD6 : splitDet P 6 ≠ 0)
    (hA : ∀ j ∈ ({4, 5, 6} : Finset (Fin 8)), pderiv j A = 0)
    (hB : ∀ j ∈ ({4, 5, 6} : Finset (Fin 8)), pderiv j B = 0)
    (hC : ∀ j ∈ ({4, 5, 6} : Finset (Fin 8)), pderiv j C' = 0)
    (h4 : splitDet P 4 = A * X 5 ^ 2)
    (h5 : splitDet P 5 = B * X 4 ^ 2)
    (h6 : splitDet P 6 = C' * X 4 ^ 2) : False := by
  have h := splitDet_frobenius P 4 5 6
  have ha4 := hA 4 (by decide)
  have ha5 := hA 5 (by decide)
  have ha6 := hA 6 (by decide)
  have hb4 := hB 4 (by decide)
  have hb5 := hB 5 (by decide)
  have hb6 := hB 6 (by decide)
  have hc4 := hC 4 (by decide)
  have hc5 := hC 5 (by decide)
  have hc6 := hC 6 (by decide)
  rw [h4, h5, h6] at h
  simp only [pow_two, pderiv_mul, pderiv_X, ha4, ha5, ha6, hb4, hb5, hb6,
    hc4, hc5, hc6] at h
  norm_num at h
  have hz : 2 * A * C' * X 4 ^ 2 * X 5 = 0 := by linear_combination -h
  have hAn : A ≠ 0 := by intro he; exact hD4 (by rw [h4, he, zero_mul])
  have hCn : C' ≠ 0 := by intro he; exact hD6 (by rw [h6, he, zero_mul])
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hAn) hCn)
    (pow_ne_zero 2 (X_ne_zero 4))) (X_ne_zero 5)) hz

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotFrobenius
