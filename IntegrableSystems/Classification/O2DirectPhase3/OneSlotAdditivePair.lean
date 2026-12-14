/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotPair

/-!
# Additive pair lemma in the frame with double roots at infinity

For an actual multi-affine polynomial, split determinants independent of the
opposite slot force the mixed coefficient to vanish and the two linear
coefficient forms to be parallel. This is the infinity-frame version of the
reviewed pair lemma (§10.4), proved with polynomial derivatives and brackets.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotAdditivePair

open Function Finset MvPolynomial O2Direct ParityPencil OneSlotPair

noncomputable section

variable {K : Type*} [Field K]

/-- The coefficient vector of a polynomial and its derivative in the output slot. -/
def jet (P : MvPolynomial (Fin 8) K) :
    MvPolynomial (Fin 8) K × MvPolynomial (Fin 8) K := (P, pderiv 7 P)

/-- The output-slot Wronskian. -/
def wronskian (U V : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  bracket (jet U) (jet V)

@[simp] theorem wronskian_zero_right (P : MvPolynomial (Fin 8) K) : wronskian P 0 = 0 := by
  simp [wronskian, jet, bracket]

/-- Wronskians reverse sign under exchange. -/
theorem wronskian_swap (U V : MvPolynomial (Fin 8) K) : wronskian U V = -wronskian V U :=
  bracket_swap _ _

/-- Differentiation obeys the two-entry product rule for the Wronskian. -/
theorem pderiv_wronskian (s : Fin 8) (U V : MvPolynomial (Fin 8) K) :
    pderiv s (wronskian U V) = wronskian (pderiv s U) V + wronskian U (pderiv s V) := by
  simp only [wronskian, jet, bracket, map_sub, Derivation.leibniz, smul_eq_mul]
  rw [MvPolynomial.pderiv_comm s 7 U, MvPolynomial.pderiv_comm s 7 V]
  ring

/-- Split determinants are the negative Wronskians of the polynomial and its slot derivatives. -/
theorem splitDet_eq_neg_wronskian {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    {j : Fin 8} (hj : j ≠ 7) : splitDet P j = -wronskian P (pderiv j P) := by
  rw [splitDet_eq_pderiv_mul hMA hj]
  simp only [wronskian, jet, bracket]
  rw [MvPolynomial.pderiv_comm 7 j P]
  ring

/-- Two opposite constant split determinants annihilate the mixed Wronskian. -/
theorem mixed_wronskians_eq_zero {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (h2 : (2 : K) ≠ 0) {j k : Fin 8} (hj : j ≠ 7) (hk : k ≠ 7)
    (hjk : pderiv k (splitDet P j) = 0) (hkj : pderiv j (splitDet P k) = 0) :
    wronskian P (pderiv j (pderiv k P)) = 0 ∧ wronskian (pderiv j P) (pderiv k P) = 0 := by
  rw [splitDet_eq_neg_wronskian hMA hj, map_neg, neg_eq_zero, pderiv_wronskian,
    MvPolynomial.pderiv_comm k j P] at hjk
  rw [splitDet_eq_neg_wronskian hMA hk, map_neg, neg_eq_zero, pderiv_wronskian] at hkj
  rw [wronskian_swap (pderiv k P) (pderiv j P)] at hjk
  have h2P : (2 : MvPolynomial (Fin 8) K) ≠ 0 := by
    intro hz
    apply h2
    apply C_injective (σ := Fin 8)
    simpa only [map_ofNat, map_zero] using hz
  constructor
  · apply mul_left_cancel₀ h2P
    simp only [mul_zero]
    linear_combination hjk + hkj
  · apply mul_left_cancel₀ h2P
    simp only [mul_zero]
    linear_combination hkj - hjk

/-- The mixed coefficient vanishes in the normalized additive frame. -/
theorem mixed_eq_zero {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (h2 : (2 : K) ≠ 0) {j k : Fin 8} (hj : j ≠ 7) (hk : k ≠ 7)
    (hD : splitDet P j ≠ 0)
    (hjk : pderiv k (splitDet P j) = 0) (hkj : pderiv j (splitDet P k) = 0) :
    pderiv j (pderiv k P) = 0 ∧ wronskian (pderiv j P) (pderiv k P) = 0 := by
  obtain ⟨hw, hparallel⟩ := mixed_wronskians_eq_zero hMA h2 hj hk hjk hkj
  have hdouble : pderiv j (pderiv j (pderiv k P)) = 0 := by
    rw [MvPolynomial.pderiv_comm j k P, MvPolynomial.pderiv_comm j k (pderiv j P)]
    rw [pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_deg_le_one (hMA j)), map_zero]
  have hw' := congrArg (pderiv j) hw
  rw [pderiv_wronskian, hdouble, wronskian_zero_right, add_zero, map_zero] at hw'
  have hnon : bracket (jet P) (jet (pderiv j P)) ≠ 0 := by
    intro h
    exact hD (by rw [splitDet_eq_neg_wronskian hMA hj]; simp [wronskian, h])
  have hz := eq_zero_of_two_brackets hnon
    (show bracket (jet (pderiv j (pderiv k P))) (jet P) = 0 from by
      rw [bracket_swap]; simpa only [wronskian, neg_eq_zero] using hw)
    (show bracket (jet (pderiv j (pderiv k P))) (jet (pderiv j P)) = 0 from by
      rw [bracket_swap]; simpa only [wronskian, neg_eq_zero] using hw')
  exact ⟨congrArg Prod.fst hz, hparallel⟩

/-- Actual irreducible full-support rules satisfy the additive pair conclusion when the two
split determinants are independent of the opposite slot. No GA assumption is needed. -/
theorem additive_pair_of_degree_zero {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (h2 : (2 : K) ≠ 0) {j k : Fin 8} (hj : j ≠ 7) (hk : k ≠ 7)
    (hjk : (splitDet P j).degreeOf k = 0) (hkj : (splitDet P k).degreeOf j = 0) :
    pderiv j (pderiv k P) = 0 ∧ wronskian (pderiv j P) (pderiv k P) = 0 := by
  apply mixed_eq_zero hMA h2 hj hk (splitDet_ne_zero_of_irrFull hirr hMA hvars hj)
  · apply pderiv_eq_zero_of_notMem_vars
    simpa only [mem_vars_iff_degreeOf_ne_zero, not_not] using hjk
  · apply pderiv_eq_zero_of_notMem_vars
    simpa only [mem_vars_iff_degreeOf_ne_zero, not_not] using hkj

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotAdditivePair
