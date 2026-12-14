/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotUpperFactors
public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotPairDiscriminants

/-!
# The three actual composed-ratio conditions (Y)

These are exactly (Y1), (Y2), (Y3) in the reviewed dossier §10.3, with
nonvanishing proved and all factor data extracted from the actual rule.
The private-coordinate zero/pole consequence is a separate step.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotComposedRatios

open Function Finset MvPolynomial O2Direct
open OneSlotQuadratics OneSlotClearedPaths OneSlotSquareRelations
open OneSlotSeparatedProducts OneSlotUpperFactors OneSlotPairDiscriminants

noncomputable section

variable {K : Type*} [Field K]

def crossPath : Fin 3 → Fin 6 := ![3, 4, 1]
def numeratorRow : Fin 3 → Fin 3 := ![0, 1, 0]
def denominatorRow : Fin 3 → Fin 3 := ![2, 2, 1]
def numeratorSlots : Fin 3 → Fin 2 → Fin 8 := ![![5, 6], ![4, 6], ![5, 6]]
def denominatorSlots : Fin 3 → Fin 2 → Fin 8 := ![![4, 5], ![4, 5], ![4, 6]]
def lowerCubes : Fin 3 → Fin 2 → Fin 4 := ![![1, 2], ![0, 2], ![1, 3]]

/-- The product rho(y_c) sigma(y_c') in the three statements (Y). -/
def composed (P : MvPolynomial (Fin 8) K) (q : Fin 3 → Fin 8 → Quad K) (j : Fin 3) :
    RatF (Fin 11) K :=
  ∏ i : Fin 2,
    form (q (numeratorRow j) (numeratorSlots j i))
        (solCoord P ⟨11 + (lowerCubes j i).val, by omega⟩) /
      form (q (denominatorRow j) (denominatorSlots j i))
        (solCoord P ⟨11 + (lowerCubes j i).val, by omega⟩)

/-- Exact bookkeeping from the six paths to (Y1), (Y2), (Y3). -/
theorem composed_eq_solved (P : MvPolynomial (Fin 8) K) (q : Fin 3 → Fin 8 → Quad K) (j : Fin 3) :
    composed P q j =
      solved P (q (firstSlot (crossPath j))) (firstSlot (crossPath j)) (firstUpper (crossPath j)) /
        solved P (q (secondSlot (crossPath j))) (secondSlot (crossPath j)) (secondUpper (crossPath j)) := by
  fin_cases j <;>
    simp [composed, crossPath, numeratorRow, denominatorRow, numeratorSlots, denominatorSlots,
      lowerCubes, solved, firstSlot, secondSlot, firstUpper, secondUpper, otherHigh, high,
      upperLow, Fin.prod_univ_two, div_mul_div_comm]

/-- All three actual composed products are separated into one-coordinate rational factors. -/
theorem composed_separated [Infinite K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) {c : Fin 3 → K} {q : Fin 3 → Fin 8 → Quad K}
    (hF : Factored P c q) (j : Fin 3) : Separated (composed P q j) := by
  rw [composed_eq_solved]
  exact separated_solved_ratio hirr hMA hvars hGA hF (crossPath j)

/-- Every numerator and denominator in (Y) is nonzero on its actual lower solve. -/
theorem composed_ne_zero [Infinite K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hreg : regPoly (evalP P) ≠ 0) {q : Fin 3 → Fin 8 → Quad K}
    (hq : ∀ j i, poly (q j i) ≠ 0) (j : Fin 3) : composed P q j ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ div_ne_zero
    (form_lower_ne_zero hirr hMA hvars hreg _ (hq _ _))
    (form_lower_ne_zero hirr hMA hvars hreg _ (hq _ _)))

/-- Actual one-slot GA supplies simultaneous factor data with (S), (Y), and matching pair types. -/
theorem exists_compatible_factor_data [Infinite K] [CharZero K] [IsAlgClosed K]
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (hGA : GenericAgree (evalP P)) (hslot : OneSlotSplitDets P) :
    ∃ c : Fin 3 → K, ∃ q : Fin 3 → Fin 8 → Quad K,
      Factored P c q ∧ (∀ j r, IsSquare (pairPoly (q j) j r)) ∧
      (∀ j, Separated (composed P q j) ∧ composed P q j ≠ 0) ∧
      (∀ j k, j ≠ k → (discr (q j (high k)) = 0 ↔ discr (q k (high j)) = 0)) := by
  obtain ⟨c, q, hF⟩ := exists_factored hirr hMA hvars hslot
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  refine ⟨c, q, hF, square_relations hirr hMA hvars hGA hF, ?_, ?_⟩
  · intro j
    exact ⟨composed_separated hirr hMA hvars hGA hF j,
      composed_ne_zero hirr hMA hvars hreg hF.2.1 j⟩
  · intro j k hjk
    exact pair_discr_zero_iff hMA hF hjk

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotComposedRatios
