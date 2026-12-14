/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotRestProportional
public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotSquareRelations
public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotCommonFrame

/-!
# The all-multiplicative one-slot branch

Reviewed dossier §10.5(c): pair discriminants propagate factors across rows,
and the nine actual square relations join all coordinate root pairs.
The common-frame theorem then gives the actual E2 conclusion.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotAllMultiplicative

open Function Finset MvPolynomial O2Direct OneSlotQuadratics OneSlotPairDiscriminants
open OneSlotQuadraticProportional OneSlotRestProportional OneSlotSquareRelations OneSlotClearedPaths

noncomputable section

variable {K : Type*} [Field K]

/-- Pair proportionality and the actual square relations connect all eighteen active factors. -/
theorem all_factors_proportional [Infinite K] [CharZero K] [IsAlgClosed K]
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (hGA : GenericAgree (evalP P)) {c : Fin 3 → K}
    {q : Fin 3 → Fin 8 → Quad K} (hF : Factored P c q)
    (hM : ∀ j k : Fin 3, j ≠ k → discr (q j (high k)) ≠ 0) :
    ∀ j i, i ∈ active (high j) → Proportional (q j i) (q 0 5) := by
  have hQ : discr (q 0 5) ≠ 0 := hM 0 1 (by decide)
  have hn {r : Quad K} (h : Proportional r (q 0 5)) : discr r ≠ 0 :=
    fun hz ↦ hQ ((discr_zero_iff h).mp hz)
  have row (j k : Fin 3) (i : Fin 8) (hjk : j ≠ k) (hi7 : i ≠ 7)
      (hij : i ≠ high j) (hik : i ≠ high k) : Proportional (q j i) (q k i) :=
    pair_factor_proportional hMA hF hjk (hM j k hjk) hi7 hij hik
  have step (j : Fin 3) (a b : Fin 8) (hs : IsSquare (poly (q j a) * poly (q j b)))
      (hb : Proportional (q j b) (q 0 5)) : Proportional (q j a) (q 0 5) := by
    exact proportional_trans (proportional_of_square_product (hF.2.1 j b) (hF.2.1 j a)
      (hn hb) (by simpa only [mul_comm] using hs)) hb
  have hS := square_relations hirr hMA hvars hGA hF
  have h05 : Proportional (q 0 5) (q 0 5) := proportional_refl _
  have h01 := step 0 1 5 (by simpa [pairPoly, pairSlots] using hS 0 1) h05
  have h11 := proportional_trans (row 1 0 1 (by decide) (by decide) (by decide) (by decide)) h01
  have h21 := proportional_trans (row 2 0 1 (by decide) (by decide) (by decide) (by decide)) h01
  have h14 := step 1 4 1 (by simpa [pairPoly, pairSlots, mul_comm] using hS 1 1) h11
  have h24 := proportional_trans (row 2 1 4 (by decide) (by decide) (by decide) (by decide)) h14
  have h22 := step 2 2 4 (by simpa [pairPoly, pairSlots] using hS 2 1) h24
  have h02 := proportional_trans (row 0 2 2 (by decide) (by decide) (by decide) (by decide)) h22
  have h12 := proportional_trans (row 1 2 2 (by decide) (by decide) (by decide) (by decide)) h22
  have h06 := step 0 6 2 (by simpa [pairPoly, pairSlots, mul_comm] using hS 0 2) h02
  have h16 := proportional_trans (row 1 0 6 (by decide) (by decide) (by decide) (by decide)) h06
  have h25 := proportional_trans (row 2 0 5 (by decide) (by decide) (by decide) (by decide)) h05
  have h23 := step 2 3 5 (by simpa [pairPoly, pairSlots] using hS 2 2) h25
  have h03 := proportional_trans (row 0 2 3 (by decide) (by decide) (by decide) (by decide)) h23
  have h13 := proportional_trans (row 1 2 3 (by decide) (by decide) (by decide) (by decide)) h23
  have h00 := step 0 0 3 (by simpa [pairPoly, pairSlots] using hS 0 0) h03
  have h10 := proportional_trans (row 1 0 0 (by decide) (by decide) (by decide) (by decide)) h00
  have h20 := proportional_trans (row 2 0 0 (by decide) (by decide) (by decide) (by decide)) h00
  intro j i hi
  fin_cases j <;> fin_cases i
  all_goals first
    | exact h00 | exact h01 | exact h02 | exact h03 | exact h05 | exact h06
    | exact h10 | exact h11 | exact h12 | exact h13 | exact h14 | exact h16
    | exact h20 | exact h21 | exact h22 | exact h23 | exact h24 | exact h25
    | simp [high, active] at hi

/-- All three multiplicative pairs force E2 in the original coordinates. -/
theorem escapeE2_of_all_multiplicative [Infinite K] [CharZero K] [IsAlgClosed K]
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (hGA : GenericAgree (evalP P)) {c : Fin 3 → K}
    {q : Fin 3 → Fin 8 → Quad K} (hF : Factored P c q)
    (hM : ∀ j k : Fin 3, j ≠ k → discr (q j (high k)) ≠ 0) : EscapeE2_12_24 P := by
  apply OneSlotCommonFrame.escapeE2_of_proportional hirr hMA hvars hGA hF
    (Q := q 0 5) (hM 0 1 (by decide))
  intro j i hi
  obtain ⟨a, _, ha⟩ := all_factors_proportional hirr hMA hvars hGA hF hM j i hi
  exact ⟨a, ha⟩

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotAllMultiplicative
