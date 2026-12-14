module

public import IntegrableSystems.Classification.CubeTypeO2Thm5Segre

/-!
# Pair tables: cross polynomials of a two-rule system from two vertex tables (O2F-08)

Plan `docs/formalization/o2-formalization-plan.md` (I2); notes `docs/conjectures/o2-thm12-lean.md`.

`crossPolyV2 Vlo Vup i j` is `O2Thm5Segre.crossPolyV` with the lower values taken from the table
`Vlo` (the rule on the four lower cubes) and the upper values from `Vup` (the rule on the four
upper cubes). `crossPolyV2_self`: the autonomous pair has the old cross polynomial;
`map_crossPolyV2`: functoriality in the coefficient ring.

Not claimed: any consistency or classification statement.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2PairTable

open Function Finset MvPolynomial O2Thm5Segre

noncomputable section

variable {A : Type*} [CommRing A] (Vlo Vup : Finset (Fin 8) → A)

/-- Upper constant term of a pair of tables. -/
def upperBV2 (i : Fin 4) : MvPolynomial (Fin 11) A := homogV Vup (upperNV Vlo 0 i) (upperDV Vlo 1 i)

/-- Upper slope of a pair of tables. -/
def upperAV2 (i : Fin 4) : MvPolynomial (Fin 11) A := homogV Vup (upperNV Vlo 1 i) (upperDV Vlo 0 i)

/-- **The cross polynomial of a pair of tables.** -/
def crossPolyV2 (i j : Fin 4) : MvPolynomial (Fin 11) A :=
  upperBV2 Vlo Vup i * upperAV2 Vlo Vup j - upperBV2 Vlo Vup j * upperAV2 Vlo Vup i

theorem crossPolyV2_self (V : Finset (Fin 8) → A) (i j : Fin 4) :
    crossPolyV2 V V i j = crossPolyV V i j := rfl

variable {B : Type*} [CommRing B] (φ : A →+* B)

theorem map_upperBV2 (i : Fin 4) : map φ (upperBV2 Vlo Vup i) = upperBV2 (φ ∘ Vlo) (φ ∘ Vup) i := by
  rw [upperBV2, map_homogV, map_upperNV, map_upperDV, map_zero, map_one, upperBV2]

theorem map_upperAV2 (i : Fin 4) : map φ (upperAV2 Vlo Vup i) = upperAV2 (φ ∘ Vlo) (φ ∘ Vup) i := by
  rw [upperAV2, map_homogV, map_upperNV, map_upperDV, map_zero, map_one, upperAV2]

/-- **Functoriality** of the pair cross polynomial. -/
theorem map_crossPolyV2 (i j : Fin 4) :
    map φ (crossPolyV2 Vlo Vup i j) = crossPolyV2 (φ ∘ Vlo) (φ ∘ Vup) i j := by
  simp only [crossPolyV2, map_sub, map_mul, map_upperBV2, map_upperAV2]

end

end IntegrableSystems.CubeType.O2PairTable
