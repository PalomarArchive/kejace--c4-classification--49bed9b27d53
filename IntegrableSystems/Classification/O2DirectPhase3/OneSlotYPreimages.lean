/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotLowerPrivate

/-!
# The actual private-coordinate consequence of all three Y identities

Reviewed dossier Lemma 10.3 is instantiated for either factor of each
actual composed-ratio identity. Each of the six private-slot triples
is checked, and the same two output points work on the entire triple.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotYPreimages

open Function Finset MvPolynomial O2Direct OneSlotQuadratics OneSlotComposedRatios
open OneSlotLowerPrivate OneSlotProjectiveFibres OneSlotSeparatedProducts

noncomputable section

variable {K : Type*} [Field K]

/-- Exchange the two factors in a Y identity. -/
def flip : Fin 2 → Fin 2 := ![1, 0]

def num (q : Fin 3 → Fin 8 → Quad K) (j : Fin 3) (i : Fin 2) : Quad K :=
  q (numeratorRow j) (numeratorSlots j i)

def den (q : Fin 3 → Fin 8 → Quad K) (j : Fin 3) (i : Fin 2) : Quad K :=
  q (denominatorRow j) (denominatorSlots j i)

/-- A single quadratic ratio on its actual solved lower cube. -/
def ratio (P : MvPolynomial (Fin 8) K) (q : Fin 3 → Fin 8 → Quad K) (j : Fin 3) (i : Fin 2) :
    RatF (Fin 11) K :=
  form (num q j i) (solCoord P ⟨11 + (lowerCubes j i).val, by omega⟩) /
    form (den q j i) (solCoord P ⟨11 + (lowerCubes j i).val, by omega⟩)

/-- Either ordering of the two actual factors is the same Y identity. -/
theorem composed_eq_pair (P : MvPolynomial (Fin 8) K) (q : Fin 3 → Fin 8 → Quad K)
    (j : Fin 3) (i : Fin 2) : composed P q j = ratio P q j i * ratio P q j (flip i) := by
  unfold composed
  rw [Fin.prod_univ_two]
  change ratio P q j 0 * ratio P q j 1 = ratio P q j i * ratio P q j (flip i)
  fin_cases i
  · rfl
  · exact mul_comm _ _

/-- The six triples of private slots, in the order Y1/Y2/Y3 and first/second factor. -/
def privateTriple : Fin 3 → Fin 2 → Finset (Fin 8) :=
  ![![{2, 4, 6}, {2, 4, 6}], ![{2, 4, 6}, {3, 5, 6}], ![{1, 4, 5}, {2, 4, 6}]]

/-- Exact face bookkeeping for every private triple. -/
theorem privateSlots_eq (j : Fin 3) (i : Fin 2) :
    privateSlots (lowerCubes j i) (lowerCubes j (flip i)) = privateTriple j i := by
  fin_cases j <;> fin_cases i <;> decide

/-- The complete private-coordinate conclusion for either nonconstant factor of any actual Y identity. -/
theorem actual_private_preimages [Infinite K] [CharZero K] [IsAlgClosed K]
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (hGA : GenericAgree (evalP P))
    {c : Fin 3 → K} {q : Fin 3 → Fin 8 → Quad K} (hF : Factored P c q)
    (j : Fin 3) (i : Fin 2) (hnc : ¬ ∃ a : K, poly (num q j i) = C a * poly (den q j i)) :
    ∃ a b : Option K, a ≠ b ∧ ∀ s ∈ privateTriple j i, ∃ e f : Option K, e ≠ f ∧
      RootAt (OneSlotQuadraticRootFactors.linear (pderiv 7 P) (evalVarZero 7 P) a) s e ∧
      RootAt (OneSlotQuadraticRootFactors.linear (pderiv 7 P) (evalVarZero 7 P) b) s f := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  have hs := composed_separated hirr hMA hvars hGA hF j
  rw [composed_eq_pair P q j i] at hs
  have h := lower_private_preimages hirr hMA hvars hreg (lowerCubes j i) (lowerCubes j (flip i))
    (hF.2.1 _ _) (hF.2.1 _ _) (hF.2.1 _ _) (hF.2.1 _ _) hnc hs
  simpa only [privateSlots_eq] using h

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotYPreimages
