/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotQuadratics
public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotSquareDescent

/-!
# The three separated square identities from generic agreement

The same-slot paths cancel only nonzero factors. Their six remaining
coordinate factors give the nine one-variable square relations (S) of
the reviewed dossier §10.3.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotSquareRelations

open Function Finset MvPolynomial O2Direct OneSlotQuadratics OneSlotClearedPaths

noncomputable section

variable {K : Type*} [Field K]

def path : Fin 3 → Fin 6 := ![0, 2, 5]
def pairSlots : Fin 3 → Fin 3 → Fin 2 → Fin 8 :=
  ![![![0, 3], ![1, 5], ![2, 6]], ![![0, 2], ![1, 4], ![3, 6]],
    ![![0, 1], ![2, 4], ![3, 5]]]
def leftVars : Fin 3 → Fin 3 → Fin 11 := ![![3, 6, 8], ![2, 5, 9], ![1, 6, 7]]
def rightVars : Fin 3 → Fin 3 → Fin 11 := ![![4, 7, 9], ![3, 6, 10], ![2, 8, 9]]
def commonRaw : Fin 3 → Fin 4 → Fin 11 := ![![0, 1, 2, 10], ![0, 1, 8, 4], ![0, 5, 3, 4]]
def commonSlot : Fin 3 → Fin 2 → Fin 8 := ![![5, 6], ![4, 6], ![4, 5]]
def commonLower : Fin 3 → Fin 2 → Fin 4 := ![![2, 3], ![0, 3], ![0, 1]]

def psi (q : Fin 8 → Quad K) (j : Fin 3) (v : Fin 3 → Fin 11) : MvPolynomial (Fin 11) K :=
  ∏ r, form (q (pairSlots j r 0)) (X (v r)) * form (q (pairSlots j r 1)) (X (v r))

def commonFactor (P : MvPolynomial (Fin 8) K) (c : K) (q : Fin 8 → Quad K) (j : Fin 3) :
    RatF (Fin 11) K :=
  toRat (C c) ^ 2 *
    (∏ i : Fin 4, form (q ⟨i.val, by omega⟩) (toRat (X (commonRaw j i)))) *
    ∏ i : Fin 2, form (q (commonSlot j i))
      (solCoord P ⟨11 + (commonLower j i).val, by omega⟩)

/-- Every cancelled factor in the same-slot identities is nonzero. -/
theorem commonFactor_ne_zero [Infinite K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hreg : regPoly (evalP P) ≠ 0) {c : K} (hc : c ≠ 0)
    {q : Fin 8 → Quad K} (hq : ∀ i, poly (q i) ≠ 0) (j : Fin 3) :
    commonFactor P c q j ≠ 0 := by
  apply mul_ne_zero
  · apply mul_ne_zero (pow_ne_zero 2 (toRat_ne_zero_iff.mpr (C_ne_zero.mpr hc)))
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [← toRat_form]
    exact toRat_ne_zero_iff.mpr (form_X_ne_zero _ (hq _))
  · apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact form_lower_ne_zero hirr hMA hvars hreg _ (hq _)

/-- Expand the three six-factor products in their actual coordinate order. -/
theorem active_products (f : Fin 8 → MvPolynomial (Fin 8) K) :
    (∏ i ∈ active 4, f i) = f 0 * f 1 * f 2 * f 3 * f 5 * f 6 ∧
    (∏ i ∈ active 5, f i) = f 0 * f 1 * f 2 * f 3 * f 4 * f 6 ∧
    (∏ i ∈ active 6, f i) = f 0 * f 1 * f 2 * f 3 * f 4 * f 5 := by
  rw [show active 4 = {0, 1, 2, 3, 5, 6} from by decide,
    show active 5 = {0, 1, 2, 3, 4, 6} from by decide,
    show active 6 = {0, 1, 2, 3, 4, 5} from by decide]
  norm_num
  constructor
  · ring
  constructor <;> ring

private theorem upper_vector (P : MvPolynomial (Fin 8) K) (i : Fin 4) :
    cubeRestrict P (upperCube i) =
      ![toRat (X (upperRaw i 0)), toRat (X (upperRaw i 1)),
        toRat (X (upperRaw i 2)), toRat (X (upperRaw i 3)),
        solCoord P ⟨11 + (upperLow i 0).val, by omega⟩,
        solCoord P ⟨11 + (upperLow i 1).val, by omega⟩,
        solCoord P ⟨11 + (upperLow i 2).val, by omega⟩, solCoord P 15] := by
  funext s
  fin_cases i <;> fin_cases s <;> rfl

/-- First side of each same-slot path factors into the common factor and the left triple. -/
theorem first_factorization (P : MvPolynomial (Fin 8) K) {c : Fin 3 → K}
    {q : Fin 3 → Fin 8 → Quad K} (hF : Factored P c q) (j : Fin 3) :
    aeval (cubeRestrict P (upperCube (firstUpper (path j)))) (splitDet P (high j)) *
        toRat (rename (faceMap (firstLower (path j))) (splitDet P (high j))) =
      commonFactor P (c j) (q j) j * toRat (psi (q j) j (leftVars j)) := by
  have hC (a : K) : algebraMap K (RatF (Fin 11) K) a = toRat (C a) := rfl
  rw [hF.2.2 j, upper_vector]
  fin_cases j <;>
    simp [high, path, firstUpper, firstLower, firstSlot,
      (active_products _).1, (active_products _).2.1, (active_products _).2.2,
      map_form, toRat_form, hC, commonFactor, psi,
      Fin.prod_univ_two, Fin.prod_univ_three, Fin.prod_univ_four,
      pairSlots, leftVars, commonRaw, commonSlot, commonLower, upperRaw, upperLow,
      faceMap] <;> ring

/-- Second side has the same common factor and the right triple. -/
theorem second_factorization (P : MvPolynomial (Fin 8) K) {c : Fin 3 → K}
    {q : Fin 3 → Fin 8 → Quad K} (hF : Factored P c q) (j : Fin 3) :
    aeval (cubeRestrict P (upperCube (secondUpper (path j)))) (splitDet P (high j)) *
        toRat (rename (faceMap (secondLower (path j))) (splitDet P (high j))) =
      commonFactor P (c j) (q j) j * toRat (psi (q j) j (rightVars j)) := by
  have hC (a : K) : algebraMap K (RatF (Fin 11) K) a = toRat (C a) := rfl
  rw [hF.2.2 j, upper_vector]
  fin_cases j <;>
    simp [high, path, secondUpper, secondLower, secondSlot,
      (active_products _).1, (active_products _).2.1, (active_products _).2.2,
      map_form, toRat_form, hC, commonFactor, psi,
      Fin.prod_univ_two, Fin.prod_univ_three, Fin.prod_univ_four,
      pairSlots, rightVars, commonRaw, commonSlot, commonLower, upperRaw, upperLow,
      faceMap] <;> ring

/-- The actual same-slot paths give the three separated polynomial square identities. -/
theorem square_identity [Infinite K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) {c : Fin 3 → K} {q : Fin 3 → Fin 8 → Quad K}
    (hF : Factored P c q) (j : Fin 3) :
    upperA (evalP P) (secondUpper (path j)) ^ 2 * psi (q j) j (leftVars j) =
      upperA (evalP P) (firstUpper (path j)) ^ 2 * psi (q j) j (rightVars j) := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  have hs1 : firstSlot (path j) = j := by fin_cases j <;> rfl
  have hs2 : secondSlot (path j) = j := by fin_cases j <;> rfl
  have hl1 : faceMap (firstLower (path j)) (high j) = coordinate (path j) := by
    fin_cases j <;> rfl
  have hl2 : faceMap (secondLower (path j)) (high j) = coordinate (path j) := by
    fin_cases j <;> rfl
  have hw1 := FaceLemmaAux.lowerW_eq_rename_splitDet hMA (firstLower (path j)) (high j)
  have hw2 := FaceLemmaAux.lowerW_eq_rename_splitDet hMA (secondLower (path j)) (high j)
  rw [hl1] at hw1
  rw [hl2] at hw2
  have h := cleared hMA hGA (path j)
  rw [hs1, hs2, hw1, hw2] at h
  have he :
      (aeval (cubeRestrict P (upperCube (firstUpper (path j)))) (splitDet P (high j)) *
        toRat (rename (faceMap (firstLower (path j))) (splitDet P (high j)))) *
          toRat (upperA (evalP P) (secondUpper (path j))) ^ 2 =
      (aeval (cubeRestrict P (upperCube (secondUpper (path j)))) (splitDet P (high j)) *
        toRat (rename (faceMap (secondLower (path j))) (splitDet P (high j)))) *
          toRat (upperA (evalP P) (firstUpper (path j))) ^ 2 := by linear_combination h
  rw [first_factorization P hF, second_factorization P hF] at he
  apply toRat_injective
  apply mul_left_cancel₀ (commonFactor_ne_zero hirr hMA hvars hreg (hF.1 j) (hF.2.1 j) j)
  simp only [map_mul, map_pow]
  linear_combination he

/-- Each separated left-right product is a polynomial square. -/
theorem psi_product_isSquare [Infinite K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) {c : Fin 3 → K} {q : Fin 3 → Fin 8 → Quad K}
    (hF : Factored P c q) (j : Fin 3) :
    IsSquare (psi (q j) j (leftVars j) * psi (q j) j (rightVars j)) := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  have h := congrArg toRat (square_identity hirr hMA hvars hGA hF j)
  simp only [map_mul, map_pow] at h
  have hn := toRat_ne_zero_iff.mpr (upperA_ne_zero_of_reg hreg (secondUpper (path j)))
  apply OneSlotSquareDescent.isSquare_of_toRat_isSquare
  simpa only [map_mul] using OneSlotSquareDescent.isSquare_product_of_ratio hn h.symm

/-- The six disjoint coordinates in a same-slot identity. -/
def sixVars : Fin 3 → Fin 6 → Fin 11 :=
  ![![3, 6, 8, 4, 7, 9], ![2, 5, 9, 3, 6, 10], ![1, 6, 7, 2, 8, 9]]

/-- A single factor product in relation (S). -/
def pairPoly (q : Fin 8 → Quad K) (j r : Fin 3) : MvPolynomial (Fin 1) K :=
  poly (q (pairSlots j r 0)) * poly (q (pairSlots j r 1))

def sixPoly (q : Fin 8 → Quad K) (j : Fin 3) : Fin 6 → MvPolynomial (Fin 1) K :=
  ![pairPoly q j 0, pairPoly q j 1, pairPoly q j 2,
    pairPoly q j 0, pairPoly q j 1, pairPoly q j 2]

/-- The left-right product consists of six one-coordinate factors. -/
theorem psi_product_eq (q : Fin 8 → Quad K) (j : Fin 3) :
    psi q j (leftVars j) * psi q j (rightVars j) =
      ∏ i : Fin 6, rename (fun _ : Fin 1 ↦ sixVars j i) (sixPoly q j i) := by
  fin_cases j <;>
    simp [psi, sixVars, sixPoly, pairPoly, pairSlots, leftVars, rightVars,
      Fin.prod_univ_three, Fin.prod_univ_six, ← form_X_eq_rename] <;> ring

/-- The nine actual one-variable square relations (S). -/
theorem square_relations [Infinite K] [CharZero K] [IsAlgClosed K]
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (hGA : GenericAgree (evalP P))
    {c : Fin 3 → K} {q : Fin 3 → Fin 8 → Quad K} (hF : Factored P c q) (j r : Fin 3) :
    IsSquare (pairPoly (q j) j r) := by
  have h := psi_product_isSquare hirr hMA hvars hGA hF j
  rw [psi_product_eq] at h
  have hv : Injective (sixVars j) := by fin_cases j <;> decide
  have hp : ∀ i, sixPoly (q j) j i ≠ 0 := by
    intro i
    fin_cases i <;> exact mul_ne_zero (hF.2.1 j _) (hF.2.1 j _)
  have hs := OneSlotSquareDescent.isSquare_factor_of_product (sixVars j) hv hp h
    (⟨r.val, by omega⟩ : Fin 6)
  fin_cases r <;> exact hs

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotSquareRelations
