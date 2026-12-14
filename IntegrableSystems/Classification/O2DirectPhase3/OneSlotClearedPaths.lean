/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotUpperCoefficients

/-!
# Six two-path identities in the cleared upper coefficients

This is the common-denominator step in reviewed dossier §10.3. Each
identity is derived from actual generic agreement, with the two shared
lower slopes kept as an explicit common factor.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotClearedPaths

open Function Finset MvPolynomial O2Direct OneSlotUpperCoefficients

noncomputable section

variable {K : Type*} [Field K]

def firstUpper : Fin 6 → Fin 4 := ![2, 1, 1, 0, 0, 0]
def secondUpper : Fin 6 → Fin 4 := ![3, 3, 2, 3, 2, 1]
def firstSlot : Fin 6 → Fin 3 := ![0, 0, 1, 0, 1, 2]
def secondSlot : Fin 6 → Fin 3 := ![0, 1, 1, 2, 2, 2]
def coordinate (p : Fin 6) : Fin 11 := ⟨5 + p.val, by omega⟩
def upperCube (i : Fin 4) : Fin 8 := ⟨4 + i.val, by omega⟩
def high (i : Fin 3) : Fin 8 := ⟨4 + i.val, by omega⟩
def firstLower (p : Fin 6) : Fin 4 := upperLow (firstUpper p) (firstSlot p)
def secondLower (p : Fin 6) : Fin 4 := upperLow (secondUpper p) (secondSlot p)
def sharedLower : Fin 6 → Fin 2 → Fin 4 :=
  ![![2, 3], ![1, 3], ![0, 3], ![1, 2], ![0, 2], ![0, 1]]

/-- The two lower cubes other than the differentiated one are shared. -/
theorem lowerProduct_first (P : MvPolynomial (Fin 8) K) (p : Fin 6) :
    lowerProduct P (firstUpper p) = lowerA (evalP P) (firstLower p) *
      (lowerA (evalP P) (sharedLower p 0) * lowerA (evalP P) (sharedLower p 1)) := by
  fin_cases p <;> simp [lowerProduct, Fin.prod_univ_three, firstUpper, firstLower,
    firstSlot, upperLow, sharedLower] <;> ring

/-- The same shared lower factors occur in the second upper cube. -/
theorem lowerProduct_second (P : MvPolynomial (Fin 8) K) (p : Fin 6) :
    lowerProduct P (secondUpper p) = lowerA (evalP P) (secondLower p) *
      (lowerA (evalP P) (sharedLower p 0) * lowerA (evalP P) (sharedLower p 1)) := by
  fin_cases p <;> simp [lowerProduct, Fin.prod_univ_three, secondUpper, secondLower,
    secondSlot, upperLow, sharedLower] <;> ring

/-- Reindex the six checked two-path identities by their initial face coordinate. -/
theorem two_path [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (hGA : GenericAgree (evalP P)) (p : Fin 6) :
    TwoPathAt P (firstUpper p) (secondUpper p) (firstSlot p) (secondSlot p) (coordinate p) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := two_path_six hMA hGA
  fin_cases p
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

/-- All six path identities after clearing to the actual upper polynomial slopes. -/
theorem cleared [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (hGA : GenericAgree (evalP P)) (p : Fin 6) :
    aeval (cubeRestrict P (upperCube (firstUpper p))) (splitDet P (high (firstSlot p))) *
        toRat (upperA (evalP P) (secondUpper p)) ^ 2 *
          toRat (lowerW (evalP P) (coordinate p) (firstLower p)) =
      aeval (cubeRestrict P (upperCube (secondUpper p))) (splitDet P (high (secondSlot p))) *
        toRat (upperA (evalP P) (firstUpper p)) ^ 2 *
          toRat (lowerW (evalP P) (coordinate p) (secondLower p)) := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  have h := two_path hMA hGA p
  change aeval (cubeRestrict P (upperCube (firstUpper p))) (splitDet P (high (firstSlot p))) *
      (gradP P (upperCube (secondUpper p)) 7 * toRat (lowerA (evalP P) (secondLower p))) ^ 2 *
        toRat (lowerW (evalP P) (coordinate p) (firstLower p)) =
    aeval (cubeRestrict P (upperCube (secondUpper p))) (splitDet P (high (secondSlot p))) *
      (gradP P (upperCube (firstUpper p)) 7 * toRat (lowerA (evalP P) (firstLower p))) ^ 2 *
        toRat (lowerW (evalP P) (coordinate p) (secondLower p)) at h
  rw [upperA_rat hMA hreg, upperA_rat hMA hreg,
    lowerProduct_first, lowerProduct_second]
  simp only [map_mul]
  change aeval (cubeRestrict P (upperCube (firstUpper p))) (splitDet P (high (firstSlot p))) *
      (toRat (lowerA (evalP P) (secondLower p)) *
        (toRat (lowerA (evalP P) (sharedLower p 0)) * toRat (lowerA (evalP P) (sharedLower p 1))) *
          gradP P (upperCube (secondUpper p)) 7) ^ 2 *
        toRat (lowerW (evalP P) (coordinate p) (firstLower p)) =
    aeval (cubeRestrict P (upperCube (secondUpper p))) (splitDet P (high (secondSlot p))) *
      (toRat (lowerA (evalP P) (firstLower p)) *
        (toRat (lowerA (evalP P) (sharedLower p 0)) * toRat (lowerA (evalP P) (sharedLower p 1))) *
          gradP P (upperCube (firstUpper p)) 7) ^ 2 *
        toRat (lowerW (evalP P) (coordinate p) (secondLower p))
  linear_combination (toRat (lowerA (evalP P) (sharedLower p 0)) *
    toRat (lowerA (evalP P) (sharedLower p 1))) ^ 2 * h

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotClearedPaths
