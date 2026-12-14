/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotSeparatedProducts

/-!
# Raw and solved factors on the actual upper cubes

The factorizations and nonvanishing needed for the composed-ratio
conditions (Y), reviewed dossier §10.3.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotUpperFactors

open Function Finset MvPolynomial O2Direct
open OneSlotQuadratics OneSlotClearedPaths OneSlotSquareRelations OneSlotSeparatedProducts

noncomputable section

variable {K : Type*} [Field K]

def otherHigh : Fin 3 → Fin 2 → Fin 3 := ![![1, 2], ![0, 2], ![0, 1]]

def raw (c : K) (q : Fin 8 → Quad K) (i : Fin 4) : RatF (Fin 11) K :=
  toRat (C c) * ∏ k : Fin 4, form (q ⟨k.val, by omega⟩) (toRat (X (upperRaw i k)))

def solved (P : MvPolynomial (Fin 8) K) (q : Fin 8 → Quad K) (j : Fin 3) (i : Fin 4) :
    RatF (Fin 11) K :=
  ∏ k : Fin 2, form (q (high (otherHigh j k)))
    (solCoord P ⟨11 + (upperLow i (otherHigh j k)).val, by omega⟩)

def lowerDet (P : MvPolynomial (Fin 8) K) (j : Fin 3) (l : Fin 4) : RatF (Fin 11) K :=
  toRat (rename (faceMap l) (splitDet P (high j)))

theorem raw_ne_zero {c : K} (hc : c ≠ 0) {q : Fin 8 → Quad K}
    (hq : ∀ k, poly (q k) ≠ 0) (i : Fin 4) : raw c q i ≠ 0 := by
  apply mul_ne_zero (toRat_ne_zero_iff.mpr (C_ne_zero.mpr hc))
  apply Finset.prod_ne_zero_iff.mpr
  intro k _
  rw [← toRat_form]
  exact toRat_ne_zero_iff.mpr (form_X_ne_zero _ (hq _))

theorem solved_ne_zero [Infinite K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hreg : regPoly (evalP P) ≠ 0) {q : Fin 8 → Quad K}
    (hq : ∀ k, poly (q k) ≠ 0) (j : Fin 3) (i : Fin 4) : solved P q j i ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr (fun k _ ↦ form_lower_ne_zero hirr hMA hvars hreg _ (hq _))

theorem lowerDet_ne_zero {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ) (j : Fin 3) (l : Fin 4) :
    lowerDet P j l ≠ 0 := by
  apply toRat_ne_zero_iff.mpr
  intro h
  have hz : splitDet P (high j) = 0 :=
    rename_injective _ (faceMap_injective l) (by simpa using h)
  exact splitDet_ne_zero_of_irrFull hirr hMA hvars (by fin_cases j <;> decide) hz

theorem separated_raw (c : K) (q : Fin 8 → Quad K) (i : Fin 4) : Separated (raw c q i) := by
  apply separated_mul
  · exact separated_const c
  · exact separated_prod univ _ (fun k _ ↦ separated_form _ _)

theorem separated_lowerDet {P : MvPolynomial (Fin 8) K} {c : Fin 3 → K}
    {q : Fin 3 → Fin 8 → Quad K} (hF : Factored P c q) (j : Fin 3) (l : Fin 4) :
    Separated (lowerDet P j l) := by
  simp only [lowerDet, hF.2.2 j, map_mul, map_prod, map_form, rename_C, rename_X, toRat_form]
  exact separated_mul (separated_const (c j))
    (separated_prod _ _ (fun k _ ↦ separated_form _ _))

private theorem upper_vector (P : MvPolynomial (Fin 8) K) (i : Fin 4) :
    cubeRestrict P (upperCube i) =
      ![toRat (X (upperRaw i 0)), toRat (X (upperRaw i 1)),
        toRat (X (upperRaw i 2)), toRat (X (upperRaw i 3)),
        solCoord P ⟨11 + (upperLow i 0).val, by omega⟩,
        solCoord P ⟨11 + (upperLow i 1).val, by omega⟩,
        solCoord P ⟨11 + (upperLow i 2).val, by omega⟩, solCoord P 15] := by
  funext s
  fin_cases i <;> fin_cases s <;> rfl

/-- Every actual upper split determinant factors into raw-coordinate and solved-coordinate parts. -/
theorem upper_factorization (P : MvPolynomial (Fin 8) K) {c : Fin 3 → K}
    {q : Fin 3 → Fin 8 → Quad K} (hF : Factored P c q) (j : Fin 3) (i : Fin 4) :
    aeval (cubeRestrict P (upperCube i)) (splitDet P (high j)) =
      raw (c j) (q j) i * solved P (q j) j i := by
  have hC (a : K) : algebraMap K (RatF (Fin 11) K) a = toRat (C a) := rfl
  rw [hF.2.2 j, upper_vector]
  fin_cases j <;>
    simp [high, (active_products _).1, (active_products _).2.1, (active_products _).2.2,
      map_form, hC, raw, solved, otherHigh, Fin.prod_univ_four, Fin.prod_univ_two] <;> ring

def firstLowerSlot : Fin 6 → Fin 3 := ![0, 1, 1, 2, 2, 2]
def secondLowerSlot : Fin 6 → Fin 3 := ![0, 0, 1, 0, 1, 2]

/-- The lower Wronskian in every first path is the corresponding actual lower split determinant. -/
theorem first_lowerW [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (p : Fin 6) :
    toRat (lowerW (evalP P) (coordinate p) (firstLower p)) =
      lowerDet P (firstLowerSlot p) (firstLower p) := by
  have h := FaceLemmaAux.lowerW_eq_rename_splitDet hMA (firstLower p) (high (firstLowerSlot p))
  have he : faceMap (firstLower p) (high (firstLowerSlot p)) = coordinate p := by
    fin_cases p <;> rfl
  rw [he] at h
  exact congrArg toRat h

/-- The lower Wronskian in every second path is its corresponding lower split determinant. -/
theorem second_lowerW [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (p : Fin 6) :
    toRat (lowerW (evalP P) (coordinate p) (secondLower p)) =
      lowerDet P (secondLowerSlot p) (secondLower p) := by
  have h := FaceLemmaAux.lowerW_eq_rename_splitDet hMA (secondLower p) (high (secondLowerSlot p))
  have he : faceMap (secondLower p) (high (secondLowerSlot p)) = coordinate p := by
    fin_cases p <;> rfl
  rw [he] at h
  exact congrArg toRat h

/-- The solved-factor ratio in every path belongs to the separated product class. -/
theorem separated_solved_ratio [Infinite K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) {c : Fin 3 → K} {q : Fin 3 → Fin 8 → Quad K}
    (hF : Factored P c q) (p : Fin 6) :
    Separated (solved P (q (firstSlot p)) (firstSlot p) (firstUpper p) /
      solved P (q (secondSlot p)) (secondSlot p) (secondUpper p)) := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  have h := cleared hMA hGA p
  rw [upper_factorization P hF, upper_factorization P hF,
    first_lowerW hMA, second_lowerW hMA] at h
  have hy := solved_ne_zero hirr hMA hvars hreg (hF.2.1 (secondSlot p))
    (secondSlot p) (secondUpper p)
  have hB := toRat_ne_zero_iff.mpr (upperA_ne_zero_of_reg hreg (secondUpper p))
  have hr := raw_ne_zero (hF.1 (firstSlot p)) (hF.2.1 (firstSlot p)) (firstUpper p)
  have hL := lowerDet_ne_zero hirr hMA hvars (firstLowerSlot p) (firstLower p)
  have he : solved P (q (firstSlot p)) (firstSlot p) (firstUpper p) /
        solved P (q (secondSlot p)) (secondSlot p) (secondUpper p) =
      (toRat (upperA (evalP P) (firstUpper p)) ^ 2 /
        toRat (upperA (evalP P) (secondUpper p)) ^ 2) *
      ((raw (c (secondSlot p)) (q (secondSlot p)) (secondUpper p) *
          lowerDet P (secondLowerSlot p) (secondLower p)) /
        (raw (c (firstSlot p)) (q (firstSlot p)) (firstUpper p) *
          lowerDet P (firstLowerSlot p) (firstLower p))) := by
    field_simp
    linear_combination h
  rw [he]
  exact separated_mul (separated_upper_ratio hirr hMA hvars hGA hF _ _)
    (separated_div (separated_mul (separated_raw _ _ _) (separated_lowerDet hF _ _))
      (separated_mul (separated_raw _ _ _) (separated_lowerDet hF _ _)))

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotUpperFactors
