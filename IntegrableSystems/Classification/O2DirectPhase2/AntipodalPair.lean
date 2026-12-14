module

public import IntegrableSystems.Classification.O2DirectPhase2.AntipodalPairStep2

/-!
# O2 Direct Proof Phase 2 — Antipodal-Pair Rank ≤ 2 Master Classification (`AntipodalPair`)

Completes the Case H (Hyperbolic) forbidden-bucket elimination and proves the **Antipodal-Pair
Master Theorem (`irrClass_of_antipodalPairRankLE2`)**:

Over an algebraically closed field `K` of characteristic `0`, every irreducible, full-support,
multi-affine, generically agreeing 3D cube rule `P ∈ K[X₀, …, X₇]` satisfying
`AntipodalPairRankLE2 P` lies in `IrrClass P`.

Zero jet-tower imports, zero Singular certificates, pure-kernel Lean 4.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase2

open Function Finset MvPolynomial
open O2Thm5Statement O2Direct CornerReversal Symmetry
open scoped Classical

noncomputable section

variable {K : Type*} [Field K]

/-! ## §1. Concrete-Point Kills for the 6 Surviving Subloci -/

/-- Helper: concrete point `zPt = ![1, 1, 2, 3, 5, 2, 3, 5, 7, 11, 13]` in `Fin 11 → K`. -/
private def zPt : Fin 11 → K := ![1, 1, 2, 3, 5, 2, 3, 5, 7, 11, 13]

private lemma zPt_lower0 : (initialOfCoords (zPt (K := K))).lowerFace 0 = ![1, 1, 2, 3, 2, 3, 7, 0] := by
  ext i; fin_cases i <;> rfl
private lemma zPt_lower1 : (initialOfCoords (zPt (K := K))).lowerFace 1 = ![1, 1, 2, 5, 2, 5, 11, 0] := by
  ext i; fin_cases i <;> rfl
private lemma zPt_lower2 : (initialOfCoords (zPt (K := K))).lowerFace 2 = ![1, 1, 3, 5, 3, 5, 13, 0] := by
  ext i; fin_cases i <;> rfl
private lemma zPt_lower3 : (initialOfCoords (zPt (K := K))).lowerFace 3 = ![1, 2, 3, 5, 7, 11, 13, 0] := by
  ext i; fin_cases i <;> rfl
private lemma zPt_upper0 (Q : (Fin 8 → K) → K) :
    (initialOfCoords (zPt (K := K))).upperFace Q 0 =
      ![1, 2, 3, 5, solve Q ![1, 1, 2, 3, 2, 3, 7, 0], solve Q ![1, 1, 2, 5, 2, 5, 11, 0],
        solve Q ![1, 1, 3, 5, 3, 5, 13, 0], 0] := by
  ext i; fin_cases i <;> rfl
private lemma zPt_upper1 (Q : (Fin 8 → K) → K) :
    (initialOfCoords (zPt (K := K))).upperFace Q 1 =
      ![2, 2, 7, 11, solve Q ![1, 1, 2, 3, 2, 3, 7, 0], solve Q ![1, 1, 2, 5, 2, 5, 11, 0],
        solve Q ![1, 2, 3, 5, 7, 11, 13, 0], 0] := by
  ext i; fin_cases i <;> rfl

/-- Concrete-point kill for `B6 (0, b, a, -a)` (`a ≠ 0, b ≠ 0`). -/
private theorem kill_B6_3term [CharZero K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (P : MvPolynomial (Fin 8) K)
    (hP : P = C b * X 1 * X 5 + C a * X 0 * X 7 * X 2 * X 6 * X 3 * X 4 -
      C a * X 0 * X 7 * X 1 * X 5 * X 3 * X 4)
    (hMA : PolyMA P) (hGA : GenericAgree (evalP P)) : False := by
  have hval : ∀ v : Fin 8 → K, evalP P v =
      b * v 1 * v 5 + a * v 0 * v 7 * v 2 * v 6 * v 3 * v 4 -
      a * v 0 * v 7 * v 1 * v 5 * v 3 * v 4 := fun v ↦ by
    rw [evalP, hP]; simp [eval_X]
  have hsl0 : slope (evalP P) ![1, 1, 2, 3, 2, 3, 7, 0] = 66 * a := by
    simp [slope, hval]; ring
  have hsl1 : slope (evalP P) ![1, 1, 2, 5, 2, 5, 11, 0] = 170 * a := by
    simp [slope, hval]; ring
  have hsl2 : slope (evalP P) ![1, 1, 3, 5, 3, 5, 13, 0] = 510 * a := by
    simp [slope, hval]; ring
  have hsl3 : slope (evalP P) ![1, 2, 3, 5, 7, 11, 13, 0] = 595 * a := by
    simp [slope, hval]; ring
  have hl : ∀ ℓ : Fin 4, slope (evalP P) ((initialOfCoords (zPt (K := K))).lowerFace ℓ) ≠ 0 := by
    intro ℓ; fin_cases ℓ
    · change slope (evalP P) ((initialOfCoords (zPt (K := K))).lowerFace 0) ≠ 0
      rw [zPt_lower0, hsl0]; exact mul_ne_zero (by norm_num) ha
    · change slope (evalP P) ((initialOfCoords (zPt (K := K))).lowerFace 1) ≠ 0
      rw [zPt_lower1, hsl1]; exact mul_ne_zero (by norm_num) ha
    · change slope (evalP P) ((initialOfCoords (zPt (K := K))).lowerFace 2) ≠ 0
      rw [zPt_lower2, hsl2]; exact mul_ne_zero (by norm_num) ha
    · change slope (evalP P) ((initialOfCoords (zPt (K := K))).lowerFace 3) ≠ 0
      rw [zPt_lower3, hsl3]; exact mul_ne_zero (by norm_num) ha
  have hx0 : solve (evalP P) ![1, 1, 2, 3, 2, 3, 7, 0] = -b / (22 * a) := by
    rw [solve, hsl0]; simp [hval]; field_simp [ha]; ring
  have hx1 : solve (evalP P) ![1, 1, 2, 5, 2, 5, 11, 0] = -b / (34 * a) := by
    rw [solve, hsl1]; simp [hval]; field_simp [ha]; ring
  have hx2 : solve (evalP P) ![1, 1, 3, 5, 3, 5, 13, 0] = -b / (102 * a) := by
    rw [solve, hsl2]; simp [hval]; field_simp [ha]; ring
  have hx3 : solve (evalP P) ![1, 2, 3, 5, 7, 11, 13, 0] = -22 * b / (595 * a) := by
    rw [solve, hsl3]; simp [hval]; field_simp [ha]; ring
  have hcr := eval_cross_zero_one hMA hGA (zPt (K := K)) hl
  rw [zPt_upper0, zPt_upper1, hx0, hx1, hx2, hx3] at hcr
  simp [slope, hval, ha, hb] at hcr
  field_simp [ha, hb] at hcr
  norm_num [ha, hb] at hcr

/-- Concrete-point kill for `B7 (0, a, b, -b)` (`a ≠ 0, b ≠ 0`). -/
private theorem kill_B7_3term [CharZero K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (P : MvPolynomial (Fin 8) K)
    (hP : P = C a * X 1 * X 6 * X 3 * X 7 + C b * X 0 * X 2 * X 5 * X 4 -
      C b * X 0 * X 1 * X 6 * X 4)
    (hMA : PolyMA P) (hGA : GenericAgree (evalP P)) : False := by
  have hval : ∀ v : Fin 8 → K, evalP P v =
      a * v 1 * v 6 * v 3 * v 7 + b * v 0 * v 2 * v 5 * v 4 -
      b * v 0 * v 1 * v 6 * v 4 := fun v ↦ by
    rw [evalP, hP]; simp [eval_X]
  have hsl0 : slope (evalP P) ![1, 1, 2, 3, 2, 3, 7, 0] = 21 * a := by
    simp [slope, hval]; ring
  have hsl1 : slope (evalP P) ![1, 1, 2, 5, 2, 5, 11, 0] = 55 * a := by
    simp [slope, hval]; ring
  have hsl2 : slope (evalP P) ![1, 1, 3, 5, 3, 5, 13, 0] = 65 * a := by
    simp [slope, hval]; ring
  have hsl3 : slope (evalP P) ![1, 2, 3, 5, 7, 11, 13, 0] = 130 * a := by
    simp [slope, hval]; ring
  have hl : ∀ ℓ : Fin 4, slope (evalP P) ((initialOfCoords (zPt (K := K))).lowerFace ℓ) ≠ 0 := by
    intro ℓ; fin_cases ℓ
    · change slope (evalP P) ((initialOfCoords (zPt (K := K))).lowerFace 0) ≠ 0
      rw [zPt_lower0, hsl0]; exact mul_ne_zero (by norm_num) ha
    · change slope (evalP P) ((initialOfCoords (zPt (K := K))).lowerFace 1) ≠ 0
      rw [zPt_lower1, hsl1]; exact mul_ne_zero (by norm_num) ha
    · change slope (evalP P) ((initialOfCoords (zPt (K := K))).lowerFace 2) ≠ 0
      rw [zPt_lower2, hsl2]; exact mul_ne_zero (by norm_num) ha
    · change slope (evalP P) ((initialOfCoords (zPt (K := K))).lowerFace 3) ≠ 0
      rw [zPt_lower3, hsl3]; exact mul_ne_zero (by norm_num) ha
  have hx0 : solve (evalP P) ![1, 1, 2, 3, 2, 3, 7, 0] = 2 * b / (21 * a) := by
    rw [solve, hsl0]; simp [hval]; field_simp [ha]; ring
  have hx1 : solve (evalP P) ![1, 1, 2, 5, 2, 5, 11, 0] = 2 * b / (55 * a) := by
    rw [solve, hsl1]; simp [hval]; field_simp [ha]; ring
  have hx2 : solve (evalP P) ![1, 1, 3, 5, 3, 5, 13, 0] = -6 * b / (65 * a) := by
    rw [solve, hsl2]; simp [hval]; field_simp [ha]; ring
  have hx3 : solve (evalP P) ![1, 2, 3, 5, 7, 11, 13, 0] = -49 * b / (130 * a) := by
    rw [solve, hsl3]; simp [hval]; field_simp [ha]; ring
  have hcr := eval_cross_zero_one hMA hGA (zPt (K := K)) hl
  rw [zPt_upper0, zPt_upper1, hx0, hx1, hx2, hx3] at hcr
  simp [slope, hval] at hcr
  field_simp [ha, hb] at hcr
  norm_num [ha, hb] at hcr

/-- Concrete-point kill for `B2 (a, -a, a, b, -b, b)` (`a ≠ 0, b ≠ 0`). -/
private theorem kill_B2_6term [CharZero K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (P : MvPolynomial (Fin 8) K)
    (hP : P = C a * (X 2 * X 5 * (X 3 * X 4) - X 1 * X 6 * (X 3 * X 4) + X 1 * X 6 * (X 2 * X 5)) +
      C b * (X 0 * X 7) * (X 3 * X 4 - X 2 * X 5 + X 1 * X 6))
    (hMA : PolyMA P) (hGA : GenericAgree (evalP P)) : False := by
  have hval : ∀ v : Fin 8 → K, evalP P v =
      a * (v 2 * v 5 * (v 3 * v 4) - v 1 * v 6 * (v 3 * v 4) + v 1 * v 6 * (v 2 * v 5)) +
      b * (v 0 * v 7) * (v 3 * v 4 - v 2 * v 5 + v 1 * v 6) := fun v ↦ by
    rw [evalP, hP]; simp [eval_X]
  have hsl0 : slope (evalP P) ![1, 1, 2, 3, 2, 3, 7, 0] = 7 * b := by
    simp [slope, hval]; ring
  have hsl1 : slope (evalP P) ![1, 1, 2, 5, 2, 5, 11, 0] = 11 * b := by
    simp [slope, hval]; ring
  have hsl2 : slope (evalP P) ![1, 1, 3, 5, 3, 5, 13, 0] = 13 * b := by
    simp [slope, hval]; ring
  have hsl3 : slope (evalP P) ![1, 2, 3, 5, 7, 11, 13, 0] = 28 * b := by
    simp [slope, hval]; ring
  have hl : ∀ ℓ : Fin 4, slope (evalP P) ((initialOfCoords (zPt (K := K))).lowerFace ℓ) ≠ 0 := by
    intro ℓ; fin_cases ℓ
    · change slope (evalP P) ((initialOfCoords (zPt (K := K))).lowerFace 0) ≠ 0
      rw [zPt_lower0, hsl0]; exact mul_ne_zero (by norm_num) hb
    · change slope (evalP P) ((initialOfCoords (zPt (K := K))).lowerFace 1) ≠ 0
      rw [zPt_lower1, hsl1]; exact mul_ne_zero (by norm_num) hb
    · change slope (evalP P) ((initialOfCoords (zPt (K := K))).lowerFace 2) ≠ 0
      rw [zPt_lower2, hsl2]; exact mul_ne_zero (by norm_num) hb
    · change slope (evalP P) ((initialOfCoords (zPt (K := K))).lowerFace 3) ≠ 0
      rw [zPt_lower3, hsl3]; exact mul_ne_zero (by norm_num) hb
  have hx0 : solve (evalP P) ![1, 1, 2, 3, 2, 3, 7, 0] = -36 * a / (7 * b) := by
    rw [solve, hsl0]; simp [hval]; field_simp [hb]; ring
  have hx1 : solve (evalP P) ![1, 1, 2, 5, 2, 5, 11, 0] = -100 * a / (11 * b) := by
    rw [solve, hsl1]; simp [hval]; field_simp [hb]; ring
  have hx2 : solve (evalP P) ![1, 1, 3, 5, 3, 5, 13, 0] = -225 * a / (13 * b) := by
    rw [solve, hsl2]; simp [hval]; field_simp [hb]; ring
  have hx3 : solve (evalP P) ![1, 2, 3, 5, 7, 11, 13, 0] = -1103 * a / (28 * b) := by
    rw [solve, hsl3]; simp [hval]; field_simp [hb]; ring
  have hcr := eval_cross_zero_one hMA hGA (zPt (K := K)) hl
  rw [zPt_upper0, zPt_upper1, hx0, hx1, hx2, hx3] at hcr
  simp [slope, hval] at hcr
  field_simp [ha, hb] at hcr
  norm_num [ha, hb] at hcr

/-- Concrete-point kill for `B2 (a, -a, 0, 0, b, 0)` (`a ≠ 0, b ≠ 0`). -/
private theorem kill_B2_3term [CharZero K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (P : MvPolynomial (Fin 8) K)
    (hP : P = C a * (X 2 * X 5 * (X 3 * X 4) - X 1 * X 6 * (X 3 * X 4)) +
      C b * (X 0 * X 7) * (X 2 * X 5))
    (hMA : PolyMA P) (hGA : GenericAgree (evalP P)) : False := by
  have hval : ∀ v : Fin 8 → K, evalP P v =
      a * (v 2 * v 5 * (v 3 * v 4) - v 1 * v 6 * (v 3 * v 4)) +
      b * (v 0 * v 7) * (v 2 * v 5) := fun v ↦ by
    rw [evalP, hP]; simp [eval_X]
  have hsl0 : slope (evalP P) ![1, 1, 2, 3, 2, 3, 7, 0] = 6 * b := by
    simp [slope, hval]; ring
  have hsl1 : slope (evalP P) ![1, 1, 2, 5, 2, 5, 11, 0] = 10 * b := by
    simp [slope, hval]; ring
  have hsl2 : slope (evalP P) ![1, 1, 3, 5, 3, 5, 13, 0] = 15 * b := by
    simp [slope, hval]; ring
  have hsl3 : slope (evalP P) ![1, 2, 3, 5, 7, 11, 13, 0] = 33 * b := by
    simp [slope, hval]; ring
  have hl : ∀ ℓ : Fin 4, slope (evalP P) ((initialOfCoords (zPt (K := K))).lowerFace ℓ) ≠ 0 := by
    intro ℓ; fin_cases ℓ
    · change slope (evalP P) ((initialOfCoords (zPt (K := K))).lowerFace 0) ≠ 0
      rw [zPt_lower0, hsl0]; exact mul_ne_zero (by norm_num) hb
    · change slope (evalP P) ((initialOfCoords (zPt (K := K))).lowerFace 1) ≠ 0
      rw [zPt_lower1, hsl1]; exact mul_ne_zero (by norm_num) hb
    · change slope (evalP P) ((initialOfCoords (zPt (K := K))).lowerFace 2) ≠ 0
      rw [zPt_lower2, hsl2]; exact mul_ne_zero (by norm_num) hb
    · change slope (evalP P) ((initialOfCoords (zPt (K := K))).lowerFace 3) ≠ 0
      rw [zPt_lower3, hsl3]; exact mul_ne_zero (by norm_num) hb
  have hx0 : solve (evalP P) ![1, 1, 2, 3, 2, 3, 7, 0] = a / b := by
    rw [solve, hsl0]; simp [hval]; field_simp [hb]; ring
  have hx1 : solve (evalP P) ![1, 1, 2, 5, 2, 5, 11, 0] = a / b := by
    rw [solve, hsl1]; simp [hval]; field_simp [hb]; ring
  have hx2 : solve (evalP P) ![1, 1, 3, 5, 3, 5, 13, 0] = -2 * a / b := by
    rw [solve, hsl2]; simp [hval]; field_simp [hb]; ring
  have hx3 : solve (evalP P) ![1, 2, 3, 5, 7, 11, 13, 0] = -245 * a / (33 * b) := by
    rw [solve, hsl3]; simp [hval]; field_simp [hb]; ring
  have hcr := eval_cross_zero_one hMA hGA (zPt (K := K)) hl
  rw [zPt_upper0, zPt_upper1, hx0, hx1, hx2, hx3] at hcr
  simp [slope, hval] at hcr
  field_simp [ha, hb] at hcr
  norm_num [ha, hb] at hcr

/-- Concrete-point kill for `B11 (a, -a, a, b, -b, b)` (`a ≠ 0, b ≠ 0`). -/
private theorem kill_B11_6term [CharZero K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (P : MvPolynomial (Fin 8) K)
    (hP : P = C a * (X 3 * X 5 * X 6 * X 7 - X 2 * X 4 * X 6 * X 7 + X 1 * X 4 * X 5 * X 7) +
      C b * (X 0 * X 2 * X 3 * X 6 - X 0 * X 1 * X 3 * X 5 + X 0 * X 1 * X 2 * X 4))
    (hMA : PolyMA P) (hGA : GenericAgree (evalP P)) : False := by
  have hval : ∀ v : Fin 8 → K, evalP P v =
      a * (v 3 * v 5 * v 6 * v 7 - v 2 * v 4 * v 6 * v 7 + v 1 * v 4 * v 5 * v 7) +
      b * (v 0 * v 2 * v 3 * v 6 - v 0 * v 1 * v 3 * v 5 + v 0 * v 1 * v 2 * v 4) := fun v ↦ by
    rw [evalP, hP]; simp [eval_X]
  have hsl0 : slope (evalP P) ![1, 1, 2, 3, 2, 3, 7, 0] = 41 * a := by
    simp [slope, hval]; ring
  have hsl1 : slope (evalP P) ![1, 1, 2, 5, 2, 5, 11, 0] = 241 * a := by
    simp [slope, hval]; ring
  have hsl2 : slope (evalP P) ![1, 1, 3, 5, 3, 5, 13, 0] = 223 * a := by
    simp [slope, hval]; ring
  have hsl3 : slope (evalP P) ![1, 2, 3, 5, 7, 11, 13, 0] = 596 * a := by
    simp [slope, hval]; ring
  have hl : ∀ ℓ : Fin 4, slope (evalP P) ((initialOfCoords (zPt (K := K))).lowerFace ℓ) ≠ 0 := by
    intro ℓ; fin_cases ℓ
    · change slope (evalP P) ((initialOfCoords (zPt (K := K))).lowerFace 0) ≠ 0
      rw [zPt_lower0, hsl0]; exact mul_ne_zero (by norm_num) ha
    · change slope (evalP P) ((initialOfCoords (zPt (K := K))).lowerFace 1) ≠ 0
      rw [zPt_lower1, hsl1]; exact mul_ne_zero (by norm_num) ha
    · change slope (evalP P) ((initialOfCoords (zPt (K := K))).lowerFace 2) ≠ 0
      rw [zPt_lower2, hsl2]; exact mul_ne_zero (by norm_num) ha
    · change slope (evalP P) ((initialOfCoords (zPt (K := K))).lowerFace 3) ≠ 0
      rw [zPt_lower3, hsl3]; exact mul_ne_zero (by norm_num) ha
  have hx0 : solve (evalP P) ![1, 1, 2, 3, 2, 3, 7, 0] = -37 * b / (41 * a) := by
    rw [solve, hsl0]; simp [hval]; field_simp [ha]; ring
  have hx1 : solve (evalP P) ![1, 1, 2, 5, 2, 5, 11, 0] = -89 * b / (241 * a) := by
    rw [solve, hsl1]; simp [hval]; field_simp [ha]; ring
  have hx2 : solve (evalP P) ![1, 1, 3, 5, 3, 5, 13, 0] = -179 * b / (223 * a) := by
    rw [solve, hsl2]; simp [hval]; field_simp [ha]; ring
  have hx3 : solve (evalP P) ![1, 2, 3, 5, 7, 11, 13, 0] = -127 * b / (596 * a) := by
    rw [solve, hsl3]; simp [hval]; field_simp [ha]; ring
  have hcr := eval_cross_zero_one hMA hGA (zPt (K := K)) hl
  rw [zPt_upper0, zPt_upper1, hx0, hx1, hx2, hx3] at hcr
  simp [slope, hval] at hcr
  field_simp [ha, hb] at hcr
  norm_num [ha, hb] at hcr

/-- Concrete-point kill for `B11 (0, 0, a, b, -b, 0)` (`a ≠ 0, b ≠ 0`). -/
private theorem kill_B11_3term [CharZero K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (P : MvPolynomial (Fin 8) K)
    (hP : P = C a * X 1 * X 4 * X 5 * X 7 +
      C b * (X 0 * X 2 * X 3 * X 6 - X 0 * X 1 * X 3 * X 5))
    (hMA : PolyMA P) (hGA : GenericAgree (evalP P)) : False := by
  have hval : ∀ v : Fin 8 → K, evalP P v =
      a * v 1 * v 4 * v 5 * v 7 +
      b * (v 0 * v 2 * v 3 * v 6 - v 0 * v 1 * v 3 * v 5) := fun v ↦ by
    rw [evalP, hP]; simp [eval_X]
  have hsl0 : slope (evalP P) ![1, 1, 2, 3, 2, 3, 7, 0] = 6 * a := by
    simp [slope, hval]; ring
  have hsl1 : slope (evalP P) ![1, 1, 2, 5, 2, 5, 11, 0] = 10 * a := by
    simp [slope, hval]; ring
  have hsl2 : slope (evalP P) ![1, 1, 3, 5, 3, 5, 13, 0] = 15 * a := by
    simp [slope, hval]; ring
  have hsl3 : slope (evalP P) ![1, 2, 3, 5, 7, 11, 13, 0] = 154 * a := by
    simp [slope, hval]; ring
  have hl : ∀ ℓ : Fin 4, slope (evalP P) ((initialOfCoords (zPt (K := K))).lowerFace ℓ) ≠ 0 := by
    intro ℓ; fin_cases ℓ
    · change slope (evalP P) ((initialOfCoords (zPt (K := K))).lowerFace 0) ≠ 0
      rw [zPt_lower0, hsl0]; exact mul_ne_zero (by norm_num) ha
    · change slope (evalP P) ((initialOfCoords (zPt (K := K))).lowerFace 1) ≠ 0
      rw [zPt_lower1, hsl1]; exact mul_ne_zero (by norm_num) ha
    · change slope (evalP P) ((initialOfCoords (zPt (K := K))).lowerFace 2) ≠ 0
      rw [zPt_lower2, hsl2]; exact mul_ne_zero (by norm_num) ha
    · change slope (evalP P) ((initialOfCoords (zPt (K := K))).lowerFace 3) ≠ 0
      rw [zPt_lower3, hsl3]; exact mul_ne_zero (by norm_num) ha
  have hx0 : solve (evalP P) ![1, 1, 2, 3, 2, 3, 7, 0] = -11 * b / (2 * a) := by
    rw [solve, hsl0]; simp [hval]; field_simp [ha]; ring
  have hx1 : solve (evalP P) ![1, 1, 2, 5, 2, 5, 11, 0] = -17 * b / (2 * a) := by
    rw [solve, hsl1]; simp [hval]; field_simp [ha]; ring
  have hx2 : solve (evalP P) ![1, 1, 3, 5, 3, 5, 13, 0] = -34 * b / (3 * a) := by
    rw [solve, hsl2]; simp [hval]; field_simp [ha]; ring
  have hx3 : solve (evalP P) ![1, 2, 3, 5, 7, 11, 13, 0] = -85 * b / (154 * a) := by
    rw [solve, hsl3]; simp [hval]; field_simp [ha]; ring
  have hcr := eval_cross_zero_one hMA hGA (zPt (K := K)) hl
  rw [zPt_upper0, zPt_upper1, hx0, hx1, hx2, hx3] at hcr
  simp [slope, hval, ha, hb] at hcr
  field_simp [ha, hb] at hcr
  norm_num [ha, hb] at hcr

/-! ## §2. Irreducibility & Complementary-Binomial Helpers -/

/-- If `P` is irreducible with `P.vars = Finset.univ` and `P = F * G` where `F` and `G` each
involve some variable NOT in the other, contradiction (`False`). -/
private theorem not_irreducible_of_factor_vars {P F G : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hP : P = F * G)
    {u v : Fin 8} (hu : u ∈ F.vars) (hv : v ∈ G.vars) : False := by
  rcases hirr.isUnit_or_isUnit hP with hFu | hGu
  · rw [vars_eq_empty_of_isUnit hFu] at hu; exact Finset.notMem_empty u hu
  · rw [vars_eq_empty_of_isUnit hGu] at hv; exact Finset.notMem_empty v hv

/-- Helper: injectivity of `T ↦ ∑ k ∈ T, Finsupp.single k 1` on `Finset (Fin 4)`. -/
private lemma finset_eq_of_sum_single_eq {T1 T2 : Finset (Fin 4)}
    (h : (∑ k ∈ T1, Finsupp.single k (1 : ℕ)) = ∑ k ∈ T2, Finsupp.single k 1) : T1 = T2 := by
  ext k
  have hv := congrArg (fun f : Fin 4 →₀ ℕ ↦ f k) h
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole, Finset.filter_eq'] at hv
  by_cases h1 : k ∈ T1 <;> by_cases h2 : k ∈ T2 <;> simp [h1, h2] at hv ⊢

/-- Helper: `antiHypExp s T (antiPair k).1 = if k ∈ T then 1 else 0`. -/
private lemma antiHypExp_pair_fst (s : Fin 4 → Bool) (T : Finset (Fin 4)) (k : Fin 4) :
    antiHypExp s T (antiPair k).1 = if k ∈ T then 1 else 0 := by
  fin_cases k <;> simp [antiPair, antiHypExp_apply]

/-- If `Q` has support of cardinality `≤ 2` and `P = eval4Hom Q (antiCanHA s) (antiCanHB s)` has
`P.vars = Finset.univ` and `GenericAgree (evalP P)`, then `IrrClass P` (via complementary binomial!). -/
private theorem irrClass_of_anti_card_le_two [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} {Q : MvPolynomial (Fin 4) K} {s : Fin 4 → Bool}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hQ : ∀ j : Fin 4, Q.degreeOf j ≤ 1)
    (hP : P = eval4Hom Q (antiCanHA s) (antiCanHB s))
    (hcard : (Finset.univ.filter fun T : Finset (Fin 4) ↦ Q.coeff (∑ k ∈ T, Finsupp.single k 1) ≠ 0).card ≤ 2) :
    IrrClass P := by
  have _ := hMA
  have _ := hQ
  let S_Q := Finset.univ.filter fun T : Finset (Fin 4) ↦ Q.coeff (∑ k ∈ T, Finsupp.single k 1) ≠ 0
  -- Every `k : Fin 4` must appear in some `T ∈ S_Q` and be absent from some `T' ∈ S_Q` (else `X_{i_k}` divides `P` or misses `P`)!
  have hfull4 : ∀ k : Fin 4, (∃ T ∈ S_Q, k ∈ T) ∧ (∃ T ∈ S_Q, k ∉ T) := by
    intro k
    have hiP : (antiPair k).1 ∈ P.vars := by rw [hvars]; exact mem_univ _
    have hP_sum : P = ∑ T ∈ S_Q, monomial (antiHypExp s T) (Q.coeff (∑ j ∈ T, Finsupp.single j 1)) := by
      rw [hP, eval4Hom_antiCanH_eq_sum]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun T _ hT ↦ ?_).symm
      have hc0 : Q.coeff (∑ j ∈ T, Finsupp.single j 1) = 0 := by
        simpa [S_Q] using hT
      rw [hc0, monomial_zero]
    constructor
    · by_contra hno; push Not at hno
      have hnot : (antiPair k).1 ∉ P.vars := by
        rw [hP_sum]; intro hm
        obtain ⟨T, hT, hmT⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hm)
        obtain ⟨m, hm1, hm2⟩ := (mem_vars_iff_mem_support _).mp hmT
        have heq := Finset.mem_singleton.mp (support_monomial_subset hm1)
        rw [heq] at hm2
        have h0 : antiHypExp s T (antiPair k).1 = 0 := by
          rw [antiHypExp_pair_fst, ite_eq_right (hno T hT)]
        exact Finsupp.mem_support_iff.mp hm2 h0
      exact hnot hiP
    · by_contra hno; push Not at hno
      -- Every `T ∈ S_Q` has `k ∈ T` ⇒ `X (antiPair k).1 ∣ P`, contradicting `hirr` + `hvars`!
      have hX_dvd : X (antiPair k).1 ∣ P := by
        rw [hP_sum]
        refine Finset.dvd_sum fun T hT ↦ ?_
        have hkT : k ∈ T := hno T hT
        have h1 : antiHypExp s T (antiPair k).1 = 1 := by
          rw [antiHypExp_pair_fst, ite_eq_left hkT]
        refine ⟨monomial (antiHypExp s T - Finsupp.single (antiPair k).1 1)
          (Q.coeff (∑ j ∈ T, Finsupp.single j 1)), ?_⟩
        rw [X, monomial_mul_monomial, one_mul]
        refine congrArg (fun e ↦ monomial e _) ?_
        ext v; by_cases hv : v = (antiPair k).1
        · subst hv; simp [h1]
        · simp [hv]
      obtain ⟨R, hR⟩ := hX_dvd
      have hR_var : ∃ w : Fin 8, w ∈ R.vars := by
        let w : Fin 8 := (antiPair k).2
        have hwne : w ≠ (antiPair k).1 := (antiPair_ne k).symm
        have hwP : w ∈ P.vars := by rw [hvars]; exact mem_univ w
        rw [hR] at hwP
        rcases Finset.mem_union.mp (vars_mul _ _ hwP) with h1 | h2
        · simp [vars_X, hwne] at h1
        · exact ⟨w, h2⟩
      obtain ⟨w, hw⟩ := hR_var
      exact not_irreducible_of_factor_vars hirr hR (u := (antiPair k).1) (by simp [vars_X]) hw
  -- From `S_Q.card ≤ 2` and `hfull4`, `S_Q = {T1, T1ᶜ}` for some `T1`!
  obtain ⟨T1, hT1, h01⟩ := (hfull4 0).1
  obtain ⟨T2, hT2, h02⟩ := (hfull4 0).2
  have hne12 : T1 ≠ T2 := fun h ↦ h02 (h ▸ h01)
  have hSQ_eq : S_Q = {T1, T2} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro T hT; simp only [mem_insert, mem_singleton] at hT; rcases hT with rfl | rfl <;> assumption
    · rw [Finset.card_pair hne12]; exact hcard
  have hT2_compl : T2 = T1ᶜ := by
    ext k; rw [mem_compl]
    obtain ⟨Ta, hTa, hka⟩ := (hfull4 k).1
    obtain ⟨Tb, hTb, hkb⟩ := (hfull4 k).2
    rw [hSQ_eq] at hTa hTb
    simp only [mem_insert, mem_singleton] at hTa hTb
    by_cases hk1 : k ∈ T1
    · simp only [hk1, not_true_eq_false, iff_false]
      rcases hTb with rfl | rfl
      · exact absurd hk1 hkb
      · exact hkb
    · simp only [hk1, not_false_eq_true, iff_true]
      rcases hTa with rfl | rfl
      · exact absurd hka hk1
      · exact hka
  -- Rewrite `P` as `C a * (∏ v ∈ U, X v) + C b * (∏ v ∈ Uᶜ, X v)`!
  let a := Q.coeff (∑ k ∈ T1, Finsupp.single k 1)
  let b := Q.coeff (∑ k ∈ T1ᶜ, Finsupp.single k 1)
  have ha : a ≠ 0 := (Finset.mem_filter.mp hT1).2
  have hT1c : T1ᶜ ∈ S_Q := hT2_compl ▸ hT2
  have hb : b ≠ 0 := (Finset.mem_filter.mp hT1c).2
  let U : Finset (Fin 8) := Finset.univ.filter (fun v : Fin 8 ↦ antiHypExp s T1 v = 1)
  have hU_compl : Uᶜ = Finset.univ.filter (fun v : Fin 8 ↦ antiHypExp s T1ᶜ v = 1) := by
    ext v; simp only [U, mem_compl, Finset.mem_filter, mem_univ, true_and]
    fin_cases v
    · simp only [antiHypExp_apply, mem_compl]; split_ifs ; simp_all
    · simp only [antiHypExp_apply, mem_compl]; split_ifs <;> simp_all
    · simp only [antiHypExp_apply, mem_compl]; split_ifs <;> simp_all
    · simp only [antiHypExp_apply, mem_compl]; split_ifs <;> simp_all
    · simp only [antiHypExp_apply, mem_compl]; cases s 3 <;> split_ifs <;> simp_all
    · simp only [antiHypExp_apply, mem_compl]; cases s 2 <;> split_ifs <;> simp_all
    · simp only [antiHypExp_apply, mem_compl]; cases s 1 <;> split_ifs <;> simp_all
    · simp only [antiHypExp_apply, mem_compl]; cases s 0 <;> split_ifs <;> simp_all
  have hmon_prod : ∀ T : Finset (Fin 4),
      monomial (antiHypExp s T) (1 : K) =
        ∏ v ∈ Finset.univ.filter (fun v : Fin 8 ↦ antiHypExp s T v = 1), (X v : MvPolynomial (Fin 8) K) := by
    intro T
    have hprod : ∀ W : Finset (Fin 8),
        (∏ v ∈ W, (X v : MvPolynomial (Fin 8) K)) = monomial (∑ v ∈ W, Finsupp.single v 1) 1 := by
      intro W; induction W using Finset.induction_on with
      | empty => simp [monomial_zero']
      | insert x u hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, X, monomial_mul_monomial, one_mul]
    rw [hprod]
    refine congrArg (fun e ↦ monomial e (1 : K)) ?_
    ext v
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole, Finset.filter_eq',
      Finset.mem_filter, mem_univ, true_and]
    fin_cases v
    · simp only [antiHypExp_apply]; split_ifs <;> simp_all
    · simp only [antiHypExp_apply]; split_ifs <;> simp_all
    · simp only [antiHypExp_apply]; split_ifs <;> simp_all
    · simp only [antiHypExp_apply]; split_ifs <;> simp_all
    · simp only [antiHypExp_apply]; cases s 3 <;> split_ifs <;> simp_all
    · simp only [antiHypExp_apply]; cases s 2 <;> split_ifs <;> simp_all
    · simp only [antiHypExp_apply]; cases s 1 <;> split_ifs <;> simp_all
    · simp only [antiHypExp_apply]; cases s 0 <;> split_ifs <;> simp_all
  have hP_bin : P = C a * (∏ v ∈ U, X v) + C b * (∏ v ∈ Uᶜ, X v) := by
    rw [hP, eval4Hom_antiCanH_eq_sum]
    have hsub : ∑ T : Finset (Fin 4), monomial (antiHypExp s T) (Q.coeff (∑ k ∈ T, Finsupp.single k 1)) =
        ∑ T ∈ S_Q, monomial (antiHypExp s T) (Q.coeff (∑ k ∈ T, Finsupp.single k 1)) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun T _ hT ↦ ?_).symm
      have hc0 : Q.coeff (∑ k ∈ T, Finsupp.single k 1) = 0 := by simpa [S_Q] using hT
      rw [hc0, monomial_zero]
    rw [hsub, hSQ_eq, Finset.sum_pair hne12, hT2_compl]
    have h1 : monomial (antiHypExp s T1) a = C a * monomial (antiHypExp s T1) 1 := by rw [C_mul_monomial, mul_one]
    have h2 : monomial (antiHypExp s T1ᶜ) b = C b * monomial (antiHypExp s T1ᶜ) 1 := by rw [C_mul_monomial, mul_one]
    rw [show Q.coeff (∑ k ∈ T1, Finsupp.single k 1) = a from rfl,
      show Q.coeff (∑ k ∈ T1ᶜ, Finsupp.single k 1) = b from rfl, h1, h2, hmon_prod T1, hmon_prod T1ᶜ, hU_compl]
  rw [hP_bin] at hGA ⊢
  exact irrClass_of_complementary_binomial U ha hb hGA

/-! ## §3. The 7 Forbidden-Bucket Killers -/

/-- Helper: extract `eval4Hom` from a list of `(mask, coeff)` pairs for a fixed sign pattern `s`. -/
private def qOfMasks (terms : List (Fin 16 × K)) : MvPolynomial (Fin 4) K :=
  (terms.map fun p ↦ C p.2 * ∏ k ∈ maskToFinset p.1, (X k : MvPolynomial (Fin 4) K)).sum

/-- Helper: `invPull` preserves `Irreducible`, `PolyMA`, `vars = univ`, `GenericAgree`. -/
private theorem gdet_inv : gdet ((0 : K), (1 : K), (1 : K), (0 : K)) ≠ 0 := by
  simp [gdet]

/-- Helper: if `Q` is supported in a forbidden mask set `M`, then `Q = ∑ e ∈ M, C (Q.coeff (e_vec e)) * ∏ k ∈ maskToFinset e, X k`. -/
private theorem eq_sum_of_support_subset_masks {Q : MvPolynomial (Fin 4) K}
    (hQ : ∀ j : Fin 4, Q.degreeOf j ≤ 1) {M : Finset (Fin 16)}
    (hsub : ∀ T : Finset (Fin 4), Q.coeff (∑ k ∈ T, Finsupp.single k 1) ≠ 0 → finsetToMask T ∈ M) :
    Q = ∑ e ∈ M, C (Q.coeff (∑ k ∈ maskToFinset e, Finsupp.single k 1)) *
      ∏ k ∈ maskToFinset e, (X k : MvPolynomial (Fin 4) K) := by
  have hQ_all : Q = ∑ T : Finset (Fin 4),
      C (Q.coeff (∑ k ∈ T, Finsupp.single k 1)) * ∏ k ∈ T, (X k : MvPolynomial (Fin 4) K) := by
    ext m; rw [coeff_sum]
    have hprod : ∀ T : Finset (Fin 4),
        ∏ k ∈ T, (X k : MvPolynomial (Fin 4) K) = monomial (∑ k ∈ T, Finsupp.single k 1) 1 := by
      intro T; induction T using Finset.induction_on with
      | empty => simp [monomial_zero']
      | insert a u ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X, monomial_mul_monomial, one_mul]
    simp_rw [hprod, C_mul_monomial, mul_one, coeff_monomial]
    by_cases hm : m ∈ Q.support
    · have hle : ∀ j, m j ≤ 1 := fun j ↦
        (degreeOf_eq_sup j Q ▸ Finset.le_sup (f := fun e : Fin 4 →₀ ℕ ↦ e j) hm).trans (hQ j)
      let S0 := Finset.univ.filter (fun j : Fin 4 ↦ m j = 1)
      have hS0 : ∑ j ∈ S0, Finsupp.single j 1 = m := by
        ext j; simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole,
          Finset.filter_eq', Finset.mem_filter, mem_univ, true_and, S0]
        have := hle j; by_cases h1 : m j = 1 <;> simp [h1] ; omega
      rw [Finset.sum_eq_single S0]
      · rw [ite_eq_left hS0, hS0]
      · intro T _ hne; rw [ite_eq_right]; intro heq; apply hne; ext j
        have hv := congrArg (fun f : Fin 4 →₀ ℕ ↦ f j) heq
        simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole,
          Finset.filter_eq', Finset.mem_filter, mem_univ, true_and, S0] at hv ⊢
        have := hle j; by_cases hj : j ∈ T <;> simp [hj] at hv ⊢ <;> omega
      · intro h; exact absurd (mem_univ S0) h
    · rw [notMem_support_iff.mp hm]
      exact (Finset.sum_eq_zero fun T _ ↦ by
        split_ifs with heq
        · rw [heq, notMem_support_iff.mp hm]
        · rfl).symm
  have hbij : ∑ T : Finset (Fin 4), C (Q.coeff (∑ k ∈ T, Finsupp.single k 1)) * ∏ k ∈ T, (X k : MvPolynomial (Fin 4) K) =
      ∑ e : Fin 16, C (Q.coeff (∑ k ∈ maskToFinset e, Finsupp.single k 1)) * ∏ k ∈ maskToFinset e, (X k : MvPolynomial (Fin 4) K) := by
    refine Finset.sum_bij (fun T _ ↦ finsetToMask T) (fun _ _ ↦ mem_univ _) ?_ ?_ ?_
    · intro T1 _ T2 _ h; rw [← maskToFinset_finsetToMask T1, ← maskToFinset_finsetToMask T2, h]
    · intro e _; exact ⟨maskToFinset e, mem_univ _, by revert e; decide⟩
    · intro T _; rw [maskToFinset_finsetToMask]
  conv_lhs => rw [hQ_all, hbij]
  have hre : ∀ x : Fin 16, finsetToMask (maskToFinset x) = x := by decide
  have hsub_eq : ∑ e ∈ M, C (Q.coeff (∑ k ∈ maskToFinset e, Finsupp.single k 1)) *
        ∏ k ∈ maskToFinset e, (X k : MvPolynomial (Fin 4) K) =
      ∑ e ∈ (Finset.univ : Finset (Fin 16)), C (Q.coeff (∑ k ∈ maskToFinset e, Finsupp.single k 1)) *
        ∏ k ∈ maskToFinset e, (X k : MvPolynomial (Fin 4) K) :=
    Finset.sum_subset (Finset.subset_univ M) fun e _ heM ↦ by
      have hc0 : Q.coeff (∑ k ∈ maskToFinset e, Finsupp.single k 1) = 0 := by
        by_contra hnz
        have := hsub (maskToFinset e) hnz
        rw [hre e] at this; exact heM this
      rw [hc0, map_zero, zero_mul]
  exact hsub_eq.symm

/-! ## §3. Linearity & Expansion Helpers for `eval4Hom` -/

private theorem eval4Hom_add (Q1 Q2 : MvPolynomial (Fin 4) K) (A B : Fin 4 → MvPolynomial (Fin 8) K) :
    eval4Hom (Q1 + Q2) A B = eval4Hom Q1 A B + eval4Hom Q2 A B := by
  simp only [eval4Hom, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, add_mul, Finset.sum_add_distrib]

private theorem eval4Hom_prod_X (U : Finset (Fin 4)) (A B : Fin 4 → MvPolynomial (Fin 8) K) :
    eval4Hom (∏ k ∈ U, (X k : MvPolynomial (Fin 4) K)) A B = (∏ k ∈ U, A k) * (∏ k ∈ Uᶜ, B k) := by
  have hprod : ∏ k ∈ U, (X k : MvPolynomial (Fin 4) K) = monomial (∑ k ∈ U, Finsupp.single k 1) 1 := by
    induction U using Finset.induction_on with
    | empty => simp [monomial_zero']
    | insert a u ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X, monomial_mul_monomial, one_mul]
  rw [eval4Hom, hprod, Finset.sum_eq_single U]
  · simp
  · intro T _ hne
    rw [coeff_monomial, ite_eq_right]
    · simp
    · intro heq; apply hne; ext k
      have hv := congrArg (fun f : Fin 4 →₀ ℕ ↦ f k) heq
      simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole, Finset.filter_eq'] at hv
      by_cases h1 : k ∈ U <;> by_cases h2 : k ∈ T <;> simp [h1, h2] at hv ⊢
  · intro h; exact absurd (mem_univ U) h

private theorem eval4Hom_one (A B : Fin 4 → MvPolynomial (Fin 8) K) :
    eval4Hom (1 : MvPolynomial (Fin 4) K) A B = ∏ k : Fin 4, B k := by
  have h := eval4Hom_prod_X (∅ : Finset (Fin 4)) A B
  simpa using h

private theorem eval4Hom_C (a : K) (A B : Fin 4 → MvPolynomial (Fin 8) K) :
    eval4Hom (C a) A B = C a * ∏ k : Fin 4, B k := by
  rw [show (C a : MvPolynomial (Fin 4) K) = C a * 1 from (mul_one _).symm, ← eval4Hom_C_mul, eval4Hom_one]

/-- Every `T : Finset (Fin 4)` satisfies `degreeOf j (∏ k ∈ T, X k) ≤ 1`. -/
private theorem degreeOf_prod_X_le_one (T : Finset (Fin 4)) (j : Fin 4) :
    (∏ k ∈ T, (X k : MvPolynomial (Fin 4) K)).degreeOf j ≤ 1 := by
  have hprod : ∏ k ∈ T, (X k : MvPolynomial (Fin 4) K) = monomial (∑ k ∈ T, Finsupp.single k 1) 1 := by
    induction T using Finset.induction_on with
    | empty => simp [monomial_zero']
    | insert a u ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X, monomial_mul_monomial, one_mul]
  rw [hprod, degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have heq := Finset.mem_singleton.mp (support_monomial_subset hm)
  rw [heq, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, Finset.sum_boole, Finset.filter_eq']
  by_cases hj : j ∈ T <;> simp [hj]

private theorem degreeOf_sum_C_prod_X_le_one {M : Finset (Fin 16)} (f : Fin 16 → K) (j : Fin 4) :
    (∑ e ∈ M, C (f e) * ∏ k ∈ maskToFinset e, (X k : MvPolynomial (Fin 4) K)).degreeOf j ≤ 1 := by
  induction M using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    rw [Finset.sum_insert ha]
    refine (degreeOf_add_le j _ _).trans (max_le ?_ ih)
    refine (degreeOf_mul_le j _ _).trans ?_
    simp [degreeOf_prod_X_le_one]

/-- `invPull` on a sum of `C (f e) * ∏ k ∈ maskToFinset e, X k` replaces each mask `e` by `15 - e`! -/
private theorem invPull_sum_masks (s : Fin 4 → Bool) (M : Finset (Fin 16)) (f : Fin 16 → K) :
    invPull (eval4Hom (∑ e ∈ M, C (f e) * ∏ k ∈ maskToFinset e, (X k : MvPolynomial (Fin 4) K))
        (antiCanHA s) (antiCanHB s)) =
      eval4Hom (∑ e ∈ M, C (f e) * ∏ k ∈ (maskToFinset e)ᶜ, (X k : MvPolynomial (Fin 4) K))
        (antiCanHA s) (antiCanHB s) := by
  rw [invPull_eval4Hom_antiCanH]
  congr 1
  have hprod : ∀ T : Finset (Fin 4),
      ∏ k ∈ T, (X k : MvPolynomial (Fin 4) K) = monomial (∑ k ∈ T, Finsupp.single k 1) 1 := by
    intro T; induction T using Finset.induction_on with
    | empty => simp [monomial_zero']
    | insert a u ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X, monomial_mul_monomial, one_mul]
  have hvec_inj : ∀ T1 T2 : Finset (Fin 4),
      (∑ k ∈ T1, Finsupp.single k (1 : ℕ)) = ∑ k ∈ T2, Finsupp.single k 1 → T1 = T2 := by
    intro T1 T2 heq; ext k
    have hv := congrArg (fun g : Fin 4 →₀ ℕ ↦ g k) heq
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole, Finset.filter_eq'] at hv
    by_cases h1 : k ∈ T1 <;> by_cases h2 : k ∈ T2 <;> simp [h1, h2] at hv ⊢
  ext m
  simp only [coeff_sum, hprod, C_mul_monomial, mul_one, coeff_monomial]
  by_cases hm : ∃ e ∈ M, ∑ k ∈ (maskToFinset e)ᶜ, Finsupp.single k 1 = m
  · obtain ⟨e0, he0M, he0m⟩ := hm
    have hRHS : (∑ e ∈ M, if ∑ k ∈ (maskToFinset e)ᶜ, Finsupp.single k 1 = m then f e else 0) = f e0 := by
      rw [Finset.sum_eq_single e0]
      · rw [ite_eq_left he0m]
      · intro e _ hne; rw [ite_eq_right]; intro h
        have hcomp := hvec_inj _ _ (h.trans he0m.symm)
        have hmf : maskToFinset e = maskToFinset e0 := by
          rw [← compl_compl (maskToFinset e), ← compl_compl (maskToFinset e0), hcomp]
        apply hne
        have : finsetToMask (maskToFinset e) = finsetToMask (maskToFinset e0) := congrArg finsetToMask hmf
        have hre : ∀ x : Fin 16, finsetToMask (maskToFinset x) = x := by decide
        rwa [hre e, hre e0] at this
      · intro h; exact absurd he0M h
    rw [hRHS, Finset.sum_eq_single (maskToFinset e0)ᶜ]
    · rw [ite_eq_left he0m, compl_compl, Finset.sum_eq_single e0]
      · rw [ite_eq_left rfl]
      · intro e _ hne; rw [ite_eq_right]; intro h
        have hmf := hvec_inj _ _ h
        apply hne
        have : finsetToMask (maskToFinset e) = finsetToMask (maskToFinset e0) := congrArg finsetToMask hmf
        have hre : ∀ x : Fin 16, finsetToMask (maskToFinset x) = x := by decide
        rwa [hre e, hre e0] at this
      · intro h; exact absurd he0M h
    · intro T _ hne; rw [ite_eq_right]; intro h; exact hne (hvec_inj _ _ (h.trans he0m.symm))
    · intro h; exact absurd (mem_univ _) h
  · push Not at hm
    have hRHS : (∑ e ∈ M, if ∑ k ∈ (maskToFinset e)ᶜ, Finsupp.single k 1 = m then f e else 0) = 0 :=
      Finset.sum_eq_zero fun e he ↦ ite_eq_right (hm e he)
    rw [hRHS]
    refine Finset.sum_eq_zero fun T _ ↦ ?_
    split_ifs with hTm
    · refine Finset.sum_eq_zero fun e he ↦ ite_eq_right fun heT ↦ hm e he ?_
      have hmf := hvec_inj _ _ heT
      rw [hmf, compl_compl, hTm]
    · rfl

/-- Helper: `invPull` preserves irreducibility, multi-affinity, full support, generic agreement,
and `IrrClass`. -/
private theorem invPull_hyp [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) :
    Irreducible (invPull P) ∧ PolyMA (invPull P) ∧ (invPull P).vars = Finset.univ ∧
      GenericAgree (evalP (invPull P)) ∧ (IrrClass (invPull P) → IrrClass P) :=
  ⟨irreducible_cubePull_of_det_ne_zero hirr hMA hvars (fun _ ↦ gdet_inv),
   polyMA_cubePull P _,
   vars_cubePull_of_det_ne_zero hirr hMA hvars (fun _ ↦ gdet_inv),
   genericAgree_cubePull_const_of_irrFull hirr hMA hvars hGA gdet_inv,
   (irrClass_iff_cubePull_const_of_irrFull hirr hMA hvars hGA gdet_inv).mp⟩

/-- Helper: `rename (Symmetry.gen 2)` preserves irreducibility, multi-affinity, full support,
generic agreement, and `IrrClass`. -/
private theorem gen2_hyp [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) :
    Irreducible (rename (Symmetry.gen 2) P) ∧ PolyMA (rename (Symmetry.gen 2) P) ∧
      (rename (Symmetry.gen 2) P).vars = Finset.univ ∧
      GenericAgree (evalP (rename (Symmetry.gen 2) P)) ∧
      (IrrClass (rename (Symmetry.gen 2) P) → IrrClass P) :=
  ⟨irreducible_rename_gen_two hirr,
   polyMA_rename_gen_two hMA,
   vars_rename_gen_two hvars,
   (genericAgree_rename_gen_two hMA).mpr hGA,
   (irrClass_iff_rename_gen_two hMA).mp⟩

/-- Helper: if `P = F * G` with `u ∈ F.vars` and `u ∉ G.vars`... even simpler: if `P = X u * G`
and `P.vars = Finset.univ`, then `¬ Irreducible P`! -/
private theorem not_irred_of_X_mul {P G : MvPolynomial (Fin 8) K} (u : Fin 8)
    (hirr : Irreducible P) (hvars : P.vars = Finset.univ) (hP : P = X u * G) : False := by
  let v : Fin 8 := if u = 0 then 1 else 0
  have hvu : v ≠ u := by
    dsimp only [v]; split_ifs with h
    · subst h; decide
    · exact Ne.symm h
  have hvP : v ∈ P.vars := by rw [hvars]; exact mem_univ v
  rw [hP] at hvP
  rcases Finset.mem_union.mp (vars_mul _ _ hvP) with h1 | h2
  · simp [vars_X, hvu] at h1
  · exact not_irreducible_of_factor_vars hirr hP (u := u) (by simp [vars_X]) h2

/-- Helper: if `P = (X a * X b - X c * X d) * G` where `a, b, c, d` are distinct from some `w`,
and `P.vars = Finset.univ`, then `¬ Irreducible P`! -/
private theorem not_irred_of_binom2_mul {P G : MvPolynomial (Fin 8) K}
    (a b c d w : Fin 8) (ha : a ≠ c) (hab : a ≠ d) (hwa : w ≠ a) (hwb : w ≠ b) (hwc : w ≠ c) (hwd : w ≠ d)
    (hirr : Irreducible P) (hvars : P.vars = Finset.univ)
    (hP : P = (X a * X b - X c * X d) * G) : False := by
  have haF : a ∈ (X a * X b - X c * X d : MvPolynomial (Fin 8) K).vars := by
    refine (mem_vars_iff_mem_support a).mpr ⟨Finsupp.single a 1 + Finsupp.single b 1, mem_support_iff.mpr ?_,
      Finsupp.mem_support_iff.mpr (by simp)⟩
    rw [coeff_sub]
    have h1 : (X a * X b : MvPolynomial (Fin 8) K) = monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 := by
      simp [X, monomial_mul_monomial]
    have h2 : (X c * X d : MvPolynomial (Fin 8) K) = monomial (Finsupp.single c 1 + Finsupp.single d 1) 1 := by
      simp [X, monomial_mul_monomial]
    rw [h1, h2, coeff_monomial, coeff_monomial, ite_eq_left rfl, ite_eq_right]
    · simp
    · intro heq
      have := congrArg (fun f : Fin 8 →₀ ℕ ↦ f a) heq
      simp [Finsupp.single_apply, ha, hab] at this
      omega
  have hwP : w ∈ P.vars := by rw [hvars]; exact mem_univ w
  rw [hP] at hwP
  rcases Finset.mem_union.mp (vars_mul _ _ hwP) with h1 | h2
  · rw [sub_eq_add_neg] at h1
    rcases Finset.mem_union.mp (vars_add_subset _ _ h1) with h11 | h12
    · rcases Finset.mem_union.mp (vars_mul _ _ h11) with h | h <;> simp [vars_X, hwa, hwb] at h
    · rw [vars_neg] at h12
      rcases Finset.mem_union.mp (vars_mul _ _ h12) with h | h <;> simp [vars_X, hwc, hwd] at h
  · exact not_irreducible_of_factor_vars hirr hP haF h2

/-- Helper: if `Q` is supported in a 2-element set of masks, `irrClass_of_anti_card_le_two` applies. -/
private theorem irrClass_of_anti_two_masks [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} {Q : MvPolynomial (Fin 4) K} {s : Fin 4 → Bool}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hQ : ∀ j : Fin 4, Q.degreeOf j ≤ 1)
    (hP : P = eval4Hom Q (antiCanHA s) (antiCanHB s))
    (T1 T2 : Finset (Fin 4))
    (hsub : ∀ T : Finset (Fin 4), Q.coeff (∑ k ∈ T, Finsupp.single k 1) ≠ 0 → T = T1 ∨ T = T2) :
    IrrClass P := by
  refine irrClass_of_anti_card_le_two hirr hMA hvars hGA hQ hP ?_
  calc (Finset.univ.filter fun T : Finset (Fin 4) ↦ Q.coeff (∑ k ∈ T, Finsupp.single k 1) ≠ 0).card
      ≤ ({T1, T2} : Finset (Finset (Fin 4))).card := Finset.card_le_card fun T hT ↦ by
        simpa using hsub T (Finset.mem_filter.mp hT).2
    _ ≤ 2 := Finset.card_le_two

/-- Helper: if `P = eval4Hom Q (antiCanHA s) (antiCanHB s)` and `k ∉ Q.vars` (i.e. `Q.degreeOf k = 0`),
then `(antiPair k).1 ∉ P.vars`, contradicting `P.vars = Finset.univ`! -/
private theorem false_of_Q_missing_var {P : MvPolynomial (Fin 8) K} {Q : MvPolynomial (Fin 4) K}
    {s : Fin 4 → Bool} (hvars : P.vars = Finset.univ)
    (hP : P = eval4Hom Q (antiCanHA s) (antiCanHB s))
    (k : Fin 4) (hk : k ∉ Q.vars) : False := by
  have hiP : (antiPair k).1 ∈ P.vars := by rw [hvars]; exact mem_univ _
  have hnot : (antiPair k).1 ∉ P.vars := by
    rw [hP, eval4Hom_antiCanH_eq_sum]; intro hm
    obtain ⟨T, -, hmT⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hm)
    by_cases hkT : k ∈ T
    · have hc0 : Q.coeff (∑ j ∈ T, Finsupp.single j 1) = 0 := by
        by_contra hnz
        exact hk ((mem_vars_iff_mem_support k).mpr ⟨_, mem_support_iff.mpr hnz,
          Finsupp.mem_support_iff.mpr (by simp [Finsupp.finsetSum_apply, Finsupp.single_apply, hkT])⟩)
      rw [hc0, monomial_zero] at hmT; simp at hmT
    · obtain ⟨m, hm1, hm2⟩ := (mem_vars_iff_mem_support _).mp hmT
      rw [Finset.mem_singleton.mp (support_monomial_subset hm1)] at hm2
      have h0 : antiHypExp s T (antiPair k).1 = 0 := by
        rw [antiHypExp_pair_fst, ite_eq_right hkT]
      exact Finsupp.mem_support_iff.mp hm2 h0
  exact hnot hiP

/-! ## §4. The 7 Forbidden-Bucket Killers -/

/-- **Killer `B10`**: `s = (F,F,F,F)`, `Q = c0 + c1*Y0*Y3 + c2*Y0*Y2 + c3*Y0*Y1` is impossible! -/
private theorem kill_B10 [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} {c0 c1 c2 c3 : K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    (hP : P = eval4Hom (C c0 + C c1 * (X 0 * X 3) + C c2 * (X 0 * X 2) + C c3 * (X 0 * X 1))
      (antiCanHA ![false, false, false, false]) (antiCanHB ![false, false, false, false])) :
    False := by
  let s : Fin 4 → Bool := ![false, false, false, false]
  let Q : MvPolynomial (Fin 4) K := C c0 + C c1 * (X 0 * X 3) + C c2 * (X 0 * X 2) + C c3 * (X 0 * X 1)
  have hQ_MA : ∀ j : Fin 4, Q.degreeOf j ≤ 1 := by
    intro j
    have hEq : Q = ∑ e ∈ ({0, 9, 5, 3} : Finset (Fin 16)),
        C (if e = 0 then c0 else if e = 9 then c1 else if e = 5 then c2 else c3) *
          ∏ k ∈ maskToFinset e, (X k : MvPolynomial (Fin 4) K) := by
      have h0 : maskToFinset (0 : Fin 16) = ∅ := by decide
      have h9 : maskToFinset (9 : Fin 16) = {0, 3} := by decide
      have h5 : maskToFinset (5 : Fin 16) = {0, 2} := by decide
      have h3 : maskToFinset (3 : Fin 16) = {0, 1} := by decide
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte, h0, h9, h5, h3,
        Finset.prod_empty, mul_one, Finset.prod_insert, Finset.prod_singleton, Q]
      ring
    rw [hEq]; exact degreeOf_sum_C_prod_X_le_one _ j
  have hP_exp : P = C c0 * (X 4 * X 5 * X 6 * X 7) + C c1 * (X 0 * X 3 * X 5 * X 6) +
      C c2 * (X 0 * X 2 * X 4 * X 6) + C c3 * (X 0 * X 1 * X 4 * X 5) := by
    have h03 : (X 0 * X 3 : MvPolynomial (Fin 4) K) = ∏ k ∈ ({0, 3} : Finset (Fin 4)), X k := by simp
    have h02 : (X 0 * X 2 : MvPolynomial (Fin 4) K) = ∏ k ∈ ({0, 2} : Finset (Fin 4)), X k := by simp
    have h01 : (X 0 * X 1 : MvPolynomial (Fin 4) K) = ∏ k ∈ ({0, 1} : Finset (Fin 4)), X k := by simp
    have hc03 : ({0, 3} : Finset (Fin 4))ᶜ = {1, 2} := by decide
    have hc02 : ({0, 2} : Finset (Fin 4))ᶜ = {1, 3} := by decide
    have hc01 : ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} := by decide
    rw [hP, eval4Hom_add, eval4Hom_add, eval4Hom_add, eval4Hom_C, ← eval4Hom_C_mul, ← eval4Hom_C_mul,
      ← eval4Hom_C_mul, h03, h02, h01, eval4Hom_prod_X, eval4Hom_prod_X, eval4Hom_prod_X,
      hc03, hc02, hc01, Fin.prod_univ_four]
    simp only [Finset.prod_insert, Finset.mem_singleton, Fin.reduceEq, not_false_eq_true,
      Finset.prod_singleton, antiCanHA, antiCanHB, antiPair, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]
    ring
  have hc0_ne : c0 ≠ 0 := by
    intro h0; subst h0
    apply not_irred_of_X_mul 0 hirr hvars
    rw [hP_exp]; simp only [map_zero, zero_mul, zero_add]
    exact show _ = X 0 * (C c1 * X 3 * X 5 * X 6 + C c2 * X 2 * X 4 * X 6 + C c3 * X 1 * X 4 * X 5) by ring
  have hc12 : c1 ≠ 0 ∨ c2 ≠ 0 := by
    by_contra h; push Not at h
    rcases h with ⟨rfl, rfl⟩
    have h2n : (2 : Fin 4) ∉ Q.vars := by
      dsimp only [Q]; simp only [map_zero, zero_mul, add_zero]
      intro hm
      rcases Finset.mem_union.mp (vars_add_subset _ _ hm) with ha | hb
      · simp [vars_C] at ha
      · rcases Finset.mem_union.mp (vars_mul _ _ hb) with h1 | h2
        · simp [vars_C] at h1
        · rcases Finset.mem_union.mp (vars_mul _ _ h2) with h | h <;> simp [vars_X] at h
    exact false_of_Q_missing_var hvars hP 2 h2n
  have hQ0 : evalVarZero 0 Q = C c0 := by
    simp [Q, evalVarZero, map_add, map_mul]
  have hQ1 : pderiv 0 Q = C c1 * X 3 + C c2 * X 2 + C c3 * X 1 := by
    simp [Q, map_add, Derivation.leibniz, smul_eq_mul, pderiv_X]
  have _ : Infinite K := IsAlgClosed.instInfinite
  let F3 : MvPolynomial (Fin 3) K :=
    X 0 * X 1 * X 2 * (C c2 * X 0 + C c1 * X 1) * (C c2 * X 0 + C c1 * X 2) * (C c2 * X 1 + C c1 * X 2)
  have hlin_ne : ∀ i j : Fin 3, i ≠ j → (C c2 * X i + C c1 * X j : MvPolynomial (Fin 3) K) ≠ 0 := fun i j hij h0 ↦ by
    have hci := congrArg (fun F : MvPolynomial (Fin 3) K ↦ F.coeff (Finsupp.single i 1)) h0
    have hcj := congrArg (fun F : MvPolynomial (Fin 3) K ↦ F.coeff (Finsupp.single j 1)) h0
    simp [coeff_C_mul, MvPolynomial.coeff_X, Finsupp.single_left_inj one_ne_zero, hij, hij.symm] at hci hcj
    exact hc12.elim (fun h ↦ h hcj) (fun h ↦ h hci)
  have hF3_ne : F3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) (X_ne_zero 2))
      (hlin_ne 0 1 (by decide))) (hlin_ne 0 2 (by decide))) (hlin_ne 1 2 (by decide))
  obtain ⟨p, hp⟩ := exists_eval_ne_zero_iff.mpr hF3_ne
  simp only [F3, map_mul, map_add, eval_C, eval_X] at hp
  have hx2 : p 0 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hp))))
  have hx3 : p 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hp))))
  have hx4 : p 2 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hp)))
  have h01 : c2 * p 0 + c1 * p 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hp))
  have h02 : c2 * p 0 + c1 * p 2 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hp)
  have h12 : c2 * p 1 + c1 * p 2 ≠ 0 := right_ne_zero_of_mul hp
  have hvan := anti_Q0_C4_vanish hirr hMA hvars hGA hQ_MA hP 1 (p 0) (p 1) (p 2) 1 1 1
    one_ne_zero hx2 hx3 hx4 one_ne_zero one_ne_zero one_ne_zero
    (by simp [hQ0, hc0_ne])
    (by simp [hQ1, pairVal]; convert h01 using 1; ring)
    (by simp [hQ0, hc0_ne])
    (by simp [hQ1, pairVal]; convert h02 using 1; ring)
    (by simp [hQ0, hc0_ne])
    (by simp [hQ1, pairVal]; convert h12 using 1; ring)
  simp only [hQ0, eval_C] at hvan
  exact hc0_ne hvan

/-- Core kill for `B8` when `c0 ≠ 0 ∧ c2 ≠ 0`. -/
private theorem kill_B8_core [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} {c0 c1 c2 c3 : K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    (hP : P = eval4Hom (C c0 * (X 2 * X 3) + C c1 * (X 1 * X 2) + C c2 * (X 0 * X 3) + C c3 * (X 0 * X 1))
      (antiCanHA ![false, true, false, true]) (antiCanHB ![false, true, false, true]))
    (hc0 : c0 ≠ 0) (hc2 : c2 ≠ 0) : False := by
  let s : Fin 4 → Bool := ![false, true, false, true]
  let Q : MvPolynomial (Fin 4) K := C c0 * (X 2 * X 3) + C c1 * (X 1 * X 2) + C c2 * (X 0 * X 3) + C c3 * (X 0 * X 1)
  have hQ_MA : ∀ j : Fin 4, Q.degreeOf j ≤ 1 := by
    intro j
    have hEq : Q = ∑ e ∈ ({12, 6, 9, 3} : Finset (Fin 16)),
        C (if e = 12 then c0 else if e = 6 then c1 else if e = 9 then c2 else c3) *
          ∏ k ∈ maskToFinset e, (X k : MvPolynomial (Fin 4) K) := by
      have h12 : maskToFinset (12 : Fin 16) = {2, 3} := by decide
      have h6 : maskToFinset (6 : Fin 16) = {1, 2} := by decide
      have h9 : maskToFinset (9 : Fin 16) = {0, 3} := by decide
      have h3 : maskToFinset (3 : Fin 16) = {0, 1} := by decide
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte, h12, h6, h9, h3,
        Finset.prod_insert, Finset.prod_singleton, Q]
      ring
    rw [hEq]; exact degreeOf_sum_C_prod_X_le_one _ j
  have hQ0 : evalVarZero 0 Q = C c0 * (X 2 * X 3) + C c1 * (X 1 * X 2) := by
    simp [Q, evalVarZero, map_add, map_mul]
  have hQ1 : pderiv 0 Q = C c2 * X 3 + C c3 * X 1 := by
    simp [Q, map_add, Derivation.leibniz, smul_eq_mul, pderiv_X]
  have h1 := anti_Q0_C4_vanish hirr hMA hvars hGA hQ_MA hP 1 1 1 1 1 1 1
    one_ne_zero one_ne_zero one_ne_zero one_ne_zero one_ne_zero one_ne_zero one_ne_zero
    (by simp [hQ0, pairVal, hc0]) (by simp [hQ1, pairVal, hc2])
    (by simp [hQ0, pairVal, hc0]) (by simp [hQ1, pairVal, hc2])
    (by simp [hQ0, pairVal, hc0]) (by simp [hQ1, pairVal, hc2])
  have h2 := anti_Q0_C4_vanish hirr hMA hvars hGA hQ_MA hP 1 1 2 1 1 1 1
    one_ne_zero one_ne_zero (by norm_num) one_ne_zero one_ne_zero one_ne_zero one_ne_zero
    (by simp [hQ0, pairVal, hc0]) (by simp [hQ1, pairVal, hc2])
    (by simp [hQ0, pairVal, hc0]) (by simp [hQ1, pairVal, hc2])
    (by simp [hQ0, pairVal, hc0]) (by simp [hQ1, pairVal, hc2])
  simp only [hQ0, hQ1, pairVal, map_add, map_mul, eval_C, eval_X, Matrix.cons_val,
    Bool.false_eq_true, ↓reduceIte, zero_mul, mul_zero, add_zero, mul_one, one_mul, div_one] at h1 h2
  have h2K : (2 : K) ≠ 0 := by norm_num
  field_simp [hc0, hc2, h2K] at h1 h2
  have h1' : c0 + c1 = 0 := by linear_combination h1
  have h2' : 2 * c0 + c1 = 0 := by linear_combination h2
  exact hc0 (by linear_combination h2' - h1')

/-- **Killer `B8`**: `s = (F,T,F,T)`, masks `{12, 6, 9, 3}` ⇒ `IrrClass P`! -/
private theorem kill_B8 [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} {c0 c1 c2 c3 : K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    (hP : P = eval4Hom (C c0 * (X 2 * X 3) + C c1 * (X 1 * X 2) + C c2 * (X 0 * X 3) + C c3 * (X 0 * X 1))
      (antiCanHA ![false, true, false, true]) (antiCanHB ![false, true, false, true])) :
    IrrClass P := by
  have _ : Infinite K := IsAlgClosed.instInfinite
  let s : Fin 4 → Bool := ![false, true, false, true]
  let Q : MvPolynomial (Fin 4) K := C c0 * (X 2 * X 3) + C c1 * (X 1 * X 2) + C c2 * (X 0 * X 3) + C c3 * (X 0 * X 1)
  have hQ_MA : ∀ j : Fin 4, Q.degreeOf j ≤ 1 := by
    intro j
    have hEq : Q = ∑ e ∈ ({12, 6, 9, 3} : Finset (Fin 16)),
        C (if e = 12 then c0 else if e = 6 then c1 else if e = 9 then c2 else c3) *
          ∏ k ∈ maskToFinset e, (X k : MvPolynomial (Fin 4) K) := by
      have h12 : maskToFinset (12 : Fin 16) = {2, 3} := by decide
      have h6 : maskToFinset (6 : Fin 16) = {1, 2} := by decide
      have h9 : maskToFinset (9 : Fin 16) = {0, 3} := by decide
      have h3 : maskToFinset (3 : Fin 16) = {0, 1} := by decide
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte, h12, h6, h9, h3,
        Finset.prod_insert, Finset.prod_singleton, Q]
      ring
    rw [hEq]; exact degreeOf_sum_C_prod_X_le_one _ j
  have hinv_eq : invPull P = eval4Hom (C c3 * (X 2 * X 3) + C c2 * (X 1 * X 2) + C c1 * (X 0 * X 3) + C c0 * (X 0 * X 1))
      (antiCanHA s) (antiCanHB s) := by
    have hQ_eq : Q = ∑ e ∈ ({12, 6, 9, 3} : Finset (Fin 16)),
        C (if e = 12 then c0 else if e = 6 then c1 else if e = 9 then c2 else c3) *
          ∏ k ∈ maskToFinset e, (X k : MvPolynomial (Fin 4) K) := by
      have h12 : maskToFinset (12 : Fin 16) = {2, 3} := by decide
      have h6 : maskToFinset (6 : Fin 16) = {1, 2} := by decide
      have h9 : maskToFinset (9 : Fin 16) = {0, 3} := by decide
      have h3 : maskToFinset (3 : Fin 16) = {0, 1} := by decide
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte, h12, h6, h9, h3,
        Finset.prod_insert, Finset.prod_singleton, Q]
      ring
    rw [hP, show (C c0 * (X 2 * X 3) + C c1 * (X 1 * X 2) + C c2 * (X 0 * X 3) + C c3 * (X 0 * X 1)) = Q from rfl,
      hQ_eq, invPull_sum_masks]
    congr 1
    have h12 : (maskToFinset (12 : Fin 16))ᶜ = {0, 1} := by decide
    have h6 : (maskToFinset (6 : Fin 16))ᶜ = {0, 3} := by decide
    have h9 : (maskToFinset (9 : Fin 16))ᶜ = {1, 2} := by decide
    have h3 : (maskToFinset (3 : Fin 16))ᶜ = {2, 3} := by decide
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte, h12, h6, h9, h3,
      Finset.prod_insert, Finset.prod_singleton]
    ring
  by_cases h02 : c0 ≠ 0 ∧ c2 ≠ 0
  · exact False.elim (kill_B8_core hirr hMA hvars hGA hP h02.1 h02.2)
  · by_cases h31 : c3 ≠ 0 ∧ c1 ≠ 0
    · obtain ⟨hi, hm, hv, hg, -⟩ := invPull_hyp hirr hMA hvars hGA
      exact False.elim (kill_B8_core hi hm hv hg hinv_eq h31.1 h31.2)
    · rw [not_and_or] at h02 h31; push Not at h02 h31
      rcases h02 with rfl | rfl
      · rcases h31 with rfl | rfl
        · -- `c0 = 0, c3 = 0`: at most 2 terms `{1, 2}` and `{0, 3}`!
          refine irrClass_of_anti_two_masks hirr hMA hvars hGA hQ_MA hP {1, 2} {0, 3} fun T hT ↦ ?_
          have hQ2 : Q = monomial (∑ k ∈ ({1, 2} : Finset (Fin 4)), Finsupp.single k 1) c1 +
              monomial (∑ k ∈ ({0, 3} : Finset (Fin 4)), Finsupp.single k 1) c2 := by
            dsimp only [Q]; simp [X, monomial_mul_monomial, C_mul_monomial]
          rw [hQ2, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, coeff_monomial] at hT
          by_cases h1 : (∑ k ∈ ({1, 2} : Finset (Fin 4)), Finsupp.single k 1) = ∑ k ∈ T, Finsupp.single k 1
          · left; exact (finset_eq_of_sum_single_eq h1).symm
          · rw [ite_eq_right h1, zero_add] at hT
            by_cases h2 : (∑ k ∈ ({0, 3} : Finset (Fin 4)), Finsupp.single k 1) = ∑ k ∈ T, Finsupp.single k 1
            · right; exact (finset_eq_of_sum_single_eq h2).symm
            · rw [ite_eq_right h2] at hT; exact absurd rfl hT
        · -- `c0 = 0, c1 = 0`: `X 0 ∣ P`!
          exfalso; apply not_irred_of_X_mul 0 hirr hvars
          have h03 : (X 0 * X 3 : MvPolynomial (Fin 4) K) = ∏ k ∈ ({0, 3} : Finset (Fin 4)), X k := by simp
          have h01 : (X 0 * X 1 : MvPolynomial (Fin 4) K) = ∏ k ∈ ({0, 1} : Finset (Fin 4)), X k := by simp
          have hc03 : ({0, 3} : Finset (Fin 4))ᶜ = {1, 2} := by decide
          have hc01 : ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} := by decide
          rw [hP]; simp only [map_zero, zero_mul, zero_add]
          rw [eval4Hom_add, ← eval4Hom_C_mul, ← eval4Hom_C_mul, h03, h01, eval4Hom_prod_X, eval4Hom_prod_X, hc03, hc01]
          simp only [Finset.prod_insert, Finset.mem_singleton, Fin.reduceEq, not_false_eq_true,
            Finset.prod_singleton, antiCanHA, antiCanHB, antiPair, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]
          exact show _ = X 0 * (C c2 * (X 3 * X 4 * X 5) + C c3 * (X 1 * X 6 * X 5)) by ring
      · rcases h31 with rfl | rfl
        · -- `c2 = 0, c3 = 0`: `0 ∉ Q.vars`!
          exfalso; refine false_of_Q_missing_var hvars hP 0 ?_
          simp only [map_zero, zero_mul, add_zero]
          intro hm
          rcases Finset.mem_union.mp (vars_add_subset _ _ hm) with ha | hb
          · rcases Finset.mem_union.mp (vars_mul _ _ ha) with h1 | h2
            · simp [vars_C] at h1
            · rcases Finset.mem_union.mp (vars_mul _ _ h2) with h | h <;> simp [vars_X] at h
          · rcases Finset.mem_union.mp (vars_mul _ _ hb) with h1 | h2
            · simp [vars_C] at h1
            · rcases Finset.mem_union.mp (vars_mul _ _ h2) with h | h <;> simp [vars_X] at h
        · -- `c2 = 0, c1 = 0`: at most 2 terms `{2, 3}` and `{0, 1}`!
          refine irrClass_of_anti_two_masks hirr hMA hvars hGA hQ_MA hP {2, 3} {0, 1} fun T hT ↦ ?_
          have hQ2 : Q = monomial (∑ k ∈ ({2, 3} : Finset (Fin 4)), Finsupp.single k 1) c0 +
              monomial (∑ k ∈ ({0, 1} : Finset (Fin 4)), Finsupp.single k 1) c3 := by
            dsimp only [Q]; simp [X, monomial_mul_monomial, C_mul_monomial]
          rw [hQ2, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, coeff_monomial] at hT
          by_cases h1 : (∑ k ∈ ({2, 3} : Finset (Fin 4)), Finsupp.single k 1) = ∑ k ∈ T, Finsupp.single k 1
          · left; exact (finset_eq_of_sum_single_eq h1).symm
          · rw [ite_eq_right h1, zero_add] at hT
            by_cases h2 : (∑ k ∈ ({0, 1} : Finset (Fin 4)), Finsupp.single k 1) = ∑ k ∈ T, Finsupp.single k 1
            · right; exact (finset_eq_of_sum_single_eq h2).symm
            · rw [ite_eq_right h2] at hT; exact absurd rfl hT

/-- Core `x₁ = 0` relation for `B7`: `c0 ≠ 0 ∧ c2 ≠ 0 → c0 + c1 = 0`. -/
private theorem kill_B7_core [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} {c0 c1 c2 c3 : K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    (hP : P = eval4Hom (C c0 * (X 2 * X 3) + C c1 * (X 1 * X 3) + C c2 * (X 0 * X 2) + C c3 * (X 0 * X 1))
      (antiCanHA ![false, true, true, false]) (antiCanHB ![false, true, true, false]))
    (hc0 : c0 ≠ 0) (hc2 : c2 ≠ 0) : c0 + c1 = 0 := by
  let s : Fin 4 → Bool := ![false, true, true, false]
  let Q : MvPolynomial (Fin 4) K := C c0 * (X 2 * X 3) + C c1 * (X 1 * X 3) + C c2 * (X 0 * X 2) + C c3 * (X 0 * X 1)
  have hQ_MA : ∀ j : Fin 4, Q.degreeOf j ≤ 1 := by
    intro j
    have hEq : Q = ∑ e ∈ ({12, 10, 5, 3} : Finset (Fin 16)),
        C (if e = 12 then c0 else if e = 10 then c1 else if e = 5 then c2 else c3) *
          ∏ k ∈ maskToFinset e, (X k : MvPolynomial (Fin 4) K) := by
      have h12 : maskToFinset (12 : Fin 16) = {2, 3} := by decide
      have h10 : maskToFinset (10 : Fin 16) = {1, 3} := by decide
      have h5 : maskToFinset (5 : Fin 16) = {0, 2} := by decide
      have h3 : maskToFinset (3 : Fin 16) = {0, 1} := by decide
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte, h12, h10, h5, h3,
        Finset.prod_insert, Finset.prod_singleton, Q]
      ring
    rw [hEq]; exact degreeOf_sum_C_prod_X_le_one _ j
  have hQ0 : evalVarZero 0 Q = C c0 * (X 2 * X 3) + C c1 * (X 1 * X 3) := by
    simp [Q, evalVarZero, map_add, map_mul]
  have hQ1 : pderiv 0 Q = C c2 * X 2 + C c3 * X 1 := by
    simp [Q, map_add, Derivation.leibniz, smul_eq_mul, pderiv_X]
  have h1 := anti_Q0_C4_vanish hirr hMA hvars hGA hQ_MA hP 1 1 1 1 1 1 1
    one_ne_zero one_ne_zero one_ne_zero one_ne_zero one_ne_zero one_ne_zero one_ne_zero
    (by simp [hQ0, pairVal, hc0]) (by simp [hQ1, pairVal, hc2])
    (by simp [hQ0, pairVal, hc0]) (by simp [hQ1, pairVal, hc2])
    (by simp [hQ0, pairVal, hc0]) (by simp [hQ1, pairVal, hc2])
  simp only [hQ0, hQ1, pairVal, map_add, map_mul, eval_C, eval_X, Matrix.cons_val,
    Bool.false_eq_true, ↓reduceIte] at h1
  field_simp [hc0, hc2] at h1
  linear_combination h1

/-- **Killer `B7`**: `s = (F,T,T,F)`, masks `{12, 10, 5, 3}` ⇒ `IrrClass P`! -/
private theorem kill_B7 [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} {c0 c1 c2 c3 : K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    (hP : P = eval4Hom (C c0 * (X 2 * X 3) + C c1 * (X 1 * X 3) + C c2 * (X 0 * X 2) + C c3 * (X 0 * X 1))
      (antiCanHA ![false, true, true, false]) (antiCanHB ![false, true, true, false])) :
    IrrClass P := by
  have _ : Infinite K := IsAlgClosed.instInfinite
  let s : Fin 4 → Bool := ![false, true, true, false]
  let Q : MvPolynomial (Fin 4) K := C c0 * (X 2 * X 3) + C c1 * (X 1 * X 3) + C c2 * (X 0 * X 2) + C c3 * (X 0 * X 1)
  have hQ_MA : ∀ j : Fin 4, Q.degreeOf j ≤ 1 := by
    intro j
    have hEq : Q = ∑ e ∈ ({12, 10, 5, 3} : Finset (Fin 16)),
        C (if e = 12 then c0 else if e = 10 then c1 else if e = 5 then c2 else c3) *
          ∏ k ∈ maskToFinset e, (X k : MvPolynomial (Fin 4) K) := by
      have h12 : maskToFinset (12 : Fin 16) = {2, 3} := by decide
      have h10 : maskToFinset (10 : Fin 16) = {1, 3} := by decide
      have h5 : maskToFinset (5 : Fin 16) = {0, 2} := by decide
      have h3 : maskToFinset (3 : Fin 16) = {0, 1} := by decide
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte, h12, h10, h5, h3,
        Finset.prod_insert, Finset.prod_singleton, Q]
      ring
    rw [hEq]; exact degreeOf_sum_C_prod_X_le_one _ j
  have hP_exp : P = C c0 * (X 2 * X 5 * X 3 * X 7) + C c1 * (X 1 * X 6 * X 3 * X 7) +
      C c2 * (X 0 * X 2 * X 5 * X 4) + C c3 * (X 0 * X 1 * X 6 * X 4) := by
    have h23 : (X 2 * X 3 : MvPolynomial (Fin 4) K) = ∏ k ∈ ({2, 3} : Finset (Fin 4)), X k := by simp
    have h13 : (X 1 * X 3 : MvPolynomial (Fin 4) K) = ∏ k ∈ ({1, 3} : Finset (Fin 4)), X k := by simp
    have h02 : (X 0 * X 2 : MvPolynomial (Fin 4) K) = ∏ k ∈ ({0, 2} : Finset (Fin 4)), X k := by simp
    have h01 : (X 0 * X 1 : MvPolynomial (Fin 4) K) = ∏ k ∈ ({0, 1} : Finset (Fin 4)), X k := by simp
    have hc23 : ({2, 3} : Finset (Fin 4))ᶜ = {0, 1} := by decide
    have hc13 : ({1, 3} : Finset (Fin 4))ᶜ = {0, 2} := by decide
    have hc02 : ({0, 2} : Finset (Fin 4))ᶜ = {1, 3} := by decide
    have hc01 : ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} := by decide
    rw [hP, eval4Hom_add, eval4Hom_add, eval4Hom_add, ← eval4Hom_C_mul, ← eval4Hom_C_mul,
      ← eval4Hom_C_mul, ← eval4Hom_C_mul, h23, h13, h02, h01, eval4Hom_prod_X, eval4Hom_prod_X,
      eval4Hom_prod_X, eval4Hom_prod_X, hc23, hc13, hc02, hc01]
    simp only [Finset.prod_insert, Finset.mem_singleton, Fin.reduceEq, not_false_eq_true,
      Finset.prod_singleton, antiCanHA, antiCanHB, antiPair, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]
    ring
  have hinv_eq : invPull P = eval4Hom (C c3 * (X 2 * X 3) + C c2 * (X 1 * X 3) + C c1 * (X 0 * X 2) + C c0 * (X 0 * X 1))
      (antiCanHA s) (antiCanHB s) := by
    have hQ_eq : Q = ∑ e ∈ ({12, 10, 5, 3} : Finset (Fin 16)),
        C (if e = 12 then c0 else if e = 10 then c1 else if e = 5 then c2 else c3) *
          ∏ k ∈ maskToFinset e, (X k : MvPolynomial (Fin 4) K) := by
      have h12 : maskToFinset (12 : Fin 16) = {2, 3} := by decide
      have h10 : maskToFinset (10 : Fin 16) = {1, 3} := by decide
      have h5 : maskToFinset (5 : Fin 16) = {0, 2} := by decide
      have h3 : maskToFinset (3 : Fin 16) = {0, 1} := by decide
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte, h12, h10, h5, h3,
        Finset.prod_insert, Finset.prod_singleton, Q]
      ring
    rw [hP, show (C c0 * (X 2 * X 3) + C c1 * (X 1 * X 3) + C c2 * (X 0 * X 2) + C c3 * (X 0 * X 1)) = Q from rfl,
      hQ_eq, invPull_sum_masks]
    congr 1
    have h12 : (maskToFinset (12 : Fin 16))ᶜ = {0, 1} := by decide
    have h10 : (maskToFinset (10 : Fin 16))ᶜ = {0, 2} := by decide
    have h5 : (maskToFinset (5 : Fin 16))ᶜ = {1, 3} := by decide
    have h3 : (maskToFinset (3 : Fin 16))ᶜ = {2, 3} := by decide
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte, h12, h10, h5, h3,
      Finset.prod_insert, Finset.prod_singleton]
    ring
  have hP_inv_exp : invPull P = C c3 * (X 2 * X 5 * X 3 * X 7) + C c2 * (X 1 * X 6 * X 3 * X 7) +
      C c1 * (X 0 * X 2 * X 5 * X 4) + C c0 * (X 0 * X 1 * X 6 * X 4) := by
    have h23 : (X 2 * X 3 : MvPolynomial (Fin 4) K) = ∏ k ∈ ({2, 3} : Finset (Fin 4)), X k := by simp
    have h13 : (X 1 * X 3 : MvPolynomial (Fin 4) K) = ∏ k ∈ ({1, 3} : Finset (Fin 4)), X k := by simp
    have h02 : (X 0 * X 2 : MvPolynomial (Fin 4) K) = ∏ k ∈ ({0, 2} : Finset (Fin 4)), X k := by simp
    have h01 : (X 0 * X 1 : MvPolynomial (Fin 4) K) = ∏ k ∈ ({0, 1} : Finset (Fin 4)), X k := by simp
    have hc23 : ({2, 3} : Finset (Fin 4))ᶜ = {0, 1} := by decide
    have hc13 : ({1, 3} : Finset (Fin 4))ᶜ = {0, 2} := by decide
    have hc02 : ({0, 2} : Finset (Fin 4))ᶜ = {1, 3} := by decide
    have hc01 : ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} := by decide
    rw [hinv_eq, eval4Hom_add, eval4Hom_add, eval4Hom_add, ← eval4Hom_C_mul, ← eval4Hom_C_mul,
      ← eval4Hom_C_mul, ← eval4Hom_C_mul, h23, h13, h02, h01, eval4Hom_prod_X, eval4Hom_prod_X,
      eval4Hom_prod_X, eval4Hom_prod_X, hc23, hc13, hc02, hc01]
    simp only [Finset.prod_insert, Finset.mem_singleton, Fin.reduceEq, not_false_eq_true,
      Finset.prod_singleton, antiCanHA, antiCanHB, antiPair, s, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]
    ring
  obtain ⟨hi, hm, hv, hg, -⟩ := invPull_hyp hirr hMA hvars hGA
  by_cases hc0 : c0 = 0
  · subst hc0
    by_cases hc1 : c1 = 0
    · subst hc1; exfalso; apply not_irred_of_X_mul 0 hirr hvars
      rw [hP_exp]; simp only [map_zero, zero_mul, zero_add]
      exact show _ = X 0 * (C c2 * (X 2 * X 5 * X 4) + C c3 * (X 1 * X 6 * X 4)) by ring
    · by_cases hc3 : c3 = 0
      · subst hc3
        refine irrClass_of_anti_two_masks hirr hMA hvars hGA hQ_MA hP {1, 3} {0, 2} fun T hT ↦ ?_
        have hQ2 : Q = monomial (∑ k ∈ ({1, 3} : Finset (Fin 4)), Finsupp.single k 1) c1 +
            monomial (∑ k ∈ ({0, 2} : Finset (Fin 4)), Finsupp.single k 1) c2 := by
          dsimp only [Q]; simp [X, monomial_mul_monomial, C_mul_monomial]
        rw [hQ2, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, coeff_monomial] at hT
        by_cases h1 : (∑ k ∈ ({1, 3} : Finset (Fin 4)), Finsupp.single k 1) = ∑ k ∈ T, Finsupp.single k 1
        · left; exact (finset_eq_of_sum_single_eq h1).symm
        · rw [ite_eq_right h1, zero_add] at hT
          by_cases h2 : (∑ k ∈ ({0, 2} : Finset (Fin 4)), Finsupp.single k 1) = ∑ k ∈ T, Finsupp.single k 1
          · right; exact (finset_eq_of_sum_single_eq h2).symm
          · rw [ite_eq_right h2] at hT; exact absurd rfl hT
      · have h32 := kill_B7_core hi hm hv hg hinv_eq hc3 hc1
        have hc2_eq : c2 = -c3 := by linear_combination h32
        exfalso
        refine kill_B7_3term hc1 (neg_ne_zero.mpr hc3) P ?_ hMA hGA
        rw [hP_exp, hc2_eq]; simp only [map_zero, zero_mul, zero_add, map_neg]; ring
  · by_cases hc2 : c2 = 0
    · subst hc2
      by_cases hc3 : c3 = 0
      · subst hc3; exfalso; refine false_of_Q_missing_var hvars hP 0 ?_
        simp only [map_zero, zero_mul, add_zero]
        intro hmem
        rcases Finset.mem_union.mp (vars_add_subset _ _ hmem) with ha | hb
        · rcases Finset.mem_union.mp (vars_mul _ _ ha) with h1 | h2
          · simp [vars_C] at h1
          · rcases Finset.mem_union.mp (vars_mul _ _ h2) with h | h <;> simp [vars_X] at h
        · rcases Finset.mem_union.mp (vars_mul _ _ hb) with h1 | h2
          · simp [vars_C] at h1
          · rcases Finset.mem_union.mp (vars_mul _ _ h2) with h | h <;> simp [vars_X] at h
      · by_cases hc1 : c1 = 0
        · subst hc1
          refine irrClass_of_anti_two_masks hirr hMA hvars hGA hQ_MA hP {2, 3} {0, 1} fun T hT ↦ ?_
          have hQ2 : Q = monomial (∑ k ∈ ({2, 3} : Finset (Fin 4)), Finsupp.single k 1) c0 +
              monomial (∑ k ∈ ({0, 1} : Finset (Fin 4)), Finsupp.single k 1) c3 := by
            dsimp only [Q]; simp [X, monomial_mul_monomial, C_mul_monomial]
          rw [hQ2, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, coeff_monomial] at hT
          by_cases h1 : (∑ k ∈ ({2, 3} : Finset (Fin 4)), Finsupp.single k 1) = ∑ k ∈ T, Finsupp.single k 1
          · left; exact (finset_eq_of_sum_single_eq h1).symm
          · rw [ite_eq_right h1, zero_add] at hT
            by_cases h2 : (∑ k ∈ ({0, 1} : Finset (Fin 4)), Finsupp.single k 1) = ∑ k ∈ T, Finsupp.single k 1
            · right; exact (finset_eq_of_sum_single_eq h2).symm
            · rw [ite_eq_right h2] at hT; exact absurd rfl hT
        · have h30 := kill_B7_core hi hm hv hg hinv_eq hc3 hc1
          exact False.elim (hc3 (by linear_combination h30))
    · have h01 := kill_B7_core hirr hMA hvars hGA hP hc0 hc2
      have hc1_eq : c1 = -c0 := by linear_combination h01
      have hc1_ne : c1 ≠ 0 := by rw [hc1_eq]; exact neg_ne_zero.mpr hc0
      by_cases hc3 : c3 = 0
      · subst hc3; exfalso
        refine kill_B7_3term hc2 hc1_ne (invPull P) ?_ hm hg
        rw [hP_inv_exp, hc1_eq]; simp only [map_zero, zero_mul, zero_add, map_neg]; ring
      · have h32 := kill_B7_core hi hm hv hg hinv_eq hc3 hc1_ne
        have hc3_eq : c3 = -c2 := by linear_combination h32
        exfalso
        refine not_irred_of_binom2_mul (G := C c0 * (X 3 * X 7) + C c2 * (X 0 * X 4))
          2 5 1 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          hirr hvars ?_
        rw [hP_exp, hc1_eq, hc3_eq]; simp only [map_neg]
        exact show _ = (X 2 * X 5 - X 1 * X 6) * (C c0 * (X 3 * X 7) + C c2 * (X 0 * X 4)) by ring

/-- Core `x₁ = 0` relation for `B6`: `c0 ≠ 0 ∧ c2 ≠ 0 → c0 + c1 = 0`. -/
private theorem kill_B6_core [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} {c0 c1 c2 c3 : K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    (hP : P = eval4Hom (C c0 * X 2 + C c1 * X 1 + C c2 * (X 0 * X 2 * X 3) + C c3 * (X 0 * X 1 * X 3))
      (antiCanHA ![true, false, false, true]) (antiCanHB ![true, false, false, true]))
    (hc0 : c0 ≠ 0) (hc2 : c2 ≠ 0) : c0 + c1 = 0 := by
  let s : Fin 4 → Bool := ![true, false, false, true]
  let Q : MvPolynomial (Fin 4) K := C c0 * X 2 + C c1 * X 1 + C c2 * (X 0 * X 2 * X 3) + C c3 * (X 0 * X 1 * X 3)
  have hQ_MA : ∀ j : Fin 4, Q.degreeOf j ≤ 1 := by
    intro j
    have hEq : Q = ∑ e ∈ ({4, 2, 13, 11} : Finset (Fin 16)),
        C (if e = 4 then c0 else if e = 2 then c1 else if e = 13 then c2 else c3) *
          ∏ k ∈ maskToFinset e, (X k : MvPolynomial (Fin 4) K) := by
      have h4 : maskToFinset (4 : Fin 16) = {2} := by decide
      have h2 : maskToFinset (2 : Fin 16) = {1} := by decide
      have h13 : maskToFinset (13 : Fin 16) = {0, 2, 3} := by decide
      have h11 : maskToFinset (11 : Fin 16) = {0, 1, 3} := by decide
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte, h4, h2, h13, h11,
        Finset.prod_insert, Finset.prod_singleton, Q]
      ring
    rw [hEq]; exact degreeOf_sum_C_prod_X_le_one _ j
  have hQ0 : evalVarZero 0 Q = C c0 * X 2 + C c1 * X 1 := by
    simp [Q, evalVarZero, map_add, map_mul]
  have hQ1 : pderiv 0 Q = C c2 * (X 2 * X 3) + C c3 * (X 1 * X 3) := by
    simp [Q, map_add, Derivation.leibniz, smul_eq_mul, pderiv_X]; ring
  have h1 := anti_Q0_C4_vanish hirr hMA hvars hGA hQ_MA hP 1 1 1 1 1 1 1
    one_ne_zero one_ne_zero one_ne_zero one_ne_zero one_ne_zero one_ne_zero one_ne_zero
    (by simp [hQ0, pairVal, hc0]) (by simp [hQ1, pairVal, hc2])
    (by simp [hQ0, pairVal, hc0]) (by simp [hQ1, pairVal, hc2])
    (by simp [hQ0, pairVal, hc0]) (by simp [hQ1, pairVal, hc2])
  simp only [hQ0, hQ1, pairVal, map_add, map_mul, eval_C, eval_X, Matrix.cons_val,
    Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero, mul_one, one_mul, div_one] at h1
  field_simp [hc0, hc2] at h1
  exact (mul_eq_zero.mp (by linear_combination -h1)).resolve_left hc2

/-- **Killer `B6`**: `s = (T,F,F,T)`, masks `{4, 2, 13, 11}` ⇒ `IrrClass P`! -/
private theorem kill_B6 [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} {c0 c1 c2 c3 : K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    (hP : P = eval4Hom (C c0 * X 2 + C c1 * X 1 + C c2 * (X 0 * X 2 * X 3) + C c3 * (X 0 * X 1 * X 3))
      (antiCanHA ![true, false, false, true]) (antiCanHB ![true, false, false, true])) :
    IrrClass P := by
  have _ : Infinite K := IsAlgClosed.instInfinite
  let s : Fin 4 → Bool := ![true, false, false, true]
  let Q : MvPolynomial (Fin 4) K := C c0 * X 2 + C c1 * X 1 + C c2 * (X 0 * X 2 * X 3) + C c3 * (X 0 * X 1 * X 3)
  have hQ_MA : ∀ j : Fin 4, Q.degreeOf j ≤ 1 := by
    intro j
    have hEq : Q = ∑ e ∈ ({4, 2, 13, 11} : Finset (Fin 16)),
        C (if e = 4 then c0 else if e = 2 then c1 else if e = 13 then c2 else c3) *
          ∏ k ∈ maskToFinset e, (X k : MvPolynomial (Fin 4) K) := by
      have h4 : maskToFinset (4 : Fin 16) = {2} := by decide
      have h2 : maskToFinset (2 : Fin 16) = {1} := by decide
      have h13 : maskToFinset (13 : Fin 16) = {0, 2, 3} := by decide
      have h11 : maskToFinset (11 : Fin 16) = {0, 1, 3} := by decide
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte, h4, h2, h13, h11,
        Finset.prod_insert, Finset.prod_singleton, Q]
      ring
    rw [hEq]; exact degreeOf_sum_C_prod_X_le_one _ j
  have hP_exp : P = C c0 * (X 2 * X 6) + C c1 * (X 1 * X 5) +
      C c2 * (X 0 * X 7 * X 2 * X 6 * X 3 * X 4) + C c3 * (X 0 * X 7 * X 1 * X 5 * X 3 * X 4) := by
    have h2 : (X 2 : MvPolynomial (Fin 4) K) = ∏ k ∈ ({2} : Finset (Fin 4)), X k := by simp
    have h1 : (X 1 : MvPolynomial (Fin 4) K) = ∏ k ∈ ({1} : Finset (Fin 4)), X k := by simp
    have h023 : (X 0 * X 2 * X 3 : MvPolynomial (Fin 4) K) = ∏ k ∈ ({0, 2, 3} : Finset (Fin 4)), X k := by simp [mul_assoc]
    have h013 : (X 0 * X 1 * X 3 : MvPolynomial (Fin 4) K) = ∏ k ∈ ({0, 1, 3} : Finset (Fin 4)), X k := by simp [mul_assoc]
    have hc2 : ({2} : Finset (Fin 4))ᶜ = {0, 1, 3} := by decide
    have hc1 : ({1} : Finset (Fin 4))ᶜ = {0, 2, 3} := by decide
    have hc023 : ({0, 2, 3} : Finset (Fin 4))ᶜ = {1} := by decide
    have hc013 : ({0, 1, 3} : Finset (Fin 4))ᶜ = {2} := by decide
    rw [hP, eval4Hom_add, eval4Hom_add, eval4Hom_add, ← eval4Hom_C_mul, ← eval4Hom_C_mul,
      ← eval4Hom_C_mul, ← eval4Hom_C_mul, h023, h013, h2, h1, eval4Hom_prod_X, eval4Hom_prod_X,
      eval4Hom_prod_X, eval4Hom_prod_X, hc2, hc1, hc023, hc013]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.prod_singleton, antiCanHA, antiCanHB, antiPair,
      Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]
    ring
  have hinv_eq : invPull P = eval4Hom (C c3 * X 2 + C c2 * X 1 + C c1 * (X 0 * X 2 * X 3) + C c0 * (X 0 * X 1 * X 3))
      (antiCanHA s) (antiCanHB s) := by
    have hQ_eq : Q = ∑ e ∈ ({4, 2, 13, 11} : Finset (Fin 16)),
        C (if e = 4 then c0 else if e = 2 then c1 else if e = 13 then c2 else c3) *
          ∏ k ∈ maskToFinset e, (X k : MvPolynomial (Fin 4) K) := by
      have h4 : maskToFinset (4 : Fin 16) = {2} := by decide
      have h2 : maskToFinset (2 : Fin 16) = {1} := by decide
      have h13 : maskToFinset (13 : Fin 16) = {0, 2, 3} := by decide
      have h11 : maskToFinset (11 : Fin 16) = {0, 1, 3} := by decide
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte, h4, h2, h13, h11,
        Finset.prod_insert, Finset.prod_singleton, Q]
      ring
    rw [hP, show (C c0 * X 2 + C c1 * X 1 + C c2 * (X 0 * X 2 * X 3) + C c3 * (X 0 * X 1 * X 3)) = Q from rfl,
      hQ_eq, invPull_sum_masks]
    congr 1
    have h4 : (maskToFinset (4 : Fin 16))ᶜ = {0, 1, 3} := by decide
    have h2 : (maskToFinset (2 : Fin 16))ᶜ = {0, 2, 3} := by decide
    have h13 : (maskToFinset (13 : Fin 16))ᶜ = {1} := by decide
    have h11 : (maskToFinset (11 : Fin 16))ᶜ = {2} := by decide
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte, h4, h2, h13, h11,
      Finset.prod_insert, Finset.prod_singleton]
    ring
  have hP_inv_exp : invPull P = C c3 * (X 2 * X 6) + C c2 * (X 1 * X 5) +
      C c1 * (X 0 * X 7 * X 2 * X 6 * X 3 * X 4) + C c0 * (X 0 * X 7 * X 1 * X 5 * X 3 * X 4) := by
    have h2 : (X 2 : MvPolynomial (Fin 4) K) = ∏ k ∈ ({2} : Finset (Fin 4)), X k := by simp
    have h1 : (X 1 : MvPolynomial (Fin 4) K) = ∏ k ∈ ({1} : Finset (Fin 4)), X k := by simp
    have h023 : (X 0 * X 2 * X 3 : MvPolynomial (Fin 4) K) = ∏ k ∈ ({0, 2, 3} : Finset (Fin 4)), X k := by simp [mul_assoc]
    have h013 : (X 0 * X 1 * X 3 : MvPolynomial (Fin 4) K) = ∏ k ∈ ({0, 1, 3} : Finset (Fin 4)), X k := by simp [mul_assoc]
    have hc2 : ({2} : Finset (Fin 4))ᶜ = {0, 1, 3} := by decide
    have hc1 : ({1} : Finset (Fin 4))ᶜ = {0, 2, 3} := by decide
    have hc023 : ({0, 2, 3} : Finset (Fin 4))ᶜ = {1} := by decide
    have hc013 : ({0, 1, 3} : Finset (Fin 4))ᶜ = {2} := by decide
    rw [hinv_eq, eval4Hom_add, eval4Hom_add, eval4Hom_add, ← eval4Hom_C_mul, ← eval4Hom_C_mul,
      ← eval4Hom_C_mul, ← eval4Hom_C_mul, h023, h013, h2, h1, eval4Hom_prod_X, eval4Hom_prod_X,
      eval4Hom_prod_X, eval4Hom_prod_X, hc2, hc1, hc023, hc013]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.prod_singleton, antiCanHA, antiCanHB, antiPair, s,
      Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]
    ring
  obtain ⟨hi, hm, hv, hg, -⟩ := invPull_hyp hirr hMA hvars hGA
  by_cases hc0 : c0 = 0
  · subst hc0
    by_cases hc1 : c1 = 0
    · subst hc1; exfalso; apply not_irred_of_X_mul 0 hirr hvars
      rw [hP_exp]; simp only [map_zero, zero_mul, zero_add]
      exact show _ = X 0 * (C c2 * (X 7 * X 2 * X 6 * X 3 * X 4) + C c3 * (X 7 * X 1 * X 5 * X 3 * X 4)) by ring
    · by_cases hc3 : c3 = 0
      · subst hc3
        refine irrClass_of_anti_two_masks hirr hMA hvars hGA hQ_MA hP {1} {0, 2, 3} fun T hT ↦ ?_
        have hQ2 : Q = monomial (∑ k ∈ ({1} : Finset (Fin 4)), Finsupp.single k 1) c1 +
            monomial (∑ k ∈ ({0, 2, 3} : Finset (Fin 4)), Finsupp.single k 1) c2 := by
          dsimp only [Q]; simp [X, monomial_mul_monomial, C_mul_monomial, add_assoc]
        rw [hQ2, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, coeff_monomial] at hT
        by_cases h1 : (∑ k ∈ ({1} : Finset (Fin 4)), Finsupp.single k 1) = ∑ k ∈ T, Finsupp.single k 1
        · left; exact (finset_eq_of_sum_single_eq h1).symm
        · rw [ite_eq_right h1, zero_add] at hT
          by_cases h2 : (∑ k ∈ ({0, 2, 3} : Finset (Fin 4)), Finsupp.single k 1) = ∑ k ∈ T, Finsupp.single k 1
          · right; exact (finset_eq_of_sum_single_eq h2).symm
          · rw [ite_eq_right h2] at hT; exact absurd rfl hT
      · have h32 := kill_B6_core hi hm hv hg hinv_eq hc3 hc1
        have hc2_eq : c2 = -c3 := by linear_combination h32
        exfalso
        refine kill_B6_3term (neg_ne_zero.mpr hc3) hc1 P ?_ hMA hGA
        rw [hP_exp, hc2_eq]; simp only [map_zero, zero_mul, zero_add, map_neg]; ring
  · by_cases hc2 : c2 = 0
    · subst hc2
      by_cases hc3 : c3 = 0
      · subst hc3; exfalso; refine false_of_Q_missing_var hvars hP 0 ?_
        simp only [map_zero, zero_mul, add_zero]
        intro hmem
        rcases Finset.mem_union.mp (vars_add_subset _ _ hmem) with ha | hb
        · rcases Finset.mem_union.mp (vars_mul _ _ ha) with h | h <;> simp [vars_C, vars_X] at h
        · rcases Finset.mem_union.mp (vars_mul _ _ hb) with h | h <;> simp [vars_C, vars_X] at h
      · by_cases hc1 : c1 = 0
        · subst hc1
          refine irrClass_of_anti_two_masks hirr hMA hvars hGA hQ_MA hP {2} {0, 1, 3} fun T hT ↦ ?_
          have hQ2 : Q = monomial (∑ k ∈ ({2} : Finset (Fin 4)), Finsupp.single k 1) c0 +
              monomial (∑ k ∈ ({0, 1, 3} : Finset (Fin 4)), Finsupp.single k 1) c3 := by
            dsimp only [Q]; simp [X, monomial_mul_monomial, C_mul_monomial, add_assoc]
          rw [hQ2, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, coeff_monomial] at hT
          by_cases h1 : (∑ k ∈ ({2} : Finset (Fin 4)), Finsupp.single k 1) = ∑ k ∈ T, Finsupp.single k 1
          · left; exact (finset_eq_of_sum_single_eq h1).symm
          · rw [ite_eq_right h1, zero_add] at hT
            by_cases h2 : (∑ k ∈ ({0, 1, 3} : Finset (Fin 4)), Finsupp.single k 1) = ∑ k ∈ T, Finsupp.single k 1
            · right; exact (finset_eq_of_sum_single_eq h2).symm
            · rw [ite_eq_right h2] at hT; exact absurd rfl hT
        · have h30 := kill_B6_core hi hm hv hg hinv_eq hc3 hc1
          exact False.elim (hc3 (by linear_combination h30))
    · have h01 := kill_B6_core hirr hMA hvars hGA hP hc0 hc2
      have hc1_eq : c1 = -c0 := by linear_combination h01
      have hc1_ne : c1 ≠ 0 := by rw [hc1_eq]; exact neg_ne_zero.mpr hc0
      by_cases hc3 : c3 = 0
      · subst hc3; exfalso
        refine kill_B6_3term hc1_ne hc2 (invPull P) ?_ hm hg
        rw [hP_inv_exp, hc1_eq]; simp only [map_zero, zero_mul, zero_add, map_neg]; ring
      · have h32 := kill_B6_core hi hm hv hg hinv_eq hc3 hc1_ne
        have hc3_eq : c3 = -c2 := by linear_combination h32
        exfalso
        refine not_irred_of_binom2_mul (G := C c0 + C c2 * (X 0 * X 7 * X 3 * X 4))
          2 6 1 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          hirr hvars ?_
        rw [hP_exp, hc1_eq, hc3_eq]; simp only [map_neg]
        exact show _ = (X 2 * X 6 - X 1 * X 5) * (C c0 + C c2 * (X 0 * X 7 * X 3 * X 4)) by ring

/-- Core kill for `B5` when `c0 ≠ 0 ∧ c2 ≠ 0`. -/
private theorem kill_B5_core [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} {c0 c1 c2 c3 : K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    (hP : P = eval4Hom (C c0 * X 3 + C c1 * X 1 + C c2 * (X 0 * X 2 * X 3) + C c3 * (X 0 * X 1 * X 2))
      (antiCanHA ![true, false, true, false]) (antiCanHB ![true, false, true, false]))
    (hc0 : c0 ≠ 0) (hc2 : c2 ≠ 0) : False := by
  let s : Fin 4 → Bool := ![true, false, true, false]
  let Q : MvPolynomial (Fin 4) K := C c0 * X 3 + C c1 * X 1 + C c2 * (X 0 * X 2 * X 3) + C c3 * (X 0 * X 1 * X 2)
  have hQ_MA : ∀ j : Fin 4, Q.degreeOf j ≤ 1 := by
    intro j
    have hEq : Q = ∑ e ∈ ({8, 2, 13, 7} : Finset (Fin 16)),
        C (if e = 8 then c0 else if e = 2 then c1 else if e = 13 then c2 else c3) *
          ∏ k ∈ maskToFinset e, (X k : MvPolynomial (Fin 4) K) := by
      have h8 : maskToFinset (8 : Fin 16) = {3} := by decide
      have h2 : maskToFinset (2 : Fin 16) = {1} := by decide
      have h13 : maskToFinset (13 : Fin 16) = {0, 2, 3} := by decide
      have h7 : maskToFinset (7 : Fin 16) = {0, 1, 2} := by decide
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte, h8, h2, h13, h7,
        Finset.prod_insert, Finset.prod_singleton, Q]
      ring
    rw [hEq]; exact degreeOf_sum_C_prod_X_le_one _ j
  have hQ0 : evalVarZero 0 Q = C c0 * X 3 + C c1 * X 1 := by
    simp [Q, evalVarZero, map_add, map_mul]
  have hQ1 : pderiv 0 Q = C c2 * (X 2 * X 3) + C c3 * (X 1 * X 2) := by
    simp [Q, map_add, Derivation.leibniz, smul_eq_mul, pderiv_X]; ring
  have h1 := anti_Q0_C4_vanish hirr hMA hvars hGA hQ_MA hP 1 1 1 1 1 1 1
    one_ne_zero one_ne_zero one_ne_zero one_ne_zero one_ne_zero one_ne_zero one_ne_zero
    (by simp [hQ0, pairVal, hc0]) (by simp [hQ1, pairVal, hc2])
    (by simp [hQ0, pairVal, hc0]) (by simp [hQ1, pairVal, hc2])
    (by simp [hQ0, pairVal, hc0]) (by simp [hQ1, pairVal, hc2])
  have h2 := anti_Q0_C4_vanish hirr hMA hvars hGA hQ_MA hP 1 2 1 1 1 1 1
    one_ne_zero (by norm_num) one_ne_zero one_ne_zero one_ne_zero one_ne_zero one_ne_zero
    (by simp [hQ0, pairVal, hc0]) (by simp [hQ1, pairVal, hc2])
    (by simp [hQ0, pairVal, hc0]) (by simp [hQ1, pairVal, hc2])
    (by simp [hQ0, pairVal, hc0]) (by simp [hQ1, pairVal, hc2])
  simp only [hQ0, hQ1, pairVal, map_add, map_mul, eval_C, eval_X, Matrix.cons_val,
    Bool.false_eq_true, ↓reduceIte, zero_mul, mul_zero, add_zero, mul_one, one_mul, div_one] at h1 h2
  have h2K : (2 : K) ≠ 0 := by norm_num
  field_simp [hc0, hc2, h2K] at h1 h2
  exact mul_ne_zero hc0 hc2 (by linear_combination h1 - h2)

/-- **Killer `B5`**: `s = (T,F,T,F)`, masks `{8, 2, 13, 7}` ⇒ `IrrClass P`! -/
private theorem kill_B5 [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} {c0 c1 c2 c3 : K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    (hP : P = eval4Hom (C c0 * X 3 + C c1 * X 1 + C c2 * (X 0 * X 2 * X 3) + C c3 * (X 0 * X 1 * X 2))
      (antiCanHA ![true, false, true, false]) (antiCanHB ![true, false, true, false])) :
    IrrClass P := by
  have _ : Infinite K := IsAlgClosed.instInfinite
  let s : Fin 4 → Bool := ![true, false, true, false]
  let Q : MvPolynomial (Fin 4) K := C c0 * X 3 + C c1 * X 1 + C c2 * (X 0 * X 2 * X 3) + C c3 * (X 0 * X 1 * X 2)
  have hQ_MA : ∀ j : Fin 4, Q.degreeOf j ≤ 1 := by
    intro j
    have hEq : Q = ∑ e ∈ ({8, 2, 13, 7} : Finset (Fin 16)),
        C (if e = 8 then c0 else if e = 2 then c1 else if e = 13 then c2 else c3) *
          ∏ k ∈ maskToFinset e, (X k : MvPolynomial (Fin 4) K) := by
      have h8 : maskToFinset (8 : Fin 16) = {3} := by decide
      have h2 : maskToFinset (2 : Fin 16) = {1} := by decide
      have h13 : maskToFinset (13 : Fin 16) = {0, 2, 3} := by decide
      have h7 : maskToFinset (7 : Fin 16) = {0, 1, 2} := by decide
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte, h8, h2, h13, h7,
        Finset.prod_insert, Finset.prod_singleton, Q]
      ring
    rw [hEq]; exact degreeOf_sum_C_prod_X_le_one _ j
  have hinv_eq : invPull P = eval4Hom (C c3 * X 3 + C c2 * X 1 + C c1 * (X 0 * X 2 * X 3) + C c0 * (X 0 * X 1 * X 2))
      (antiCanHA s) (antiCanHB s) := by
    have hQ_eq : Q = ∑ e ∈ ({8, 2, 13, 7} : Finset (Fin 16)),
        C (if e = 8 then c0 else if e = 2 then c1 else if e = 13 then c2 else c3) *
          ∏ k ∈ maskToFinset e, (X k : MvPolynomial (Fin 4) K) := by
      have h8 : maskToFinset (8 : Fin 16) = {3} := by decide
      have h2 : maskToFinset (2 : Fin 16) = {1} := by decide
      have h13 : maskToFinset (13 : Fin 16) = {0, 2, 3} := by decide
      have h7 : maskToFinset (7 : Fin 16) = {0, 1, 2} := by decide
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte, h8, h2, h13, h7,
        Finset.prod_insert, Finset.prod_singleton, Q]
      ring
    rw [hP, show (C c0 * X 3 + C c1 * X 1 + C c2 * (X 0 * X 2 * X 3) + C c3 * (X 0 * X 1 * X 2)) = Q from rfl,
      hQ_eq, invPull_sum_masks]
    congr 1
    have h8 : (maskToFinset (8 : Fin 16))ᶜ = {0, 1, 2} := by decide
    have h2 : (maskToFinset (2 : Fin 16))ᶜ = {0, 2, 3} := by decide
    have h13 : (maskToFinset (13 : Fin 16))ᶜ = {1} := by decide
    have h7 : (maskToFinset (7 : Fin 16))ᶜ = {3} := by decide
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte, h8, h2, h13, h7,
      Finset.prod_insert, Finset.prod_singleton]
    ring
  by_cases h02 : c0 ≠ 0 ∧ c2 ≠ 0
  · exact False.elim (kill_B5_core hirr hMA hvars hGA hP h02.1 h02.2)
  · by_cases h31 : c3 ≠ 0 ∧ c1 ≠ 0
    · obtain ⟨hi, hm, hv, hg, -⟩ := invPull_hyp hirr hMA hvars hGA
      exact False.elim (kill_B5_core hi hm hv hg hinv_eq h31.1 h31.2)
    · rw [not_and_or] at h02 h31; push Not at h02 h31
      rcases h02 with rfl | rfl
      · rcases h31 with rfl | rfl
        · refine irrClass_of_anti_two_masks hirr hMA hvars hGA hQ_MA hP {1} {0, 2, 3} fun T hT ↦ ?_
          have hQ2 : Q = monomial (∑ k ∈ ({1} : Finset (Fin 4)), Finsupp.single k 1) c1 +
              monomial (∑ k ∈ ({0, 2, 3} : Finset (Fin 4)), Finsupp.single k 1) c2 := by
            dsimp only [Q]; simp [X, monomial_mul_monomial, C_mul_monomial, add_assoc]
          rw [hQ2, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, coeff_monomial] at hT
          by_cases h1 : (∑ k ∈ ({1} : Finset (Fin 4)), Finsupp.single k 1) = ∑ k ∈ T, Finsupp.single k 1
          · left; exact (finset_eq_of_sum_single_eq h1).symm
          · rw [ite_eq_right h1, zero_add] at hT
            by_cases h2 : (∑ k ∈ ({0, 2, 3} : Finset (Fin 4)), Finsupp.single k 1) = ∑ k ∈ T, Finsupp.single k 1
            · right; exact (finset_eq_of_sum_single_eq h2).symm
            · rw [ite_eq_right h2] at hT; exact absurd rfl hT
        · exfalso; apply not_irred_of_X_mul 0 hirr hvars
          have h023 : (X 0 * X 2 * X 3 : MvPolynomial (Fin 4) K) = ∏ k ∈ ({0, 2, 3} : Finset (Fin 4)), X k := by simp [mul_assoc]
          have h012 : (X 0 * X 1 * X 2 : MvPolynomial (Fin 4) K) = ∏ k ∈ ({0, 1, 2} : Finset (Fin 4)), X k := by simp [mul_assoc]
          have hc023 : ({0, 2, 3} : Finset (Fin 4))ᶜ = {1} := by decide
          have hc012 : ({0, 1, 2} : Finset (Fin 4))ᶜ = {3} := by decide
          rw [hP]; simp only [map_zero, zero_mul, zero_add]
          rw [eval4Hom_add, ← eval4Hom_C_mul, ← eval4Hom_C_mul, h023, h012, eval4Hom_prod_X, eval4Hom_prod_X, hc023, hc012]
          simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
            or_self, not_false_eq_true, Finset.prod_singleton, antiCanHA, antiCanHB, antiPair,
            Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]
          exact show _ = X 0 * (C c2 * (X 7 * X 2 * X 5 * X 3 * X 6) + C c3 * (X 7 * X 1 * X 2 * X 5 * X 4)) by ring
      · rcases h31 with rfl | rfl
        · exfalso; refine false_of_Q_missing_var hvars hP 0 ?_
          simp only [map_zero, zero_mul, add_zero]
          intro hmem
          rcases Finset.mem_union.mp (vars_add_subset _ _ hmem) with ha | hb
          · rcases Finset.mem_union.mp (vars_mul _ _ ha) with h | h <;> simp [vars_C, vars_X] at h
          · rcases Finset.mem_union.mp (vars_mul _ _ hb) with h | h <;> simp [vars_C, vars_X] at h
        · refine irrClass_of_anti_two_masks hirr hMA hvars hGA hQ_MA hP {3} {0, 1, 2} fun T hT ↦ ?_
          have hQ2 : Q = monomial (∑ k ∈ ({3} : Finset (Fin 4)), Finsupp.single k 1) c0 +
              monomial (∑ k ∈ ({0, 1, 2} : Finset (Fin 4)), Finsupp.single k 1) c3 := by
            dsimp only [Q]; simp [X, monomial_mul_monomial, C_mul_monomial, add_assoc]
          rw [hQ2, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, coeff_monomial] at hT
          by_cases h1 : (∑ k ∈ ({3} : Finset (Fin 4)), Finsupp.single k 1) = ∑ k ∈ T, Finsupp.single k 1
          · left; exact (finset_eq_of_sum_single_eq h1).symm
          · rw [ite_eq_right h1, zero_add] at hT
            by_cases h2 : (∑ k ∈ ({0, 1, 2} : Finset (Fin 4)), Finsupp.single k 1) = ∑ k ∈ T, Finsupp.single k 1
            · right; exact (finset_eq_of_sum_single_eq h2).symm
            · rw [ite_eq_right h2] at hT; exact absurd rfl hT

/-- Core `x₁ = 0` identity for `B2`: if `c0 ≠ 0` and `c3 ≠ 0 ∨ c4 ≠ 0`, then
`c4 * (c0 + c1) = 0 ∧ c0 * c3 + c2 * c4 = 0 ∧ c3 * (c1 + c2) = 0`. -/
private theorem kill_B2_core [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} {c0 c1 c2 c3 c4 c5 : K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    (hP : P = eval4Hom
      (C c0 * (X 2 * X 3) + C c1 * (X 1 * X 3) + C c2 * (X 1 * X 2) +
       C c3 * (X 0 * X 3) + C c4 * (X 0 * X 2) + C c5 * (X 0 * X 1))
      (antiCanHA ![true, true, true, true]) (antiCanHB ![true, true, true, true]))
    (hc0 : c0 ≠ 0) (hc34 : c3 ≠ 0 ∨ c4 ≠ 0) :
    c4 * (c0 + c1) = 0 ∧ c0 * c3 + c2 * c4 = 0 ∧ c3 * (c1 + c2) = 0 := by
  have _ : Infinite K := IsAlgClosed.instInfinite
  let s : Fin 4 → Bool := ![true, true, true, true]
  let Q : MvPolynomial (Fin 4) K :=
    C c0 * (X 2 * X 3) + C c1 * (X 1 * X 3) + C c2 * (X 1 * X 2) +
    C c3 * (X 0 * X 3) + C c4 * (X 0 * X 2) + C c5 * (X 0 * X 1)
  have hQ_MA : ∀ j : Fin 4, Q.degreeOf j ≤ 1 := by
    intro j
    have hEq : Q = ∑ e ∈ ({12, 10, 6, 9, 5, 3} : Finset (Fin 16)),
        C (if e = 12 then c0 else if e = 10 then c1 else if e = 6 then c2
           else if e = 9 then c3 else if e = 5 then c4 else c5) *
          ∏ k ∈ maskToFinset e, (X k : MvPolynomial (Fin 4) K) := by
      have h12 : maskToFinset (12 : Fin 16) = {2, 3} := by decide
      have h10 : maskToFinset (10 : Fin 16) = {1, 3} := by decide
      have h6 : maskToFinset (6 : Fin 16) = {1, 2} := by decide
      have h9 : maskToFinset (9 : Fin 16) = {0, 3} := by decide
      have h5 : maskToFinset (5 : Fin 16) = {0, 2} := by decide
      have h3 : maskToFinset (3 : Fin 16) = {0, 1} := by decide
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte, h12, h10, h6, h9, h5, h3,
        Finset.prod_insert, Finset.prod_singleton, Q]
      ring
    rw [hEq]; exact degreeOf_sum_C_prod_X_le_one _ j
  have hQ0 : evalVarZero 0 Q = C c0 * (X 2 * X 3) + C c1 * (X 1 * X 3) + C c2 * (X 1 * X 2) := by
    simp [Q, evalVarZero, map_add, map_mul]
  have hQ1 : pderiv 0 Q = C c3 * X 3 + C c4 * X 2 + C c5 * X 1 := by
    simp [Q, map_add, Derivation.leibniz, smul_eq_mul, pderiv_X]
  let Fbad : MvPolynomial (Fin 3) K :=
    X 0 * X 1 * X 2 * (C c4 * X 0 + C c3 * X 1) * (C c4 * X 0 + C c3 * X 2) * (C c4 * X 1 + C c3 * X 2)
  have hlin_ne : ∀ i j : Fin 3, i ≠ j → (C c4 * X i + C c3 * X j : MvPolynomial (Fin 3) K) ≠ 0 := fun i j hij h0 ↦ by
    have hci := congrArg (fun F : MvPolynomial (Fin 3) K ↦ F.coeff (Finsupp.single i 1)) h0
    have hcj := congrArg (fun F : MvPolynomial (Fin 3) K ↦ F.coeff (Finsupp.single j 1)) h0
    simp [coeff_C_mul, MvPolynomial.coeff_X, Finsupp.single_left_inj one_ne_zero, hij, hij.symm] at hci hcj
    exact hc34.elim (fun h ↦ h hcj) (fun h ↦ h hci)
  have hFbad_ne : Fbad ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) (X_ne_zero 2))
      (hlin_ne 0 1 (by decide))) (hlin_ne 0 2 (by decide))) (hlin_ne 1 2 (by decide))
  let Fres : MvPolynomial (Fin 3) K :=
    C (c4 * (c0 + c1)) * (X 0 * X 1) + C (c0 * c3 + c2 * c4) * (X 0 * X 2) + C (c3 * (c1 + c2)) * (X 1 * X 2)
  have hFres_zero : Fres = 0 := by
    by_contra hne
    obtain ⟨p, hp⟩ := exists_eval_ne_zero_iff.mpr (mul_ne_zero hFbad_ne hne)
    simp only [map_mul, Fbad, map_add, eval_C, eval_X] at hp
    have h1 := left_ne_zero_of_mul hp
    have hres_ne : MvPolynomial.eval p Fres ≠ 0 := right_ne_zero_of_mul hp
    have hu : p 0 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h1))))
    have hv : p 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h1))))
    have hw : p 2 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h1)))
    have h01 : c4 * p 0 + c3 * p 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h1))
    have h02 : c4 * p 0 + c3 * p 2 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h1)
    have h12 : c4 * p 1 + c3 * p 2 ≠ 0 := right_ne_zero_of_mul h1
    have hvan := anti_Q0_C4_vanish hirr hMA hvars hGA hQ_MA hP 1 (p 0) (p 1) (p 2) 1 1 1
      one_ne_zero hu hv hw one_ne_zero one_ne_zero one_ne_zero
      (by simp [hQ0, pairVal, hc0, hu, hv])
      (by simp [hQ1, pairVal]; convert h01 using 1; ring)
      (by simp [hQ0, pairVal, hc0, hu, hw])
      (by simp [hQ1, pairVal]; convert h02 using 1; ring)
      (by simp [hQ0, pairVal, hc0, hv, hw])
      (by simp [hQ1, pairVal]; convert h12 using 1; ring)
    simp only [hQ0, hQ1, pairVal, map_add, map_mul, eval_C, eval_X, Matrix.cons_val, ↓reduceIte,
      zero_mul, mul_zero, add_zero, mul_one, one_mul, div_one] at hvan
    have hd01 : c3 * p 1 + c4 * p 0 ≠ 0 := by convert h01 using 1; ring
    have hd02 : c3 * p 2 + c4 * p 0 ≠ 0 := by convert h02 using 1; ring
    have hd12 : c3 * p 2 + c4 * p 1 ≠ 0 := by convert h12 using 1; ring
    have hd01' : p 1 * c3 + p 0 * c4 ≠ 0 := by convert h01 using 1; ring
    have hd02' : p 2 * c3 + p 0 * c4 ≠ 0 := by convert h02 using 1; ring
    have hd12' : p 2 * c3 + p 1 * c4 ≠ 0 := by convert h12 using 1; ring
    have hd01'' : c3 * p 1 + p 0 * c4 ≠ 0 := by convert h01 using 1; ring
    have hd12'' : p 2 * c3 + c4 * p 1 ≠ 0 := by convert h12 using 1; ring
    field_simp [h01, h02, h12, hd01, hd02, hd12, hd01', hd02', hd12', hd01'', hd12''] at hvan
    have hfac : c0 ^ 2 * p 0 * p 1 * p 2 * MvPolynomial.eval p Fres = 0 := by
      simp only [Fres, map_add, map_mul, eval_C, eval_X]
      linear_combination hvan
    exact hres_ne ((mul_eq_zero.mp hfac).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hc0) hu) hv) hw))
  have hFres_m : Fres =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (c4 * (c0 + c1)) +
      monomial (Finsupp.single 0 1 + Finsupp.single 2 1) (c0 * c3 + c2 * c4) +
      monomial (Finsupp.single 1 1 + Finsupp.single 2 1) (c3 * (c1 + c2)) := by
    simp only [Fres, X, monomial_mul_monomial, C_mul_monomial, mul_one]
  have e01 : (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1) ≠ Finsupp.single 0 1 + Finsupp.single 2 1 := by
    intro h; have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h; simp at this
  have e02 : (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1) ≠ Finsupp.single 1 1 + Finsupp.single 2 1 := by
    intro h; have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h; simp at this
  have e12 : (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 2 1) ≠ Finsupp.single 1 1 + Finsupp.single 2 1 := by
    intro h; have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h; simp at this
  refine ⟨?_, ?_, ?_⟩
  · have h := congrArg (fun F : MvPolynomial (Fin 3) K ↦ F.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) hFres_zero
    rw [hFres_m] at h
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, AddMonoidAlgebra.coeff_zero, e01.symm, e02.symm, ↓reduceIte, add_zero] at h
    exact h
  · have h := congrArg (fun F : MvPolynomial (Fin 3) K ↦ F.coeff (Finsupp.single 0 1 + Finsupp.single 2 1)) hFres_zero
    rw [hFres_m] at h
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, AddMonoidAlgebra.coeff_zero, e01, e12.symm, ↓reduceIte, add_zero, zero_add] at h
    exact h
  · have h := congrArg (fun F : MvPolynomial (Fin 3) K ↦ F.coeff (Finsupp.single 1 1 + Finsupp.single 2 1)) hFres_zero
    rw [hFres_m] at h
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, AddMonoidAlgebra.coeff_zero, e02, e12, ↓reduceIte, add_zero, zero_add] at h
    exact h

/-- **Killer `B2`** (case `c0 ≠ 0`): `s = (T,T,T,T)`, masks `{12, 10, 6, 9, 5, 3}` ⇒ `IrrClass P`! -/
private theorem kill_B2_c0_ne [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} {c0 c1 c2 c3 c4 c5 : K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    (hP : P = eval4Hom
      (C c0 * (X 2 * X 3) + C c1 * (X 1 * X 3) + C c2 * (X 1 * X 2) +
       C c3 * (X 0 * X 3) + C c4 * (X 0 * X 2) + C c5 * (X 0 * X 1))
      (antiCanHA ![true, true, true, true]) (antiCanHB ![true, true, true, true]))
    (hc0 : c0 ≠ 0) : IrrClass P := by
  have _ : Infinite K := IsAlgClosed.instInfinite
  let s : Fin 4 → Bool := ![true, true, true, true]
  let Q : MvPolynomial (Fin 4) K :=
    C c0 * (X 2 * X 3) + C c1 * (X 1 * X 3) + C c2 * (X 1 * X 2) +
    C c3 * (X 0 * X 3) + C c4 * (X 0 * X 2) + C c5 * (X 0 * X 1)
  have hQ_MA : ∀ j : Fin 4, Q.degreeOf j ≤ 1 := by
    intro j
    have hEq : Q = ∑ e ∈ ({12, 10, 6, 9, 5, 3} : Finset (Fin 16)),
        C (if e = 12 then c0 else if e = 10 then c1 else if e = 6 then c2
           else if e = 9 then c3 else if e = 5 then c4 else c5) *
          ∏ k ∈ maskToFinset e, (X k : MvPolynomial (Fin 4) K) := by
      have h12 : maskToFinset (12 : Fin 16) = {2, 3} := by decide
      have h10 : maskToFinset (10 : Fin 16) = {1, 3} := by decide
      have h6 : maskToFinset (6 : Fin 16) = {1, 2} := by decide
      have h9 : maskToFinset (9 : Fin 16) = {0, 3} := by decide
      have h5 : maskToFinset (5 : Fin 16) = {0, 2} := by decide
      have h3 : maskToFinset (3 : Fin 16) = {0, 1} := by decide
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte, h12, h10, h6, h9, h5, h3,
        Finset.prod_insert, Finset.prod_singleton, Q]
      ring
    rw [hEq]; exact degreeOf_sum_C_prod_X_le_one _ j
  have hP_exp : P =
      C c0 * (X 2 * X 5 * (X 3 * X 4)) + C c1 * (X 1 * X 6 * (X 3 * X 4)) + C c2 * (X 1 * X 6 * (X 2 * X 5)) +
      C c3 * (X 0 * X 7 * (X 3 * X 4)) + C c4 * (X 0 * X 7 * (X 2 * X 5)) + C c5 * (X 0 * X 7 * (X 1 * X 6)) := by
    have h23 : (X 2 * X 3 : MvPolynomial (Fin 4) K) = ∏ k ∈ ({2, 3} : Finset (Fin 4)), X k := by simp
    have h13 : (X 1 * X 3 : MvPolynomial (Fin 4) K) = ∏ k ∈ ({1, 3} : Finset (Fin 4)), X k := by simp
    have h12 : (X 1 * X 2 : MvPolynomial (Fin 4) K) = ∏ k ∈ ({1, 2} : Finset (Fin 4)), X k := by simp
    have h03 : (X 0 * X 3 : MvPolynomial (Fin 4) K) = ∏ k ∈ ({0, 3} : Finset (Fin 4)), X k := by simp
    have h02 : (X 0 * X 2 : MvPolynomial (Fin 4) K) = ∏ k ∈ ({0, 2} : Finset (Fin 4)), X k := by simp
    have h01 : (X 0 * X 1 : MvPolynomial (Fin 4) K) = ∏ k ∈ ({0, 1} : Finset (Fin 4)), X k := by simp
    rw [hP, eval4Hom_add, eval4Hom_add, eval4Hom_add, eval4Hom_add, eval4Hom_add,
      ← eval4Hom_C_mul, ← eval4Hom_C_mul, ← eval4Hom_C_mul, ← eval4Hom_C_mul, ← eval4Hom_C_mul, ← eval4Hom_C_mul,
      h23, h13, h12, h03, h02, h01, eval4Hom_prod_X, eval4Hom_prod_X, eval4Hom_prod_X,
      eval4Hom_prod_X, eval4Hom_prod_X, eval4Hom_prod_X]
    have hB1 : ∀ T : Finset (Fin 4), (∏ k ∈ T, antiCanHB (K := K) s k) = 1 := fun T ↦
      Finset.prod_eq_one fun k _ ↦ by fin_cases k <;> simp [antiCanHB, s]
    simp only [hB1, mul_one, Finset.prod_insert, Finset.mem_singleton, Fin.reduceEq, not_false_eq_true,
      Finset.prod_singleton, antiCanHA, antiPair, s, Matrix.cons_val, ↓reduceIte]
  -- Symmetry copies `invPull`, `gen 2`, `invPull ∘ gen 2`:
  have hinv_eq : invPull P = eval4Hom
      (C c5 * (X 2 * X 3) + C c4 * (X 1 * X 3) + C c3 * (X 1 * X 2) +
       C c2 * (X 0 * X 3) + C c1 * (X 0 * X 2) + C c0 * (X 0 * X 1))
      (antiCanHA s) (antiCanHB s) := by
    have hQ_eq : Q = ∑ e ∈ ({12, 10, 6, 9, 5, 3} : Finset (Fin 16)),
        C (if e = 12 then c0 else if e = 10 then c1 else if e = 6 then c2
           else if e = 9 then c3 else if e = 5 then c4 else c5) *
          ∏ k ∈ maskToFinset e, (X k : MvPolynomial (Fin 4) K) := by
      have h12 : maskToFinset (12 : Fin 16) = {2, 3} := by decide
      have h10 : maskToFinset (10 : Fin 16) = {1, 3} := by decide
      have h6 : maskToFinset (6 : Fin 16) = {1, 2} := by decide
      have h9 : maskToFinset (9 : Fin 16) = {0, 3} := by decide
      have h5 : maskToFinset (5 : Fin 16) = {0, 2} := by decide
      have h3 : maskToFinset (3 : Fin 16) = {0, 1} := by decide
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte, h12, h10, h6, h9, h5, h3,
        Finset.prod_insert, Finset.prod_singleton, Q]
      ring
    rw [hP]; change invPull (eval4Hom Q (antiCanHA s) (antiCanHB s)) = _; rw [hQ_eq, invPull_sum_masks]
    congr 1
    have h12 : (maskToFinset (12 : Fin 16))ᶜ = {0, 1} := by decide
    have h10 : (maskToFinset (10 : Fin 16))ᶜ = {0, 2} := by decide
    have h6 : (maskToFinset (6 : Fin 16))ᶜ = {0, 3} := by decide
    have h9 : (maskToFinset (9 : Fin 16))ᶜ = {1, 2} := by decide
    have h5 : (maskToFinset (5 : Fin 16))ᶜ = {1, 3} := by decide
    have h3 : (maskToFinset (3 : Fin 16))ᶜ = {2, 3} := by decide
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte, h12, h10, h6, h9, h5, h3,
      Finset.prod_insert, Finset.prod_singleton]
    ring
  have hgen2_eq : rename (Symmetry.gen 2) P = eval4Hom
      (C c2 * (X 2 * X 3) + C c1 * (X 1 * X 3) + C c0 * (X 1 * X 2) +
       C c5 * (X 0 * X 3) + C c4 * (X 0 * X 2) + C c3 * (X 0 * X 1))
      (antiCanHA s) (antiCanHB s) := by
    rw [hP, rename_gen2_eval4Hom_antiCanH]
    have hs_eq : s ∘ swap13 = s := by ext k; fin_cases k <;> decide
    rw [hs_eq]; congr 1
    simp only [map_add, map_mul, rename_C, rename_X]
    have h0 : swap13 0 = 0 := by decide
    have h1 : swap13 1 = 3 := by decide
    have h2 : swap13 2 = 2 := by decide
    have h3 : swap13 3 = 1 := by decide
    rw [h0, h1, h2, h3]; ring
  have hinv_gen2_eq : invPull (rename (Symmetry.gen 2) P) = eval4Hom
      (C c3 * (X 2 * X 3) + C c4 * (X 1 * X 3) + C c5 * (X 1 * X 2) +
       C c0 * (X 0 * X 3) + C c1 * (X 0 * X 2) + C c2 * (X 0 * X 1))
      (antiCanHA s) (antiCanHB s) := by
    have hQ2_eq : (C c2 * (X 2 * X 3) + C c1 * (X 1 * X 3) + C c0 * (X 1 * X 2) +
        C c5 * (X 0 * X 3) + C c4 * (X 0 * X 2) + C c3 * (X 0 * X 1) : MvPolynomial (Fin 4) K) =
        ∑ e ∈ ({12, 10, 6, 9, 5, 3} : Finset (Fin 16)),
          C (if e = 12 then c2 else if e = 10 then c1 else if e = 6 then c0
             else if e = 9 then c5 else if e = 5 then c4 else c3) *
            ∏ k ∈ maskToFinset e, (X k : MvPolynomial (Fin 4) K) := by
      have h12 : maskToFinset (12 : Fin 16) = {2, 3} := by decide
      have h10 : maskToFinset (10 : Fin 16) = {1, 3} := by decide
      have h6 : maskToFinset (6 : Fin 16) = {1, 2} := by decide
      have h9 : maskToFinset (9 : Fin 16) = {0, 3} := by decide
      have h5 : maskToFinset (5 : Fin 16) = {0, 2} := by decide
      have h3 : maskToFinset (3 : Fin 16) = {0, 1} := by decide
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte, h12, h10, h6, h9, h5, h3,
        Finset.prod_insert, Finset.prod_singleton]
      ring
    rw [hgen2_eq, hQ2_eq, invPull_sum_masks]; congr 1
    have h12 : (maskToFinset (12 : Fin 16))ᶜ = {0, 1} := by decide
    have h10 : (maskToFinset (10 : Fin 16))ᶜ = {0, 2} := by decide
    have h6 : (maskToFinset (6 : Fin 16))ᶜ = {0, 3} := by decide
    have h9 : (maskToFinset (9 : Fin 16))ᶜ = {1, 2} := by decide
    have h5 : (maskToFinset (5 : Fin 16))ᶜ = {1, 3} := by decide
    have h3 : (maskToFinset (3 : Fin 16))ᶜ = {2, 3} := by decide
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte, h12, h10, h6, h9, h5, h3,
      Finset.prod_insert, Finset.prod_singleton]
    ring
  obtain ⟨hi1, hm1, hv1, hg1, -⟩ := invPull_hyp hirr hMA hvars hGA
  obtain ⟨hi2, hm2, hv2, hg2, -⟩ := gen2_hyp hirr hMA hvars hGA
  obtain ⟨hi3, hm3, hv3, hg3, -⟩ := invPull_hyp hi2 hm2 hv2 hg2
  by_cases hc3 : c3 ≠ 0
  · obtain ⟨h_401, h_0324, h_312⟩ := kill_B2_core hirr hMA hvars hGA hP hc0 (Or.inl hc3)
    have h12 : c1 + c2 = 0 := (mul_eq_zero.mp h_312).resolve_left hc3
    have hc2_ne : c2 ≠ 0 := fun h ↦ by
      rw [h, zero_mul, add_zero] at h_0324; exact mul_ne_zero hc0 hc3 h_0324
    have hc4_ne : c4 ≠ 0 := fun h ↦ by
      rw [h, mul_zero, add_zero] at h_0324; exact mul_ne_zero hc0 hc3 h_0324
    have h01 : c0 + c1 = 0 := (mul_eq_zero.mp h_401).resolve_left hc4_ne
    have hc1_eq : c1 = -c0 := by linear_combination h01
    have hc2_eq : c2 = c0 := by linear_combination h12 - h01
    have hc4_eq : c4 = -c3 := by
      have h : c0 * (c3 + c4) = 0 := by rw [hc2_eq] at h_0324; linear_combination h_0324
      linear_combination (mul_eq_zero.mp h).resolve_left hc0
    obtain ⟨-, -, h_045⟩ := kill_B2_core hi3 hm3 hv3 hg3 hinv_gen2_eq hc3 (Or.inl hc0)
    have h45 : c4 + c5 = 0 := (mul_eq_zero.mp h_045).resolve_left hc0
    have hc5_eq : c5 = c3 := by linear_combination h45 - hc4_eq
    exfalso
    refine kill_B2_6term hc0 hc3 P ?_ hMA hGA
    rw [hP_exp, hc1_eq, hc2_eq, hc4_eq, hc5_eq]; simp only [map_neg]; ring
  · push Not at hc3; subst hc3
    by_cases hc4 : c4 ≠ 0
    · obtain ⟨h_401, h_0324, -⟩ := kill_B2_core hirr hMA hvars hGA hP hc0 (Or.inr hc4)
      have hc1_eq : c1 = -c0 := by linear_combination (mul_eq_zero.mp h_401).resolve_left hc4
      have hc1_ne : c1 ≠ 0 := by rw [hc1_eq]; exact neg_ne_zero.mpr hc0
      have hc2_eq : c2 = 0 := (mul_eq_zero.mp (by simpa using h_0324)).resolve_right hc4
      by_cases hc5 : c5 ≠ 0
      · obtain ⟨h_154, -, -⟩ := kill_B2_core hi1 hm1 hv1 hg1 hinv_eq hc5 (Or.inr hc1_ne)
        have hc5_eq : c5 = -c4 := by linear_combination (mul_eq_zero.mp h_154).resolve_left hc1_ne
        exfalso
        refine not_irred_of_binom2_mul (G := C c0 * (X 3 * X 4) + C c4 * (X 0 * X 7))
          2 5 1 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          hirr hvars ?_
        rw [hP_exp, hc1_eq, hc2_eq, hc5_eq]; simp only [map_zero, zero_mul, add_zero, map_neg]
        exact show _ = (X 2 * X 5 - X 1 * X 6) * (C c0 * (X 3 * X 4) + C c4 * (X 0 * X 7)) by ring
      · push Not at hc5; subst hc5; exfalso
        refine kill_B2_3term hc0 hc4 P ?_ hMA hGA
        rw [hP_exp, hc1_eq, hc2_eq]; simp only [map_zero, zero_mul, add_zero, map_neg]; ring
    · push Not at hc4; subst hc4
      have hc5 : c5 ≠ 0 := by
        intro h5; subst h5; refine false_of_Q_missing_var hvars hP 0 ?_
        simp only [map_zero, zero_mul, add_zero]
        intro hmem
        rcases Finset.mem_union.mp (vars_add_subset _ _ hmem) with ha | hb
        · rcases Finset.mem_union.mp (vars_add_subset _ _ ha) with ha1 | ha2
          · rcases Finset.mem_union.mp (vars_mul _ _ ha1) with h1 | h2
            · simp [vars_C] at h1
            · rcases Finset.mem_union.mp (vars_mul _ _ h2) with h | h <;> simp [vars_X] at h
          · rcases Finset.mem_union.mp (vars_mul _ _ ha2) with h1 | h2
            · simp [vars_C] at h1
            · rcases Finset.mem_union.mp (vars_mul _ _ h2) with h | h <;> simp [vars_X] at h
        · rcases Finset.mem_union.mp (vars_mul _ _ hb) with h1 | h2
          · simp [vars_C] at h1
          · rcases Finset.mem_union.mp (vars_mul _ _ h2) with h | h <;> simp [vars_X] at h
      by_cases hc2 : c2 ≠ 0
      · obtain ⟨-, h25, -⟩ := kill_B2_core hi2 hm2 hv2 hg2 hgen2_eq hc2 (Or.inl hc5)
        exact False.elim (mul_ne_zero hc2 hc5 (by simpa using h25))
      · push Not at hc2; subst hc2
        by_cases hc1 : c1 ≠ 0
        · obtain ⟨h15, -, -⟩ := kill_B2_core hi1 hm1 hv1 hg1 hinv_eq hc5 (Or.inr hc1)
          exact False.elim (mul_ne_zero hc1 hc5 (by simpa using h15))
        · push Not at hc1; subst hc1
          refine irrClass_of_anti_two_masks hirr hMA hvars hGA hQ_MA hP {2, 3} {0, 1} fun T hT ↦ ?_
          have hQ2 : Q = monomial (∑ k ∈ ({2, 3} : Finset (Fin 4)), Finsupp.single k 1) c0 +
              monomial (∑ k ∈ ({0, 1} : Finset (Fin 4)), Finsupp.single k 1) c5 := by
            dsimp only [Q]; simp [X, monomial_mul_monomial, C_mul_monomial]
          rw [hQ2, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, coeff_monomial] at hT
          by_cases h1 : (∑ k ∈ ({2, 3} : Finset (Fin 4)), Finsupp.single k 1) = ∑ k ∈ T, Finsupp.single k 1
          · left; exact (finset_eq_of_sum_single_eq h1).symm
          · rw [ite_eq_right h1, zero_add] at hT
            by_cases h2 : (∑ k ∈ ({0, 1} : Finset (Fin 4)), Finsupp.single k 1) = ∑ k ∈ T, Finsupp.single k 1
            · right; exact (finset_eq_of_sum_single_eq h2).symm
            · rw [ite_eq_right h2] at hT; exact absurd rfl hT

/-- **Killer `B2`** (all `(c0..c5)`): `s = (T,T,T,T)`, masks `{12, 10, 6, 9, 5, 3}` ⇒ `IrrClass P`! -/
private theorem kill_B2 [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} {c0 c1 c2 c3 c4 c5 : K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    (hP : P = eval4Hom
      (C c0 * (X 2 * X 3) + C c1 * (X 1 * X 3) + C c2 * (X 1 * X 2) +
       C c3 * (X 0 * X 3) + C c4 * (X 0 * X 2) + C c5 * (X 0 * X 1))
      (antiCanHA ![true, true, true, true]) (antiCanHB ![true, true, true, true])) :
    IrrClass P := by
  have _ : Infinite K := IsAlgClosed.instInfinite
  let s : Fin 4 → Bool := ![true, true, true, true]
  let Q : MvPolynomial (Fin 4) K :=
    C c0 * (X 2 * X 3) + C c1 * (X 1 * X 3) + C c2 * (X 1 * X 2) +
    C c3 * (X 0 * X 3) + C c4 * (X 0 * X 2) + C c5 * (X 0 * X 1)
  have hQ_MA : ∀ j : Fin 4, Q.degreeOf j ≤ 1 := by
    intro j
    have hEq : Q = ∑ e ∈ ({12, 10, 6, 9, 5, 3} : Finset (Fin 16)),
        C (if e = 12 then c0 else if e = 10 then c1 else if e = 6 then c2
           else if e = 9 then c3 else if e = 5 then c4 else c5) *
          ∏ k ∈ maskToFinset e, (X k : MvPolynomial (Fin 4) K) := by
      have h12 : maskToFinset (12 : Fin 16) = {2, 3} := by decide
      have h10 : maskToFinset (10 : Fin 16) = {1, 3} := by decide
      have h6 : maskToFinset (6 : Fin 16) = {1, 2} := by decide
      have h9 : maskToFinset (9 : Fin 16) = {0, 3} := by decide
      have h5 : maskToFinset (5 : Fin 16) = {0, 2} := by decide
      have h3 : maskToFinset (3 : Fin 16) = {0, 1} := by decide
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte, h12, h10, h6, h9, h5, h3,
        Finset.prod_insert, Finset.prod_singleton, Q]
      ring
    rw [hEq]; exact degreeOf_sum_C_prod_X_le_one _ j
  by_cases hc0 : c0 ≠ 0
  · exact kill_B2_c0_ne hirr hMA hvars hGA hP hc0
  · push Not at hc0; subst hc0
    obtain ⟨hi2, hm2, hv2, hg2, hback2⟩ := gen2_hyp hirr hMA hvars hGA
    have hgen2_eq : rename (Symmetry.gen 2) P = eval4Hom
        (C c2 * (X 2 * X 3) + C c1 * (X 1 * X 3) + C 0 * (X 1 * X 2) +
         C c5 * (X 0 * X 3) + C c4 * (X 0 * X 2) + C c3 * (X 0 * X 1))
        (antiCanHA s) (antiCanHB s) := by
      rw [hP, rename_gen2_eval4Hom_antiCanH]
      have hs_eq : s ∘ swap13 = s := by ext k; fin_cases k <;> decide
      rw [hs_eq]; congr 1
      simp only [map_add, map_mul, rename_C, rename_X]
      have h0 : swap13 0 = 0 := by decide
      have h1 : swap13 1 = 3 := by decide
      have h2 : swap13 2 = 2 := by decide
      have h3 : swap13 3 = 1 := by decide
      rw [h0, h1, h2, h3]; ring
    by_cases hc2 : c2 ≠ 0
    · exact hback2 (kill_B2_c0_ne hi2 hm2 hv2 hg2 hgen2_eq hc2)
    · push Not at hc2; subst hc2
      obtain ⟨hi1, hm1, hv1, hg1, hback1⟩ := invPull_hyp hirr hMA hvars hGA
      have hinv_eq : invPull P = eval4Hom
          (C c5 * (X 2 * X 3) + C c4 * (X 1 * X 3) + C c3 * (X 1 * X 2) +
           C 0 * (X 0 * X 3) + C c1 * (X 0 * X 2) + C 0 * (X 0 * X 1))
          (antiCanHA s) (antiCanHB s) := by
        have hQ_eq : Q = ∑ e ∈ ({12, 10, 6, 9, 5, 3} : Finset (Fin 16)),
            C (if e = 12 then (0 : K) else if e = 10 then c1 else if e = 6 then 0
               else if e = 9 then c3 else if e = 5 then c4 else c5) *
              ∏ k ∈ maskToFinset e, (X k : MvPolynomial (Fin 4) K) := by
          have h12 : maskToFinset (12 : Fin 16) = {2, 3} := by decide
          have h10 : maskToFinset (10 : Fin 16) = {1, 3} := by decide
          have h6 : maskToFinset (6 : Fin 16) = {1, 2} := by decide
          have h9 : maskToFinset (9 : Fin 16) = {0, 3} := by decide
          have h5 : maskToFinset (5 : Fin 16) = {0, 2} := by decide
          have h3 : maskToFinset (3 : Fin 16) = {0, 1} := by decide
          simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
            or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte, h12, h10, h6, h9, h5, h3,
            Finset.prod_insert, Finset.prod_singleton, Q]
          ring
        rw [hP]; change invPull (eval4Hom Q (antiCanHA s) (antiCanHB s)) = _; rw [hQ_eq, invPull_sum_masks]; congr 1
        have h12 : (maskToFinset (12 : Fin 16))ᶜ = {0, 1} := by decide
        have h10 : (maskToFinset (10 : Fin 16))ᶜ = {0, 2} := by decide
        have h6 : (maskToFinset (6 : Fin 16))ᶜ = {0, 3} := by decide
        have h9 : (maskToFinset (9 : Fin 16))ᶜ = {1, 2} := by decide
        have h5 : (maskToFinset (5 : Fin 16))ᶜ = {1, 3} := by decide
        have h3 : (maskToFinset (3 : Fin 16))ᶜ = {2, 3} := by decide
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
          or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte, h12, h10, h6, h9, h5, h3,
          Finset.prod_insert, Finset.prod_singleton]
        ring
      by_cases hc5 : c5 ≠ 0
      · exact hback1 (kill_B2_c0_ne hi1 hm1 hv1 hg1 hinv_eq hc5)
      · push Not at hc5; subst hc5
        obtain ⟨hi3, hm3, hv3, hg3, hback3⟩ := invPull_hyp hi2 hm2 hv2 hg2
        have hinv_gen2_eq : invPull (rename (Symmetry.gen 2) P) = eval4Hom
            (C c3 * (X 2 * X 3) + C c4 * (X 1 * X 3) + C 0 * (X 1 * X 2) +
             C 0 * (X 0 * X 3) + C c1 * (X 0 * X 2) + C 0 * (X 0 * X 1))
            (antiCanHA s) (antiCanHB s) := by
          have hQ2_eq : (C (0 : K) * (X 2 * X 3) + C c1 * (X 1 * X 3) + C 0 * (X 1 * X 2) +
              C 0 * (X 0 * X 3) + C c4 * (X 0 * X 2) + C c3 * (X 0 * X 1) : MvPolynomial (Fin 4) K) =
              ∑ e ∈ ({12, 10, 6, 9, 5, 3} : Finset (Fin 16)),
                C (if e = 12 then (0 : K) else if e = 10 then c1 else if e = 6 then 0
                   else if e = 9 then 0 else if e = 5 then c4 else c3) *
                  ∏ k ∈ maskToFinset e, (X k : MvPolynomial (Fin 4) K) := by
            have h12 : maskToFinset (12 : Fin 16) = {2, 3} := by decide
            have h10 : maskToFinset (10 : Fin 16) = {1, 3} := by decide
            have h6 : maskToFinset (6 : Fin 16) = {1, 2} := by decide
            have h9 : maskToFinset (9 : Fin 16) = {0, 3} := by decide
            have h5 : maskToFinset (5 : Fin 16) = {0, 2} := by decide
            have h3 : maskToFinset (3 : Fin 16) = {0, 1} := by decide
            simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
              or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte, h12, h10, h6, h9, h5, h3,
              Finset.prod_insert, Finset.prod_singleton]
            ring
          rw [hgen2_eq, hQ2_eq, invPull_sum_masks]; congr 1
          have h12 : (maskToFinset (12 : Fin 16))ᶜ = {0, 1} := by decide
          have h10 : (maskToFinset (10 : Fin 16))ᶜ = {0, 2} := by decide
          have h6 : (maskToFinset (6 : Fin 16))ᶜ = {0, 3} := by decide
          have h9 : (maskToFinset (9 : Fin 16))ᶜ = {1, 2} := by decide
          have h5 : (maskToFinset (5 : Fin 16))ᶜ = {1, 3} := by decide
          have h3 : (maskToFinset (3 : Fin 16))ᶜ = {2, 3} := by decide
          simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
            or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte, h12, h10, h6, h9, h5, h3,
            Finset.prod_insert, Finset.prod_singleton]
          ring
        by_cases hc3 : c3 ≠ 0
        · exact hback2 (hback3 (kill_B2_c0_ne hi3 hm3 hv3 hg3 hinv_gen2_eq hc3))
        · push Not at hc3; subst hc3
          -- Only `{1, 3}` and `{0, 2}` remain!
          refine irrClass_of_anti_two_masks hirr hMA hvars hGA hQ_MA hP {1, 3} {0, 2} fun T hT ↦ ?_
          have hQ2 : Q = monomial (∑ k ∈ ({1, 3} : Finset (Fin 4)), Finsupp.single k 1) c1 +
              monomial (∑ k ∈ ({0, 2} : Finset (Fin 4)), Finsupp.single k 1) c4 := by
            dsimp only [Q]; simp [X, monomial_mul_monomial, C_mul_monomial]
          rw [hQ2, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, coeff_monomial] at hT
          by_cases h1 : (∑ k ∈ ({1, 3} : Finset (Fin 4)), Finsupp.single k 1) = ∑ k ∈ T, Finsupp.single k 1
          · left; exact (finset_eq_of_sum_single_eq h1).symm
          · rw [ite_eq_right h1, zero_add] at hT
            by_cases h2 : (∑ k ∈ ({0, 2} : Finset (Fin 4)), Finsupp.single k 1) = ∑ k ∈ T, Finsupp.single k 1
            · right; exact (finset_eq_of_sum_single_eq h2).symm
            · rw [ite_eq_right h2] at hT; exact absurd rfl hT

/-- Core `x₁ = 0` identity for `B11`: if `c3 ≠ 0` and `c0 ≠ 0 ∨ c1 ≠ 0`, then
`c1 + c2 = 0 ∧ c0 * (c0 + c1) = 0`. -/
private theorem kill_B11_core [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} {c0 c1 c2 c3 c4 c5 : K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    (hP : P = eval4Hom
      (C c0 * X 3 + C c1 * X 2 + C c2 * X 1 +
       C c3 * (X 0 * X 2 * X 3) + C c4 * (X 0 * X 1 * X 3) + C c5 * (X 0 * X 1 * X 2))
      (antiCanHA ![false, false, false, false]) (antiCanHB ![false, false, false, false]))
    (hc3 : c3 ≠ 0) (hc01 : c0 ≠ 0 ∨ c1 ≠ 0) :
    c1 + c2 = 0 ∧ c0 * (c0 + c1) = 0 := by
  have _ : Infinite K := IsAlgClosed.instInfinite
  let s : Fin 4 → Bool := ![false, false, false, false]
  let Q : MvPolynomial (Fin 4) K :=
    C c0 * X 3 + C c1 * X 2 + C c2 * X 1 +
    C c3 * (X 0 * X 2 * X 3) + C c4 * (X 0 * X 1 * X 3) + C c5 * (X 0 * X 1 * X 2)
  have hQ_MA : ∀ j : Fin 4, Q.degreeOf j ≤ 1 := by
    intro j
    have hEq : Q = ∑ e ∈ ({8, 4, 2, 13, 11, 7} : Finset (Fin 16)),
        C (if e = 8 then c0 else if e = 4 then c1 else if e = 2 then c2
           else if e = 13 then c3 else if e = 11 then c4 else c5) *
          ∏ k ∈ maskToFinset e, (X k : MvPolynomial (Fin 4) K) := by
      have h8 : maskToFinset (8 : Fin 16) = {3} := by decide
      have h4 : maskToFinset (4 : Fin 16) = {2} := by decide
      have h2 : maskToFinset (2 : Fin 16) = {1} := by decide
      have h13 : maskToFinset (13 : Fin 16) = {0, 2, 3} := by decide
      have h11 : maskToFinset (11 : Fin 16) = {0, 1, 3} := by decide
      have h7 : maskToFinset (7 : Fin 16) = {0, 1, 2} := by decide
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte, h8, h4, h2, h13, h11, h7,
        Finset.prod_insert, Finset.prod_singleton, Q]
      ring
    rw [hEq]; exact degreeOf_sum_C_prod_X_le_one _ j
  have hQ0 : evalVarZero 0 Q = C c0 * X 3 + C c1 * X 2 + C c2 * X 1 := by
    simp [Q, evalVarZero, map_add, map_mul]
  have hQ1 : pderiv 0 Q = C c3 * (X 2 * X 3) + C c4 * (X 1 * X 3) + C c5 * (X 1 * X 2) := by
    simp [Q, map_add, Derivation.leibniz, smul_eq_mul, pderiv_X]; ring
  let Fbad : MvPolynomial (Fin 3) K :=
    X 0 * X 1 * X 2 * (C c1 * X 0 + C c0 * X 1) * (C c1 * X 0 + C c0 * X 2) * (C c1 * X 1 + C c0 * X 2)
  have hlin_ne : ∀ i j : Fin 3, i ≠ j → (C c1 * X i + C c0 * X j : MvPolynomial (Fin 3) K) ≠ 0 := fun i j hij h0 ↦ by
    have hci := congrArg (fun F : MvPolynomial (Fin 3) K ↦ F.coeff (Finsupp.single i 1)) h0
    have hcj := congrArg (fun F : MvPolynomial (Fin 3) K ↦ F.coeff (Finsupp.single j 1)) h0
    simp [coeff_C_mul, MvPolynomial.coeff_X, Finsupp.single_left_inj one_ne_zero, hij, hij.symm] at hci hcj
    exact hc01.elim (fun h ↦ h hcj) (fun h ↦ h hci)
  have hFbad_ne : Fbad ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) (X_ne_zero 2))
      (hlin_ne 0 1 (by decide))) (hlin_ne 0 2 (by decide))) (hlin_ne 1 2 (by decide))
  let Fres : MvPolynomial (Fin 3) K :=
    C (c1 * (c1 + c2)) * (X 0 * X 1) + C (c0 * (c1 + c2)) * (X 0 * X 2) + C (c0 * (c0 + c1)) * (X 1 * X 2)
  have hFres_zero : Fres = 0 := by
    by_contra hne
    obtain ⟨p, hp⟩ := exists_eval_ne_zero_iff.mpr (mul_ne_zero hFbad_ne hne)
    simp only [map_mul, Fbad, map_add, eval_C, eval_X] at hp
    have h1 := left_ne_zero_of_mul hp
    have hres_ne : MvPolynomial.eval p Fres ≠ 0 := right_ne_zero_of_mul hp
    have hu : p 0 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h1))))
    have hv : p 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h1))))
    have hw : p 2 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h1)))
    have h01 : c1 * p 0 + c0 * p 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h1))
    have h02 : c1 * p 0 + c0 * p 2 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h1)
    have h12 : c1 * p 1 + c0 * p 2 ≠ 0 := right_ne_zero_of_mul h1
    have hvan := anti_Q0_C4_vanish hirr hMA hvars hGA hQ_MA hP 1 (p 0) (p 1) (p 2) 1 1 1
      one_ne_zero hu hv hw one_ne_zero one_ne_zero one_ne_zero
      (by simp [hQ0, pairVal]; convert h01 using 1; ring)
      (by simp [hQ1, pairVal, hc3, hu, hv])
      (by simp [hQ0, pairVal]; convert h02 using 1; ring)
      (by simp [hQ1, pairVal, hc3, hu, hw])
      (by simp [hQ0, pairVal]; convert h12 using 1; ring)
      (by simp [hQ1, pairVal, hc3, hv, hw])
    simp only [hQ0, hQ1, pairVal, map_add, map_mul, eval_C, eval_X, Matrix.cons_val,
      Bool.false_eq_true, ↓reduceIte, zero_mul, mul_zero, add_zero, div_one] at hvan
    field_simp [hc3, hu, hv, hw] at hvan
    have hfac : MvPolynomial.eval p Fres = 0 := by
      simp only [Fres, map_add, map_mul, eval_C, eval_X]
      linear_combination -hvan
    exact hres_ne hfac
  have hFres_m : Fres =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (c1 * (c1 + c2)) +
      monomial (Finsupp.single 0 1 + Finsupp.single 2 1) (c0 * (c1 + c2)) +
      monomial (Finsupp.single 1 1 + Finsupp.single 2 1) (c0 * (c0 + c1)) := by
    simp only [Fres, X, monomial_mul_monomial, C_mul_monomial, mul_one]
  have e01 : (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1) ≠ Finsupp.single 0 1 + Finsupp.single 2 1 := by
    intro h; have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h; simp at this
  have e02 : (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1) ≠ Finsupp.single 1 1 + Finsupp.single 2 1 := by
    intro h; have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h; simp at this
  have e12 : (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 2 1) ≠ Finsupp.single 1 1 + Finsupp.single 2 1 := by
    intro h; have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h; simp at this
  have ha : c1 * (c1 + c2) = 0 := by
    have h := congrArg (fun F : MvPolynomial (Fin 3) K ↦ F.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) hFres_zero
    rw [hFres_m] at h
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, AddMonoidAlgebra.coeff_zero, e01.symm, e02.symm, ↓reduceIte, add_zero] at h
    exact h
  have hb : c0 * (c1 + c2) = 0 := by
    have h := congrArg (fun F : MvPolynomial (Fin 3) K ↦ F.coeff (Finsupp.single 0 1 + Finsupp.single 2 1)) hFres_zero
    rw [hFres_m] at h
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, AddMonoidAlgebra.coeff_zero, e01, e12.symm, ↓reduceIte, add_zero, zero_add] at h
    exact h
  have hc : c0 * (c0 + c1) = 0 := by
    have h := congrArg (fun F : MvPolynomial (Fin 3) K ↦ F.coeff (Finsupp.single 1 1 + Finsupp.single 2 1)) hFres_zero
    rw [hFres_m] at h
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, AddMonoidAlgebra.coeff_zero, e02, e12, ↓reduceIte, add_zero, zero_add] at h
    exact h
  exact ⟨hc01.elim (fun h ↦ (mul_eq_zero.mp hb).resolve_left h) (fun h ↦ (mul_eq_zero.mp ha).resolve_left h), hc⟩

/-- **Killer `B11`** (case `c3 ≠ 0`): `s = (F,F,F,F)`, masks `{8, 4, 2, 13, 11, 7}` ⇒ `IrrClass P`! -/
private theorem kill_B11_c3_ne [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} {c0 c1 c2 c3 c4 c5 : K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    (hP : P = eval4Hom
      (C c0 * X 3 + C c1 * X 2 + C c2 * X 1 +
       C c3 * (X 0 * X 2 * X 3) + C c4 * (X 0 * X 1 * X 3) + C c5 * (X 0 * X 1 * X 2))
      (antiCanHA ![false, false, false, false]) (antiCanHB ![false, false, false, false]))
    (hc3 : c3 ≠ 0) : IrrClass P := by
  have _ : Infinite K := IsAlgClosed.instInfinite
  let s : Fin 4 → Bool := ![false, false, false, false]
  let Q : MvPolynomial (Fin 4) K :=
    C c0 * X 3 + C c1 * X 2 + C c2 * X 1 +
    C c3 * (X 0 * X 2 * X 3) + C c4 * (X 0 * X 1 * X 3) + C c5 * (X 0 * X 1 * X 2)
  have hQ_MA : ∀ j : Fin 4, Q.degreeOf j ≤ 1 := by
    intro j
    have hEq : Q = ∑ e ∈ ({8, 4, 2, 13, 11, 7} : Finset (Fin 16)),
        C (if e = 8 then c0 else if e = 4 then c1 else if e = 2 then c2
           else if e = 13 then c3 else if e = 11 then c4 else c5) *
          ∏ k ∈ maskToFinset e, (X k : MvPolynomial (Fin 4) K) := by
      have h8 : maskToFinset (8 : Fin 16) = {3} := by decide
      have h4 : maskToFinset (4 : Fin 16) = {2} := by decide
      have h2 : maskToFinset (2 : Fin 16) = {1} := by decide
      have h13 : maskToFinset (13 : Fin 16) = {0, 2, 3} := by decide
      have h11 : maskToFinset (11 : Fin 16) = {0, 1, 3} := by decide
      have h7 : maskToFinset (7 : Fin 16) = {0, 1, 2} := by decide
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte, h8, h4, h2, h13, h11, h7,
        Finset.prod_insert, Finset.prod_singleton, Q]
      ring
    rw [hEq]; exact degreeOf_sum_C_prod_X_le_one _ j
  have hP_exp : P =
      C c0 * (X 3 * X 5 * X 6 * X 7) + C c1 * (X 2 * X 4 * X 6 * X 7) + C c2 * (X 1 * X 4 * X 5 * X 7) +
      C c3 * (X 0 * X 2 * X 3 * X 6) + C c4 * (X 0 * X 1 * X 3 * X 5) + C c5 * (X 0 * X 1 * X 2 * X 4) := by
    have h3 : (X 3 : MvPolynomial (Fin 4) K) = ∏ k ∈ ({3} : Finset (Fin 4)), X k := by simp
    have h2 : (X 2 : MvPolynomial (Fin 4) K) = ∏ k ∈ ({2} : Finset (Fin 4)), X k := by simp
    have h1 : (X 1 : MvPolynomial (Fin 4) K) = ∏ k ∈ ({1} : Finset (Fin 4)), X k := by simp
    have h023 : (X 0 * X 2 * X 3 : MvPolynomial (Fin 4) K) = ∏ k ∈ ({0, 2, 3} : Finset (Fin 4)), X k := by simp [mul_assoc]
    have h013 : (X 0 * X 1 * X 3 : MvPolynomial (Fin 4) K) = ∏ k ∈ ({0, 1, 3} : Finset (Fin 4)), X k := by simp [mul_assoc]
    have h012 : (X 0 * X 1 * X 2 : MvPolynomial (Fin 4) K) = ∏ k ∈ ({0, 1, 2} : Finset (Fin 4)), X k := by simp [mul_assoc]
    have hc3' : ({3} : Finset (Fin 4))ᶜ = {0, 1, 2} := by decide
    have hc2' : ({2} : Finset (Fin 4))ᶜ = {0, 1, 3} := by decide
    have hc1' : ({1} : Finset (Fin 4))ᶜ = {0, 2, 3} := by decide
    have hc023 : ({0, 2, 3} : Finset (Fin 4))ᶜ = {1} := by decide
    have hc013 : ({0, 1, 3} : Finset (Fin 4))ᶜ = {2} := by decide
    have hc012 : ({0, 1, 2} : Finset (Fin 4))ᶜ = {3} := by decide
    rw [hP, eval4Hom_add, eval4Hom_add, eval4Hom_add, eval4Hom_add, eval4Hom_add,
      ← eval4Hom_C_mul, ← eval4Hom_C_mul, ← eval4Hom_C_mul, ← eval4Hom_C_mul, ← eval4Hom_C_mul, ← eval4Hom_C_mul,
      h023, h013, h012, h3, h2, h1, eval4Hom_prod_X, eval4Hom_prod_X, eval4Hom_prod_X,
      eval4Hom_prod_X, eval4Hom_prod_X, eval4Hom_prod_X, hc3', hc2', hc1', hc023, hc013, hc012]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.prod_singleton, antiCanHA, antiCanHB, antiPair,
      Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]
    ring
  have hinv_eq : invPull P = eval4Hom
      (C c5 * X 3 + C c4 * X 2 + C c3 * X 1 +
       C c2 * (X 0 * X 2 * X 3) + C c1 * (X 0 * X 1 * X 3) + C c0 * (X 0 * X 1 * X 2))
      (antiCanHA s) (antiCanHB s) := by
    have hQ_eq : Q = ∑ e ∈ ({8, 4, 2, 13, 11, 7} : Finset (Fin 16)),
        C (if e = 8 then c0 else if e = 4 then c1 else if e = 2 then c2
           else if e = 13 then c3 else if e = 11 then c4 else c5) *
          ∏ k ∈ maskToFinset e, (X k : MvPolynomial (Fin 4) K) := by
      have h8 : maskToFinset (8 : Fin 16) = {3} := by decide
      have h4 : maskToFinset (4 : Fin 16) = {2} := by decide
      have h2 : maskToFinset (2 : Fin 16) = {1} := by decide
      have h13 : maskToFinset (13 : Fin 16) = {0, 2, 3} := by decide
      have h11 : maskToFinset (11 : Fin 16) = {0, 1, 3} := by decide
      have h7 : maskToFinset (7 : Fin 16) = {0, 1, 2} := by decide
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte, h8, h4, h2, h13, h11, h7,
        Finset.prod_insert, Finset.prod_singleton, Q]
      ring
    rw [hP]; change invPull (eval4Hom Q (antiCanHA s) (antiCanHB s)) = _; rw [hQ_eq, invPull_sum_masks]; congr 1
    have h8 : (maskToFinset (8 : Fin 16))ᶜ = {0, 1, 2} := by decide
    have h4 : (maskToFinset (4 : Fin 16))ᶜ = {0, 1, 3} := by decide
    have h2 : (maskToFinset (2 : Fin 16))ᶜ = {0, 2, 3} := by decide
    have h13 : (maskToFinset (13 : Fin 16))ᶜ = {1} := by decide
    have h11 : (maskToFinset (11 : Fin 16))ᶜ = {2} := by decide
    have h7 : (maskToFinset (7 : Fin 16))ᶜ = {3} := by decide
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte, h8, h4, h2, h13, h11, h7,
      Finset.prod_insert, Finset.prod_singleton]
    ring
  have hP_inv_exp : invPull P =
      C c5 * (X 3 * X 5 * X 6 * X 7) + C c4 * (X 2 * X 4 * X 6 * X 7) + C c3 * (X 1 * X 4 * X 5 * X 7) +
      C c2 * (X 0 * X 2 * X 3 * X 6) + C c1 * (X 0 * X 1 * X 3 * X 5) + C c0 * (X 0 * X 1 * X 2 * X 4) := by
    have h3 : (X 3 : MvPolynomial (Fin 4) K) = ∏ k ∈ ({3} : Finset (Fin 4)), X k := by simp
    have h2 : (X 2 : MvPolynomial (Fin 4) K) = ∏ k ∈ ({2} : Finset (Fin 4)), X k := by simp
    have h1 : (X 1 : MvPolynomial (Fin 4) K) = ∏ k ∈ ({1} : Finset (Fin 4)), X k := by simp
    have h023 : (X 0 * X 2 * X 3 : MvPolynomial (Fin 4) K) = ∏ k ∈ ({0, 2, 3} : Finset (Fin 4)), X k := by simp [mul_assoc]
    have h013 : (X 0 * X 1 * X 3 : MvPolynomial (Fin 4) K) = ∏ k ∈ ({0, 1, 3} : Finset (Fin 4)), X k := by simp [mul_assoc]
    have h012 : (X 0 * X 1 * X 2 : MvPolynomial (Fin 4) K) = ∏ k ∈ ({0, 1, 2} : Finset (Fin 4)), X k := by simp [mul_assoc]
    have hc3' : ({3} : Finset (Fin 4))ᶜ = {0, 1, 2} := by decide
    have hc2' : ({2} : Finset (Fin 4))ᶜ = {0, 1, 3} := by decide
    have hc1' : ({1} : Finset (Fin 4))ᶜ = {0, 2, 3} := by decide
    have hc023 : ({0, 2, 3} : Finset (Fin 4))ᶜ = {1} := by decide
    have hc013 : ({0, 1, 3} : Finset (Fin 4))ᶜ = {2} := by decide
    have hc012 : ({0, 1, 2} : Finset (Fin 4))ᶜ = {3} := by decide
    rw [hinv_eq, eval4Hom_add, eval4Hom_add, eval4Hom_add, eval4Hom_add, eval4Hom_add,
      ← eval4Hom_C_mul, ← eval4Hom_C_mul, ← eval4Hom_C_mul, ← eval4Hom_C_mul, ← eval4Hom_C_mul, ← eval4Hom_C_mul,
      h023, h013, h012, h3, h2, h1, eval4Hom_prod_X, eval4Hom_prod_X, eval4Hom_prod_X,
      eval4Hom_prod_X, eval4Hom_prod_X, eval4Hom_prod_X, hc3', hc2', hc1', hc023, hc013, hc012]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.prod_singleton, antiCanHA, antiCanHB, antiPair, s,
      Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]
    ring
  have hgen2_eq : rename (Symmetry.gen 2) P = eval4Hom
      (C c2 * X 3 + C c1 * X 2 + C c0 * X 1 +
       C c5 * (X 0 * X 2 * X 3) + C c4 * (X 0 * X 1 * X 3) + C c3 * (X 0 * X 1 * X 2))
      (antiCanHA s) (antiCanHB s) := by
    rw [hP, rename_gen2_eval4Hom_antiCanH]
    have hs_eq : s ∘ swap13 = s := by ext k; fin_cases k <;> decide
    rw [hs_eq]; congr 1
    simp only [map_add, map_mul, rename_C, rename_X]
    have h0 : swap13 0 = 0 := by decide
    have h1 : swap13 1 = 3 := by decide
    have h2 : swap13 2 = 2 := by decide
    have h3 : swap13 3 = 1 := by decide
    rw [h0, h1, h2, h3]; ring
  have hinv_gen2_eq : invPull (rename (Symmetry.gen 2) P) = eval4Hom
      (C c3 * X 3 + C c4 * X 2 + C c5 * X 1 +
       C c0 * (X 0 * X 2 * X 3) + C c1 * (X 0 * X 1 * X 3) + C c2 * (X 0 * X 1 * X 2))
      (antiCanHA s) (antiCanHB s) := by
    have hQ2_eq : (C c2 * X 3 + C c1 * X 2 + C c0 * X 1 +
        C c5 * (X 0 * X 2 * X 3) + C c4 * (X 0 * X 1 * X 3) + C c3 * (X 0 * X 1 * X 2) : MvPolynomial (Fin 4) K) =
        ∑ e ∈ ({8, 4, 2, 13, 11, 7} : Finset (Fin 16)),
          C (if e = 8 then c2 else if e = 4 then c1 else if e = 2 then c0
             else if e = 13 then c5 else if e = 11 then c4 else c3) *
            ∏ k ∈ maskToFinset e, (X k : MvPolynomial (Fin 4) K) := by
      have h8 : maskToFinset (8 : Fin 16) = {3} := by decide
      have h4 : maskToFinset (4 : Fin 16) = {2} := by decide
      have h2 : maskToFinset (2 : Fin 16) = {1} := by decide
      have h13 : maskToFinset (13 : Fin 16) = {0, 2, 3} := by decide
      have h11 : maskToFinset (11 : Fin 16) = {0, 1, 3} := by decide
      have h7 : maskToFinset (7 : Fin 16) = {0, 1, 2} := by decide
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte, h8, h4, h2, h13, h11, h7,
        Finset.prod_insert, Finset.prod_singleton]
      ring
    rw [hgen2_eq, hQ2_eq, invPull_sum_masks]; congr 1
    have h8 : (maskToFinset (8 : Fin 16))ᶜ = {0, 1, 2} := by decide
    have h4 : (maskToFinset (4 : Fin 16))ᶜ = {0, 1, 3} := by decide
    have h2 : (maskToFinset (2 : Fin 16))ᶜ = {0, 2, 3} := by decide
    have h13 : (maskToFinset (13 : Fin 16))ᶜ = {1} := by decide
    have h11 : (maskToFinset (11 : Fin 16))ᶜ = {2} := by decide
    have h7 : (maskToFinset (7 : Fin 16))ᶜ = {3} := by decide
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte, h8, h4, h2, h13, h11, h7,
      Finset.prod_insert, Finset.prod_singleton]
    ring
  obtain ⟨hi1, hm1, hv1, hg1, -⟩ := invPull_hyp hirr hMA hvars hGA
  obtain ⟨hi2, hm2, hv2, hg2, -⟩ := gen2_hyp hirr hMA hvars hGA
  obtain ⟨hi3, hm3, hv3, hg3, -⟩ := invPull_hyp hi2 hm2 hv2 hg2
  by_cases hc0 : c0 ≠ 0
  · obtain ⟨h12, h001⟩ := kill_B11_core hirr hMA hvars hGA hP hc3 (Or.inl hc0)
    have hc1_eq : c1 = -c0 := by linear_combination (mul_eq_zero.mp h001).resolve_left hc0
    have hc2_eq : c2 = c0 := by linear_combination h12 - hc1_eq
    obtain ⟨h45, h334⟩ := kill_B11_core hi3 hm3 hv3 hg3 hinv_gen2_eq hc0 (Or.inl hc3)
    have hc4_eq : c4 = -c3 := by linear_combination (mul_eq_zero.mp h334).resolve_left hc3
    have hc5_eq : c5 = c3 := by linear_combination h45 - hc4_eq
    exfalso
    refine kill_B11_6term hc0 hc3 P ?_ hMA hGA
    rw [hP_exp, hc1_eq, hc2_eq, hc4_eq, hc5_eq]; simp only [map_neg]; ring
  · push Not at hc0; subst hc0
    by_cases hc1 : c1 ≠ 0
    · obtain ⟨h12, -⟩ := kill_B11_core hirr hMA hvars hGA hP hc3 (Or.inr hc1)
      have hc2_eq : c2 = -c1 := by linear_combination h12
      have hc2_ne : c2 ≠ 0 := by rw [hc2_eq]; exact neg_ne_zero.mpr hc1
      have hc5_eq : c5 = 0 := by
        by_contra hc5
        obtain ⟨h10, -⟩ := kill_B11_core hi2 hm2 hv2 hg2 hgen2_eq hc5 (Or.inr hc1)
        exact hc1 (by linear_combination h10)
      subst hc5_eq
      by_cases hc4 : c4 ≠ 0
      · obtain ⟨h43, -⟩ := kill_B11_core hi1 hm1 hv1 hg1 hinv_eq hc2_ne (Or.inr hc4)
        have hc4_eq : c4 = -c3 := by linear_combination h43
        exfalso
        refine not_irred_of_binom2_mul (G := C c1 * (X 4 * X 7) + C c3 * (X 0 * X 3))
          2 6 1 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          hirr hvars ?_
        rw [hP_exp, hc2_eq, hc4_eq]; simp only [map_zero, zero_mul, zero_add, add_zero, map_neg]
        exact show _ = (X 2 * X 6 - X 1 * X 5) * (C c1 * (X 4 * X 7) + C c3 * (X 0 * X 3)) by ring
      · push Not at hc4; subst hc4; exfalso
        refine kill_B11_3term hc3 hc2_ne (invPull P) ?_ hm1 hg1
        rw [hP_inv_exp, hc2_eq]; simp only [map_zero, zero_mul, zero_add, add_zero, map_neg]; ring
    · push Not at hc1; subst hc1
      have hc2_ne : c2 ≠ 0 := by
        intro hc2; subst hc2; apply not_irred_of_X_mul 0 hirr hvars
        rw [hP_exp]; simp only [map_zero, zero_mul, zero_add]
        exact show _ = X 0 * (C c3 * (X 2 * X 3 * X 6) + C c4 * (X 1 * X 3 * X 5) + C c5 * (X 1 * X 2 * X 4)) by ring
      have hc5_eq : c5 = 0 := by
        by_contra hc5
        obtain ⟨-, h220⟩ := kill_B11_core hi2 hm2 hv2 hg2 hgen2_eq hc5 (Or.inl hc2_ne)
        exact mul_ne_zero hc2_ne hc2_ne (by simpa using h220)
      subst hc5_eq
      by_cases hc4 : c4 ≠ 0
      · obtain ⟨h43, -⟩ := kill_B11_core hi1 hm1 hv1 hg1 hinv_eq hc2_ne (Or.inr hc4)
        have hc4_eq : c4 = -c3 := by linear_combination h43
        exfalso
        refine kill_B11_3term hc2_ne hc3 P ?_ hMA hGA
        rw [hP_exp, hc4_eq]; simp only [map_zero, zero_mul, zero_add, add_zero, map_neg]; ring
      · push Not at hc4; subst hc4
        refine irrClass_of_anti_two_masks hirr hMA hvars hGA hQ_MA hP {1} {0, 2, 3} fun T hT ↦ ?_
        have hQ2 : Q = monomial (∑ k ∈ ({1} : Finset (Fin 4)), Finsupp.single k 1) c2 +
            monomial (∑ k ∈ ({0, 2, 3} : Finset (Fin 4)), Finsupp.single k 1) c3 := by
          dsimp only [Q]; simp [X, monomial_mul_monomial, C_mul_monomial, add_assoc]
        rw [hQ2, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, coeff_monomial] at hT
        by_cases h1 : (∑ k ∈ ({1} : Finset (Fin 4)), Finsupp.single k 1) = ∑ k ∈ T, Finsupp.single k 1
        · left; exact (finset_eq_of_sum_single_eq h1).symm
        · rw [ite_eq_right h1, zero_add] at hT
          by_cases h2 : (∑ k ∈ ({0, 2, 3} : Finset (Fin 4)), Finsupp.single k 1) = ∑ k ∈ T, Finsupp.single k 1
          · right; exact (finset_eq_of_sum_single_eq h2).symm
          · rw [ite_eq_right h2] at hT; exact absurd rfl hT

/-- **Killer `B11`** (all `(c0..c5)`): `s = (F,F,F,F)`, masks `{8, 4, 2, 13, 11, 7}` ⇒ `IrrClass P`! -/
private theorem kill_B11 [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} {c0 c1 c2 c3 c4 c5 : K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    (hP : P = eval4Hom
      (C c0 * X 3 + C c1 * X 2 + C c2 * X 1 +
       C c3 * (X 0 * X 2 * X 3) + C c4 * (X 0 * X 1 * X 3) + C c5 * (X 0 * X 1 * X 2))
      (antiCanHA ![false, false, false, false]) (antiCanHB ![false, false, false, false])) :
    IrrClass P := by
  have _ : Infinite K := IsAlgClosed.instInfinite
  let s : Fin 4 → Bool := ![false, false, false, false]
  let Q : MvPolynomial (Fin 4) K :=
    C c0 * X 3 + C c1 * X 2 + C c2 * X 1 +
    C c3 * (X 0 * X 2 * X 3) + C c4 * (X 0 * X 1 * X 3) + C c5 * (X 0 * X 1 * X 2)
  have hQ_MA : ∀ j : Fin 4, Q.degreeOf j ≤ 1 := by
    intro j
    have hEq : Q = ∑ e ∈ ({8, 4, 2, 13, 11, 7} : Finset (Fin 16)),
        C (if e = 8 then c0 else if e = 4 then c1 else if e = 2 then c2
           else if e = 13 then c3 else if e = 11 then c4 else c5) *
          ∏ k ∈ maskToFinset e, (X k : MvPolynomial (Fin 4) K) := by
      have h8 : maskToFinset (8 : Fin 16) = {3} := by decide
      have h4 : maskToFinset (4 : Fin 16) = {2} := by decide
      have h2 : maskToFinset (2 : Fin 16) = {1} := by decide
      have h13 : maskToFinset (13 : Fin 16) = {0, 2, 3} := by decide
      have h11 : maskToFinset (11 : Fin 16) = {0, 1, 3} := by decide
      have h7 : maskToFinset (7 : Fin 16) = {0, 1, 2} := by decide
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte, h8, h4, h2, h13, h11, h7,
        Finset.prod_insert, Finset.prod_singleton, Q]
      ring
    rw [hEq]; exact degreeOf_sum_C_prod_X_le_one _ j
  by_cases hc3 : c3 ≠ 0
  · exact kill_B11_c3_ne hirr hMA hvars hGA hP hc3
  · push Not at hc3; subst hc3
    obtain ⟨hi2, hm2, hv2, hg2, hback2⟩ := gen2_hyp hirr hMA hvars hGA
    have hgen2_eq : rename (Symmetry.gen 2) P = eval4Hom
        (C c2 * X 3 + C c1 * X 2 + C c0 * X 1 +
         C c5 * (X 0 * X 2 * X 3) + C c4 * (X 0 * X 1 * X 3) + C 0 * (X 0 * X 1 * X 2))
        (antiCanHA s) (antiCanHB s) := by
      rw [hP, rename_gen2_eval4Hom_antiCanH]
      have hs_eq : s ∘ swap13 = s := by ext k; fin_cases k <;> decide
      rw [hs_eq]; congr 1
      simp only [map_add, map_mul, rename_C, rename_X]
      have h0 : swap13 0 = 0 := by decide
      have h1 : swap13 1 = 3 := by decide
      have h2 : swap13 2 = 2 := by decide
      have h3 : swap13 3 = 1 := by decide
      rw [h0, h1, h2, h3]; ring
    by_cases hc5 : c5 ≠ 0
    · exact hback2 (kill_B11_c3_ne hi2 hm2 hv2 hg2 hgen2_eq hc5)
    · push Not at hc5; subst hc5
      obtain ⟨hi1, hm1, hv1, hg1, hback1⟩ := invPull_hyp hirr hMA hvars hGA
      have hinv_eq : invPull P = eval4Hom
          (C 0 * X 3 + C c4 * X 2 + C 0 * X 1 +
           C c2 * (X 0 * X 2 * X 3) + C c1 * (X 0 * X 1 * X 3) + C c0 * (X 0 * X 1 * X 2))
          (antiCanHA s) (antiCanHB s) := by
        have hQ_eq : Q = ∑ e ∈ ({8, 4, 2, 13, 11, 7} : Finset (Fin 16)),
            C (if e = 8 then c0 else if e = 4 then c1 else if e = 2 then c2
               else if e = 13 then (0 : K) else if e = 11 then c4 else 0) *
              ∏ k ∈ maskToFinset e, (X k : MvPolynomial (Fin 4) K) := by
          have h8 : maskToFinset (8 : Fin 16) = {3} := by decide
          have h4 : maskToFinset (4 : Fin 16) = {2} := by decide
          have h2 : maskToFinset (2 : Fin 16) = {1} := by decide
          have h13 : maskToFinset (13 : Fin 16) = {0, 2, 3} := by decide
          have h11 : maskToFinset (11 : Fin 16) = {0, 1, 3} := by decide
          have h7 : maskToFinset (7 : Fin 16) = {0, 1, 2} := by decide
          simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
            or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte, h8, h4, h2, h13, h11, h7,
            Finset.prod_insert, Finset.prod_singleton, Q]
          ring
        rw [hP]; change invPull (eval4Hom Q (antiCanHA s) (antiCanHB s)) = _; rw [hQ_eq, invPull_sum_masks]; congr 1
        have h8 : (maskToFinset (8 : Fin 16))ᶜ = {0, 1, 2} := by decide
        have h4 : (maskToFinset (4 : Fin 16))ᶜ = {0, 1, 3} := by decide
        have h2 : (maskToFinset (2 : Fin 16))ᶜ = {0, 2, 3} := by decide
        have h13 : (maskToFinset (13 : Fin 16))ᶜ = {1} := by decide
        have h11 : (maskToFinset (11 : Fin 16))ᶜ = {2} := by decide
        have h7 : (maskToFinset (7 : Fin 16))ᶜ = {3} := by decide
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
          or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte, h8, h4, h2, h13, h11, h7,
          Finset.prod_insert, Finset.prod_singleton]
        ring
      by_cases hc2 : c2 ≠ 0
      · exact hback1 (kill_B11_c3_ne hi1 hm1 hv1 hg1 hinv_eq hc2)
      · push Not at hc2; subst hc2
        obtain ⟨hi3, hm3, hv3, hg3, hback3⟩ := invPull_hyp hi2 hm2 hv2 hg2
        have hinv_gen2_eq : invPull (rename (Symmetry.gen 2) P) = eval4Hom
            (C 0 * X 3 + C c4 * X 2 + C 0 * X 1 +
             C c0 * (X 0 * X 2 * X 3) + C c1 * (X 0 * X 1 * X 3) + C 0 * (X 0 * X 1 * X 2))
            (antiCanHA s) (antiCanHB s) := by
          have hQ2_eq : (C (0 : K) * X 3 + C c1 * X 2 + C c0 * X 1 +
              C 0 * (X 0 * X 2 * X 3) + C c4 * (X 0 * X 1 * X 3) + C 0 * (X 0 * X 1 * X 2) : MvPolynomial (Fin 4) K) =
              ∑ e ∈ ({8, 4, 2, 13, 11, 7} : Finset (Fin 16)),
                C (if e = 8 then (0 : K) else if e = 4 then c1 else if e = 2 then c0
                   else if e = 13 then 0 else if e = 11 then c4 else 0) *
                  ∏ k ∈ maskToFinset e, (X k : MvPolynomial (Fin 4) K) := by
            have h8 : maskToFinset (8 : Fin 16) = {3} := by decide
            have h4 : maskToFinset (4 : Fin 16) = {2} := by decide
            have h2 : maskToFinset (2 : Fin 16) = {1} := by decide
            have h13 : maskToFinset (13 : Fin 16) = {0, 2, 3} := by decide
            have h11 : maskToFinset (11 : Fin 16) = {0, 1, 3} := by decide
            have h7 : maskToFinset (7 : Fin 16) = {0, 1, 2} := by decide
            simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
              or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte, h8, h4, h2, h13, h11, h7,
              Finset.prod_insert, Finset.prod_singleton]
            ring
          rw [hgen2_eq, hQ2_eq, invPull_sum_masks]; congr 1
          have h8 : (maskToFinset (8 : Fin 16))ᶜ = {0, 1, 2} := by decide
          have h4 : (maskToFinset (4 : Fin 16))ᶜ = {0, 1, 3} := by decide
          have h2 : (maskToFinset (2 : Fin 16))ᶜ = {0, 2, 3} := by decide
          have h13 : (maskToFinset (13 : Fin 16))ᶜ = {1} := by decide
          have h11 : (maskToFinset (11 : Fin 16))ᶜ = {2} := by decide
          have h7 : (maskToFinset (7 : Fin 16))ᶜ = {3} := by decide
          simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
            or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte, h8, h4, h2, h13, h11, h7,
            Finset.prod_insert, Finset.prod_singleton]
          ring
        by_cases hc0 : c0 ≠ 0
        · exact hback2 (hback3 (kill_B11_c3_ne hi3 hm3 hv3 hg3 hinv_gen2_eq hc0))
        · push Not at hc0; subst hc0
          refine irrClass_of_anti_two_masks hirr hMA hvars hGA hQ_MA hP {2} {0, 1, 3} fun T hT ↦ ?_
          have hQ2 : Q = monomial (∑ k ∈ ({2} : Finset (Fin 4)), Finsupp.single k 1) c1 +
              monomial (∑ k ∈ ({0, 1, 3} : Finset (Fin 4)), Finsupp.single k 1) c4 := by
            dsimp only [Q]; simp [X, monomial_mul_monomial, C_mul_monomial, add_assoc]
          rw [hQ2, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, coeff_monomial] at hT
          by_cases h1 : (∑ k ∈ ({2} : Finset (Fin 4)), Finsupp.single k 1) = ∑ k ∈ T, Finsupp.single k 1
          · left; exact (finset_eq_of_sum_single_eq h1).symm
          · rw [ite_eq_right h1, zero_add] at hT
            by_cases h2 : (∑ k ∈ ({0, 1, 3} : Finset (Fin 4)), Finsupp.single k 1) = ∑ k ∈ T, Finsupp.single k 1
            · right; exact (finset_eq_of_sum_single_eq h2).symm
            · rw [ite_eq_right h2] at hT; exact absurd rfl hT

/-! ## §5. Case H (Hyperbolic) Master Assembly & Global Antipodal-Pair Master Theorem -/

/-- **Case H (Hyperbolic) Master Theorem (`irrClass_of_anti_can_hyp`)**:
Every irreducible, full-support, multi-affine, generically agreeing 3D cube rule in hyperbolic
antipodal normal form `P = eval4Hom Q (antiCanHA s) (antiCanHB s)` with Euler symmetries `V₀` and
`V₀^rev` lies in `IrrClass P`. -/
theorem irrClass_of_anti_can_hyp [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} {Q : MvPolynomial (Fin 4) K}
    {s : Fin 4 → Bool} {c0 d0 : K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hQ : ∀ j : Fin 4, Q.degreeOf j ≤ 1)
    (hP : P = eval4Hom Q (antiCanHA s) (antiCanHB s))
    (hV0 : P ∣ (X 4 * pderiv 4 P + X 5 * pderiv 5 P + X 6 * pderiv 6 P - C c0 * X 7 * pderiv 7 P))
    (hV0_rev : P ∣ (X 1 * pderiv 1 P + X 2 * pderiv 2 P + X 3 * pderiv 3 P - C d0 * X 0 * pderiv 0 P)) :
    IrrClass P := by
  have _ : Infinite K := IsAlgClosed.instInfinite
  have h2 : (2 : K) ≠ 0 := by norm_num
  let S_Q : Finset (Finset (Fin 4)) :=
    Finset.univ.filter fun T : Finset (Fin 4) ↦ Q.coeff (∑ k ∈ T, Finsupp.single k 1) ≠ 0
  have hmem_supp : ∀ T ∈ S_Q, antiHypExp s T ∈ P.support := fun T hT ↦ by
    rw [mem_support_iff, hP, coeff_eval4Hom_antiCanH]
    exact (Finset.mem_filter.mp hT).2
  -- Full 4-variable support of `S_Q`:
  have hfull4 : ∀ k : Fin 4, (∃ T ∈ S_Q, k ∈ T) ∧ (∃ T ∈ S_Q, k ∉ T) := by
    intro k
    have hP_sum : P = ∑ T ∈ S_Q, monomial (antiHypExp s T) (Q.coeff (∑ j ∈ T, Finsupp.single j 1)) := by
      rw [hP, eval4Hom_antiCanH_eq_sum]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun T _ hT ↦ ?_).symm
      have hc0 : Q.coeff (∑ j ∈ T, Finsupp.single j 1) = 0 := by simpa [S_Q] using hT
      rw [hc0, monomial_zero]
    constructor
    · by_contra hno; push Not at hno
      have hnot : (antiPair k).1 ∉ P.vars := by
        rw [hP_sum]; intro hm
        obtain ⟨T, hT, hmT⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hm)
        obtain ⟨m, hm1, hm2⟩ := (mem_vars_iff_mem_support _).mp hmT
        rw [Finset.mem_singleton.mp (support_monomial_subset hm1)] at hm2
        have h0 : antiHypExp s T (antiPair k).1 = 0 := by
          rw [antiHypExp_pair_fst, ite_eq_right (hno T hT)]
        exact Finsupp.mem_support_iff.mp hm2 h0
      exact hnot (by rw [hvars]; exact mem_univ _)
    · by_contra hno; push Not at hno
      have hX_dvd : X (antiPair k).1 ∣ P := by
        rw [hP_sum]
        refine Finset.dvd_sum fun T hT ↦ ?_
        have h1 : antiHypExp s T (antiPair k).1 = 1 := by
          rw [antiHypExp_pair_fst, ite_eq_left (hno T hT)]
        refine ⟨monomial (antiHypExp s T - Finsupp.single (antiPair k).1 1)
          (Q.coeff (∑ j ∈ T, Finsupp.single j 1)), ?_⟩
        rw [X, monomial_mul_monomial, one_mul]
        refine congrArg (fun e ↦ monomial e _) ?_
        ext v; by_cases hv : v = (antiPair k).1
        · subst hv; simp [h1]
        · simp [hv]
      obtain ⟨R, hR⟩ := hX_dvd
      exact not_irred_of_X_mul (antiPair k).1 hirr hvars hR
  -- Obtain the 4 constant-weight Euler relations (`V0`, `V0_rev`, `W1`, `W4`):
  obtain ⟨hW1, hW4⟩ := anti_hyp_W1_W4 hirr hMA hvars hGA hP hV0
  have hwt_V0 : ∃ lam : K, ∀ T ∈ S_Q,
      ((antiHypExp s T 4 : K) + (antiHypExp s T 5 : K) + (antiHypExp s T 6 : K) -
        c0 * (antiHypExp s T 7 : K)) = lam := by
    let w : Fin 8 → K := ![0, 0, 0, 0, 1, 1, 1, -c0]
    have hdvd : P ∣ ∑ v : Fin 8, C (w v) * X v * pderiv v P := by
      convert hV0 using 1
      rw [Fin.sum_univ_eight]
      simp only [w, Matrix.cons_val, map_zero, map_one, map_neg, zero_mul, one_mul, zero_add]
      ring
    obtain ⟨lam, hlam⟩ := euler_dvd_const_weight hirr.ne_zero w hdvd
    refine ⟨lam, fun T hT ↦ ?_⟩
    have h := hlam _ (hmem_supp T hT)
    rw [Fin.sum_univ_eight] at h
    simp only [w, Matrix.cons_val, mul_zero, mul_one, mul_neg, zero_add] at h
    linear_combination h
  have hwt_V0r : ∃ lam : K, ∀ T ∈ S_Q,
      ((antiHypExp s T 1 : K) + (antiHypExp s T 2 : K) + (antiHypExp s T 3 : K) -
        d0 * (antiHypExp s T 0 : K)) = lam := by
    let w : Fin 8 → K := ![-d0, 1, 1, 1, 0, 0, 0, 0]
    have hdvd : P ∣ ∑ v : Fin 8, C (w v) * X v * pderiv v P := by
      convert hV0_rev using 1
      rw [Fin.sum_univ_eight]
      simp only [w, Matrix.cons_val, map_zero, map_one, map_neg, zero_mul, one_mul, add_zero]
      ring
    obtain ⟨lam, hlam⟩ := euler_dvd_const_weight hirr.ne_zero w hdvd
    refine ⟨lam, fun T hT ↦ ?_⟩
    have h := hlam _ (hmem_supp T hT)
    rw [Fin.sum_univ_eight] at h
    simp only [w, Matrix.cons_val, mul_zero, mul_one, mul_neg, add_zero] at h
    linear_combination h
  have hwt_W1 : ∃ lam : K, ∀ T ∈ S_Q,
      (-sSign (s 1) * ((antiHypExp s T 2 : K) + (antiHypExp s T 3 : K)) +
        sSign (s 1) * c0 * (antiHypExp s T 6 : K) - sSign (s 0) * (antiHypExp s T 7 : K)) = lam := by
    let w : Fin 8 → K := ![0, 0, -sSign (s 1), -sSign (s 1), 0, 0, sSign (s 1) * c0, -sSign (s 0)]
    have hdvd : P ∣ ∑ v : Fin 8, C (w v) * X v * pderiv v P := by
      convert hW1 using 1
      rw [Fin.sum_univ_eight]
      simp only [w, Matrix.cons_val, map_zero, map_neg, zero_mul, zero_add, add_zero]
      ring
    obtain ⟨lam, hlam⟩ := euler_dvd_const_weight hirr.ne_zero w hdvd
    refine ⟨lam, fun T hT ↦ ?_⟩
    have h := hlam _ (hmem_supp T hT)
    rw [Fin.sum_univ_eight] at h
    simp only [w, Matrix.cons_val, mul_zero, zero_add, add_zero] at h
    linear_combination h
  have hwt_W4 : ∃ lam : K, ∀ T ∈ S_Q,
      (-sSign (s 3) * ((antiHypExp s T 1 : K) + (antiHypExp s T 2 : K)) +
        sSign (s 3) * c0 * (antiHypExp s T 4 : K) - sSign (s 0) * (antiHypExp s T 7 : K)) = lam := by
    let w : Fin 8 → K := ![0, -sSign (s 3), -sSign (s 3), 0, sSign (s 3) * c0, 0, 0, -sSign (s 0)]
    have hdvd : P ∣ ∑ v : Fin 8, C (w v) * X v * pderiv v P := by
      convert hW4 using 1
      rw [Fin.sum_univ_eight]
      simp only [w, Matrix.cons_val, map_zero, map_neg, zero_mul, zero_add, add_zero]
      ring
    obtain ⟨lam, hlam⟩ := euler_dvd_const_weight hirr.ne_zero w hdvd
    refine ⟨lam, fun T hT ↦ ?_⟩
    have h := hlam _ (hmem_supp T hT)
    rw [Fin.sum_univ_eight] at h
    simp only [w, Matrix.cons_val, mul_zero, zero_add, add_zero] at h
    linear_combination h
  obtain ⟨lam0, hlam0⟩ := hwt_V0
  obtain ⟨lam0r, hlam0r⟩ := hwt_V0r
  obtain ⟨lam1, hlam1⟩ := hwt_W1
  obtain ⟨lam4, hlam4⟩ := hwt_W4
  -- Deduce `c0, d0 ∈ {-3, -2, -1, 0, 1, 2, 3}` (as integers cast to `K`)!
  obtain ⟨T1, hT1, h0in1⟩ := (hfull4 0).1
  obtain ⟨T2, hT2, h0not2⟩ := (hfull4 0).2
  have hexp_le1 : ∀ (T : Finset (Fin 4)) (v : Fin 8), antiHypExp s T v ≤ 1 := fun T v ↦ by
    fin_cases v
    · simp only [antiHypExp_apply]; split_ifs <;> omega
    · simp only [antiHypExp_apply]; split_ifs <;> omega
    · simp only [antiHypExp_apply]; split_ifs <;> omega
    · simp only [antiHypExp_apply]; split_ifs <;> omega
    · simp only [antiHypExp_apply]; cases s 3 <;> split_ifs <;> omega
    · simp only [antiHypExp_apply]; cases s 2 <;> split_ifs <;> omega
    · simp only [antiHypExp_apply]; cases s 1 <;> split_ifs <;> omega
    · simp only [antiHypExp_apply]; cases s 0 <;> split_ifs <;> omega
  have hc0_int : ∃ c0i : Fin 7, c0 = (((c0i.val : ℤ) - 3 : ℤ) : K) := by
    have ha := hlam0 T1 hT1; have hb := hlam0 T2 hT2
    have hdiff : ((antiHypExp s T1 4 : K) + (antiHypExp s T1 5 : K) + (antiHypExp s T1 6 : K)) -
        ((antiHypExp s T2 4 : K) + (antiHypExp s T2 5 : K) + (antiHypExp s T2 6 : K)) =
        c0 * ((antiHypExp s T1 7 : K) - (antiHypExp s T2 7 : K)) := by linear_combination ha - hb
    have h7_1 : antiHypExp s T1 7 = if s 0 then 1 else 0 := by simp [antiHypExp_apply, h0in1]
    have h7_2 : antiHypExp s T2 7 = if s 0 then 0 else 1 := by simp [antiHypExp_apply, h0not2]
    let n1 : ℕ := antiHypExp s T1 4 + antiHypExp s T1 5 + antiHypExp s T1 6
    let n2 : ℕ := antiHypExp s T2 4 + antiHypExp s T2 5 + antiHypExp s T2 6
    have hn1 : n1 ≤ 3 := by dsimp only [n1]; have := hexp_le1 T1 4; have := hexp_le1 T1 5; have := hexp_le1 T1 6; omega
    have hn2 : n2 ≤ 3 := by dsimp only [n2]; have := hexp_le1 T2 4; have := hexp_le1 T2 5; have := hexp_le1 T2 6; omega
    cases hs0 : s 0
    · rw [h7_1, h7_2, hs0] at hdiff; simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, Nat.cast_one] at hdiff
      refine ⟨⟨n2 + 3 - n1, by omega⟩, ?_⟩
      have hcast : ((((n2 + 3 - n1 : ℕ) : ℤ) - 3 : ℤ) : K) = (n2 : K) - (n1 : K) := by
        have : ((n2 + 3 - n1 : ℕ) : ℤ) - 3 = (n2 : ℤ) - (n1 : ℤ) := by omega
        rw [this]; push_cast; ring
      rw [hcast]; dsimp only [n1, n2]; push_cast; linear_combination hdiff
    · rw [h7_1, h7_2, hs0] at hdiff; simp only [↓reduceIte, Nat.cast_zero, Nat.cast_one] at hdiff
      refine ⟨⟨n1 + 3 - n2, by omega⟩, ?_⟩
      have hcast : ((((n1 + 3 - n2 : ℕ) : ℤ) - 3 : ℤ) : K) = (n1 : K) - (n2 : K) := by
        have : ((n1 + 3 - n2 : ℕ) : ℤ) - 3 = (n1 : ℤ) - (n2 : ℤ) := by omega
        rw [this]; push_cast; ring
      rw [hcast]; dsimp only [n1, n2]; push_cast; linear_combination -hdiff
  have hd0_int : ∃ d0i : Fin 7, d0 = (((d0i.val : ℤ) - 3 : ℤ) : K) := by
    have ha := hlam0r T1 hT1; have hb := hlam0r T2 hT2
    have hdiff : ((antiHypExp s T1 1 : K) + (antiHypExp s T1 2 : K) + (antiHypExp s T1 3 : K)) -
        ((antiHypExp s T2 1 : K) + (antiHypExp s T2 2 : K) + (antiHypExp s T2 3 : K)) =
        d0 * ((antiHypExp s T1 0 : K) - (antiHypExp s T2 0 : K)) := by linear_combination ha - hb
    have h0_1 : antiHypExp s T1 0 = 1 := by simp [antiHypExp_apply, h0in1]
    have h0_2 : antiHypExp s T2 0 = 0 := by simp [antiHypExp_apply, h0not2]
    let n1 : ℕ := antiHypExp s T1 1 + antiHypExp s T1 2 + antiHypExp s T1 3
    let n2 : ℕ := antiHypExp s T2 1 + antiHypExp s T2 2 + antiHypExp s T2 3
    have hn1 : n1 ≤ 3 := by dsimp only [n1]; have := hexp_le1 T1 1; have := hexp_le1 T1 2; have := hexp_le1 T1 3; omega
    have hn2 : n2 ≤ 3 := by dsimp only [n2]; have := hexp_le1 T2 1; have := hexp_le1 T2 2; have := hexp_le1 T2 3; omega
    rw [h0_1, h0_2] at hdiff; simp only [Nat.cast_one, Nat.cast_zero] at hdiff
    refine ⟨⟨n1 + 3 - n2, by omega⟩, ?_⟩
    have hcast : ((((n1 + 3 - n2 : ℕ) : ℤ) - 3 : ℤ) : K) = (n1 : K) - (n2 : K) := by
      have : ((n1 + 3 - n2 : ℕ) : ℤ) - 3 = (n1 : ℤ) - (n2 : ℤ) := by omega
      rw [this]; push_cast; ring
    rw [hcast]; dsimp only [n1, n2]; push_cast; linear_combination -hdiff
  obtain ⟨c0i, hc0_eq⟩ := hc0_int
  obtain ⟨d0i, hd0_eq⟩ := hd0_int
  let c0Z : ℤ := (c0i.val : ℤ) - 3
  let d0Z : ℤ := (d0i.val : ℤ) - 3
  -- Bridge `antiHypExp s T v` (cast to `ℤ`) with `deg4B (s 0) (s 1) (s 2) (s 3) (finsetToMask T) v`:
  have hbit_eq : ∀ (T : Finset (Fin 4)) (k : Fin 4),
      bitOf (finsetToMask T) k = if k ∈ T then 1 else 0 := by
    intro T k
    have h1 : ∀ (e : Fin 16) (j : Fin 4), bitOf e j = if j ∈ maskToFinset e then 1 else 0 := by decide
    rw [h1 (finsetToMask T) k, maskToFinset_finsetToMask]
  have hdeg_eq : ∀ (T : Finset (Fin 4)) (v : Fin 8),
      ((antiHypExp s T v : ℕ) : ℤ) = deg4B (s 0) (s 1) (s 2) (s 3) (finsetToMask T) v := fun T v ↦ by
    fin_cases v
    · simp [antiHypExp_apply, deg4B, hbit_eq]
    · simp [antiHypExp_apply, deg4B, hbit_eq]
    · simp [antiHypExp_apply, deg4B, hbit_eq]
    · simp [antiHypExp_apply, deg4B, hbit_eq]
    · simp [antiHypExp_apply, deg4B, hbit_eq]; cases s 3 <;> split_ifs <;> simp
    · simp [antiHypExp_apply, deg4B, hbit_eq]; cases s 2 <;> split_ifs <;> simp
    · simp [antiHypExp_apply, deg4B, hbit_eq]; cases s 1 <;> split_ifs <;> simp
    · simp [antiHypExp_apply, deg4B, hbit_eq]; cases s 0 <;> split_ifs <;> simp
  have hsign_cast : ∀ b : Bool, (signZ b : K) = sSign b := fun b ↦ by cases b <;> simp [signZ, sSign]
  -- Every `T ∈ S_Q` has the same `weightTuple` as `T1`!
  let e0 : Fin 16 := finsetToMask T1
  let w0 := weightTuple (s 0) (s 1) (s 2) (s 3) c0Z d0Z e0
  let M : List (Fin 16) := (List.finRange 16).filter (fun e ↦ weightTuple (s 0) (s 1) (s 2) (s 3) c0Z d0Z e == w0)
  have hSQ_in_M : ∀ T ∈ S_Q, finsetToMask T ∈ M := by
    intro T hT
    rw [List.mem_filter]
    refine ⟨List.mem_finRange _, beq_iff_eq.mpr ?_⟩
    have hcast_eq : ∀ (T' : Finset (Fin 4)) (v : Fin 8),
        (antiHypExp s T' v : K) = ((deg4B (s 0) (s 1) (s 2) (s 3) (finsetToMask T') v : ℤ) : K) := fun T' v ↦ by
      rw [← hdeg_eq]; simp
    have hc0Z_cast : (c0Z : K) = c0 := hc0_eq.symm
    have hd0Z_cast : (d0Z : K) = d0 := hd0_eq.symm
    have he1 : (weightTuple (s 0) (s 1) (s 2) (s 3) c0Z d0Z (finsetToMask T)).1 = w0.1 := by
      apply Int.cast_injective (α := K)
      simp only [weightTuple, w0, e0, Int.cast_sub, Int.cast_add, Int.cast_mul, ← hcast_eq, hc0Z_cast]
      rw [hlam0 T hT, hlam0 T1 hT1]
    have he2 : (weightTuple (s 0) (s 1) (s 2) (s 3) c0Z d0Z (finsetToMask T)).2.1 = w0.2.1 := by
      apply Int.cast_injective (α := K)
      simp only [weightTuple, w0, e0, Int.cast_sub, Int.cast_add, Int.cast_mul, ← hcast_eq, hd0Z_cast]
      rw [hlam0r T hT, hlam0r T1 hT1]
    have he3 : (weightTuple (s 0) (s 1) (s 2) (s 3) c0Z d0Z (finsetToMask T)).2.2.1 = w0.2.2.1 := by
      apply Int.cast_injective (α := K)
      simp only [weightTuple, w0, e0, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg,
        hsign_cast, ← hcast_eq, hc0Z_cast]
      rw [hlam1 T hT, hlam1 T1 hT1]
    have he4 : (weightTuple (s 0) (s 1) (s 2) (s 3) c0Z d0Z (finsetToMask T)).2.2.2 = w0.2.2.2 := by
      apply Int.cast_injective (α := K)
      simp only [weightTuple, w0, e0, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg,
        hsign_cast, ← hcast_eq, hc0Z_cast]
      rw [hlam4 T hT, hlam4 T1 hT1]
    exact Prod.ext he1 (Prod.ext he2 (Prod.ext he3 he4))
  -- `fullSupp` holds for `M` (from `hfull4`):
  have hfullM : ((List.finRange 4).all fun k ↦
      M.any (fun e ↦ bitOf e k == 0) && M.any (fun e ↦ bitOf e k == 1)) = true := by
    rw [List.all_eq_true]
    intro k _
    rw [Bool.and_eq_true, List.any_eq_true, List.any_eq_true]
    obtain ⟨Ta, hTa, hka⟩ := (hfull4 k).1
    obtain ⟨Tb, hTb, hkb⟩ := (hfull4 k).2
    exact ⟨⟨finsetToMask Tb, hSQ_in_M Tb hTb, by simp [hbit_eq, hkb]⟩,
           ⟨finsetToMask Ta, hSQ_in_M Ta hTa, by simp [hbit_eq, hka]⟩⟩
  -- Unpack `fiberClassified_all`!
  have hfc := fiberClassified_all (s 0) (s 1) (s 2) (s 3) c0i d0i e0
  dsimp only [fiberClassified] at hfc
  change (!((List.finRange 4).all fun k ↦
      M.any (fun e ↦ bitOf e k == 0) && M.any (fun e ↦ bitOf e k == 1)) ||
    decide (M.length ≤ 2) ||
    (s 0 && s 1 && s 2 && s 3 && (M.all (fun e ↦ decide (e ∈ ([1, 2, 4, 8] : List (Fin 16)))) ||
      M.all (fun e ↦ decide (e ∈ ([14, 13, 11, 7] : List (Fin 16)))))) ||
    ([AntiForbiddenTag.B10, .B12, .B8, .B7, .B9, .B6, .B4, .B5, .B2, .B11].any fun tag ↦
      (forbiddenSigns tag == (s 0, s 1, s 2, s 3)) &&
        M.all (fun e ↦ decide (e ∈ forbiddenMasksList tag)))) = true at hfc
  rw [hfullM] at hfc
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true, List.all_eq_true, beq_iff_eq] at hfc
  rcases hfc with ((hcardM | ⟨⟨⟨⟨hs0, hs1⟩, hs2⟩, hs3⟩, hdeg1 | hdeg3⟩) | ⟨tag, -, hsign, hmaskM⟩)
  · -- Case 1: `M.length ≤ 2` ⇒ `S_Q.card ≤ 2` ⇒ complementary binomial!
    refine irrClass_of_anti_card_le_two hirr hMA hvars hGA hQ hP ?_
    have hinj : ∀ T1 T2 : Finset (Fin 4), finsetToMask T1 = finsetToMask T2 → T1 = T2 := fun a b h ↦ by
      rw [← maskToFinset_finsetToMask a, ← maskToFinset_finsetToMask b, h]
    calc S_Q.card
        = (S_Q.image finsetToMask).card := (Finset.card_image_of_injective S_Q hinj).symm
      _ ≤ M.toFinset.card := Finset.card_le_card fun e he ↦ by
          obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp he
          exact List.mem_toFinset.mpr (hSQ_in_M T hT)
      _ ≤ M.length := List.toFinset_card_le M
      _ ≤ 2 := hcardM
  · -- Case 2a: `s = (T,T,T,T)` and `M ⊆ [1, 2, 4, 8]` ⇒ `P.totalDegree ≤ 2`!
    have hP_deg2 : P.totalDegree ≤ 2 := by
      rw [hP, eval4Hom_antiCanH_eq_sum]
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun T _ ↦ ?_)
      by_cases hT : T ∈ S_Q
      · have hmem : finsetToMask T ∈ ([1, 2, 4, 8] : List (Fin 16)) := hdeg1 _ (hSQ_in_M T hT)
        have hsum_le : (antiHypExp s T).sum (fun _ k ↦ k) ≤ 2 := by
          have hs_eq : s = ![true, true, true, true] := by
            ext k; fin_cases k <;> simp [hs0, hs1, hs2, hs3]
          rw [hs_eq]
          have hT_card : T.card ≤ 1 := by
            have h1 : ∀ e : Fin 16, e ∈ ([1, 2, 4, 8] : List (Fin 16)) → (maskToFinset e).card ≤ 1 := by decide
            rw [← maskToFinset_finsetToMask T]; exact h1 _ hmem
          rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ rfl), Fin.sum_univ_eight]
          simp only [antiHypExp_apply, Matrix.cons_val, ↓reduceIte]
          have hc : T.card = (if (0 : Fin 4) ∈ T then 1 else 0) + (if (1 : Fin 4) ∈ T then 1 else 0) +
              (if (2 : Fin 4) ∈ T then 1 else 0) + (if (3 : Fin 4) ∈ T then 1 else 0) := by
            have : T.card = ∑ j : Fin 4, if j ∈ T then 1 else 0 := by simp
            rw [this, Fin.sum_univ_four]
          omega
        exact (totalDegree_monomial_le _ _).trans hsum_le
      · have hc0 : Q.coeff (∑ k ∈ T, Finsupp.single k 1) = 0 := by simpa [S_Q] using hT
        rw [hc0, monomial_zero, totalDegree_zero]; exact Nat.zero_le 2
    exact irrClass_of_totalDegree_le_two h2 hirr hMA hP_deg2 hvars hGA
  · -- Case 2b: `s = (T,T,T,T)` and `M ⊆ [14, 13, 11, 7]` ⇒ `(invPull P).totalDegree ≤ 2`!
    have hP_deg2 : (invPull P).totalDegree ≤ 2 := by
      rw [hP, invPull_eval4Hom_antiCanH, eval4Hom_antiCanH_eq_sum]
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun T _ ↦ ?_)
      have hcoeff : (∑ U : Finset (Fin 4),
          monomial (∑ k ∈ U, Finsupp.single k 1) (Q.coeff (∑ k ∈ Uᶜ, Finsupp.single k 1))).coeff
            (∑ k ∈ T, Finsupp.single k 1) = Q.coeff (∑ k ∈ Tᶜ, Finsupp.single k 1) := by
        rw [coeff_sum, Finset.sum_eq_single T]
        · simp
        · intro U _ hne; rw [coeff_monomial, ite_eq_right]; intro heq; apply hne; ext k
          have hv := congrArg (fun f : Fin 4 →₀ ℕ ↦ f k) heq
          simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole, Finset.filter_eq'] at hv
          by_cases h1 : k ∈ U <;> by_cases h2 : k ∈ T <;> simp [h1, h2] at hv ⊢
        · intro h; exact absurd (mem_univ T) h
      rw [hcoeff]
      by_cases hTc : Tᶜ ∈ S_Q
      · have hmem : finsetToMask Tᶜ ∈ ([14, 13, 11, 7] : List (Fin 16)) := hdeg3 _ (hSQ_in_M Tᶜ hTc)
        have hsum_le : (antiHypExp s T).sum (fun _ k ↦ k) ≤ 2 := by
          have hs_eq : s = ![true, true, true, true] := by
            ext k; fin_cases k <;> simp [hs0, hs1, hs2, hs3]
          rw [hs_eq]
          have hT_card : T.card ≤ 1 := by
            have h1 : ∀ e : Fin 16, e ∈ ([14, 13, 11, 7] : List (Fin 16)) → (maskToFinset e)ᶜ.card ≤ 1 := by decide
            have := h1 _ hmem; rwa [maskToFinset_finsetToMask, compl_compl] at this
          rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ rfl), Fin.sum_univ_eight]
          simp only [antiHypExp_apply, Matrix.cons_val, ↓reduceIte]
          have hc : T.card = (if (0 : Fin 4) ∈ T then 1 else 0) + (if (1 : Fin 4) ∈ T then 1 else 0) +
              (if (2 : Fin 4) ∈ T then 1 else 0) + (if (3 : Fin 4) ∈ T then 1 else 0) := by
            have : T.card = ∑ j : Fin 4, if j ∈ T then 1 else 0 := by simp
            rw [this, Fin.sum_univ_four]
          omega
        exact (totalDegree_monomial_le _ _).trans hsum_le
      · have hc0 : Q.coeff (∑ k ∈ Tᶜ, Finsupp.single k 1) = 0 := by simpa [S_Q] using hTc
        rw [hc0, monomial_zero, totalDegree_zero]; exact Nat.zero_le 2
    exact irrClass_of_mobius_totalDegree_le_two h2 hirr hMA hvars hGA gdet_inv hP_deg2
  · -- Case 3: one of the 10 forbidden buckets!
    have hsub_mask : ∀ T : Finset (Fin 4),
        Q.coeff (∑ k ∈ T, Finsupp.single k 1) ≠ 0 → finsetToMask T ∈ forbiddenMasks tag := fun T hT ↦
      List.mem_toFinset.mpr (hmaskM _ (hSQ_in_M T (Finset.mem_filter.mpr ⟨mem_univ T, hT⟩)))
    have hQ_sum := eq_sum_of_support_subset_masks hQ hsub_mask
    cases tag
    · -- `B10`: `s = (F,F,F,F)`, masks `[0, 9, 5, 3]`
      have hs_eq : s = ![false, false, false, false] := by
        simp only [forbiddenSigns, Prod.mk.injEq] at hsign
        ext k; fin_cases k <;> simp [← hsign]
      rw [hs_eq] at hP
      have hQ_exp : Q = C (Q.coeff (∑ k ∈ maskToFinset 0, Finsupp.single k 1)) +
          C (Q.coeff (∑ k ∈ maskToFinset 9, Finsupp.single k 1)) * (X 0 * X 3) +
          C (Q.coeff (∑ k ∈ maskToFinset 5, Finsupp.single k 1)) * (X 0 * X 2) +
          C (Q.coeff (∑ k ∈ maskToFinset 3, Finsupp.single k 1)) * (X 0 * X 1) := by
        have hM : forbiddenMasks .B10 = {0, 9, 5, 3} := by decide
        have h0 : ∏ k ∈ maskToFinset (0 : Fin 16), (X k : MvPolynomial (Fin 4) K) = 1 := by
          rw [show maskToFinset (0 : Fin 16) = ∅ from by decide]; simp
        have h9 : ∏ k ∈ maskToFinset (9 : Fin 16), (X k : MvPolynomial (Fin 4) K) = X 0 * X 3 := by
          rw [show maskToFinset (9 : Fin 16) = {0, 3} from by decide]; simp
        have h5 : ∏ k ∈ maskToFinset (5 : Fin 16), (X k : MvPolynomial (Fin 4) K) = X 0 * X 2 := by
          rw [show maskToFinset (5 : Fin 16) = {0, 2} from by decide]; simp
        have h3 : ∏ k ∈ maskToFinset (3 : Fin 16), (X k : MvPolynomial (Fin 4) K) = X 0 * X 1 := by
          rw [show maskToFinset (3 : Fin 16) = {0, 1} from by decide]; simp
        conv_lhs => rw [hQ_sum, hM]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
          or_self, not_false_eq_true, Finset.sum_singleton, h0, h9, h5, h3, mul_one]
        ring
      rw [hQ_exp] at hP
      exact False.elim (kill_B10 hirr hMA hvars hGA hP)
    · -- `B12`: `invPull` maps `B12` to `B10`!
      have hs_eq : s = ![false, false, false, false] := by
        simp only [forbiddenSigns, Prod.mk.injEq] at hsign
        ext k; fin_cases k <;> simp [← hsign]
      rw [hs_eq] at hP
      obtain ⟨hi, hm, hv, hg, -⟩ := invPull_hyp hirr hMA hvars hGA
      have hinvP : invPull P = eval4Hom
          (C (Q.coeff (∑ k ∈ maskToFinset 15, Finsupp.single k 1)) +
           C (Q.coeff (∑ k ∈ maskToFinset 6, Finsupp.single k 1)) * (X 0 * X 3) +
           C (Q.coeff (∑ k ∈ maskToFinset 10, Finsupp.single k 1)) * (X 0 * X 2) +
           C (Q.coeff (∑ k ∈ maskToFinset 12, Finsupp.single k 1)) * (X 0 * X 1))
          (antiCanHA ![false, false, false, false]) (antiCanHB ![false, false, false, false]) := by
        conv_lhs => rw [hP, hQ_sum, invPull_sum_masks]
        congr 1
        have hM : forbiddenMasks .B12 = {12, 10, 6, 15} := by decide
        have h12 : ∏ k ∈ (maskToFinset (12 : Fin 16))ᶜ, (X k : MvPolynomial (Fin 4) K) = X 0 * X 1 := by
          rw [show (maskToFinset (12 : Fin 16))ᶜ = {0, 1} from by decide]; simp
        have h10 : ∏ k ∈ (maskToFinset (10 : Fin 16))ᶜ, (X k : MvPolynomial (Fin 4) K) = X 0 * X 2 := by
          rw [show (maskToFinset (10 : Fin 16))ᶜ = {0, 2} from by decide]; simp
        have h6 : ∏ k ∈ (maskToFinset (6 : Fin 16))ᶜ, (X k : MvPolynomial (Fin 4) K) = X 0 * X 3 := by
          rw [show (maskToFinset (6 : Fin 16))ᶜ = {0, 3} from by decide]; simp
        have h15 : ∏ k ∈ (maskToFinset (15 : Fin 16))ᶜ, (X k : MvPolynomial (Fin 4) K) = 1 := by
          rw [show (maskToFinset (15 : Fin 16))ᶜ = ∅ from by decide]; simp
        rw [hM]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
          or_self, not_false_eq_true, Finset.sum_singleton, h12, h10, h6, h15, mul_one]
        ring
      exact False.elim (kill_B10 hi hm hv hg hinvP)
    · -- `B8`: `s = (F,T,F,T)`, masks `[12, 6, 9, 3]`
      have hs_eq : s = ![false, true, false, true] := by
        simp only [forbiddenSigns, Prod.mk.injEq] at hsign
        ext k; fin_cases k <;> simp [← hsign]
      rw [hs_eq] at hP
      have hQ_exp : Q = C (Q.coeff (∑ k ∈ maskToFinset 12, Finsupp.single k 1)) * (X 2 * X 3) +
          C (Q.coeff (∑ k ∈ maskToFinset 6, Finsupp.single k 1)) * (X 1 * X 2) +
          C (Q.coeff (∑ k ∈ maskToFinset 9, Finsupp.single k 1)) * (X 0 * X 3) +
          C (Q.coeff (∑ k ∈ maskToFinset 3, Finsupp.single k 1)) * (X 0 * X 1) := by
        have hM : forbiddenMasks .B8 = {12, 6, 9, 3} := by decide
        have h12 : ∏ k ∈ maskToFinset (12 : Fin 16), (X k : MvPolynomial (Fin 4) K) = X 2 * X 3 := by
          rw [show maskToFinset (12 : Fin 16) = {2, 3} from by decide]; simp
        have h6 : ∏ k ∈ maskToFinset (6 : Fin 16), (X k : MvPolynomial (Fin 4) K) = X 1 * X 2 := by
          rw [show maskToFinset (6 : Fin 16) = {1, 2} from by decide]; simp
        have h9 : ∏ k ∈ maskToFinset (9 : Fin 16), (X k : MvPolynomial (Fin 4) K) = X 0 * X 3 := by
          rw [show maskToFinset (9 : Fin 16) = {0, 3} from by decide]; simp
        have h3 : ∏ k ∈ maskToFinset (3 : Fin 16), (X k : MvPolynomial (Fin 4) K) = X 0 * X 1 := by
          rw [show maskToFinset (3 : Fin 16) = {0, 1} from by decide]; simp
        conv_lhs => rw [hQ_sum, hM]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
          or_self, not_false_eq_true, Finset.sum_singleton, h12, h6, h9, h3]
        ring
      rw [hQ_exp] at hP
      exact kill_B8 hirr hMA hvars hGA hP
    · -- `B7`: `s = (F,T,T,F)`, masks `[12, 10, 5, 3]`
      have hs_eq : s = ![false, true, true, false] := by
        simp only [forbiddenSigns, Prod.mk.injEq] at hsign
        ext k; fin_cases k <;> simp [← hsign]
      rw [hs_eq] at hP
      have hQ_exp : Q = C (Q.coeff (∑ k ∈ maskToFinset 12, Finsupp.single k 1)) * (X 2 * X 3) +
          C (Q.coeff (∑ k ∈ maskToFinset 10, Finsupp.single k 1)) * (X 1 * X 3) +
          C (Q.coeff (∑ k ∈ maskToFinset 5, Finsupp.single k 1)) * (X 0 * X 2) +
          C (Q.coeff (∑ k ∈ maskToFinset 3, Finsupp.single k 1)) * (X 0 * X 1) := by
        have hM : forbiddenMasks .B7 = {12, 10, 5, 3} := by decide
        have h12 : ∏ k ∈ maskToFinset (12 : Fin 16), (X k : MvPolynomial (Fin 4) K) = X 2 * X 3 := by
          rw [show maskToFinset (12 : Fin 16) = {2, 3} from by decide]; simp
        have h10 : ∏ k ∈ maskToFinset (10 : Fin 16), (X k : MvPolynomial (Fin 4) K) = X 1 * X 3 := by
          rw [show maskToFinset (10 : Fin 16) = {1, 3} from by decide]; simp
        have h5 : ∏ k ∈ maskToFinset (5 : Fin 16), (X k : MvPolynomial (Fin 4) K) = X 0 * X 2 := by
          rw [show maskToFinset (5 : Fin 16) = {0, 2} from by decide]; simp
        have h3 : ∏ k ∈ maskToFinset (3 : Fin 16), (X k : MvPolynomial (Fin 4) K) = X 0 * X 1 := by
          rw [show maskToFinset (3 : Fin 16) = {0, 1} from by decide]; simp
        conv_lhs => rw [hQ_sum, hM]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
          or_self, not_false_eq_true, Finset.sum_singleton, h12, h10, h5, h3]
        ring
      rw [hQ_exp] at hP
      exact kill_B7 hirr hMA hvars hGA hP
    · -- `B9`: `rename (gen 2)` maps `B9` to `B7`!
      have hs_eq : s = ![false, false, true, true] := by
        simp only [forbiddenSigns, Prod.mk.injEq] at hsign
        ext k; fin_cases k <;> simp [← hsign]
      rw [hs_eq] at hP
      obtain ⟨hi, hm, hv, hg, hback⟩ := gen2_hyp hirr hMA hvars hGA
      have hgenP : rename (Symmetry.gen 2) P = eval4Hom
          (C (Q.coeff (∑ k ∈ maskToFinset 6, Finsupp.single k 1)) * (X 2 * X 3) +
           C (Q.coeff (∑ k ∈ maskToFinset 10, Finsupp.single k 1)) * (X 1 * X 3) +
           C (Q.coeff (∑ k ∈ maskToFinset 5, Finsupp.single k 1)) * (X 0 * X 2) +
           C (Q.coeff (∑ k ∈ maskToFinset 9, Finsupp.single k 1)) * (X 0 * X 1))
          (antiCanHA ![false, true, true, false]) (antiCanHB ![false, true, true, false]) := by
        conv_lhs => rw [hP, rename_gen2_eval4Hom_antiCanH]
        have hs' : (![false, false, true, true] : Fin 4 → Bool) ∘ swap13 = ![false, true, true, false] := by
          ext k; fin_cases k <;> decide
        rw [hs']; congr 1
        have hM : forbiddenMasks .B9 = {10, 6, 9, 5} := by decide
        have h10 : ∏ k ∈ maskToFinset (10 : Fin 16), (X k : MvPolynomial (Fin 4) K) = X 1 * X 3 := by
          rw [show maskToFinset (10 : Fin 16) = {1, 3} from by decide]; simp
        have h6 : ∏ k ∈ maskToFinset (6 : Fin 16), (X k : MvPolynomial (Fin 4) K) = X 1 * X 2 := by
          rw [show maskToFinset (6 : Fin 16) = {1, 2} from by decide]; simp
        have h9 : ∏ k ∈ maskToFinset (9 : Fin 16), (X k : MvPolynomial (Fin 4) K) = X 0 * X 3 := by
          rw [show maskToFinset (9 : Fin 16) = {0, 3} from by decide]; simp
        have h5 : ∏ k ∈ maskToFinset (5 : Fin 16), (X k : MvPolynomial (Fin 4) K) = X 0 * X 2 := by
          rw [show maskToFinset (5 : Fin 16) = {0, 2} from by decide]; simp
        conv_lhs => rw [hQ_sum, hM]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
          or_self, not_false_eq_true, Finset.sum_singleton, h10, h6, h9, h5,
          map_add, map_mul, rename_C, rename_X]
        have s0 : swap13 0 = 0 := by decide
        have s1 : swap13 1 = 3 := by decide
        have s2 : swap13 2 = 2 := by decide
        have s3 : swap13 3 = 1 := by decide
        rw [s0, s1, s2, s3]; ring
      exact hback (kill_B7 hi hm hv hg hgenP)
    · -- `B6`: `s = (T,F,F,T)`, masks `[4, 2, 13, 11]`
      have hs_eq : s = ![true, false, false, true] := by
        simp only [forbiddenSigns, Prod.mk.injEq] at hsign
        ext k; fin_cases k <;> simp [← hsign]
      rw [hs_eq] at hP
      have hQ_exp : Q = C (Q.coeff (∑ k ∈ maskToFinset 4, Finsupp.single k 1)) * X 2 +
          C (Q.coeff (∑ k ∈ maskToFinset 2, Finsupp.single k 1)) * X 1 +
          C (Q.coeff (∑ k ∈ maskToFinset 13, Finsupp.single k 1)) * (X 0 * X 2 * X 3) +
          C (Q.coeff (∑ k ∈ maskToFinset 11, Finsupp.single k 1)) * (X 0 * X 1 * X 3) := by
        have hM : forbiddenMasks .B6 = {4, 2, 13, 11} := by decide
        have h4 : ∏ k ∈ maskToFinset (4 : Fin 16), (X k : MvPolynomial (Fin 4) K) = X 2 := by
          rw [show maskToFinset (4 : Fin 16) = {2} from by decide]; simp
        have h2 : ∏ k ∈ maskToFinset (2 : Fin 16), (X k : MvPolynomial (Fin 4) K) = X 1 := by
          rw [show maskToFinset (2 : Fin 16) = {1} from by decide]; simp
        have h13 : ∏ k ∈ maskToFinset (13 : Fin 16), (X k : MvPolynomial (Fin 4) K) = X 0 * X 2 * X 3 := by
          rw [show maskToFinset (13 : Fin 16) = {0, 2, 3} from by decide]; simp [mul_assoc]
        have h11 : ∏ k ∈ maskToFinset (11 : Fin 16), (X k : MvPolynomial (Fin 4) K) = X 0 * X 1 * X 3 := by
          rw [show maskToFinset (11 : Fin 16) = {0, 1, 3} from by decide]; simp [mul_assoc]
        conv_lhs => rw [hQ_sum, hM]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
          or_self, not_false_eq_true, Finset.sum_singleton, h4, h2, h13, h11]
        ring
      rw [hQ_exp] at hP
      exact kill_B6 hirr hMA hvars hGA hP
    · -- `B4`: `rename (gen 2)` maps `B4` to `B6`!
      have hs_eq : s = ![true, true, false, false] := by
        simp only [forbiddenSigns, Prod.mk.injEq] at hsign
        ext k; fin_cases k <;> simp [← hsign]
      rw [hs_eq] at hP
      obtain ⟨hi, hm, hv, hg, hback⟩ := gen2_hyp hirr hMA hvars hGA
      have hgenP : rename (Symmetry.gen 2) P = eval4Hom
          (C (Q.coeff (∑ k ∈ maskToFinset 4, Finsupp.single k 1)) * X 2 +
           C (Q.coeff (∑ k ∈ maskToFinset 8, Finsupp.single k 1)) * X 1 +
           C (Q.coeff (∑ k ∈ maskToFinset 7, Finsupp.single k 1)) * (X 0 * X 2 * X 3) +
           C (Q.coeff (∑ k ∈ maskToFinset 11, Finsupp.single k 1)) * (X 0 * X 1 * X 3))
          (antiCanHA ![true, false, false, true]) (antiCanHB ![true, false, false, true]) := by
        conv_lhs => rw [hP, rename_gen2_eval4Hom_antiCanH]
        have hs' : (![true, true, false, false] : Fin 4 → Bool) ∘ swap13 = ![true, false, false, true] := by
          ext k; fin_cases k <;> decide
        rw [hs']; congr 1
        have hM : forbiddenMasks .B4 = {8, 4, 11, 7} := by decide
        have h8 : ∏ k ∈ maskToFinset (8 : Fin 16), (X k : MvPolynomial (Fin 4) K) = X 3 := by
          rw [show maskToFinset (8 : Fin 16) = {3} from by decide]; simp
        have h4 : ∏ k ∈ maskToFinset (4 : Fin 16), (X k : MvPolynomial (Fin 4) K) = X 2 := by
          rw [show maskToFinset (4 : Fin 16) = {2} from by decide]; simp
        have h11 : ∏ k ∈ maskToFinset (11 : Fin 16), (X k : MvPolynomial (Fin 4) K) = X 0 * X 1 * X 3 := by
          rw [show maskToFinset (11 : Fin 16) = {0, 1, 3} from by decide]; simp [mul_assoc]
        have h7 : ∏ k ∈ maskToFinset (7 : Fin 16), (X k : MvPolynomial (Fin 4) K) = X 0 * X 1 * X 2 := by
          rw [show maskToFinset (7 : Fin 16) = {0, 1, 2} from by decide]; simp [mul_assoc]
        conv_lhs => rw [hQ_sum, hM]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
          or_self, not_false_eq_true, Finset.sum_singleton, h8, h4, h11, h7,
          map_add, map_mul, rename_C, rename_X]
        have s0 : swap13 0 = 0 := by decide
        have s1 : swap13 1 = 3 := by decide
        have s2 : swap13 2 = 2 := by decide
        have s3 : swap13 3 = 1 := by decide
        rw [s0, s1, s2, s3]; ring
      exact hback (kill_B6 hi hm hv hg hgenP)
    · -- `B5`: `s = (T,F,T,F)`, masks `[8, 2, 13, 7]`
      have hs_eq : s = ![true, false, true, false] := by
        simp only [forbiddenSigns, Prod.mk.injEq] at hsign
        ext k; fin_cases k <;> simp [← hsign]
      rw [hs_eq] at hP
      have hQ_exp : Q = C (Q.coeff (∑ k ∈ maskToFinset 8, Finsupp.single k 1)) * X 3 +
          C (Q.coeff (∑ k ∈ maskToFinset 2, Finsupp.single k 1)) * X 1 +
          C (Q.coeff (∑ k ∈ maskToFinset 13, Finsupp.single k 1)) * (X 0 * X 2 * X 3) +
          C (Q.coeff (∑ k ∈ maskToFinset 7, Finsupp.single k 1)) * (X 0 * X 1 * X 2) := by
        have hM : forbiddenMasks .B5 = {8, 2, 13, 7} := by decide
        have h8 : ∏ k ∈ maskToFinset (8 : Fin 16), (X k : MvPolynomial (Fin 4) K) = X 3 := by
          rw [show maskToFinset (8 : Fin 16) = {3} from by decide]; simp
        have h2 : ∏ k ∈ maskToFinset (2 : Fin 16), (X k : MvPolynomial (Fin 4) K) = X 1 := by
          rw [show maskToFinset (2 : Fin 16) = {1} from by decide]; simp
        have h13 : ∏ k ∈ maskToFinset (13 : Fin 16), (X k : MvPolynomial (Fin 4) K) = X 0 * X 2 * X 3 := by
          rw [show maskToFinset (13 : Fin 16) = {0, 2, 3} from by decide]; simp [mul_assoc]
        have h7 : ∏ k ∈ maskToFinset (7 : Fin 16), (X k : MvPolynomial (Fin 4) K) = X 0 * X 1 * X 2 := by
          rw [show maskToFinset (7 : Fin 16) = {0, 1, 2} from by decide]; simp [mul_assoc]
        conv_lhs => rw [hQ_sum, hM]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
          or_self, not_false_eq_true, Finset.sum_singleton, h8, h2, h13, h7]
        ring
      rw [hQ_exp] at hP
      exact kill_B5 hirr hMA hvars hGA hP
    · -- `B2`: `s = (T,T,T,T)`, masks `[12, 10, 6, 9, 5, 3]`
      have hs_eq : s = ![true, true, true, true] := by
        simp only [forbiddenSigns, Prod.mk.injEq] at hsign
        ext k; fin_cases k <;> simp [← hsign]
      rw [hs_eq] at hP
      have hQ_exp : Q =
          C (Q.coeff (∑ k ∈ maskToFinset 12, Finsupp.single k 1)) * (X 2 * X 3) +
          C (Q.coeff (∑ k ∈ maskToFinset 10, Finsupp.single k 1)) * (X 1 * X 3) +
          C (Q.coeff (∑ k ∈ maskToFinset 6, Finsupp.single k 1)) * (X 1 * X 2) +
          C (Q.coeff (∑ k ∈ maskToFinset 9, Finsupp.single k 1)) * (X 0 * X 3) +
          C (Q.coeff (∑ k ∈ maskToFinset 5, Finsupp.single k 1)) * (X 0 * X 2) +
          C (Q.coeff (∑ k ∈ maskToFinset 3, Finsupp.single k 1)) * (X 0 * X 1) := by
        have hM : forbiddenMasks .B2 = {12, 10, 6, 9, 5, 3} := by decide
        have h12 : ∏ k ∈ maskToFinset (12 : Fin 16), (X k : MvPolynomial (Fin 4) K) = X 2 * X 3 := by
          rw [show maskToFinset (12 : Fin 16) = {2, 3} from by decide]; simp
        have h10 : ∏ k ∈ maskToFinset (10 : Fin 16), (X k : MvPolynomial (Fin 4) K) = X 1 * X 3 := by
          rw [show maskToFinset (10 : Fin 16) = {1, 3} from by decide]; simp
        have h6 : ∏ k ∈ maskToFinset (6 : Fin 16), (X k : MvPolynomial (Fin 4) K) = X 1 * X 2 := by
          rw [show maskToFinset (6 : Fin 16) = {1, 2} from by decide]; simp
        have h9 : ∏ k ∈ maskToFinset (9 : Fin 16), (X k : MvPolynomial (Fin 4) K) = X 0 * X 3 := by
          rw [show maskToFinset (9 : Fin 16) = {0, 3} from by decide]; simp
        have h5 : ∏ k ∈ maskToFinset (5 : Fin 16), (X k : MvPolynomial (Fin 4) K) = X 0 * X 2 := by
          rw [show maskToFinset (5 : Fin 16) = {0, 2} from by decide]; simp
        have h3 : ∏ k ∈ maskToFinset (3 : Fin 16), (X k : MvPolynomial (Fin 4) K) = X 0 * X 1 := by
          rw [show maskToFinset (3 : Fin 16) = {0, 1} from by decide]; simp
        conv_lhs => rw [hQ_sum, hM]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
          or_self, not_false_eq_true, Finset.sum_singleton, h12, h10, h6, h9, h5, h3]
        ring
      rw [hQ_exp] at hP
      exact kill_B2 hirr hMA hvars hGA hP
    · -- `B11`: `s = (F,F,F,F)`, masks `[8, 4, 2, 13, 11, 7]`
      have hs_eq : s = ![false, false, false, false] := by
        simp only [forbiddenSigns, Prod.mk.injEq] at hsign
        ext k; fin_cases k <;> simp [← hsign]
      rw [hs_eq] at hP
      have hQ_exp : Q =
          C (Q.coeff (∑ k ∈ maskToFinset 8, Finsupp.single k 1)) * X 3 +
          C (Q.coeff (∑ k ∈ maskToFinset 4, Finsupp.single k 1)) * X 2 +
          C (Q.coeff (∑ k ∈ maskToFinset 2, Finsupp.single k 1)) * X 1 +
          C (Q.coeff (∑ k ∈ maskToFinset 13, Finsupp.single k 1)) * (X 0 * X 2 * X 3) +
          C (Q.coeff (∑ k ∈ maskToFinset 11, Finsupp.single k 1)) * (X 0 * X 1 * X 3) +
          C (Q.coeff (∑ k ∈ maskToFinset 7, Finsupp.single k 1)) * (X 0 * X 1 * X 2) := by
        have hM : forbiddenMasks .B11 = {8, 4, 2, 13, 11, 7} := by decide
        have h8 : ∏ k ∈ maskToFinset (8 : Fin 16), (X k : MvPolynomial (Fin 4) K) = X 3 := by
          rw [show maskToFinset (8 : Fin 16) = {3} from by decide]; simp
        have h4 : ∏ k ∈ maskToFinset (4 : Fin 16), (X k : MvPolynomial (Fin 4) K) = X 2 := by
          rw [show maskToFinset (4 : Fin 16) = {2} from by decide]; simp
        have h2 : ∏ k ∈ maskToFinset (2 : Fin 16), (X k : MvPolynomial (Fin 4) K) = X 1 := by
          rw [show maskToFinset (2 : Fin 16) = {1} from by decide]; simp
        have h13 : ∏ k ∈ maskToFinset (13 : Fin 16), (X k : MvPolynomial (Fin 4) K) = X 0 * X 2 * X 3 := by
          rw [show maskToFinset (13 : Fin 16) = {0, 2, 3} from by decide]; simp [mul_assoc]
        have h11 : ∏ k ∈ maskToFinset (11 : Fin 16), (X k : MvPolynomial (Fin 4) K) = X 0 * X 1 * X 3 := by
          rw [show maskToFinset (11 : Fin 16) = {0, 1, 3} from by decide]; simp [mul_assoc]
        have h7 : ∏ k ∈ maskToFinset (7 : Fin 16), (X k : MvPolynomial (Fin 4) K) = X 0 * X 1 * X 2 := by
          rw [show maskToFinset (7 : Fin 16) = {0, 1, 2} from by decide]; simp [mul_assoc]
        conv_lhs => rw [hQ_sum, hM]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
          or_self, not_false_eq_true, Finset.sum_singleton, h8, h4, h2, h13, h11, h7]
        ring
      rw [hQ_exp] at hP
      exact kill_B11 hirr hMA hvars hGA hP

/-- **Antipodal-Pair Rank ≤ 2 Master Theorem (`irrClass_of_antipodalPairRankLE2`)**:
Over an algebraically closed field `K` of characteristic `0`, every irreducible, full-support,
multi-affine, generically agreeing 3D cube rule `P ∈ K[X₀, …, X₇]` satisfying
`AntipodalPairRankLE2 P` (the 4 antipodal vertex pairs `(0,7), (1,6), (2,5), (3,4)`) lies in
`IrrClass P`.

Zero jet-tower imports, zero Singular certificates, pure-kernel Lean 4. -/
theorem irrClass_of_antipodalPairRankLE2 [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hanti : AntipodalPairRankLE2 P) :
    IrrClass P := by
  have _ : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨β, Q, hβ, hQ, hcase⟩ := anti_uniform_normal hirr hMA hvars hGA hanti
  let P' := cubePull P (fun _ ↦ β)
  have hirr' : Irreducible P' := irreducible_cubePull_of_det_ne_zero hirr hMA hvars (fun _ ↦ hβ)
  have hMA' : PolyMA P' := polyMA_cubePull P _
  have hvars' : P'.vars = Finset.univ := vars_cubePull_of_det_ne_zero hirr hMA hvars (fun _ ↦ hβ)
  have hGA' : GenericAgree (evalP P') := genericAgree_cubePull_const_of_irrFull hirr hMA hvars hGA hβ
  have hIrr' : IrrClass P' := by
    rcases hcase with ⟨c, c0, _, hP', hV0'⟩ | ⟨s, c0, d0, hP', hV0', hV0r'⟩
    · exact irrClass_of_anti_can_par hirr' hMA' hvars' hGA' hQ hP' hV0'
    · exact irrClass_of_anti_can_hyp hirr' hMA' hvars' hGA' hQ hP' hV0' hV0r'
  exact (irrClass_iff_cubePull_const_of_irrFull hirr hMA hvars hGA hβ).mp hIrr'

end

end IntegrableSystems.CubeType.O2DirectPhase2
