/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotMultiplicativePencil

/-!
# Purity of the surviving output form

The fresh x23 coordinate separates the two opposite high monomials in the
specialized output pencil. This is the linear-independence step in §10.6.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotMultiplicativePure

open Function Finset MvPolynomial O2Direct
open OneSlotNormalized OneSlotAdditiveForm OneSlotAdditiveCube OneSlotMultiplicativeSupport
open OneSlotMultiplicativeLower OneSlotMultiplicativeFrame OneSlotMultiplicativePencil

noncomputable section

variable {K : Type*} [Field K]

/-- The base of upper cube four after x14 = 0. -/
def baseSlice : MvPolynomial (Fin 4) K →ₐ[K] RatF (Fin 11) K :=
  aeval ![toRat (X 4), 0, toRat (X 9), toRat (X 10)]

/-- This base specialization is an injective renaming after setting X1 to zero. -/
theorem baseSlice_eq (F : MvPolynomial (Fin 4) K) :
    baseSlice F = toRat (atBase 7 (evalVarZero 1 F)) := by
  rw [atBase, toRat_rename, evalVarZero, comp_aeval_apply]
  unfold baseSlice
  congr 1
  ext i
  fin_cases i <;> simp [baseOnCube]

/-- Zero in the sliced base means exactly vanishing at X1 = 0. -/
theorem baseSlice_eq_zero {F : MvPolynomial (Fin 4) K} (h : baseSlice F = 0) :
    evalVarZero 1 F = 0 := by
  rw [baseSlice_eq, toRat_eq_zero_iff] at h
  exact atBase_injective 7 (by simpa [atBase] using h)

/-- The sliced base is free of x23. -/
theorem pderivFrac_baseSlice (F : MvPolynomial (Fin 4) K) :
    pderivFrac 8 (baseSlice F) = 0 := by
  rw [baseSlice_eq, pderivFrac_toRat, pderiv_atBase_omitted _ (by decide), toRat_zero]

/-- A genuinely varying rational coordinate is linearly independent of 1 over its constants. -/
theorem linear_separate {a b y : RatF (Fin 11) K}
    (ha : pderivFrac 8 a = 0) (hb : pderivFrac 8 b = 0)
    (hy : pderivFrac 8 y ≠ 0) (h : a * y + b = 0) : a = 0 ∧ b = 0 := by
  have hd := congrArg (pderivFrac 8) h
  simp only [pderivFrac_add, pderivFrac_mul, ha, hb, pderivFrac_zero,
    zero_mul, zero_add, add_zero] at hd
  have ha0 := (mul_eq_zero.mp hd).resolve_right hy
  exact ⟨ha0, by simpa [ha0] using h⟩

/-- Separation of the two opposite monomials needs only the fresh-coordinate derivative. -/
theorem opposite_separate {u v l k y : RatF (Fin 11) K} (b5 b6 : Bool)
    (hu : pderivFrac 8 u = 0) (hv : pderivFrac 8 v = 0)
    (hl : pderivFrac 8 l = 0) (hk : pderivFrac 8 k = 0)
    (hl0 : l ≠ 0) (hk0 : k ≠ 0) (hy : pderivFrac 8 y ≠ 0)
    (h : u * (if b5 then k else 1) * (if b6 then y else 1) +
      v * l * (if !b5 then k else 1) * (if !b6 then y else 1) = 0) : u = 0 ∧ v = 0 := by
  have hlu : pderivFrac 8 (u * k) = 0 := by simp [pderivFrac_mul, hu, hk]
  have hlv : pderivFrac 8 (v * l) = 0 := by simp [pderivFrac_mul, hv, hl]
  have hklv : pderivFrac 8 (v * l * k) = 0 := by simp [pderivFrac_mul, hv, hl, hk]
  cases b5 <;> cases b6
  · simp only [Bool.not_false, Bool.false_eq_true, ite_false, ite_true, mul_one] at h
    obtain ⟨ha, hb⟩ := linear_separate hklv hu hy (by linear_combination h)
    exact ⟨hb, (mul_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right hk0)).resolve_right hl0⟩
  · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, mul_one] at h
    obtain ⟨ha, hb⟩ := linear_separate hu hklv hy h
    exact ⟨ha, (mul_eq_zero.mp ((mul_eq_zero.mp hb).resolve_right hk0)).resolve_right hl0⟩
  · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, mul_one] at h
    obtain ⟨ha, hb⟩ := linear_separate hlv hlu hy (by linear_combination h)
    exact ⟨(mul_eq_zero.mp hb).resolve_right hk0, (mul_eq_zero.mp ha).resolve_right hl0⟩
  · simp only [Bool.not_true, ite_true, Bool.false_eq_true, ite_false, mul_one] at h
    obtain ⟨ha, hb⟩ := linear_separate hlu hlv hy h
    exact ⟨(mul_eq_zero.mp ha).resolve_right hk0, (mul_eq_zero.mp hb).resolve_right hl0⟩

/-- The specialized upper input, keeping the output arbitrary. -/
def point (r : RatF (Fin 4) K) (y t : RatF (Fin 11) K) : Fin 8 → RatF (Fin 11) K :=
  ![toRat (X 4), 0, toRat (X 9), toRat (X 10),
    OneSlotRational.atCube 1 r, OneSlotRational.atCube 2 r, y, t]

/-- Base coefficients in the specialized upper input are evaluated by baseSlice. -/
theorem point_base (r : RatF (Fin 4) K) (y t : RatF (Fin 11) K) (F : MvPolynomial (Fin 4) K) :
    aeval (point r y t) (rename baseSlots F) = baseSlice F := by
  rw [aeval_rename]
  unfold baseSlice
  congr 1
  ext i
  fin_cases i <;> simp [point, baseSlots]

/-- Evaluation of the opposite-corner expression at this input. -/
theorem point_opposite (r : RatF (Fin 4) K) (y t : RatF (Fin 11) K)
    (U1 U0 V1 V0 : MvPolynomial (Fin 4) K) (b5 b6 : Bool) :
    aeval (point r y t) (oppositeRule (coefficient U1 U0) (coefficient V1 V0) b5 b6) =
      (baseSlice U1 * t + baseSlice U0) *
        (if b5 then OneSlotRational.atCube 2 r else 1) * (if b6 then y else 1) +
      (baseSlice V1 * t + baseSlice V0) * OneSlotRational.atCube 1 r *
        (if !b5 then OneSlotRational.atCube 2 r else 1) * (if !b6 then y else 1) := by
  cases b5 <;> cases b6 <;>
    simp only [oppositeRule, coefficient, bitFactor, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ite_false, ite_true, map_add, map_mul, map_one, aeval_X, point_base]
  all_goals simp [point]

/-- If both selected coefficients are nonzero, every base coefficient vanishes at X1 = 0. -/
theorem all_base_slices_zero [Infinite K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) (hframe : Frame P)
    {U1 U0 V1 V0 : MvPolynomial (Fin 4) K} {b5 b6 : Bool}
    (hform : P = oppositeRule (coefficient U1 U0) (coefficient V1 V0) b5 b6)
    (hZ1 : selected U1 V1 b5 ≠ 0) (hZ0 : selected U0 V0 b5 ≠ 0) :
    evalVarZero 1 U1 = 0 ∧ evalVarZero 1 U0 = 0 ∧
      evalVarZero 1 V1 = 0 ∧ evalVarZero 1 V0 = 0 := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  let r := OneSlotRational.ratio (selected U1 V1 b5) (selected U0 V0 b5)
  have hr : r ≠ 0 := div_ne_zero (neg_ne_zero.mpr (toRat_ne_zero_iff.mpr hZ0))
    (toRat_ne_zero_iff.mpr hZ1)
  have hl0 : OneSlotRational.atCube 1 r ≠ 0 :=
    fun he ↦ hr (OneSlotRational.atCube_injective 1 (by simpa using he))
  have hk0 : OneSlotRational.atCube 2 r ≠ 0 :=
    fun he ↦ hr (OneSlotRational.atCube_injective 2 (by simpa using he))
  have hl : pderivFrac 8 (OneSlotRational.atCube 1 r) = 0 :=
    OneSlotRational.pderivFrac_atCube_omitted 1 (by decide) r
  have hk : pderivFrac 8 (OneSlotRational.atCube 2 r) = 0 :=
    OneSlotRational.pderivFrac_atCube_omitted 2 (by decide) r
  have hy : pderivFrac 8 (solCoord P 14) ≠ 0 :=
    pderivFrac_solCoord_lower_ne_zero hirr hMA hvars hreg 3 (s := 4) (by decide)
  have hsep (t : K) :
      baseSlice U1 * algebraMap K (RatF (Fin 11) K) t + baseSlice U0 = 0 ∧
        baseSlice V1 * algebraMap K (RatF (Fin 11) K) t + baseSlice V0 = 0 := by
    have he : aeval (point r (solCoord P 14) (algebraMap K (RatF (Fin 11) K) t)) P = 0 :=
      pencil_eq_zero hirr hMA hvars hGA hframe hform hZ1 _
    conv_lhs at he => arg 2; rw [hform]
    rw [point_opposite] at he
    apply opposite_separate b5 b6 ?_ ?_ hl hk hl0 hk0 hy he
    · simp [pderivFrac_add, pderivFrac_mul, pderivFrac_baseSlice, pderivFrac_C]
    · simp [pderivFrac_add, pderivFrac_mul, pderivFrac_baseSlice, pderivFrac_C]
  have hzero := hsep 0
  have hone := hsep 1
  simp only [map_zero, mul_zero, zero_add] at hzero
  simp only [map_one, mul_one, hzero.1, hzero.2, add_zero] at hone
  exact ⟨baseSlice_eq_zero hone.1, baseSlice_eq_zero hzero.1,
    baseSlice_eq_zero hone.2, baseSlice_eq_zero hzero.2⟩

/-- Base-coordinate zero specialization commutes with the base embedding. -/
theorem evalVarZero_base_one (F : MvPolynomial (Fin 4) K) :
    evalVarZero 1 (rename baseSlots F) = rename baseSlots (evalVarZero 1 F) := by
  simp only [evalVarZero, aeval_rename, comp_aeval_apply]
  congr 1
  ext i
  fin_cases i <;> simp [baseSlots]

/-- Both output coefficients cannot survive in the form selected by X5 = 0. -/
theorem selected_pure [Infinite K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) (hframe : Frame P)
    {U1 U0 V1 V0 : MvPolynomial (Fin 4) K} {b5 b6 : Bool}
    (hform : P = oppositeRule (coefficient U1 U0) (coefficient V1 V0) b5 b6) :
    selected U1 V1 b5 = 0 ∨ selected U0 V0 b5 = 0 := by
  by_contra h
  obtain ⟨hZ1, hZ0⟩ := not_or.mp h
  obtain ⟨hU1, hU0, hV1, hV0⟩ := all_base_slices_zero hirr hMA hvars hGA hframe hform hZ1 hZ0
  have hzero : evalVarZero 1 P = 0 := by
    have hbase (F : MvPolynomial (Fin 4) K) :
        aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 1 0) (rename baseSlots F) =
          rename baseSlots (evalVarZero 1 F) := evalVarZero_base_one F
    rw [hform]
    change aeval (update X 1 0) _ = 0
    simp only [oppositeRule, coefficient, map_add, map_mul, hbase,
      hU1, hU0, hV1, hV0, map_zero, zero_mul, zero_add]
  have hn := irr_root_ne hirr hvars hMA (s := 1) (by decide) (n := 0) (d := 1)
    (by simp) (by simp) (by simp) (by simp) (by simp)
  exact hn (by simp [hzero])

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotMultiplicativePure
