module

public import IntegrableSystems.Classification.O2Direct.ParityRank2Pivot
public import IntegrableSystems.Classification.O2Direct.IrrClassHelpers
public import IntegrableSystems.Classification.CubeTypeGenericAgreeTransport
public import IntegrableSystems.Classification.CubeTypeU0DeclConverse
public import IntegrableSystems.Classification.CubeTypeCornerReversal
public import IntegrableSystems.Classification.CubeTypeParityPencil

/-!
# Unconditional Common Möbius & Corner-Reversal Transport for Irreducible Full-Support GA Rules

Proves directly (with ZERO jet-tower or `ConjS` dependency) that EVERY irreducible, full-support,
multi-affine generically agreeing cube rule `P` over an infinite field is automatically `PoleRich`,
and therefore admits unconditional common Möbius transport (`cubePull P (fun _ ↦ g)` for any
`gdet g ≠ 0`) preserving `Irreducible`, `PolyMA`, `vars = univ`, `GenericAgree`, `U0DeclEquiv`,
`IrrClass`, and `ParityPencilData` (including `IsLowerRank3`).

Also proves `irrClass_revPoly_iff : IrrClass (revPoly P) ↔ IrrClass P` and unconditional algebraic
independence of the reflected 4-cube datum `revCoord P` (`aeval_revCoord_injective`).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Direct

open Function Finset MvPolynomial
open ParityPencil CornerReversal ConjE WeightPropagation RatDominance
open O2ListLevelTwist O2Thm5Statement MixedTwistedPole HomRedFactor

noncomputable section

variable {K : Type*} [Field K]

/-! ## 1. Unconditional algebraic independence of `revCoord P` -/

/-- The 11-tuple of rational functions on the 4-cube corresponding to `CornerReversal.revPt P`:
`![T, y₂₃₄, y₁₃₄, y₁₂₄, y₁₂₃, x₃₄, x₂₄, x₂₃, x₁₄, x₁₃, x₁₂]`. -/
def revCoord (P : MvPolynomial (Fin 8) K) : Fin 11 → RatF (Fin 11) K :=
  ![solCoord P 15, solCoord P 14, solCoord P 13, solCoord P 12, solCoord P 11,
    toRat (X 10), toRat (X 9), toRat (X 8), toRat (X 7), toRat (X 6), toRat (X 5)]

/-- Evaluation of `solCoord P` at a regular agreeing point `z` matches the solved values on the 4-cube. -/
private theorem eval_lower_div [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    {z : Fin 11 → K} (hreg : eval z (regPoly (evalP P)) ≠ 0) (ℓ : Fin 4) :
    eval z (lowerA (evalP P) ℓ) ≠ 0 ∧
      solve (evalP P) ((initialOfCoords z).lowerFace ℓ) =
        eval z (-lowerB (evalP P) ℓ) / eval z (lowerA (evalP P) ℓ) := by
  have hQ := multiAffine_evalP hMA
  have hr := (eightSlopeRegular_iff _).mp ((eval_regPoly_ne_zero_iff hQ z).mp hreg)
  have hA : eval z (lowerA (evalP P) ℓ) ≠ 0 := by
    rw [eval_lowerA hQ z ℓ]; exact hr.1 ℓ
  refine ⟨hA, ?_⟩
  rw [solve, map_neg, eval_lowerB hQ z ℓ, eval_lowerA hQ z ℓ]

private theorem eval_upper_div [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    {z : Fin 11 → K} (hreg : eval z (regPoly (evalP P)) ≠ 0) (i : Fin 4) :
    eval z (upperA (evalP P) i) ≠ 0 ∧
      solve (evalP P) (upFace P i z) =
        eval z (-upperB (evalP P) i) / eval z (upperA (evalP P) i) := by
  have hQ := multiAffine_evalP hMA
  have hr := (eightSlopeRegular_iff _).mp ((eval_regPoly_ne_zero_iff hQ z).mp hreg)
  have hA : eval z (upperA (evalP P) i) ≠ 0 := by
    rw [eval_upperA hQ z i fun k ↦ hr.1 _]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hr.1 _) (hr.2 i)
  refine ⟨hA, ?_⟩
  rw [solve_upperFace_eq hQ z i fun k ↦ hr.1 _, map_neg]

/-- **Unconditional algebraic independence of `revCoord P`**: for every irreducible, full-support,
multi-affine GA rule `P` over an infinite field, `aeval (revCoord P)` is injective!
Proof: directly uses `CornerReversal.rev_regular` and `RatDominance.eq_zero_of_generic_left_inverse`. -/
theorem aeval_revCoord_injective [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) :
    Function.Injective (aeval (revCoord P) : MvPolynomial (Fin 11) K → RatF (Fin 11) K) := by
  rw [injective_iff_map_eq_zero]
  intro Q hQ0
  have hv : ∀ i : Fin 8, i ∈ P.vars := fun i ↦ by rw [hvars]; exact mem_univ i
  have hQ := multiAffine_evalP hMA
  have hQ' := multiAffine_evalP (polyMA_revPoly hMA)
  obtain ⟨hreg, hc1, hc2, hc3⟩ := (genericAgree_iff hQ).mp hGA
  have hdeg : P.degreeOf 7 = 1 := by
    have := hMA 7; have := mem_vars_iff_degreeOf_ne_zero.mp (hv 7); omega
  have hD0 := splitDet_ne_zero hirr hMA hdeg (by decide : (0 : Fin 8) ≠ 7) (hv 0)
  choose Hu hHu hHu' using fun i ↦
    exists_generic_splitDet_upFace hirr hMA (hv 0) (hv 4) (hv 5) (hv 6) (hv 7) i
  set H : MvPolynomial (Fin 11) K :=
    regPoly (evalP P) * (∏ ℓ, rename (lowerCoord ℓ) (splitDet P 0)) * ∏ i, Hu i
  have hH : H ≠ 0 :=
    mul_ne_zero (mul_ne_zero hreg (Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦
      rename_ne_zero_of_injective (lowerCoord_injective ℓ) hD0))
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hHu i)
  have hHreg : ∀ z, eval z H ≠ 0 → eval z (regPoly (evalP P)) ≠ 0 := fun z hz ↦
    left_ne_zero_of_mul (left_ne_zero_of_mul (by simpa only [H, map_mul] using hz))
  have hgood : ∀ z, eval z H ≠ 0 →
      (initialOfCoords (revPt P z)).EightSlopeRegular (evalP (revPoly P)) ∧
      (∀ ℓ, solve (evalP (revPoly P)) ((initialOfCoords (revPt P z)).lowerFace ℓ) =
        z (backIdx ℓ)) ∧
      ∀ i, solve (evalP (revPoly P))
        ((initialOfCoords (revPt P z)).upperFace (evalP (revPoly P)) i) = z 0 := by
    intro z hz
    have hzr := hHreg z hz
    simp only [H, map_mul, map_prod] at hz
    have hzu := right_ne_zero_of_mul hz
    have hzl := right_ne_zero_of_mul (left_ne_zero_of_mul hz)
    have hagree : (initialOfCoords z).Agree (evalP P) := by
      rw [agree_iff_cross_eval hQ hzr, hc1, hc2, hc3, map_zero]; exact ⟨rfl, rfl, rfl⟩
    refine rev_regular hMA ((eval_regPoly_ne_zero_iff hQ z).mp hzr) hagree (fun ℓ ↦ ?_)
      fun i ↦ (hHu' i z (Finset.prod_ne_zero_iff.mp hzu i (mem_univ _))).2
    have := Finset.prod_ne_zero_iff.mp hzl ℓ (mem_univ _)
    rwa [eval_rename_lowerCoord seven_not_mem_vars_splitDet] at this
  have hΦ : ∀ j, IsRatOn {z | eval z H ≠ 0} fun z ↦ revPt P z j := fun j ↦ by
    have hlow := fun ℓ ↦ (isRatOn_solve_lower hMA ℓ).mono (U := {z | eval z H ≠ 0}) hHreg
    have hup := (isRatOn_solve_upper hMA 0).mono (U := {z | eval z H ≠ 0}) hHreg
    fin_cases j <;> first | exact hup | exact hlow _ | exact isRatOn_apply _ _
  have hinv : ∀ i : Fin 11, ∃ G E : MvPolynomial (Fin 11) K, ∀ z, eval z H ≠ 0 →
      eval (revPt P z) E ≠ 0 ∧ eval (revPt P z) G = z i * eval (revPt P z) E := by
    have hlowinv : ∀ ℓ : Fin 4, ∃ G E : MvPolynomial (Fin 11) K, ∀ z, eval z H ≠ 0 →
        eval (revPt P z) E ≠ 0 ∧ eval (revPt P z) G = z (backIdx ℓ) * eval (revPt P z) E := fun ℓ ↦
      ⟨-lowerB (evalP (revPoly P)) ℓ, lowerA (evalP (revPoly P)) ℓ, fun z hz ↦ by
        obtain ⟨hr, hl, -⟩ := hgood z hz
        have hsl := ((eightSlopeRegular_iff _).mp hr).1 ℓ
        rw [eval_lowerA hQ', map_neg, eval_lowerB hQ', ← hl ℓ, solve, div_mul_cancel₀ _ hsl]
        exact ⟨hsl, rfl⟩⟩
    have htopinv : ∃ G E : MvPolynomial (Fin 11) K, ∀ z, eval z H ≠ 0 →
        eval (revPt P z) E ≠ 0 ∧ eval (revPt P z) G = z 0 * eval (revPt P z) E :=
      ⟨-upperB (evalP (revPoly P)) 0, upperA (evalP (revPoly P)) 0, fun z hz ↦ by
        obtain ⟨hr, -, hu⟩ := hgood z hz
        have hr' := (eightSlopeRegular_iff _).mp hr
        have hA : eval (revPt P z) (upperA (evalP (revPoly P)) 0) ≠ 0 := by
          rw [eval_upperA hQ' _ 0 fun k ↦ hr'.1 _]
          exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hr'.1 _) (hr'.2 0)
        refine ⟨hA, ?_⟩
        rw [← hu 0, solve_upperFace_eq hQ' _ 0 fun k ↦ hr'.1 _, map_neg, div_mul_cancel₀ _ hA]⟩
    have hcoord : ∀ i k : Fin 11, (∀ z, revPt P z k = z i) →
        ∃ G E : MvPolynomial (Fin 11) K, ∀ z, eval z H ≠ 0 →
          eval (revPt P z) E ≠ 0 ∧ eval (revPt P z) G = z i * eval (revPt P z) E :=
      fun i k h ↦ ⟨X k, 1, fun z _ ↦ by simp [h z]⟩
    intro i; fin_cases i
    · exact htopinv
    · exact hlowinv 3
    · exact hlowinv 2
    · exact hlowinv 1
    · exact hlowinv 0
    · exact hcoord _ 10 fun _ ↦ rfl
    · exact hcoord _ 9 fun _ ↦ rfl
    · exact hcoord _ 8 fun _ ↦ rfl
    · exact hcoord _ 7 fun _ ↦ rfl
    · exact hcoord _ 6 fun _ ↦ rfl
    · exact hcoord _ 5 fun _ ↦ rfl
  -- Show `eval (revPt P z) Q = 0` on `{eval z H ≠ 0}` from `aeval (revCoord P) Q = 0`!
  let D_all : MvPolynomial (Fin 11) K :=
    upperA (evalP P) 0 * lowerA (evalP P) 0 * lowerA (evalP P) 1 *
      lowerA (evalP P) 2 * lowerA (evalP P) 3
  have hD_eval_ne : ∀ z, eval z H ≠ 0 → eval z D_all ≠ 0 := fun z hz ↦ by
    have hzr := hHreg z hz
    simp only [D_all, map_mul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (eval_upper_div hMA hzr 0).1 (eval_lower_div hMA hzr 0).1)
      (eval_lower_div hMA hzr 1).1) (eval_lower_div hMA hzr 2).1)
      (eval_lower_div hMA hzr 3).1
  -- Clear denominators in `aeval (revCoord P) Q = 0`:
  have hclear : ∃ (N : ℕ) (numQ : MvPolynomial (Fin 11) K),
      aeval (revCoord P) Q = toRat numQ / toRat (D_all ^ N) ∧
      ∀ z, eval z H ≠ 0 → eval z numQ = eval (revPt P z) Q * eval z (D_all ^ N) := by
    clear hQ0
    induction Q using MvPolynomial.induction_on with
    | C a =>
      refine ⟨0, C a, by rw [pow_zero, toRat_one, div_one, aeval_C]; rfl, fun z _ ↦ by simp⟩
    | add p q hp hq =>
      obtain ⟨N1, np, hnp, hep⟩ := hp
      obtain ⟨N2, nq, hnq, heq⟩ := hq
      refine ⟨N1 + N2, np * D_all ^ N2 + nq * D_all ^ N1, ?_, ?_⟩
      · have hD0 : toRat D_all ≠ 0 := toRat_ne_zero_iff.mpr fun h0 ↦ by
          obtain ⟨z0, hz0⟩ := exists_eval_ne_zero_iff.mpr hH
          exact hD_eval_ne z0 hz0 (by rw [h0, map_zero])
        have hD1 : toRat (D_all ^ N1) ≠ 0 := by
          rw [show toRat (D_all ^ N1) = toRat D_all ^ N1 from map_pow _ _ _]; exact pow_ne_zero N1 hD0
        have hD2 : toRat (D_all ^ N2) ≠ 0 := by
          rw [show toRat (D_all ^ N2) = toRat D_all ^ N2 from map_pow _ _ _]; exact pow_ne_zero N2 hD0
        have hD12 : toRat (D_all ^ (N1 + N2)) = toRat (D_all ^ N1) * toRat (D_all ^ N2) := by
          rw [pow_add, toRat_mul]
        rw [map_add, hnp, hnq, toRat_add, toRat_mul, toRat_mul, hD12]
        field_simp [hD1, hD2]
      · intro z hz
        simp only [map_add, map_mul, hep z hz, heq z hz, map_pow, pow_add]; ring
    | mul_X p j ih =>
      obtain ⟨N, np, hnp, hep⟩ := ih
      -- Write `revCoord P j = num_j / den_j` where `den_j` divides `D_all`:
      have hj : ∃ (numJ coJ : MvPolynomial (Fin 11) K),
          revCoord P j = toRat numJ / toRat D_all ∧
          ∀ z, eval z H ≠ 0 → eval z numJ = revPt P z j * eval z D_all := by
        have hD0 : toRat D_all ≠ 0 := toRat_ne_zero_iff.mpr fun h0 ↦ by
          obtain ⟨z0, hz0⟩ := exists_eval_ne_zero_iff.mpr hH
          exact hD_eval_ne z0 hz0 (by rw [h0, map_zero])
        have hU0 : toRat (upperA (evalP P) 0) ≠ 0 := toRat_ne_zero_iff.mpr fun h0 ↦ by
          obtain ⟨z0, hz0⟩ := exists_eval_ne_zero_iff.mpr hH
          exact (eval_upper_div hMA (hHreg z0 hz0) 0).1 (by rw [h0, map_zero])
        have hL : ∀ ℓ : Fin 4, toRat (lowerA (evalP P) ℓ) ≠ 0 := fun ℓ ↦ toRat_ne_zero_iff.mpr fun h0 ↦ by
          obtain ⟨z0, hz0⟩ := exists_eval_ne_zero_iff.mpr hH
          exact (eval_lower_div hMA (hHreg z0 hz0) ℓ).1 (by rw [h0, map_zero])
        have hL0 := hL 0; have hL1 := hL 1; have hL2 := hL 2; have hL3 := hL 3
        fin_cases j
        · refine ⟨-upperB (evalP P) 0 * (lowerA (evalP P) 0 * lowerA (evalP P) 1 * lowerA (evalP P) 2 * lowerA (evalP P) 3), 1, ?_, fun z hz ↦ ?_⟩
          · change -toRat (upperB (evalP P) 0) / toRat (upperA (evalP P) 0) = _
            simp only [D_all, toRat_mul, map_neg]
            field_simp [hU0, hL0, hL1, hL2, hL3]
          · have hu := eval_upper_div hMA (hHreg z hz) 0
            change eval z (-upperB (evalP P) 0 * _) = solve (evalP P) (upFace P 0 z) * eval z D_all
            simp only [hu.2, D_all, map_mul, map_neg]
            field_simp [hu.1]
        · refine ⟨-lowerB (evalP P) 3 * (upperA (evalP P) 0 * lowerA (evalP P) 0 * lowerA (evalP P) 1 * lowerA (evalP P) 2), 1, ?_, fun z hz ↦ ?_⟩
          · change -toRat (lowerB (evalP P) 3) / toRat (lowerA (evalP P) 3) = _
            simp only [D_all, toRat_mul, map_neg]
            field_simp [hU0, hL0, hL1, hL2, hL3]
          · have hl := eval_lower_div hMA (hHreg z hz) 3
            change eval z (-lowerB (evalP P) 3 * _) = solve (evalP P) ((initialOfCoords z).lowerFace 3) * eval z D_all
            simp only [hl.2, D_all, map_mul, map_neg]
            field_simp [hl.1]
        · refine ⟨-lowerB (evalP P) 2 * (upperA (evalP P) 0 * lowerA (evalP P) 0 * lowerA (evalP P) 1 * lowerA (evalP P) 3), 1, ?_, fun z hz ↦ ?_⟩
          · change -toRat (lowerB (evalP P) 2) / toRat (lowerA (evalP P) 2) = _
            simp only [D_all, toRat_mul, map_neg]
            field_simp [hU0, hL0, hL1, hL2, hL3]
          · have hl := eval_lower_div hMA (hHreg z hz) 2
            change eval z (-lowerB (evalP P) 2 * _) = solve (evalP P) ((initialOfCoords z).lowerFace 2) * eval z D_all
            simp only [hl.2, D_all, map_mul, map_neg]
            field_simp [hl.1]
        · refine ⟨-lowerB (evalP P) 1 * (upperA (evalP P) 0 * lowerA (evalP P) 0 * lowerA (evalP P) 2 * lowerA (evalP P) 3), 1, ?_, fun z hz ↦ ?_⟩
          · change -toRat (lowerB (evalP P) 1) / toRat (lowerA (evalP P) 1) = _
            simp only [D_all, toRat_mul, map_neg]
            field_simp [hU0, hL0, hL1, hL2, hL3]
          · have hl := eval_lower_div hMA (hHreg z hz) 1
            change eval z (-lowerB (evalP P) 1 * _) = solve (evalP P) ((initialOfCoords z).lowerFace 1) * eval z D_all
            simp only [hl.2, D_all, map_mul, map_neg]
            field_simp [hl.1]
        · refine ⟨-lowerB (evalP P) 0 * (upperA (evalP P) 0 * lowerA (evalP P) 1 * lowerA (evalP P) 2 * lowerA (evalP P) 3), 1, ?_, fun z hz ↦ ?_⟩
          · change -toRat (lowerB (evalP P) 0) / toRat (lowerA (evalP P) 0) = _
            simp only [D_all, toRat_mul, map_neg]
            field_simp [hU0, hL0, hL1, hL2, hL3]
          · have hl := eval_lower_div hMA (hHreg z hz) 0
            change eval z (-lowerB (evalP P) 0 * _) = solve (evalP P) ((initialOfCoords z).lowerFace 0) * eval z D_all
            simp only [hl.2, D_all, map_mul, map_neg]
            field_simp [hl.1]
        · refine ⟨X 10 * D_all, 1, by simp [revCoord, toRat_mul, mul_div_cancel_right₀ _ hD0], fun z _ ↦ by simp [revPt]⟩
        · refine ⟨X 9 * D_all, 1, by simp [revCoord, toRat_mul, mul_div_cancel_right₀ _ hD0], fun z _ ↦ by simp [revPt]⟩
        · refine ⟨X 8 * D_all, 1, by simp [revCoord, toRat_mul, mul_div_cancel_right₀ _ hD0], fun z _ ↦ by simp [revPt]⟩
        · refine ⟨X 7 * D_all, 1, by simp [revCoord, toRat_mul, mul_div_cancel_right₀ _ hD0], fun z _ ↦ by simp [revPt]⟩
        · refine ⟨X 6 * D_all, 1, by simp [revCoord, toRat_mul, mul_div_cancel_right₀ _ hD0], fun z _ ↦ by simp [revPt]⟩
        · refine ⟨X 5 * D_all, 1, by simp [revCoord, toRat_mul, mul_div_cancel_right₀ _ hD0], fun z _ ↦ by simp [revPt]⟩
      obtain ⟨numJ, -, hnumJ, heJ⟩ := hj
      refine ⟨N + 1, np * numJ, ?_, ?_⟩
      · rw [map_mul, aeval_X, hnp, hnumJ]
        have h1 : toRat (np * numJ) = toRat np * toRat numJ := toRat_mul np numJ
        have h2 : toRat (D_all ^ (N + 1)) = toRat (D_all ^ N) * toRat D_all := by
          rw [pow_succ, toRat_mul]
        rw [h1, h2]; ring
      · intro z hz
        simp only [map_mul, eval_X, hep z hz, heJ z hz, map_pow, pow_succ]; ring
  obtain ⟨N, numQ, hnumQ_rat, hnumQ_eval⟩ := hclear
  have hD_ne : D_all ≠ 0 := fun h0 ↦ by
    obtain ⟨z0, hz0⟩ := exists_eval_ne_zero_iff.mpr hH
    exact hD_eval_ne z0 hz0 (by rw [h0, map_zero])
  have hnumQ0 : numQ = 0 := toRat_injective (by
    rw [hQ0] at hnumQ_rat
    have hDpow : toRat (D_all ^ N) ≠ 0 := toRat_ne_zero_iff.mpr (pow_ne_zero N hD_ne)
    rw [toRat_zero]
    exact (div_eq_zero_iff.mp hnumQ_rat.symm).resolve_right hDpow)
  refine eq_zero_of_generic_left_inverse hH hΦ hinv fun z hz ↦ ?_
  have h1 := hnumQ_eval z hz
  rw [hnumQ0, map_zero] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_right (by rw [map_pow]; exact pow_ne_zero N (hD_eval_ne z hz))

/-! ## 2. Every irreducible full-support GA rule is `PoleRich` -/

/-- No vertex solution `solCoord P v` (`v : Fin 16`) is a constant `c ∈ K` for an irreducible,
full-support, multi-affine GA rule `P`! -/
theorem solCoord_ne_const [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (v : Fin 16) (c : K) :
    solCoord P v ≠ algebraMap K (RatF (Fin 11) K) c := by
  intro h0
  have hinj := aeval_revCoord_injective hirr hMA hvars hGA
  have hX_ne : ∀ i : Fin 11, (X i - C c : MvPolynomial (Fin 11) K) ≠ 0 := fun i h ↦ by
    have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (0 : K))) h
    have e1 := congrArg (MvPolynomial.eval (fun k : Fin 11 ↦ if k = i then (1 : K) else 0)) h
    simp at e0 e1; exact one_ne_zero (by linear_combination e1 + e0)
  have hlo_ne : ∀ ℓ : Fin 4, solCoord P ⟨11 + ℓ.val, by omega⟩ ≠ algebraMap K (RatF (Fin 11) K) c := by
    intro ℓ hℓ
    -- `solCoord P (11 + ℓ)` is `revCoord P (4 - ℓ)`!
    have hidx : ∃ k : Fin 11, revCoord P k = solCoord P ⟨11 + ℓ.val, by omega⟩ := by
      fin_cases ℓ
      · exact ⟨4, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
    obtain ⟨k, hk⟩ := hidx
    apply hX_ne k
    apply hinj
    rw [map_zero, map_sub, aeval_X, aeval_C, hk, hℓ, sub_self]
  have hbase : ∀ i : Fin 11, toRat (X i : MvPolynomial (Fin 11) K) ≠ algebraMap K (RatF (Fin 11) K) c := fun i hi ↦
    hX_ne i (toRat_injective (by
      rw [toRat_sub, toRat_zero, show toRat (C c : MvPolynomial (Fin 11) K) = algebraMap K (RatF (Fin 11) K) c from rfl,
        sub_eq_zero]
      exact hi))
  fin_cases v
  · exact hbase 0 h0
  · exact hbase 1 h0
  · exact hbase 2 h0
  · exact hbase 3 h0
  · exact hbase 4 h0
  · exact hbase 5 h0
  · exact hbase 6 h0
  · exact hbase 7 h0
  · exact hbase 8 h0
  · exact hbase 9 h0
  · exact hbase 10 h0
  · exact hlo_ne 0 h0
  · exact hlo_ne 1 h0
  · exact hlo_ne 2 h0
  · exact hlo_ne 3 h0
  · apply hX_ne 0; apply hinj
    rw [map_zero, map_sub, aeval_X, aeval_C]
    have h15 : revCoord P 0 = solCoord P 15 := rfl
    have h0' : solCoord P 15 = algebraMap K (RatF (Fin 11) K) c := h0
    rw [h15, h0', sub_self]

/-- **Unconditional `PoleRich` theorem**: EVERY irreducible, full-support, multi-affine GA rule `P`
over an infinite field is `PoleRich`! -/
theorem poleRich_of_irred_full_ga [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) : PoleRich (evalP P) := by
  intro S
  have hQ := multiAffine_evalP hMA
  obtain ⟨hreg_ne, hc1, hc2, hc3⟩ := (genericAgree_iff hQ).mp hGA
  have hlo_ne : ∀ (ℓ : Fin 4) (s : K), -lowerB (evalP P) ℓ - C s * lowerA (evalP P) ℓ ≠ 0 := by
    intro ℓ s h0
    have hA_ne : lowerA (evalP P) ℓ ≠ 0 := fun hA0 ↦ by
      obtain ⟨z0, hz0⟩ := exists_eval_ne_zero_iff.mpr hreg_ne
      exact (eval_lower_div hMA hz0 ℓ).1 (by rw [hA0, map_zero])
    apply solCoord_ne_const hirr hMA hvars hGA ⟨11 + ℓ.val, by omega⟩ s
    have h1 := congrArg toRat h0
    simp only [toRat_sub, toRat_mul, toRat_zero, map_neg] at h1
    have hA_rat : toRat (lowerA (evalP P) ℓ) ≠ 0 := toRat_ne_zero_iff.mpr hA_ne
    have hsc : solCoord P ⟨11 + ℓ.val, by omega⟩ = -toRat (lowerB (evalP P) ℓ) / toRat (lowerA (evalP P) ℓ) := by
      fin_cases ℓ <;> rfl
    rw [hsc, div_eq_iff hA_rat]
    change -toRat (lowerB (evalP P) ℓ) = toRat (C s) * toRat (lowerA (evalP P) ℓ)
    linear_combination h1
  have hup_ne : ∀ (u : Fin 4) (s : K), -upperB (evalP P) u - C s * upperA (evalP P) u ≠ 0 := by
    intro u s h0
    have hA_ne : upperA (evalP P) u ≠ 0 := fun hA0 ↦ by
      obtain ⟨z0, hz0⟩ := exists_eval_ne_zero_iff.mpr hreg_ne
      exact (eval_upper_div hMA hz0 u).1 (by rw [hA0, map_zero])
    apply solCoord_ne_const hirr hMA hvars hGA 15 s
    -- Notice `upperB u / upperA u = upperB 0 / upperA 0` by `GenericAgree`!
    have hrat_u : -toRat (upperB (evalP P) u) / toRat (upperA (evalP P) u) = solCoord P 15 := by
      have hcr : crossPoly (evalP P) 0 u = 0 := crossPoly_eq_zero_of_genericAgree hMA hGA 0 u
      have hA0_ne : toRat (upperA (evalP P) 0) ≠ 0 := toRat_ne_zero_iff.mpr fun hA0 ↦ by
        obtain ⟨z0, hz0⟩ := exists_eval_ne_zero_iff.mpr hreg_ne
        exact (eval_upper_div hMA hz0 0).1 (by rw [hA0, map_zero])
      have hAu_ne : toRat (upperA (evalP P) u) ≠ 0 := toRat_ne_zero_iff.mpr hA_ne
      have hcr' : toRat (upperB (evalP P) 0) * toRat (upperA (evalP P) u) -
          toRat (upperB (evalP P) u) * toRat (upperA (evalP P) 0) = 0 := by
        simpa only [crossPoly, toRat_sub, toRat_mul, toRat_zero] using congrArg toRat hcr
      change _ = -toRat (upperB (evalP P) 0) / toRat (upperA (evalP P) 0)
      field_simp [hAu_ne, hA0_ne]
      linear_combination hcr'
    rw [← hrat_u]
    have h1 := congrArg toRat h0
    simp only [toRat_sub, toRat_mul, toRat_zero, map_neg] at h1
    have hAu_ne : toRat (upperA (evalP P) u) ≠ 0 := toRat_ne_zero_iff.mpr hA_ne
    rw [div_eq_iff hAu_ne]
    change -toRat (upperB (evalP P) u) = toRat (C s) * toRat (upperA (evalP P) u)
    linear_combination h1
  have hX_ne : ∀ (i : Fin 11) (s : K), (X i - C s : MvPolynomial (Fin 11) K) ≠ 0 := fun i s h ↦ by
    have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (0 : K))) h
    have e1 := congrArg (MvPolynomial.eval (fun k : Fin 11 ↦ if k = i then (1 : K) else 0)) h
    simp at e0 e1; exact one_ne_zero (by linear_combination e1 + e0)
  let H : MvPolynomial (Fin 11) K :=
    regPoly (evalP P) *
      ∏ s ∈ S, ((∏ i : Fin 11, (X i - C s)) *
        (∏ ℓ : Fin 4, (-lowerB (evalP P) ℓ - C s * lowerA (evalP P) ℓ)) *
        (∏ u : Fin 4, (-upperB (evalP P) u - C s * upperA (evalP P) u)))
  have hH_ne : H ≠ 0 :=
    mul_ne_zero hreg_ne (Finset.prod_ne_zero_iff.mpr fun s _ ↦
      mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hX_ne i s)
        (Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦ hlo_ne ℓ s))
        (Finset.prod_ne_zero_iff.mpr fun u _ ↦ hup_ne u s))
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr hH_ne
  simp only [H, map_mul, map_prod] at hz
  have hz_reg : eval z (regPoly (evalP P)) ≠ 0 := left_ne_zero_of_mul hz
  have hz_S : ∀ s ∈ S,
      (∀ i : Fin 11, z i - s ≠ 0) ∧
      (∀ ℓ : Fin 4, eval z (-lowerB (evalP P) ℓ) - s * eval z (lowerA (evalP P) ℓ) ≠ 0) ∧
      (∀ u : Fin 4, eval z (-upperB (evalP P) u) - s * eval z (upperA (evalP P) u) ≠ 0) := by
    intro s hs
    have hps := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hz) s hs
    refine ⟨fun i ↦ by simpa using Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul hps)) i (mem_univ i),
      fun ℓ ↦ by simpa using Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hps)) ℓ (mem_univ ℓ),
      fun u ↦ by simpa using Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hps) u (mem_univ u)⟩
  refine ⟨initialOfCoords z, (eval_regPoly_ne_zero_iff hQ z).mp hz_reg, fun x hx hxS ↦ ?_⟩
  obtain ⟨hXi, hlo_s, hup_s⟩ := hz_S x hxS
  have hlo_eq : ∀ ℓ : Fin 4, solve (evalP P) ((initialOfCoords z).lowerFace ℓ) ≠ x := fun ℓ h ↦ by
    have hd := eval_lower_div hMA hz_reg ℓ
    rw [hd.2] at h
    exact hlo_s ℓ (by rw [← h, div_mul_cancel₀ _ hd.1, sub_self])
  have hup_eq : ∀ u : Fin 4, solve (evalP P) ((initialOfCoords z).upperFace (evalP P) u) ≠ x := fun u h ↦ by
    have hd := eval_upper_div hMA hz_reg u
    have huf : (initialOfCoords z).upperFace (evalP P) u = upFace P u z := rfl
    rw [huf, hd.2] at h
    exact hup_s u (by rw [← h, div_mul_cancel₀ _ hd.1, sub_self])
  simp only [Initial.poleValues, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hXi 0 (sub_self _)
  · exact hXi 1 (sub_self _)
  · exact hXi 2 (sub_self _)
  · exact hXi 3 (sub_self _)
  · exact hXi 4 (sub_self _)
  · exact hXi 5 (sub_self _)
  · exact hXi 6 (sub_self _)
  · exact hXi 7 (sub_self _)
  · exact hXi 8 (sub_self _)
  · exact hXi 9 (sub_self _)
  · exact hXi 10 (sub_self _)
  · exact hlo_eq 0 rfl
  · exact hlo_eq 1 rfl
  · exact hlo_eq 2 rfl
  · exact hlo_eq 3 rfl
  · exact hup_eq 0 rfl
  · exact hup_eq 1 rfl
  · exact hup_eq 2 rfl
  · exact hup_eq 3 rfl

/-! ## 3. Unconditional common Möbius and corner-reversal invariance -/

/-- Unconditional `U0DeclStep` for common Möbius pullback of any irreducible full-support GA rule! -/
theorem u0DeclStep_cubePull_const_of_irred_full [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) {g : K × K × K × K} (hg : gdet g ≠ 0) :
    U0DeclStep (evalP P) (evalP (cubePull P (fun _ ↦ g))) := by
  have hPR := poleRich_of_irred_full_ga hirr hMA hvars hGA
  have hac : g.1 ≠ 0 ∨ g.2.2.1 ≠ 0 := by
    by_contra h; push Not at h; exact hg (by simp [gdet, h.1, h.2])
  exact u0DeclStep_cubePull_const hMA hg (hPR.witness hac)

/-- Unconditional `GenericAgree` transport under common Möbius pullback! -/
theorem genericAgree_cubePull_const_of_irred_full [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) {g : K × K × K × K} (hg : gdet g ≠ 0) :
    GenericAgree (evalP (cubePull P (fun _ ↦ g))) :=
  (genericAgree_iff_of_u0DeclEquiv (Relation.EqvGen.rel _ _
    (u0DeclStep_cubePull_const_of_irred_full hirr hMA hvars hGA hg))).mp hGA

/-- Unconditional `IrrClass` invariance under common Möbius pullback! -/
theorem irrClass_cubePull_const_iff [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) {g : K × K × K × K} (hg : gdet g ≠ 0) :
    IrrClass (cubePull P (fun _ ↦ g)) ↔ IrrClass P := by
  have hstep := Relation.EqvGen.rel _ _ (u0DeclStep_cubePull_const_of_irred_full hirr hMA hvars hGA hg)
  constructor
  · rintro ⟨a, ha, heq⟩; exact ⟨a, ha, Relation.EqvGen.trans _ _ _ hstep heq⟩
  · rintro ⟨a, ha, heq⟩; exact ⟨a, ha, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hstep) heq⟩

/-- Unconditional `IrrClass` invariance under `Symmetry.gen 2` (`T₁₃`). -/
theorem irrClass_rename_gen2_iff {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) :
    IrrClass (rename (Symmetry.gen 2) P) ↔ IrrClass P := by
  have hMA' : PolyMA (rename (Symmetry.gen 2) P) := fun v ↦ by
    have := degreeOf_rename_of_injective (p := P) (Symmetry.gen 2).injective ((Symmetry.gen 2).symm v)
    rw [Equiv.apply_symm_apply] at this; rw [this]; exact hMA _
  have hstep : U0DeclStep (evalP P) (evalP (rename (Symmetry.gen 2) P)) := by
    refine ⟨multiAffine_evalP hMA, multiAffine_evalP hMA', Or.inr (Or.inr (Or.inl ?_))⟩
    funext f; simp [evalP, eval_rename]
  have heqv := Relation.EqvGen.rel _ _ hstep
  constructor
  · rintro ⟨a, ha, heq⟩; exact ⟨a, ha, Relation.EqvGen.trans _ _ _ heqv heq⟩
  · rintro ⟨a, ha, heq⟩; exact ⟨a, ha, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ heqv) heq⟩

/-- An irreducible full-support multi-affine rule has no free slots (`¬ FreeSlot k P`). -/
theorem not_freeSlot_of_irred_full {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hvars : P.vars = Finset.univ) (k : Fin 8) :
    ¬ FreeSlot k P := by
  rintro ⟨c, d, P₀, hcd, hk, hP⟩
  rcases hirr.isUnit_or_isUnit hP with h1 | h2
  · have hv := vars_eq_empty_of_isUnit h1
    have hkv : k ∈ P.vars := by rw [hvars]; exact mem_univ k
    rw [hP] at hkv
    have hsub := vars_mul _ _ hkv
    rw [hv, empty_union] at hsub
    exact hk hsub
  · have hv := vars_eq_empty_of_isUnit h2
    have hne : ∃ j : Fin 8, j ≠ k := by
      by_cases hk0 : k = 0
      · exact ⟨1, by omega⟩
      · exact ⟨0, Ne.symm hk0⟩
    obtain ⟨j, hjk⟩ := hne
    have hjv : j ∈ P.vars := by rw [hvars]; exact mem_univ j
    rw [hP] at hjv
    have hsub := vars_mul _ _ hjv
    rw [hv, union_empty] at hsub
    have hLsub : (C c * X k + C d : MvPolynomial (Fin 8) K).vars ⊆ {k} := by
      classical
      exact (vars_add_subset _ _).trans (union_subset ((vars_mul _ _).trans (by simp [vars_X])) (by simp))
    exact hjk (mem_singleton.mp (hLsub hsub))

/-- Unconditional full-support preservation under invertible common Möbius pullback! -/
theorem vars_cubePull_const {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    {g : K × K × K × K} (hg : gdet g ≠ 0) :
    (cubePull P (fun _ ↦ g)).vars = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]
  intro k
  by_contra hk
  have hfree : FreeSlot k (cubePull P (fun _ ↦ g)) :=
    ⟨0, 1, cubePull P (fun _ ↦ g), Or.inr one_ne_zero, hk, by simp⟩
  exact not_freeSlot_of_irred_full hirr hvars k
    ((freeSlot_cubePull_iff hMA (fun _ ↦ hg) k).mp hfree)

private theorem hcoeff_vars_sq {U : Finset (Fin 8)} {Q : MvPolynomial (Fin 8) K} (hQU : Q.vars ⊆ U)
    (S : Finset (Fin 8)) (hSU : ¬ S ⊆ U) : Q.coeff (Multiaffine.squarefreeExponent S) = 0 := by
  by_contra hnz
  apply hSU
  intro v hvS
  apply hQU
  refine (mem_vars_iff_mem_support v).mpr ⟨Multiaffine.squarefreeExponent S, mem_support_iff.mpr hnz, ?_⟩
  simp [Multiaffine.squarefreeExponent, Finsupp.mem_support_iff, hvS]

private theorem vars_lin_subset (α β : K) (x : Fin 8) :
    (C α * X x + C β : MvPolynomial (Fin 8) K).vars ⊆ {x} := by
  classical
  refine (vars_add_subset _ _).trans (union_subset ?_ (by simp))
  exact (vars_mul _ _).trans (union_subset (by simp) (by simp [vars_X]))

private theorem vars_prod_lin_subset (α β : K) (U : Finset (Fin 8)) :
    (∏ j ∈ U, (C α * X j + C β : MvPolynomial (Fin 8) K)).vars ⊆ U := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | insert y u hy ihu =>
    rw [prod_insert hy]
    exact (vars_mul _ _).trans (union_subset
      ((vars_lin_subset α β y).trans (Finset.singleton_subset_iff.mpr (mem_insert_self y u)))
      (ihu.trans (subset_insert y u)))

private theorem polyMA_prod_lin (α β : K) (U : Finset (Fin 8)) :
    PolyMA (∏ j ∈ U, (C α * X j + C β : MvPolynomial (Fin 8) K)) := by
  induction U using Finset.induction_on with
  | empty => intro v; simp
  | insert x t hx iht =>
    rw [prod_insert hx]
    exact polyMA_mul_of_disjoint
      (fun v ↦ (degreeOf_add_le v _ _).trans (max_le ((degreeOf_C_mul_le _ _ _).trans (by rw [degreeOf_X]; split_ifs <;> omega)) (by simp)))
      iht (vars_lin_subset α β x) (vars_prod_lin_subset α β t) (by simp [hx])

private theorem cubePull_prod_gadj {g : K × K × K × K} (hg : gdet g ≠ 0)
    (T : Finset (Fin 8)) (κ : K) :
    cubePull (C κ * ∏ j ∈ T, (C (gadj g).2.2.1 * X j + C (gadj g).2.2.2)) (fun _ ↦ g) =
      C (κ * gdet g ^ T.card) * ∏ j ∈ Tᶜ, (C g.2.2.1 * X j + C g.2.2.2) := by
  induction T using Finset.induction_on generalizing κ with
  | empty =>
    have h1 := cubePull_eq_facePull_mul (∅ : Finset (Fin 8)) (fun _ ↦ g) (C κ)
      (hcoeff_vars_sq (by simp))
    simp only [prod_empty, mul_one, card_empty, pow_zero, compl_empty] at h1 ⊢
    rw [h1]; congr 1
    have he0 : Multiaffine.squarefreeExponent (∅ : Finset (Fin 8)) = 0 := by
      ext v; simp [Multiaffine.squarefreeExponent]
    simp only [facePull, powerset_empty, sum_singleton, he0, coeff_C, ↓reduceIte,
      sdiff_self, bot_eq_empty, prod_empty, mul_one]
  | insert a s ha ih =>
    have hL_MA : PolyMA (C (gadj g).2.2.1 * X a + C (gadj g).2.2.2 : MvPolynomial (Fin 8) K) := fun v ↦
      (degreeOf_add_le v _ _).trans (max_le ((degreeOf_C_mul_le _ _ _).trans (by rw [degreeOf_X]; split_ifs <;> omega)) (by simp))
    have hS_vars : (C κ * ∏ j ∈ s, (C (gadj g).2.2.1 * X j + C (gadj g).2.2.2 : MvPolynomial (Fin 8) K)).vars ⊆ s := by
      classical
      exact (vars_mul _ _).trans (union_subset (by simp) (vars_prod_lin_subset _ _ s))
    have hκS_MA : PolyMA (C κ * ∏ j ∈ s, (C (gadj g).2.2.1 * X j + C (gadj g).2.2.2 : MvPolynomial (Fin 8) K)) :=
      fun v ↦ (degreeOf_C_mul_le _ _ _).trans (polyMA_prod_lin _ _ s v)
    have hprod_eq : C κ * ∏ j ∈ insert a s, (C (gadj g).2.2.1 * X j + C (gadj g).2.2.2 : MvPolynomial (Fin 8) K) =
        (C (gadj g).2.2.1 * X a + C (gadj g).2.2.2) * (C κ * ∏ j ∈ s, (C (gadj g).2.2.1 * X j + C (gadj g).2.2.2)) := by
      rw [prod_insert ha]; ring
    rw [hprod_eq, cubePull_mul_of_disjoint hL_MA hκS_MA (vars_lin_subset _ _ a) hS_vars (by simp [ha])]
    have hfp_a : facePull {a} (fun _ ↦ g) (C (gadj g).2.2.1 * X a + C (gadj g).2.2.2) = C (gdet g) := by
      have hpws : ({a} : Finset (Fin 8)).powerset = {∅, {a}} := by
        ext u; simp [Finset.subset_singleton_iff]
      have h1 : facePull {a} (fun _ ↦ g) (C (gadj g).2.2.1 * X a + C (gadj g).2.2.2) =
          C ((gadj g).2.2.1 * g.1 + (gadj g).2.2.2 * g.2.2.1) * X a +
          C ((gadj g).2.2.1 * g.2.1 + (gadj g).2.2.2 * g.2.2.2) := by
        simp only [facePull, hpws, sum_pair (Finset.empty_ne_singleton a),
          sdiff_empty, sdiff_self, bot_eq_empty, prod_empty, prod_singleton, mul_one, map_add, map_mul]
        have he1 : Multiaffine.squarefreeExponent ({a} : Finset (Fin 8)) = Finsupp.single a 1 := by
          ext v; simp [Multiaffine.squarefreeExponent, Finsupp.indicator_apply, Finsupp.single_apply, eq_comm]
        have he0 : Multiaffine.squarefreeExponent (∅ : Finset (Fin 8)) = 0 := by
          ext v; simp [Multiaffine.squarefreeExponent]
        have hc1 : (C (gadj g).2.2.1 * X a + C (gadj g).2.2.2 : MvPolynomial (Fin 8) K).coeff (Finsupp.single a 1) = (gadj g).2.2.1 := by
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, MvPolynomial.coeff_X, ite_eq_left rfl, coeff_C,
            ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero).symm, mul_one, add_zero]
        have hc0 : (C (gadj g).2.2.1 * X a + C (gadj g).2.2.2 : MvPolynomial (Fin 8) K).coeff 0 = (gadj g).2.2.2 := by
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, MvPolynomial.coeff_X, ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero),
            coeff_C, ite_eq_left rfl, mul_zero, zero_add]
        rw [he1, he0, hc1, hc0]; ring
      rw [h1]
      have h0 : (gadj g).2.2.1 * g.1 + (gadj g).2.2.2 * g.2.2.1 = 0 := by simp [gadj]; ring
      have hd : (gadj g).2.2.1 * g.2.1 + (gadj g).2.2.2 * g.2.2.2 = gdet g := by simp [gadj, gdet]; ring
      rw [h0, hd, map_zero, zero_mul, zero_add]
    have hs_eq := cubePull_eq_facePull_mul s (fun _ ↦ g) _ (hcoeff_vars_sq hS_vars)
    rw [ih κ] at hs_eq
    have hfp_s : facePull s (fun _ ↦ g) (C κ * ∏ j ∈ s, (C (gadj g).2.2.1 * X j + C (gadj g).2.2.2)) =
        C (κ * gdet g ^ s.card) := by
      have hne_p : (∏ j ∈ sᶜ, (C g.2.2.1 * X j + C g.2.2.2 : MvPolynomial (Fin 8) K)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun j _ h0 ↦ ?_
        have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (0 : K))) h0
        have e1 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (1 : K))) h0
        simp at e0 e1; exact hg (by simp [gdet, e0, show g.2.2.1 = 0 by linear_combination e1 - e0])
      exact mul_right_cancel₀ hne_p hs_eq.symm
    rw [hfp_a, hfp_s, show ({a} ∪ s : Finset (Fin 8)) = insert a s by simp, card_insert_of_notMem ha]
    simp only [pow_succ, map_mul]
    ring

/-- Unconditional `Irreducible` preservation under invertible common Möbius pullback! -/
theorem irreducible_cubePull_const {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    {g : K × K × K × K} (hg : gdet g ≠ 0) :
    Irreducible (cubePull P (fun _ ↦ g)) := by
  have hinv : cubePull (cubePull P (fun _ ↦ g)) (fun _ ↦ gadj g) = C (gdet g ^ 8) * P := by
    rw [cubePull_cubePull hMA]
    have h1 : (fun _ : Fin 8 ↦ gmul g (gadj g)) = (fun _ : Fin 8 ↦ (gdet g, 0, 0, gdet g)) :=
      funext fun _ ↦ gmul_gadj g
    rw [h1, cubePull_scalar_all hMA]; simp
  have hdet8 : gdet g ^ 8 ≠ 0 := pow_ne_zero 8 hg
  have hne : cubePull P (fun _ ↦ g) ≠ 0 := fun h0 ↦ by
    have hcp0 : cubePull (0 : MvPolynomial (Fin 8) K) (fun _ ↦ gadj g) = 0 := by simp [cubePull]
    rw [h0, hcp0] at hinv
    exact mul_ne_zero (C_ne_zero.mpr hdet8) hirr.ne_zero hinv.symm
  have hvars' := vars_cubePull_const hirr hMA hvars hg
  have hnu : ¬ IsUnit (cubePull P (fun _ ↦ g)) := fun hu ↦ by
    have h0 : (0 : Fin 8) ∈ (cubePull P (fun _ ↦ g)).vars := by rw [hvars']; exact mem_univ 0
    rw [vars_eq_empty_of_isUnit hu] at h0; exact notMem_empty 0 h0
  refine ⟨hnu, fun F G hFG ↦ ?_⟩
  have hF_ne : F ≠ 0 := fun h0 ↦ hne (by rw [hFG, h0, zero_mul])
  have hG_ne : G ≠ 0 := fun h0 ↦ hne (by rw [hFG, h0, mul_zero])
  have hdisj : Disjoint F.vars G.vars := by
    rw [Finset.disjoint_left]
    intro v hvF hvG
    have h1 := polyMA_cubePull P (fun _ ↦ g) v
    rw [hFG, degreeOf_mul_eq_add hF_ne hG_ne v] at h1
    have hF1 := mem_vars_iff_degreeOf_ne_zero.mp hvF
    have hG1 := mem_vars_iff_degreeOf_ne_zero.mp hvG
    omega
  have hF_MA : PolyMA F := fun v ↦ by
    have h1 := polyMA_cubePull P (fun _ ↦ g) v
    rw [hFG, degreeOf_mul_eq_add hF_ne hG_ne v] at h1; omega
  have hG_MA : PolyMA G := fun v ↦ by
    have h1 := polyMA_cubePull P (fun _ ↦ g) v
    rw [hFG, degreeOf_mul_eq_add hF_ne hG_ne v] at h1; omega
  have hFG_vars : F.vars ∪ G.vars = Finset.univ := by
    refine Finset.eq_univ_iff_forall.mpr fun v ↦ ?_
    have hv : v ∈ (F * G).vars := by rw [← hFG, hvars']; exact mem_univ v
    exact vars_mul F G hv
  have hpull : C (gdet g ^ 8) * P =
      facePull F.vars (fun _ ↦ gadj g) F * facePull G.vars (fun _ ↦ gadj g) G := by
    rw [← hinv, hFG, cubePull_mul_of_disjoint hF_MA hG_MA subset_rfl subset_rfl hdisj,
      hFG_vars, compl_univ, prod_empty, mul_one]
  have heq_C : ∀ Q : MvPolynomial (Fin 8) K, Q.vars = ∅ → Q = C (MvPolynomial.eval 0 Q) := fun Q hQ ↦ by
    have htd : Q.totalDegree = 0 := by
      rw [totalDegree_eq_zero_iff]
      intro m hm v
      by_contra hmv
      have hv : v ∈ Q.vars := (mem_vars_iff_mem_support v).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hmv⟩
      rw [hQ] at hv; exact notMem_empty v hv
    rw [totalDegree_eq_zero_iff_eq_C.mp htd, eval_C]
  have hunit_back : ∀ (R S : MvPolynomial (Fin 8) K),
      cubePull P (fun _ ↦ g) = R * S → PolyMA R → Disjoint R.vars S.vars →
      IsUnit (facePull R.vars (fun _ ↦ gadj g) R) → IsUnit R := by
    intro R S hRS hR_MA hdis hu
    by_contra hR_nu
    have hR_ne : R ≠ 0 := fun h0 ↦ hne (by rw [hRS, h0, zero_mul])
    have hR_nonempty : R.vars.Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      have hRC : R = C (MvPolynomial.eval 0 R) := heq_C R hem
      have hc0 : MvPolynomial.eval 0 R ≠ 0 := fun h0 ↦ hR_ne (by rw [hRC, h0, map_zero])
      exact hR_nu (by rw [hRC]; exact (Ne.isUnit hc0).map C)
    obtain ⟨k, hk⟩ := hR_nonempty
    set c0 := MvPolynomial.eval 0 (facePull R.vars (fun _ ↦ gadj g) R)
    have hc_eq : facePull R.vars (fun _ ↦ gadj g) R = C c0 :=
      heq_C _ (vars_eq_empty_of_isUnit hu)
    have hpullR : cubePull R (fun _ ↦ gadj g) =
        C c0 * ∏ j ∈ R.varsᶜ, (C (gadj g).2.2.1 * X j + C (gadj g).2.2.2) := by
      rw [cubePull_eq_facePull_mul R.vars (fun _ ↦ gadj g) R (hcoeff_vars_sq subset_rfl), hc_eq]
    have hback_lhs : cubePull (cubePull R (fun _ ↦ gadj g)) (fun _ ↦ g) = C (gdet g ^ 8) * R := by
      rw [cubePull_cubePull hR_MA]
      have h1 : (fun _ : Fin 8 ↦ gmul (gadj g) g) = (fun _ : Fin 8 ↦ (gdet g, 0, 0, gdet g)) :=
        funext fun _ ↦ by
          rcases g with ⟨a, b, c, d⟩
          simp only [gmul, gadj, gdet, Prod.mk.injEq]
          exact ⟨by ring, by ring, by ring, by ring⟩
      rw [h1, cubePull_scalar_all hR_MA]; simp
    have hR_eq : C (gdet g ^ 8) * R =
        C (c0 * gdet g ^ R.varsᶜ.card) * ∏ j ∈ R.vars, (C g.2.2.1 * X j + C g.2.2.2) := by
      have h1 := cubePull_prod_gadj hg R.varsᶜ c0
      rw [← hpullR, hback_lhs, compl_compl] at h1
      exact h1
    by_cases hc_zero : g.2.2.1 = 0
    · have hRC : R = C ((gdet g ^ 8)⁻¹ * (c0 * gdet g ^ R.varsᶜ.card * g.2.2.2 ^ R.vars.card)) := by
        simp only [hc_zero, map_zero, zero_mul, zero_add, Finset.prod_const, ← map_pow, ← map_mul] at hR_eq
        have h2 := congrArg (C (gdet g ^ 8)⁻¹ * ·) hR_eq
        simpa only [← mul_assoc, ← C_mul, inv_mul_cancel₀ hdet8, C_1, one_mul] using h2
      have hc_ne : (gdet g ^ 8)⁻¹ * (c0 * gdet g ^ R.varsᶜ.card * g.2.2.2 ^ R.vars.card) ≠ 0 :=
        fun hz ↦ hR_ne (by rw [hRC, hz, map_zero])
      exact hR_nu (by rw [hRC]; exact (Ne.isUnit hc_ne).map C)
    · let R' : MvPolynomial (Fin 8) K :=
        C ((gdet g ^ 8)⁻¹ * (c0 * gdet g ^ R.varsᶜ.card)) *
          ∏ j ∈ R.vars.erase k, (C g.2.2.1 * X j + C g.2.2.2)
      have hR_fac : R = (C g.2.2.1 * X k + C g.2.2.2) * R' := by
        have h2 := congrArg (C (gdet g ^ 8)⁻¹ * ·) hR_eq
        simp only [← mul_assoc, ← C_mul, inv_mul_cancel₀ hdet8, C_1, one_mul] at h2
        rw [h2, ← Finset.mul_prod_erase R.vars _ hk]; simp only [R', map_mul]; ring
      have hk_R' : k ∉ R'.vars := by
        classical
        intro hm
        have hsub : R'.vars ⊆ R.vars.erase k :=
          (vars_mul _ _).trans (union_subset (by rw [vars_C]; exact empty_subset _) (vars_prod_lin_subset _ _ _))
        exact (mem_erase.mp (hsub hm)).1 rfl
      have hk_S : k ∉ S.vars := Finset.disjoint_left.mp hdis hk
      have hfree : FreeSlot k (cubePull P (fun _ ↦ g)) :=
        ⟨g.2.2.1, g.2.2.2, R' * S, Or.inl hc_zero,
          fun hm ↦ (mem_union.mp (vars_mul R' S hm)).elim hk_R' hk_S,
          by rw [hRS, hR_fac, mul_assoc]⟩
      exact not_freeSlot_of_irred_full hirr hvars k
        ((freeSlot_cubePull_iff hMA (fun _ ↦ hg) k).mp hfree)
  have hirr' : Irreducible (C (gdet g ^ 8) * P) :=
    (associated_unit_mul_left P (C (gdet g ^ 8)) ((Ne.isUnit hdet8).map C)).symm.irreducible hirr
  rcases hirr'.isUnit_or_isUnit hpull with huF | huG
  · exact Or.inl (hunit_back F G hFG hF_MA hdisj huF)
  · exact Or.inr (hunit_back G F (by rw [mul_comm, hFG]) hG_MA hdisj.symm huG)

/-! ## 4. Transport of `ParityPencilData` under common Möbius pullback -/

/-- Pullback of `ParityPencilData P` along a common Möbius map `g`. -/
def ParityPencilData.cubePullConst {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (g : K × K × K × K) :
    ParityPencilData (cubePull P (fun _ ↦ g)) where
  A := facePull evenSlots (fun _ ↦ g) d.A
  B := facePull evenSlots (fun _ ↦ g) d.B
  C_p := facePull oddSlots (fun _ ↦ g) d.C_p
  D := facePull oddSlots (fun _ ↦ g) d.D
  hA_MA := polyMA_facePull _ _ _
  hB_MA := polyMA_facePull _ _ _
  hC_MA := polyMA_facePull _ _ _
  hD_MA := polyMA_facePull _ _ _
  hA_vars := vars_facePull_subset _ _ _
  hB_vars := vars_facePull_subset _ _ _
  hC_vars := vars_facePull_subset _ _ _
  hD_vars := vars_facePull_subset _ _ _
  hP_eq := by
    conv_lhs => rw [d.hP_eq]
    have hsub : ∀ Q₁ Q₂ : MvPolynomial (Fin 8) K,
        cubePull (Q₁ - Q₂) (fun _ ↦ g) = cubePull Q₁ (fun _ ↦ g) - cubePull Q₂ (fun _ ↦ g) := fun Q₁ Q₂ ↦ by
      simp only [cubePull, coeff_sub, map_sub, sub_mul, sum_sub_distrib]
    rw [hsub,
      cubePull_mul_of_disjoint d.hA_MA d.hC_MA d.hA_vars d.hC_vars disjoint_evenSlots_oddSlots,
      cubePull_mul_of_disjoint d.hB_MA d.hD_MA d.hB_vars d.hD_vars disjoint_evenSlots_oddSlots,
      evenSlots_union_oddSlots, compl_univ, prod_empty, mul_one, mul_one]

/-- Exact rational formula for `Phi` of `d.cubePullConst g`:
`(d.cubePullConst g).Phi = emb_g (d.Phi)`, where `emb_g` substitutes `X_k ↦ (a X_k + b)/(c X_k + d)`. -/
theorem facePull_toRat_eq {U : Finset (Fin 8)} {F : MvPolynomial (Fin 8) K}
    (hF : PolyMA F) (hFv : F.vars ⊆ U) {g : K × K × K × K} (hg : gdet g ≠ 0) :
    toRat (facePull U (fun _ ↦ g) F) =
      (∏ k ∈ U, (algebraMap K (RatF (Fin 8) K) g.2.2.1 * toRat (X k) +
                 algebraMap K (RatF (Fin 8) K) g.2.2.2)) *
      aeval (fun k : Fin 8 ↦
        (algebraMap K (RatF (Fin 8) K) g.1 * toRat (X k) + algebraMap K (RatF (Fin 8) K) g.2.1) /
        (algebraMap K (RatF (Fin 8) K) g.2.2.1 * toRat (X k) + algebraMap K (RatF (Fin 8) K) g.2.2.2)) F := by
  have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin 8) K) = algebraMap K (RatF (Fin 8) K) c := fun _ ↦ rfl
  have hden : ∀ k ∈ U, algebraMap K (RatF (Fin 8) K) g.2.2.1 * toRat (X k) +
      algebraMap K (RatF (Fin 8) K) g.2.2.2 ≠ 0 := by
    intro k _ hk0
    have hpol : C g.2.2.1 * X k + C g.2.2.2 = (0 : MvPolynomial (Fin 8) K) :=
      toRat_injective (by rw [toRat_add, toRat_mul, toRat_zero, htoC, htoC]; exact hk0)
    have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (0 : K))) hpol
    have e1 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (1 : K))) hpol
    simp at e0 e1
    exact hg (by simp [gdet, e0, show g.2.2.1 = 0 by linear_combination e1 - e0])
  let K8 := algebraMap K (RatF (Fin 8) K)
  let den : Fin 8 → RatF (Fin 8) K := fun k ↦ K8 g.2.2.1 * toRat (X k) + K8 g.2.2.2
  let num : Fin 8 → RatF (Fin 8) K := fun k ↦ K8 g.1 * toRat (X k) + K8 g.2.1
  have hsq_mon : ∀ S : Finset (Fin 8),
      (∏ k ∈ S, (X k : MvPolynomial (Fin 8) K)) = monomial (Multiaffine.squarefreeExponent S) 1 := fun S ↦ by
    simp only [Multiaffine.squarefreeExponent, monomial_eq, map_one, one_mul, Finsupp.prod]
    have hsup : (Finsupp.indicator S fun _ _ ↦ (1 : ℕ)).support = S := by
      ext v; simp [Finsupp.mem_support_iff, Finsupp.indicator_apply]
    rw [hsup]
    refine Finset.prod_congr rfl fun v hv ↦ by simp [Finsupp.indicator_apply, hv]
  have hF_sum : F = ∑ S ∈ U.powerset, C (F.coeff (Multiaffine.squarefreeExponent S)) *
      ∏ k ∈ S, X k := by
    ext m
    rw [MvPolynomial.coeff_sum]
    by_cases hm : m ∈ U.powerset.image Multiaffine.squarefreeExponent
    · obtain ⟨S, hSU, rfl⟩ := mem_image.mp hm
      rw [Finset.sum_eq_single S]
      · rw [coeff_C_mul, hsq_mon S, coeff_monomial, ite_eq_left rfl, mul_one]
      · intro T hTU hTS
        rw [coeff_C_mul, hsq_mon T]
        have hne : Multiaffine.squarefreeExponent T ≠ Multiaffine.squarefreeExponent S := fun h ↦ by
          apply hTS; ext v
          have hv := congrFun (congrArg DFunLike.coe h) v
          simp only [Multiaffine.squarefreeExponent, Finsupp.indicator_apply] at hv
          by_cases h1 : v ∈ T <;> by_cases h2 : v ∈ S <;> simp_all
        rw [coeff_monomial, ite_eq_right hne, mul_zero]
      · intro h; exact absurd hSU h
    · have hm0 : F.coeff m = 0 := by
        by_contra hne
        apply hm
        refine mem_image.mpr ⟨m.support, mem_powerset.mpr fun v hv ↦
          hFv ((mem_vars_iff_mem_support v).mpr ⟨m, mem_support_iff.mpr hne, hv⟩), ?_⟩
        ext v
        simp only [Multiaffine.squarefreeExponent, Finsupp.indicator_apply]
        by_cases hv : v ∈ m.support
        · have h1 := hF v
          have hle : m v ≤ F.degreeOf v := degreeOf_eq_sup v F ▸ Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n v) (mem_support_iff.mpr hne)
          have hpos := Finsupp.mem_support_iff.mp hv
          rw [dite_eq_left hv]; omega
        · rw [dite_eq_right hv]; exact (Finsupp.notMem_support_iff.mp hv).symm
      rw [hm0]; symm
      refine Finset.sum_eq_zero fun T hTU ↦ ?_
      rw [coeff_C_mul, hsq_mon T]
      have hne : Multiaffine.squarefreeExponent T ≠ m := fun h ↦
        hm (mem_image.mpr ⟨T, hTU, h⟩)
      rw [coeff_monomial, ite_eq_right hne, mul_zero]
  conv_rhs => rw [hF_sum]
  simp only [facePull, toRat, map_sum, map_mul, map_prod, map_add, aeval_C, aeval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hSU ↦ ?_
  have hSsub : S ⊆ U := mem_powerset.mp hSU
  have hsplit : (∏ k ∈ U, den k) = (∏ k ∈ S, den k) * (∏ k ∈ U \ S, den k) := by
    rw [← Finset.prod_union disjoint_sdiff, Finset.union_sdiff_of_subset hSsub]
  have hcancel : (∏ k ∈ S, den k) * (∏ k ∈ S, (num k / den k)) = ∏ k ∈ S, num k := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk ↦ mul_div_cancel₀ _ (hden k (hSsub hk))
  have hterm_l :
      (algebraMap (MvPolynomial (Fin 8) K) (RatF (Fin 8) K) (C (F.coeff (Multiaffine.squarefreeExponent S))) *
        ∏ x ∈ S, (algebraMap (MvPolynomial (Fin 8) K) (RatF (Fin 8) K) (C g.1) *
            algebraMap (MvPolynomial (Fin 8) K) (RatF (Fin 8) K) (X x) +
          algebraMap (MvPolynomial (Fin 8) K) (RatF (Fin 8) K) (C g.2.1))) *
      ∏ x ∈ U \ S, (algebraMap (MvPolynomial (Fin 8) K) (RatF (Fin 8) K) (C g.2.2.1) *
          algebraMap (MvPolynomial (Fin 8) K) (RatF (Fin 8) K) (X x) +
        algebraMap (MvPolynomial (Fin 8) K) (RatF (Fin 8) K) (C g.2.2.2)) =
      K8 (F.coeff (Multiaffine.squarefreeExponent S)) * (∏ x ∈ S, num x) * (∏ x ∈ U \ S, den x) := rfl
  rw [hterm_l]
  calc K8 (F.coeff (Multiaffine.squarefreeExponent S)) * (∏ x ∈ S, num x) * (∏ x ∈ U \ S, den x)
      = K8 (F.coeff (Multiaffine.squarefreeExponent S)) *
        ((∏ x ∈ S, den x) * (∏ x ∈ S, (num x / den x))) * (∏ x ∈ U \ S, den x) := by rw [hcancel]
    _ = (∏ k ∈ U, den k) * (K8 (F.coeff (Multiaffine.squarefreeExponent S)) * ∏ x ∈ S, (num x / den x)) := by
        rw [hsplit]; ring

end

end IntegrableSystems.CubeType.O2Direct
