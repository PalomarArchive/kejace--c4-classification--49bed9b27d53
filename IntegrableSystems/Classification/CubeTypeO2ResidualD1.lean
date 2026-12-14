module

public import IntegrableSystems.Classification.CubeTypeO2ResidualD1Model
public import IntegrableSystems.Classification.CubeTypeO2ResidualDivisor
public import IntegrableSystems.Classification.CubeTypeO2RootCalc

/-!
# Nonzero-coupling exclusion for the alternating D1 family (Theorem 40.1, `N ≠ 0`)

Notes: `docs/conjectures/o2-rds-astra.md` §§27, 39.1–39.2, 39.4, and 40 ("Nonzero coupling").

Using `CubeTypeO2ResidualD1Model` (literal parameterized rule (40.1) and exact symbolic
identities) and `CubeTypeO2ResidualDivisor.false_of_rational_pivot_specialization` (pivot
coprimality + rational Jacobian flatness), this module proves the **complete nonzero-coupling
branch exclusion** with no unproved hypotheses:

* `eval_ratJacobianDet_up1_twoPlusTwo`: exact closed-form evaluation of the 7×7 cleared rational
  Jacobian minor `ratJacobianDet (up1Num R) (lowDen R) up1Vars` at the two-plus-two point
  `(x, p, p, r, r, q₀, t, t, t, t, s)`, proving it is nonzero whenever `κ ≠ 0`, `N₁₀ ≠ 0`, `M ≠ 0`.
* `cross_identity_away`: bridges `GenericAgree (evalP R)` (`O2ConjSInfra.crossPoly_eq_zero_of_genericAgree`)
  to the localization cross identity required by `false_of_rational_pivot_specialization`.
* `d1_nonzero_N10_false`: `[CharZero K]`, `κ ≠ 0`, `M ≠ 0`, `N₁₀ ≠ 0`,
  `GoodRule (d1Rule M N01 N10 κ c)` → `False`.
* `d1_nonzero_N01_false`: `[CharZero K]`, `κ ≠ 0`, `M ≠ 0`, `N₀₁ ≠ 0`,
  `GoodRule (d1Rule M N01 N10 κ c)` → `False` (via `rename_gen_two_d1Rule` and
  `O2ConjS2.goodRule_rename_gen_two_iff`).
* `d1_coupling_eq_zero`: `[CharZero K]`, `κ ≠ 0`, `M ≠ 0`,
  `GoodRule (d1Rule M N01 N10 κ c)` → `N₀₁ = 0 ∧ N₁₀ = 0`.

Not claimed: the zero-coupling (`N₀₁ = N₁₀ = 0`) branch of Theorem 40.1, upstream reduction to
(40.1), or final `(R-ds)`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ResidualD1

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2ResidualPivot
open IntegrableSystems.CubeType.O2ResidualJacobianRational
open IntegrableSystems.CubeType.O2ResidualDivisor
open IntegrableSystems.CubeType.O2ConjS
open IntegrableSystems.CubeType.O2ConjS2
open IntegrableSystems.CubeType.O2ConjSInfra

noncomputable section

variable {K : Type*} [Field K]

/-! ## Section 1: 11-variable cube lower/upper maps -/

/-- Slot maps of the four lower faces `123, 124, 134, 234` into the 11 initial coordinates
`(x, x₁, x₂, x₃, x₄, x₁₂, x₁₃, x₁₄, x₂₃, x₂₄, x₃₄)`. -/
def lowerFaceMap : Fin 4 → Fin 7 → Fin 11 :=
  ![![0, 1, 2, 3, 5, 6, 8],
    ![0, 1, 2, 4, 5, 7, 9],
    ![0, 1, 3, 4, 6, 7, 10],
    ![0, 2, 3, 4, 8, 9, 10]]

theorem lowerFaceMap_injective (ℓ : Fin 4) : Injective (lowerFaceMap ℓ) := by
  fin_cases ℓ <;> decide

/-- The lower pivot polynomial `A_ℓ` on face `ℓ` in `MvPolynomial (Fin 11) K`. -/
def lowA (R : MvPolynomial (Fin 8) K) (ℓ : Fin 4) : MvPolynomial (Fin 11) K :=
  rename (lowerFaceMap ℓ) (pivot7Free R)

/-- The lower constant polynomial `B_ℓ` on face `ℓ` in `MvPolynomial (Fin 11) K`. -/
def lowB (R : MvPolynomial (Fin 8) K) (ℓ : Fin 4) : MvPolynomial (Fin 11) K :=
  rename (lowerFaceMap ℓ) (const7Free R)

/-- Common denominator `q = A₀ A₁ A₂ A₃` for all four lower solves. -/
def lowDen (R : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 11) K :=
  lowA R 0 * lowA R 1 * lowA R 2 * lowA R 3

/-- Numerators of the first upper cube `up₁ = (x₁; x₁₂, x₁₃, x₁₄; y₀, y₁, y₂)` over `lowDen R`. -/
def up1Num (R : MvPolynomial (Fin 8) K) : Fin 7 → MvPolynomial (Fin 11) K :=
  ![lowDen R * X 1, lowDen R * X 5, lowDen R * X 6, lowDen R * X 7,
    -lowB R 0 * (lowA R 1 * lowA R 2 * lowA R 3),
    -lowB R 1 * (lowA R 0 * lowA R 2 * lowA R 3),
    -lowB R 2 * (lowA R 0 * lowA R 1 * lowA R 3)]

/-- Numerators of the third upper cube `up₃ = (x₃; x₁₃, x₂₃, x₃₄; y₀, y₂, y₃)` over `lowDen R`. -/
def up3Num (R : MvPolynomial (Fin 8) K) : Fin 7 → MvPolynomial (Fin 11) K :=
  ![lowDen R * X 3, lowDen R * X 6, lowDen R * X 8, lowDen R * X 10,
    -lowB R 0 * (lowA R 1 * lowA R 2 * lowA R 3),
    -lowB R 2 * (lowA R 0 * lowA R 1 * lowA R 3),
    -lowB R 3 * (lowA R 0 * lowA R 1 * lowA R 2)]

/-- The 7 variables `(x₁, x₁₂, x₁₃, x₁₄, x₂₃, x₂₄, x₃)` for the submersive minor of `up₁`. -/
def up1Vars : Fin 7 → Fin 11 := ![1, 5, 6, 7, 8, 9, 3]

theorem up1Vars_injective : Injective up1Vars := by decide

/-- Evaluating `lowA R ℓ` at `z` gives `slope (evalP R) ((initialOfCoords z).lowerFace ℓ)`. -/
theorem eval_lowA {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (z : Fin 11 → K) (ℓ : Fin 4) :
    eval z (lowA R ℓ) = slope (evalP R) ((initialOfCoords z).lowerFace ℓ) := by
  have h1 : ∀ t : K, update ((initialOfCoords z).lowerFace ℓ) 7 t =
      Fin.snoc (z ∘ lowerFaceMap ℓ) t := fun t => by
    fin_cases ℓ <;> ext j <;> fin_cases j <;>
      simp [Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
        Initial.faceLower₂₃₄, face, initialOfCoords, lowerFaceMap, Fin.snoc] <;> rfl
  have hR7 := eq_X7_mul_pivot7Free_add_const7Free hR
  have hev : ∀ t : K, evalP R (update ((initialOfCoords z).lowerFace ℓ) 7 t) =
      t * eval z (lowA R ℓ) + eval z (lowB R ℓ) := fun t => by
    rw [evalP, h1 t]
    conv_lhs => rw [hR7]
    have hcomp : Fin.snoc (z ∘ lowerFaceMap ℓ) t ∘ Fin.castSucc = z ∘ lowerFaceMap ℓ := by
      funext i; exact Fin.snoc_castSucc _ _ _
    have h7 : (Fin.snoc (z ∘ lowerFaceMap ℓ) t : Fin 8 → K) 7 = t := by simp [Fin.snoc]
    rw [map_add, map_mul, eval_X, eval_rename, eval_rename, hcomp, h7]
    simp [lowA, lowB, eval_rename]
  rw [slope, hev 1, hev 0]; ring

/-- Evaluating `lowB R ℓ` at `z` gives `evalP R (update ((initialOfCoords z).lowerFace ℓ) 7 0)`. -/
theorem eval_lowB {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (z : Fin 11 → K) (ℓ : Fin 4) :
    eval z (lowB R ℓ) = evalP R (update ((initialOfCoords z).lowerFace ℓ) 7 0) := by
  have h1 : update ((initialOfCoords z).lowerFace ℓ) 7 0 =
      Fin.snoc (z ∘ lowerFaceMap ℓ) 0 := by
    fin_cases ℓ <;> ext j <;> fin_cases j <;>
      simp [Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
        Initial.faceLower₂₃₄, face, initialOfCoords, lowerFaceMap, Fin.snoc] <;> rfl
  rw [evalP, h1]
  conv_rhs => rw [eq_X7_mul_pivot7Free_add_const7Free hR]
  have hcomp : Fin.snoc (z ∘ lowerFaceMap ℓ) (0 : K) ∘ Fin.castSucc = z ∘ lowerFaceMap ℓ := by
    funext i; exact Fin.snoc_castSucc _ _ _
  have h7 : (Fin.snoc (z ∘ lowerFaceMap ℓ) (0 : K) : Fin 8 → K) 7 = 0 := by simp [Fin.snoc]
  rw [map_add, map_mul, eval_X, eval_rename, eval_rename, hcomp, h7, zero_mul, zero_add]
  simp [lowB, eval_rename]

/-! ## Section 2: GA cross-identity bridge into `Localization.Away h` -/

/-- For a multiaffine `R` with `GenericAgree (evalP R)` and any nonzero `h` divisible by `lowDen R`,
the actual upper cross identity holds between `up1Num R` and `up3Num R` in `Localization.Away h`. -/
theorem cross_identity_away [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hGA : GenericAgree (evalP R)) {h : MvPolynomial (Fin 11) K} (hh : h ≠ 0)
    (hq : lowDen R ∣ h) :
    ratLocMapHom (up1Num R) hq (const7Free R) * ratLocMapHom (up3Num R) hq (pivot7Free R) =
      ratLocMapHom (up1Num R) hq (pivot7Free R) * ratLocMapHom (up3Num R) hq (const7Free R) := by
  set L := Localization.Away h
  set lhs : L := ratLocMapHom (up1Num R) hq (const7Free R) *
    ratLocMapHom (up3Num R) hq (pivot7Free R)
  set rhs : L := ratLocMapHom (up1Num R) hq (pivot7Free R) *
    ratLocMapHom (up3Num R) hq (const7Free R)
  obtain ⟨⟨p, ⟨_, n, rfl⟩⟩, hsurj⟩ := IsLocalization.surj (Submonoid.powers h) (lhs - rhs)
  -- Show `p = 0` by evaluating at every `z : Fin 11 → K` with `eval z h ≠ 0`
  have hp0 : p = 0 := by
    refine eq_zero_of_eval_eq_zero_on_nonzero_locus hh fun z hz => ?_
    let evZ : L →+* K := IsLocalization.Away.lift h (isUnit_iff_ne_zero.mpr hz)
    have hevZ_alg : ∀ f : MvPolynomial (Fin 11) K, evZ (algebraMap _ L f) = eval z f := fun f =>
      IsLocalization.Away.lift_eq h (isUnit_iff_ne_zero.mpr hz) f
    have hq_ne : eval z (lowDen R) ≠ 0 := by
      obtain ⟨r, hr⟩ := hq
      rw [hr, map_mul] at hz
      exact left_ne_zero_of_mul hz
    have hA_ne : ∀ ℓ : Fin 4, eval z (lowA R ℓ) ≠ 0 := by
      intro ℓ
      simp only [lowDen, map_mul] at hq_ne
      fin_cases ℓ
      · exact left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hq_ne))
      · exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hq_ne))
      · exact right_ne_zero_of_mul (left_ne_zero_of_mul hq_ne)
      · exact right_ne_zero_of_mul hq_ne
    have hreg : ∀ ℓ : Fin 4, slope (evalP R) ((initialOfCoords z).lowerFace ℓ) ≠ 0 := fun ℓ => by
      rw [← eval_lowA hR z ℓ]; exact hA_ne ℓ
    -- Compute `evZ (ratLocMapHom N hq P)` for `up1Num` and `up3Num`
    have hrat_X : ∀ (N : Fin 7 → MvPolynomial (Fin 11) K) (i : Fin 7),
        evZ (ratLocMapHom N hq (X i)) = eval z (N i) / eval z (lowDen R) := fun N i => by
      have hmul := congrArg evZ (ratLocHom_X_mul_q N hq L i)
      rw [map_mul, hevZ_alg, hevZ_alg] at hmul
      exact (eq_div_iff hq_ne).mpr hmul
    have hev_rat : ∀ (N : Fin 7 → MvPolynomial (Fin 11) K) (P : MvPolynomial (Fin 7) K),
        evZ (ratLocMapHom N hq P) = eval (fun i => eval z (N i) / eval z (lowDen R)) P := fun N P => by
      have hhom : evZ.comp (ratLocMapHom N hq) =
          (eval (fun i => eval z (N i) / eval z (lowDen R)) : MvPolynomial (Fin 7) K →+* K) := by
        apply MvPolynomial.ringHom_ext
        · intro c
          simp only [RingHom.comp_apply, eval_C]
          rw [ratLocMapHom, ratLocHom_C, hevZ_alg, eval_C]
        · intro i
          simp only [RingHom.comp_apply, eval_X]
          exact hrat_X N i
      exact RingHom.congr_fun hhom P
    have hsol : ∀ ℓ : Fin 4, -eval z (lowB R ℓ) / eval z (lowA R ℓ) =
        solve (evalP R) ((initialOfCoords z).lowerFace ℓ) := fun ℓ => by
      rw [solve, eval_lowA hR, eval_lowB hR]
    have hup1_vec : (fun i : Fin 7 => eval z (up1Num R i) / eval z (lowDen R)) =
        (fun i : Fin 7 => (initialOfCoords z).upperFace (evalP R) 0 i.castSucc) := by
      funext i
      have h0 := hA_ne 0; have h1 := hA_ne 1; have h2 := hA_ne 2; have h3 := hA_ne 3
      fin_cases i
      · simp [up1Num, mul_div_cancel_left₀ _ hq_ne, Initial.upperFace, Initial.faceUpper₁,
          face, initialOfCoords]
      · simp [up1Num, mul_div_cancel_left₀ _ hq_ne, Initial.upperFace, Initial.faceUpper₁,
          face, initialOfCoords]
      · simp [up1Num, mul_div_cancel_left₀ _ hq_ne, Initial.upperFace, Initial.faceUpper₁,
          face, initialOfCoords]
      · simp [up1Num, mul_div_cancel_left₀ _ hq_ne, Initial.upperFace, Initial.faceUpper₁,
          face, initialOfCoords]
      · change eval z (-lowB R 0 * (lowA R 1 * lowA R 2 * lowA R 3)) / eval z (lowDen R) = _
        simp only [lowDen, map_mul, map_neg]
        rw [show -(eval z (lowB R 0)) * (eval z (lowA R 1) * eval z (lowA R 2) * eval z (lowA R 3)) /
            (eval z (lowA R 0) * eval z (lowA R 1) * eval z (lowA R 2) * eval z (lowA R 3)) =
            -eval z (lowB R 0) / eval z (lowA R 0) by field_simp [h0, h1, h2, h3]]
        rw [hsol 0]; rfl
      · change eval z (-lowB R 1 * (lowA R 0 * lowA R 2 * lowA R 3)) / eval z (lowDen R) = _
        simp only [lowDen, map_mul, map_neg]
        rw [show -(eval z (lowB R 1)) * (eval z (lowA R 0) * eval z (lowA R 2) * eval z (lowA R 3)) /
            (eval z (lowA R 0) * eval z (lowA R 1) * eval z (lowA R 2) * eval z (lowA R 3)) =
            -eval z (lowB R 1) / eval z (lowA R 1) by field_simp [h0, h1, h2, h3]]
        rw [hsol 1]; rfl
      · change eval z (-lowB R 2 * (lowA R 0 * lowA R 1 * lowA R 3)) / eval z (lowDen R) = _
        simp only [lowDen, map_mul, map_neg]
        rw [show -(eval z (lowB R 2)) * (eval z (lowA R 0) * eval z (lowA R 1) * eval z (lowA R 3)) /
            (eval z (lowA R 0) * eval z (lowA R 1) * eval z (lowA R 2) * eval z (lowA R 3)) =
            -eval z (lowB R 2) / eval z (lowA R 2) by field_simp [h0, h1, h2, h3]]
        rw [hsol 2]; rfl
    have hup3_vec : (fun i : Fin 7 => eval z (up3Num R i) / eval z (lowDen R)) =
        (fun i : Fin 7 => (initialOfCoords z).upperFace (evalP R) 2 i.castSucc) := by
      funext i
      have h0 := hA_ne 0; have h1 := hA_ne 1; have h2 := hA_ne 2; have h3 := hA_ne 3
      fin_cases i
      · simp [up3Num, mul_div_cancel_left₀ _ hq_ne, Initial.upperFace, Initial.faceUpper₃,
          face, initialOfCoords]
      · simp [up3Num, mul_div_cancel_left₀ _ hq_ne, Initial.upperFace, Initial.faceUpper₃,
          face, initialOfCoords]
      · simp [up3Num, mul_div_cancel_left₀ _ hq_ne, Initial.upperFace, Initial.faceUpper₃,
          face, initialOfCoords]
      · simp [up3Num, mul_div_cancel_left₀ _ hq_ne, Initial.upperFace, Initial.faceUpper₃,
          face, initialOfCoords]
      · change eval z (-lowB R 0 * (lowA R 1 * lowA R 2 * lowA R 3)) / eval z (lowDen R) = _
        simp only [lowDen, map_mul, map_neg]
        rw [show -(eval z (lowB R 0)) * (eval z (lowA R 1) * eval z (lowA R 2) * eval z (lowA R 3)) /
            (eval z (lowA R 0) * eval z (lowA R 1) * eval z (lowA R 2) * eval z (lowA R 3)) =
            -eval z (lowB R 0) / eval z (lowA R 0) by field_simp [h0, h1, h2, h3]]
        rw [hsol 0]; rfl
      · change eval z (-lowB R 2 * (lowA R 0 * lowA R 1 * lowA R 3)) / eval z (lowDen R) = _
        simp only [lowDen, map_mul, map_neg]
        rw [show -(eval z (lowB R 2)) * (eval z (lowA R 0) * eval z (lowA R 1) * eval z (lowA R 3)) /
            (eval z (lowA R 0) * eval z (lowA R 1) * eval z (lowA R 2) * eval z (lowA R 3)) =
            -eval z (lowB R 2) / eval z (lowA R 2) by field_simp [h0, h1, h2, h3]]
        rw [hsol 2]; rfl
      · change eval z (-lowB R 3 * (lowA R 0 * lowA R 1 * lowA R 2)) / eval z (lowDen R) = _
        simp only [lowDen, map_mul, map_neg]
        rw [show -(eval z (lowB R 3)) * (eval z (lowA R 0) * eval z (lowA R 1) * eval z (lowA R 2)) /
            (eval z (lowA R 0) * eval z (lowA R 1) * eval z (lowA R 2) * eval z (lowA R 3)) =
            -eval z (lowB R 3) / eval z (lowA R 3) by field_simp [h0, h1, h2, h3]]
        rw [hsol 3]; rfl
    -- Relate `pivot7Free` / `const7Free` at `upperFace k` to `slope` / `evalP R (update _ 7 0)`
    have hup_AB : ∀ k : Fin 4,
        eval (fun i : Fin 7 => (initialOfCoords z).upperFace (evalP R) k i.castSucc) (pivot7Free R) =
          slope (evalP R) ((initialOfCoords z).upperFace (evalP R) k) ∧
        eval (fun i : Fin 7 => (initialOfCoords z).upperFace (evalP R) k i.castSucc) (const7Free R) =
          evalP R (update ((initialOfCoords z).upperFace (evalP R) k) 7 0) := fun k => by
      let uf : Fin 7 → K := fun i => (initialOfCoords z).upperFace (evalP R) k i.castSucc
      have hsnoc : ∀ t : K, update ((initialOfCoords z).upperFace (evalP R) k) 7 t =
          Fin.snoc uf t := fun t => by
        ext j; fin_cases j <;> simp [Fin.snoc, uf]
      have hev : ∀ t : K, evalP R (update ((initialOfCoords z).upperFace (evalP R) k) 7 t) =
          t * eval uf (pivot7Free R) + eval uf (const7Free R) := fun t => by
        rw [evalP, hsnoc t]
        conv_lhs => rw [eq_X7_mul_pivot7Free_add_const7Free hR]
        have hcomp : Fin.snoc uf t ∘ Fin.castSucc = uf := by
          funext i; exact Fin.snoc_castSucc _ _ _
        have h7 : (Fin.snoc uf t : Fin 8 → K) 7 = t := by simp [Fin.snoc]
        rw [map_add, map_mul, eval_X, eval_rename, eval_rename, hcomp, h7]
      exact ⟨by rw [slope, hev 1, hev 0]; ring, by rw [hev 0]; ring⟩
    -- Use `O2ConjSInfra.crossPoly_eq_zero_of_genericAgree hR hGA 0 2`
    have hcr := congrArg (MvPolynomial.eval z) (O2ConjSInfra.crossPoly_eq_zero_of_genericAgree hR hGA 0 2)
    rw [crossPoly, map_sub, map_mul, map_mul, map_zero, sub_eq_zero,
      eval_upperB (multiAffine_evalP hR) z 0 (fun j => hreg _),
      eval_upperA (multiAffine_evalP hR) z 0 (fun j => hreg _),
      eval_upperB (multiAffine_evalP hR) z 2 (fun j => hreg _),
      eval_upperA (multiAffine_evalP hR) z 2 (fun j => hreg _)] at hcr
    have hd0 : (∏ j, slope (evalP R) ((initialOfCoords z).lowerFace (upperLow 0 j))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => hreg _
    have hd2 : (∏ j, slope (evalP R) ((initialOfCoords z).lowerFace (upperLow 2 j))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => hreg _
    have hcr' : evalP R (update ((initialOfCoords z).upperFace (evalP R) 0) 7 0) *
        slope (evalP R) ((initialOfCoords z).upperFace (evalP R) 2) =
        slope (evalP R) ((initialOfCoords z).upperFace (evalP R) 0) *
        evalP R (update ((initialOfCoords z).upperFace (evalP R) 2) 7 0) := by
      have hmul : (∏ j, slope (evalP R) ((initialOfCoords z).lowerFace (upperLow 0 j))) *
          (∏ j, slope (evalP R) ((initialOfCoords z).lowerFace (upperLow 2 j))) *
          (evalP R (update ((initialOfCoords z).upperFace (evalP R) 0) 7 0) *
            slope (evalP R) ((initialOfCoords z).upperFace (evalP R) 2) -
            slope (evalP R) ((initialOfCoords z).upperFace (evalP R) 0) *
            evalP R (update ((initialOfCoords z).upperFace (evalP R) 2) 7 0)) = 0 := by
        linear_combination hcr
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hd0 hd2))
    have hev_diff : evZ (lhs - rhs) = 0 := by
      simp only [lhs, rhs, map_sub, map_mul, hev_rat, hup1_vec, hup3_vec,
        (hup_AB 0).1, (hup_AB 0).2, (hup_AB 2).1, (hup_AB 2).2]
      exact sub_eq_zero.mpr hcr'
    have hsurj_z := congrArg evZ hsurj
    rw [map_mul, hev_diff, zero_mul, hevZ_alg] at hsurj_z
    exact hsurj_z.symm
  rw [hp0, map_zero] at hsurj
  have hunit : IsUnit (algebraMap (MvPolynomial (Fin 11) K) L (h ^ n)) :=
    IsLocalization.map_units L (⟨h ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers h)
  exact sub_eq_zero.mp (hunit.mul_left_eq_zero.mp hsurj)

/-! ## Section 3: Exact 7×7 submersive Jacobian minor at the two-plus-two point -/

/-- The two-plus-two point `(x, p, p, r, r, q₀, t, t, t, t, s)` in `K¹¹`. -/
def twoPlusTwoPt (x p r q₀ t s : K) : Fin 11 → K :=
  ![x, p, p, r, r, q₀, t, t, t, t, s]

private theorem pderiv_rename_eq_zero_of_notMem {σ τ : Type*} {f : σ → τ} {m : τ}
    (hm : ∀ a, f a ≠ m) (P : MvPolynomial σ K) : pderiv m (rename f P) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun h => ?_
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (vars_rename f P h)
  exact hm a ha

/-- General diagonal factorization of `ratJacobianDet (up1Num R) (lowDen R) up1Vars` for any
abstract `R : MvPolynomial (Fin 8) K`: the 7×7 minor equals `(lowDen R)^8` times the product
of the three cleared diagonal solve derivatives `(4, 4), (5, 5), (6, 6)`. -/
private theorem ratJacobianDet_up1_eq_prod (R : MvPolynomial (Fin 8) K) :
    ratJacobianDet (up1Num R) (lowDen R) up1Vars =
      (lowDen R) ^ 8 *
        ((lowA R 1 * lowA R 2 * lowA R 3) ^ 2 *
          (lowB R 0 * rename (lowerFaceMap 0) (pderiv 6 (pivot7Free R)) -
            lowA R 0 * rename (lowerFaceMap 0) (pderiv 6 (const7Free R)))) *
        ((lowA R 0 * lowA R 2 * lowA R 3) ^ 2 *
          (lowB R 1 * rename (lowerFaceMap 1) (pderiv 6 (pivot7Free R)) -
            lowA R 1 * rename (lowerFaceMap 1) (pderiv 6 (const7Free R)))) *
        ((lowA R 0 * lowA R 1 * lowA R 3) ^ 2 *
          (lowB R 2 * rename (lowerFaceMap 2) (pderiv 2 (pivot7Free R)) -
            lowA R 2 * rename (lowerFaceMap 2) (pderiv 2 (const7Free R)))) := by
  set Mat : Matrix (Fin 7) (Fin 7) (MvPolynomial (Fin 11) K) := Matrix.of fun i j =>
    lowDen R * pderiv (up1Vars j) (up1Num R i) - up1Num R i * pderiv (up1Vars j) (lowDen R)
  change Mat.det = _
  have htop : ∀ i : Fin 7, i.val < 4 → ∀ j : Fin 7,
      Mat i j = if i = j then (lowDen R) ^ 2 else 0 := by
    intro i hi j
    have hNi : up1Num R i = lowDen R * X (up1Vars i) := by
      fin_cases i <;> first | rfl | (simp at hi)
    simp only [Mat, Matrix.of_apply, hNi]
    have halg : lowDen R * pderiv (up1Vars j) (lowDen R * X (up1Vars i)) -
        lowDen R * X (up1Vars i) * pderiv (up1Vars j) (lowDen R) =
        lowDen R ^ 2 * pderiv (up1Vars j) (X (up1Vars i)) := by
      rw [pderiv_mul]; ring
    rw [halg]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, pderiv_X_of_ne (fun h => hij (up1Vars_injective h))]
  have hrow_alg : ∀ (A B C : MvPolynomial (Fin 11) K) (v : Fin 11),
      (A * C) * pderiv v (-B * C) - (-B * C) * pderiv v (A * C) =
        C ^ 2 * (B * pderiv v A - A * pderiv v B) := fun A B C v => by
    rw [pderiv_mul, pderiv_mul, map_neg]; ring
  have h54 : Mat 5 4 = 0 := by
    have hq_eq : lowDen R = lowA R 1 * (lowA R 0 * lowA R 2 * lowA R 3) := by unfold lowDen; ring
    change lowDen R * pderiv 8 (-lowB R 1 * (lowA R 0 * lowA R 2 * lowA R 3)) -
      (-lowB R 1 * (lowA R 0 * lowA R 2 * lowA R 3)) * pderiv 8 (lowDen R) = 0
    rw [hq_eq, hrow_alg]
    simp only [lowA, lowB]
    rw [pderiv_rename_eq_zero_of_notMem (by decide), pderiv_rename_eq_zero_of_notMem (by decide)]; ring
  have h64 : Mat 6 4 = 0 := by
    have hq_eq : lowDen R = lowA R 2 * (lowA R 0 * lowA R 1 * lowA R 3) := by unfold lowDen; ring
    change lowDen R * pderiv 8 (-lowB R 2 * (lowA R 0 * lowA R 1 * lowA R 3)) -
      (-lowB R 2 * (lowA R 0 * lowA R 1 * lowA R 3)) * pderiv 8 (lowDen R) = 0
    rw [hq_eq, hrow_alg]
    simp only [lowA, lowB]
    rw [pderiv_rename_eq_zero_of_notMem (by decide), pderiv_rename_eq_zero_of_notMem (by decide)]; ring
  have h65 : Mat 6 5 = 0 := by
    have hq_eq : lowDen R = lowA R 2 * (lowA R 0 * lowA R 1 * lowA R 3) := by unfold lowDen; ring
    change lowDen R * pderiv 9 (-lowB R 2 * (lowA R 0 * lowA R 1 * lowA R 3)) -
      (-lowB R 2 * (lowA R 0 * lowA R 1 * lowA R 3)) * pderiv 9 (lowDen R) = 0
    rw [hq_eq, hrow_alg]
    simp only [lowA, lowB]
    rw [pderiv_rename_eq_zero_of_notMem (by decide), pderiv_rename_eq_zero_of_notMem (by decide)]; ring
  have h44 : Mat 4 4 = (lowA R 1 * lowA R 2 * lowA R 3) ^ 2 *
      (lowB R 0 * rename (lowerFaceMap 0) (pderiv 6 (pivot7Free R)) -
        lowA R 0 * rename (lowerFaceMap 0) (pderiv 6 (const7Free R))) := by
    have hq_eq : lowDen R = lowA R 0 * (lowA R 1 * lowA R 2 * lowA R 3) := by unfold lowDen; ring
    change lowDen R * pderiv 8 (-lowB R 0 * (lowA R 1 * lowA R 2 * lowA R 3)) -
      (-lowB R 0 * (lowA R 1 * lowA R 2 * lowA R 3)) * pderiv 8 (lowDen R) = _
    rw [hq_eq, hrow_alg]
    have hpA : pderiv (8 : Fin 11) (lowA R 0) = rename (lowerFaceMap 0) (pderiv 6 (pivot7Free R)) :=
      pderiv_rename (lowerFaceMap_injective 0) 6 (pivot7Free R)
    have hpB : pderiv (8 : Fin 11) (lowB R 0) = rename (lowerFaceMap 0) (pderiv 6 (const7Free R)) :=
      pderiv_rename (lowerFaceMap_injective 0) 6 (const7Free R)
    rw [hpA, hpB]
  have h55 : Mat 5 5 = (lowA R 0 * lowA R 2 * lowA R 3) ^ 2 *
      (lowB R 1 * rename (lowerFaceMap 1) (pderiv 6 (pivot7Free R)) -
        lowA R 1 * rename (lowerFaceMap 1) (pderiv 6 (const7Free R))) := by
    have hq_eq : lowDen R = lowA R 1 * (lowA R 0 * lowA R 2 * lowA R 3) := by unfold lowDen; ring
    change lowDen R * pderiv 9 (-lowB R 1 * (lowA R 0 * lowA R 2 * lowA R 3)) -
      (-lowB R 1 * (lowA R 0 * lowA R 2 * lowA R 3)) * pderiv 9 (lowDen R) = _
    rw [hq_eq, hrow_alg]
    have hpA : pderiv (9 : Fin 11) (lowA R 1) = rename (lowerFaceMap 1) (pderiv 6 (pivot7Free R)) :=
      pderiv_rename (lowerFaceMap_injective 1) 6 (pivot7Free R)
    have hpB : pderiv (9 : Fin 11) (lowB R 1) = rename (lowerFaceMap 1) (pderiv 6 (const7Free R)) :=
      pderiv_rename (lowerFaceMap_injective 1) 6 (const7Free R)
    rw [hpA, hpB]
  have h66 : Mat 6 6 = (lowA R 0 * lowA R 1 * lowA R 3) ^ 2 *
      (lowB R 2 * rename (lowerFaceMap 2) (pderiv 2 (pivot7Free R)) -
        lowA R 2 * rename (lowerFaceMap 2) (pderiv 2 (const7Free R))) := by
    have hq_eq : lowDen R = lowA R 2 * (lowA R 0 * lowA R 1 * lowA R 3) := by unfold lowDen; ring
    change lowDen R * pderiv 3 (-lowB R 2 * (lowA R 0 * lowA R 1 * lowA R 3)) -
      (-lowB R 2 * (lowA R 0 * lowA R 1 * lowA R 3)) * pderiv 3 (lowDen R) = _
    rw [hq_eq, hrow_alg]
    have hpA : pderiv (3 : Fin 11) (lowA R 2) = rename (lowerFaceMap 2) (pderiv 2 (pivot7Free R)) :=
      pderiv_rename (lowerFaceMap_injective 2) 2 (pivot7Free R)
    have hpB : pderiv (3 : Fin 11) (lowB R 2) = rename (lowerFaceMap 2) (pderiv 2 (const7Free R)) :=
      pderiv_rename (lowerFaceMap_injective 2) 2 (const7Free R)
    rw [hpA, hpB]
  have hdet_diag : Mat.det = ∏ i : Fin 7, Mat i i := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    simp only [Matrix.transpose_apply]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 7))]
    · simp
    · intro σ _ hσ
      suffices hprod : ∏ i : Fin 7, Mat i (σ i) = 0 by rw [hprod, mul_zero]
      by_cases h0 : σ 0 ≠ 0
      · exact Finset.prod_eq_zero (mem_univ (0 : Fin 7)) (by rw [htop 0 (by decide) (σ 0)]; simp [h0.symm])
      by_cases h1 : σ 1 ≠ 1
      · exact Finset.prod_eq_zero (mem_univ (1 : Fin 7)) (by rw [htop 1 (by decide) (σ 1)]; simp [h1.symm])
      by_cases h2 : σ 2 ≠ 2
      · exact Finset.prod_eq_zero (mem_univ (2 : Fin 7)) (by rw [htop 2 (by decide) (σ 2)]; simp [h2.symm])
      by_cases h3 : σ 3 ≠ 3
      · exact Finset.prod_eq_zero (mem_univ (3 : Fin 7)) (by rw [htop 3 (by decide) (σ 3)]; simp [h3.symm])
      push Not at h0 h1 h2 h3
      have h6_mem : σ 6 = 4 ∨ σ 6 = 5 ∨ σ 6 = 6 := by
        have ne0 : σ 6 ≠ 0 := fun h => by have := σ.injective (h.trans h0.symm); exact absurd this (by decide)
        have ne1 : σ 6 ≠ 1 := fun h => by have := σ.injective (h.trans h1.symm); exact absurd this (by decide)
        have ne2 : σ 6 ≠ 2 := fun h => by have := σ.injective (h.trans h2.symm); exact absurd this (by decide)
        have ne3 : σ 6 ≠ 3 := fun h => by have := σ.injective (h.trans h3.symm); exact absurd this (by decide)
        revert ne0 ne1 ne2 ne3; generalize σ 6 = v; fin_cases v <;> decide
      rcases h6_mem with h64' | h65' | h66'
      · exact Finset.prod_eq_zero (mem_univ (6 : Fin 7)) (by rw [h64']; exact h64)
      · exact Finset.prod_eq_zero (mem_univ (6 : Fin 7)) (by rw [h65']; exact h65)
      · have h5_mem : σ 5 = 4 ∨ σ 5 = 5 := by
          have ne0 : σ 5 ≠ 0 := fun h => by have := σ.injective (h.trans h0.symm); exact absurd this (by decide)
          have ne1 : σ 5 ≠ 1 := fun h => by have := σ.injective (h.trans h1.symm); exact absurd this (by decide)
          have ne2 : σ 5 ≠ 2 := fun h => by have := σ.injective (h.trans h2.symm); exact absurd this (by decide)
          have ne3 : σ 5 ≠ 3 := fun h => by have := σ.injective (h.trans h3.symm); exact absurd this (by decide)
          have ne6 : σ 5 ≠ 6 := fun h => by have := σ.injective (h.trans h66'.symm); exact absurd this (by decide)
          revert ne0 ne1 ne2 ne3 ne6; generalize σ 5 = v; fin_cases v <;> decide
        rcases h5_mem with h54' | h55'
        · exact Finset.prod_eq_zero (mem_univ (5 : Fin 7)) (by rw [h54']; exact h54)
        · exfalso; apply hσ; ext i
          have h44' : σ 4 = 4 := by
            have ne0 : σ 4 ≠ 0 := fun h => by have := σ.injective (h.trans h0.symm); exact absurd this (by decide)
            have ne1 : σ 4 ≠ 1 := fun h => by have := σ.injective (h.trans h1.symm); exact absurd this (by decide)
            have ne2 : σ 4 ≠ 2 := fun h => by have := σ.injective (h.trans h2.symm); exact absurd this (by decide)
            have ne3 : σ 4 ≠ 3 := fun h => by have := σ.injective (h.trans h3.symm); exact absurd this (by decide)
            have ne5 : σ 4 ≠ 5 := fun h => by have := σ.injective (h.trans h55'.symm); exact absurd this (by decide)
            have ne6 : σ 4 ≠ 6 := fun h => by have := σ.injective (h.trans h66'.symm); exact absurd this (by decide)
            revert ne0 ne1 ne2 ne3 ne5 ne6; generalize σ 4 = v; fin_cases v <;> decide
          fin_cases i <;> simp [h0, h1, h2, h3, h44', h55', h66']
    · intro h; exact absurd (mem_univ _) h
  rw [hdet_diag, Fin.prod_univ_seven, htop 0 (by decide) 0, htop 1 (by decide) 1,
    htop 2 (by decide) 2, htop 3 (by decide) 3, h44, h55, h66]
  simp only [↓reduceIte]
  ring

/-- **Exact 7×7 submersive minor of `up₁` at the two-plus-two point (40.3)**:
`eval w (lowDen R * ratJacobianDet (up1Num R) (lowDen R) up1Vars)` is nonzero whenever `κ ≠ 0`,
`N₁₀ ≠ 0`, `m(p, t) ≠ 0`, `m(r, t) ≠ 0`, `p ≠ r`, `κ x + c ≠ q₀`, and `κ x + c ≠ s`. -/
theorem eval_ratJacobianDet_up1_twoPlusTwo_ne_zero
    {M : Fin 3 → Fin 3 → K} {N01 N10 κ c : K} (hκ : κ ≠ 0) (hN10 : N10 ≠ 0)
    {x p r q₀ t s : K} (hmp : mEval M p t ≠ 0) (hmr : mEval M r t ≠ 0)
    (hpr : p ≠ r) (hxq : κ * x + c ≠ q₀) (hxs : κ * x + c ≠ s) :
    let R := d1Rule M N01 N10 κ c
    eval (twoPlusTwoPt x p r q₀ t s) (lowDen R * ratJacobianDet (up1Num R) (lowDen R) up1Vars) ≠ 0 := by
  intro R
  set w := twoPlusTwoPt x p r q₀ t s
  have hR : PolyMA R := polyMA_d1Rule M N01 N10 κ c
  have hA0 : eval w (lowA R 0) = -κ⁻¹ * (κ * x + c - q₀) * mEval M p t := by
    rw [lowA, eval_rename]
    have hc : w ∘ lowerFaceMap 0 = ![x, p, p, r, q₀, t, t] := by funext i; fin_cases i <;> rfl
    rw [hc]
    simpa [R] using twoPlusTwo_lower123_pivot (A := K) M N01 N10 κ c x p r q₀ t
  have hA1 : eval w (lowA R 1) = -κ⁻¹ * (κ * x + c - q₀) * mEval M p t := by
    rw [lowA, eval_rename]
    have hc : w ∘ lowerFaceMap 1 = ![x, p, p, r, q₀, t, t] := by funext i; fin_cases i <;> rfl
    rw [hc]
    simpa [R] using twoPlusTwo_lower123_pivot (A := K) M N01 N10 κ c x p r q₀ t
  have hA2 : eval w (lowA R 2) = -κ⁻¹ * (κ * x + c - s) * mEval M r t := by
    rw [lowA, eval_rename]
    have hc : w ∘ lowerFaceMap 2 = ![x, p, r, r, t, t, s] := by funext i; fin_cases i <;> rfl
    rw [hc]
    simpa [R] using lower134_pivot (A := K) M N01 N10 κ c x p r t s
  have hA3 : eval w (lowA R 3) = -κ⁻¹ * (κ * x + c - s) * mEval M r t := by
    rw [lowA, eval_rename]
    have hc : w ∘ lowerFaceMap 3 = ![x, p, r, r, t, t, s] := by funext i; fin_cases i <;> rfl
    rw [hc]
    simpa [R] using lower134_pivot (A := K) M N01 N10 κ c x p r t s
  have hA0_ne : eval w (lowA R 0) ≠ 0 := by
    rw [hA0]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hκ)) (sub_ne_zero.mpr hxq)) hmp
  have hA1_ne : eval w (lowA R 1) ≠ 0 := by
    rw [hA1]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hκ)) (sub_ne_zero.mpr hxq)) hmp
  have hA2_ne : eval w (lowA R 2) ≠ 0 := by
    rw [hA2]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hκ)) (sub_ne_zero.mpr hxs)) hmr
  have hA3_ne : eval w (lowA R 3) ≠ 0 := by
    rw [hA3]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hκ)) (sub_ne_zero.mpr hxs)) hmr
  have hq_ne : eval w (lowDen R) ≠ 0 := by
    simp only [lowDen, map_mul]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero hA0_ne hA1_ne) hA2_ne) hA3_ne
  have hroot0 : (κ * r + c) * eval ![x, p, p, r, q₀, t, t] (pivot7Free R) +
      eval ![x, p, p, r, q₀, t, t] (const7Free R) = 0 := by
    have h1 := twoPlusTwo_lower123_root (A := K) M N01 N10 κ c hκ x p r q₀ t
    change aeval ![x, p, p, r, q₀, t, t, κ * r + c] R = 0 at h1
    have hsnoc : Fin.snoc ![x, p, p, r, q₀, t, t] (κ * r + c) =
        ![x, p, p, r, q₀, t, t, κ * r + c] := by funext i; fin_cases i <;> rfl
    rw [← hsnoc] at h1
    change aeval _ R = 0 at h1
    conv_lhs at h1 => rw [eq_X7_mul_pivot7Free_add_const7Free hR]
    have hcomp : Fin.snoc ![x, p, p, r, q₀, t, t] (κ * r + c) ∘ Fin.castSucc =
        ![x, p, p, r, q₀, t, t] := by funext i; exact Fin.snoc_castSucc _ _ _
    have h7 : (Fin.snoc ![x, p, p, r, q₀, t, t] (κ * r + c) : Fin 8 → K) 7 = κ * r + c := by
      simp [Fin.snoc]
    rw [map_add, map_mul, aeval_X, aeval_rename, aeval_rename, hcomp, h7] at h1
    simpa [aeval_eq_eval] using h1
  have hroot2 : (κ * p + c) * eval ![x, p, r, r, t, t, s] (pivot7Free R) +
      eval ![x, p, r, r, t, t, s] (const7Free R) = 0 := by
    have h1 := lower134_root (A := K) M N01 N10 κ c hκ x p r t s
    change aeval ![x, p, r, r, t, t, s, κ * p + c] R = 0 at h1
    have hsnoc : Fin.snoc ![x, p, r, r, t, t, s] (κ * p + c) =
        ![x, p, r, r, t, t, s, κ * p + c] := by funext i; fin_cases i <;> rfl
    rw [← hsnoc] at h1
    change aeval _ R = 0 at h1
    conv_lhs at h1 => rw [eq_X7_mul_pivot7Free_add_const7Free hR]
    have hcomp : Fin.snoc ![x, p, r, r, t, t, s] (κ * p + c) ∘ Fin.castSucc =
        ![x, p, r, r, t, t, s] := by funext i; exact Fin.snoc_castSucc _ _ _
    have h7 : (Fin.snoc ![x, p, r, r, t, t, s] (κ * p + c) : Fin 8 → K) 7 = κ * p + c := by
      simp [Fin.snoc]
    rw [map_add, map_mul, aeval_X, aeval_rename, aeval_rename, hcomp, h7] at h1
    simpa [aeval_eq_eval] using h1
  have hcl0 : eval w (lowB R 0 * rename (lowerFaceMap 0) (pderiv 6 (pivot7Free R)) -
      lowA R 0 * rename (lowerFaceMap 0) (pderiv 6 (const7Free R))) ≠ 0 := by
    rw [map_sub, map_mul, map_mul, lowA, lowB, eval_rename, eval_rename, eval_rename, eval_rename]
    have hc : w ∘ lowerFaceMap 0 = ![x, p, p, r, q₀, t, t] := by funext i; fin_cases i <;> rfl
    rw [hc]
    have hcl := cleared_solve_pderiv_at_root (A := K) hR ![x, p, p, r, q₀, t, t] (κ * r + c) hroot0 6
    have hsnoc : Fin.snoc ![x, p, p, r, q₀, t, t] (κ * r + c) =
        ![x, p, p, r, q₀, t, t, κ * r + c] := by funext i; fin_cases i <;> rfl
    rw [hsnoc] at hcl
    have hpd := twoPlusTwo_lower123_pderiv (A := K) M N01 N10 κ c hκ x p r q₀ t 6
    simp only [aeval_eq_eval, Matrix.cons_val] at hcl hpd
    change eval ![x, p, p, r, q₀, t, t, κ * r + c] (pderiv (Fin.castSucc 6) R) =
      (κ * x + c - q₀) * (-N10 * (p - r) ^ 2) at hpd
    rw [hcl, hpd]
    have hA0' : eval ![x, p, p, r, q₀, t, t] (pivot7Free R) ≠ 0 := by
      rw [← hc, ← eval_rename]; exact hA0_ne
    exact mul_ne_zero (neg_ne_zero.mpr hA0')
      (mul_ne_zero (sub_ne_zero.mpr hxq) (mul_ne_zero (neg_ne_zero.mpr hN10) (pow_ne_zero 2 (sub_ne_zero.mpr hpr))))
  have hcl1 : eval w (lowB R 1 * rename (lowerFaceMap 1) (pderiv 6 (pivot7Free R)) -
      lowA R 1 * rename (lowerFaceMap 1) (pderiv 6 (const7Free R))) ≠ 0 := by
    rw [map_sub, map_mul, map_mul, lowA, lowB, eval_rename, eval_rename, eval_rename, eval_rename]
    have hc : w ∘ lowerFaceMap 1 = ![x, p, p, r, q₀, t, t] := by funext i; fin_cases i <;> rfl
    rw [hc]
    have hcl := cleared_solve_pderiv_at_root (A := K) hR ![x, p, p, r, q₀, t, t] (κ * r + c) hroot0 6
    have hsnoc : Fin.snoc ![x, p, p, r, q₀, t, t] (κ * r + c) =
        ![x, p, p, r, q₀, t, t, κ * r + c] := by funext i; fin_cases i <;> rfl
    rw [hsnoc] at hcl
    have hpd := twoPlusTwo_lower123_pderiv (A := K) M N01 N10 κ c hκ x p r q₀ t 6
    simp only [aeval_eq_eval, Matrix.cons_val] at hcl hpd
    change eval ![x, p, p, r, q₀, t, t, κ * r + c] (pderiv (Fin.castSucc 6) R) =
      (κ * x + c - q₀) * (-N10 * (p - r) ^ 2) at hpd
    rw [hcl, hpd]
    have hA1' : eval ![x, p, p, r, q₀, t, t] (pivot7Free R) ≠ 0 := by
      rw [← hc, ← eval_rename]; exact hA1_ne
    exact mul_ne_zero (neg_ne_zero.mpr hA1')
      (mul_ne_zero (sub_ne_zero.mpr hxq) (mul_ne_zero (neg_ne_zero.mpr hN10) (pow_ne_zero 2 (sub_ne_zero.mpr hpr))))
  have hcl2 : eval w (lowB R 2 * rename (lowerFaceMap 2) (pderiv 2 (pivot7Free R)) -
      lowA R 2 * rename (lowerFaceMap 2) (pderiv 2 (const7Free R))) ≠ 0 := by
    rw [map_sub, map_mul, map_mul, lowA, lowB, eval_rename, eval_rename, eval_rename, eval_rename]
    have hc : w ∘ lowerFaceMap 2 = ![x, p, r, r, t, t, s] := by funext i; fin_cases i <;> rfl
    rw [hc]
    have hcl := cleared_solve_pderiv_at_root (A := K) hR ![x, p, r, r, t, t, s] (κ * p + c) hroot2 2
    have hsnoc : Fin.snoc ![x, p, r, r, t, t, s] (κ * p + c) =
        ![x, p, r, r, t, t, s, κ * p + c] := by funext i; fin_cases i <;> rfl
    rw [hsnoc] at hcl
    have hpd := twoPlusTwo_lower134_pderiv (A := K) M N01 N10 κ c hκ x p r t s 2
    simp only [aeval_eq_eval, Matrix.cons_val] at hcl hpd
    change eval ![x, p, r, r, t, t, s, κ * p + c] (pderiv (Fin.castSucc 2) R) =
      (κ * x + c - s) * -mEval M p t at hpd
    rw [hcl, hpd]
    have hA2' : eval ![x, p, r, r, t, t, s] (pivot7Free R) ≠ 0 := by
      rw [← hc, ← eval_rename]; exact hA2_ne
    exact mul_ne_zero (neg_ne_zero.mpr hA2')
      (mul_ne_zero (sub_ne_zero.mpr hxs) (neg_ne_zero.mpr hmp))
  rw [ratJacobianDet_up1_eq_prod R]
  simp only [map_mul, map_pow]
  refine mul_ne_zero hq_ne (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 8 hq_ne) ?_) ?_) ?_)
  · exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hA1_ne hA2_ne) hA3_ne)) hcl0
  · exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hA0_ne hA2_ne) hA3_ne)) hcl1
  · exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hA0_ne hA1_ne) hA3_ne)) hcl2

/-! ## Section 4: Nonzero-coupling exclusion (`N₁₀ ≠ 0` and `N₀₁ ≠ 0` → `False`) -/

/-- The 8-parameter singular family `x₃ = x₄ = r, x₁₃ = x₁₄ = t₁, x₂₃ = x₂₄ = t₂` of §40,
as an algebra homomorphism `MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 8) K`
(parameters `0=x, 1=a, 2=b, 3=r, 4=q₀, 5=t₁, 6=t₂, 7=s`). -/
def fam8Hom : MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 8) K :=
  aeval ![X 0, X 1, X 2, X 3, X 3, X 4, X 5, X 5, X 6, X 6, X 7]

/-- Abstract triangular algebraic independence for the 7 upper-face-3 rational functions
`![X 3, X 5, X 6, X 7, P, κ X 1 + c, κ X 2 + c]` in `RatFn (Fin 8) K`, given `∂₀ P ≠ 0` and `κ ≠ 0`. -/
private theorem algebraicIndependent_d1_up3 [CharZero K] {κ c : K} (hκ : κ ≠ 0)
    (P : RatFn (Fin 8) K) (hP_dep : ratDeriv (0 : Fin 8) P ≠ 0) :
    AlgebraicIndependent K
      (![algebraMap (MvPolynomial (Fin 8) K) (RatFn (Fin 8) K) (X 3),
         algebraMap (MvPolynomial (Fin 8) K) (RatFn (Fin 8) K) (X 5),
         algebraMap (MvPolynomial (Fin 8) K) (RatFn (Fin 8) K) (X 6),
         algebraMap (MvPolynomial (Fin 8) K) (RatFn (Fin 8) K) (X 7),
         P,
         algebraMap K (RatFn (Fin 8) K) κ *
           algebraMap (MvPolynomial (Fin 8) K) (RatFn (Fin 8) K) (X 1) +
           algebraMap K (RatFn (Fin 8) K) c,
         algebraMap K (RatFn (Fin 8) K) κ *
           algebraMap (MvPolynomial (Fin 8) K) (RatFn (Fin 8) K) (X 2) +
           algebraMap K (RatFn (Fin 8) K) c] : Fin 7 → RatFn (Fin 8) K) := by
  let T := RatFn (Fin 8) K
  have hCharT : CharZero T := charZero_of_injective_algebraMap (algebraMap K T).injective
  have hrd_X : ∀ a b : Fin 8,
      ratDeriv a (algebraMap (MvPolynomial (Fin 8) K) T (X b)) = if a = b then 1 else 0 := by
    intro a b
    rw [ratDeriv_algebraMap, pderiv_X]
    by_cases h : a = b
    · subst h; simp
    · simp [h]
  have hrd_aff : ∀ a b : Fin 8,
      ratDeriv a (algebraMap K T κ * algebraMap (MvPolynomial (Fin 8) K) T (X b) +
        algebraMap K T c) = if a = b then algebraMap K T κ else 0 := by
    intro a b
    rw [map_add, Derivation.leibniz, Derivation.map_algebraMap, Derivation.map_algebraMap, hrd_X]
    split_ifs <;> simp
  have hrd_X_ne : ∀ {a b : Fin 8}, a ≠ b →
      ratDeriv a (algebraMap (MvPolynomial (Fin 8) K) T (X b)) = 0 := fun h => by
    rw [hrd_X]; simp [h]
  have hrd_aff_ne : ∀ {a b : Fin 8}, a ≠ b →
      ratDeriv a (algebraMap K T κ * algebraMap (MvPolynomial (Fin 8) K) T (X b) +
        algebraMap K T c) = 0 := fun h => by
    rw [hrd_aff]; simp [h]
  have hκT : algebraMap K T κ ≠ 0 := (map_ne_zero_iff _ (algebraMap K T).injective).mpr hκ
  let ψ : Fin 7 → T :=
    ![P, algebraMap (MvPolynomial (Fin 8) K) T (X 5), algebraMap (MvPolynomial (Fin 8) K) T (X 6),
      algebraMap (MvPolynomial (Fin 8) K) T (X 7), algebraMap (MvPolynomial (Fin 8) K) T (X 3),
      algebraMap K T κ * algebraMap (MvPolynomial (Fin 8) K) T (X 1) + algebraMap K T c,
      algebraMap K T κ * algebraMap (MvPolynomial (Fin 8) K) T (X 2) + algebraMap K T c]
  have hind_ψ : AlgebraicIndependent K ψ := by
    let priv : Fin 7 → Fin 8 := ![0, 5, 6, 7, 3, 1, 2]
    refine algebraicIndependent_of_triangular ψ (fun k => ratDeriv (priv k)) ?_ ?_
    · intro k
      fin_cases k
      · exact hP_dep
      · change ratDeriv 5 (algebraMap (MvPolynomial (Fin 8) K) T (X 5)) ≠ 0; rw [hrd_X]; simp
      · change ratDeriv 6 (algebraMap (MvPolynomial (Fin 8) K) T (X 6)) ≠ 0; rw [hrd_X]; simp
      · change ratDeriv 7 (algebraMap (MvPolynomial (Fin 8) K) T (X 7)) ≠ 0; rw [hrd_X]; simp
      · change ratDeriv 3 (algebraMap (MvPolynomial (Fin 8) K) T (X 3)) ≠ 0; rw [hrd_X]; simp
      · change ratDeriv 1 (algebraMap K T κ * algebraMap (MvPolynomial (Fin 8) K) T (X 1) +
          algebraMap K T c) ≠ 0; rw [hrd_aff]; simpa using hκT
      · change ratDeriv 2 (algebraMap K T κ * algebraMap (MvPolynomial (Fin 8) K) T (X 2) +
          algebraMap K T c) ≠ 0; rw [hrd_aff]; simpa using hκT
    · intro k i hki
      fin_cases i
      · exfalso; revert hki; fin_cases k <;> decide
      · change ratDeriv (priv k) (algebraMap (MvPolynomial (Fin 8) K) T (X 5)) = 0
        exact hrd_X_ne (by revert hki; fin_cases k <;> decide)
      · change ratDeriv (priv k) (algebraMap (MvPolynomial (Fin 8) K) T (X 6)) = 0
        exact hrd_X_ne (by revert hki; fin_cases k <;> decide)
      · change ratDeriv (priv k) (algebraMap (MvPolynomial (Fin 8) K) T (X 7)) = 0
        exact hrd_X_ne (by revert hki; fin_cases k <;> decide)
      · change ratDeriv (priv k) (algebraMap (MvPolynomial (Fin 8) K) T (X 3)) = 0
        exact hrd_X_ne (by revert hki; fin_cases k <;> decide)
      · change ratDeriv (priv k) (algebraMap K T κ * algebraMap (MvPolynomial (Fin 8) K) T (X 1) +
          algebraMap K T c) = 0
        exact hrd_aff_ne (by revert hki; fin_cases k <;> decide)
      · change ratDeriv (priv k) (algebraMap K T κ * algebraMap (MvPolynomial (Fin 8) K) T (X 2) +
          algebraMap K T c) = 0
        exact hrd_aff_ne (by revert hki; fin_cases k <;> decide)
  have hcomp :
      ![algebraMap (MvPolynomial (Fin 8) K) T (X 3), algebraMap (MvPolynomial (Fin 8) K) T (X 5),
        algebraMap (MvPolynomial (Fin 8) K) T (X 6), algebraMap (MvPolynomial (Fin 8) K) T (X 7),
        P, algebraMap K T κ * algebraMap (MvPolynomial (Fin 8) K) T (X 1) + algebraMap K T c,
        algebraMap K T κ * algebraMap (MvPolynomial (Fin 8) K) T (X 2) + algebraMap K T c] =
      ψ ∘ Equiv.swap 0 4 := by
    funext i; fin_cases i <;> rfl
  change AlgebraicIndependent K
    ![algebraMap (MvPolynomial (Fin 8) K) T (X 3), algebraMap (MvPolynomial (Fin 8) K) T (X 5),
      algebraMap (MvPolynomial (Fin 8) K) T (X 6), algebraMap (MvPolynomial (Fin 8) K) T (X 7),
      P, algebraMap K T κ * algebraMap (MvPolynomial (Fin 8) K) T (X 1) + algebraMap K T c,
      algebraMap K T κ * algebraMap (MvPolynomial (Fin 8) K) T (X 2) + algebraMap K T c]
  rw [hcomp]
  exact hind_ψ.comp (Equiv.swap 0 4) (Equiv.swap 0 4).injective

/-- **Theorem 40.1 (nonzero coupling, `N₁₀ ≠ 0`)**: no irreducible, full-support, GA alternating
D1 rule (40.1) with `κ ≠ 0`, `M ≠ 0`, and `N₁₀ ≠ 0` exists over a characteristic-zero field `K`. -/
theorem d1_nonzero_N10_false [CharZero K] {M : Fin 3 → Fin 3 → K} {N01 N10 κ c : K}
    (hκ : κ ≠ 0) (hM : M ≠ 0) (hN10 : N10 ≠ 0)
    (hGood : GoodRule (d1Rule M N01 N10 κ c)) : False := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  set R := d1Rule M N01 N10 κ c
  obtain ⟨hR, hIrr, hvars, hGA⟩ := hGood
  have h7 : (7 : Fin 8) ∈ R.vars := hvars ▸ mem_univ 7
  -- Set up the localization element `h = lowDen R * ratJacobianDet (up1Num R) (lowDen R) up1Vars`
  set h : MvPolynomial (Fin 11) K :=
    lowDen R * ratJacobianDet (up1Num R) (lowDen R) up1Vars
  have hdvd_q : lowDen R ∣ h := dvd_mul_right _ _
  -- Show `fam8Hom h ≠ 0` (and hence `h ≠ 0`) by evaluating at the two-plus-two point
  obtain ⟨x, p, r, q₀, t, s, hmp, hmr, hpr, hxq, hxs⟩ :=
    exists_twoPlusTwo_generic_point hM hκ
  have hw_ne : eval (twoPlusTwoPt x p r q₀ t s) h ≠ 0 :=
    eval_ratJacobianDet_up1_twoPlusTwo_ne_zero hκ hN10 hmp hmr hpr hxq hxs
  have hfam8_h_ne : fam8Hom h ≠ 0 := by
    intro h0
    have hcomp : (aeval ![x, p, p, r, q₀, t, t, s] : MvPolynomial (Fin 8) K →ₐ[K] K).comp
        fam8Hom = aeval (twoPlusTwoPt x p r q₀ t s) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [fam8Hom, twoPlusTwoPt]
    have hev := AlgHom.congr_fun hcomp h
    simp only [AlgHom.comp_apply, h0, map_zero, aeval_eq_eval] at hev
    exact hw_ne hev.symm
  have hh_ne : h ≠ 0 := fun h0 => hfam8_h_ne (by rw [h0, map_zero])
  -- Lift `fam8Hom` to `π : Localization.Away h →+* RatFn (Fin 8) K`
  set T := RatFn (Fin 8) K
  let fam8T : MvPolynomial (Fin 11) K →+* T :=
    (algebraMap (MvPolynomial (Fin 8) K) T).comp fam8Hom.toRingHom
  have hunit_h : IsUnit (fam8T h) :=
    isUnit_iff_ne_zero.mpr
      (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hfam8_h_ne))
  let π : Localization.Away h →+* T := IsLocalization.Away.lift h hunit_h
  have hπ_alg : ∀ f : MvPolynomial (Fin 11) K,
      π (algebraMap _ (Localization.Away h) f) = algebraMap _ T (fam8Hom f) := fun f =>
    IsLocalization.Away.lift_eq h hunit_h f
  -- Check `fam8Hom (lowDen R) ≠ 0` and each `fam8Hom (lowA R ℓ) ≠ 0`
  have hfam8_q_ne : fam8Hom (lowDen R) ≠ 0 := by
    intro h0; exact hfam8_h_ne (by simp [h, map_mul, h0])
  have hfam8_A_ne : ∀ ℓ : Fin 4, fam8Hom (lowA R ℓ) ≠ 0 := by
    intro ℓ
    simp only [lowDen, map_mul] at hfam8_q_ne
    fin_cases ℓ
    · exact left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hfam8_q_ne))
    · exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hfam8_q_ne))
    · exact right_ne_zero_of_mul (left_ne_zero_of_mul hfam8_q_ne)
    · exact right_ne_zero_of_mul hfam8_q_ne
  -- Helper: `π (ratLocMapHom N hdvd_q (X i)) = ratio (fam8Hom (N i)) (fam8Hom (lowDen R))`
  have hπ_rat_X : ∀ (N : Fin 7 → MvPolynomial (Fin 11) K) (i : Fin 7),
      π (ratLocMapHom N hdvd_q (X i)) = ratio (fam8Hom (N i)) (fam8Hom (lowDen R)) := fun N i => by
    have hmul := congrArg π (ratLocHom_X_mul_q N hdvd_q (Localization.Away h) i)
    rw [map_mul, hπ_alg, hπ_alg] at hmul
    have hqT : algebraMap (MvPolynomial (Fin 8) K) T (fam8Hom (lowDen R)) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hfam8_q_ne)
    rw [ratio, eq_div_iff hqT]
    exact hmul
  have hπ_rat_eq : ∀ (N : Fin 7 → MvPolynomial (Fin 11) K),
      π.comp (ratLocMapHom N hdvd_q) =
        (aeval (fun i => ratio (fam8Hom (N i)) (fam8Hom (lowDen R))) :
          MvPolynomial (Fin 7) K →ₐ[K] T).toRingHom := fun N => by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
      rw [ratLocMapHom, ratLocHom_C, hπ_alg, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
        ← IsScalarTower.algebraMap_apply]
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
      exact hπ_rat_X N i
  -- Compute `fam8Hom` of the four lower faces and roots on `134`, `234`
  have hfam8_face01 : fam8Hom (lowA R 1) = fam8Hom (lowA R 0) ∧
      fam8Hom (lowB R 1) = fam8Hom (lowB R 0) := by
    have hcomp : (fam8Hom (K := K)).comp (rename (R := K) (lowerFaceMap 1)) =
        (fam8Hom (K := K)).comp (rename (R := K) (lowerFaceMap 0)) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [fam8Hom, lowerFaceMap]
    exact ⟨AlgHom.congr_fun hcomp (pivot7Free R), AlgHom.congr_fun hcomp (const7Free R)⟩
  have hroot_134 : (C κ * X 1 + C c : MvPolynomial (Fin 8) K) * fam8Hom (lowA R 2) +
      fam8Hom (lowB R 2) = 0 := by
    have h1 := lower134_root (A := MvPolynomial (Fin 8) K) M N01 N10 κ c hκ
      (X 0) (X 1) (X 3) (X 5) (X 7)
    have hsnoc : Fin.snoc (![X 0, X 1, X 3, X 3, X 5, X 5, X 7] : Fin 7 → MvPolynomial (Fin 8) K)
        (C κ * X 1 + C c) =
        ![X 0, X 1, X 3, X 3, X 5, X 5, X 7, algebraMap K (MvPolynomial (Fin 8) K) κ * X 1 +
          algebraMap K (MvPolynomial (Fin 8) K) c] := by
      funext i; fin_cases i <;> simp [MvPolynomial.algebraMap_eq]
    rw [← hsnoc] at h1
    change aeval _ R = 0 at h1
    conv_lhs at h1 => rw [eq_X7_mul_pivot7Free_add_const7Free hR]
    have hcomp : Fin.snoc (![X 0, X 1, X 3, X 3, X 5, X 5, X 7] : Fin 7 → MvPolynomial (Fin 8) K)
        (C κ * X 1 + C c) ∘ Fin.castSucc = ![X 0, X 1, X 3, X 3, X 5, X 5, X 7] := by
      funext i; exact Fin.snoc_castSucc _ _ _
    have h7 : (Fin.snoc (![X 0, X 1, X 3, X 3, X 5, X 5, X 7] : Fin 7 → MvPolynomial (Fin 8) K)
        (C κ * X 1 + C c) : Fin 8 → MvPolynomial (Fin 8) K) 7 = C κ * X 1 + C c := by
      simp [Fin.snoc]
    rw [map_add, map_mul, aeval_X, aeval_rename, aeval_rename, hcomp, h7] at h1
    have hface2 : fam8Hom.comp (rename (lowerFaceMap 2)) =
        aeval (![X 0, X 1, X 3, X 3, X 5, X 5, X 7] : Fin 7 → MvPolynomial (Fin 8) K) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [fam8Hom, lowerFaceMap]
    rw [lowA, lowB, ← AlgHom.comp_apply, ← AlgHom.comp_apply, hface2]
    exact h1
  have hroot_234 : (C κ * X 2 + C c : MvPolynomial (Fin 8) K) * fam8Hom (lowA R 3) +
      fam8Hom (lowB R 3) = 0 := by
    have h1 := lower134_root (A := MvPolynomial (Fin 8) K) M N01 N10 κ c hκ
      (X 0) (X 2) (X 3) (X 6) (X 7)
    have hsnoc : Fin.snoc (![X 0, X 2, X 3, X 3, X 6, X 6, X 7] : Fin 7 → MvPolynomial (Fin 8) K)
        (C κ * X 2 + C c) =
        ![X 0, X 2, X 3, X 3, X 6, X 6, X 7, algebraMap K (MvPolynomial (Fin 8) K) κ * X 2 +
          algebraMap K (MvPolynomial (Fin 8) K) c] := by
      funext i; fin_cases i <;> simp [MvPolynomial.algebraMap_eq]
    rw [← hsnoc] at h1
    change aeval _ R = 0 at h1
    conv_lhs at h1 => rw [eq_X7_mul_pivot7Free_add_const7Free hR]
    have hcomp : Fin.snoc (![X 0, X 2, X 3, X 3, X 6, X 6, X 7] : Fin 7 → MvPolynomial (Fin 8) K)
        (C κ * X 2 + C c) ∘ Fin.castSucc = ![X 0, X 2, X 3, X 3, X 6, X 6, X 7] := by
      funext i; exact Fin.snoc_castSucc _ _ _
    have h7 : (Fin.snoc (![X 0, X 2, X 3, X 3, X 6, X 6, X 7] : Fin 7 → MvPolynomial (Fin 8) K)
        (C κ * X 2 + C c) : Fin 8 → MvPolynomial (Fin 8) K) 7 = C κ * X 2 + C c := by
      simp [Fin.snoc]
    rw [map_add, map_mul, aeval_X, aeval_rename, aeval_rename, hcomp, h7] at h1
    have hface3 : fam8Hom.comp (rename (lowerFaceMap 3)) =
        aeval (![X 0, X 2, X 3, X 3, X 6, X 6, X 7] : Fin 7 → MvPolynomial (Fin 8) K) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [fam8Hom, lowerFaceMap]
    rw [lowA, lowB, ← AlgHom.comp_apply, ← AlgHom.comp_apply, hface3]
    exact h1
  -- Helpers for ratios in `T`
  have hAT : ∀ ℓ : Fin 4, algebraMap (MvPolynomial (Fin 8) K) T (fam8Hom (lowA R ℓ)) ≠ 0 := fun ℓ =>
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero (hfam8_A_ne ℓ))
  have hqT : algebraMap (MvPolynomial (Fin 8) K) T (fam8Hom (lowDen R)) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hfam8_q_ne)
  let P : T := ratio (-fam8Hom (lowB R 0)) (fam8Hom (lowA R 0))
  have hy2 : ratio (-fam8Hom (lowB R 2)) (fam8Hom (lowA R 2)) =
      algebraMap K T κ * algebraMap (MvPolynomial (Fin 8) K) T (X 1) + algebraMap K T c := by
    rw [ratio, div_eq_iff (hAT 2)]
    have h1 := congrArg (algebraMap (MvPolynomial (Fin 8) K) T) hroot_134
    simp only [map_add, map_mul, map_zero, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply] at h1
    rw [map_neg]; linear_combination -h1
  have hy3 : ratio (-fam8Hom (lowB R 3)) (fam8Hom (lowA R 3)) =
      algebraMap K T κ * algebraMap (MvPolynomial (Fin 8) K) T (X 2) + algebraMap K T c := by
    rw [ratio, div_eq_iff (hAT 3)]
    have h1 := congrArg (algebraMap (MvPolynomial (Fin 8) K) T) hroot_234
    simp only [map_add, map_mul, map_zero, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply] at h1
    rw [map_neg]; linear_combination -h1
  have hratio_var : ∀ v : Fin 11,
      ratio (fam8Hom (lowDen R * X v)) (fam8Hom (lowDen R)) =
        algebraMap (MvPolynomial (Fin 8) K) T (fam8Hom (X v)) := fun v => by
    rw [map_mul, ratio, map_mul, mul_div_cancel_left₀ _ hqT]
  have hcancel : ∀ (B A C : MvPolynomial (Fin 11) K),
      algebraMap (MvPolynomial (Fin 8) K) T (fam8Hom C) ≠ 0 →
      ratio (fam8Hom (-B * C)) (fam8Hom (A * C)) = ratio (-fam8Hom B) (fam8Hom A) := fun B A C hC => by
    simp only [ratio, map_mul, map_neg]
    exact mul_div_mul_right _ _ hC
  -- (1) `hzero`: `π (ratLocMapHom (up1Num R) hdvd_q (pivot7Free R)) = 0`
  have hzero : π (ratLocMapHom (up1Num R) hdvd_q (pivot7Free R)) = 0 := by
    have hfun : (fun i : Fin 7 => ratio (fam8Hom (up1Num R i)) (fam8Hom (lowDen R))) =
        ![algebraMap (MvPolynomial (Fin 8) K) T (X 1), algebraMap (MvPolynomial (Fin 8) K) T (X 4),
          algebraMap (MvPolynomial (Fin 8) K) T (X 5), algebraMap (MvPolynomial (Fin 8) K) T (X 5),
          P, P, algebraMap K T κ * algebraMap (MvPolynomial (Fin 8) K) T (X 1) + algebraMap K T c] := by
      have h0 := hAT 0; have h1 := hAT 1; have h2 := hAT 2; have h3 := hAT 3
      funext i; fin_cases i
      · change ratio (fam8Hom (lowDen R * X 1)) (fam8Hom (lowDen R)) = _; rw [hratio_var]; simp [fam8Hom]
      · change ratio (fam8Hom (lowDen R * X 5)) (fam8Hom (lowDen R)) = _; rw [hratio_var]; simp [fam8Hom]
      · change ratio (fam8Hom (lowDen R * X 6)) (fam8Hom (lowDen R)) = _; rw [hratio_var]; simp [fam8Hom]
      · change ratio (fam8Hom (lowDen R * X 7)) (fam8Hom (lowDen R)) = _; rw [hratio_var]; simp [fam8Hom]
      · change ratio (fam8Hom (-lowB R 0 * (lowA R 1 * lowA R 2 * lowA R 3))) (fam8Hom (lowDen R)) = P
        rw [show lowDen R = lowA R 0 * (lowA R 1 * lowA R 2 * lowA R 3) by unfold lowDen; ring]
        exact hcancel _ _ _ (by simp only [map_mul]; exact mul_ne_zero (mul_ne_zero h1 h2) h3)
      · change ratio (fam8Hom (-lowB R 1 * (lowA R 0 * lowA R 2 * lowA R 3))) (fam8Hom (lowDen R)) = P
        rw [show lowDen R = lowA R 1 * (lowA R 0 * lowA R 2 * lowA R 3) by unfold lowDen; ring,
          hcancel _ _ _ (by simp only [map_mul]; exact mul_ne_zero (mul_ne_zero h0 h2) h3),
          hfam8_face01.1, hfam8_face01.2]
      · change ratio (fam8Hom (-lowB R 2 * (lowA R 0 * lowA R 1 * lowA R 3))) (fam8Hom (lowDen R)) = _
        rw [← hy2, show lowDen R = lowA R 2 * (lowA R 0 * lowA R 1 * lowA R 3) by unfold lowDen; ring]
        exact hcancel _ _ _ (by simp only [map_mul]; exact mul_ne_zero (mul_ne_zero h0 h1) h3)
    change (π.comp (ratLocMapHom (up1Num R) hdvd_q)) (pivot7Free R) = 0
    rw [hπ_rat_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hfun]
    exact upper_pivot_zero M N01 N10 κ c (algebraMap (MvPolynomial (Fin 8) K) T (X 1))
      (algebraMap (MvPolynomial (Fin 8) K) T (X 4)) (algebraMap (MvPolynomial (Fin 8) K) T (X 5)) P
  -- (2) `hdominant`: `Function.Injective (π.comp (ratLocMapHom (up3Num R) hdvd_q))`
  have hdominant : Function.Injective (π.comp (ratLocMapHom (up3Num R) hdvd_q)) := by
    rw [hπ_rat_eq]
    have hfun : (fun i : Fin 7 => ratio (fam8Hom (up3Num R i)) (fam8Hom (lowDen R))) =
        ![algebraMap (MvPolynomial (Fin 8) K) T (X 3), algebraMap (MvPolynomial (Fin 8) K) T (X 5),
          algebraMap (MvPolynomial (Fin 8) K) T (X 6), algebraMap (MvPolynomial (Fin 8) K) T (X 7),
          P, algebraMap K T κ * algebraMap (MvPolynomial (Fin 8) K) T (X 1) + algebraMap K T c,
          algebraMap K T κ * algebraMap (MvPolynomial (Fin 8) K) T (X 2) + algebraMap K T c] := by
      have h0 := hAT 0; have h1 := hAT 1; have h2 := hAT 2; have h3 := hAT 3
      funext i; fin_cases i
      · change ratio (fam8Hom (lowDen R * X 3)) (fam8Hom (lowDen R)) = _; rw [hratio_var]; simp [fam8Hom]
      · change ratio (fam8Hom (lowDen R * X 6)) (fam8Hom (lowDen R)) = _; rw [hratio_var]; simp [fam8Hom]
      · change ratio (fam8Hom (lowDen R * X 8)) (fam8Hom (lowDen R)) = _; rw [hratio_var]; simp [fam8Hom]
      · change ratio (fam8Hom (lowDen R * X 10)) (fam8Hom (lowDen R)) = _; rw [hratio_var]; simp [fam8Hom]
      · change ratio (fam8Hom (-lowB R 0 * (lowA R 1 * lowA R 2 * lowA R 3))) (fam8Hom (lowDen R)) = P
        rw [show lowDen R = lowA R 0 * (lowA R 1 * lowA R 2 * lowA R 3) by unfold lowDen; ring]
        exact hcancel _ _ _ (by simp only [map_mul]; exact mul_ne_zero (mul_ne_zero h1 h2) h3)
      · change ratio (fam8Hom (-lowB R 2 * (lowA R 0 * lowA R 1 * lowA R 3))) (fam8Hom (lowDen R)) = _
        rw [← hy2, show lowDen R = lowA R 2 * (lowA R 0 * lowA R 1 * lowA R 3) by unfold lowDen; ring]
        exact hcancel _ _ _ (by simp only [map_mul]; exact mul_ne_zero (mul_ne_zero h0 h1) h3)
      · change ratio (fam8Hom (-lowB R 3 * (lowA R 0 * lowA R 1 * lowA R 2))) (fam8Hom (lowDen R)) = _
        rw [← hy3, show lowDen R = lowA R 3 * (lowA R 0 * lowA R 1 * lowA R 2) by unfold lowDen; ring]
        exact hcancel _ _ _ (by simp only [map_mul]; exact mul_ne_zero (mul_ne_zero h0 h1) h2)
    rw [hfun]
    have hP_dep : ratDeriv (0 : Fin 8) P ≠ 0 := by
      rw [Ne, ratDeriv_ratio_eq_zero_iff 0 (-fam8Hom (lowB R 0)) (hfam8_A_ne 0)]
      -- On face 0, `fam8Hom` is `rename Fin.castSucc`!
      have hface0 : (fam8Hom (K := K)).comp (rename (R := K) (lowerFaceMap 0)) =
          rename (R := K) (Fin.castSucc : Fin 7 → Fin 8) := by
        apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [fam8Hom, lowerFaceMap]
      have hA0_eq : fam8Hom (lowA R 0) = pderiv 7 R := by
        rw [lowA, ← AlgHom.comp_apply, hface0, rename_castSucc_pivotFree (aff_of_degreeOf_le (hR 7))]
        rfl
      have hB0_eq : fam8Hom (lowB R 0) = R - X 7 * pderiv 7 R := by
        rw [lowB, ← AlgHom.comp_apply, hface0, rename_castSucc_constFree]
        have h1 := (aff_of_degreeOf_le (hR 7)).eq.1
        change zs 7 R = R - X 7 * pderiv 7 R
        linear_combination -h1
      rw [hA0_eq, hB0_eq, map_neg]
      intro hdep
      apply solvedDep_of_irreducible hR hIrr hvars (s := 0) (by decide)
      linear_combination hdep
    exact algebraicIndependent_iff_injective_aeval.mp (algebraicIndependent_d1_up3 hκ P hP_dep)
  -- (3) Apply `O2ResidualDivisor.false_of_rational_pivot_specialization`!
  exact false_of_rational_pivot_specialization hR hIrr h7 (up1Num R) (lowDen R) up1Vars
    up1Vars_injective (dvd_refl h) (ratLocMapHom (up3Num R) hdvd_q) π
    (cross_identity_away hR hGA hh_ne hdvd_q) hzero hdominant

/-- **Theorem 40.1 (nonzero coupling, `N₀₁ ≠ 0`)**: follows from `d1_nonzero_N10_false` by
ordered direction reversal `Symmetry.gen 2` (`1 ↔ 3, 4 ↔ 6`). -/
theorem d1_nonzero_N01_false [CharZero K] {M : Fin 3 → Fin 3 → K} {N01 N10 κ c : K}
    (hκ : κ ≠ 0) (hM : M ≠ 0) (hN01 : N01 ≠ 0)
    (hGood : GoodRule (d1Rule M N01 N10 κ c)) : False := by
  have hGood' : GoodRule (d1Rule M N10 N01 κ c) := by
    rw [← rename_gen_two_d1Rule]
    exact (goodRule_rename_gen_two_iff _).mpr hGood
  exact d1_nonzero_N10_false hκ hM hN01 hGood'

/-- **Complete nonzero-coupling exclusion for the alternating D1 family (40.1)**:
for any irreducible, full-support, GA alternating D1 rule with `κ ≠ 0` and `M ≠ 0`, both
double-diagonal coupling coefficients vanish (`N₀₁ = 0 ∧ N₁₀ = 0`). -/
theorem d1_coupling_eq_zero [CharZero K] {M : Fin 3 → Fin 3 → K} {N01 N10 κ c : K}
    (hκ : κ ≠ 0) (hM : M ≠ 0) (hGood : GoodRule (d1Rule M N01 N10 κ c)) :
    N01 = 0 ∧ N10 = 0 :=
  ⟨by by_contra h; exact d1_nonzero_N01_false hκ hM h hGood,
   by by_contra h; exact d1_nonzero_N10_false hκ hM h hGood⟩

end

end IntegrableSystems.CubeType.O2ResidualD1
