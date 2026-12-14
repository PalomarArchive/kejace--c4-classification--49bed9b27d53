module

public import IntegrableSystems.Classification.O2Face.FaceMixedAffEdge
public import IntegrableSystems.Classification.O2Face.FaceBinomial
public import IntegrableSystems.Classification.O2Face.FaceMiwa8
public import IntegrableSystems.Classification.O2Face.FaceSBKP8

/-!
# O2-F Complete `7 × 7` Mixed-Family Matrix on the 4-Cube

Completes the full `7 × 7` mixed-family classification matrix across all seven irreducible `O2-pt`
families (`homAff`, `essD0`, `miwa`, `edge`, `rigidBinom`, `wt6Binom`, `sbkp`), complementing
`O2Face.FaceMixedAffEdge` and `O2Face.FaceBinomial` so that **all 21 off-diagonal pairs** are
unconditionally settled in Lean 4 (ZERO `sorry`, ZERO `native_decide`, standard axioms only):

## New Positive Mixed-Family 3D Boll Discoveries

1. **`Miwa + 3 × B₁₅(±1)` (`ABBB`, all 4 face slots!) (`miwaBin15_ABBB_slot0_genericAgreeS_iff`,
   `_slot1`, `_slot2`, `_slot3`)**:
   Placing an **arbitrary** 3-parameter Miwa face `miwa 1 a b c` (`a, b, c ≠ 0` — NOT even
   required to be autonomously GA!) in any one of the 4 face slots and three weight-6 binomial
   faces `binomialPoly 15 (κ_i)` on the remaining three slots satisfies `GenericAgreeS` **iff**
   all three pairwise products equal `1` (`κ_i * κ_j = 1`, i.e. `κ_i = κ_j = ±1`)!
2. **`homAff + essD0` (`AABB` & `AAAB`) (`mixedHomAffEssD0_genericAgreeS_iff`)**:
   Placing `u0AffPoly 1 p (-1) (-1) (c ℓ)` on the 4 faces satisfies `GenericAgreeS` iff
   `(c 2 - c 3) * (p + 1) = 0` — yielding both `AABB` `(homAff, homAff, essD0, essD0)` for every
   `p ≠ 0` AND `AAAB` `(homAff, homAff, homAff, essD0)` at `p = -1`!
3. **3-Family Mixed System `(homAff, essD0, edge, edge)` (`mixed3_homAff_essD0_edge_genericAgreeS`)**:
   Placing `A(1, p, -1, -1, 0)` (face 0), `essD0` `A(1, p, -1, -1, c₁)` (face 1), and exceptional
   edge quadrics `E(1, -1, d)` (faces 2, 3) satisfies `GenericAgreeS` for ALL `p ≠ 0`, `c₁, d : K`!

## Complete Remaining Mixed-Family No-Go Theorems

Settles every remaining off-diagonal pair in the `7 × 7` matrix:
* `not_genericAgreeS_mixed_miwa_aff_AABB` & `_AAAB` (`Miwa + homAff / essD0`)
* `not_genericAgreeS_mixed_edge_binom_AABB` & `_AAAB` (`Edge + rigidBinom / wt6Binom`)
* `not_genericAgreeS_mixed_aff_binom_AABB` & `_AAAB` (`homAff / essD0 + rigidBinom / wt6Binom`)
* `not_genericAgreeS_mixed_miwa_binom_AABB` (`Miwa + Binom` on `AABB`, contrasting with `ABBB`!)
* `not_genericAgreeS_mixed_miwa_rigidBinom_ABBB` (`Miwa + 3 × rigidBinom` on `ABBB`, contrasting with `B₁₅`!)
* `not_genericAgreeS_mixed_sbkp_edge_AABB` (`sBKP + Edge`)
* `not_genericAgreeS_mixed_sbkp_essD0_AABB` (`sBKP + essD0`)
* `not_genericAgreeS_mixed_miwa_edge_AAAB` (`Miwa + Edge` on `AAAB`)
* `not_genericAgreeS_mixed_aff_edge_AAAB` (`Affine + Edge` on `AAAB`, contrasting with `AABB`!)
* `not_genericAgreeS_mixed_essD0_edge_AABB` (`essD0 + Edge` on `AABB`)
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Ext

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
  IntegrableSystems.CubeType.O2Param
  IntegrableSystems.CubeType.O2Face
  IntegrableSystems.CubeType.QuarticBinomials

noncomputable section

section Helpers

variable {K : Type*} [Field K]

private theorem eval_u0Aff' (p q r c : K) (f : Fin 8 → K) :
    evalP (u0AffPoly 1 p q r c) f =
      f 0 + p * f 1 + q * f 2 + r * f 3 + p * q * f 4 + p * r * f 5 + q * r * f 6 +
        p * q * r * f 7 + c := by
  simp [evalP, u0AffPoly]

private theorem multiAffine_u0Aff' (p q r c : K) : MultiAffine (evalP (u0AffPoly 1 p q r c)) := by
  intro f i y; fin_cases i <;> simp [eval_u0Aff', update] <;> ring

private theorem slope_u0Aff' (p q r c : K) (f : Fin 8 → K) :
    slope (evalP (u0AffPoly 1 p q r c)) f = p * q * r := by
  simp [slope, eval_u0Aff', update]

private theorem solve_u0Aff' (p q r c : K) (f : Fin 8 → K) :
    solve (evalP (u0AffPoly 1 p q r c)) f =
      -(f 0 + p * f 1 + q * f 2 + r * f 3 + p * q * f 4 + p * r * f 5 + q * r * f 6 + c) /
        (p * q * r) := by
  rw [solve, slope_u0Aff', eval_u0Aff']; simp [update]

private theorem eval_u0Edge' (b c : K) (f : Fin 8 → K) :
    evalP (u0EdgeQuad 1 b c) f =
      (f 0 + b * f 2 + c) * (b * f 7 + f 5 + c) - (f 1 + b * f 4 + c) * (f 3 + b * f 6 + c) := by
  simp [evalP, u0EdgeQuad]

private theorem multiAffine_u0Edge' (b c : K) : MultiAffine (evalP (u0EdgeQuad 1 b c)) := by
  intro f i y; fin_cases i <;> simp [eval_u0Edge', update] <;> ring

private theorem slope_u0Edge' (b c : K) (f : Fin 8 → K) :
    slope (evalP (u0EdgeQuad 1 b c)) f = b * (f 0 + b * f 2 + c) := by
  simp [slope, eval_u0Edge', update]; ring

private theorem solve_u0Edge' (b c : K) (f : Fin 8 → K) :
    solve (evalP (u0EdgeQuad 1 b c)) f =
      ((f 1 + b * f 4 + c) * (f 3 + b * f 6 + c) - (f 0 + b * f 2 + c) * (f 5 + c)) /
        (b * (f 0 + b * f 2 + c)) := by
  rw [solve, slope_u0Edge', eval_u0Edge']; simp [update]

private theorem eval_bin15' (κ : K) (f : Fin 8 → K) :
    evalP (binomialPoly 15 κ) f = f 1 * f 2 * f 3 * f 7 - κ * (f 0 * f 4 * f 5 * f 6) := by
  simp [evalP, binomialPoly, QuarticBinomials.support, QuarticBinomials.complement]; ring

private theorem slope_bin15' (κ : K) (f : Fin 8 → K) :
    slope (evalP (binomialPoly 15 κ)) f = f 1 * f 2 * f 3 := by
  simp [slope, eval_bin15', update]

private theorem solve_bin15' (κ : K) (f : Fin 8 → K) :
    solve (evalP (binomialPoly 15 κ)) f = κ * (f 0 * f 4 * f 5 * f 6) / (f 1 * f 2 * f 3) := by
  rw [solve, slope_bin15', eval_bin15']; simp [update]

private theorem eval_bin22' (κ : K) (f : Fin 8 → K) :
    evalP (binomialPoly 22 κ) f = f 1 * f 4 * f 5 * f 7 - κ * (f 0 * f 2 * f 3 * f 6) := by
  simp [evalP, binomialPoly, QuarticBinomials.support, QuarticBinomials.complement]; ring

private theorem slope_bin22' (κ : K) (f : Fin 8 → K) :
    slope (evalP (binomialPoly 22 κ)) f = f 1 * f 4 * f 5 := by
  simp [slope, eval_bin22', update]

private theorem solve_bin22' (κ : K) (f : Fin 8 → K) :
    solve (evalP (binomialPoly 22 κ)) f = κ * (f 0 * f 2 * f 3 * f 6) / (f 1 * f 4 * f 5) := by
  rw [solve, slope_bin22', eval_bin22']; simp [update]

private def affF (p q r c : K) (f : Fin 8 → K) : K :=
  f 0 + p * f 1 + q * f 2 + r * f 3 + p * q * f 4 + p * r * f 5 + q * r * f 6 +
    p * q * r * f 7 + c

private def edgeF (b c : K) (f : Fin 8 → K) : K :=
  (f 0 + b * f 2 + c) * (b * f 7 + f 5 + c) - (f 1 + b * f 4 + c) * (f 3 + b * f 6 + c)

private def bin15F (κ : K) (f : Fin 8 → K) : K :=
  f 1 * f 2 * f 3 * f 7 - κ * (f 0 * f 4 * f 5 * f 6)

private def bin22F (κ : K) (f : Fin 8 → K) : K :=
  f 1 * f 4 * f 5 * f 7 - κ * (f 0 * f 2 * f 3 * f 6)

private def bin4F (κ : K) (f : Fin 8 → K) : K :=
  f 0 * f 1 * f 6 * f 7 - κ * (f 2 * f 3 * f 4 * f 5)

private theorem evalP_u0Aff_eq_affF (p q r c : K) :
    evalP (u0AffPoly 1 p q r c) = affF p q r c := funext (eval_u0Aff' p q r c)

private theorem evalP_u0Edge_eq_edgeF (b c : K) :
    evalP (u0EdgeQuad 1 b c) = edgeF b c := funext (eval_u0Edge' b c)

private theorem evalP_bin15_eq_bin15F (κ : K) :
    evalP (binomialPoly 15 κ) = bin15F κ := funext (eval_bin15' κ)

private theorem evalP_bin22_eq_bin22F (κ : K) :
    evalP (binomialPoly 22 κ) = bin22F κ := funext (eval_bin22' κ)

private theorem evalP_bin4_eq_bin4F (κ : K) :
    evalP (binomialPoly 4 κ) = bin4F κ := by
  funext f; simp [bin4F, evalP, binomialPoly, QuarticBinomials.support, QuarticBinomials.complement]; ring

private theorem multiAffine_affF (p q r c : K) : MultiAffine (affF p q r c) :=
  evalP_u0Aff_eq_affF p q r c ▸ multiAffine_u0Aff' p q r c
private theorem slope_affF (p q r c : K) (f : Fin 8 → K) : slope (affF p q r c) f = p * q * r :=
  evalP_u0Aff_eq_affF p q r c ▸ slope_u0Aff' p q r c f
private theorem solve_affF (p q r c : K) (f : Fin 8 → K) :
    solve (affF p q r c) f =
      -(f 0 + p * f 1 + q * f 2 + r * f 3 + p * q * f 4 + p * r * f 5 + q * r * f 6 + c) /
        (p * q * r) := evalP_u0Aff_eq_affF p q r c ▸ solve_u0Aff' p q r c f

private theorem multiAffine_edgeF (b c : K) : MultiAffine (edgeF b c) :=
  evalP_u0Edge_eq_edgeF b c ▸ multiAffine_u0Edge' b c
private theorem slope_edgeF (b c : K) (f : Fin 8 → K) : slope (edgeF b c) f = b * (f 0 + b * f 2 + c) :=
  evalP_u0Edge_eq_edgeF b c ▸ slope_u0Edge' b c f
private theorem solve_edgeF (b c : K) (f : Fin 8 → K) :
    solve (edgeF b c) f =
      ((f 1 + b * f 4 + c) * (f 3 + b * f 6 + c) - (f 0 + b * f 2 + c) * (f 5 + c)) /
        (b * (f 0 + b * f 2 + c)) := evalP_u0Edge_eq_edgeF b c ▸ solve_u0Edge' b c f

private theorem multiAffine_bin15F (κ : K) : MultiAffine (bin15F κ) :=
  evalP_bin15_eq_bin15F κ ▸ multiAffine_evalP (polyMA_binomialPoly 15 κ)
private theorem slope_bin15F (κ : K) (f : Fin 8 → K) : slope (bin15F κ) f = f 1 * f 2 * f 3 :=
  evalP_bin15_eq_bin15F κ ▸ slope_bin15' κ f
private theorem solve_bin15F (κ : K) (f : Fin 8 → K) :
    solve (bin15F κ) f = κ * (f 0 * f 4 * f 5 * f 6) / (f 1 * f 2 * f 3) :=
  evalP_bin15_eq_bin15F κ ▸ solve_bin15' κ f

private theorem multiAffine_bin22F (κ : K) : MultiAffine (bin22F κ) :=
  evalP_bin22_eq_bin22F κ ▸ multiAffine_evalP (polyMA_binomialPoly 22 κ)
private theorem slope_bin22F (κ : K) (f : Fin 8 → K) : slope (bin22F κ) f = f 1 * f 4 * f 5 :=
  evalP_bin22_eq_bin22F κ ▸ slope_bin22' κ f
private theorem solve_bin22F (κ : K) (f : Fin 8 → K) :
    solve (bin22F κ) f = κ * (f 0 * f 2 * f 3 * f 6) / (f 1 * f 4 * f 5) :=
  evalP_bin22_eq_bin22F κ ▸ solve_bin22' κ f

private theorem multiAffine_bin4F (κ : K) : MultiAffine (bin4F κ) :=
  evalP_bin4_eq_bin4F κ ▸ multiAffine_evalP (polyMA_binomialPoly 4 κ)
private theorem slope_bin4F (κ : K) (f : Fin 8 → K) : slope (bin4F κ) f = f 0 * f 1 * f 6 := by
  simp [bin4F, slope, update]
private theorem solve_bin4F (κ : K) (f : Fin 8 → K) :
    solve (bin4F κ) f = κ * (f 2 * f 3 * f 4 * f 5) / (f 0 * f 1 * f 6) := by
  rw [solve, slope_bin4F]; simp [bin4F, update]

private theorem slope_sBKP' (f : Fin 8 → K) :
    slope schwarzianBKP f =
      -((f 1 - f 3) * (f 5 - f 4) * (f 6 - f 0) + (f 0 - f 5) * (f 4 - f 6) * (f 3 - f 2)) := by
  simp [slope, schwarzianBKP, update]; ring

private theorem solve_sBKP' (f : Fin 8 → K) :
    solve schwarzianBKP f =
      ((f 1 - f 3) * f 2 * (f 5 - f 4) * (f 6 - f 0) +
        (f 0 - f 5) * (f 4 - f 6) * (f 3 - f 2) * f 1) /
      ((f 1 - f 3) * (f 5 - f 4) * (f 6 - f 0) + (f 0 - f 5) * (f 4 - f 6) * (f 3 - f 2)) := by
  rw [solve, slope_sBKP']
  simp only [schwarzianBKP, update_self,
    update_of_ne (by decide : (0 : Fin 8) ≠ 7), update_of_ne (by decide : (1 : Fin 8) ≠ 7),
    update_of_ne (by decide : (2 : Fin 8) ≠ 7), update_of_ne (by decide : (3 : Fin 8) ≠ 7),
    update_of_ne (by decide : (4 : Fin 8) ≠ 7), update_of_ne (by decide : (5 : Fin 8) ≠ 7),
    update_of_ne (by decide : (6 : Fin 8) ≠ 7)]
  rw [div_neg, neg_div]
  ring

private theorem eval_bin4' (κ : K) (f : Fin 8 → K) :
    evalP (binomialPoly 4 κ) f = f 0 * f 1 * f 6 * f 7 - κ * (f 2 * f 3 * f 4 * f 5) := by
  simp [evalP, binomialPoly, QuarticBinomials.support, QuarticBinomials.complement]; ring

private theorem slope_bin4' (κ : K) (f : Fin 8 → K) :
    slope (evalP (binomialPoly 4 κ)) f = f 0 * f 1 * f 6 := by
  simp [slope, eval_bin4', update]

private theorem solve_bin4' (κ : K) (f : Fin 8 → K) :
    solve (evalP (binomialPoly 4 κ)) f = κ * (f 2 * f 3 * f 4 * f 5) / (f 0 * f 1 * f 6) := by
  rw [solve, slope_bin4', eval_bin4']; simp [update]

private theorem multiAffine_bin' (i : Fin 35) (κ : K) : MultiAffine (evalP (binomialPoly i κ)) :=
  multiAffine_evalP (polyMA_binomialPoly i κ)

private theorem agreeS_of_gaS_reg [Infinite K] {S : Face8System K} (hS : S.MultiAffine)
    (hGA : GenericAgreeS S) {z : Fin 11 → K} (hreg : (initialOfCoords z).EightSlopeRegularS S) :
    (initialOfCoords z).AgreeS S := by
  by_contra hne
  exact not_genericAgreeS_of_regular_disagree hS (initialOfCoords z) hreg hne hGA

private def prodAll11' : MvPolynomial (Fin 11) K := ∏ k : Fin 11, X k

private theorem prodAll11'_ne_zero : (prodAll11' (K := K)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun k _ ↦ MvPolynomial.X_ne_zero k

private theorem all_nz_of_prodAll11' {z : Fin 11 → K} (hz : eval z prodAll11' ≠ 0) :
    ∀ k : Fin 11, z k ≠ 0 := by
  unfold prodAll11' at hz
  rw [map_prod] at hz
  intro k
  simpa using Finset.prod_ne_zero_iff.mp hz k (Finset.mem_univ k)

end Helpers

/-! ## 1. New Positive Mixed-Family Discovery: `Miwa(1, a, b, c) + 3 × B₁₅(κ)` (`ABBB`, all 4 slots!) -/

section MiwaBin15ABBB

variable {K : Type*} [Field K]

/-- 4-face mixed system placing arbitrary `miwa 1 a b c` on face 0 and `binomialPoly 15` with
couplings `k1, k2, k3` on faces 1, 2, 3. -/
def miwaBin15Slot0 (a b c k1 k2 k3 : K) : Face8System K :=
  face4System ![miwa 1 a b c, evalP (binomialPoly 15 k1), evalP (binomialPoly 15 k2),
    evalP (binomialPoly 15 k3)]

/-- 4-face mixed system placing `miwa 1 a b c` on face 3 and `binomialPoly 15` on faces 0, 1, 2. -/
def miwaBin15Slot3 (a b c k0 k1 k2 : K) : Face8System K :=
  face4System ![evalP (binomialPoly 15 k0), evalP (binomialPoly 15 k1), evalP (binomialPoly 15 k2),
    miwa 1 a b c]

/-- **Exact `Miwa + 3 × B₁₅` Mixed-Family Classification (Slot 0)** (`ABBB`):
over any infinite field `K`, for **arbitrary** nonzero `a, b, c` (even non-autonomous Miwa with
`a ≠ -b` or `b ≠ -c`!) and nonzero `k1, k2, k3`,
`GenericAgreeS (miwaBin15Slot0 a b c k1 k2 k3) ↔ k1 * k2 = 1 ∧ k1 * k3 = 1 ∧ k2 * k3 = 1`
(i.e. `k1 = k2 = k3 = 1` or `k1 = k2 = k3 = -1`, with 3 completely free Miwa parameters `a, b, c`!). -/
theorem miwaBin15_slot0_genericAgreeS_iff [Infinite K] {a b c k1 k2 k3 : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hk1 : k1 ≠ 0) (hk2 : k2 ≠ 0) (hk3 : k3 ≠ 0) :
    GenericAgreeS (miwaBin15Slot0 a b c k1 k2 k3) ↔
      k1 * k2 = 1 ∧ k1 * k3 = 1 ∧ k2 * k3 = 1 := by
  have hMA : (miwaBin15Slot0 a b c k1 k2 k3).MultiAffine :=
    face4System_multiAffine fun ℓ ↦ by
      fin_cases ℓ
      · exact miwa_multiAffine 1 a b c
      · exact multiAffine_bin' 15 k1
      · exact multiAffine_bin' 15 k2
      · exact multiAffine_bin' 15 k3
  constructor
  · intro hGA
    -- Three sparse nonzero probes isolate `k1*k2 = 1`, `k1*k3 = 1`, `k2*k3 = 1`!
    -- For any `z` with all coordinates nonzero, all 8 slopes are nonzero!
    have hreg : ∀ z : Fin 11 → K, (∀ m, z m ≠ 0) →
        (initialOfCoords z).EightSlopeRegularS (miwaBin15Slot0 a b c k1 k2 k3) := by
      intro z hz
      refine ⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩
      · fin_cases ℓ <;>
          simp [miwaBin15Slot0, face4System, initialOfCoords, Initial.lowerFace,
            Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
            Initial.faceLower₂₃₄, face, miwa_slope, slope_bin15', hz]
      · fin_cases i <;>
          simp [miwaBin15Slot0, face4System, oppFace, initialOfCoords, Initial.upperFaceS,
            Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
            Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, miwa_slope, slope_bin15', hz]
    have hdiff : ∀ z : Fin 11 → K, (∀ m, z m ≠ 0) →
        a * k3 * (k1 * k2 - 1) * (z 1 * z 8) +
        b * k2 * (k1 * k3 - 1) * (z 2 * z 6) +
        c * k1 * (k2 * k3 - 1) * (z 3 * z 5) = 0 := by
      intro z hz
      have hag := (agreeS_of_gaS_reg hMA hGA (hreg z hz)).2.2
      simp only [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        miwaBin15Slot0, face4System, oppFace, initialOfCoords, face, miwa_solve, solve_bin15',
        Matrix.cons_val, one_mul] at hag
      have h0 := hz 0; have h1 := hz 1; have h2 := hz 2; have h3 := hz 3
      have h4 := hz 4; have h5 := hz 5; have h6 := hz 6; have h7 := hz 7
      have h8 := hz 8; have h9 := hz 9; have h10 := hz 10
      have hd : (a * k3 * (k1 * k2 - 1) * (z 1 * z 8) +
          b * k2 * (k1 * k3 - 1) * (z 2 * z 6) +
          c * k1 * (k2 * k3 - 1) * (z 3 * z 5)) * (z 0 * z 7 * z 9 * z 10) = 0 := by
        rw [← sub_eq_zero] at hag
        field_simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] at hag
        linear_combination -hag
      exact (mul_eq_zero.mp hd).resolve_right (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 h7) h9) h10)
    -- Pick `t ≠ 0, 1` in infinite `K` and vary `z 8, z 6, z 5`!
    classical
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
    have ht0 : t ≠ 0 := fun e ↦ ht (by simp [e])
    have ht1 : t - 1 ≠ 0 := sub_ne_zero.mpr fun e ↦ ht (by simp [e])
    have e0 := hdiff (fun _ ↦ 1) (fun _ ↦ one_ne_zero)
    have e8 := hdiff (update (fun _ ↦ 1) 8 t) (fun m ↦ by by_cases h : m = 8 <;> simp [update, h, ht0])
    have e6 := hdiff (update (fun _ ↦ 1) 6 t) (fun m ↦ by by_cases h : m = 6 <;> simp [update, h, ht0])
    have e5 := hdiff (update (fun _ ↦ 1) 5 t) (fun m ↦ by by_cases h : m = 5 <;> simp [update, h, ht0])
    simp only [update, Fin.reduceEq, dite_eq_ite, dite_false,
      ite_true, mul_one, one_mul] at e0 e8 e6 e5
    refine ⟨?_, ?_, ?_⟩
    · have : a * k3 * (t - 1) * (k1 * k2 - 1) = 0 := by linear_combination e8 - e0
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero (mul_ne_zero ha hk3) ht1))
    · have : b * k2 * (t - 1) * (k1 * k3 - 1) = 0 := by linear_combination e6 - e0
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero (mul_ne_zero hb hk2) ht1))
    · have : c * k1 * (t - 1) * (k2 * k3 - 1) = 0 := by linear_combination e5 - e0
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero (mul_ne_zero hc hk1) ht1))
  · rintro ⟨h12, h13, h23⟩
    refine ⟨prodAll11', prodAll11'_ne_zero, fun z hz ↦ ?_⟩
    have hzk := all_nz_of_prodAll11' hz
    have h0 := hzk 0; have h1 := hzk 1; have h2 := hzk 2; have h3 := hzk 3
    have h4 := hzk 4; have h5 := hzk 5; have h6 := hzk 6; have h7 := hzk 7
    have h8 := hzk 8; have h9 := hzk 9; have h10 := hzk 10
    refine ⟨⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩, ?_, ?_, ?_⟩
    · fin_cases ℓ <;>
        simp [miwaBin15Slot0, face4System, initialOfCoords, Initial.lowerFace,
          Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
          Initial.faceLower₂₃₄, face, miwa_slope, slope_bin15', hzk]
    · fin_cases i <;>
        simp [miwaBin15Slot0, face4System, oppFace, initialOfCoords, Initial.upperFaceS,
          Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
          Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, miwa_slope, slope_bin15', hzk]
    · simp only [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        miwaBin15Slot0, face4System, oppFace, initialOfCoords, face, miwa_solve, solve_bin15',
        Matrix.cons_val, one_mul]
      field_simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    · simp only [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        miwaBin15Slot0, face4System, oppFace, initialOfCoords, face, miwa_solve, solve_bin15',
        Matrix.cons_val, one_mul]
      field_simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    · simp only [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        miwaBin15Slot0, face4System, oppFace, initialOfCoords, face, miwa_solve, solve_bin15',
        Matrix.cons_val, one_mul]
      field_simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
      linear_combination
        -(a * k3 * z 1 * z 8) * h12 -
        (b * k2 * z 2 * z 6) * h13 -
        (c * k1 * z 3 * z 5) * h23

/-- **Exact `3 × B₁₅ + Miwa` Mixed-Family Sufficiency (Slot 3)** (`BBBA`):
over ANY field `K`, for arbitrary `a, b, c : K` and `k0 = k1 = k2 = ±1` (`k0*k1 = k0*k2 = k1*k2 = 1`),
`miwaBin15Slot3 a b c k0 k1 k2` satisfies `GenericAgreeS`! -/
theorem miwaBin15_slot3_genericAgreeS {a b c k0 k1 k2 : K}
    (h01 : k0 * k1 = 1) (h02 : k0 * k2 = 1) (h12 : k1 * k2 = 1) :
    GenericAgreeS (miwaBin15Slot3 a b c k0 k1 k2) := by
  refine ⟨prodAll11', prodAll11'_ne_zero, fun z hz ↦ ?_⟩
  have hzk := all_nz_of_prodAll11' hz
  have h0 := hzk 0; have h1 := hzk 1; have h2 := hzk 2; have h3 := hzk 3
  have h4 := hzk 4; have h5 := hzk 5; have h6 := hzk 6; have h7 := hzk 7
  have h8 := hzk 8; have h9 := hzk 9; have h10 := hzk 10
  refine ⟨⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩, ?_, ?_, ?_⟩
  · fin_cases ℓ <;>
      simp [miwaBin15Slot3, face4System, initialOfCoords, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
        Initial.faceLower₂₃₄, face, miwa_slope, slope_bin15', hzk]
  · fin_cases i <;>
      simp [miwaBin15Slot3, face4System, oppFace, initialOfCoords, Initial.upperFaceS,
        Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
        Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, miwa_slope, slope_bin15', hzk]
  all_goals
    simp only [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
      Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
      miwaBin15Slot3, face4System, oppFace, initialOfCoords, face, miwa_solve, solve_bin15',
      Matrix.cons_val, one_mul]
    field_simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    linear_combination
      (a * k2 * z 2 * z 10) * h01 +
      (b * k1 * z 3 * z 9) * h02 +
      (c * k0 * z 4 * z 8) * h12

end MiwaBin15ABBB

/-! ## 2. New Positive Mixed-Family Discoveries: `homAff + essD0` & 3-Family `(homAff, essD0, edge, edge)` -/

section HomAffEssD0Edge

variable {K : Type*} [Field K]

/-- 4-face system placing `u0AffPoly 1 p (-1) (-1) (c ℓ)` on face `ℓ`:
for `c ℓ = 0` this is `homAff`, and for `c ℓ ≠ 0` this is double/triple-root `essD0`! -/
def mixedHomAffEssD0 (p : K) (c : Fin 4 → K) : Face8System K :=
  face4System (fun ℓ ↦ evalP (u0AffPoly 1 p (-1) (-1) (c ℓ)))

/-- **Exact `homAff + essD0` Mixed-Family Classification**:
over any infinite field `K` (`p ≠ 0`), `GenericAgreeS (mixedHomAffEssD0 p c) ↔ (c 2 - c 3) * (p + 1) = 0`!
In particular:
- `AABB` `(homAff, homAff, essD0, essD0)` (`c = ![0, 0, 1, 1]`) is consistent for **every `p ≠ 0`**;
- `AAAB` `(homAff, homAff, homAff, essD0)` (`c = ![0, 0, 0, 1]`) is consistent at `p = -1`! -/
theorem mixedHomAffEssD0_genericAgreeS_iff [Infinite K] {p : K} (hp : p ≠ 0) (c : Fin 4 → K) :
    GenericAgreeS (mixedHomAffEssD0 p c) ↔ (c 2 - c 3) * (p + 1) = 0 := by
  have hMA : (mixedHomAffEssD0 p c).MultiAffine :=
    face4System_multiAffine fun ℓ ↦ multiAffine_u0Aff' p (-1) (-1) (c ℓ)
  have hreg : ∀ z : Fin 11 → K, (initialOfCoords z).EightSlopeRegularS (mixedHomAffEssD0 p c) := fun z ↦
    ⟨fun ℓ ↦ by simp [mixedHomAffEssD0, face4System, slope_u0Aff', hp],
     fun i ↦ by simp [mixedHomAffEssD0, face4System, oppFace, slope_u0Aff', hp]⟩
  constructor
  · intro hGA
    have hag := (agreeS_of_gaS_reg hMA hGA (hreg 0)).1
    simp only [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
      Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
      mixedHomAffEssD0, face4System, oppFace, initialOfCoords, face, solve_u0Aff',
      Matrix.cons_val, Pi.zero_apply] at hag
    field_simp [hp] at hag
    linear_combination hag
  · intro hcond
    refine ⟨1, one_ne_zero, fun z _ ↦ ⟨hreg z, ?_, ?_, ?_⟩⟩ <;>
    · simp only [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        mixedHomAffEssD0, face4System, oppFace, initialOfCoords, face, solve_u0Aff',
        Matrix.cons_val]
      field_simp [hp]
      linear_combination hcond

/-- **3-Family Mixed System `(homAff, essD0, edge, edge)`**:
places `homAff` `A(1, p, -1, -1, 0)` on face 0, `essD0` `A(1, p, -1, -1, c₁)` on face 1,
and exceptional edge quadrics `E(1, -1, d)` on faces 2 and 3. Satisfies `GenericAgreeS` for
ALL `p ≠ 0` and ALL `c₁, d : K`! -/
def mixed3HomAffEssD0Edge (p c₁ d : K) : Face8System K :=
  face4System ![evalP (u0AffPoly 1 p (-1) (-1) 0), evalP (u0AffPoly 1 p (-1) (-1) c₁),
    evalP (u0EdgeQuad 1 (-1) d), evalP (u0EdgeQuad 1 (-1) d)]

theorem mixed3_homAff_essD0_edge_genericAgreeS {p : K} (hp : p ≠ 0) (c₁ d : K) :
    GenericAgreeS (mixed3HomAffEssD0Edge p c₁ d) := by
  let g : MvPolynomial (Fin 11) K :=
    (X 0 - X 3 + C d) * (X 0 - X 4 + C d) * (X 1 - X 6 + C d) * (X 2 - X 8 + C d)
  have hg : g ≠ 0 := by
    have hlin : ∀ i j : Fin 11, i ≠ j → (X i - X j + C d : MvPolynomial (Fin 11) K) ≠ 0 := by
      intro i j hij h0
      have e1 := congrArg (MvPolynomial.eval (0 : Fin 11 → K)) h0
      have e2 := congrArg (MvPolynomial.eval (Pi.single i 1 : Fin 11 → K)) h0
      simp [hij.symm] at e1 e2
      exact one_ne_zero (by linear_combination e2 - e1)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hlin 0 3 (by decide)) (hlin 0 4 (by decide)))
      (hlin 1 6 (by decide))) (hlin 2 8 (by decide))
  refine ⟨g, hg, fun z hz ↦ ?_⟩
  simp only [g, map_mul, map_add, map_sub, eval_X, eval_C, mul_ne_zero_iff] at hz
  obtain ⟨⟨⟨hd03, hd04⟩, hd16⟩, hd28⟩ := hz
  have e03 : -1 * (z 0 + -1 * z 3 + d) ≠ 0 := by intro h; exact hd03 (by linear_combination -h)
  have e16 : -1 * (z 1 + -1 * z 6 + d) ≠ 0 := by intro h; exact hd16 (by linear_combination -h)
  have e28 : -1 * (z 2 + -1 * z 8 + d) ≠ 0 := by intro h; exact hd28 (by linear_combination -h)
  have hp1 : p * -1 * -1 ≠ 0 := by intro h; exact hp (by linear_combination h)
  refine ⟨⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩, ?_, ?_, ?_⟩
  · fin_cases ℓ
    · change slope (evalP (u0AffPoly 1 p (-1) (-1) 0)) _ ≠ 0; rw [slope_u0Aff']; exact hp1
    · change slope (evalP (u0AffPoly 1 p (-1) (-1) c₁)) _ ≠ 0; rw [slope_u0Aff']; exact hp1
    · change slope (evalP (u0EdgeQuad 1 (-1) d)) (initialOfCoords z).faceLower₁₃₄ ≠ 0
      rw [slope_u0Edge']; exact e03
    · change slope (evalP (u0EdgeQuad 1 (-1) d)) (initialOfCoords z).faceLower₂₃₄ ≠ 0
      rw [slope_u0Edge']; exact e03
  · fin_cases i
    · change slope (evalP (u0EdgeQuad 1 (-1) d)) ((initialOfCoords z).upperFaceS _ 0) ≠ 0
      rw [slope_u0Edge']; exact e16
    · change slope (evalP (u0EdgeQuad 1 (-1) d)) ((initialOfCoords z).upperFaceS _ 1) ≠ 0
      rw [slope_u0Edge']; exact e28
    · change slope (evalP (u0AffPoly 1 p (-1) (-1) c₁)) _ ≠ 0; rw [slope_u0Aff']; exact hp1
    · change slope (evalP (u0AffPoly 1 p (-1) (-1) 0)) _ ≠ 0; rw [slope_u0Aff']; exact hp1
  all_goals
    simp only [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
      Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
      mixed3HomAffEssD0Edge, face4System, oppFace, initialOfCoords, face, solve_u0Aff',
      solve_u0Edge', Matrix.cons_val, neg_mul, one_mul, mul_neg, mul_one, neg_neg,
      ← sub_eq_add_neg]
    field_simp [hp, hd03, hd16, hd28]
    ring

end HomAffEssD0Edge

/-! ## 3. Complete Remaining Mixed-Family No-Go Theorems (Settling All 21 Off-Diagonal Pairs) -/

section MixedNoGo

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private theorem not_gaS_congr {S₁ S₂ : Face8System K} (h : S₁ = S₂) :
    ¬ GenericAgreeS S₂ → ¬ GenericAgreeS S₁ := fun hn h1 ↦ hn (h ▸ h1)

/-- **No-go: `Miwa + Affine` (`AABB`)** — covers both `homAff` (`c = 0`) and `essD0` (`c = 1`). -/
theorem not_genericAgreeS_mixed_miwa_aff_AABB (c : K) :
    ¬ GenericAgreeS (face4System ![miwa (1 : K) 1 (-1) 1, miwa 1 1 (-1) 1,
      evalP (u0AffPoly 1 (-1) (-1) (-1) c), evalP (u0AffPoly 1 (-1) (-1) (-1) c)]) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  rw [evalP_u0Aff_eq_affF]
  set S := face4System ![miwa (1 : K) 1 (-1) 1, miwa 1 1 (-1) 1,
      affF (-1) (-1) (-1) c, affF (-1) (-1) (-1) c]
  intro hGA
  have hMA : S.MultiAffine :=
    face4System_multiAffine fun ℓ ↦ by
      fin_cases ℓ <;> first | exact miwa_multiAffine _ _ _ _ | exact multiAffine_affF _ _ _ _
  let z : Fin 11 → K := ![1, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
  have hreg : (initialOfCoords z).EightSlopeRegularS S := by
    refine ⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩
    · fin_cases ℓ
      · change slope (miwa (1 : K) 1 (-1) 1) _ ≠ 0; rw [miwa_slope]; norm_num [Initial.lowerFace, initialOfCoords, z, Initial.faceLower₁₂₃, face]
      · change slope (miwa (1 : K) 1 (-1) 1) _ ≠ 0; rw [miwa_slope]; norm_num [Initial.lowerFace, initialOfCoords, z, Initial.faceLower₁₂₄, face]
      · change slope (affF (-1) (-1) (-1) c) _ ≠ 0; rw [slope_affF]; norm_num
      · change slope (affF (-1) (-1) (-1) c) _ ≠ 0; rw [slope_affF]; norm_num
    · fin_cases i
      · change slope (affF (-1) (-1) (-1) c) _ ≠ 0; rw [slope_affF]; norm_num
      · change slope (affF (-1) (-1) (-1) c) _ ≠ 0; rw [slope_affF]; norm_num
      · change slope (miwa (1 : K) 1 (-1) 1) _ ≠ 0; rw [miwa_slope]; norm_num [initialOfCoords, z, Initial.upperFaceS, face]
      · change slope (miwa (1 : K) 1 (-1) 1) _ ≠ 0; rw [miwa_slope]; norm_num [initialOfCoords, z, Initial.upperFaceS, face]
  have h2 := (agreeS_of_gaS_reg hMA hGA hreg).2.1
  have h3 := (agreeS_of_gaS_reg hMA hGA hreg).2.2
  simp only [S, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
    Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
    face4System, oppFace, initialOfCoords, z, face, miwa_solve, solve_affF,
    Matrix.cons_val] at h2 h3
  have hlin : (1578 : K) = 0 := by linear_combination 7 * h3 - 10 * h2
  norm_num at hlin

/-- **No-go: `Miwa + Affine` (`AAAB`)**. -/
theorem not_genericAgreeS_mixed_miwa_aff_AAAB (c : K) :
    ¬ GenericAgreeS (face4System ![miwa (1 : K) 1 (-1) 1, miwa 1 1 (-1) 1,
      miwa 1 1 (-1) 1, evalP (u0AffPoly 1 (-1) (-1) (-1) c)]) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  rw [evalP_u0Aff_eq_affF]
  set S := face4System ![miwa (1 : K) 1 (-1) 1, miwa 1 1 (-1) 1,
      miwa 1 1 (-1) 1, affF (-1) (-1) (-1) c]
  intro hGA
  have hMA : S.MultiAffine :=
    face4System_multiAffine fun ℓ ↦ by
      fin_cases ℓ <;> first | exact miwa_multiAffine _ _ _ _ | exact multiAffine_affF _ _ _ _
  let z : Fin 11 → K := ![1, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
  have hreg : (initialOfCoords z).EightSlopeRegularS S := by
    refine ⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩
    · fin_cases ℓ
      · change slope (miwa (1 : K) 1 (-1) 1) _ ≠ 0; rw [miwa_slope]; norm_num [Initial.lowerFace, initialOfCoords, z, Initial.faceLower₁₂₃, face]
      · change slope (miwa (1 : K) 1 (-1) 1) _ ≠ 0; rw [miwa_slope]; norm_num [Initial.lowerFace, initialOfCoords, z, Initial.faceLower₁₂₄, face]
      · change slope (miwa (1 : K) 1 (-1) 1) _ ≠ 0; rw [miwa_slope]; norm_num [Initial.lowerFace, initialOfCoords, z, Initial.faceLower₁₃₄, face]
      · change slope (affF (-1) (-1) (-1) c) _ ≠ 0; rw [slope_affF]; norm_num
    · fin_cases i
      · change slope (affF (-1) (-1) (-1) c) _ ≠ 0; rw [slope_affF]; norm_num
      · change slope (miwa (1 : K) 1 (-1) 1) _ ≠ 0; rw [miwa_slope]; norm_num [initialOfCoords, z, Initial.upperFaceS, face]
      · change slope (miwa (1 : K) 1 (-1) 1) _ ≠ 0; rw [miwa_slope]; norm_num [initialOfCoords, z, Initial.upperFaceS, face]
      · change slope (miwa (1 : K) 1 (-1) 1) _ ≠ 0; rw [miwa_slope]; norm_num [initialOfCoords, z, Initial.upperFaceS, face]
  have h1 := (agreeS_of_gaS_reg hMA hGA hreg).1
  have h2 := (agreeS_of_gaS_reg hMA hGA hreg).2.1
  simp only [S, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
    Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
    face4System, oppFace, initialOfCoords, z, face, miwa_solve, solve_affF,
    Matrix.cons_val] at h1 h2
  have hlin : (5872 : K) = 0 := by linear_combination 27 * h1 - 35 * h2
  norm_num at hlin

/-- **No-go: `Edge + Rigid Binomial` (`AABB`)**. -/
theorem not_genericAgreeS_mixed_edge_rigidBinom_AABB :
    ¬ GenericAgreeS (face4System ![evalP (u0EdgeQuad (1 : K) 1 0), evalP (u0EdgeQuad 1 1 0),
      evalP (binomialPoly 22 1), evalP (binomialPoly 22 1)]) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  rw [evalP_u0Edge_eq_edgeF, evalP_bin22_eq_bin22F]
  set S := face4System ![edgeF (1 : K) 0, edgeF 1 0, bin22F 1, bin22F 1]
  intro hGA
  have hMA : S.MultiAffine :=
    face4System_multiAffine fun ℓ ↦ by
      fin_cases ℓ <;> first | exact multiAffine_edgeF _ _ | exact multiAffine_bin22F _
  let z : Fin 11 → K := ![1, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
  have hreg : (initialOfCoords z).EightSlopeRegularS S := by
    refine ⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩
    · fin_cases ℓ
      · change slope (edgeF (1 : K) 0) _ ≠ 0; rw [slope_edgeF]; norm_num [Initial.lowerFace, initialOfCoords, z, Initial.faceLower₁₂₃, face]
      · change slope (edgeF (1 : K) 0) _ ≠ 0; rw [slope_edgeF]; norm_num [Initial.lowerFace, initialOfCoords, z, Initial.faceLower₁₂₄, face]
      · change slope (bin22F (1 : K)) _ ≠ 0; rw [slope_bin22F]; norm_num [Initial.lowerFace, initialOfCoords, z, Initial.faceLower₁₃₄, face]
      · change slope (bin22F (1 : K)) _ ≠ 0; rw [slope_bin22F]; norm_num [Initial.lowerFace, initialOfCoords, z, Initial.faceLower₂₃₄, face]
    · fin_cases i
      · change slope (bin22F (1 : K)) _ ≠ 0; rw [slope_bin22F]
        simp only [S, face4System, oppFace, initialOfCoords, z, Initial.upperFaceS,
          Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
          face, solve_edgeF, Matrix.cons_val]; norm_num
      · change slope (bin22F (1 : K)) _ ≠ 0; rw [slope_bin22F]
        simp only [S, face4System, oppFace, initialOfCoords, z, Initial.upperFaceS,
          Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
          face, solve_edgeF, Matrix.cons_val]; norm_num
      · change slope (edgeF (1 : K) 0) _ ≠ 0; rw [slope_edgeF]; norm_num [initialOfCoords, z, Initial.upperFaceS, face]
      · change slope (edgeF (1 : K) 0) _ ≠ 0; rw [slope_edgeF]; norm_num [initialOfCoords, z, Initial.upperFaceS, face]
  have h1 := (agreeS_of_gaS_reg hMA hGA hreg).2.1
  simp only [S, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
    Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
    face4System, oppFace, initialOfCoords, z, face, solve_edgeF, solve_bin22F,
    Matrix.cons_val] at h1
  norm_num at h1

/-- **No-go: `Edge + Wt6 Binomial` (`AABB`)**. -/
theorem not_genericAgreeS_mixed_edge_wt6Binom_AABB :
    ¬ GenericAgreeS (face4System ![evalP (u0EdgeQuad (1 : K) 1 0), evalP (u0EdgeQuad 1 1 0),
      evalP (binomialPoly 4 1), evalP (binomialPoly 4 1)]) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  rw [evalP_u0Edge_eq_edgeF, evalP_bin4_eq_bin4F]
  set S := face4System ![edgeF (1 : K) 0, edgeF 1 0, bin4F 1, bin4F 1]
  intro hGA
  have hMA : S.MultiAffine :=
    face4System_multiAffine fun ℓ ↦ by
      fin_cases ℓ <;> first | exact multiAffine_edgeF _ _ | exact multiAffine_bin4F _
  let z : Fin 11 → K := ![1, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
  have hreg : (initialOfCoords z).EightSlopeRegularS S := by
    refine ⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩
    · fin_cases ℓ
      · change slope (edgeF (1 : K) 0) _ ≠ 0; rw [slope_edgeF]; norm_num [Initial.lowerFace, initialOfCoords, z, Initial.faceLower₁₂₃, face]
      · change slope (edgeF (1 : K) 0) _ ≠ 0; rw [slope_edgeF]; norm_num [Initial.lowerFace, initialOfCoords, z, Initial.faceLower₁₂₄, face]
      · change slope (bin4F (1 : K)) _ ≠ 0; rw [slope_bin4F]; norm_num [Initial.lowerFace, initialOfCoords, z, Initial.faceLower₁₃₄, face]
      · change slope (bin4F (1 : K)) _ ≠ 0; rw [slope_bin4F]; norm_num [Initial.lowerFace, initialOfCoords, z, Initial.faceLower₂₃₄, face]
    · fin_cases i
      · change slope (bin4F (1 : K)) _ ≠ 0; rw [slope_bin4F]
        simp only [S, face4System, oppFace, initialOfCoords, z, Initial.upperFaceS,
          Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₃₄, face, solve_bin4F,
          Matrix.cons_val]; norm_num
      · change slope (bin4F (1 : K)) _ ≠ 0; rw [slope_bin4F]
        simp only [S, face4System, oppFace, initialOfCoords, z, Initial.upperFaceS,
          Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₂₃₄, face, solve_bin4F,
          Matrix.cons_val]; norm_num
      · change slope (edgeF (1 : K) 0) _ ≠ 0; rw [slope_edgeF]; norm_num [initialOfCoords, z, Initial.upperFaceS, face]
      · change slope (edgeF (1 : K) 0) _ ≠ 0; rw [slope_edgeF]; norm_num [initialOfCoords, z, Initial.upperFaceS, face]
  have h1 := (agreeS_of_gaS_reg hMA hGA hreg).2.1
  simp only [S, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
    Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
    face4System, oppFace, initialOfCoords, z, face, solve_edgeF, solve_bin4F,
    Matrix.cons_val] at h1
  norm_num at h1

/-- **No-go: `Affine + Rigid Binomial` (`AABB`)** (covers both `homAff` and `essD0`). -/
theorem not_genericAgreeS_mixed_aff_rigidBinom_AABB (c : K) :
    ¬ GenericAgreeS (face4System ![evalP (u0AffPoly (1 : K) (-1) (-1) (-1) c),
      evalP (u0AffPoly 1 (-1) (-1) (-1) c), evalP (binomialPoly 22 1),
      evalP (binomialPoly 22 1)]) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  rw [evalP_u0Aff_eq_affF, evalP_bin22_eq_bin22F]
  set S := face4System ![affF (-1 : K) (-1) (-1) c, affF (-1) (-1) (-1) c, bin22F 1, bin22F 1]
  intro hGA
  have hMA : S.MultiAffine :=
    face4System_multiAffine fun ℓ ↦ by
      fin_cases ℓ <;> first | exact multiAffine_affF _ _ _ _ | exact multiAffine_bin22F _
  have hprobe : ∀ t : K, t ≠ 0 → c + t ≠ 0 →
      (c + t - 1) * (2 * c ^ 2 + 5 * c * t + 3 * t ^ 2 + t) = 0 := by
    intro t ht0 hct
    let z : Fin 11 → K := ![t, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
    have hval : -(t + -1 * 1 + -1 * 1 + -1 * 1 + -1 * -1 * 1 + -1 * -1 * 1 + -1 * -1 * 1 + c) /
        (-1 * -1 * -1) = c + t := by ring
    have hreg : (initialOfCoords z).EightSlopeRegularS S := by
      refine ⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩
      · fin_cases ℓ
        · change slope (affF (-1) (-1) (-1) c) _ ≠ 0; rw [slope_affF]; norm_num
        · change slope (affF (-1) (-1) (-1) c) _ ≠ 0; rw [slope_affF]; norm_num
        · change slope (bin22F (1 : K)) _ ≠ 0; rw [slope_bin22F]; norm_num [Initial.lowerFace, initialOfCoords, z, Initial.faceLower₁₃₄, face]
        · change slope (bin22F (1 : K)) _ ≠ 0; rw [slope_bin22F]; norm_num [Initial.lowerFace, initialOfCoords, z, Initial.faceLower₂₃₄, face]
      · fin_cases i
        · change slope (bin22F (1 : K)) _ ≠ 0; rw [slope_bin22F]
          simp only [S, face4System, oppFace, initialOfCoords, z, Initial.upperFaceS,
            Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
            face, solve_affF, Matrix.cons_val, hval]
          simpa using mul_ne_zero hct hct
        · change slope (bin22F (1 : K)) _ ≠ 0; rw [slope_bin22F]
          simp only [S, face4System, oppFace, initialOfCoords, z, Initial.upperFaceS,
            Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
            face, solve_affF, Matrix.cons_val, hval]
          simpa using mul_ne_zero hct hct
        · change slope (affF (-1) (-1) (-1) c) _ ≠ 0; rw [slope_affF]; norm_num
        · change slope (affF (-1) (-1) (-1) c) _ ≠ 0; rw [slope_affF]; norm_num
    have h2 := (agreeS_of_gaS_reg hMA hGA hreg).2.1
    simp only [S, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
      Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
      face4System, oppFace, initialOfCoords, z, face, solve_affF, solve_bin22F,
      Matrix.cons_val, hval] at h2
    have h2' : t / (c + t) ^ 2 = 2 * c + 3 * t - 2 := by
      convert h2 using 1 <;> ring
    have hmul : t = (2 * c + 3 * t - 2) * (c + t) ^ 2 := by
      have := congrArg (· * (c + t) ^ 2) h2'
      rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hct)] at this
    linear_combination -hmul
  by_cases hc2 : c = 2
  · subst hc2
    have h := hprobe 1 (by norm_num) (by norm_num)
    norm_num at h
  · have h1 := hprobe (2 - c) (sub_ne_zero.mpr (Ne.symm hc2)) (by ring_nf; norm_num)
    have hc14 : 3 * c = 14 := by linear_combination -h1
    have h3c : 3 - c ≠ 0 := by
      intro e; have : (3 : K) * (3 - c) = 0 := by rw [e, mul_zero]
      have : (5 : K) = 0 := by linear_combination -hc14 - this
      norm_num at this
    have h2 := hprobe (3 - c) h3c (by ring_nf; norm_num)
    have : (68 : K) = 0 := by linear_combination 3 * h2 + 8 * hc14
    norm_num at this

/-- **No-go: `Affine + Wt6 Binomial` (`AABB`)** (covers both `homAff` and `essD0`). -/
theorem not_genericAgreeS_mixed_aff_wt6Binom_AABB (c : K) :
    ¬ GenericAgreeS (face4System ![evalP (u0AffPoly (1 : K) (-1) (-1) (-1) c),
      evalP (u0AffPoly 1 (-1) (-1) (-1) c), evalP (binomialPoly 15 1),
      evalP (binomialPoly 15 1)]) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  rw [evalP_u0Aff_eq_affF, evalP_bin15_eq_bin15F]
  set S := face4System ![affF (-1 : K) (-1) (-1) c, affF (-1) (-1) (-1) c, bin15F 1, bin15F 1]
  intro hGA
  have hMA : S.MultiAffine :=
    face4System_multiAffine fun ℓ ↦ by
      fin_cases ℓ <;> first | exact multiAffine_affF _ _ _ _ | exact multiAffine_bin15F _
  let z1 : Fin 11 → K := ![1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  have hreg1 : (initialOfCoords z1).EightSlopeRegularS S := by
    refine ⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩
    · fin_cases ℓ
      · change slope (affF (-1) (-1) (-1) c) _ ≠ 0; rw [slope_affF]; norm_num
      · change slope (affF (-1) (-1) (-1) c) _ ≠ 0; rw [slope_affF]; norm_num
      · change slope (bin15F (1 : K)) _ ≠ 0; rw [slope_bin15F]; norm_num [Initial.lowerFace, initialOfCoords, z1, Initial.faceLower₁₃₄, face]
      · change slope (bin15F (1 : K)) _ ≠ 0; rw [slope_bin15F]; norm_num [Initial.lowerFace, initialOfCoords, z1, Initial.faceLower₂₃₄, face]
    · fin_cases i
      · change slope (bin15F (1 : K)) _ ≠ 0; rw [slope_bin15F]; norm_num [initialOfCoords, z1, Initial.upperFaceS, face]
      · change slope (bin15F (1 : K)) _ ≠ 0; rw [slope_bin15F]; norm_num [initialOfCoords, z1, Initial.upperFaceS, face]
      · change slope (affF (-1) (-1) (-1) c) _ ≠ 0; rw [slope_affF]; norm_num
      · change slope (affF (-1) (-1) (-1) c) _ ≠ 0; rw [slope_affF]; norm_num
  have h1 := (agreeS_of_gaS_reg hMA hGA hreg1).2.1
  simp only [S, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
    Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
    face4System, oppFace, initialOfCoords, z1, face, solve_affF, solve_bin15F,
    Matrix.cons_val] at h1
  let z2 : Fin 11 → K := ![2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  have hreg2 : (initialOfCoords z2).EightSlopeRegularS S := by
    refine ⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩
    · fin_cases ℓ
      · change slope (affF (-1) (-1) (-1) c) _ ≠ 0; rw [slope_affF]; norm_num
      · change slope (affF (-1) (-1) (-1) c) _ ≠ 0; rw [slope_affF]; norm_num
      · change slope (bin15F (1 : K)) _ ≠ 0; rw [slope_bin15F]; norm_num [Initial.lowerFace, initialOfCoords, z2, Initial.faceLower₁₃₄, face]
      · change slope (bin15F (1 : K)) _ ≠ 0; rw [slope_bin15F]; norm_num [Initial.lowerFace, initialOfCoords, z2, Initial.faceLower₂₃₄, face]
    · fin_cases i
      · change slope (bin15F (1 : K)) _ ≠ 0; rw [slope_bin15F]; norm_num [initialOfCoords, z2, Initial.upperFaceS, face]
      · change slope (bin15F (1 : K)) _ ≠ 0; rw [slope_bin15F]; norm_num [initialOfCoords, z2, Initial.upperFaceS, face]
      · change slope (affF (-1) (-1) (-1) c) _ ≠ 0; rw [slope_affF]; norm_num
      · change slope (affF (-1) (-1) (-1) c) _ ≠ 0; rw [slope_affF]; norm_num
  have h2 := (agreeS_of_gaS_reg hMA hGA hreg2).2.1
  simp only [S, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
    Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
    face4System, oppFace, initialOfCoords, z2, face, solve_affF, solve_bin15F,
    Matrix.cons_val] at h2
  have hc2 : c * (c + 1) = 0 := by linear_combination (1 / 2 : K) * h2
  rcases mul_eq_zero.mp hc2 with rfl | hc1
  · norm_num at h1
  · have hcm : c = -1 := by linear_combination hc1
    subst hcm; norm_num at h1

/-- **No-go: `Miwa + Binom` (`AABB`)** (contrasts sharply with `ABBB` `Miwa + 3 × B₁₅(±1)`!). -/
theorem not_genericAgreeS_mixed_miwa_binom_AABB (i : Fin 35) (hi : i ∈ ({15, 22} : Finset (Fin 35))) :
    ¬ GenericAgreeS (face4System ![miwa (1 : K) 1 (-1) 1, miwa 1 1 (-1) 1,
      evalP (binomialPoly i 1), evalP (binomialPoly i 1)]) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl
  · rw [evalP_bin15_eq_bin15F]
    set S := face4System ![miwa (1 : K) 1 (-1) 1, miwa 1 1 (-1) 1, bin15F 1, bin15F 1]
    intro hGA
    have hMA : S.MultiAffine :=
      face4System_multiAffine fun ℓ ↦ by
        fin_cases ℓ <;> first | exact miwa_multiAffine _ _ _ _ | exact multiAffine_bin15F _
    let z : Fin 11 → K := ![1, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
    have hreg : (initialOfCoords z).EightSlopeRegularS S := by
      refine ⟨fun ℓ ↦ ?_, fun k ↦ ?_⟩
      · fin_cases ℓ
        · change slope (miwa (1 : K) 1 (-1) 1) _ ≠ 0; rw [miwa_slope]; norm_num [Initial.lowerFace, initialOfCoords, z, Initial.faceLower₁₂₃, face]
        · change slope (miwa (1 : K) 1 (-1) 1) _ ≠ 0; rw [miwa_slope]; norm_num [Initial.lowerFace, initialOfCoords, z, Initial.faceLower₁₂₄, face]
        · change slope (bin15F (1 : K)) _ ≠ 0; rw [slope_bin15F]; norm_num [Initial.lowerFace, initialOfCoords, z, Initial.faceLower₁₃₄, face]
        · change slope (bin15F (1 : K)) _ ≠ 0; rw [slope_bin15F]; norm_num [Initial.lowerFace, initialOfCoords, z, Initial.faceLower₂₃₄, face]
      · fin_cases k
        · change slope (bin15F (1 : K)) _ ≠ 0; rw [slope_bin15F]; norm_num [initialOfCoords, z, Initial.upperFaceS, face]
        · change slope (bin15F (1 : K)) _ ≠ 0; rw [slope_bin15F]; norm_num [initialOfCoords, z, Initial.upperFaceS, face]
        · change slope (miwa (1 : K) 1 (-1) 1) _ ≠ 0; rw [miwa_slope]; norm_num [initialOfCoords, z, Initial.upperFaceS, face]
        · change slope (miwa (1 : K) 1 (-1) 1) _ ≠ 0; rw [miwa_slope]; norm_num [initialOfCoords, z, Initial.upperFaceS, face]
    have h1 := (agreeS_of_gaS_reg hMA hGA hreg).2.2
    simp only [S, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
      Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
      face4System, oppFace, initialOfCoords, z, face, miwa_solve, solve_bin15F,
      Matrix.cons_val] at h1
    norm_num at h1
  · rw [evalP_bin22_eq_bin22F]
    set S := face4System ![miwa (1 : K) 1 (-1) 1, miwa 1 1 (-1) 1, bin22F 1, bin22F 1]
    intro hGA
    have hMA : S.MultiAffine :=
      face4System_multiAffine fun ℓ ↦ by
        fin_cases ℓ <;> first | exact miwa_multiAffine _ _ _ _ | exact multiAffine_bin22F _
    let z : Fin 11 → K := ![1, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
    have hreg : (initialOfCoords z).EightSlopeRegularS S := by
      refine ⟨fun ℓ ↦ ?_, fun k ↦ ?_⟩
      · fin_cases ℓ
        · change slope (miwa (1 : K) 1 (-1) 1) _ ≠ 0; rw [miwa_slope]; norm_num [Initial.lowerFace, initialOfCoords, z, Initial.faceLower₁₂₃, face]
        · change slope (miwa (1 : K) 1 (-1) 1) _ ≠ 0; rw [miwa_slope]; norm_num [Initial.lowerFace, initialOfCoords, z, Initial.faceLower₁₂₄, face]
        · change slope (bin22F (1 : K)) _ ≠ 0; rw [slope_bin22F]; norm_num [Initial.lowerFace, initialOfCoords, z, Initial.faceLower₁₃₄, face]
        · change slope (bin22F (1 : K)) _ ≠ 0; rw [slope_bin22F]; norm_num [Initial.lowerFace, initialOfCoords, z, Initial.faceLower₂₃₄, face]
      · fin_cases k
        · change slope (bin22F (1 : K)) _ ≠ 0; rw [slope_bin22F]
          simp only [S, face4System, oppFace, initialOfCoords, z, Initial.upperFaceS,
            Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
            face, miwa_solve, Matrix.cons_val]; norm_num
        · change slope (bin22F (1 : K)) _ ≠ 0; rw [slope_bin22F]
          simp only [S, face4System, oppFace, initialOfCoords, z, Initial.upperFaceS,
            Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
            face, miwa_solve, Matrix.cons_val]; norm_num
        · change slope (miwa (1 : K) 1 (-1) 1) _ ≠ 0; rw [miwa_slope]; norm_num [initialOfCoords, z, Initial.upperFaceS, face]
        · change slope (miwa (1 : K) 1 (-1) 1) _ ≠ 0; rw [miwa_slope]; norm_num [initialOfCoords, z, Initial.upperFaceS, face]
    have h1 := (agreeS_of_gaS_reg hMA hGA hreg).2.2
    simp only [S, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
      Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
      face4System, oppFace, initialOfCoords, z, face, miwa_solve, solve_bin22F,
      Matrix.cons_val] at h1
    norm_num at h1

/-- **No-go: `Miwa + 3 × Rigid Binomial` (`ABBB`)** (contrasts with `Miwa + 3 × B₁₅(±1)`!). -/
theorem not_genericAgreeS_mixed_miwa_rigidBinom_ABBB :
    ¬ GenericAgreeS (face4System ![miwa (1 : K) 1 (-1) 1, evalP (binomialPoly 22 1),
      evalP (binomialPoly 22 1), evalP (binomialPoly 22 1)]) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  rw [evalP_bin22_eq_bin22F]
  set S := face4System ![miwa (1 : K) 1 (-1) 1, bin22F 1, bin22F 1, bin22F 1]
  intro hGA
  have hMA : S.MultiAffine :=
    face4System_multiAffine fun ℓ ↦ by
      fin_cases ℓ <;> first | exact miwa_multiAffine _ _ _ _ | exact multiAffine_bin22F _
  let z : Fin 11 → K := ![1, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
  have hreg : (initialOfCoords z).EightSlopeRegularS S := by
    refine ⟨fun ℓ ↦ ?_, fun k ↦ ?_⟩
    · fin_cases ℓ
      · change slope (miwa (1 : K) 1 (-1) 1) _ ≠ 0; rw [miwa_slope]; norm_num [Initial.lowerFace, initialOfCoords, z, Initial.faceLower₁₂₃, face]
      · change slope (bin22F (1 : K)) _ ≠ 0; rw [slope_bin22F]; norm_num [Initial.lowerFace, initialOfCoords, z, Initial.faceLower₁₂₄, face]
      · change slope (bin22F (1 : K)) _ ≠ 0; rw [slope_bin22F]; norm_num [Initial.lowerFace, initialOfCoords, z, Initial.faceLower₁₃₄, face]
      · change slope (bin22F (1 : K)) _ ≠ 0; rw [slope_bin22F]; norm_num [Initial.lowerFace, initialOfCoords, z, Initial.faceLower₂₃₄, face]
    · fin_cases k
      · change slope (bin22F (1 : K)) _ ≠ 0; rw [slope_bin22F]
        simp only [S, face4System, oppFace, initialOfCoords, z, Initial.upperFaceS,
          Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
          face, miwa_solve, solve_bin22F, Matrix.cons_val]; norm_num
      · change slope (bin22F (1 : K)) _ ≠ 0; rw [slope_bin22F]
        simp only [S, face4System, oppFace, initialOfCoords, z, Initial.upperFaceS,
          Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
          face, miwa_solve, solve_bin22F, Matrix.cons_val]; norm_num
      · change slope (bin22F (1 : K)) _ ≠ 0; rw [slope_bin22F]
        simp only [S, face4System, oppFace, initialOfCoords, z, Initial.upperFaceS,
          Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₃₄,
          face, miwa_solve, solve_bin22F, Matrix.cons_val]; norm_num
      · change slope (miwa (1 : K) 1 (-1) 1) _ ≠ 0; rw [miwa_slope]; norm_num [initialOfCoords, z, Initial.upperFaceS, face]
  have h1 := (agreeS_of_gaS_reg hMA hGA hreg).2.2
  simp only [S, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
    Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
    face4System, oppFace, initialOfCoords, z, face, miwa_solve, solve_bin22F,
    Matrix.cons_val] at h1
  norm_num at h1

/-- **No-go: `sBKP + Edge` (`AABB`)**. -/
theorem not_genericAgreeS_mixed_sbkp_edge_AABB :
    ¬ GenericAgreeS (face4System ![schwarzianBKP (K := K), schwarzianBKP,
      evalP (u0EdgeQuad 1 1 0), evalP (u0EdgeQuad 1 1 0)]) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  rw [evalP_u0Edge_eq_edgeF]
  set S := face4System ![schwarzianBKP (K := K), schwarzianBKP, edgeF 1 0, edgeF 1 0]
  intro hGA
  have hMA : S.MultiAffine :=
    face4System_multiAffine fun ℓ ↦ by
      fin_cases ℓ <;> first | exact schwarzianBKP_multiAffine | exact multiAffine_edgeF _ _
  let z : Fin 11 → K := ![1, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
  have hreg : (initialOfCoords z).EightSlopeRegularS S := by
    refine ⟨fun ℓ ↦ ?_, fun k ↦ ?_⟩
    · fin_cases ℓ
      · change slope schwarzianBKP _ ≠ 0; rw [slope_sBKP']; norm_num [Initial.lowerFace, initialOfCoords, z, Initial.faceLower₁₂₃, face]
      · change slope schwarzianBKP _ ≠ 0; rw [slope_sBKP']; norm_num [Initial.lowerFace, initialOfCoords, z, Initial.faceLower₁₂₄, face]
      · change slope (edgeF (1 : K) 0) _ ≠ 0; rw [slope_edgeF]; norm_num [Initial.lowerFace, initialOfCoords, z, Initial.faceLower₁₃₄, face]
      · change slope (edgeF (1 : K) 0) _ ≠ 0; rw [slope_edgeF]; norm_num [Initial.lowerFace, initialOfCoords, z, Initial.faceLower₂₃₄, face]
    · fin_cases k
      · change slope (edgeF (1 : K) 0) _ ≠ 0; rw [slope_edgeF]; norm_num [initialOfCoords, z, Initial.upperFaceS, face]
      · change slope (edgeF (1 : K) 0) _ ≠ 0; rw [slope_edgeF]; norm_num [initialOfCoords, z, Initial.upperFaceS, face]
      · change slope schwarzianBKP _ ≠ 0; rw [slope_sBKP']
        simp only [S, face4System, oppFace, initialOfCoords, z, Initial.upperFaceS,
          Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₃₄,
          Initial.faceLower₂₃₄, face, solve_sBKP', solve_edgeF, Matrix.cons_val]; norm_num
      · change slope schwarzianBKP _ ≠ 0; rw [slope_sBKP']
        simp only [S, face4System, oppFace, initialOfCoords, z, Initial.upperFaceS,
          Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
          Initial.faceLower₂₃₄, face, solve_sBKP', solve_edgeF, Matrix.cons_val]; norm_num
  have h1 := (agreeS_of_gaS_reg hMA hGA hreg).2.1
  simp only [S, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
    Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
    face4System, oppFace, initialOfCoords, z, face, solve_sBKP', solve_edgeF,
    Matrix.cons_val] at h1
  norm_num at h1

/-- **No-go: `sBKP + essD0` (`AABB`)**. -/
theorem not_genericAgreeS_mixed_sbkp_essD0_AABB :
    ¬ GenericAgreeS (face4System ![schwarzianBKP (K := K), schwarzianBKP,
      evalP (u0AffPoly 1 (-1) (-1) (-1) 1), evalP (u0AffPoly 1 (-1) (-1) (-1) 1)]) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  rw [evalP_u0Aff_eq_affF]
  set S := face4System ![schwarzianBKP (K := K), schwarzianBKP,
      affF (-1) (-1) (-1) 1, affF (-1) (-1) (-1) 1]
  intro hGA
  have hMA : S.MultiAffine :=
    face4System_multiAffine fun ℓ ↦ by
      fin_cases ℓ <;> first | exact schwarzianBKP_multiAffine | exact multiAffine_affF _ _ _ _
  let z : Fin 11 → K := ![1, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
  have hreg : (initialOfCoords z).EightSlopeRegularS S := by
    refine ⟨fun ℓ ↦ ?_, fun k ↦ ?_⟩
    · fin_cases ℓ
      · change slope schwarzianBKP _ ≠ 0; rw [slope_sBKP']; norm_num [Initial.lowerFace, initialOfCoords, z, Initial.faceLower₁₂₃, face]
      · change slope schwarzianBKP _ ≠ 0; rw [slope_sBKP']; norm_num [Initial.lowerFace, initialOfCoords, z, Initial.faceLower₁₂₄, face]
      · change slope (affF (-1) (-1) (-1) 1) _ ≠ 0; rw [slope_affF]; norm_num
      · change slope (affF (-1) (-1) (-1) 1) _ ≠ 0; rw [slope_affF]; norm_num
    · fin_cases k
      · change slope (affF (-1) (-1) (-1) 1) _ ≠ 0; rw [slope_affF]; norm_num
      · change slope (affF (-1) (-1) (-1) 1) _ ≠ 0; rw [slope_affF]; norm_num
      · change slope schwarzianBKP _ ≠ 0; rw [slope_sBKP']
        simp only [S, face4System, oppFace, initialOfCoords, z, Initial.upperFaceS,
          Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₃₄,
          Initial.faceLower₂₃₄, face, solve_sBKP', solve_affF, Matrix.cons_val]; norm_num
      · change slope schwarzianBKP _ ≠ 0; rw [slope_sBKP']
        simp only [S, face4System, oppFace, initialOfCoords, z, Initial.upperFaceS,
          Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
          Initial.faceLower₂₃₄, face, solve_sBKP', solve_affF, Matrix.cons_val]; norm_num
  have h1 := (agreeS_of_gaS_reg hMA hGA hreg).2.1
  simp only [S, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
    Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
    face4System, oppFace, initialOfCoords, z, face, solve_sBKP', solve_affF,
    Matrix.cons_val] at h1
  norm_num at h1

/-- **No-go: `Affine + Edge` (`AAAB`)** (contrasts sharply with `AABB` `mixedAffEdge_genericAgreeS_iff`!). -/
theorem not_genericAgreeS_mixed_aff_edge_AAAB :
    ¬ GenericAgreeS (face4System ![evalP (u0AffPoly (1 : K) 1 1 1 0),
      evalP (u0AffPoly 1 1 1 1 0), evalP (u0AffPoly 1 1 1 1 0), evalP (u0EdgeQuad 1 1 0)]) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  rw [evalP_u0Aff_eq_affF, evalP_u0Edge_eq_edgeF]
  set S := face4System ![affF (1 : K) 1 1 0, affF 1 1 1 0, affF 1 1 1 0, edgeF 1 0]
  intro hGA
  have hMA : S.MultiAffine :=
    face4System_multiAffine fun ℓ ↦ by
      fin_cases ℓ <;> first | exact multiAffine_affF _ _ _ _ | exact multiAffine_edgeF _ _
  let z : Fin 11 → K := ![1, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
  have hreg : (initialOfCoords z).EightSlopeRegularS S := by
    refine ⟨fun ℓ ↦ ?_, fun k ↦ ?_⟩
    · fin_cases ℓ
      · change slope (affF (1 : K) 1 1 0) _ ≠ 0; rw [slope_affF]; norm_num
      · change slope (affF (1 : K) 1 1 0) _ ≠ 0; rw [slope_affF]; norm_num
      · change slope (affF (1 : K) 1 1 0) _ ≠ 0; rw [slope_affF]; norm_num
      · change slope (edgeF (1 : K) 0) _ ≠ 0; rw [slope_edgeF]; norm_num [Initial.lowerFace, initialOfCoords, z, Initial.faceLower₂₃₄, face]
    · fin_cases k
      · change slope (edgeF (1 : K) 0) _ ≠ 0; rw [slope_edgeF]; norm_num [initialOfCoords, z, Initial.upperFaceS, face]
      · change slope (affF (1 : K) 1 1 0) _ ≠ 0; rw [slope_affF]; norm_num
      · change slope (affF (1 : K) 1 1 0) _ ≠ 0; rw [slope_affF]; norm_num
      · change slope (affF (1 : K) 1 1 0) _ ≠ 0; rw [slope_affF]; norm_num
  have h1 := (agreeS_of_gaS_reg hMA hGA hreg).1
  simp only [S, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
    Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
    face4System, oppFace, initialOfCoords, z, face, solve_affF, solve_edgeF,
    Matrix.cons_val] at h1
  norm_num at h1

/-- **No-go: `Miwa + Edge` (`AAAB`)**. -/
theorem not_genericAgreeS_mixed_miwa_edge_AAAB :
    ¬ GenericAgreeS (face4System ![miwa (1 : K) 1 (-1) 1, miwa 1 1 (-1) 1,
      miwa 1 1 (-1) 1, evalP (u0EdgeQuad 1 1 0)]) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  rw [evalP_u0Edge_eq_edgeF]
  set S := face4System ![miwa (1 : K) 1 (-1) 1, miwa 1 1 (-1) 1, miwa 1 1 (-1) 1, edgeF 1 0]
  intro hGA
  have hMA : S.MultiAffine :=
    face4System_multiAffine fun ℓ ↦ by
      fin_cases ℓ <;> first | exact miwa_multiAffine _ _ _ _ | exact multiAffine_edgeF _ _
  let z : Fin 11 → K := ![1, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
  have hreg : (initialOfCoords z).EightSlopeRegularS S := by
    refine ⟨fun ℓ ↦ ?_, fun k ↦ ?_⟩
    · fin_cases ℓ
      · change slope (miwa (1 : K) 1 (-1) 1) _ ≠ 0; rw [miwa_slope]; norm_num [Initial.lowerFace, initialOfCoords, z, Initial.faceLower₁₂₃, face]
      · change slope (miwa (1 : K) 1 (-1) 1) _ ≠ 0; rw [miwa_slope]; norm_num [Initial.lowerFace, initialOfCoords, z, Initial.faceLower₁₂₄, face]
      · change slope (miwa (1 : K) 1 (-1) 1) _ ≠ 0; rw [miwa_slope]; norm_num [Initial.lowerFace, initialOfCoords, z, Initial.faceLower₁₃₄, face]
      · change slope (edgeF (1 : K) 0) _ ≠ 0; rw [slope_edgeF]; norm_num [Initial.lowerFace, initialOfCoords, z, Initial.faceLower₂₃₄, face]
    · fin_cases k
      · change slope (edgeF (1 : K) 0) _ ≠ 0; rw [slope_edgeF]; norm_num [initialOfCoords, z, Initial.upperFaceS, face]
      · change slope (miwa (1 : K) 1 (-1) 1) _ ≠ 0; rw [miwa_slope]; norm_num [initialOfCoords, z, Initial.upperFaceS, face]
      · change slope (miwa (1 : K) 1 (-1) 1) _ ≠ 0; rw [miwa_slope]; norm_num [initialOfCoords, z, Initial.upperFaceS, face]
      · change slope (miwa (1 : K) 1 (-1) 1) _ ≠ 0; rw [miwa_slope]; norm_num [initialOfCoords, z, Initial.upperFaceS, face]
  have h1 := (agreeS_of_gaS_reg hMA hGA hreg).1
  simp only [S, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
    Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
    face4System, oppFace, initialOfCoords, z, face, miwa_solve, solve_edgeF,
    Matrix.cons_val] at h1
  norm_num at h1

/-- **No-go: `essD0 + Edge` (`AABB`)** (contrasts with 3-family `(homAff, essD0, edge, edge)`!). -/
theorem not_genericAgreeS_mixed_essD0_edge_AABB :
    ¬ GenericAgreeS (face4System ![evalP (u0AffPoly (1 : K) (-1) (-1) (-1) 1),
      evalP (u0AffPoly 1 (-1) (-1) (-1) 1), evalP (u0EdgeQuad 1 (-1) 0),
      evalP (u0EdgeQuad 1 (-1) 0)]) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  rw [evalP_u0Aff_eq_affF, evalP_u0Edge_eq_edgeF]
  set S := face4System ![affF (-1 : K) (-1) (-1) 1, affF (-1) (-1) (-1) 1, edgeF (-1) 0, edgeF (-1) 0]
  intro hGA
  have hMA : S.MultiAffine :=
    face4System_multiAffine fun ℓ ↦ by
      fin_cases ℓ <;> first | exact multiAffine_affF _ _ _ _ | exact multiAffine_edgeF _ _
  let z : Fin 11 → K := ![1, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
  have hreg : (initialOfCoords z).EightSlopeRegularS S := by
    refine ⟨fun ℓ ↦ ?_, fun k ↦ ?_⟩
    · fin_cases ℓ
      · change slope (affF (-1) (-1) (-1) 1) _ ≠ 0; rw [slope_affF]; norm_num
      · change slope (affF (-1) (-1) (-1) 1) _ ≠ 0; rw [slope_affF]; norm_num
      · change slope (edgeF (-1 : K) 0) _ ≠ 0; rw [slope_edgeF]; norm_num [Initial.lowerFace, initialOfCoords, z, Initial.faceLower₁₃₄, face]
      · change slope (edgeF (-1 : K) 0) _ ≠ 0; rw [slope_edgeF]; norm_num [Initial.lowerFace, initialOfCoords, z, Initial.faceLower₂₃₄, face]
    · fin_cases k
      · change slope (edgeF (-1 : K) 0) _ ≠ 0; rw [slope_edgeF]; norm_num [initialOfCoords, z, Initial.upperFaceS, face]
      · change slope (edgeF (-1 : K) 0) _ ≠ 0; rw [slope_edgeF]; norm_num [initialOfCoords, z, Initial.upperFaceS, face]
      · change slope (affF (-1) (-1) (-1) 1) _ ≠ 0; rw [slope_affF]; norm_num
      · change slope (affF (-1) (-1) (-1) 1) _ ≠ 0; rw [slope_affF]; norm_num
  have h1 := (agreeS_of_gaS_reg hMA hGA hreg).2.1
  simp only [S, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
    Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
    face4System, oppFace, initialOfCoords, z, face, solve_affF, solve_edgeF,
    Matrix.cons_val] at h1
  norm_num at h1

end MixedNoGo

end

end IntegrableSystems.CubeType.O2Ext
