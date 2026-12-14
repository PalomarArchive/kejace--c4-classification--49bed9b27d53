module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Thm48
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Thm55
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Thm55Res

/-!
# Theorem 55.1: the first pair at the generic point (O2F-75, setup)

Jet tower `docs/conjectures/o2-jet-tower.md` §55. Over `F = Frac K[z₀..z₁₀]` (`z₁..z₄ = ξ_i`,
`z₅..z₁₀ = ξ₁₂, ξ₁₃, ξ₁₄, ξ₂₃, ξ₂₄, ξ₃₄`):

* `Lp l c`, `Sp l e κ c` ∈ `K[z]`: `λ_c` and the numerator of the lower value of cube `c`
  (`123, 124, 134, 234`); `τz c = Sp/Lp` is the lower value `η_c`;
* `uv τ i`: the seven values of upper cube `up-(i+1)` (and `0` in slot 7); `Nz`, `Dz`: numerator
  and denominator of its top for the upper rule;
* `rel0`: `PairCons` gives `N₀ D_j = N_j D₀` at the generic point (bridge through
  `pairCons_cross_eq`);
* `Lp_eq`: `Lp l c = lf (cf l c)` with `cf` the coefficient vector of `λ_c` (`cubeForm`).

Not claimed: Theorem 55.1 itself.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1.T55

open Function MvPolynomial O2PairTable O2PairTower O2Thm12Pair
open SymmetricOctic (lowerVecVal)

set_option linter.unusedSectionVars false

noncomputable section

section Ring

variable {A : Type*} [CommRing A]

/-- `λ(Δ; Δ′)` at a vertex vector. -/
def lin55 (l : Fin 4 → A) (v : Fin 8 → A) : A :=
  l 0 * (v 1 - v 3) + l 1 * (v 2 - v 3) + l 2 * (v 4 - v 6) + l 3 * (v 5 - v 6)

/-- The numerator of the solved top: `bRule = X₇ · lin55 − sv55`. -/
def sv55 (l : Fin 4 → A) (e : Fin 3 → A) (κ : Fin 2 → Fin 2 → A) (v : Fin 8 → A) : A :=
  (e 0 * v 0 + e 1 * v 3 + e 2 * v 6) * lin55 l v + e 1 * (l 0 + l 1) * (v 1 - v 3) * (v 2 - v 3)
    + e 2 * (l 2 + l 3) * (v 4 - v 6) * (v 5 - v 6)
    - (κ 0 0 * (v 1 - v 3) * (v 4 - v 6) + κ 0 1 * (v 1 - v 3) * (v 5 - v 6)
      + κ 1 0 * (v 2 - v 3) * (v 4 - v 6) + κ 1 1 * (v 2 - v 3) * (v 5 - v 6))

theorem map_lin55 {B : Type*} [CommRing B] (φ : A →+* B) (l : Fin 4 → A) (v : Fin 8 → A) :
    φ (lin55 l v) = lin55 (φ ∘ l) (φ ∘ v) := by
  simp [lin55]

theorem map_sv55 {B : Type*} [CommRing B] (φ : A →+* B) (l : Fin 4 → A) (e : Fin 3 → A)
    (κ : Fin 2 → Fin 2 → A) (v : Fin 8 → A) :
    φ (sv55 l e κ v) = sv55 (φ ∘ l) (φ ∘ e) (fun a b ↦ φ (κ a b)) (φ ∘ v) := by
  simp [sv55, lin55]

/-- `sv55` is affine in each slot. -/
theorem sv55_affine (l : Fin 4 → A) (e : Fin 3 → A) (κ : Fin 2 → Fin 2 → A) (v : Fin 8 → A)
    (s : Fin 8) : sv55 l e κ v = v s * (sv55 l e κ (update v s 1) - sv55 l e κ (update v s 0)) +
      sv55 l e κ (update v s 0) := by
  fin_cases s <;> simp [sv55, lin55, update] <;> ring

theorem lin55_affine (l : Fin 4 → A) (v : Fin 8 → A) (s : Fin 8) :
    lin55 l v = lin55 l (Pi.single s 1) * v s + lin55 l (update v s 0) := by
  fin_cases s <;> simp [lin55, update, Pi.single_apply] <;> ring

end Ring

variable {K : Type*} [Field K]

theorem evalP_bRule55 (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) (v : Fin 8 → K) :
    evalP (bRule l e κ) v = v 7 * lin55 l v - sv55 l e κ v := by
  simp [evalP, bRule, lin55, sv55]; ring

/-- `K[z₀..z₁₀]`. -/
abbrev Rz (K : Type*) [Field K] := MvPolynomial (Fin 11) K
/-- Its fraction field. -/
abbrev Fz (K : Type*) [Field K] := FractionRing (Rz K)
/-- `K[z] → F`. -/
abbrev αz : Rz K →+* Fz K := algebraMap (Rz K) (Fz K)
/-- `K → F`. -/
abbrev ιz : K →+* Fz K := (αz (K := K)).comp C

/-- The generic point. -/
def xz (j : Fin 11) : Fz K := αz (X j)

/-- `λ_c`. -/
def Lp (l : Fin 4 → K) (c : Fin 4) : Rz K := lin55 (C ∘ l) (lowerVecVal (X : Fin 11 → Rz K) 0 c)

/-- The numerator of the lower value of cube `c`. -/
def Sp (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) (c : Fin 4) : Rz K :=
  sv55 (C ∘ l) (C ∘ e) (fun a b ↦ C (κ a b)) (lowerVecVal (X : Fin 11 → Rz K) 0 c)

/-- The lower value `η_c = Sp/Lp`. -/
def τz (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) (c : Fin 4) : Fz K :=
  αz (Sp l e κ c) / αz (Lp l c)

/-- The values of upper cube `i`, lower values `τ`. -/
def uv (τ : Fin 4 → Fz K) (i : Fin 4) : Fin 8 → Fz K :=
  ![xz ((![1, 2, 3, 4] : Fin 4 → Fin 11) i), xz ((![5, 5, 6, 7] : Fin 4 → Fin 11) i),
    xz ((![6, 8, 8, 9] : Fin 4 → Fin 11) i), xz ((![7, 9, 10, 10] : Fin 4 → Fin 11) i),
    τ (upLow i 0), τ (upLow i 1), τ (upLow i 2), 0]

/-- Numerator of the top of upper cube `i`. -/
def Nz (l' : Fin 4 → K) (e' : Fin 3 → K) (κ' : Fin 2 → Fin 2 → K) (τ : Fin 4 → Fz K) (i : Fin 4) :
    Fz K :=
  sv55 (ιz ∘ l') (ιz ∘ e') (fun a b ↦ ιz (κ' a b)) (uv τ i)

/-- Denominator of the top of upper cube `i`. -/
def Dz (l' : Fin 4 → K) (τ : Fin 4 → Fz K) (i : Fin 4) : Fz K := lin55 (ιz ∘ l') (uv τ i)

/-! ## The bridge from `PairCons` -/

private theorem tab_map55 {F : Type*} [Field F] (f : K →+* F) (l : Fin 4 → K) (e : Fin 3 → K)
    (κ : Fin 2 → Fin 2 → K) :
    tab (bRule (f ∘ l) (f ∘ e) (fun a b ↦ f (κ a b))) = f ∘ tab (bRule l e κ) := by
  ext S
  have hb : (boolVec S : Fin 8 → F) = f ∘ boolVec S := by
    ext j; simp only [boolVec, comp_apply]; split_ifs <;> simp
  simp only [tab, comp_apply]
  rw [hb]
  simp [bRule]

private theorem lowerVecVal_xz (ℓ : Fin 4) :
    lowerVecVal (xz (K := K)) 0 ℓ = αz ∘ lowerVecVal (X : Fin 11 → Rz K) 0 ℓ := by
  fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal, xz]

theorem lin_xz (l : Fin 4 → K) (ℓ : Fin 4) :
    lin55 (ιz ∘ l) (lowerVecVal (xz (K := K)) 0 ℓ) = αz (Lp l ℓ) := by
  rw [lowerVecVal_xz, Lp, map_lin55]; rfl

theorem sv_xz (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) (ℓ : Fin 4) :
    sv55 (ιz ∘ l) (ιz ∘ e) (fun a b ↦ ιz (κ a b)) (lowerVecVal (xz (K := K)) 0 ℓ) =
      αz (Sp l e κ ℓ) := by
  rw [lowerVecVal_xz, Sp, map_sv55]; rfl

private theorem lowA55 {F : Type*} [Field F] (l : Fin 4 → F) (e : Fin 3 → F)
    (κ : Fin 2 → Fin 2 → F) (z : Fin 11 → F) (ℓ : Fin 4) :
    lowA (evalP (bRule l e κ)) z ℓ = lin55 l (lowerVecVal z 0 ℓ) := by
  simp only [lowA, evalP_bRule55]
  fin_cases ℓ <;> simp [lowerVecVal, lin55, sv55] <;> ring

private theorem lowB55 {F : Type*} [Field F] (l : Fin 4 → F) (e : Fin 3 → F)
    (κ : Fin 2 → Fin 2 → F) (z : Fin 11 → F) (ℓ : Fin 4) :
    lowB (evalP (bRule l e κ)) z ℓ = -sv55 l e κ (lowerVecVal z 0 ℓ) := by
  simp only [lowB, evalP_bRule55]
  fin_cases ℓ <;> simp [lowerVecVal]

/-- **The pair relation at the generic point.** -/
theorem rel0 {l l' : Fin 4 → K} {e e' : Fin 3 → K} {κ κ' : Fin 2 → Fin 2 → K}
    (h : PairCons (bRule l e κ) (bRule l' e' κ')) (hL : ∀ c, Lp l c ≠ 0) (j : Fin 4) :
    Nz l' e' κ' (τz l e κ) 0 * Dz l' (τz l e κ) j =
      Nz l' e' κ' (τz l e κ) j * Dz l' (τz l e κ) 0 := by
  set lo := bRule (ιz ∘ l) (ιz ∘ e) (fun a b ↦ ιz (κ a b))
  set up := bRule (ιz ∘ l') (ιz ∘ e') (fun a b ↦ ιz (κ' a b))
  have hF : PairCons lo up := fun j ↦ by
    rw [tab_map55, tab_map55, ← map_crossPolyV2, h j, map_zero]
  have hA : ∀ ℓ, lowA (evalP lo) xz ℓ ≠ 0 := fun ℓ ↦ by
    rw [lowA55, lin_xz]; exact alg_ne_zero (hL ℓ)
  have key := pairCons_cross_eq hF (multiAffine_bRule _ _ _) (multiAffine_bRule _ _ _) xz j
    (fun k ↦ hA _) (fun k ↦ hA _)
  have hs : ∀ ℓ, sTop (evalP lo) xz ℓ = τz l e κ ℓ := fun ℓ ↦ by
    rw [sTop, lowB55, lowA55, lin_xz, sv_xz, τz, neg_neg]
  have hv : ∀ i c, upVec (evalP lo) xz i c = update (uv (τz l e κ) i) 7 c := fun i c ↦ by
    ext k; fin_cases i <;> fin_cases k <;> simp [upVec, uv, hs, xz]
  have hq : ∀ i c, evalP up (upVec (evalP lo) xz i c) =
      c * Dz l' (τz l e κ) i - Nz l' e' κ' (τz l e κ) i := fun i c ↦ by
    rw [hv, evalP_bRule55, Dz, Nz]
    simp [lin55, sv55, update]
  simp only [hq] at key
  have hd : ∀ i, dProd (evalP lo) xz i ≠ 0 := fun i ↦ by
    simp only [dProd]; exact mul_ne_zero (mul_ne_zero (hA _) (hA _)) (hA _)
  have := (mul_eq_zero.mp key).resolve_left (mul_ne_zero (hd 0) (hd j))
  linear_combination -this

/-! ## `λ_c` as a linear form -/

/-- The coefficient vector of `λ_c` on `z₀..z₁₀`. -/
def cf (l : Fin 4 → K) (c : Fin 4) : Fin 11 → K := Fin.cons 0 (cubeForm l c)

theorem Lp_eq (l : Fin 4 → K) (c : Fin 4) : Lp l c = lf (cf l c) := by
  fin_cases c <;>
    simp [Lp, lf, cf, cubeForm, lam6, lin55, lowerVecVal, Fin.sum_univ_succ, Fin.cons] <;> ring

end

end IntegrableSystems.CubeType.O2ConjS1.T55
