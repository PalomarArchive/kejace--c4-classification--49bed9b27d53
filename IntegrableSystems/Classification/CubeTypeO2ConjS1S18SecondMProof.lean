module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18Mob
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18FirstProof
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18Prop874
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18Prop659
public import IntegrableSystems.Classification.CubeTypeO2ConjS1TopsCfgV1
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18WForm
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18WDiv2
public import IntegrableSystems.Classification.CubeTypeO2ConjS1TopsK3L4Proof
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Lemma651Main

/-!
# S1.8, O2F-86d/l/u & full `S1_8`: closing `SecondPairMob34`, `SecondPairMob16`, `ExitConst`, and `S1_8`

Closes the final two patterns of `SecondPairMob` in pure Lean (zero CAS) and assembles 100% of `S1_8`:
* `secondPairMob34`: pattern `{3,4}` (`l = ![a, -a, 0, c]`, `μ = ![b, -b, 0, m]`).
  - When `κ 0 0 + κ 0 1 ≠ 0 ∨ κ 1 0 + κ 1 1 ≠ 0`, on flat face 0 (`z₅ = z₆ = z₇ = 0`), `u0MV(u₀) = 0`
    and `s18aV(u₀) ≠ 0` force the cleared polynomial `u0MClr(z, j) = 0` for `j ∈ {1, 2, 3}`; finite
    differences in the level-one scaling parameter `s` immediately contradict `a, b, c, m, p₁, p₂ ≠ 0`.
  - When `κ 0 1 = -κ 0 0` and `κ 1 1 = -κ 1 0` with `κ 0 0 ≠ 0 ∨ κ 1 0 ≠ 0`, on flat face 1
    (`z₅ = z₈ = z₉ = 0`), `u0MV(u₁) = 0` and `s18aV(u₁) ≠ 0` directly force `u0MClr(z, 0) = 0`
    from `PairCons` at `j = 1`, whose finite differences in `s` contradict `a, b, c, m, p₁, p₂ ≠ 0`.
* `secondPairMob16`: pattern `{1,6}` (`l = ![0, l₁, l₂, -l₂]`, `μ = ![0, m₁, m₂, -m₂]`), reduced to
  `secondPairMob34` by the 4-cube reversal `rev3` (`1 ↔ 3`, `4 ↔ 6`), proving `upperAV2 0 ≠ 0`
  whenever `κ` is not of type (L).

Assemblies:
* `secondPairMob : SecondPairMob` (O2F-86d — all 18 Möbius second-pair patterns),
* `secondPairMobR : SecondPairMobR` (O2F-86l),
* `exitConst : ExitConst` (O2F-86u — Theorems 65.11, 86.10, 87.5),
* **`s1_8 : S1_8`** (Corollary 87.6 — 100% of S1.8 closed!).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2Thm5Segre O2PairTable O2PairTower O2Thm12Pair
open SymmetricOctic (lowerVecVal)

noncomputable section

variable {K : Type*} [Field K]

/-! ## General finite-difference and open-set helpers -/

private theorem diff2_0 (f : K → K) (hf : ∀ t, f t = 0) :
    f 1 - 2 * f 0 + f (-1) = 0 := by
  rw [hf 1, hf 0, hf (-1)]; ring

private theorem diff3_0 (f : K → K) (hf : ∀ t, f t = 0) :
    f 2 - 3 * f 1 + 3 * f 0 - f (-1) = 0 := by
  rw [hf 2, hf 1, hf 0, hf (-1)]; ring

private theorem diff4_0 (f : K → K) (hf : ∀ t, f t = 0) :
    f 2 - 4 * f 1 + 6 * f 0 - 4 * f (-1) + f (-2) = 0 := by
  rw [hf 2, hf 1, hf 0, hf (-1), hf (-2)]; ring

private theorem diff5_0 (f : K → K) (hf : ∀ t, f t = 0) :
    f 3 - 5 * f 2 + 10 * f 1 - 10 * f 0 + 5 * f (-1) - f (-2) = 0 := by
  rw [hf 3, hf 2, hf 1, hf 0, hf (-1), hf (-2)]; ring

private theorem diff6_0 (f : K → K) (hf : ∀ t, f t = 0) :
    f 3 - 6 * f 2 + 15 * f 1 - 20 * f 0 + 15 * f (-1) - 6 * f (-2) + f (-3) = 0 := by
  rw [hf 3, hf 2, hf 1, hf 0, hf (-1), hf (-2), hf (-3)]; ring

private theorem poly_zero_open [CharZero K] {n : ℕ} {P G : MvPolynomial (Fin n) K}
    (hG : G ≠ 0) (h : ∀ v : Fin n → K, eval v G ≠ 0 → eval v P = 0) : P = 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hGP : G * P = 0 := MvPolynomial.funext fun v ↦ by
    rw [map_mul, map_zero]
    by_cases hv : eval v G = 0
    · rw [hv, zero_mul]
    · rw [h v hv, mul_zero]
  exact (mul_eq_zero.mp hGP).resolve_left hG

private theorem pairRel0_u3_K {l μ : Fin 4 → K} {p₁ p₂ : K} {κ J Kd : Fin 2 → Fin 2 → K}
    (h : PairCons (bRule l ![0, p₁, 0] κ)
      ((X 7 - C p₂ * X 3) * aForm μ p₁ J + u3Form p₁ p₂ μ J Kd))
    (z : Fin 11 → K) (τ : Fin 4 → K)
    (hlin : ∀ ℓ, t48linV l (lowerVecVal z 0 ℓ) ≠ 0)
    (hτ : ∀ ℓ, t48SV l ![0, p₁, 0] κ (lowerVecVal z 0 ℓ) = τ ℓ * t48linV l (lowerVecVal z 0 ℓ))
    (j : Fin 4) :
    u0MV μ p₁ p₂ J Kd (t48upv z τ 0) * s18aV μ p₁ J (t48upv z τ j) -
      u0MV μ p₁ p₂ J Kd (t48upv z τ j) * s18aV μ p₁ J (t48upv z τ 0) = 0 := by
  have hlow : ∀ i k, lowA (evalP (bRule l ![0, p₁, 0] κ)) z (upLow i k) ≠ 0 :=
    fun i k ↦ by rw [t48lowA_bRule]; exact hlin _
  have key := s18pairRel0 (multiAffine_bRule _ _ _) (s18multiAffine_u3 μ p₁ p₂ J Kd) h z j
    (hlow 0) (hlow j)
  have ev : ∀ (v : Fin 8 → K) (t : K),
      evalP ((X 7 - C p₂ * X 3) * aForm μ p₁ J + u3Form p₁ p₂ μ J Kd) (Function.update v 7 t) =
        t * s18aV μ p₁ J v + u0MV μ p₁ p₂ J Kd v := fun v t ↦ by
    have e1 := s18evalP_aForm μ p₁ J (Function.update v 7 t)
    have e2 := s18evalP_u3Form μ p₁ p₂ J Kd (Function.update v 7 t)
    simp only [evalP] at e1 e2 ⊢
    rw [map_add, map_mul, map_sub, map_mul, eval_X, eval_X, eval_C, e1, e2]
    simp [u0MV, s18aV, s18bilV, t48linV, s18u3V, Function.update]
    ring
  simp only [t48upVec_eq z τ hlin hτ, ev] at key
  linear_combination key

/-! ## Part 1: Pattern `{3,4}` (`SecondPairMob34`) -/

section Pat34

/-- Cleared `aForm` for `μ = ![b, -b, 0, m]` (multiplied by `da * db * dc^2`). -/
private def aFClr34 {R : Type*} [CommRing R] (b m p₁ : R) (J : Fin 2 → Fin 2 → R)
    (x0 w1 w2 w3 na nb nc da db dc : R) : R :=
  let D1 := w1 - w3
  let D2 := w2 - w3
  let E1c := (na * dc - nc * da) * db
  let E2c := (nb * dc - nc * db) * da
  (nc - p₁ * x0 * dc) * (b * (D1 - D2) * da * db * dc + m * E2c)
    + m * (na * dc - nc * da) * (nb * dc - nc * db)
    + ((J 0 0 * D1 + J 1 0 * D2) * E1c + (J 0 1 * D1 + J 1 1 * D2) * E2c) * dc

/-- Cleared `u0MV` for `μ = ![b, -b, 0, m]` (multiplied by `da * db * dc^2`). -/
private def u0MClr34 {R : Type*} [CommRing R] (b m p₁ p₂ : R) (J Kd : Fin 2 → Fin 2 → R)
    (x0 w1 w2 w3 na nb nc da db dc : R) : R :=
  let D1 := w1 - w3
  let D2 := w2 - w3
  let E1c := (na * dc - nc * da) * db
  let E2c := (nb * dc - nc * db) * da
  0 - p₂ * w3 * aFClr34 b m p₁ J x0 w1 w2 w3 na nb nc da db dc
    + (nc - p₁ * x0 * dc) * ((Kd 0 0 * D1 + Kd 1 0 * D2) * E1c + (Kd 0 1 * D1 + Kd 1 1 * D2) * E2c)
    + D1 * D2 * (-(p₂ * (J 0 0 + J 1 0)) * E1c - (p₂ * (J 0 1 + J 1 1)) * E2c) * dc
    + (na * dc - nc * da) * (nb * dc - nc * db) *
        ((Kd 0 0 + Kd 0 1) * D1 + (Kd 1 0 + Kd 1 1) * D2)

/-- Cleared `u0MV` on upper face `i` for pattern `{3,4}`. -/
private def u0MFace34 {R : Type*} [CommRing R] (a b c m p₁ p₂ : R)
    (κ J Kd : Fin 2 → Fin 2 → R) (z : Fin 11 → R) (i : Fin 4) : R :=
  let l : Fin 4 → R := ![a, -a, 0, c]
  let na := t48SV l ![0, p₁, 0] κ (lowerVecVal z 0 (upLow i 0))
  let nb := t48SV l ![0, p₁, 0] κ (lowerVecVal z 0 (upLow i 1))
  let nc := t48SV l ![0, p₁, 0] κ (lowerVecVal z 0 (upLow i 2))
  let da := t48linV l (lowerVecVal z 0 (upLow i 0))
  let db := t48linV l (lowerVecVal z 0 (upLow i 1))
  let dc := t48linV l (lowerVecVal z 0 (upLow i 2))
  u0MClr34 b m p₁ p₂ J Kd (t48wv z i 0) (t48wv z i 1) (t48wv z i 2) (t48wv z i 3)
    na nb nc da db dc

private theorem u0MFace34_eq {a b c m p₁ p₂ : K} {κ J Kd : Fin 2 → Fin 2 → K}
    (z : Fin 11 → K) (i : Fin 4)
    (hlin : ∀ ℓ, t48linV ![a, -a, 0, c] (lowerVecVal z 0 ℓ) ≠ 0) :
    u0MFace34 a b c m p₁ p₂ κ J Kd z i =
      t48linV ![a, -a, 0, c] (lowerVecVal z 0 (upLow i 0)) *
      t48linV ![a, -a, 0, c] (lowerVecVal z 0 (upLow i 1)) *
      t48linV ![a, -a, 0, c] (lowerVecVal z 0 (upLow i 2)) ^ 2 *
      u0MV ![b, -b, 0, m] p₁ p₂ J Kd
        (t48upv z (fun ℓ ↦ t48SV ![a, -a, 0, c] ![0, p₁, 0] κ (lowerVecVal z 0 ℓ) /
          t48linV ![a, -a, 0, c] (lowerVecVal z 0 ℓ)) i) := by
  have ha := hlin (upLow i 0)
  have hb := hlin (upLow i 1)
  have hc := hlin (upLow i 2)
  simp only [u0MFace34, u0MClr34, aFClr34, u0MV, s18aV, s18u3V, s18bilV, t48upv,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  generalize t48linV ![a, -a, 0, c] (lowerVecVal z 0 (upLow i 0)) = d0 at ha ⊢
  generalize t48linV ![a, -a, 0, c] (lowerVecVal z 0 (upLow i 1)) = d1 at hb ⊢
  generalize t48linV ![a, -a, 0, c] (lowerVecVal z 0 (upLow i 2)) = d2 at hc ⊢
  generalize t48SV ![a, -a, 0, c] ![0, p₁, 0] κ (lowerVecVal z 0 (upLow i 0)) = n0
  generalize t48SV ![a, -a, 0, c] ![0, p₁, 0] κ (lowerVecVal z 0 (upLow i 1)) = n1
  generalize t48SV ![a, -a, 0, c] ![0, p₁, 0] κ (lowerVecVal z 0 (upLow i 2)) = n2
  simp only [t48linV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [ha, hb, hc]
  ring

private theorem u0MFace34_eval {a b c m p₁ p₂ : K} {κ J Kd : Fin 2 → Fin 2 → K} {n : ℕ}
    (zP : Fin 11 → MvPolynomial (Fin n) K) (v : Fin n → K) (i : Fin 4) :
    eval v (u0MFace34 (C a) (C b) (C c) (C m) (C p₁) (C p₂)
        (fun r s ↦ C (κ r s)) (fun r s ↦ C (J r s)) (fun r s ↦ C (Kd r s)) zP i) =
      u0MFace34 a b c m p₁ p₂ κ J Kd (fun k ↦ eval v (zP k)) i := by
  have hl : ∀ ℓ j, eval v (lowerVecVal zP 0 ℓ j) = lowerVecVal (fun k ↦ eval v (zP k)) 0 ℓ j := by
    intro ℓ j; fin_cases ℓ <;> fin_cases j <;> simp [lowerVecVal]
  have hw : ∀ k, eval v (t48wv zP i k) = t48wv (fun q ↦ eval v (zP q)) i k := by
    intro k; fin_cases i <;> fin_cases k <;> simp [t48wv]
  simp only [u0MFace34, u0MClr34, aFClr34, t48SV, t48linV, map_add, map_sub, map_mul, map_neg,
    map_zero, eval_C, hl, hw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

private theorem u0MFace34_flat0 [CharZero K] {a b c m p₁ p₂ : K}
    (ha : a ≠ 0) (hm : m ≠ 0) (hp1 : p₁ ≠ 0)
    {κ J Kd : Fin 2 → Fin 2 → K} (hsum : κ 0 0 + κ 0 1 ≠ 0 ∨ κ 1 0 + κ 1 1 ≠ 0)
    (hP : PairCons (bRule ![a, -a, 0, c] ![0, p₁, 0] κ)
      ((X 7 - C p₂ * X 3) * aForm ![b, -b, 0, m] p₁ J + u3Form p₁ p₂ ![b, -b, 0, m] J Kd))
    (j : Fin 4) (z1 z2 z3 z4 z8 z9 z10 : K) :
    u0MFace34 a b c m p₁ p₂ κ J Kd ![0, z1, z2, z3, z4, 0, 0, 0, z8, z9, z10] j = 0 := by
  set zP : Fin 11 → MvPolynomial (Fin 7) K := ![0, X 0, X 1, X 2, X 3, 0, 0, 0, X 4, X 5, X 6]
  set lP : Fin 4 → MvPolynomial (Fin 7) K := ![C a, -C a, 0, C c]
  set κP : Fin 2 → Fin 2 → MvPolynomial (Fin 7) K := fun r s ↦ C (κ r s)
  set D : Fin 4 → MvPolynomial (Fin 7) K := fun ℓ ↦ t48linV lP (lowerVecVal zP 0 ℓ)
  set N : Fin 4 → MvPolynomial (Fin 7) K := fun ℓ ↦ t48SV lP ![0, C p₁, 0] κP (lowerVecVal zP 0 ℓ)
  set F1 : MvPolynomial (Fin 7) K := N 0 - C p₁ * X 0 * D 0
  set F2 : MvPolynomial (Fin 7) K := N 1 * D 2 - N 2 * D 1
  set G : MvPolynomial (Fin 7) K := D 0 * D 1 * D 2 * D 3 * F1 * F2
  set P : MvPolynomial (Fin 7) K :=
    u0MFace34 (C a) (C b) (C c) (C m) (C p₁) (C p₂) κP (fun r s ↦ C (J r s))
      (fun r s ↦ C (Kd r s)) zP j
  have hG : G ≠ 0 := by
    have hD0 : D 0 ≠ 0 := fun h0 ↦ ha (by
      have h := congrArg (eval ![1, 0, 0, 0, 0, 0, 0]) h0
      simp [D, lP, zP, t48linV, lowerVecVal] at h; exact h)
    have hD1 : D 1 ≠ 0 := fun h0 ↦ ha (by
      have h := congrArg (eval ![1, 0, 0, 0, 0, 0, 0]) h0
      simp [D, lP, zP, t48linV, lowerVecVal] at h; exact h)
    have hD2 : D 2 ≠ 0 := fun h0 ↦ ha (by
      have h := congrArg (eval ![1, 0, 0, 0, 0, 0, 0]) h0
      simp [D, lP, zP, t48linV, lowerVecVal] at h; exact h)
    have hD3 : D 3 ≠ 0 := fun h0 ↦ ha (by
      have h := congrArg (eval ![0, 1, 0, 0, 0, 0, 0]) h0
      simp [D, lP, zP, t48linV, lowerVecVal] at h; exact h)
    have hF1 : F1 ≠ 0 := fun h0 ↦ mul_ne_zero ha hp1 (by
      have h := congrArg (eval ![1, 0, 2, 0, 0, 0, 0]) h0
      simp [F1, D, N, lP, κP, zP, t48SV, t48linV, lowerVecVal] at h
      linear_combination h)
    have hF2 : F2 ≠ 0 := by
      intro h0
      rcases hsum with h0s | h1s
      · have h := congrArg (eval ![1, 0, 2, 0, 0, 1, 0]) h0
        simp [F2, D, N, lP, κP, zP, t48SV, t48linV, lowerVecVal] at h
        rcases h with h | h
        · exact h0s (by linear_combination h)
        · exact ha (by linear_combination -h)
      · have h := congrArg (eval ![0, 1, 2, 0, 0, 1, 0]) h0
        simp [F2, D, N, lP, κP, zP, t48SV, t48linV, lowerVecVal] at h
        rcases h with h | h
        · exact h1s (by linear_combination h)
        · exact ha h
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hD0 hD1) hD2) hD3) hF1) hF2
  have hP0 : P = 0 := by
    refine poly_zero_open hG fun v hv ↦ ?_
    simp only [G, map_mul, ne_eq, mul_eq_zero, not_or] at hv
    obtain ⟨⟨⟨⟨⟨hd0, hd1⟩, hd2⟩, hd3⟩, hf1⟩, hf2⟩ := hv
    set z : Fin 11 → K := fun k ↦ eval v (zP k)
    have hD_ev : ∀ ℓ, eval v (D ℓ) = t48linV ![a, -a, 0, c] (lowerVecVal z 0 ℓ) := fun ℓ ↦ by
      fin_cases ℓ <;> simp [D, lP, zP, z, t48linV, lowerVecVal]
    have hN_ev : ∀ ℓ, eval v (N ℓ) = t48SV ![a, -a, 0, c] ![0, p₁, 0] κ (lowerVecVal z 0 ℓ) :=
      fun ℓ ↦ by fin_cases ℓ <;> simp [N, lP, κP, zP, z, t48SV, t48linV, lowerVecVal]
    have hlin : ∀ ℓ, t48linV ![a, -a, 0, c] (lowerVecVal z 0 ℓ) ≠ 0 := by
      intro ℓ; rw [← hD_ev ℓ]
      fin_cases ℓ
      · exact hd0
      · exact hd1
      · exact hd2
      · exact hd3
    set τ : Fin 4 → K := fun ℓ ↦
      t48SV ![a, -a, 0, c] ![0, p₁, 0] κ (lowerVecVal z 0 ℓ) /
        t48linV ![a, -a, 0, c] (lowerVecVal z 0 ℓ)
    have hτ : ∀ ℓ, t48SV ![a, -a, 0, c] ![0, p₁, 0] κ (lowerVecVal z 0 ℓ) =
        τ ℓ * t48linV ![a, -a, 0, c] (lowerVecVal z 0 ℓ) := fun ℓ ↦
      (div_mul_cancel₀ _ (hlin ℓ)).symm
    have hrel := pairRel0_u3_K hP z τ hlin hτ j
    have hu0 : u0MV ![b, -b, 0, m] p₁ p₂ J Kd (t48upv z τ 0) = 0 := by
      simp [u0MV, s18aV, s18u3V, s18bilV, t48linV, t48upv, t48wv, z, zP]
    rw [hu0, zero_mul, zero_sub, neg_eq_zero] at hrel
    have ha0_eq : s18aV ![b, -b, 0, m] p₁ J (t48upv z τ 0) =
        m * eval v F1 * eval v F2 /
          (t48linV ![a, -a, 0, c] (lowerVecVal z 0 0) *
           t48linV ![a, -a, 0, c] (lowerVecVal z 0 1) *
           t48linV ![a, -a, 0, c] (lowerVecVal z 0 2)) := by
      have h0 := hlin 0; have h1 := hlin 1; have h2 := hlin 2
      simp only [F1, F2, map_sub, map_mul, eval_C, eval_X, hN_ev, hD_ev,
        s18aV, s18bilV, t48upv, t48wv, upLow, τ,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      simp only [z, zP, eval_X, map_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      generalize t48linV ![a, -a, 0, c] (lowerVecVal z 0 0) = d0 at h0 ⊢
      generalize t48linV ![a, -a, 0, c] (lowerVecVal z 0 1) = d1 at h1 ⊢
      generalize t48linV ![a, -a, 0, c] (lowerVecVal z 0 2) = d2 at h2 ⊢
      generalize t48SV ![a, -a, 0, c] ![0, p₁, 0] κ (lowerVecVal z 0 0) = n0
      generalize t48SV ![a, -a, 0, c] ![0, p₁, 0] κ (lowerVecVal z 0 1) = n1
      generalize t48SV ![a, -a, 0, c] ![0, p₁, 0] κ (lowerVecVal z 0 2) = n2
      simp only [t48linV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [h0, h1, h2]
      ring
    have ha0_ne : s18aV ![b, -b, 0, m] p₁ J (t48upv z τ 0) ≠ 0 := by
      rw [ha0_eq]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero hm hf1) hf2)
        (mul_ne_zero (mul_ne_zero (hlin 0) (hlin 1)) (hlin 2))
    have huj : u0MV ![b, -b, 0, m] p₁ p₂ J Kd (t48upv z τ j) = 0 :=
      (mul_eq_zero.mp hrel).resolve_right ha0_ne
    rw [u0MFace34_eval, u0MFace34_eq z j hlin]
    simp only [τ] at huj
    rw [huj, mul_zero]
  have hz := congrArg (eval ![z1, z2, z3, z4, z8, z9, z10]) hP0
  rw [map_zero, u0MFace34_eval] at hz
  have hzeq : (fun k ↦ eval ![z1, z2, z3, z4, z8, z9, z10] (zP k)) =
      ![0, z1, z2, z3, z4, 0, 0, 0, z8, z9, z10] := by
    funext k; fin_cases k <;> simp [zP]
  rwa [hzeq] at hz

private theorem u0MFace34_flat1 [CharZero K] {a b c m p₁ p₂ : K}
    (ha : a ≠ 0) (hm : m ≠ 0) (hp1 : p₁ ≠ 0)
    {κ J Kd : Fin 2 → Fin 2 → K}
    (h01 : κ 0 1 = -κ 0 0) (h11 : κ 1 1 = -κ 1 0) (hne : κ 0 0 ≠ 0 ∨ κ 1 0 ≠ 0)
    (hP : PairCons (bRule ![a, -a, 0, c] ![0, p₁, 0] κ)
      ((X 7 - C p₂ * X 3) * aForm ![b, -b, 0, m] p₁ J + u3Form p₁ p₂ ![b, -b, 0, m] J Kd))
    (z1 z2 z3 z4 z6 z7 z10 : K) :
    u0MFace34 a b c m p₁ p₂ κ J Kd ![0, z1, z2, z3, z4, 0, z6, z7, 0, 0, z10] 0 = 0 := by
  set zP : Fin 11 → MvPolynomial (Fin 7) K := ![0, X 0, X 1, X 2, X 3, 0, X 4, X 5, 0, 0, X 6]
  set lP : Fin 4 → MvPolynomial (Fin 7) K := ![C a, -C a, 0, C c]
  set κP : Fin 2 → Fin 2 → MvPolynomial (Fin 7) K := fun r s ↦ C (κ r s)
  set D : Fin 4 → MvPolynomial (Fin 7) K := fun ℓ ↦ t48linV lP (lowerVecVal zP 0 ℓ)
  set N : Fin 4 → MvPolynomial (Fin 7) K := fun ℓ ↦ t48SV lP ![0, C p₁, 0] κP (lowerVecVal zP 0 ℓ)
  set F1 : MvPolynomial (Fin 7) K := N 0 - C p₁ * X 1 * D 0
  set F2 : MvPolynomial (Fin 7) K := N 1 * D 3 - N 3 * D 1
  set G : MvPolynomial (Fin 7) K := D 0 * D 1 * D 2 * D 3 * F1 * F2
  set P : MvPolynomial (Fin 7) K :=
    u0MFace34 (C a) (C b) (C c) (C m) (C p₁) (C p₂) κP (fun r s ↦ C (J r s))
      (fun r s ↦ C (Kd r s)) zP 0
  have hG : G ≠ 0 := by
    have hD0 : D 0 ≠ 0 := fun h0 ↦ ha (by
      have h := congrArg (eval ![1, 0, 0, 0, 0, 0, 0]) h0
      simp [D, lP, zP, t48linV, lowerVecVal] at h; exact h)
    have hD1 : D 1 ≠ 0 := fun h0 ↦ ha (by
      have h := congrArg (eval ![1, 0, 0, 0, 0, 0, 0]) h0
      simp [D, lP, zP, t48linV, lowerVecVal] at h; exact h)
    have hD2 : D 2 ≠ 0 := fun h0 ↦ ha (by
      have h := congrArg (eval ![1, 0, 0, 0, 0, 0, 0]) h0
      simp [D, lP, zP, t48linV, lowerVecVal] at h; exact h)
    have hD3 : D 3 ≠ 0 := fun h0 ↦ ha (by
      have h := congrArg (eval ![0, 1, 0, 0, 0, 0, 0]) h0
      simp [D, lP, zP, t48linV, lowerVecVal] at h; exact h)
    have hF1 : F1 ≠ 0 := fun h0 ↦ mul_ne_zero ha hp1 (by
      have h := congrArg (eval ![0, 1, 2, 0, 0, 0, 0]) h0
      simp [F1, D, N, lP, κP, zP, t48SV, t48linV, lowerVecVal] at h
      linear_combination -h)
    have hF2 : F2 ≠ 0 := by
      intro h0
      rcases hne with h00 | h10
      · have h := congrArg (eval ![1, 0, 2, 0, 0, 1, 0]) h0
        simp [F2, D, N, lP, κP, zP, t48SV, t48linV, lowerVecVal, h01, h11] at h
        rcases h with h | h
        · exact h00 h
        · exact ha h
      · have h := congrArg (eval ![0, 1, 2, 0, 0, 1, 0]) h0
        simp [F2, D, N, lP, κP, zP, t48SV, t48linV, lowerVecVal, h01, h11] at h
        rcases h with h | h
        · exact h10 h
        · exact ha (by linear_combination -h)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hD0 hD1) hD2) hD3) hF1) hF2
  have hP0 : P = 0 := by
    refine poly_zero_open hG fun v hv ↦ ?_
    simp only [G, map_mul, ne_eq, mul_eq_zero, not_or] at hv
    obtain ⟨⟨⟨⟨⟨hd0, hd1⟩, hd2⟩, hd3⟩, hf1⟩, hf2⟩ := hv
    set z : Fin 11 → K := fun k ↦ eval v (zP k)
    have hD_ev : ∀ ℓ, eval v (D ℓ) = t48linV ![a, -a, 0, c] (lowerVecVal z 0 ℓ) := fun ℓ ↦ by
      fin_cases ℓ <;> simp [D, lP, zP, z, t48linV, lowerVecVal]
    have hN_ev : ∀ ℓ, eval v (N ℓ) = t48SV ![a, -a, 0, c] ![0, p₁, 0] κ (lowerVecVal z 0 ℓ) :=
      fun ℓ ↦ by fin_cases ℓ <;> simp [N, lP, κP, zP, z, t48SV, t48linV, lowerVecVal]
    have hlin : ∀ ℓ, t48linV ![a, -a, 0, c] (lowerVecVal z 0 ℓ) ≠ 0 := by
      intro ℓ; rw [← hD_ev ℓ]
      fin_cases ℓ
      · exact hd0
      · exact hd1
      · exact hd2
      · exact hd3
    set τ : Fin 4 → K := fun ℓ ↦
      t48SV ![a, -a, 0, c] ![0, p₁, 0] κ (lowerVecVal z 0 ℓ) /
        t48linV ![a, -a, 0, c] (lowerVecVal z 0 ℓ)
    have hτ : ∀ ℓ, t48SV ![a, -a, 0, c] ![0, p₁, 0] κ (lowerVecVal z 0 ℓ) =
        τ ℓ * t48linV ![a, -a, 0, c] (lowerVecVal z 0 ℓ) := fun ℓ ↦
      (div_mul_cancel₀ _ (hlin ℓ)).symm
    have hrel := pairRel0_u3_K hP z τ hlin hτ 1
    have hu1 : u0MV ![b, -b, 0, m] p₁ p₂ J Kd (t48upv z τ 1) = 0 := by
      simp [u0MV, s18aV, s18u3V, s18bilV, t48linV, t48upv, t48wv, z, zP]
    rw [hu1, zero_mul, sub_zero] at hrel
    have ha1_eq : s18aV ![b, -b, 0, m] p₁ J (t48upv z τ 1) =
        m * eval v F1 * eval v F2 /
          (t48linV ![a, -a, 0, c] (lowerVecVal z 0 0) *
           t48linV ![a, -a, 0, c] (lowerVecVal z 0 1) *
           t48linV ![a, -a, 0, c] (lowerVecVal z 0 3)) := by
      have h0 := hlin 0; have h1 := hlin 1; have h3 := hlin 3
      simp only [F1, F2, map_sub, map_mul, eval_C, eval_X, hN_ev, hD_ev,
        s18aV, s18bilV, t48upv, t48wv, upLow, τ,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      simp only [z, zP, eval_X, map_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      generalize t48linV ![a, -a, 0, c] (lowerVecVal z 0 0) = d0 at h0 ⊢
      generalize t48linV ![a, -a, 0, c] (lowerVecVal z 0 1) = d1 at h1 ⊢
      generalize t48linV ![a, -a, 0, c] (lowerVecVal z 0 3) = d3 at h3 ⊢
      generalize t48SV ![a, -a, 0, c] ![0, p₁, 0] κ (lowerVecVal z 0 0) = n0
      generalize t48SV ![a, -a, 0, c] ![0, p₁, 0] κ (lowerVecVal z 0 1) = n1
      generalize t48SV ![a, -a, 0, c] ![0, p₁, 0] κ (lowerVecVal z 0 3) = n3
      simp only [t48linV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [h0, h1, h3]
      ring
    have ha1_ne : s18aV ![b, -b, 0, m] p₁ J (t48upv z τ 1) ≠ 0 := by
      rw [ha1_eq]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero hm hf1) hf2)
        (mul_ne_zero (mul_ne_zero (hlin 0) (hlin 1)) (hlin 3))
    have hu0 : u0MV ![b, -b, 0, m] p₁ p₂ J Kd (t48upv z τ 0) = 0 :=
      (mul_eq_zero.mp hrel).resolve_right ha1_ne
    rw [u0MFace34_eval, u0MFace34_eq z 0 hlin]
    simp only [τ] at hu0
    rw [hu0, mul_zero]
  have hz := congrArg (eval ![z1, z2, z3, z4, z6, z7, z10]) hP0
  rw [map_zero, u0MFace34_eval] at hz
  have hzeq : (fun k ↦ eval ![z1, z2, z3, z4, z6, z7, z10] (zP k)) =
      ![0, z1, z2, z3, z4, 0, z6, z7, 0, 0, z10] := by
    funext k; fin_cases k <;> simp [zP]
  rwa [hzeq] at hz

set_option maxHeartbeats 3200000 in
private theorem secondPairMob34_case1 [CharZero K] {a b c m p₁ p₂ : K}
    (hl0 : a ≠ 0) (hm0 : b ≠ 0) (hm3 : m ≠ 0) (hp1 : p₁ ≠ 0) (hp2 : p₂ ≠ 0)
    {κ J Kd : Fin 2 → Fin 2 → K} (hsum : κ 0 0 + κ 0 1 ≠ 0 ∨ κ 1 0 + κ 1 1 ≠ 0)
    (hP : PairCons (bRule ![a, -a, 0, c] ![0, p₁, 0] κ)
      ((X 7 - C p₂ * X 3) * aForm ![b, -b, 0, m] p₁ J + u3Form p₁ p₂ ![b, -b, 0, m] J Kd)) :
    False := by
  have hF := u0MFace34_flat0 hl0 hm3 hp1 hsum hP
  have eK10 : -1440 * a ^ 4 * p₁ ^ 2 * Kd 1 0 = 0 := by
    have h := diff6_0 (fun s ↦ u0MFace34 a b c m p₁ p₂ κ J Kd
      ![0, 0, s, 2 * s, 0, 0, 0, 0, 1, 0, 0] 1) (fun s ↦ hF 1 0 s (2 * s) 0 1 0 0)
    simp only [u0MFace34, u0MClr34, aFClr34, t48SV, t48linV, t48wv, upLow, lowerVecVal,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h
  have hK10 : Kd 1 0 = 0 := (mul_eq_zero.mp eK10).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hl0)) (pow_ne_zero 2 hp1))
  have eK00 : 1440 * a ^ 4 * p₁ ^ 2 * Kd 0 0 = 0 := by
    have h := diff6_0 (fun s ↦ u0MFace34 a b c m p₁ p₂ κ J Kd
      ![0, 0, s, 2 * s, 0, 0, 0, 0, 0, 1, 0] 1) (fun s ↦ hF 1 0 s (2 * s) 0 0 1 0)
    simp only [u0MFace34, u0MClr34, aFClr34, t48SV, t48linV, t48wv, upLow, lowerVecVal, hK10,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h
  have hK00 : Kd 0 0 = 0 := (mul_eq_zero.mp eK00).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hl0)) (pow_ne_zero 2 hp1))
  have eJ00 : -960 * a ^ 4 * p₁ * p₂ * (-J 0 0 + b) = 0 := by
    have h := diff5_0 (fun s ↦ u0MFace34 a b c m p₁ p₂ κ J Kd
      ![0, 0, s, 2 * s, 0, 0, 0, 0, 1, 0, 2] 2) (fun s ↦ hF 2 0 s (2 * s) 0 1 0 2)
    simp only [u0MFace34, u0MClr34, aFClr34, t48SV, t48linV, t48wv, upLow, lowerVecVal,
      hK00, hK10, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h
  have hJ00 : J 0 0 = b := by
    have := (mul_eq_zero.mp eJ00).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hl0)) hp1) hp2)
    linear_combination -this
  have dA : 120 * a ^ 3 * p₁ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hl0)) hp1
  have h_v1 : (Kd 0 1 + Kd 1 1 + m * p₂) * (κ 0 1 + κ 1 0 + 3 * κ 1 1) = 0 := by
    have h := diff5_0 (fun s ↦ u0MFace34 a b c m p₁ p₂ κ J Kd
      ![0, 0, s, 2 * s, 0, 0, 0, 0, 0, 1, 0] 1) (fun s ↦ hF 1 0 s (2 * s) 0 0 1 0)
    simp only [u0MFace34, u0MClr34, aFClr34, t48SV, t48linV, t48wv, upLow, lowerVecVal,
      hK00, hK10, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    exact (mul_eq_zero.mp (show (120 * a ^ 3 * p₁) *
      ((Kd 0 1 + Kd 1 1 + m * p₂) * (κ 0 1 + κ 1 0 + 3 * κ 1 1)) = 0 by
      linear_combination h)).resolve_left dA
  have h_v2 : (Kd 0 1 + Kd 1 1 + m * p₂) * (κ 0 0 + κ 0 1 - κ 1 1) = 0 := by
    have h := diff5_0 (fun s ↦ u0MFace34 a b c m p₁ p₂ κ J Kd
      ![0, s, 0, 2 * s, 0, 0, 0, 0, 0, 1, 0] 1) (fun s ↦ hF 1 s 0 (2 * s) 0 0 1 0)
    simp only [u0MFace34, u0MClr34, aFClr34, t48SV, t48linV, t48wv, upLow, lowerVecVal,
      hK00, hK10, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    exact (mul_eq_zero.mp (show (-960 * a ^ 3 * p₁) *
      ((Kd 0 1 + Kd 1 1 + m * p₂) * (κ 0 0 + κ 0 1 - κ 1 1)) = 0 by
      linear_combination h)).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hl0)) hp1)
  have h_v3 : (Kd 0 1 + Kd 1 1 + m * p₂) * (2 * κ 0 0 + κ 0 1 + κ 1 0 - κ 1 1) = 0 := by
    have h := diff5_0 (fun s ↦ u0MFace34 a b c m p₁ p₂ κ J Kd
      ![0, 0, s, 0, 2 * s, 0, 0, 0, 0, 1, 0] 1) (fun s ↦ hF 1 0 s 0 (2 * s) 0 1 0)
    simp only [u0MFace34, u0MClr34, aFClr34, t48SV, t48linV, t48wv, upLow, lowerVecVal,
      hK00, hK10, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    exact (mul_eq_zero.mp (show (120 * a ^ 3 * p₁) *
      ((Kd 0 1 + Kd 1 1 + m * p₂) * (2 * κ 0 0 + κ 0 1 + κ 1 0 - κ 1 1)) = 0 by
      linear_combination h)).resolve_left dA
  have hK11_k10 : Kd 1 1 * κ 1 0 = 0 := by
    have h := diff5_0 (fun s ↦ u0MFace34 a b c m p₁ p₂ κ J Kd
      ![0, s, 0, 2 * s, 0, 0, 0, 0, 1, 0, 0] 1) (fun s ↦ hF 1 s 0 (2 * s) 0 1 0 0)
    simp only [u0MFace34, u0MClr34, aFClr34, t48SV, t48linV, t48wv, upLow, lowerVecVal,
      hK00, hK10, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    exact (mul_eq_zero.mp (show (-960 * a ^ 3 * p₁) * (Kd 1 1 * κ 1 0) = 0 by
      linear_combination h)).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hl0)) hp1)
  have hK11_k00 : Kd 1 1 * (κ 0 0 + 2 * κ 1 0) = 0 := by
    have h := diff5_0 (fun s ↦ u0MFace34 a b c m p₁ p₂ κ J Kd
      ![0, 0, s, 2 * s, 0, 0, 0, 0, 1, 0, 0] 1) (fun s ↦ hF 1 0 s (2 * s) 0 1 0 0)
    simp only [u0MFace34, u0MClr34, aFClr34, t48SV, t48linV, t48wv, upLow, lowerVecVal,
      hK00, hK10, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    exact (mul_eq_zero.mp (show (-120 * a ^ 3 * p₁) * (Kd 1 1 * (κ 0 0 + 2 * κ 1 0)) = 0 by
      linear_combination h)).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hl0)) hp1)
  have hKdS : Kd 0 1 + Kd 1 1 + m * p₂ = 0 := by
    by_contra hneS
    have e1 := (mul_eq_zero.mp h_v1).resolve_left hneS
    have e2 := (mul_eq_zero.mp h_v2).resolve_left hneS
    have e3 := (mul_eq_zero.mp h_v3).resolve_left hneS
    have ek10 : κ 1 0 = -2 * κ 1 1 := by
      have : (2 : K) * (κ 1 0 + 2 * κ 1 1) = 0 := by linear_combination e1 + e3 - 2 * e2
      linear_combination (mul_eq_zero.mp this).resolve_left two_ne_zero
    have ek00 : κ 0 0 = 2 * κ 1 1 := by linear_combination (e3 - e2) - ek10
    have ek01 : κ 0 1 = -κ 1 1 := by linear_combination e2 - ek00
    have hk11 : κ 1 1 ≠ 0 := by
      intro h0; rcases hsum with hs | hs
      · exact hs (by rw [ek00, ek01, h0]; ring)
      · exact hs (by rw [ek10, h0]; ring)
    have hK11 : Kd 1 1 = 0 := by
      rw [ek10] at hK11_k10
      exact (mul_eq_zero.mp (show (-2 * κ 1 1) * Kd 1 1 = 0 by
        linear_combination hK11_k10)).resolve_left (mul_ne_zero (by norm_num) hk11)
    have e_t : 120 * a ^ 3 * p₁ * κ 1 1 * (Kd 0 1 + m * p₂) = 0 := by
      have h := diff5_0 (fun s ↦ u0MFace34 a b c m p₁ p₂ κ J Kd
        ![0, 0, s, 2 * s, 0, 0, 0, 0, 0, 1, 1] 1) (fun s ↦ hF 1 0 s (2 * s) 0 0 1 1)
      simp only [u0MFace34, u0MClr34, aFClr34, t48SV, t48linV, t48wv, upLow, lowerVecVal,
        hK00, hK10, hK11, ek00, ek01, ek10,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      linear_combination h
    have h01m := (mul_eq_zero.mp e_t).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hl0)) hp1) hk11)
    exact hneS (by rw [hK11]; linear_combination h01m)
  have hK01 : Kd 0 1 = -Kd 1 1 - m * p₂ := by linear_combination hKdS
  by_cases hK11 : Kd 1 1 = 0
  · have h := diff5_0 (fun s ↦ u0MFace34 a b c m p₁ p₂ κ J Kd
      ![0, 0, s, 2 * s, 0, 0, 0, 0, 1, 2, 0] 1) (fun s ↦ hF 1 0 s (2 * s) 0 1 2 0)
    simp only [u0MFace34, u0MClr34, aFClr34, t48SV, t48linV, t48wv, upLow, lowerVecVal,
      hK00, hK10, hK01, hK11, hJ00,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    have : 240 * a ^ 4 * b * p₁ * p₂ = 0 := by linear_combination h
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hl0))
      hm0) hp1) hp2 this
  · have hk10 : κ 1 0 = 0 := (mul_eq_zero.mp hK11_k10).resolve_left hK11
    have hk00 : κ 0 0 = 0 := by
      have := (mul_eq_zero.mp hK11_k00).resolve_left hK11
      linear_combination this - 2 * hk10
    have eA : -Kd 1 1 * (κ 0 1 + 3 * κ 1 1) + a * b * p₂ = 0 := by
      have h := diff5_0 (fun s ↦ u0MFace34 a b c m p₁ p₂ κ J Kd
        ![0, 0, s, 2 * s, 0, 0, 0, 0, 1, 2, 0] 1) (fun s ↦ hF 1 0 s (2 * s) 0 1 2 0)
      simp only [u0MFace34, u0MClr34, aFClr34, t48SV, t48linV, t48wv, upLow, lowerVecVal,
        hK00, hK10, hK01, hJ00, hk00, hk10,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      exact (mul_eq_zero.mp (show (240 * a ^ 3 * p₁) *
        (-Kd 1 1 * (κ 0 1 + 3 * κ 1 1) + a * b * p₂) = 0 by
        linear_combination h)).resolve_left
        (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hl0)) hp1)
    have eB : Kd 1 1 * (κ 0 1 - κ 1 1) + a * b * p₂ = 0 := by
      have h := diff5_0 (fun s ↦ u0MFace34 a b c m p₁ p₂ κ J Kd
        ![0, s, 0, 2 * s, 0, 0, 0, 0, 1, 2, 0] 1) (fun s ↦ hF 1 s 0 (2 * s) 0 1 2 0)
      simp only [u0MFace34, u0MClr34, aFClr34, t48SV, t48linV, t48wv, upLow, lowerVecVal,
        hK00, hK10, hK01, hJ00, hk00, hk10,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      exact (mul_eq_zero.mp (show (1920 * a ^ 3 * p₁) *
        (Kd 1 1 * (κ 0 1 - κ 1 1) + a * b * p₂) = 0 by
        linear_combination h)).resolve_left
        (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hl0)) hp1)
    have hk01 : κ 0 1 = -κ 1 1 := by
      have : (2 * Kd 1 1) * (κ 0 1 + κ 1 1) = 0 := by linear_combination eB - eA
      linear_combination (mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero hK11)
    have eC : 48 * a ^ 2 * Kd 1 1 * κ 1 1 ^ 2 = 0 := by
      have h := diff4_0 (fun s ↦ u0MFace34 a b c m p₁ p₂ κ J Kd
        ![0, 0, s, 2 * s, 0, 0, 0, 0, 0, 1, 0] 3) (fun s ↦ hF 3 0 s (2 * s) 0 0 1 0)
      simp only [u0MFace34, u0MClr34, aFClr34, t48SV, t48linV, t48wv, upLow, lowerVecVal,
        hK00, hK10, hK01, hk00, hk10, hk01,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      linear_combination h
    have hk11 : κ 1 1 = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp eC).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hl0)) hK11))
    have : a * b * p₂ = 0 := by rw [hk01, hk11] at eB; linear_combination eB
    exact mul_ne_zero (mul_ne_zero hl0 hm0) hp2 this

set_option maxHeartbeats 3200000 in
/-- **O2F-86d, pattern `{3,4}`**: pure-Lean proof via flat face 0 and flat face 1. -/
theorem secondPairMob34 [CharZero K] : SecondPairMob34 (K := K) := by
  intro p₁ p₂ l μ κ J Kd hp1 hp2 h1p h2p hl0 hl01 hl2 hP
  have hl1 : l 1 = -l 0 := by linear_combination hl01
  have hl3 : l 3 ≠ 0 := h2p.2.2.2.1.resolve_left (not_not.mpr hl2)
  have hm0 : μ 0 ≠ 0 := fun h ↦ hl0 (h1p.1.mpr h)
  have hm01 : μ 0 + μ 1 = 0 := h1p.2.2.mp hl01
  have hm1 : μ 1 = -μ 0 := by linear_combination hm01
  have hm2 : μ 2 = 0 := h2p.1.mp hl2
  have hm3 : μ 3 ≠ 0 := h2p.2.2.2.2.resolve_left (not_not.mpr hm2)
  set a := l 0; set c := l 3; set b := μ 0; set m := μ 3
  have hl_eq : l = ![a, -a, 0, c] := by funext i; fin_cases i <;> simp [a, c, hl1, hl2]
  have hμ_eq : μ = ![b, -b, 0, m] := by funext i; fin_cases i <;> simp [b, m, hm1, hm2]
  rw [hl_eq, hμ_eq] at hP
  by_cases hκ0 : κ 0 0 = 0 ∧ κ 0 1 = 0 ∧ κ 1 0 = 0 ∧ κ 1 1 = 0
  · exact s18typeLm_zero hl01 hκ0
  exfalso
  by_cases hsum : κ 0 0 + κ 0 1 ≠ 0 ∨ κ 1 0 + κ 1 1 ≠ 0
  · exact secondPairMob34_case1 hl0 hm0 hm3 hp1 hp2 hsum hP
  · -- Case 2: `κ 0 1 = -κ 0 0 ∧ κ 1 1 = -κ 1 0`. Use Face 1 flat (`u0MFace34 ... 0 = 0` alone!).
    push Not at hsum
    have h01 : κ 0 1 = -κ 0 0 := by linear_combination hsum.1
    have h11 : κ 1 1 = -κ 1 0 := by linear_combination hsum.2
    have hne : κ 0 0 ≠ 0 ∨ κ 1 0 ≠ 0 := by
      by_contra h; push Not at h
      exact hκ0 ⟨h.1, by rw [h01, h.1, neg_zero], h.2, by rw [h11, h.2, neg_zero]⟩
    have hF0 := u0MFace34_flat1 hl0 hm3 hp1 h01 h11 hne hP
    by_cases hk10 : κ 1 0 = 0
    · have eK10 : -1440 * a ^ 4 * p₁ ^ 2 * Kd 1 0 = 0 := by
        have h := diff6_0 (fun s ↦ u0MFace34 a b c m p₁ p₂ κ J Kd
          ![0, s, 0, 2 * s, 0, 0, 1, 0, 0, 0, 0] 0) (fun s ↦ hF0 s 0 (2 * s) 0 1 0 0)
        simp only [u0MFace34, u0MClr34, aFClr34, t48SV, t48linV, t48wv, upLow, lowerVecVal,
          h01, h11, hk10, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linear_combination h
      have hK10 : Kd 1 0 = 0 := (mul_eq_zero.mp eK10).resolve_left
        (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hl0)) (pow_ne_zero 2 hp1))
      have eK00 : 1440 * a ^ 4 * p₁ ^ 2 * Kd 0 0 = 0 := by
        have h := diff6_0 (fun s ↦ u0MFace34 a b c m p₁ p₂ κ J Kd
          ![0, s, 0, 2 * s, 0, 0, 0, 1, 0, 0, 0] 0) (fun s ↦ hF0 s 0 (2 * s) 0 0 1 0)
        simp only [u0MFace34, u0MClr34, aFClr34, t48SV, t48linV, t48wv, upLow, lowerVecVal,
          h01, h11, hk10, hK10, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linear_combination h
      have hK00 : Kd 0 0 = 0 := (mul_eq_zero.mp eK00).resolve_left
        (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hl0)) (pow_ne_zero 2 hp1))
      have eJ00 : 1920 * a ^ 4 * p₁ * p₂ * J 0 0 = 0 := by
        have h := diff5_0 (fun s ↦ u0MFace34 a b c m p₁ p₂ κ J Kd
          ![0, 0, s, 2 * s, 0, 0, 2, 1, 0, 0, 0] 0) (fun s ↦ hF0 0 s (2 * s) 0 2 1 0)
        simp only [u0MFace34, u0MClr34, aFClr34, t48SV, t48linV, t48wv, upLow, lowerVecVal,
          h01, h11, hk10, hK00, hK10, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at h
        linear_combination h
      have hJ00 : J 0 0 = 0 := (mul_eq_zero.mp eJ00).resolve_left
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hl0)) hp1) hp2)
      have eEnd : -240 * a ^ 4 * b * p₁ * p₂ = 0 := by
        have h := diff5_0 (fun s ↦ u0MFace34 a b c m p₁ p₂ κ J Kd
          ![0, s, 0, 2 * s, 0, 0, 2, 1, 0, 0, 0] 0) (fun s ↦ hF0 s 0 (2 * s) 0 2 1 0)
        simp only [u0MFace34, u0MClr34, aFClr34, t48SV, t48linV, t48wv, upLow, lowerVecVal,
          h01, h11, hk10, hK00, hK10, hJ00, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at h
        linear_combination h
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hl0))
        hm0) hp1) hp2 eEnd
    · have eK11 : -960 * a ^ 3 * κ 1 0 * p₁ * Kd 1 1 = 0 := by
        have h := diff5_0 (fun s ↦ u0MFace34 a b c m p₁ p₂ κ J Kd
          ![0, 0, s, 2 * s, 0, 0, 1, 0, 0, 0, 0] 0) (fun s ↦ hF0 0 s (2 * s) 0 1 0 0)
        simp only [u0MFace34, u0MClr34, aFClr34, t48SV, t48linV, t48wv, upLow, lowerVecVal,
          h01, h11, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linear_combination h
      have hK11 : Kd 1 1 = 0 := (mul_eq_zero.mp eK11).resolve_left
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hl0)) hk10) hp1)
      have eK010 : 960 * a ^ 3 * κ 1 0 * p₁ * (Kd 0 0 + Kd 1 0) = 0 := by
        have h := diff5_0 (fun s ↦ u0MFace34 a b c m p₁ p₂ κ J Kd
          ![0, 0, s, 2 * s, 0, 0, 0, 1, 0, 0, 0] 0) (fun s ↦ hF0 0 s (2 * s) 0 0 1 0)
        simp only [u0MFace34, u0MClr34, aFClr34, t48SV, t48linV, t48wv, upLow, lowerVecVal,
          h01, h11, hK11, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linear_combination h
      have hK10_eq : Kd 1 0 = -Kd 0 0 := by
        have := (mul_eq_zero.mp eK010).resolve_left
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hl0)) hk10) hp1)
        linear_combination this
      have eK00 : 1440 * a ^ 4 * p₁ ^ 2 * Kd 0 0 = 0 := by
        have h := diff6_0 (fun s ↦ u0MFace34 a b c m p₁ p₂ κ J Kd
          ![0, s, 0, 2 * s, 0, 0, 1, 2, 0, 0, 0] 0) (fun s ↦ hF0 s 0 (2 * s) 0 1 2 0)
        simp only [u0MFace34, u0MClr34, aFClr34, t48SV, t48linV, t48wv, upLow, lowerVecVal,
          h01, h11, hK11, hK10_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linear_combination h
      have hK00 : Kd 0 0 = 0 := (mul_eq_zero.mp eK00).resolve_left
        (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hl0)) (pow_ne_zero 2 hp1))
      have hK10 : Kd 1 0 = 0 := by rw [hK10_eq, hK00, neg_zero]
      have eK01 : 96 * a ^ 2 * c * κ 1 0 * p₁ * (Kd 0 1 + m * p₂) = 0 := by
        have h := diff4_0 (fun s ↦ u0MFace34 a b c m p₁ p₂ κ J Kd
          ![0, 0, s, 2 * s, 0, 0, 0, 1, 0, 0, 0] 0) (fun s ↦ hF0 0 s (2 * s) 0 0 1 0)
        simp only [u0MFace34, u0MClr34, aFClr34, t48SV, t48linV, t48wv, upLow, lowerVecVal,
          h01, h11, hK00, hK10, hK11, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at h
        linear_combination h
      have hK01 : Kd 0 1 = -m * p₂ := by
        have := (mul_eq_zero.mp eK01).resolve_left
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hl0))
            hl3) hk10) hp1)
        linear_combination this
      have eJ00 : 1920 * a ^ 4 * p₁ * p₂ * J 0 0 = 0 := by
        have h := diff5_0 (fun s ↦ u0MFace34 a b c m p₁ p₂ κ J Kd
          ![0, 0, s, 2 * s, 0, 0, 1, 2, 0, 0, 0] 0) (fun s ↦ hF0 0 s (2 * s) 0 1 2 0)
        simp only [u0MFace34, u0MClr34, aFClr34, t48SV, t48linV, t48wv, upLow, lowerVecVal,
          h01, h11, hK00, hK10, hK11, hK01, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at h
        linear_combination h
      have hJ00 : J 0 0 = 0 := (mul_eq_zero.mp eJ00).resolve_left
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hl0)) hp1) hp2)
      have eEnd : -240 * a ^ 4 * b * p₁ * p₂ = 0 := by
        have h := diff5_0 (fun s ↦ u0MFace34 a b c m p₁ p₂ κ J Kd
          ![0, s, 0, 2 * s, 0, 0, 2, 1, 0, 0, 0] 0) (fun s ↦ hF0 s 0 (2 * s) 0 2 1 0)
        simp only [u0MFace34, u0MClr34, aFClr34, t48SV, t48linV, t48wv, upLow, lowerVecVal,
          h01, h11, hK00, hK10, hK11, hK01, hJ00, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at h
        linear_combination h
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hl0))
        hm0) hp1) hp2 eEnd

end Pat34

/-! ## Part 2: Pattern `{1,6}` (`SecondPairMob16`) via `rev3` to `SecondPairMob34` -/

section Pat16

private theorem rename_rev3_upMob (p₁ p₂ : K) (μ : Fin 4 → K) (J Kd : Fin 2 → Fin 2 → K) :
    rename (rev3 : Fin 8 → Fin 8)
      ((X 7 - C p₂ * X 3) * aForm μ p₁ J + u3Form p₁ p₂ μ J Kd) =
    (X 7 - C p₂ * X 3) * aForm (revL μ) p₁ (revJ μ J) +
      u3Form p₁ p₂ (revL μ) (revJ μ J) (revK μ p₂ Kd) := by
  simp only [aForm, u3Form, lamF, bil, linD, rev3, revL, revJ, revK,
    map_add, map_sub, map_mul, map_neg, rename_C, rename_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Equiv.coe_fn_mk]
  ring

/-- Cleared `aForm` on face 0 for pattern `{1,6}` (`l = ![0, l₁, l₂, -l₂]`, `μ = ![0, m₁, m₂, -m₂]`). -/
private def aFc16 {R : Type*} [CommRing R] (l₁ l₂ m₁ m₂ p₁ : R)
    (κ J : Fin 2 → Fin 2 → R) (z : Fin 11 → R) : R :=
  let l : Fin 4 → R := ![0, l₁, l₂, -l₂]
  let na := t48SV l ![0, p₁, 0] κ (lowerVecVal z 0 0)
  let nb := t48SV l ![0, p₁, 0] κ (lowerVecVal z 0 1)
  let nc := t48SV l ![0, p₁, 0] κ (lowerVecVal z 0 2)
  let da := t48linV l (lowerVecVal z 0 0)
  let db := t48linV l (lowerVecVal z 0 1)
  let dc := t48linV l (lowerVecVal z 0 2)
  let D1 := z 5 - z 7
  let D2 := z 6 - z 7
  let E1c := (na * dc - nc * da) * db
  let E2c := (nb * dc - nc * db) * da
  (nc - p₁ * z 1 * dc) * (m₁ * D2 * da * db * dc + m₂ * (E1c - E2c))
    + ((J 0 0 * D1 + J 1 0 * D2) * E1c + (J 0 1 * D1 + J 1 1 * D2) * E2c) * dc

private theorem lowB_bRule_eq' (l : Fin 4 → K) (p : K) (κ : Fin 2 → Fin 2 → K)
    (w : Fin 11 → K) (ℓ : Fin 4) :
    lowB (evalP (bRule l ![0, p, 0] κ)) w ℓ = -t48SV l ![0, p, 0] κ (lowerVecVal w 0 ℓ) := by
  fin_cases ℓ <;> simp [lowB, evalP, bRule, t48SV, t48linV, lowerVecVal] <;> ring

/-- If `upperAV2 (tab P) (tab Q) 0 = 0` for pattern `{1,6}`, then `aFc16` vanishes everywhere. -/
private theorem aFc16_eq_zero_of_upperAV2 [CharZero K] {l₁ l₂ m₁ m₂ p₁ p₂ : K} (hl₂ : l₂ ≠ 0)
    {κ J Kd : Fin 2 → Fin 2 → K}
    (hA0 : upperAV2 (tab (bRule ![0, l₁, l₂, -l₂] ![0, p₁, 0] κ))
      (tab ((X 7 - C p₂ * X 3) * aForm ![0, m₁, m₂, -m₂] p₁ J +
        u3Form p₁ p₂ ![0, m₁, m₂, -m₂] J Kd)) 0 = 0)
    (z : Fin 11 → K) :
    aFc16 l₁ l₂ m₁ m₂ p₁ κ J z = 0 := by
  set P := bRule ![0, l₁, l₂, -l₂] ![0, p₁, 0] κ
  set Q := (X 7 - C p₂ * X 3) * aForm ![0, m₁, m₂, -m₂] p₁ J +
    u3Form p₁ p₂ ![0, m₁, m₂, -m₂] J Kd
  let xV : Fin 11 → MvPolynomial (Fin 11) K := X
  set lP : Fin 4 → MvPolynomial (Fin 11) K := ![0, C l₁, C l₂, -C l₂]
  set D0 : MvPolynomial (Fin 11) K := t48linV lP (lowerVecVal xV 0 0)
  set D1 : MvPolynomial (Fin 11) K := t48linV lP (lowerVecVal xV 0 1)
  set D2 : MvPolynomial (Fin 11) K := t48linV lP (lowerVecVal xV 0 2)
  set A : MvPolynomial (Fin 11) K :=
    aFc16 (C l₁) (C l₂) (C m₁) (C m₂) (C p₁) (fun r s ↦ C (κ r s)) (fun r s ↦ C (J r s)) xV
  have hD_ne : D0 * D1 * D2 ≠ 0 := by
    intro h0
    have ev := congrArg (eval ![0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0]) h0
    simp only [D0, D1, D2, lP, xV, t48linV, lowerVecVal, map_mul, map_add, map_sub, map_neg,
      map_zero, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at ev
    have : 2 * l₂ ^ 3 = 0 := by linear_combination ev
    exact mul_ne_zero two_ne_zero (pow_ne_zero 3 hl₂) this
  have hA_ev : ∀ w : Fin 11 → K, eval w A = aFc16 l₁ l₂ m₁ m₂ p₁ κ J w := fun w ↦ by
    have hl : ∀ ℓ j, eval w (lowerVecVal xV 0 ℓ j) = lowerVecVal w 0 ℓ j := fun ℓ j ↦ by
      fin_cases ℓ <;> fin_cases j <;> simp [lowerVecVal, xV]
    simp only [A, aFc16, t48SV, t48linV, xV, map_add, map_sub, map_mul, map_neg, map_zero,
      eval_X, eval_C, hl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hA_zero : A = 0 := by
    refine poly_zero_open hD_ne fun w hw ↦ ?_
    simp only [map_mul, ne_eq, mul_eq_zero, not_or] at hw
    obtain ⟨⟨hd0, hd1⟩, hd2⟩ := hw
    have hD_ev : ∀ k : Fin 3, t48linV ![0, l₁, l₂, -l₂] (lowerVecVal w 0 (upLow 0 k)) ≠ 0 := by
      intro k; fin_cases k
      · simpa [D0, lP, xV, t48linV, lowerVecVal, upLow] using hd0
      · simpa [D1, lP, xV, t48linV, lowerVecVal, upLow] using hd1
      · simpa [D2, lP, xV, t48linV, lowerVecVal, upLow] using hd2
    have hlow : ∀ k : Fin 3, lowA (evalP P) w (upLow 0 k) ≠ 0 := fun k ↦ by
      rw [t48lowA_bRule]; exact hD_ev k
    have hev0 := congrArg (eval w) hA0
    rw [map_zero] at hev0
    have eA := c47_eval_upperAV2 (evalP P) (evalP Q) w 0
    simp only [show (fun S ↦ evalP P (boolVec S)) = tab P from rfl,
      show (fun S ↦ evalP Q (boolVec S)) = tab Q from rfl] at eA
    rw [eA, upperAG2_eq (multiAffine_bRule _ _ _) (s18multiAffine_u3 _ _ _ _ _) w 0 hlow] at hev0
    have hdiff : evalP Q (upVec (evalP P) w 0 1) - evalP Q (upVec (evalP P) w 0 0) =
        s18aV ![0, m₁, m₂, -m₂] p₁ J (upVec (evalP P) w 0 0) := by
      have e1 := s18evalP_aForm ![0, m₁, m₂, -m₂] p₁ J (upVec (evalP P) w 0 1)
      have e0 := s18evalP_aForm ![0, m₁, m₂, -m₂] p₁ J (upVec (evalP P) w 0 0)
      have u1 := s18evalP_u3Form (μ := ![0, m₁, m₂, -m₂]) (p₁ := p₁) (p₂ := p₂) (J := J) (Kd := Kd)
        (v := upVec (evalP P) w 0 1)
      have u0 := s18evalP_u3Form (μ := ![0, m₁, m₂, -m₂]) (p₁ := p₁) (p₂ := p₂) (J := J) (Kd := Kd)
        (v := upVec (evalP P) w 0 0)
      simp only [Q, evalP, map_add, map_mul, map_sub, eval_X, eval_C] at e1 e0 u1 u0 ⊢
      rw [e1, e0, u1, u0]
      simp [s18aV, s18u3V, s18bilV, t48linV, upVec]
      ring
    rw [hdiff] at hev0
    have h0 := hD_ev 0; have h1 := hD_ev 1; have h2 := hD_ev 2
    simp only [upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    have hrel : eval w A =
        t48linV ![0, l₁, l₂, -l₂] (lowerVecVal w 0 2) *
          (dProd (evalP P) w 0 * s18aV ![0, m₁, m₂, -m₂] p₁ J (upVec (evalP P) w 0 0)) := by
      rw [hA_ev]
      simp only [aFc16, dProd, upVec, sTop, s18aV, s18bilV, upLow,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      simp only [P, t48lowA_bRule, lowB_bRule_eq', neg_neg]
      generalize t48linV ![0, l₁, l₂, -l₂] (lowerVecVal w 0 0) = d0 at h0 ⊢
      generalize t48linV ![0, l₁, l₂, -l₂] (lowerVecVal w 0 1) = d1 at h1 ⊢
      generalize t48linV ![0, l₁, l₂, -l₂] (lowerVecVal w 0 2) = d2 at h2 ⊢
      generalize t48SV ![0, l₁, l₂, -l₂] ![0, p₁, 0] κ (lowerVecVal w 0 0) = n0
      generalize t48SV ![0, l₁, l₂, -l₂] ![0, p₁, 0] κ (lowerVecVal w 0 1) = n1
      generalize t48SV ![0, l₁, l₂, -l₂] ![0, p₁, 0] κ (lowerVecVal w 0 2) = n2
      simp only [t48linV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [h0, h1, h2]
      ring
    rw [hrel, hev0, mul_zero]
  rw [← hA_ev, hA_zero, map_zero]

private theorem upperAV2_16_ne_zero [CharZero K] {l₁ l₂ m₁ m₂ p₁ p₂ : K}
    (hl1 : l₁ ≠ 0) (hl2 : l₂ ≠ 0) (hm1 : m₁ ≠ 0) (hm2 : m₂ ≠ 0) (hp1 : p₁ ≠ 0)
    {κ J Kd : Fin 2 → Fin 2 → K}
    (hnotL : ¬ (κ 0 0 = -(p₁ * l₂) ∧ κ 0 1 = -(p₁ * -l₂) ∧ κ 1 0 = 0 ∧ κ 1 1 = 0)) :
    upperAV2 (tab (bRule ![0, l₁, l₂, -l₂] ![0, p₁, 0] κ))
      (tab ((X 7 - C p₂ * X 3) * aForm ![0, m₁, m₂, -m₂] p₁ J +
        u3Form p₁ p₂ ![0, m₁, m₂, -m₂] J Kd)) 0 ≠ 0 := by
  intro hA0
  have hF := aFc16_eq_zero_of_upperAV2 hl2 hA0
  by_cases hsum : κ 0 0 + κ 0 1 ≠ 0 ∨ κ 1 0 + κ 1 1 ≠ 0
  · set S0 := κ 0 0 + κ 0 1
    set S1 := κ 1 0 + κ 1 1
    have e1 : 48 * l₁ ^ 2 * m₂ * (2 * S0 + S1) * (3 * S0 + S1) = 0 := by
      have h := diff4_0 (fun s ↦ aFc16 l₁ l₂ m₁ m₂ p₁ κ J ![0, 0, s, 2 * s, 3 * s, 0, 0, 0, 1, 0, 1])
        (fun s ↦ hF _)
      simp only [S0, S1, aFc16, t48SV, t48linV, lowerVecVal,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      linear_combination h
    have e2 : 72 * l₁ ^ 2 * m₂ * (S0 + 2 * S1) * (2 * S0 + S1) = 0 := by
      have h := diff4_0 (fun s ↦ aFc16 l₁ l₂ m₁ m₂ p₁ κ J ![0, s, 0, 2 * s, 3 * s, 0, 0, 0, 1, 0, 1])
        (fun s ↦ hF _)
      simp only [S0, S1, aFc16, t48SV, t48linV, lowerVecVal,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      linear_combination h
    have e3 : -96 * l₁ ^ 2 * m₂ * S1 * (S0 + S1) = 0 := by
      have h := diff4_0 (fun s ↦ aFc16 l₁ l₂ m₁ m₂ p₁ κ J ![0, 0, s, 0, 2 * s, 0, 0, 0, 1, 0, 1])
        (fun s ↦ hF _)
      simp only [S0, S1, aFc16, t48SV, t48linV, lowerVecVal,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      linear_combination h
    have e4 : -24 * l₁ ^ 2 * m₂ * (3 * S0 + S1) * (3 * S0 + 2 * S1) = 0 := by
      have h := diff4_0 (fun s ↦ aFc16 l₁ l₂ m₁ m₂ p₁ κ J ![0, 0, s, 2 * s, 3 * s, 0, 0, 0, 0, 1, 1])
        (fun s ↦ hF _)
      simp only [S0, S1, aFc16, t48SV, t48linV, lowerVecVal,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      linear_combination h
    have dlm : l₁ ^ 2 * m₂ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hl1) hm2
    have r3 : S1 = 0 ∨ S0 + S1 = 0 := by
      have := (mul_eq_zero.mp (show (-96 * (l₁ ^ 2 * m₂)) * (S1 * (S0 + S1)) = 0 by
        linear_combination e3)).resolve_left (mul_ne_zero (by norm_num) dlm)
      exact mul_eq_zero.mp this
    rcases r3 with hS1 | hS01
    · have hS0 : S0 ≠ 0 := hsum.resolve_right (not_not.mpr hS1)
      have : (288 * (l₁ ^ 2 * m₂)) * S0 ^ 2 = 0 := by rw [hS1] at e1; linear_combination e1
      exact hS0 (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp this).resolve_left
        (mul_ne_zero (by norm_num) dlm)))
    · have hS0_eq : S0 = -S1 := by linear_combination hS01
      have hS1 : S1 ≠ 0 := by
        intro h0; rcases hsum with hs | hs
        · exact hs (by rw [hS0_eq, h0, neg_zero])
        · exact hs h0
      have : (-48 * (l₁ ^ 2 * m₂)) * S1 ^ 2 = 0 := by rw [hS0_eq] at e4; linear_combination e4
      exact hS1 (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp this).resolve_left
        (mul_ne_zero (by norm_num) dlm)))
  · push Not at hsum
    have h01 : κ 0 1 = -κ 0 0 := by linear_combination hsum.1
    have h11 : κ 1 1 = -κ 1 0 := by linear_combination hsum.2
    by_cases hk10 : κ 1 0 ≠ 0
    · have eJ10 : 2 * J 1 0 * κ 1 0 * l₁ * l₂ ^ 2 = 0 := by
        have h := diff2_0 (fun s ↦ aFc16 l₁ l₂ m₁ m₂ p₁ κ J ![0, 0, s, 0, 0, 0, 1, 0, 0, 0, 0])
          (fun s ↦ hF _)
        simp only [aFc16, t48SV, t48linV, lowerVecVal, h01, h11,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linear_combination h
      have hJ10 : J 1 0 = 0 := (mul_eq_zero.mp (show (2 * κ 1 0 * l₁ * l₂ ^ 2) * J 1 0 = 0 by
        linear_combination eJ10)).resolve_left
        (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hk10) hl1) (pow_ne_zero 2 hl2))
      have eJ0111 : -2 * κ 1 0 * l₁ * l₂ ^ 2 * (J 0 1 + J 1 1) = 0 := by
        have h := diff2_0 (fun s ↦ aFc16 l₁ l₂ m₁ m₂ p₁ κ J ![0, 0, s, 0, 0, 0, 0, 1, 0, 0, 0])
          (fun s ↦ hF _)
        simp only [aFc16, t48SV, t48linV, lowerVecVal, h01, h11, hJ10,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linear_combination h
      have hJ11 : J 1 1 = -J 0 1 := by
        have := (mul_eq_zero.mp eJ0111).resolve_left
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hk10) hl1) (pow_ne_zero 2 hl2))
        linear_combination this
      have eJ00 : -6 * κ 1 0 * l₁ ^ 2 * l₂ * (-J 0 0 + m₁) = 0 := by
        have h := diff3_0 (fun s ↦ aFc16 l₁ l₂ m₁ m₂ p₁ κ J ![0, 0, 0, s, 0, 0, 0, 1, 0, 0, 0])
          (fun s ↦ hF _)
        simp only [aFc16, t48SV, t48linV, lowerVecVal, h01, h11, hJ10, hJ11,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linear_combination h
      have hJ00 : J 0 0 = m₁ := by
        have := (mul_eq_zero.mp eJ00).resolve_left
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hk10) (pow_ne_zero 2 hl1)) hl2)
        linear_combination -this
      have eEnd : 96 * κ 1 0 ^ 2 * l₁ ^ 2 * m₂ = 0 := by
        have h := diff4_0 (fun s ↦ aFc16 l₁ l₂ m₁ m₂ p₁ κ J ![0, 0, s, 2 * s, 0, 0, 0, 1, 0, 0, 0])
          (fun s ↦ hF _)
        simp only [aFc16, t48SV, t48linV, lowerVecVal, h01, h11, hJ10, hJ11, hJ00,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linear_combination h
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hk10))
        (pow_ne_zero 2 hl1)) hm2 eEnd
    · push Not at hk10
      have hk11 : κ 1 1 = 0 := by rw [h11, hk10, neg_zero]
      have hk00_ne : κ 0 0 + l₂ * p₁ ≠ 0 := by
        intro h0; apply hnotL
        exact ⟨by linear_combination h0, by rw [h01]; linear_combination -h0, hk10, hk11⟩
      have d3 : 6 * l₁ ^ 2 * l₂ * (κ 0 0 + l₂ * p₁) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hl1)) hl2) hk00_ne
      have eJ00 : (6 * l₁ ^ 2 * l₂ * (κ 0 0 + l₂ * p₁)) * J 0 0 = 0 := by
        have h := diff3_0 (fun s ↦ aFc16 l₁ l₂ m₁ m₂ p₁ κ J ![0, 0, 0, s, 0, 1, 0, 0, 0, 0, 0])
          (fun s ↦ hF _)
        simp only [aFc16, t48SV, t48linV, lowerVecVal, h01, hk10, hk11,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linear_combination h
      have hJ00 : J 0 0 = 0 := (mul_eq_zero.mp eJ00).resolve_left d3
      have eJ01 : (6 * l₁ ^ 2 * l₂ * (κ 0 0 + l₂ * p₁)) * J 0 1 = 0 := by
        have h := diff3_0 (fun s ↦ aFc16 l₁ l₂ m₁ m₂ p₁ κ J ![0, 0, 0, 0, s, 1, 0, 0, 0, 0, 0])
          (fun s ↦ hF _)
        simp only [aFc16, t48SV, t48linV, lowerVecVal, h01, hk10, hk11, hJ00,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linear_combination h
      have hJ01 : J 0 1 = 0 := (mul_eq_zero.mp eJ01).resolve_left d3
      have eJ1011 : (-6 * l₁ ^ 2 * l₂ * (κ 0 0 + l₂ * p₁)) * (-J 1 0 - J 1 1 + m₁) = 0 := by
        have h := diff3_0 (fun s ↦ aFc16 l₁ l₂ m₁ m₂ p₁ κ J ![0, 0, 0, 0, s, 0, 1, 0, 0, 0, 0])
          (fun s ↦ hF _)
        simp only [aFc16, t48SV, t48linV, lowerVecVal, h01, hk10, hk11, hJ00, hJ01,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linear_combination h
      have hJ1011 : J 1 0 + J 1 1 = m₁ := by
        have := (mul_eq_zero.mp eJ1011).resolve_left (fun h ↦ d3 (by linear_combination -h))
        linear_combination -this
      have eJ10 : (-192 * l₁ ^ 3 * (κ 0 0 + l₂ * p₁)) * J 1 0 = 0 := by
        have h := diff4_0 (fun s ↦ aFc16 l₁ l₂ m₁ m₂ p₁ κ J ![0, 0, s, 2 * s, 0, 0, 1, 0, 0, 0, 0])
          (fun s ↦ hF _)
        simp only [aFc16, t48SV, t48linV, lowerVecVal, h01, hk10, hk11, hJ00, hJ01,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linear_combination h
      have hJ10 : J 1 0 = 0 := (mul_eq_zero.mp eJ10).resolve_left
        (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hl1)) hk00_ne)
      have hJ11 : J 1 1 = m₁ := by linear_combination hJ1011 - hJ10
      have eA : (96 * l₁ ^ 2 * (κ 0 0 + l₂ * p₁)) * (κ 0 0 * m₂ + 2 * l₁ * m₁ + l₂ * m₂ * p₁) = 0 := by
        have h := diff4_0 (fun s ↦ aFc16 l₁ l₂ m₁ m₂ p₁ κ J ![0, s, 0, 2 * s, 0, 0, 0, 1, 0, 0, 0])
          (fun s ↦ hF _)
        simp only [aFc16, t48SV, t48linV, lowerVecVal, h01, hk10, hk11, hJ00, hJ01, hJ10, hJ11,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linear_combination h
      have eB : (216 * l₁ ^ 2 * (κ 0 0 + l₂ * p₁)) * (κ 0 0 * m₂ + 3 * l₁ * m₁ + l₂ * m₂ * p₁) = 0 := by
        have h := diff4_0 (fun s ↦ aFc16 l₁ l₂ m₁ m₂ p₁ κ J ![0, s, 0, 3 * s, 0, 0, 0, 1, 0, 0, 0])
          (fun s ↦ hF _)
        simp only [aFc16, t48SV, t48linV, lowerVecVal, h01, hk10, hk11, hJ00, hJ01, hJ10, hJ11,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linear_combination h
      have rA := (mul_eq_zero.mp eA).resolve_left
        (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hl1)) hk00_ne)
      have rB := (mul_eq_zero.mp eB).resolve_left
        (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hl1)) hk00_ne)
      exact mul_ne_zero hl1 hm1 (by linear_combination rB - rA)

/-- **O2F-86d, pattern `{1,6}`**: reduced to `secondPairMob34` via 4-cube reversal `rev3`. -/
theorem secondPairMob16 [CharZero K] : SecondPairMob16 (K := K) := by
  intro p₁ p₂ l μ κ J Kd hp1 hp2 h1p h2p hl0 hl1 hl23 hP
  have hl3 : l 3 = -l 2 := by linear_combination hl23
  have hl2 : l 2 ≠ 0 := fun h ↦ h2p.2.2.2.1.elim (· h) (fun h' ↦ h' (by rw [hl3, h, neg_zero]))
  have hm0 : μ 0 = 0 := h1p.1.mp hl0
  have hm1 : μ 1 ≠ 0 := fun h ↦ hl1 (h1p.2.1.mpr h)
  have hm23 : μ 2 + μ 3 = 0 := h2p.2.2.1.mp hl23
  have hm3 : μ 3 = -μ 2 := by linear_combination hm23
  have hm2 : μ 2 ≠ 0 := fun h ↦ hl2 (h2p.1.mpr h)
  by_cases hL : κ 0 0 = -(p₁ * l 2) ∧ κ 0 1 = -(p₁ * l 3) ∧ κ 1 0 = 0 ∧ κ 1 1 = 0
  · exact s18typeLm_1 hl0 hL
  have hl_eq : l = ![0, l 1, l 2, -l 2] := by funext i; fin_cases i <;> simp [hl0, hl3]
  have hμ_eq : μ = ![0, μ 1, μ 2, -μ 2] := by funext i; fin_cases i <;> simp [hm0, hm3]
  have hnotL : ¬ (κ 0 0 = -(p₁ * l 2) ∧ κ 0 1 = -(p₁ * -l 2) ∧ κ 1 0 = 0 ∧ κ 1 1 = 0) := by
    rwa [← hl3]
  have hP' : PairCons (bRule ![0, l 1, l 2, -l 2] ![0, p₁, 0] κ)
      ((X 7 - C p₂ * X 3) * aForm ![0, μ 1, μ 2, -μ 2] p₁ J +
        u3Form p₁ p₂ ![0, μ 1, μ 2, -μ 2] J Kd) := by
    rwa [← hl_eq, ← hμ_eq]
  have hA0 := upperAV2_16_ne_zero (p₂ := p₂) (J := J) (Kd := Kd) hl1 hl2 hm1 hm2 hp1 hnotL
  have hrev := pairCons_rev3 hP' hA0
  have hb : rename (rev3 : Fin 8 → Fin 8) (bRule ![0, l 1, l 2, -l 2] ![0, p₁, 0] κ) =
      bRule (revL ![0, l 1, l 2, -l 2]) ![0, p₁, 0] (revK ![0, l 1, l 2, -l 2] p₁ κ) := by
    simp only [bRule, rev3, revL, revK, map_add, map_sub, map_mul, map_neg, rename_C, rename_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Equiv.coe_fn_mk,
      map_zero, zero_mul, mul_zero, sub_zero, zero_sub, add_zero, zero_add]
    ring
  rw [hb, rename_rev3_upMob] at hrev
  have hrl1 : Pat1 (revL ![0, l 1, l 2, -l 2]) (revL ![0, μ 1, μ 2, -μ 2]) := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [revL, hl1, hm1]
  have hrl2 : Pat2 (revL ![0, l 1, l 2, -l 2]) (revL ![0, μ 1, μ 2, -μ 2]) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [revL, hl2, hm2]
  have hLrev := secondPairMob34 p₁ p₂ (revL ![0, l 1, l 2, -l 2]) (revL ![0, μ 1, μ 2, -μ 2])
    (revK ![0, l 1, l 2, -l 2] p₁ κ) (revJ ![0, μ 1, μ 2, -μ 2] J)
    (revK ![0, μ 1, μ 2, -μ 2] p₂ Kd) hp1 hp2 hrl1 hrl2
    (by simp [revL, hl1]) (by simp [revL]) (by simp [revL]) hrev
  obtain ⟨u, hu_deg, hu_eq⟩ := hLrev
  refine ⟨rename (rev3 : Fin 8 → Fin 8) u, totalDegree_rename_le _ u |>.trans hu_deg, ?_⟩
  have hid : ((rev3 : Fin 8 → Fin 8) ∘ (rev3 : Fin 8 → Fin 8)) = id := funext rev3.left_inv
  have h1 := congrArg (rename (rev3 : Fin 8 → Fin 8)) hu_eq
  rw [← hb, rename_rename, hid, rename_id_apply, map_mul] at h1
  rw [hl_eq, h1]
  congr 1
  simp only [lamF, rev3, revL, map_add, map_sub, map_mul, map_neg, rename_C, rename_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Equiv.coe_fn_mk,
    map_zero, zero_mul, mul_zero, sub_zero, zero_sub, add_zero, zero_add]
  ring

end Pat16

/-! ## Part 3: Full `SecondPairMob`, `SecondPairMobR`, `ExitConst`, and **`S1_8`** (Corollary 87.6) -/

/-- **O2F-86d (closed)**: full `SecondPairMob` for all 18 Möbius second-pair patterns. -/
theorem secondPairMob [CharZero K] : SecondPairMob (K := K) :=
  secondPairMob_of secondPairMob34 secondPairMob16

/-- **O2F-86l (closed)**: `SecondPairMobR` at the rule. -/
theorem secondPairMobR [CharZero K] : SecondPairMobR (K := K) :=
  secondPairMobR_of secondPairMob lowNF upNF2m patGenericMob2

/-- **O2F-86u (closed — Theorems 65.11, 86.10, 87.5)**: `ExitConst` — every S1.8 rule has
constant exit (`mobDet m = 0`). -/
theorem exitConst [CharZero K] : ExitConst (K := K) :=
  exitConst_of firstPairR prop65_9 secondPairMobR prop86_8R prop86_9
    prop87_2 prop87_4 wFormV prop86_11_of prop87_3_closed

/-- **Corollary 87.6 (100% of S1.8 CLOSED!)**: every S1.8 rule has a linear factor `X₇ − y*`. -/
theorem s1_8 [CharZero K] : S1_8 (K := K) :=
  s1_8_of lemma65_1a exitConst constDvd

end

end IntegrableSystems.CubeType.O2ConjS1
