module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18FirstC
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18FirstM
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18Rule
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18Assembly
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18SecondG06Proof
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18R2Mob
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18R86h
public import IntegrableSystems.Classification.CubeTypeO2ConjS1KZero
public import IntegrableSystems.Classification.CubeTypeO2ConjS1ZupNFLow
public import IntegrableSystems.Classification.CubeTypeO2ConjS1ZupNFUp
public import IntegrableSystems.Classification.CubeTypeO2ConjS1ZupNFUp2
public import IntegrableSystems.Classification.CubeTypeO2ConjS1ZupNFPat

/-!
# S1.8, first pair: closing all nine remaining patterns, `FirstPairR`, and `ConstDvd` (O2F-86a/b/e/g/h/j)

Closes all nine remaining first-pair patterns in pure Lean (zero CAS):
* `FirstPairConstA4`, `FirstPairMobA4` (`{1,2,3,4}`): proved uniformly for all `p` using only the
  `J`-free degree-3 relation `Q₃` (`t ↦ t·(z₁..z₄)`) at `z = ![0, z₁, z₂, z₃, z₄, w, 1, 2, 0, 1, 0]`.
* `FirstPairConstA5`, `FirstPairMobA5` (`{1,2,3,5}`): proved uniformly for all `p` via flat face 0
  (`c·p + κ₀₀ + κ₀₁ ≠ 0 ∨ κ₁₀ + κ₁₁ ≠ 0`) and `Q₃` at `z = ![0, z₁, z₂, z₃, z₄, 2, 1, w, 1, 0, 0]`.
* `FirstPairConstA6`, `FirstPairMobA6`, `FirstPairMobN6`, `FirstPairMob26`, `FirstPairMob36`
  (all five level-two `{6}` patterns): reduced to `{4}` by the 4-cube reversal `rev3` (`1 ↔ 3`,
  `4 ↔ 6`); when `upperBV2 (tab P) (tab (bil κ′)) 0 = 0`, finite differences of the cleared
  polynomial directly force `κ′ = 0 ∨ TypeL`.

Assemblies:
* `firstPairConst : FirstPairConst` (all 20 constant-exit patterns),
* `firstPairMob : FirstPairMob` (all 20 Möbius-exit patterns),
* `firstPairR : FirstPairR` (O2F-86e),
* `secondPairConstR : SecondPairConstR` (O2F-86g),
* `rem47_1c : Rem47_1c` (O2F-86h),
* **`constDvd : ConstDvd`** (Theorem 86.14, O2F-86j — 100% of the constant-exit half of S1.8).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2Thm5Segre O2PairTable O2PairTower O2Thm12Pair
open SymmetricOctic (lowerVecVal)

noncomputable section

variable {K : Type*} [Field K]

/-! ## General helpers -/

private theorem kp_zero {κ' : Fin 2 → Fin 2 → K}
    (h00 : κ' 0 0 = 0) (h01 : κ' 0 1 = 0) (h10 : κ' 1 0 = 0) (h11 : κ' 1 1 = 0) : κ' = 0 := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

private theorem polarRel_K {l μ : Fin 4 → K} {p : K} {κ κ' J : Fin 2 → Fin 2 → K}
    (h : PolarCons (bRule l ![0, p, 0] κ) (bil κ') (X 7 * aForm μ p J))
    (z : Fin 11 → K) (τ : Fin 4 → K)
    (hlin : ∀ ℓ, t48linV l (lowerVecVal z 0 ℓ) ≠ 0)
    (hτ : ∀ ℓ, t48SV l ![0, p, 0] κ (lowerVecVal z 0 ℓ) = τ ℓ * t48linV l (lowerVecVal z 0 ℓ))
    (j : Fin 4) :
    s18bilV κ' (t48upv z τ 0) * s18aV μ p J (t48upv z τ j) =
      s18bilV κ' (t48upv z τ j) * s18aV μ p J (t48upv z τ 0) :=
  s18polarRel (RingHom.id K) h z τ hlin hτ j

private theorem mvPoly_eq_zero_of_open [CharZero K] {n : ℕ} {P G : MvPolynomial (Fin n) K}
    (hG : G ≠ 0) (h : ∀ v : Fin n → K, eval v G ≠ 0 → eval v P = 0) : P = 0 := by
  haveI : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hGP : G * P = 0 := MvPolynomial.funext fun v ↦ by
    rw [map_mul, map_zero]
    by_cases hv : eval v G = 0
    · rw [hv, zero_mul]
    · rw [h v hv, mul_zero]
  exact (mul_eq_zero.mp hGP).resolve_left hG

private theorem diff2_zero (f : K → K) (hf : ∀ t, f t = 0) :
    f 1 - 2 * f 0 + f (-1) = 0 := by
  rw [hf 1, hf 0, hf (-1)]; ring

private theorem diff3_zero (f : K → K) (hf : ∀ t, f t = 0) :
    f 2 - 3 * f 1 + 3 * f 0 - f (-1) = 0 := by
  rw [hf 2, hf 1, hf 0, hf (-1)]; ring

private theorem diff4_zero (f : K → K) (hf : ∀ t, f t = 0) :
    f 2 - 4 * f 1 + 6 * f 0 - 4 * f (-1) + f (-2) = 0 := by
  rw [hf 2, hf 1, hf 0, hf (-1), hf (-2)]; ring

/-! ## Part 1: Pattern `{1,2,3,4}` (`A4`, uniform in `p`) -/

section PatA4

private def nA4 (c p : K) (κ : Fin 2 → Fin 2 → K) (v : Fin 8 → K) : K :=
  c * p * v 3 * (v 5 - v 6)
    - (κ 0 0 * (v 1 - v 3) + κ 1 0 * (v 2 - v 3)) * (v 4 - v 6)
    - (κ 0 1 * (v 1 - v 3) + κ 1 1 * (v 2 - v 3)) * (v 5 - v 6)

private def tA4 (c p : K) (κ : Fin 2 → Fin 2 → K) (z1 z2 z3 z4 w : K) : Fin 4 → K :=
  let z : Fin 11 → K := ![0, z1, z2, z3, z4, w, 1, 2, 0, 1, 0]
  ![2 * nA4 c p κ (lowerVecVal z 0 0),
    2 * nA4 c p κ (lowerVecVal z 0 1),
    nA4 c p κ (lowerVecVal z 0 2),
    2 * nA4 c p κ (lowerVecVal z 0 3)]

/-- Division-free polynomial `Q₃` for `{1,2,3,4}` (`t_ℓ = 2c·τ_ℓ`). -/
private def q3A4 (c p : K) (κ κ' : Fin 2 → Fin 2 → K) (j : Fin 4) (z1 z2 z3 z4 w : K) : K :=
  let z : Fin 11 → K := ![0, z1, z2, z3, z4, w, 1, 2, 0, 1, 0]
  let t : Fin 4 → K := tA4 c p κ z1 z2 z3 z4 w
  let bilT (i : Fin 4) : K := s18bilV κ' (t48upv z t i)
  let aFmT (i : Fin 4) : K :=
    let u := t48upv z t i
    (u 6 - 2 * c * p * u 0) * (u 5 - u 6) + (u 4 - u 6) * (u 5 - u 6)
  bilT 0 * aFmT j - bilT j * aFmT 0

private theorem linV_A4 (c : K) (v : Fin 8 → K) :
    t48linV ![0, 0, 0, c] v = c * (v 5 - v 6) := by
  simp [t48linV]

private theorem sv_A4 (c p : K) (κ : Fin 2 → Fin 2 → K) (v : Fin 8 → K) :
    t48SV ![0, 0, 0, c] ![0, p, 0] κ v = nA4 c p κ v := by
  simp only [t48SV, t48linV, nA4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem q3A4_eq_zero [CharZero K] {c m p : K} (hc : c ≠ 0) (hm : m ≠ 0)
    {κ κ' J : Fin 2 → Fin 2 → K}
    (hP : PolarCons (bRule ![0, 0, 0, c] ![0, p, 0] κ) (bil κ') (X 7 * aForm ![0, 0, 0, m] p J))
    (j : Fin 4) (z1 z2 z3 z4 w : K) :
    q3A4 c p κ κ' j z1 z2 z3 z4 w = 0 := by
  have h2c : 2 * c ≠ 0 := mul_ne_zero two_ne_zero hc
  let zOf : K → K → K → K → Fin 11 → K := fun a1 a2 a3 a4 ↦ ![0, a1, a2, a3, a4, w, 1, 2, 0, 1, 0]
  let τOf : K → K → K → K → Fin 4 → K := fun a1 a2 a3 a4 ℓ ↦ tA4 c p κ a1 a2 a3 a4 w ℓ / (2 * c)
  have hlin_pt : ∀ a1 a2 a3 a4 ℓ, t48linV ![0, 0, 0, c] (lowerVecVal (zOf a1 a2 a3 a4) 0 ℓ) ≠ 0 := by
    intro a1 a2 a3 a4 ℓ
    rw [linV_A4]
    fin_cases ℓ <;> simp only [zOf, lowerVecVal, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    · norm_num; exact hc
    · norm_num; exact hc
    · norm_num; exact hc
    · norm_num; exact hc
  have hτ_pt : ∀ a1 a2 a3 a4 ℓ,
      t48SV ![0, 0, 0, c] ![0, p, 0] κ (lowerVecVal (zOf a1 a2 a3 a4) 0 ℓ) =
        τOf a1 a2 a3 a4 ℓ * t48linV ![0, 0, 0, c] (lowerVecVal (zOf a1 a2 a3 a4) 0 ℓ) := by
    intro a1 a2 a3 a4 ℓ
    rw [sv_A4, linV_A4]
    fin_cases ℓ <;> simp [τOf, tA4, zOf, lowerVecVal] <;> field_simp [hc, h2c] <;> ring
  have hpos := polarRel_K hP (zOf z1 z2 z3 z4) (τOf z1 z2 z3 z4)
    (hlin_pt z1 z2 z3 z4) (hτ_pt z1 z2 z3 z4) j
  have hneg := polarRel_K hP (zOf (-z1) (-z2) (-z3) (-z4)) (τOf (-z1) (-z2) (-z3) (-z4))
    (hlin_pt (-z1) (-z2) (-z3) (-z4)) (hτ_pt (-z1) (-z2) (-z3) (-z4)) j
  have ht_neg : ∀ ℓ, tA4 c p κ (-z1) (-z2) (-z3) (-z4) w ℓ = -tA4 c p κ z1 z2 z3 z4 w ℓ := by
    intro ℓ
    fin_cases ℓ <;> simp [tA4, nA4, lowerVecVal] <;> ring
  have hτ_neg : ∀ ℓ, τOf (-z1) (-z2) (-z3) (-z4) ℓ = -τOf z1 z2 z3 z4 ℓ := fun ℓ ↦ by
    simp only [τOf, ht_neg, neg_div]
  have hbil_neg : ∀ i,
      s18bilV κ' (t48upv (zOf (-z1) (-z2) (-z3) (-z4)) (τOf (-z1) (-z2) (-z3) (-z4)) i) =
      -s18bilV κ' (t48upv (zOf z1 z2 z3 z4) (τOf z1 z2 z3 z4) i) := by
    intro i
    fin_cases i <;> simp [s18bilV, t48upv, t48wv, upLow, zOf, hτ_neg] <;> ring
  let aFm (u : Fin 8 → K) : K := (u 6 - p * u 0) * (u 5 - u 6) + (u 4 - u 6) * (u 5 - u 6)
  have haV_pos : ∀ i,
      s18aV ![0, 0, 0, m] p J (t48upv (zOf z1 z2 z3 z4) (τOf z1 z2 z3 z4) i) =
        m * aFm (t48upv (zOf z1 z2 z3 z4) (τOf z1 z2 z3 z4) i) +
          s18bilV J (t48upv (zOf z1 z2 z3 z4) (τOf z1 z2 z3 z4) i) := by
    intro i
    fin_cases i <;> simp [s18aV, aFm, s18bilV, t48linV, t48upv, t48wv, upLow, zOf] <;> ring
  have haV_neg : ∀ i,
      s18aV ![0, 0, 0, m] p J
        (t48upv (zOf (-z1) (-z2) (-z3) (-z4)) (τOf (-z1) (-z2) (-z3) (-z4)) i) =
        m * aFm (t48upv (zOf z1 z2 z3 z4) (τOf z1 z2 z3 z4) i) -
          s18bilV J (t48upv (zOf z1 z2 z3 z4) (τOf z1 z2 z3 z4) i) := by
    intro i
    fin_cases i <;> simp [s18aV, aFm, s18bilV, t48linV, t48upv, t48wv, upLow, zOf, hτ_neg] <;> ring
  rw [hbil_neg 0, hbil_neg j, haV_neg 0, haV_neg j] at hneg
  rw [haV_pos 0, haV_pos j] at hpos
  have hrel0 : s18bilV κ' (t48upv (zOf z1 z2 z3 z4) (τOf z1 z2 z3 z4) 0) *
      aFm (t48upv (zOf z1 z2 z3 z4) (τOf z1 z2 z3 z4) j) -
      s18bilV κ' (t48upv (zOf z1 z2 z3 z4) (τOf z1 z2 z3 z4) j) *
      aFm (t48upv (zOf z1 z2 z3 z4) (τOf z1 z2 z3 z4) 0) = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hm)
    rw [mul_zero]; linear_combination hpos - hneg
  have hscale_bil : ∀ i,
      s18bilV κ' (t48upv (zOf z1 z2 z3 z4) (tA4 c p κ z1 z2 z3 z4 w) i) =
        (2 * c) * s18bilV κ' (t48upv (zOf z1 z2 z3 z4) (τOf z1 z2 z3 z4) i) := by
    intro i
    fin_cases i <;> simp only [s18bilV, t48upv, t48wv, upLow, τOf, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;> field_simp [h2c] <;> ring
  have hscale_aFm : ∀ i,
      let u := t48upv (zOf z1 z2 z3 z4) (tA4 c p κ z1 z2 z3 z4 w) i
      (u 6 - 2 * c * p * u 0) * (u 5 - u 6) + (u 4 - u 6) * (u 5 - u 6) =
        (2 * c) ^ 2 * aFm (t48upv (zOf z1 z2 z3 z4) (τOf z1 z2 z3 z4) i) := by
    intro i
    fin_cases i <;> simp only [aFm, t48upv, t48wv, upLow, τOf, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;> field_simp [h2c] <;> ring
  simp only [q3A4]
  rw [show (![0, z1, z2, z3, z4, w, 1, 2, 0, 1, 0] : Fin 11 → K) = zOf z1 z2 z3 z4 from rfl]
  rw [hscale_bil 0, hscale_bil j, hscale_aFm 0, hscale_aFm j]
  linear_combination (2 * c) ^ 3 * hrel0

/-- **Pattern `{1,2,3,4}` for ANY `p : K`** (covers both `FirstPairConstA4` and `FirstPairMobA4`). -/
theorem firstPairA4 [CharZero K] {c m p : K} (hc : c ≠ 0) (hm : m ≠ 0)
    {κ κ' J : Fin 2 → Fin 2 → K}
    (hP : PolarCons (bRule ![0, 0, 0, c] ![0, p, 0] κ) (bil κ') (X 7 * aForm ![0, 0, 0, m] p J)) :
    κ' = 0 ∨ TypeL ![0, 0, 0, c] ![0, p, 0] κ := by
  by_cases hL : κ 0 0 = 0 ∧ κ 1 0 = 0
  · right
    refine ⟨X 7 - C p * X 3 + C (κ 0 1 / c) * (X 1 - X 3) + C (κ 1 1 / c) * (X 2 - X 3),
      s18totalDegree_lin _ _ _ (s18totalDegree_Xsub p 3), ?_⟩
    have c01 : C (κ 0 1) = C c * (C (κ 0 1 / c) : MvPolynomial (Fin 8) K) := by
      rw [← map_mul, mul_div_cancel₀ _ hc]
    have c11 : C (κ 1 1) = C c * (C (κ 1 1 / c) : MvPolynomial (Fin 8) K) := by
      rw [← map_mul, mul_div_cancel₀ _ hc]
    simp only [bRule, lamF, hL.1, hL.2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_zero, zero_mul, mul_zero, sub_zero, add_zero, zero_add]
    rw [c01, c11]; ring
  left
  have hne : κ 0 0 ≠ 0 ∨ κ 1 0 ≠ 0 := by by_contra h; push Not at h; exact hL h
  have hQ := q3A4_eq_zero hc hm hP
  by_cases hsum : κ 0 0 + κ 1 0 ≠ 0
  · have e1 : -24 * κ 1 0 * κ' 0 0 * (κ 0 0 + κ 1 0) ^ 2 = 0 := by
      have h := diff3_zero (q3A4 c p κ κ' 1 0 0 1 0) (hQ 1 0 0 1 0)
      simp only [q3A4, tA4, nA4, s18bilV, t48upv, t48wv, upLow, lowerVecVal,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      linear_combination h
    have e2 : -48 * κ 0 0 * κ' 0 0 * (κ 0 0 + κ 1 0) ^ 2 = 0 := by
      have h := diff3_zero (fun w ↦ (q3A4 c p κ κ' 1 0 0 1 1 w +
        q3A4 c p κ κ' 1 0 0 (-1) 1 w) - 2 * q3A4 c p κ κ' 1 0 0 0 1 w)
        (fun w ↦ by rw [hQ, hQ, hQ]; ring)
      simp only [q3A4, tA4, nA4, s18bilV, t48upv, t48wv, upLow, lowerVecVal,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      linear_combination h
    have hk00' : κ' 0 0 = 0 := by
      rcases hne with h | h
      · exact (mul_eq_zero.mp (show (-48 * κ 0 0 * (κ 0 0 + κ 1 0) ^ 2) * κ' 0 0 = 0 by
          linear_combination e2)).resolve_left
          (mul_ne_zero (mul_ne_zero (by norm_num) h) (pow_ne_zero 2 hsum))
      · exact (mul_eq_zero.mp (show (-24 * κ 1 0 * (κ 0 0 + κ 1 0) ^ 2) * κ' 0 0 = 0 by
          linear_combination e1)).resolve_left
          (mul_ne_zero (mul_ne_zero (by norm_num) h) (pow_ne_zero 2 hsum))
    have e3 : 48 * κ' 0 1 * (κ 0 0 + κ 1 0) ^ 3 = 0 := by
      have h := diff3_zero (fun w ↦ (q3A4 c p κ κ' 2 0 0 1 1 w -
        q3A4 c p κ κ' 2 0 0 (-1) 1 w) - 2 * q3A4 c p κ κ' 2 0 0 1 0 w)
        (fun w ↦ by rw [hQ, hQ, hQ]; ring)
      simp only [q3A4, tA4, nA4, s18bilV, t48upv, t48wv, upLow, lowerVecVal, hk00',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      linear_combination h
    have hk01' : κ' 0 1 = 0 :=
      (mul_eq_zero.mp (show (48 * (κ 0 0 + κ 1 0) ^ 3) * κ' 0 1 = 0 by
        linear_combination e3)).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hsum))
    have e4 : 16 * κ' 1 0 * (κ 0 0 + κ 1 0) ^ 3 = 0 := by
      have h := diff2_zero (fun w ↦ (q3A4 c p κ κ' 1 0 0 1 1 w -
        q3A4 c p κ κ' 1 0 0 (-1) 1 w) - 2 * q3A4 c p κ κ' 1 0 0 1 0 w)
        (fun w ↦ by rw [hQ, hQ, hQ]; ring)
      simp only [q3A4, tA4, nA4, s18bilV, t48upv, t48wv, upLow, lowerVecVal, hk00', hk01',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      linear_combination h
    have hk10' : κ' 1 0 = 0 :=
      (mul_eq_zero.mp (show (16 * (κ 0 0 + κ 1 0) ^ 3) * κ' 1 0 = 0 by
        linear_combination e4)).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hsum))
    have e5 : -16 * κ' 1 1 * (κ 0 0 + κ 1 0) ^ 3 = 0 := by
      have h := diff2_zero (fun w ↦ (q3A4 c p κ κ' 2 0 0 1 1 w -
        q3A4 c p κ κ' 2 0 0 (-1) 1 w) - 2 * q3A4 c p κ κ' 2 0 0 1 0 w)
        (fun w ↦ by rw [hQ, hQ, hQ]; ring)
      simp only [q3A4, tA4, nA4, s18bilV, t48upv, t48wv, upLow, lowerVecVal, hk00', hk01', hk10',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      linear_combination h
    have hk11' : κ' 1 1 = 0 :=
      (mul_eq_zero.mp (show (-16 * (κ 0 0 + κ 1 0) ^ 3) * κ' 1 1 = 0 by
        linear_combination e5)).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hsum))
    exact kp_zero hk00' hk01' hk10' hk11'
  · push Not at hsum
    have hk00_eq : κ 0 0 = -κ 1 0 := by linear_combination hsum
    have hk10 : κ 1 0 ≠ 0 := by
      rcases hne with h | h
      · intro h0; exact h (by rw [hk00_eq, h0, neg_zero])
      · exact h
    have tri2 : ∀ w, q3A4 c p κ κ' 2 1 1 1 0 w - q3A4 c p κ κ' 2 1 0 1 0 w -
        q3A4 c p κ κ' 2 0 1 1 0 w + q3A4 c p κ κ' 2 0 0 1 0 w -
        q3A4 c p κ κ' 2 1 1 0 0 w + q3A4 c p κ κ' 2 1 0 0 0 w +
        q3A4 c p κ κ' 2 0 1 0 0 w = 0 :=
      fun w ↦ by rw [hQ, hQ, hQ, hQ, hQ, hQ, hQ]; ring
    have e1 : 48 * κ 1 0 ^ 3 * (κ' 0 0 + κ' 0 1) = 0 := by
      have h := diff3_zero _ tri2
      simp only [q3A4, tA4, nA4, s18bilV, t48upv, t48wv, upLow, lowerVecVal, hk00_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      linear_combination h
    have h01 : κ' 0 1 = -κ' 0 0 := by
      have := (mul_eq_zero.mp e1).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hk10))
      linear_combination this
    have e2 : 48 * κ 1 0 ^ 3 * κ' 0 0 = 0 := by
      have h := diff3_zero (q3A4 c p κ κ' 2 0 1 0 0) (hQ 2 0 1 0 0)
      simp only [q3A4, tA4, nA4, s18bilV, t48upv, t48wv, upLow, lowerVecVal, hk00_eq, h01,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      linear_combination h
    have hk00' : κ' 0 0 = 0 :=
      (mul_eq_zero.mp e2).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hk10))
    have hk01' : κ' 0 1 = 0 := by rw [h01, hk00', neg_zero]
    have e3 : 48 * κ 1 0 ^ 3 * κ' 1 0 = 0 := by
      have h := diff3_zero (q3A4 c p κ κ' 3 0 1 0 0) (hQ 3 0 1 0 0)
      simp only [q3A4, tA4, nA4, s18bilV, t48upv, t48wv, upLow, lowerVecVal, hk00_eq, hk00', hk01',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      linear_combination h
    have hk10' : κ' 1 0 = 0 :=
      (mul_eq_zero.mp e3).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hk10))
    have e4 : -16 * κ 1 0 ^ 3 * κ' 1 1 = 0 := by
      have h := diff2_zero _ tri2
      simp only [q3A4, tA4, nA4, s18bilV, t48upv, t48wv, upLow, lowerVecVal, hk00_eq, hk00', hk01',
        hk10', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      linear_combination h
    have hk11' : κ' 1 1 = 0 :=
      (mul_eq_zero.mp e4).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hk10))
    exact kp_zero hk00' hk01' hk10' hk11'

end PatA4

/-! ## Part 2: Pattern `{1,2,3,5}` (`A5`, uniform in `p`) -/

section PatA5

private def nA5 (c p : K) (κ : Fin 2 → Fin 2 → K) (v : Fin 8 → K) : K :=
  c * p * v 3 * (v 4 - v 6)
    - (κ 0 0 * (v 1 - v 3) + κ 1 0 * (v 2 - v 3)) * (v 4 - v 6)
    - (κ 0 1 * (v 1 - v 3) + κ 1 1 * (v 2 - v 3)) * (v 5 - v 6)

private def sA5 (c p : K) (κ : Fin 2 → Fin 2 → K) (z : Fin 11 → K) (ℓ : Fin 4) : K :=
  let v := lowerVecVal z 0 ℓ
  nA5 c p κ v / (c * (v 4 - v 6))

private def tA5 (c p : K) (κ : Fin 2 → Fin 2 → K) (z1 z2 z3 z4 w : K) : Fin 4 → K :=
  let z : Fin 11 → K := ![0, z1, z2, z3, z4, 2, 1, w, 1, 0, 0]
  ![2 * nA5 c p κ (lowerVecVal z 0 0),
    nA5 c p κ (lowerVecVal z 0 1),
    2 * nA5 c p κ (lowerVecVal z 0 2),
    2 * nA5 c p κ (lowerVecVal z 0 3)]

/-- Division-free polynomial `Q₃` for `{1,2,3,5}` (`t_ℓ = 2c·τ_ℓ`). -/
private def q3A5 (c p : K) (κ κ' : Fin 2 → Fin 2 → K) (j : Fin 4) (z1 z2 z3 z4 w : K) : K :=
  let z : Fin 11 → K := ![0, z1, z2, z3, z4, 2, 1, w, 1, 0, 0]
  let t : Fin 4 → K := tA5 c p κ z1 z2 z3 z4 w
  let bilT (i : Fin 4) : K := s18bilV κ' (t48upv z t i)
  let aFmT (i : Fin 4) : K :=
    let u := t48upv z t i
    (u 6 - 2 * c * p * u 0) * (u 4 - u 6) + (u 4 - u 6) * (u 5 - u 6)
  bilT 0 * aFmT j - bilT j * aFmT 0

private theorem linV_A5 (c : K) (v : Fin 8 → K) :
    t48linV ![0, 0, c, 0] v = c * (v 4 - v 6) := by
  simp [t48linV]

private theorem sv_A5 (c p : K) (κ : Fin 2 → Fin 2 → K) (v : Fin 8 → K) :
    t48SV ![0, 0, c, 0] ![0, p, 0] κ v = nA5 c p κ v := by
  simp only [t48SV, t48linV, nA5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem sA5_eq {c p : K} {κ : Fin 2 → Fin 2 → K} {z : Fin 11 → K} {ℓ : Fin 4}
    (hlin : c * (lowerVecVal z 0 ℓ 4 - lowerVecVal z 0 ℓ 6) ≠ 0) :
    t48SV ![0, 0, c, 0] ![0, p, 0] κ (lowerVecVal z 0 ℓ) =
      sA5 c p κ z ℓ * t48linV ![0, 0, c, 0] (lowerVecVal z 0 ℓ) := by
  rw [sv_A5, linV_A5, sA5, div_mul_cancel₀ _ hlin]

private theorem q3A5_eq_zero [CharZero K] {c m p : K} (hc : c ≠ 0) (hm : m ≠ 0)
    {κ κ' J : Fin 2 → Fin 2 → K}
    (hP : PolarCons (bRule ![0, 0, c, 0] ![0, p, 0] κ) (bil κ') (X 7 * aForm ![0, 0, m, 0] p J))
    (j : Fin 4) (z1 z2 z3 z4 w : K) :
    q3A5 c p κ κ' j z1 z2 z3 z4 w = 0 := by
  have h2c : 2 * c ≠ 0 := mul_ne_zero two_ne_zero hc
  let zOf : K → K → K → K → Fin 11 → K := fun a1 a2 a3 a4 ↦ ![0, a1, a2, a3, a4, 2, 1, w, 1, 0, 0]
  let τOf : K → K → K → K → Fin 4 → K := fun a1 a2 a3 a4 ℓ ↦ tA5 c p κ a1 a2 a3 a4 w ℓ / (2 * c)
  have hlin_pt : ∀ a1 a2 a3 a4 ℓ, t48linV ![0, 0, c, 0] (lowerVecVal (zOf a1 a2 a3 a4) 0 ℓ) ≠ 0 := by
    intro a1 a2 a3 a4 ℓ
    rw [linV_A5]
    fin_cases ℓ <;> simp only [zOf, lowerVecVal, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    · norm_num; exact hc
    · norm_num; exact hc
    · norm_num; exact hc
    · norm_num; exact hc
  have hτ_pt : ∀ a1 a2 a3 a4 ℓ,
      t48SV ![0, 0, c, 0] ![0, p, 0] κ (lowerVecVal (zOf a1 a2 a3 a4) 0 ℓ) =
        τOf a1 a2 a3 a4 ℓ * t48linV ![0, 0, c, 0] (lowerVecVal (zOf a1 a2 a3 a4) 0 ℓ) := by
    intro a1 a2 a3 a4 ℓ
    rw [sv_A5, linV_A5]
    fin_cases ℓ <;> simp [τOf, tA5, zOf, lowerVecVal] <;> field_simp [hc, h2c] <;> ring
  have hpos := polarRel_K hP (zOf z1 z2 z3 z4) (τOf z1 z2 z3 z4)
    (hlin_pt z1 z2 z3 z4) (hτ_pt z1 z2 z3 z4) j
  have hneg := polarRel_K hP (zOf (-z1) (-z2) (-z3) (-z4)) (τOf (-z1) (-z2) (-z3) (-z4))
    (hlin_pt (-z1) (-z2) (-z3) (-z4)) (hτ_pt (-z1) (-z2) (-z3) (-z4)) j
  have ht_neg : ∀ ℓ, tA5 c p κ (-z1) (-z2) (-z3) (-z4) w ℓ = -tA5 c p κ z1 z2 z3 z4 w ℓ := by
    intro ℓ
    fin_cases ℓ <;> simp [tA5, nA5, lowerVecVal] <;> ring
  have hτ_neg : ∀ ℓ, τOf (-z1) (-z2) (-z3) (-z4) ℓ = -τOf z1 z2 z3 z4 ℓ := fun ℓ ↦ by
    simp only [τOf, ht_neg, neg_div]
  have hbil_neg : ∀ i,
      s18bilV κ' (t48upv (zOf (-z1) (-z2) (-z3) (-z4)) (τOf (-z1) (-z2) (-z3) (-z4)) i) =
      -s18bilV κ' (t48upv (zOf z1 z2 z3 z4) (τOf z1 z2 z3 z4) i) := by
    intro i
    fin_cases i <;> simp [s18bilV, t48upv, t48wv, upLow, zOf, hτ_neg] <;> ring
  let aFm (u : Fin 8 → K) : K := (u 6 - p * u 0) * (u 4 - u 6) + (u 4 - u 6) * (u 5 - u 6)
  have haV_pos : ∀ i,
      s18aV ![0, 0, m, 0] p J (t48upv (zOf z1 z2 z3 z4) (τOf z1 z2 z3 z4) i) =
        m * aFm (t48upv (zOf z1 z2 z3 z4) (τOf z1 z2 z3 z4) i) +
          s18bilV J (t48upv (zOf z1 z2 z3 z4) (τOf z1 z2 z3 z4) i) := by
    intro i
    fin_cases i <;> simp [s18aV, aFm, s18bilV, t48linV, t48upv, t48wv, upLow, zOf] <;> ring
  have haV_neg : ∀ i,
      s18aV ![0, 0, m, 0] p J
        (t48upv (zOf (-z1) (-z2) (-z3) (-z4)) (τOf (-z1) (-z2) (-z3) (-z4)) i) =
        m * aFm (t48upv (zOf z1 z2 z3 z4) (τOf z1 z2 z3 z4) i) -
          s18bilV J (t48upv (zOf z1 z2 z3 z4) (τOf z1 z2 z3 z4) i) := by
    intro i
    fin_cases i <;> simp [s18aV, aFm, s18bilV, t48linV, t48upv, t48wv, upLow, zOf, hτ_neg] <;> ring
  rw [hbil_neg 0, hbil_neg j, haV_neg 0, haV_neg j] at hneg
  rw [haV_pos 0, haV_pos j] at hpos
  have hrel0 : s18bilV κ' (t48upv (zOf z1 z2 z3 z4) (τOf z1 z2 z3 z4) 0) *
      aFm (t48upv (zOf z1 z2 z3 z4) (τOf z1 z2 z3 z4) j) -
      s18bilV κ' (t48upv (zOf z1 z2 z3 z4) (τOf z1 z2 z3 z4) j) *
      aFm (t48upv (zOf z1 z2 z3 z4) (τOf z1 z2 z3 z4) 0) = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hm)
    rw [mul_zero]; linear_combination hpos - hneg
  have hscale_bil : ∀ i,
      s18bilV κ' (t48upv (zOf z1 z2 z3 z4) (tA5 c p κ z1 z2 z3 z4 w) i) =
        (2 * c) * s18bilV κ' (t48upv (zOf z1 z2 z3 z4) (τOf z1 z2 z3 z4) i) := by
    intro i
    fin_cases i <;> simp only [s18bilV, t48upv, t48wv, upLow, τOf, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;> field_simp [h2c] <;> ring
  have hscale_aFm : ∀ i,
      let u := t48upv (zOf z1 z2 z3 z4) (tA5 c p κ z1 z2 z3 z4 w) i
      (u 6 - 2 * c * p * u 0) * (u 4 - u 6) + (u 4 - u 6) * (u 5 - u 6) =
        (2 * c) ^ 2 * aFm (t48upv (zOf z1 z2 z3 z4) (τOf z1 z2 z3 z4) i) := by
    intro i
    fin_cases i <;> simp only [aFm, t48upv, t48wv, upLow, τOf, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;> field_simp [h2c] <;> ring
  simp only [q3A5]
  rw [show (![0, z1, z2, z3, z4, 2, 1, w, 1, 0, 0] : Fin 11 → K) = zOf z1 z2 z3 z4 from rfl]
  rw [hscale_bil 0, hscale_bil j, hscale_aFm 0, hscale_aFm j]
  linear_combination (2 * c) ^ 3 * hrel0

/-- **Pattern `{1,2,3,5}` for ANY `p : K`** (covers both `FirstPairConstA5` and `FirstPairMobA5`). -/
theorem firstPairA5 [CharZero K] {c m p : K} (hc : c ≠ 0) (hm : m ≠ 0)
    {κ κ' J : Fin 2 → Fin 2 → K}
    (hP : PolarCons (bRule ![0, 0, c, 0] ![0, p, 0] κ) (bil κ') (X 7 * aForm ![0, 0, m, 0] p J)) :
    κ' = 0 ∨ TypeL ![0, 0, c, 0] ![0, p, 0] κ := by
  by_cases hL : κ 0 1 = 0 ∧ κ 1 1 = 0
  · right
    refine ⟨X 7 - C p * X 3 + C (κ 0 0 / c) * (X 1 - X 3) + C (κ 1 0 / c) * (X 2 - X 3),
      s18totalDegree_lin _ _ _ (s18totalDegree_Xsub p 3), ?_⟩
    have c00 : C (κ 0 0) = C c * (C (κ 0 0 / c) : MvPolynomial (Fin 8) K) := by
      rw [← map_mul, mul_div_cancel₀ _ hc]
    have c10 : C (κ 1 0) = C c * (C (κ 1 0 / c) : MvPolynomial (Fin 8) K) := by
      rw [← map_mul, mul_div_cancel₀ _ hc]
    simp only [bRule, lamF, hL.1, hL.2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_zero, zero_mul, mul_zero, sub_zero, add_zero, zero_add]
    rw [c00, c10]; ring
  left
  have hne : κ 0 1 ≠ 0 ∨ κ 1 1 ≠ 0 := by by_contra h; push Not at h; exact hL h
  by_cases hAB : c * p + κ 0 0 + κ 0 1 ≠ 0 ∨ κ 1 0 + κ 1 1 ≠ 0
  · -- Case 1: Face 0 flat (z5 = z6 = z7 = 0).
    set A := c * p + κ 0 0 + κ 0 1
    set B := κ 1 0 + κ 1 1
    have hflat0 : ∀ (j : Fin 4) (z1 z2 z3 z4 z8 z9 z10 : K),
        z8 ≠ 0 → z9 ≠ 0 → z10 ≠ 0 → z8 - z10 ≠ 0 →
        (A * (z1 - z4) + B * (z2 - z4)) * (-A * (z3 - z4) + B * (z2 - 2 * z3 + z4)) ≠ 0 →
        c * (z8 - z10) * s18bilV κ'
          (t48upv ![0, z1, z2, z3, z4, 0, 0, 0, z8, z9, z10]
            (sA5 c p κ ![0, z1, z2, z3, z4, 0, 0, 0, z8, z9, z10]) j) = 0 := by
      intro j z1 z2 z3 z4 z8 z9 z10 h8 h9 h10 h810 haF
      set z : Fin 11 → K := ![0, z1, z2, z3, z4, 0, 0, 0, z8, z9, z10]
      have hlin : ∀ ℓ, t48linV ![0, 0, c, 0] (lowerVecVal z 0 ℓ) ≠ 0 := by
        intro ℓ; rw [linV_A5]; fin_cases ℓ <;> simp [z, lowerVecVal]
        · exact ⟨hc, h8⟩
        · exact ⟨hc, h9⟩
        · exact ⟨hc, h10⟩
        · exact ⟨hc, h810⟩
      have hrel := polarRel_K hP z (sA5 c p κ z) hlin
        (fun ℓ ↦ sA5_eq (by rw [← linV_A5]; exact hlin ℓ)) j
      have hb0 : s18bilV κ' (t48upv z (sA5 c p κ z) 0) = 0 := by
        simp [s18bilV, t48upv, t48wv, upLow, z]
      rw [hb0, zero_mul] at hrel
      have hs0 : sA5 c p κ z 0 =
          (c * p * z3 - (κ 0 0 + κ 0 1) * (z1 - z3) - (κ 1 0 + κ 1 1) * (z2 - z3)) / c := by
        simp only [sA5, nA5, z, lowerVecVal, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        rw [zero_sub]; field_simp [hc, h8]; ring
      have hs1 : sA5 c p κ z 1 =
          (c * p * z4 - (κ 0 0 + κ 0 1) * (z1 - z4) - (κ 1 0 + κ 1 1) * (z2 - z4)) / c := by
        simp only [sA5, nA5, z, lowerVecVal, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        rw [zero_sub]; field_simp [hc, h9]; ring
      have hs2 : sA5 c p κ z 2 =
          (c * p * z4 - (κ 0 0 + κ 0 1) * (z1 - z4) - (κ 1 0 + κ 1 1) * (z3 - z4)) / c := by
        simp only [sA5, nA5, z, lowerVecVal, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        rw [zero_sub]; field_simp [hc, h10]; ring
      have ha0_eq : s18aV ![0, 0, m, 0] p J (t48upv z (sA5 c p κ z) 0) =
          m * (A * (z1 - z4) + B * (z2 - z4)) * (-A * (z3 - z4) + B * (z2 - 2 * z3 + z4)) /
            c ^ 2 := by
        simp only [A, B, s18aV, s18bilV, t48linV, t48upv, t48wv, upLow, z, hs0, hs1, hs2,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        field_simp [hc]; ring
      have ha0_ne : s18aV ![0, 0, m, 0] p J (t48upv z (sA5 c p κ z) 0) ≠ 0 := by
        rw [ha0_eq]; refine div_ne_zero ?_ (pow_ne_zero 2 hc)
        have := mul_ne_zero hm haF; convert this using 1; ring
      have hbj : s18bilV κ' (t48upv z (sA5 c p κ z) j) = 0 :=
        (mul_eq_zero.mp hrel.symm).resolve_right ha0_ne
      rw [hbj, mul_zero]
    have hG : (X 4 * X 5 * X 6 * (X 4 - X 6) *
        (C A * (X 0 - X 3) + C B * (X 1 - X 3)) *
        (-C A * (X 2 - X 3) + C B * (X 1 - 2 * X 2 + X 3)) : MvPolynomial (Fin 7) K) ≠ 0 := by
      intro h0
      rcases hAB with hA | hB
      · by_cases hA2B : A + 2 * B = 0
        · have hB : B ≠ 0 := by intro hb; apply hA; linear_combination hA2B - 2 * hb
          have ev := congrArg (eval ![1, 1, 0, 0, 2, 1, 1]) h0
          simp only [map_mul, map_sub, map_add, map_neg, map_ofNat, map_zero, eval_X, eval_C,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at ev
          have hAB' : A + B = -B := by linear_combination hA2B
          have : (-2 : K) * (B * B) = 0 := by linear_combination ev - 2 * B * hAB'
          exact hB (mul_self_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by norm_num)))
        · have ev := congrArg (eval ![1, 0, 1, 0, 2, 1, 1]) h0
          simp only [map_mul, map_sub, map_add, map_neg, map_ofNat, map_zero, eval_X, eval_C,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at ev
          have : (-2 : K) * (A * (A + 2 * B)) = 0 := by linear_combination ev
          exact mul_ne_zero hA hA2B ((mul_eq_zero.mp this).resolve_left (by norm_num))
      · by_cases hA0 : A = 0
        · have ev := congrArg (eval ![0, 1, 0, 0, 2, 1, 1]) h0
          simp only [hA0, map_mul, map_sub, map_add, map_neg, map_ofNat, map_zero, eval_X, eval_C,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at ev
          have : (2 : K) * (B * B) = 0 := by linear_combination ev
          exact hB (mul_self_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by norm_num)))
        · by_cases hA2B : A + 2 * B = 0
          · have ev := congrArg (eval ![1, 1, 0, 0, 2, 1, 1]) h0
            simp only [map_mul, map_sub, map_add, map_neg, map_ofNat, map_zero, eval_X, eval_C,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at ev
            have hAB' : A + B = -B := by linear_combination hA2B
            have : (-2 : K) * (B * B) = 0 := by linear_combination ev - 2 * B * hAB'
            exact hB (mul_self_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by norm_num)))
          · have ev := congrArg (eval ![1, 0, 1, 0, 2, 1, 1]) h0
            simp only [map_mul, map_sub, map_add, map_neg, map_ofNat, map_zero, eval_X, eval_C,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at ev
            have : (-2 : K) * (A * (A + 2 * B)) = 0 := by linear_combination ev
            exact mul_ne_zero hA0 hA2B ((mul_eq_zero.mp this).resolve_left (by norm_num))
    have hpoly : ∀ (j : Fin 4) (P : MvPolynomial (Fin 7) K),
        (∀ v : Fin 7 → K, v 4 ≠ 0 → v 5 ≠ 0 → v 6 ≠ 0 → v 4 - v 6 ≠ 0 →
          eval v P = c * (v 4 - v 6) * s18bilV κ'
            (t48upv ![0, v 0, v 1, v 2, v 3, 0, 0, 0, v 4, v 5, v 6]
              (sA5 c p κ ![0, v 0, v 1, v 2, v 3, 0, 0, 0, v 4, v 5, v 6]) j)) →
        P = 0 := by
      intro j P hPev
      refine mvPoly_eq_zero_of_open hG fun v hv ↦ ?_
      simp only [map_mul, map_sub, map_add, map_neg, map_ofNat, eval_X, eval_C, ne_eq,
        mul_eq_zero, not_or] at hv
      obtain ⟨⟨⟨⟨⟨h4, h5⟩, h6⟩, h46⟩, hf1⟩, hf2⟩ := hv
      rw [hPev v h4 h5 h6 h46]
      exact hflat0 j (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) h4 h5 h6 h46 (mul_ne_zero hf1 hf2)
    set cs0 : MvPolynomial (Fin 7) K :=
      C (c * p) * X 2 - C (κ 0 0 + κ 0 1) * (X 0 - X 2) - C (κ 1 0 + κ 1 1) * (X 1 - X 2)
    set cs1 : MvPolynomial (Fin 7) K :=
      C (c * p) * X 3 - C (κ 0 0 + κ 0 1) * (X 0 - X 3) - C (κ 1 0 + κ 1 1) * (X 1 - X 3)
    set cs2 : MvPolynomial (Fin 7) K :=
      C (c * p) * X 3 - C (κ 0 0 + κ 0 1) * (X 0 - X 3) - C (κ 1 0 + κ 1 1) * (X 2 - X 3)
    set c810s3 : MvPolynomial (Fin 7) K :=
      C (c * p) * X 3 * (X 4 - X 6)
        - (C (κ 0 0) * (X 1 - X 3) + C (κ 1 0) * (X 2 - X 3)) * (X 4 - X 6)
        - (C (κ 0 1) * (X 1 - X 3) + C (κ 1 1) * (X 2 - X 3)) * (X 5 - X 6)
    set P1 : MvPolynomial (Fin 7) K :=
      (C (κ' 0 0) * (0 - X 5) + C (κ' 1 0) * (X 4 - X 5)) * (cs0 * (X 4 - X 6) - c810s3) +
      (C (κ' 0 1) * (0 - X 5) + C (κ' 1 1) * (X 4 - X 5)) * (cs1 * (X 4 - X 6) - c810s3)
    set P2 : MvPolynomial (Fin 7) K :=
      (C (κ' 0 0) * (0 - X 6) + C (κ' 1 0) * (X 4 - X 6)) * (cs0 * (X 4 - X 6) - c810s3) +
      (C (κ' 0 1) * (0 - X 6) + C (κ' 1 1) * (X 4 - X 6)) * (cs2 * (X 4 - X 6) - c810s3)
    set P3 : MvPolynomial (Fin 7) K :=
      (C (κ' 0 0) * (0 - X 6) + C (κ' 1 0) * (X 5 - X 6)) * (cs1 * (X 4 - X 6) - c810s3) +
      (C (κ' 0 1) * (0 - X 6) + C (κ' 1 1) * (X 5 - X 6)) * (cs2 * (X 4 - X 6) - c810s3)
    have hsFlat : ∀ (v : Fin 7 → K), v 4 ≠ 0 → v 5 ≠ 0 → v 6 ≠ 0 → v 4 - v 6 ≠ 0 →
        sA5 c p κ ![0, v 0, v 1, v 2, v 3, 0, 0, 0, v 4, v 5, v 6] 0 = eval v cs0 / c ∧
        sA5 c p κ ![0, v 0, v 1, v 2, v 3, 0, 0, 0, v 4, v 5, v 6] 1 = eval v cs1 / c ∧
        sA5 c p κ ![0, v 0, v 1, v 2, v 3, 0, 0, 0, v 4, v 5, v 6] 2 = eval v cs2 / c ∧
        sA5 c p κ ![0, v 0, v 1, v 2, v 3, 0, 0, 0, v 4, v 5, v 6] 3 =
          eval v c810s3 / (c * (v 4 - v 6)) := by
      intro v h4 h5 h6 h46
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [sA5, nA5, cs0, lowerVecVal, map_add, map_sub, map_mul, eval_X, eval_C,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [zero_sub]; field_simp [hc, h4]; ring
      · simp only [sA5, nA5, cs1, lowerVecVal, map_add, map_sub, map_mul, eval_X, eval_C,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [zero_sub]; field_simp [hc, h5]; ring
      · simp only [sA5, nA5, cs2, lowerVecVal, map_add, map_sub, map_mul, eval_X, eval_C,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [zero_sub]; field_simp [hc, h6]; ring
      · simp only [sA5, nA5, c810s3, lowerVecVal, map_add, map_sub, map_mul, eval_X, eval_C,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hP1 : P1 = 0 := hpoly 1 P1 fun v h4 h5 h6 h46 ↦ by
      obtain ⟨e0, e1, _, e3⟩ := hsFlat v h4 h5 h6 h46
      simp only [P1, s18bilV, t48upv, t48wv, upLow, e0, e1, e3,
        map_add, map_sub, map_mul, map_neg, map_zero, eval_X, eval_C,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hc, h46]
    have hP2 : P2 = 0 := hpoly 2 P2 fun v h4 h5 h6 h46 ↦ by
      obtain ⟨e0, _, e2, e3⟩ := hsFlat v h4 h5 h6 h46
      simp only [P2, s18bilV, t48upv, t48wv, upLow, e0, e2, e3,
        map_add, map_sub, map_mul, map_neg, map_zero, eval_X, eval_C,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hc, h46]
    have hP3 : P3 = 0 := hpoly 3 P3 fun v h4 h5 h6 h46 ↦ by
      obtain ⟨_, e1, e2, e3⟩ := hsFlat v h4 h5 h6 h46
      simp only [P3, s18bilV, t48upv, t48wv, upLow, e1, e2, e3,
        map_add, map_sub, map_mul, map_neg, map_zero, eval_X, eval_C,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hc, h46]
    have e1a : κ 0 1 * (κ' 1 0 + κ' 1 1) = 0 := by
      have h := congrArg (eval ![0, 1, 0, 0, 0, 1, 0]) hP3
      simp only [P3, cs1, cs2, c810s3, map_add, map_sub, map_mul, map_neg, map_zero, eval_X,
        eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      linear_combination h
    have e1b : κ 1 1 * (κ' 1 0 + κ' 1 1) = 0 := by
      have h := congrArg (eval ![0, 0, 1, 0, 0, 1, 0]) hP3
      simp only [P3, cs1, cs2, c810s3, map_add, map_sub, map_mul, map_neg, map_zero, eval_X,
        eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      linear_combination h
    have h1011 : κ' 1 0 + κ' 1 1 = 0 := by
      rcases hne with h | h
      · exact (mul_eq_zero.mp e1a).resolve_left h
      · exact (mul_eq_zero.mp e1b).resolve_left h
    have h11_eq : κ' 1 1 = -κ' 1 0 := by linear_combination h1011
    have e2a : B * κ' 1 0 = 0 := by
      have h := congrArg (eval ![0, 1, 0, 0, 1, 0, 0]) hP2
      simp only [B, P2, cs0, cs2, c810s3, map_add, map_sub, map_mul, map_neg, map_zero, eval_X,
        eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h11_eq] at h
      linear_combination -h
    have e2b : (A + B) * κ' 1 0 = 0 := by
      have h := congrArg (eval ![0, 0, 1, 0, 1, 0, 0]) hP1
      simp only [A, B, P1, cs0, cs1, c810s3, map_add, map_sub, map_mul, map_neg, map_zero, eval_X,
        eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h11_eq] at h
      linear_combination h
    have hk10' : κ' 1 0 = 0 := by
      rcases hAB with hA | hB
      · exact (mul_eq_zero.mp (show A * κ' 1 0 = 0 by linear_combination e2b - e2a)).resolve_left hA
      · exact (mul_eq_zero.mp e2a).resolve_left hB
    have hk11' : κ' 1 1 = 0 := by rw [h11_eq, hk10', neg_zero]
    have e3a : B * κ' 0 0 = 0 := by
      have h := congrArg (eval ![0, 0, 1, 0, 0, 0, 1]) hP3
      simp only [B, P3, cs1, cs2, c810s3, map_add, map_sub, map_mul, map_neg, map_zero, eval_X,
        eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hk10', hk11'] at h
      linear_combination h
    have e3b : (A + B) * κ' 0 0 = 0 := by
      have h := congrArg (eval ![0, 0, 0, 1, 0, 0, 1]) hP2
      simp only [A, B, P2, cs0, cs2, c810s3, map_add, map_sub, map_mul, map_neg, map_zero, eval_X,
        eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hk10', hk11'] at h
      linear_combination -h
    have hk00' : κ' 0 0 = 0 := by
      rcases hAB with hA | hB
      · exact (mul_eq_zero.mp (show A * κ' 0 0 = 0 by linear_combination e3b - e3a)).resolve_left hA
      · exact (mul_eq_zero.mp e3a).resolve_left hB
    have e4a : -κ 0 1 * κ' 0 1 = 0 := by
      have h := congrArg (eval ![0, 1, 0, 0, 0, 1, 0]) hP1
      simp only [P1, cs0, cs1, c810s3, map_add, map_sub, map_mul, map_neg, map_zero, eval_X,
        eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hk00', hk10',
        hk11'] at h
      linear_combination h
    have e4b : -κ 1 1 * κ' 0 1 = 0 := by
      have h := congrArg (eval ![0, 0, 1, 0, 0, 1, 0]) hP1
      simp only [P1, cs0, cs1, c810s3, map_add, map_sub, map_mul, map_neg, map_zero, eval_X,
        eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hk00', hk10',
        hk11'] at h
      linear_combination h
    have hk01' : κ' 0 1 = 0 := by
      rcases hne with h | h
      · exact (mul_eq_zero.mp e4a).resolve_left (neg_ne_zero.mpr h)
      · exact (mul_eq_zero.mp e4b).resolve_left (neg_ne_zero.mpr h)
    exact kp_zero hk00' hk01' hk10' hk11'
  · -- Case 2: c*p + κ00 + κ01 = 0 ∧ κ10 + κ11 = 0. Use division-free q3A5!
    push Not at hAB
    have hk00_eq : κ 0 0 = -c * p - κ 0 1 := by linear_combination hAB.1
    have hk10_eq : κ 1 0 = -κ 1 1 := by linear_combination hAB.2
    have hQ := q3A5_eq_zero hc hm hP
    by_cases hk11 : κ 1 1 ≠ 0
    · have e1 : -12 * κ 1 1 ^ 3 * κ' 0 0 = 0 := by
        have h := diff3_zero (q3A5 c p κ κ' 3 0 1 0 0) (hQ 3 0 1 0 0)
        simp only [q3A5, tA5, nA5, s18bilV, t48upv, t48wv, upLow, lowerVecVal, hk00_eq, hk10_eq,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linear_combination h
      have hk00' : κ' 0 0 = 0 :=
        (mul_eq_zero.mp e1).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hk11))
      have e2 : 96 * κ 1 1 ^ 3 * (κ' 0 1 + κ' 1 1) = 0 := by
        have h := diff4_zero (fun w ↦ (q3A5 c p κ κ' 3 0 1 1 0 w +
          q3A5 c p κ κ' 3 0 (-1) 1 0 w) - 2 * q3A5 c p κ κ' 3 0 0 1 0 w)
          (fun w ↦ by rw [hQ, hQ, hQ]; ring)
        simp only [q3A5, tA5, nA5, s18bilV, t48upv, t48wv, upLow, lowerVecVal, hk00_eq, hk10_eq,
          hk00', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linear_combination h
      have h11' : κ' 1 1 = -κ' 0 1 := by
        have := (mul_eq_zero.mp e2).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hk11))
        linear_combination this
      have e3 : -48 * κ 1 1 ^ 3 * κ' 1 0 = 0 := by
        have h := diff3_zero (q3A5 c p κ κ' 3 0 0 1 0) (hQ 3 0 0 1 0)
        simp only [q3A5, tA5, nA5, s18bilV, t48upv, t48wv, upLow, lowerVecVal, hk00_eq, hk10_eq,
          hk00', h11', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linear_combination h
      have hk10' : κ' 1 0 = 0 :=
        (mul_eq_zero.mp e3).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hk11))
      have e4a : -192 * κ 1 1 * (κ 0 1 + κ 1 1) ^ 2 * κ' 0 1 = 0 := by
        have h := diff4_zero (fun w ↦ (q3A5 c p κ κ' 3 0 1 0 1 w -
          q3A5 c p κ κ' 3 0 (-1) 0 1 w) - 2 * q3A5 c p κ κ' 3 0 1 0 0 w)
          (fun w ↦ by rw [hQ, hQ, hQ]; ring)
        simp only [q3A5, tA5, nA5, s18bilV, t48upv, t48wv, upLow, lowerVecVal, hk00_eq, hk10_eq,
          hk00', hk10', h11', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linear_combination h
      have e4b : -192 * κ 0 1 ^ 2 * κ 1 1 * κ' 0 1 = 0 := by
        have h := diff4_zero (fun w ↦ (q3A5 c p κ κ' 3 1 1 0 0 w +
          q3A5 c p κ κ' 3 (-1) 1 0 0 w) - 2 * q3A5 c p κ κ' 3 0 1 0 0 w)
          (fun w ↦ by rw [hQ, hQ, hQ]; ring)
        simp only [q3A5, tA5, nA5, s18bilV, t48upv, t48wv, upLow, lowerVecVal, hk00_eq, hk10_eq,
          hk00', hk10', h11', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linear_combination h
      have hk01' : κ' 0 1 = 0 := by
        by_cases hs : κ 0 1 + κ 1 1 ≠ 0
        · exact (mul_eq_zero.mp e4a).resolve_left
            (mul_ne_zero (mul_ne_zero (by norm_num) hk11) (pow_ne_zero 2 hs))
        · push Not at hs
          have hk01 : κ 0 1 ≠ 0 := fun h0 ↦ hk11 (by linear_combination hs - h0)
          exact (mul_eq_zero.mp e4b).resolve_left
            (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hk01)) hk11)
      have hk11' : κ' 1 1 = 0 := by rw [h11', hk01', neg_zero]
      exact kp_zero hk00' hk01' hk10' hk11'
    · push Not at hk11
      have hk01 : κ 0 1 ≠ 0 := hne.resolve_right (not_not.mpr hk11)
      have hk10_0 : κ 1 0 = 0 := by rw [hk10_eq, hk11, neg_zero]
      have e1 : 48 * κ 0 1 ^ 3 * (κ' 0 0 + κ' 0 1 + κ' 1 0 + κ' 1 1) = 0 := by
        have h := diff3_zero (q3A5 c p κ κ' 2 0 0 0 1) (hQ 2 0 0 0 1)
        simp only [q3A5, tA5, nA5, s18bilV, t48upv, t48wv, upLow, lowerVecVal, hk00_eq, hk10_0,
          hk11, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linear_combination h
      have e2 : 12 * κ 0 1 ^ 3 * (2 * κ' 0 0 + 3 * κ' 0 1 + 2 * κ' 1 0 + 2 * κ' 1 1) = 0 := by
        have h := diff3_zero (q3A5 c p κ κ' 1 0 0 0 1) (hQ 1 0 0 0 1)
        simp only [q3A5, tA5, nA5, s18bilV, t48upv, t48wv, upLow, lowerVecVal, hk00_eq, hk10_0,
          hk11, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linear_combination h
      have hsum' : κ' 0 0 + κ' 0 1 + κ' 1 0 + κ' 1 1 = 0 :=
        (mul_eq_zero.mp e1).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hk01))
      have hk01' : κ' 0 1 = 0 := by
        have := (mul_eq_zero.mp e2).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hk01))
        linear_combination this - 2 * hsum'
      have h11' : κ' 1 1 = -κ' 0 0 - κ' 1 0 := by linear_combination hsum' - hk01'
      have e3 : -16 * κ 0 1 ^ 3 * κ' 0 0 = 0 := by
        have h := diff2_zero (q3A5 c p κ κ' 2 0 0 0 1) (hQ 2 0 0 0 1)
        simp only [q3A5, tA5, nA5, s18bilV, t48upv, t48wv, upLow, lowerVecVal, hk00_eq, hk10_0,
          hk11, hk01', h11', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linear_combination h
      have hk00' : κ' 0 0 = 0 :=
        (mul_eq_zero.mp e3).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hk01))
      have h11'' : κ' 1 1 = -κ' 1 0 := by rw [h11', hk00']; ring
      have e4 : 32 * κ 0 1 ^ 3 * κ' 1 0 = 0 := by
        have h := diff2_zero (fun w ↦ (q3A5 c p κ κ' 1 0 0 1 1 w -
          q3A5 c p κ κ' 1 0 0 (-1) 1 w) - 2 * q3A5 c p κ κ' 1 0 0 1 0 w)
          (fun w ↦ by rw [hQ, hQ, hQ]; ring)
        simp only [q3A5, tA5, nA5, s18bilV, t48upv, t48wv, upLow, lowerVecVal, hk00_eq, hk10_0,
          hk11, hk00', hk01', h11'', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at h
        linear_combination h
      have hk10' : κ' 1 0 = 0 :=
        (mul_eq_zero.mp e4).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hk01))
      have hk11' : κ' 1 1 = 0 := by rw [h11'', hk10', neg_zero]
      exact kp_zero hk00' hk01' hk10' hk11'

end PatA5

/-! ## Part 3: Reversal `rev3` on `PolarCons` and all five `{6}` patterns -/

section Pat6Reversal

private theorem boolVec_comp_rev3' (S : Finset (Fin 8)) :
    (fun i ↦ boolVec (K := K) S (rev3 i)) = boolVec (S.map rev3.toEmbedding) := by
  funext i
  have hsym : rev3.symm i = rev3 i := rfl
  by_cases h : rev3 i ∈ S
  · have h' : i ∈ S.map rev3.toEmbedding := by
      rw [Finset.mem_map]; exact ⟨rev3 i, h, rev3.left_inv i⟩
    simp [boolVec, h, h', hsym]
  · have h' : i ∉ S.map rev3.toEmbedding := by
      rw [Finset.mem_map]; rintro ⟨x, hx, hxi⟩
      have : rev3 i = x := by rw [← hxi]; exact rev3.left_inv x
      exact h (this ▸ hx)
    simp [boolVec, h, h', hsym]

private theorem tab_rename_rev3' (P : MvPolynomial (Fin 8) K) (S : Finset (Fin 8)) :
    tab (rename (rev3 : Fin 8 → Fin 8) P) S = tab P (S.map rev3.toEmbedding) := by
  rw [tab, tab, eval_rename, show (boolVec (K := K) S ∘ (rev3 : Fin 8 → Fin 8)) =
    boolVec (S.map rev3.toEmbedding) from boolVec_comp_rev3' S]

private theorem homogV_rev3' (V : Finset (Fin 8) → K) (n d : Fin 8 → MvPolynomial (Fin 11) K) :
    homogV (fun S ↦ V (S.map rev3.toEmbedding)) (fun j ↦ n (rev3 j)) (fun j ↦ d (rev3 j)) =
      homogV V n d := by
  unfold homogV
  refine Finset.sum_equiv (Equiv.finsetCongr rev3) (fun _ ↦ by simp) fun S _ ↦ ?_
  have hS : (Equiv.finsetCongr rev3) S = S.map rev3.toEmbedding := rfl
  rw [hS]; congr 1
  have h1 : (∏ j ∈ S, n (rev3 j)) = ∏ j ∈ S.map rev3.toEmbedding, n j := by
    rw [Finset.prod_map]; rfl
  have h2 : (∏ j ∈ Sᶜ, (d (rev3 j) - n (rev3 j))) =
      ∏ j ∈ (S.map rev3.toEmbedding)ᶜ, (d j - n j) := by
    refine Finset.prod_equiv rev3 (fun x ↦ ?_) (fun x _ ↦ rfl)
    simp only [Finset.mem_compl, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro hx ⟨y, hy, hyx⟩; exact hx (by rw [← rev3.injective hyx]; exact hy)
    · intro hx h; exact hx ⟨x, h, rfl⟩
  rw [h1, h2]

private theorem rename_homogV' (σ : Fin 11 → Fin 11) (V : Finset (Fin 8) → K)
    (n d : Fin 8 → MvPolynomial (Fin 11) K) :
    rename σ (homogV V n d) = homogV V (fun j ↦ rename σ (n j)) (fun j ↦ rename σ (d j)) := by
  simp only [homogV, map_sum, map_mul, rename_C, map_prod, map_sub]

private theorem rename_rev11_lowerVecV' (c : MvPolynomial (Fin 11) K) (ℓ : Fin 4) (j : Fin 8) :
    rename (rev11 : Fin 11 → Fin 11) (lowerVecV c (rev4 ℓ) (rev3 j)) =
      lowerVecV (rename (rev11 : Fin 11 → Fin 11) c) ℓ j := by
  fin_cases ℓ <;> fin_cases j <;> simp [lowerVecV, rev11, rev4, rev3]

private theorem rename_rev11_lowerBV' (P : MvPolynomial (Fin 8) K) (ℓ : Fin 4) :
    rename (rev11 : Fin 11 → Fin 11) (lowerBV (tab P) (rev4 ℓ)) =
      lowerBV (tab (rename (rev3 : Fin 8 → Fin 8) P)) ℓ := by
  rw [lowerBV, rename_homogV', lowerBV, ← homogV_rev3' (tab P)]
  have htab : (fun S ↦ tab P (S.map rev3.toEmbedding)) = tab (rename (rev3 : Fin 8 → Fin 8) P) :=
    funext fun S ↦ (tab_rename_rev3' P S).symm
  rw [htab]; congr 1
  · funext j; simpa using rename_rev11_lowerVecV' (0 : MvPolynomial (Fin 11) K) ℓ j
  · funext j; simpa using rename_rev11_lowerVecV' (1 : MvPolynomial (Fin 11) K) ℓ j

private theorem rename_rev11_lowerAV' (P : MvPolynomial (Fin 8) K) (ℓ : Fin 4) :
    rename (rev11 : Fin 11 → Fin 11) (lowerAV (tab P) (rev4 ℓ)) =
      lowerAV (tab (rename (rev3 : Fin 8 → Fin 8) P)) ℓ := by
  simp only [lowerAV, map_sub]
  rw [rename_rev11_lowerBV']; congr 1
  rw [rename_homogV', ← homogV_rev3' (tab P)]
  have htab : (fun S ↦ tab P (S.map rev3.toEmbedding)) = tab (rename (rev3 : Fin 8 → Fin 8) P) :=
    funext fun S ↦ (tab_rename_rev3' P S).symm
  rw [htab]; congr 1
  · funext j; simpa using rename_rev11_lowerVecV' (1 : MvPolynomial (Fin 11) K) ℓ j
  · funext j; simpa using rename_rev11_lowerVecV' (1 : MvPolynomial (Fin 11) K) ℓ j

private theorem rename_rev11_upperNV' (P : MvPolynomial (Fin 8) K) (c : MvPolynomial (Fin 11) K)
    (i : Fin 4) (j : Fin 8) :
    rename (rev11 : Fin 11 → Fin 11) (upperNV (tab P) c (rev4 i) (rev3 j)) =
      upperNV (tab (rename (rev3 : Fin 8 → Fin 8) P)) (rename (rev11 : Fin 11 → Fin 11) c) i j := by
  have hB0 := rename_rev11_lowerBV' P 0; have hB1 := rename_rev11_lowerBV' P 1
  have hB2 := rename_rev11_lowerBV' P 2; have hB3 := rename_rev11_lowerBV' P 3
  simp only [rev11, rev4, rev3, Equiv.coe_fn_mk, Matrix.cons_val] at hB0 hB1 hB2 hB3
  fin_cases i <;> fin_cases j <;> simp [upperNV, rev11, rev4, rev3, hB0, hB1, hB2, hB3]

private theorem rename_rev11_upperDV' (P : MvPolynomial (Fin 8) K) (c : MvPolynomial (Fin 11) K)
    (i : Fin 4) (j : Fin 8) :
    rename (rev11 : Fin 11 → Fin 11) (upperDV (tab P) c (rev4 i) (rev3 j)) =
      upperDV (tab (rename (rev3 : Fin 8 → Fin 8) P)) (rename (rev11 : Fin 11 → Fin 11) c) i j := by
  have hA0 := rename_rev11_lowerAV' P 0; have hA1 := rename_rev11_lowerAV' P 1
  have hA2 := rename_rev11_lowerAV' P 2; have hA3 := rename_rev11_lowerAV' P 3
  simp only [rev11, rev4, rev3, Equiv.coe_fn_mk, Matrix.cons_val] at hA0 hA1 hA2 hA3
  fin_cases i <;> fin_cases j <;> simp [upperDV, rev11, rev4, rev3, hA0, hA1, hA2, hA3]

private theorem rename_rev11_upperBV2' (P Q : MvPolynomial (Fin 8) K) (i : Fin 4) :
    rename (rev11 : Fin 11 → Fin 11) (upperBV2 (tab P) (tab Q) (rev4 i)) =
      upperBV2 (tab (rename (rev3 : Fin 8 → Fin 8) P))
        (tab (rename (rev3 : Fin 8 → Fin 8) Q)) i := by
  rw [upperBV2, rename_homogV', upperBV2, ← homogV_rev3' (tab Q)]
  have htab : (fun S ↦ tab Q (S.map rev3.toEmbedding)) = tab (rename (rev3 : Fin 8 → Fin 8) Q) :=
    funext fun S ↦ (tab_rename_rev3' Q S).symm
  rw [htab]; congr 1
  · funext j; simpa using rename_rev11_upperNV' P 0 i j
  · funext j; simpa using rename_rev11_upperDV' P 1 i j

private theorem rename_rev11_upperAV2' (P Q : MvPolynomial (Fin 8) K) (i : Fin 4) :
    rename (rev11 : Fin 11 → Fin 11) (upperAV2 (tab P) (tab Q) (rev4 i)) =
      upperAV2 (tab (rename (rev3 : Fin 8 → Fin 8) P))
        (tab (rename (rev3 : Fin 8 → Fin 8) Q)) i := by
  rw [upperAV2, rename_homogV', upperAV2, ← homogV_rev3' (tab Q)]
  have htab : (fun S ↦ tab Q (S.map rev3.toEmbedding)) = tab (rename (rev3 : Fin 8 → Fin 8) Q) :=
    funext fun S ↦ (tab_rename_rev3' Q S).symm
  rw [htab]; congr 1
  · funext j; simpa using rename_rev11_upperNV' P 1 i j
  · funext j; simpa using rename_rev11_upperDV' P 0 i j

/-- `PolarCons` is preserved by `rev3` whenever `upperBV2 (tab P) (tab U0) 0 ≠ 0`. -/
theorem polarCons_rev3 {P U0 U1 : MvPolynomial (Fin 8) K} (h : PolarCons P U0 U1)
    (hB0 : upperBV2 (tab P) (tab U0) 0 ≠ 0) :
    PolarCons (rename (rev3 : Fin 8 → Fin 8) P) (rename (rev3 : Fin 8 → Fin 8) U0)
      (rename (rev3 : Fin 8 → Fin 8) U1) := by
  intro j
  rw [← rename_rev11_upperBV2', ← rename_rev11_upperAV2', ← rename_rev11_upperBV2',
    ← rename_rev11_upperAV2', ← map_mul, ← map_mul, ← map_sub]
  have hall : upperBV2 (tab P) (tab U0) (rev4 0) * upperAV2 (tab P) (tab U1) (rev4 j) -
      upperBV2 (tab P) (tab U0) (rev4 j) * upperAV2 (tab P) (tab U1) (rev4 0) = 0 := by
    have hi := h (rev4 0)
    have hj := h (rev4 j)
    have hmul : upperBV2 (tab P) (tab U0) 0 *
        (upperBV2 (tab P) (tab U0) (rev4 0) * upperAV2 (tab P) (tab U1) (rev4 j) -
          upperBV2 (tab P) (tab U0) (rev4 j) * upperAV2 (tab P) (tab U1) (rev4 0)) = 0 := by
      linear_combination upperBV2 (tab P) (tab U0) (rev4 0) * hj -
        upperBV2 (tab P) (tab U0) (rev4 j) * hi
    exact (mul_eq_zero.mp hmul).resolve_left hB0
  rw [hall, map_zero]

/-- Reversed slope vector `l ↦ (-l₀ - l₁, l₁, -l₂ - l₃, l₃)`. -/
def revL (l : Fin 4 → K) : Fin 4 → K := ![-l 0 - l 1, l 1, -l 2 - l 3, l 3]

/-- Reversed `κ` matrix under `rev3` for `bRule l ![0, p, 0] κ`. -/
def revK (l : Fin 4 → K) (p : K) (κ : Fin 2 → Fin 2 → K) : Fin 2 → Fin 2 → K :=
  ![![κ 0 0 + κ 0 1 + κ 1 0 + κ 1 1 + (l 2 + l 3) * p, -κ 0 1 - κ 1 1 - l 3 * p],
    ![-κ 1 0 - κ 1 1, κ 1 1]]

/-- Reversed `J` matrix under `rev3` for `aForm μ p J`. -/
def revJ (μ : Fin 4 → K) (J : Fin 2 → Fin 2 → K) : Fin 2 → Fin 2 → K :=
  ![![J 0 0 + J 0 1 + J 1 0 + J 1 1 - μ 0 - μ 1, -J 0 1 - J 1 1],
    ![-J 1 0 - J 1 1 + μ 1, J 1 1]]

private theorem rename_rev3_lamF (l : Fin 4 → K) :
    rename (rev3 : Fin 8 → Fin 8) (lamF l) = lamF (revL l) := by
  simp only [lamF, rev3, revL, map_add, map_sub, map_mul, map_neg, rename_C, rename_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Equiv.coe_fn_mk]
  ring

private theorem rename_rev3_bRule (l : Fin 4 → K) (p : K) (κ : Fin 2 → Fin 2 → K) :
    rename (rev3 : Fin 8 → Fin 8) (bRule l ![0, p, 0] κ) =
      bRule (revL l) ![0, p, 0] (revK l p κ) := by
  simp only [bRule, rev3, revL, revK, map_add, map_sub, map_mul, map_neg, rename_C, rename_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Equiv.coe_fn_mk,
    map_zero, zero_mul, mul_zero, sub_zero, zero_sub, add_zero, zero_add]
  ring

private theorem rename_rev3_bil (κ' : Fin 2 → Fin 2 → K) :
    rename (rev3 : Fin 8 → Fin 8) (bil κ') = bil (revMat κ') := by
  simp only [bil, linD, rev3, revMat, map_add, map_sub, map_mul, map_neg, rename_C, rename_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Equiv.coe_fn_mk]
  ring

private theorem rename_rev3_aForm (μ : Fin 4 → K) (p : K) (J : Fin 2 → Fin 2 → K) :
    rename (rev3 : Fin 8 → Fin 8) (aForm μ p J) = aForm (revL μ) p (revJ μ J) := by
  simp only [aForm, lamF, bil, linD, rev3, revL, revJ, map_add, map_sub, map_mul, map_neg,
    rename_C, rename_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Equiv.coe_fn_mk]
  ring

private theorem typeL_of_rev3 {l : Fin 4 → K} {p : K} {κ : Fin 2 → Fin 2 → K}
    (h : TypeL (revL l) ![0, p, 0] (revK l p κ)) : TypeL l ![0, p, 0] κ := by
  obtain ⟨u, hu_deg, hu_eq⟩ := h
  refine ⟨rename (rev3 : Fin 8 → Fin 8) u, totalDegree_rename_le _ u |>.trans hu_deg, ?_⟩
  have hid : ((rev3 : Fin 8 → Fin 8) ∘ (rev3 : Fin 8 → Fin 8)) = id := funext rev3.left_inv
  have h1 := congrArg (rename (rev3 : Fin 8 → Fin 8)) hu_eq
  rw [← rename_rev3_bRule, rename_rename, hid, rename_id_apply, map_mul,
    ← rename_rev3_lamF, rename_rename, hid, rename_id_apply] at h1
  exact h1

private theorem lowB_bRule_eq (l : Fin 4 → K) (p : K) (κ : Fin 2 → Fin 2 → K)
    (w : Fin 11 → K) (ℓ : Fin 4) :
    lowB (evalP (bRule l ![0, p, 0] κ)) w ℓ = -t48SV l ![0, p, 0] κ (lowerVecVal w 0 ℓ) := by
  fin_cases ℓ <;> simp [lowB, evalP, bRule, t48SV, t48linV, lowerVecVal] <;> ring

/-- Cleared polynomial formula for `upperBV2 (tab (bRule l ![0, p, 0] κ)) (tab (bil κ')) 0`:
when `upperBV2 = 0` and `l 3 = -l 2, l 2 ≠ 0`, `s18Bh` vanishes at EVERY `z : Fin 11 → K`. -/
private theorem s18Bh_eq_zero_of_upperBV2 [CharZero K] {l : Fin 4 → K} {p : K}
    {κ κ' : Fin 2 → Fin 2 → K} (hl2 : l 2 ≠ 0) (hl3 : l 3 = -l 2)
    (hB0 : upperBV2 (tab (bRule l ![0, p, 0] κ)) (tab (bil κ')) 0 = 0) (z : Fin 11 → K) :
    s18Bh κ' (z 5) (z 6) (z 7)
      (t48SV l ![0, p, 0] κ (lowerVecVal z 0 0))
      (t48SV l ![0, p, 0] κ (lowerVecVal z 0 1))
      (t48SV l ![0, p, 0] κ (lowerVecVal z 0 2))
      (t48linV l (lowerVecVal z 0 0))
      (t48linV l (lowerVecVal z 0 1))
      (t48linV l (lowerVecVal z 0 2)) = 0 := by
  let xV : Fin 11 → MvPolynomial (Fin 11) K := X
  set D0 : MvPolynomial (Fin 11) K := t48linV (C ∘ l) (lowerVecVal xV 0 0)
  set D1 : MvPolynomial (Fin 11) K := t48linV (C ∘ l) (lowerVecVal xV 0 1)
  set D2 : MvPolynomial (Fin 11) K := t48linV (C ∘ l) (lowerVecVal xV 0 2)
  set N0 : MvPolynomial (Fin 11) K :=
    t48SV (C ∘ l) (C ∘ ![0, p, 0]) (fun a b ↦ C (κ a b)) (lowerVecVal xV 0 0)
  set N1 : MvPolynomial (Fin 11) K :=
    t48SV (C ∘ l) (C ∘ ![0, p, 0]) (fun a b ↦ C (κ a b)) (lowerVecVal xV 0 1)
  set N2 : MvPolynomial (Fin 11) K :=
    t48SV (C ∘ l) (C ∘ ![0, p, 0]) (fun a b ↦ C (κ a b)) (lowerVecVal xV 0 2)
  set P : MvPolynomial (Fin 11) K :=
    s18Bh (fun a b ↦ C (κ' a b)) (X 5) (X 6) (X 7) N0 N1 N2 D0 D1 D2
  have hD_ne : D0 * D1 * D2 ≠ 0 := by
    intro h0
    have ev := congrArg (eval ![0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0]) h0
    simp only [D0, D1, D2, xV, t48linV, lowerVecVal, hl3, Function.comp_apply, map_mul, map_add,
      map_sub, map_neg, map_zero, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at ev
    have : 2 * l 2 ^ 3 = 0 := by linear_combination ev
    exact mul_ne_zero two_ne_zero (pow_ne_zero 3 hl2) this
  have hP0 : P = 0 := by
    refine mvPoly_eq_zero_of_open hD_ne fun w hw ↦ ?_
    simp only [map_mul, ne_eq, mul_eq_zero, not_or] at hw
    obtain ⟨⟨hd0, hd1⟩, hd2⟩ := hw
    have hd_ev : ∀ k : Fin 3,
        t48linV l (lowerVecVal w 0 (upLow 0 k)) ≠ 0 := by
      intro k; fin_cases k
      · simpa [D0, xV, t48linV, lowerVecVal, upLow] using hd0
      · simpa [D1, xV, t48linV, lowerVecVal, upLow] using hd1
      · simpa [D2, xV, t48linV, lowerVecVal, upLow] using hd2
    have hlow : ∀ k : Fin 3,
        lowA (evalP (bRule l ![0, p, 0] κ)) w (upLow 0 k) ≠ 0 := by
      intro k; rw [t48lowA_bRule]; exact hd_ev k
    have hev0 := congrArg (eval w) hB0
    rw [map_zero] at hev0
    have eB := t48eval_upperBV2 (evalP (bRule l ![0, p, 0] κ)) (evalP (bil κ')) w 0
    simp only [show (fun S ↦ evalP (bRule l ![0, p, 0] κ) (boolVec S)) =
        tab (bRule l ![0, p, 0] κ) from rfl,
      show (fun S ↦ evalP (bil κ') (boolVec S)) = tab (bil κ') from rfl] at eB
    rw [eB, upperBG2_eq (multiAffine_bRule l ![0, p, 0] κ) (s18multiAffine_bil κ') w 0 hlow] at hev0
    have hEq : eval w P = dProd (evalP (bRule l ![0, p, 0] κ)) w 0 *
        evalP (bil κ') (upVec (evalP (bRule l ![0, p, 0] κ)) w 0 0) := by
      have h0 := hd_ev 0; have h1 := hd_ev 1; have h2 := hd_ev 2
      simp only [upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
      have hD0 : eval w D0 = t48linV l (lowerVecVal w 0 0) := by
        simp [D0, xV, t48linV, lowerVecVal]
      have hD1 : eval w D1 = t48linV l (lowerVecVal w 0 1) := by
        simp [D1, xV, t48linV, lowerVecVal]
      have hD2 : eval w D2 = t48linV l (lowerVecVal w 0 2) := by
        simp [D2, xV, t48linV, lowerVecVal]
      have hN0 : eval w N0 = t48SV l ![0, p, 0] κ (lowerVecVal w 0 0) := by
        simp [N0, xV, t48SV, t48linV, lowerVecVal]
      have hN1 : eval w N1 = t48SV l ![0, p, 0] κ (lowerVecVal w 0 1) := by
        simp [N1, xV, t48SV, t48linV, lowerVecVal]
      have hN2 : eval w N2 = t48SV l ![0, p, 0] κ (lowerVecVal w 0 2) := by
        simp [N2, xV, t48SV, t48linV, lowerVecVal]
      simp only [P, s18Bh, dProd, upVec, sTop, t48lowA_bRule, lowB_bRule_eq, s18evalP_bil,
        s18bilV, upLow, neg_neg, map_add, map_sub, map_mul, eval_X, eval_C, hD0, hD1, hD2,
        hN0, hN1, hN2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [h0, h1, h2]
    rw [hEq, hev0]
  have hz := congrArg (eval z) hP0
  rw [map_zero] at hz
  have hD0 : eval z D0 = t48linV l (lowerVecVal z 0 0) := by simp [D0, xV, t48linV, lowerVecVal]
  have hD1 : eval z D1 = t48linV l (lowerVecVal z 0 1) := by simp [D1, xV, t48linV, lowerVecVal]
  have hD2 : eval z D2 = t48linV l (lowerVecVal z 0 2) := by simp [D2, xV, t48linV, lowerVecVal]
  have hN0 : eval z N0 = t48SV l ![0, p, 0] κ (lowerVecVal z 0 0) := by
    simp [N0, xV, t48SV, t48linV, lowerVecVal]
  have hN1 : eval z N1 = t48SV l ![0, p, 0] κ (lowerVecVal z 0 1) := by
    simp [N1, xV, t48SV, t48linV, lowerVecVal]
  have hN2 : eval z N2 = t48SV l ![0, p, 0] κ (lowerVecVal z 0 2) := by
    simp [N2, xV, t48SV, t48linV, lowerVecVal]
  simpa only [P, s18Bh, map_add, map_sub, map_mul, eval_X, eval_C, hD0, hD1, hD2, hN0, hN1,
    hN2] using hz

/-- If `l 3 = -l 2`, `l 2 ≠ 0`, and `upperBV2 (tab P) (tab (bil κ′)) 0 = 0`, then either `κ′ = 0`
or `κ 0 0 + κ 0 1 = 0 ∧ κ 1 0 + κ 1 1 = 0`. -/
private theorem upperBV2_zero_pat6_sum [CharZero K] {l : Fin 4 → K} {p : K}
    {κ κ' : Fin 2 → Fin 2 → K} (hl2 : l 2 ≠ 0) (hl3 : l 3 = -l 2)
    (hB0 : upperBV2 (tab (bRule l ![0, p, 0] κ)) (tab (bil κ')) 0 = 0) :
    κ' = 0 ∨ (κ 0 0 + κ 0 1 = 0 ∧ κ 1 0 + κ 1 1 = 0) := by
  by_cases hs : κ 0 0 + κ 0 1 = 0 ∧ κ 1 0 + κ 1 1 = 0
  · exact Or.inr hs
  left
  have hne : κ 0 0 + κ 0 1 ≠ 0 ∨ κ 1 0 + κ 1 1 ≠ 0 := by by_contra h; push Not at h; exact hs h
  have hB := s18Bh_eq_zero_of_upperBV2 hl2 hl3 hB0
  set bh : K → K → K → K → K → K → K := fun u1 u2 z5 z6 z8 z9 ↦
    s18Bh κ' z5 z6 0
      (t48SV l ![0, p, 0] κ (lowerVecVal ![0, u1, u2, 0, 0, z5, z6, 0, z8, z9, 0] 0 0))
      (t48SV l ![0, p, 0] κ (lowerVecVal ![0, u1, u2, 0, 0, z5, z6, 0, z8, z9, 0] 0 1))
      (t48SV l ![0, p, 0] κ (lowerVecVal ![0, u1, u2, 0, 0, z5, z6, 0, z8, z9, 0] 0 2))
      (t48linV l (lowerVecVal ![0, u1, u2, 0, 0, z5, z6, 0, z8, z9, 0] 0 0))
      (t48linV l (lowerVecVal ![0, u1, u2, 0, 0, z5, z6, 0, z8, z9, 0] 0 1))
      (t48linV l (lowerVecVal ![0, u1, u2, 0, 0, z5, z6, 0, z8, z9, 0] 0 2))
  have hbh : ∀ u1 u2 z5 z6 z8 z9, bh u1 u2 z5 z6 z8 z9 = 0 := fun u1 u2 z5 z6 z8 z9 ↦
    hB ![0, u1, u2, 0, 0, z5, z6, 0, z8, z9, 0]
  have hstep : ∀ (u1 u2 : K) (c_sum : K),
      c_sum = (κ 0 0 + κ 0 1) * u1 + (κ 1 0 + κ 1 1) * u2 → c_sum ≠ 0 → κ' = 0 := by
    intro u1 u2 c_sum hc_eq hc_ne
    have e8a : 12 * l 2 ^ 2 * c_sum * (2 * κ' 0 0 + κ' 1 0) = 0 := by
      have h := diff3_zero (fun t ↦ bh u1 u2 (2 * t) t 1 0 - bh u1 u2 (2 * t) t 0 0)
        (fun t ↦ by rw [hbh, hbh, sub_self])
      simp only [bh, s18Bh, t48SV, t48linV, lowerVecVal, hl3, hc_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h ⊢
      linear_combination h
    have e8b : 12 * l 2 ^ 2 * c_sum * (κ' 0 0 + 2 * κ' 1 0) = 0 := by
      have h := diff3_zero (fun t ↦ bh u1 u2 t (2 * t) 1 0 - bh u1 u2 t (2 * t) 0 0)
        (fun t ↦ by rw [hbh, hbh, sub_self])
      simp only [bh, s18Bh, t48SV, t48linV, lowerVecVal, hl3, hc_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h ⊢
      linear_combination h
    have e9a : 6 * l 2 ^ 2 * c_sum * (2 * κ' 0 1 + κ' 1 1) = 0 := by
      have h := diff3_zero (fun t ↦ bh u1 u2 (2 * t) t 0 1 - bh u1 u2 (2 * t) t 0 0)
        (fun t ↦ by rw [hbh, hbh, sub_self])
      simp only [bh, s18Bh, t48SV, t48linV, lowerVecVal, hl3, hc_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h ⊢
      linear_combination h
    have e9b : -12 * l 2 ^ 2 * c_sum * (κ' 0 1 + 2 * κ' 1 1) = 0 := by
      have h := diff3_zero (fun t ↦ bh u1 u2 t (2 * t) 0 1 - bh u1 u2 t (2 * t) 0 0)
        (fun t ↦ by rw [hbh, hbh, sub_self])
      simp only [bh, s18Bh, t48SV, t48linV, lowerVecVal, hl3, hc_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h ⊢
      linear_combination h
    have hd1 : 12 * l 2 ^ 2 * c_sum ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hl2)) hc_ne
    have hd2 : 6 * l 2 ^ 2 * c_sum ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hl2)) hc_ne
    have r1 := (mul_eq_zero.mp e8a).resolve_left hd1
    have r2 := (mul_eq_zero.mp e8b).resolve_left hd1
    have r3 := (mul_eq_zero.mp e9a).resolve_left hd2
    have r4 : κ' 0 1 + 2 * κ' 1 1 = 0 :=
      (mul_eq_zero.mp (show (-12 * l 2 ^ 2 * c_sum) * (κ' 0 1 + 2 * κ' 1 1) = 0 by
        linear_combination e9b)).resolve_left (fun h ↦ hd1 (by linear_combination -h))
    have h00 : κ' 0 0 = 0 := by
      have : (3 : K) * κ' 0 0 = 0 := by linear_combination 2 * r1 - r2
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    have h10 : κ' 1 0 = 0 := by linear_combination r1 - 2 * h00
    have h01 : κ' 0 1 = 0 := by
      have : (3 : K) * κ' 0 1 = 0 := by linear_combination 2 * r3 - r4
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    have h11 : κ' 1 1 = 0 := by linear_combination r3 - 2 * h01
    exact kp_zero h00 h01 h10 h11
  rcases hne with h | h
  · exact hstep 1 0 (κ 0 0 + κ 0 1) (by ring) h
  · exact hstep 0 1 (κ 1 0 + κ 1 1) (by ring) h

/-- Pattern `{1,2,3,6}` (both constant and Möbius) via `rev3` to `firstPairA4`. -/
private theorem firstPairA6_any [CharZero K] {p : K} {l μ : Fin 4 → K}
    {κ κ' J : Fin 2 → Fin 2 → K} (h0 : l 0 = 0) (h1 : l 1 = 0) (h23 : l 2 + l 3 = 0)
    (hμ0 : μ 0 = 0) (hμ1 : μ 1 = 0) (h2 : Pat2 l μ)
    (hP : PolarCons (bRule l ![0, p, 0] κ) (bil κ') (X 7 * aForm μ p J)) :
    κ' = 0 ∨ TypeL l ![0, p, 0] κ := by
  have hl3 : l 3 = -l 2 := by linear_combination h23
  have hm3 : μ 3 = -μ 2 := by linear_combination h2.2.2.1.mp h23
  have hl2 : l 2 ≠ 0 := fun hz ↦ h2.2.2.2.1.elim (· hz) (fun h' ↦ h' (by rw [hl3, hz, neg_zero]))
  have hm2 : μ 2 ≠ 0 := fun hz ↦ hl2 (h2.1.mpr hz)
  by_cases hB0 : upperBV2 (tab (bRule l ![0, p, 0] κ)) (tab (bil κ')) 0 = 0
  · rcases upperBV2_zero_pat6_sum hl2 hl3 hB0 with hkp | hs
    · exact Or.inl hkp
    · right
      exact s18typeLm_A h0 h1 hl2 ⟨by rw [hl3]; linear_combination -l 2 * hs.1,
        by rw [hl3]; linear_combination -l 2 * hs.2⟩
  · have hrev := polarCons_rev3 hP hB0
    rw [rename_rev3_bRule, rename_rev3_bil, map_mul, rename_X, rename_rev3_aForm] at hrev
    have hX7 : X (rev3 7) = (X 7 : MvPolynomial (Fin 8) K) := rfl
    rw [hX7] at hrev
    have hrevL_l : revL l = ![0, 0, 0, -l 2] := by
      funext i; fin_cases i <;> simp [revL, h0, h1, hl3]
    have hrevL_μ : revL μ = ![0, 0, 0, -μ 2] := by
      funext i; fin_cases i <;> simp [revL, hμ0, hμ1, hm3]
    rw [hrevL_l, hrevL_μ] at hrev
    rcases firstPairA4 (neg_ne_zero.mpr hl2) (neg_ne_zero.mpr hm2) hrev with hkp | hL4
    · exact Or.inl ((revMat_eq_zero_iff κ').mp hkp)
    · rw [← hrevL_l] at hL4
      exact Or.inr (typeL_of_rev3 hL4)

/-- **O2F-86a, pattern `{1,2,3,4}`.** -/
theorem firstPairConstA4 [CharZero K] : FirstPairConstA4 (K := K) := by
  intro l μ κ κ' J h0 h1 h2 h1c h2p hP
  obtain ⟨hm0, hm1⟩ := h1c ⟨h0, h1⟩
  have hm2 : μ 2 = 0 := h2p.1.mp h2
  have hl3 : l 3 ≠ 0 := h2p.2.2.2.1.resolve_left (not_not.mpr h2)
  have hm3 : μ 3 ≠ 0 := h2p.2.2.2.2.resolve_left (not_not.mpr hm2)
  have hl : l = ![0, 0, 0, l 3] := by funext i; fin_cases i <;> simp [h0, h1, h2]
  have hμ : μ = ![0, 0, 0, μ 3] := by funext i; fin_cases i <;> simp [hm0, hm1, hm2]
  rw [hl, hμ] at hP; rw [hl]
  exact firstPairA4 hl3 hm3 hP

/-- **O2F-86a, pattern `{1,2,3,5}`.** -/
theorem firstPairConstA5 [CharZero K] : FirstPairConstA5 (K := K) := by
  intro l μ κ κ' J h0 h1 h3 h1c h2p hP
  obtain ⟨hm0, hm1⟩ := h1c ⟨h0, h1⟩
  have hm3 : μ 3 = 0 := h2p.2.1.mp h3
  have hl2 : l 2 ≠ 0 := h2p.2.2.2.1.resolve_right (not_not.mpr h3)
  have hm2 : μ 2 ≠ 0 := h2p.2.2.2.2.resolve_right (not_not.mpr hm3)
  have hl : l = ![0, 0, l 2, 0] := by funext i; fin_cases i <;> simp [h0, h1, h3]
  have hμ : μ = ![0, 0, μ 2, 0] := by funext i; fin_cases i <;> simp [hm0, hm1, hm3]
  rw [hl, hμ] at hP; rw [hl]
  exact firstPairA5 hl2 hm2 hP

/-- **O2F-86a, pattern `{1,2,3,6}`.** -/
theorem firstPairConstA6 [CharZero K] : FirstPairConstA6 (K := K) := by
  intro l μ κ κ' J h0 h1 h23 h1c h2p hP
  obtain ⟨hm0, hm1⟩ := h1c ⟨h0, h1⟩
  exact firstPairA6_any h0 h1 h23 hm0 hm1 h2p hP

/-- **O2F-86a (closed)**: full `FirstPairConst` for all 20 constant-exit patterns. -/
theorem firstPairConst [CharZero K] : FirstPairConst (K := K) :=
  firstPairConst_of firstPairConstA4 firstPairConstA5 firstPairConstA6

/-- **O2F-86b, pattern `{1,2,3,4}`.** -/
theorem firstPairMobA4 [CharZero K] : FirstPairMobA4 (K := K) := by
  intro p l μ κ κ' J _ h0 h1 h2 h1p h2p hP
  have hm0 : μ 0 = 0 := h1p.1.mp h0
  have hm1 : μ 1 = 0 := h1p.2.1.mp h1
  have hm2 : μ 2 = 0 := h2p.1.mp h2
  have hl3 : l 3 ≠ 0 := h2p.2.2.2.1.resolve_left (not_not.mpr h2)
  have hm3 : μ 3 ≠ 0 := h2p.2.2.2.2.resolve_left (not_not.mpr hm2)
  have hl : l = ![0, 0, 0, l 3] := by funext i; fin_cases i <;> simp [h0, h1, h2]
  have hμ : μ = ![0, 0, 0, μ 3] := by funext i; fin_cases i <;> simp [hm0, hm1, hm2]
  rw [hl, hμ] at hP; rw [hl]
  exact firstPairA4 hl3 hm3 hP

/-- **O2F-86b, pattern `{1,2,3,5}`.** -/
theorem firstPairMobA5 [CharZero K] : FirstPairMobA5 (K := K) := by
  intro p l μ κ κ' J _ h0 h1 h3 h1p h2p hP
  have hm0 : μ 0 = 0 := h1p.1.mp h0
  have hm1 : μ 1 = 0 := h1p.2.1.mp h1
  have hm3 : μ 3 = 0 := h2p.2.1.mp h3
  have hl2 : l 2 ≠ 0 := h2p.2.2.2.1.resolve_right (not_not.mpr h3)
  have hm2 : μ 2 ≠ 0 := h2p.2.2.2.2.resolve_right (not_not.mpr hm3)
  have hl : l = ![0, 0, l 2, 0] := by funext i; fin_cases i <;> simp [h0, h1, h3]
  have hμ : μ = ![0, 0, μ 2, 0] := by funext i; fin_cases i <;> simp [hm0, hm1, hm3]
  rw [hl, hμ] at hP; rw [hl]
  exact firstPairA5 hl2 hm2 hP

/-- **O2F-86b, pattern `{1,2,3,6}`.** -/
theorem firstPairMobA6 [CharZero K] : FirstPairMobA6 (K := K) := by
  intro p l μ κ κ' J _ h0 h1 h23 h1p h2p hP
  exact firstPairA6_any h0 h1 h23 (h1p.1.mp h0) (h1p.2.1.mp h1) h2p hP

/-- Helper for `N6`, `26`, `36` when `upperBV2 0 = 0` and `κ 0 1 = -κ 0 0, κ 1 1 = -κ 1 0`. -/
private def bhZero6 (l : Fin 4 → K) (p : K) (κ κ' : Fin 2 → Fin 2 → K)
    (z1 z2 z3 z4 z5 z6 : K) : K :=
  s18Bh κ' z5 z6 0
    (t48SV l ![0, p, 0] κ (lowerVecVal ![0, z1, z2, z3, z4, z5, z6, 0, 0, 0, 0] 0 0))
    (t48SV l ![0, p, 0] κ (lowerVecVal ![0, z1, z2, z3, z4, z5, z6, 0, 0, 0, 0] 0 1))
    (t48SV l ![0, p, 0] κ (lowerVecVal ![0, z1, z2, z3, z4, z5, z6, 0, 0, 0, 0] 0 2))
    (t48linV l (lowerVecVal ![0, z1, z2, z3, z4, z5, z6, 0, 0, 0, 0] 0 0))
    (t48linV l (lowerVecVal ![0, z1, z2, z3, z4, z5, z6, 0, 0, 0, 0] 0 1))
    (t48linV l (lowerVecVal ![0, z1, z2, z3, z4, z5, z6, 0, 0, 0, 0] 0 2))

/-- **O2F-86b, pattern `{6}` (`N6`)**, via `rev3` to `s18FmPatN4`. -/
theorem firstPairMobN6 [CharZero K] : FirstPairMobN6 (K := K) := by
  intro p l μ κ κ' J hp hl0 hl1 hl01 h23 _ h2p hP
  have hl3 : l 3 = -l 2 := by linear_combination h23
  have hm3 : μ 3 = -μ 2 := by linear_combination h2p.2.2.1.mp h23
  have hl2 : l 2 ≠ 0 := fun hz ↦ h2p.2.2.2.1.elim (· hz) (fun h' ↦ h' (by rw [hl3, hz, neg_zero]))
  have hm2 : μ 2 ≠ 0 := fun hz ↦ hl2 (h2p.1.mpr hz)
  by_cases hB0 : upperBV2 (tab (bRule l ![0, p, 0] κ)) (tab (bil κ')) 0 = 0
  · left
    rcases upperBV2_zero_pat6_sum hl2 hl3 hB0 with hkp | hs
    · exact hkp
    · have hk01 : κ 0 1 = -κ 0 0 := by linear_combination hs.1
      have hk11 : κ 1 1 = -κ 1 0 := by linear_combination hs.2
      have hbh : ∀ z1 z2 z3 z4 z5 z6, bhZero6 l p κ κ' z1 z2 z3 z4 z5 z6 = 0 :=
        fun z1 z2 z3 z4 z5 z6 ↦ s18Bh_eq_zero_of_upperBV2 hl2 hl3 hB0
          ![0, z1, z2, z3, z4, z5, z6, 0, 0, 0, 0]
      have e01 : 24 * κ' 0 1 * l 0 * l 1 * p * (l 0 + l 1) = 0 := by
        have h := diff4_zero (fun s ↦ bhZero6 l p κ κ' 0 s 0 s 1 0) (fun s ↦ hbh 0 s 0 s 1 0)
        simp only [bhZero6, s18Bh, t48SV, t48linV, lowerVecVal, hl3, hk01, hk11,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linear_combination h
      have e00 : -24 * κ' 0 0 * l 0 * l 1 ^ 2 * p = 0 := by
        have h := diff4_zero (fun s ↦ bhZero6 l p κ κ' s 0 0 s 1 0) (fun s ↦ hbh s 0 0 s 1 0)
        simp only [bhZero6, s18Bh, t48SV, t48linV, lowerVecVal, hl3, hk01, hk11,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linear_combination h
      have e11 : 24 * κ' 1 1 * l 0 * l 1 * p * (l 0 + l 1) = 0 := by
        have h := diff4_zero (fun s ↦ bhZero6 l p κ κ' 0 s 0 s 0 1) (fun s ↦ hbh 0 s 0 s 0 1)
        simp only [bhZero6, s18Bh, t48SV, t48linV, lowerVecVal, hl3, hk01, hk11,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linear_combination h
      have e10 : -24 * κ' 1 0 * l 0 * l 1 ^ 2 * p = 0 := by
        have h := diff4_zero (fun s ↦ bhZero6 l p κ κ' s 0 0 s 0 1) (fun s ↦ hbh s 0 0 s 0 1)
        simp only [bhZero6, s18Bh, t48SV, t48linV, lowerVecVal, hl3, hk01, hk11,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linear_combination h
      have dA : 24 * l 0 * l 1 * p * (l 0 + l 1) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hl0) hl1) hp) hl01
      have dB : -24 * l 0 * l 1 ^ 2 * p ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hl0) (pow_ne_zero 2 hl1)) hp
      exact kp_zero
        ((mul_eq_zero.mp (show (-24 * l 0 * l 1 ^ 2 * p) * κ' 0 0 = 0 by
          linear_combination e00)).resolve_left dB)
        ((mul_eq_zero.mp (show (24 * l 0 * l 1 * p * (l 0 + l 1)) * κ' 0 1 = 0 by
          linear_combination e01)).resolve_left dA)
        ((mul_eq_zero.mp (show (-24 * l 0 * l 1 ^ 2 * p) * κ' 1 0 = 0 by
          linear_combination e10)).resolve_left dB)
        ((mul_eq_zero.mp (show (24 * l 0 * l 1 * p * (l 0 + l 1)) * κ' 1 1 = 0 by
          linear_combination e11)).resolve_left dA)
  · have hrev := polarCons_rev3 hP hB0
    rw [rename_rev3_bRule, rename_rev3_bil, map_mul, rename_X, rename_rev3_aForm] at hrev
    have hX7 : X (rev3 7) = (X 7 : MvPolynomial (Fin 8) K) := rfl
    rw [hX7] at hrev
    have hF := s18FRel_of_polarCons hrev
    have hrl : revL l = ![-l 0 - l 1, l 1, 0, -l 2] := by
      funext i; fin_cases i <;> simp [revL, hl3]
    have hrμ : revL μ = ![-μ 0 - μ 1, μ 1, 0, -μ 2] := by
      funext i; fin_cases i <;> simp [revL, hm3]
    rw [hrl, hrμ] at hF
    have hn0 : -l 0 - l 1 ≠ 0 := by intro h; apply hl01; linear_combination -h
    have hn01 : (-l 0 - l 1) + l 1 ≠ 0 := by intro h; apply hl0; linear_combination -h
    rcases s18FmPatN4 hn0 hl1 hn01 (neg_ne_zero.mpr hl2) (neg_ne_zero.mpr hm2) hp hF with hkp | h1
    · exact Or.inl ((revMat_eq_zero_iff κ').mp hkp)
    · exact absurd h1 one_ne_zero

/-- **O2F-86b, pattern `{2,6}` (`26`)**, via `rev3` to `s18FmPat24`. -/
theorem firstPairMob26 [CharZero K] : FirstPairMob26 (K := K) := by
  intro p l μ κ κ' J hp hl1 hl0 h23 h1p h2p hP
  have hl3 : l 3 = -l 2 := by linear_combination h23
  have hm3 : μ 3 = -μ 2 := by linear_combination h2p.2.2.1.mp h23
  have hm1 : μ 1 = 0 := h1p.2.1.mp hl1
  have hl2 : l 2 ≠ 0 := fun hz ↦ h2p.2.2.2.1.elim (· hz) (fun h' ↦ h' (by rw [hl3, hz, neg_zero]))
  have hm2 : μ 2 ≠ 0 := fun hz ↦ hl2 (h2p.1.mpr hz)
  by_cases hB0 : upperBV2 (tab (bRule l ![0, p, 0] κ)) (tab (bil κ')) 0 = 0
  · rcases upperBV2_zero_pat6_sum hl2 hl3 hB0 with hkp | hs
    · exact Or.inl hkp
    · have hk01 : κ 0 1 = -κ 0 0 := by linear_combination hs.1
      have hk11 : κ 1 1 = -κ 1 0 := by linear_combination hs.2
      by_cases hL : κ 0 0 = 0 ∧ κ 1 0 + l 2 * p = 0
      · right
        exact s18typeLm_2 hl1 ⟨hL.1, by rw [hk01, hL.1, neg_zero],
          by linear_combination hL.2, by rw [hk11, hl3]; linear_combination -hL.2⟩
      left
      have hne : κ 0 0 ≠ 0 ∨ κ 1 0 + l 2 * p ≠ 0 := by by_contra h; push Not at h; exact hL h
      have hbh : ∀ z1 z2 z3 z4 z5 z6, bhZero6 l p κ κ' z1 z2 z3 z4 z5 z6 = 0 :=
        fun z1 z2 z3 z4 z5 z6 ↦ s18Bh_eq_zero_of_upperBV2 hl2 hl3 hB0
          ![0, z1, z2, z3, z4, z5, z6, 0, 0, 0, 0]
      have es0 : 24 * l 0 ^ 3 * p * (κ' 0 0 + κ' 0 1) = 0 := by
        have h := diff4_zero (fun s ↦ bhZero6 l p κ κ' s s 0 0 1 0) (fun s ↦ hbh s s 0 0 1 0)
        simp only [bhZero6, s18Bh, t48SV, t48linV, lowerVecVal, hl1, hl3, hk01, hk11,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linear_combination h
      have es1 : 24 * l 0 ^ 3 * p * (κ' 1 0 + κ' 1 1) = 0 := by
        have h := diff4_zero (fun s ↦ bhZero6 l p κ κ' s s 0 0 0 1) (fun s ↦ hbh s s 0 0 0 1)
        simp only [bhZero6, s18Bh, t48SV, t48linV, lowerVecVal, hl1, hl3, hk01, hk11,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linear_combination h
      have d0 : 24 * l 0 ^ 3 * p ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hl0)) hp
      have h01' : κ' 0 1 = -κ' 0 0 := by linear_combination (mul_eq_zero.mp es0).resolve_left d0
      have h11' : κ' 1 1 = -κ' 1 0 := by linear_combination (mul_eq_zero.mp es1).resolve_left d0
      have e0a : 2 * κ' 0 0 * l 0 * l 2 * (κ 0 0 + κ 1 0 + l 2 * p) = 0 := by
        have h := diff2_zero (fun s ↦ bhZero6 l p κ κ' 0 0 0 s 1 0) (fun s ↦ hbh 0 0 0 s 1 0)
        simp only [bhZero6, s18Bh, t48SV, t48linV, lowerVecVal, hl1, hl3, hk01, hk11, h01', h11',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linear_combination h
      have e0b : 6 * κ' 0 0 * l 0 ^ 2 * (κ 1 0 + l 2 * p) = 0 := by
        have h := diff3_zero (fun s ↦ bhZero6 l p κ κ' s 0 s 0 1 0) (fun s ↦ hbh s 0 s 0 1 0)
        simp only [bhZero6, s18Bh, t48SV, t48linV, lowerVecVal, hl1, hl3, hk01, hk11, h01', h11',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linear_combination h
      have e1a : 2 * κ 0 0 * κ' 1 0 * l 0 * l 2 = 0 := by
        have h := diff2_zero (fun s ↦ bhZero6 l p κ κ' s 0 0 0 0 1) (fun s ↦ hbh s 0 0 0 0 1)
        simp only [bhZero6, s18Bh, t48SV, t48linV, lowerVecVal, hl1, hl3, hk01, hk11, h01', h11',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linear_combination h
      have e1b : -6 * κ' 1 0 * l 0 ^ 2 * (κ 1 0 + l 2 * p) = 0 := by
        have h := diff3_zero (fun s ↦ bhZero6 l p κ κ' s 0 s 0 0 1) (fun s ↦ hbh s 0 s 0 0 1)
        simp only [bhZero6, s18Bh, t48SV, t48linV, lowerVecVal, hl1, hl3, hk01, hk11, h01', h11',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linear_combination h
      have hk00' : κ' 0 0 = 0 := by
        have rA : (κ 0 0 + κ 1 0 + l 2 * p) * κ' 0 0 = 0 :=
          (mul_eq_zero.mp (show (2 * l 0 * l 2) * ((κ 0 0 + κ 1 0 + l 2 * p) * κ' 0 0) = 0 by
            linear_combination e0a)).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero hl0) hl2)
        have rB : (κ 1 0 + l 2 * p) * κ' 0 0 = 0 :=
          (mul_eq_zero.mp (show (6 * l 0 ^ 2) * ((κ 1 0 + l 2 * p) * κ' 0 0) = 0 by
            linear_combination e0b)).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hl0))
        rcases hne with h | h
        · exact (mul_eq_zero.mp (show κ 0 0 * κ' 0 0 = 0 by linear_combination rA - rB)).resolve_left h
        · exact (mul_eq_zero.mp rB).resolve_left h
      have hk10' : κ' 1 0 = 0 := by
        rcases hne with h | h
        · exact (mul_eq_zero.mp (show (2 * κ 0 0 * l 0 * l 2) * κ' 1 0 = 0 by
            linear_combination e1a)).resolve_left
            (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h) hl0) hl2)
        · exact (mul_eq_zero.mp (show (-6 * l 0 ^ 2 * (κ 1 0 + l 2 * p)) * κ' 1 0 = 0 by
            linear_combination e1b)).resolve_left
            (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hl0)) h)
      exact kp_zero hk00' (by rw [h01', hk00', neg_zero]) hk10' (by rw [h11', hk10', neg_zero])
  · have hrev := polarCons_rev3 hP hB0
    rw [rename_rev3_bRule, rename_rev3_bil, map_mul, rename_X, rename_rev3_aForm] at hrev
    have hX7 : X (rev3 7) = (X 7 : MvPolynomial (Fin 8) K) := rfl
    rw [hX7] at hrev
    have hF := s18FRel_of_polarCons hrev
    have hrl : revL l = ![-l 0, 0, 0, -l 2] := by
      funext i; fin_cases i <;> simp [revL, hl1, hl3]
    have hrμ : revL μ = ![-μ 0, 0, 0, -μ 2] := by
      funext i; fin_cases i <;> simp [revL, hm1, hm3]
    rw [hrl, hrμ] at hF
    rcases s18FmPat24 (neg_ne_zero.mpr hl0) (neg_ne_zero.mpr hl2) (neg_ne_zero.mpr hm2) hp hF with
        hkp | ⟨a, b, c', d⟩
    · exact Or.inl ((revMat_eq_zero_iff κ').mp hkp)
    · right
      have hL4 : TypeL (revL l) ![0, p, 0] (revK l p κ) :=
        s18typeLm_2 (by simp [revL, hl1])
          ⟨by linear_combination a, by linear_combination b,
           by simp [revL, hl3]; linear_combination c',
           by simp [revL, hl3]; linear_combination d⟩
      exact typeL_of_rev3 hL4

/-- **O2F-86b, pattern `{3,6}` (`36`)**, via `rev3` to `s18FmPat14`. -/
theorem firstPairMob36 [CharZero K] : FirstPairMob36 (K := K) := by
  intro p l μ κ κ' J hp hl01 hl0 h23 h1p h2p hP
  have hl1 : l 1 = -l 0 := by linear_combination hl01
  have hl3 : l 3 = -l 2 := by linear_combination h23
  have hm1 : μ 1 = -μ 0 := by linear_combination h1p.2.2.mp hl01
  have hm3 : μ 3 = -μ 2 := by linear_combination h2p.2.2.1.mp h23
  have hl2 : l 2 ≠ 0 := fun hz ↦ h2p.2.2.2.1.elim (· hz) (fun h' ↦ h' (by rw [hl3, hz, neg_zero]))
  have hm2 : μ 2 ≠ 0 := fun hz ↦ hl2 (h2p.1.mpr hz)
  by_cases hB0 : upperBV2 (tab (bRule l ![0, p, 0] κ)) (tab (bil κ')) 0 = 0
  · rcases upperBV2_zero_pat6_sum hl2 hl3 hB0 with hkp | hs
    · exact Or.inl hkp
    · have hk01 : κ 0 1 = -κ 0 0 := by linear_combination hs.1
      have hk11 : κ 1 1 = -κ 1 0 := by linear_combination hs.2
      by_cases hL : κ 0 0 = 0 ∧ κ 1 0 = 0
      · right
        exact s18typeLm_zero hl01 ⟨hL.1, by rw [hk01, hL.1, neg_zero],
          hL.2, by rw [hk11, hL.2, neg_zero]⟩
      left
      have hne : κ 0 0 ≠ 0 ∨ κ 1 0 ≠ 0 := by by_contra h; push Not at h; exact hL h
      have hbh : ∀ z1 z2 z3 z4 z5 z6, bhZero6 l p κ κ' z1 z2 z3 z4 z5 z6 = 0 :=
        fun z1 z2 z3 z4 z5 z6 ↦ s18Bh_eq_zero_of_upperBV2 hl2 hl3 hB0
          ![0, z1, z2, z3, z4, z5, z6, 0, 0, 0, 0]
      have e00 : -24 * κ' 0 0 * l 0 ^ 3 * p = 0 := by
        have h := diff4_zero (fun s ↦ bhZero6 l p κ κ' s 0 0 s 1 0) (fun s ↦ hbh s 0 0 s 1 0)
        simp only [bhZero6, s18Bh, t48SV, t48linV, lowerVecVal, hl1, hl3, hk01, hk11,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linear_combination h
      have e10 : -24 * κ' 1 0 * l 0 ^ 3 * p = 0 := by
        have h := diff4_zero (fun s ↦ bhZero6 l p κ κ' s 0 0 s 0 1) (fun s ↦ hbh s 0 0 s 0 1)
        simp only [bhZero6, s18Bh, t48SV, t48linV, lowerVecVal, hl1, hl3, hk01, hk11,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linear_combination h
      have d0 : -24 * l 0 ^ 3 * p ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hl0)) hp
      have hk00' : κ' 0 0 = 0 :=
        (mul_eq_zero.mp (show (-24 * l 0 ^ 3 * p) * κ' 0 0 = 0 by
          linear_combination e00)).resolve_left d0
      have hk10' : κ' 1 0 = 0 :=
        (mul_eq_zero.mp (show (-24 * l 0 ^ 3 * p) * κ' 1 0 = 0 by
          linear_combination e10)).resolve_left d0
      have e01a : -6 * κ 0 0 * κ' 0 1 * l 0 ^ 2 = 0 := by
        have h := diff3_zero (fun s ↦ bhZero6 l p κ κ' s 0 0 0 1 0) (fun s ↦ hbh s 0 0 0 1 0)
        simp only [bhZero6, s18Bh, t48SV, t48linV, lowerVecVal, hl1, hl3, hk01, hk11, hk00', hk10',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linear_combination h
      have e01b : 2 * κ 1 0 * κ' 0 1 * l 0 * l 2 = 0 := by
        have h := diff2_zero (fun s ↦ bhZero6 l p κ κ' 0 s s 0 1 0) (fun s ↦ hbh 0 s s 0 1 0)
        simp only [bhZero6, s18Bh, t48SV, t48linV, lowerVecVal, hl1, hl3, hk01, hk11, hk00', hk10',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linear_combination h
      have e11a : 6 * κ 0 0 * κ' 1 1 * l 0 ^ 2 = 0 := by
        have h := diff3_zero (fun s ↦ bhZero6 l p κ κ' s 0 0 0 0 1) (fun s ↦ hbh s 0 0 0 0 1)
        simp only [bhZero6, s18Bh, t48SV, t48linV, lowerVecVal, hl1, hl3, hk01, hk11, hk00', hk10',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linear_combination h
      have e11b : 2 * κ 1 0 * κ' 1 1 * l 0 * l 2 = 0 := by
        have h := diff2_zero (fun s ↦ bhZero6 l p κ κ' 0 s s 0 0 1) (fun s ↦ hbh 0 s s 0 0 1)
        simp only [bhZero6, s18Bh, t48SV, t48linV, lowerVecVal, hl1, hl3, hk01, hk11, hk00', hk10',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linear_combination h
      have hk01' : κ' 0 1 = 0 := by
        rcases hne with h | h
        · exact (mul_eq_zero.mp (show (-6 * κ 0 0 * l 0 ^ 2) * κ' 0 1 = 0 by
            linear_combination e01a)).resolve_left
            (mul_ne_zero (mul_ne_zero (by norm_num) h) (pow_ne_zero 2 hl0))
        · exact (mul_eq_zero.mp (show (2 * κ 1 0 * l 0 * l 2) * κ' 0 1 = 0 by
            linear_combination e01b)).resolve_left
            (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h) hl0) hl2)
      have hk11' : κ' 1 1 = 0 := by
        rcases hne with h | h
        · exact (mul_eq_zero.mp (show (6 * κ 0 0 * l 0 ^ 2) * κ' 1 1 = 0 by
            linear_combination e11a)).resolve_left
            (mul_ne_zero (mul_ne_zero (by norm_num) h) (pow_ne_zero 2 hl0))
        · exact (mul_eq_zero.mp (show (2 * κ 1 0 * l 0 * l 2) * κ' 1 1 = 0 by
            linear_combination e11b)).resolve_left
            (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h) hl0) hl2)
      exact kp_zero hk00' hk01' hk10' hk11'
  · have hrev := polarCons_rev3 hP hB0
    rw [rename_rev3_bRule, rename_rev3_bil, map_mul, rename_X, rename_rev3_aForm] at hrev
    have hX7 : X (rev3 7) = (X 7 : MvPolynomial (Fin 8) K) := rfl
    rw [hX7] at hrev
    have hF := s18FRel_of_polarCons hrev
    have hrl : revL l = ![0, -l 0, 0, -l 2] := by
      funext i; fin_cases i <;> simp [revL, hl1, hl3]
    have hrμ : revL μ = ![0, -μ 0, 0, -μ 2] := by
      funext i; fin_cases i <;> simp [revL, hm1, hm3]
    rw [hrl, hrμ] at hF
    rcases s18FmPat14 (neg_ne_zero.mpr hl0) (neg_ne_zero.mpr hl2) (neg_ne_zero.mpr hm2) hp hF with
        hkp | ⟨a, b, c', d⟩
    · exact Or.inl ((revMat_eq_zero_iff κ').mp hkp)
    · right
      have hL4 : TypeL (revL l) ![0, p, 0] (revK l p κ) :=
        s18typeLm_1 (by simp [revL, hl1])
          ⟨by simp [revL, hl3]; linear_combination a,
           by simp [revL, hl3]; linear_combination b,
           by linear_combination c', by linear_combination d⟩
      exact typeL_of_rev3 hL4

/-- **O2F-86b (closed)**: full `FirstPairMob` for all 20 Möbius-exit patterns. -/
theorem firstPairMob [CharZero K] : FirstPairMob (K := K) :=
  firstPairMob_of firstPairMobA4 firstPairMobA5 firstPairMobA6
    firstPairMobN6 firstPairMob26 firstPairMob36

end Pat6Reversal

/-! ## Part 4: S1.8 Rule-Level Assemblies and `ConstDvd` (Theorem 86.14) -/

/-- **O2F-86e (closed)**: `FirstPairR` for all 40 first-pair patterns. -/
theorem firstPairR [CharZero K] : FirstPairR (K := K) :=
  firstPairR_of firstPairConst firstPairMob lowNF upNF patGenericConst patGenericMob

/-- **O2F-86g (closed)**: `SecondPairConstR` for all 20 constant-exit patterns. -/
theorem secondPairConstR [CharZero K] : SecondPairConstR (K := K) :=
  secondPairConstR_of secondPairConst lowNF upNF2c patGenericConst

/-- **O2F-86h (closed)**: `Rem47_1c` (Remark 47.1 at the rule for constant exit). -/
theorem rem47_1c [CharZero K] : Rem47_1c (K := K) :=
  rem47_1c_of lowNF

/-- **O2F-86j (closed — Theorem 86.14)**: `ConstDvd` — every S1.8 rule with constant exit
has a factor `X₇ − y*`. -/
theorem constDvd [CharZero K] : ConstDvd (K := K) :=
  constDvd_of firstPairR prop86_5c secondPairConstR rem47_1c kZeroDvd

end

end IntegrableSystems.CubeType.O2ConjS1
