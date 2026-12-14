module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18R3Supp
public import IntegrableSystems.Classification.CubeTypeO2ConjS1ZupNFLow

/-!
# S1.8, O2F-86p: Proposition 87.4 (Möbius exit, `Z_lo = {1,2,3,4}`, `K′ = 0` ⇒ case (L))

Proves `prop87_4 [CharZero K] : Prop87_4` directly at the pair level (zero CAS, zero `a₁`-derivatives,
zero `J` dependence):
1. At a generic point `a` (`E.GZero`, `E.lam 4 = 0`, `KpZero`), `LowNF` gives
   `jet R a (psiV m (a 1)) 2 = bRule ![0, 0, 0, c] ![0, p₁, 0] κ` (`c ≠ 0`),
   `UpNF2m` gives `jet R (upPt3 m a) (psiV m (a 2)) 3 = (X₇ − p₂X₃)·aForm ![0, 0, 0, m₃] p₁ J + u3Form p₁ p₂ ![0, 0, 0, m₃] J Kd` (`m₃ ≠ 0`),
   and `secondPairBridgeAll` gives `PairConsAll` between them.
2. Under the level-one scaling `(z₁, z₂, z₃, z₄) ↦ t·(z₁, z₂, z₃, z₄)` at the division-free base
   configuration `z = ![0, t·a₁, t·a₂, t·a₃, t·a₄, w, 1, z₇, 0, z₇ − 1, 0]` (`z₇ ∈ {2, 3}`),
   the cleared pair relation `u0MV(u₀)·s18aV(u_j) − u0MV(u_j)·s18aV(u₀) = 0` is a degree-4 polynomial
   in `t` whose `t⁴` coefficient `Q₄(z₇, j, a₁, a₂, a₃, a₄, w)` is completely `J`-free (extracted
   by a single 4th finite difference in `t`).
3. Seven finite differences in `w` of `Q₄` at `j ∈ {1, 2, 3}` immediately force `κ 0 0 = 0` and
   `κ 1 0 = 0`, which is `TypeL ![0, 0, 0, c] ![0, p₁, 0] κ`.

* **`prop87_4_pair`**: pair-level theorem for `bRule ![0, 0, 0, c] ![0, p₁, 0] κ`.
* **`prop87_4`**: rule-level **O2F-86p `Prop87_4`** (characteristic zero).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower
open O2Thm5Segre O2Thm12Pair
open SymmetricOctic (lowerVecVal)

noncomputable section

variable {K : Type*} [Field K]

private theorem d3_eq_zero (f : K → K) (hf : ∀ t, f t = 0) :
    f 2 - 3 * f 1 + 3 * f 0 - f (-1) = 0 := by
  rw [hf 2, hf 1, hf 0, hf (-1)]; ring

private theorem d4_eq_zero (f : K → K) (hf : ∀ t, f t = 0) :
    f 2 - 4 * f 1 + 6 * f 0 - 4 * f (-1) + f (-2) = 0 := by
  rw [hf 2, hf 1, hf 0, hf (-1), hf (-2)]; ring

private theorem d4_deg2 {f g h k : K → K} {a2 a1 b2 b1 c2 c1 d2 d1 : K}
    (hf : ∀ s, f s = s ^ 2 * a2 + s * a1) (hg : ∀ s, g s = s ^ 2 * b2 + s * b1)
    (hh : ∀ s, h s = s ^ 2 * c2 + s * c1) (hk : ∀ s, k s = s ^ 2 * d2 + s * d1)
    (hz : ∀ s, f s * g s - h s * k s = 0) :
    24 * (a2 * b2 - c2 * d2) = 0 := by
  have he := d4_eq_zero (fun s ↦ f s * g s - h s * k s) hz
  rw [hf 2, hg 2, hh 2, hk 2, hf 1, hg 1, hh 1, hk 1, hf 0, hg 0, hh 0, hk 0,
      hf (-1), hg (-1), hh (-1), hk (-1), hf (-2), hg (-2), hh (-2), hk (-2)] at he
  linear_combination he

/-- Lower numerator divided by `c` for `l = ![0, 0, 0, c]`, `κ = c·q`. -/
private def lNq (p₁ : K) (q : Fin 2 → Fin 2 → K) (v : Fin 8 → K) : K :=
  p₁ * v 3 * (v 5 - v 6)
    - (q 0 0 * (v 1 - v 3) + q 1 0 * (v 2 - v 3)) * (v 4 - v 6)
    - (q 0 1 * (v 1 - v 3) + q 1 1 * (v 2 - v 3)) * (v 5 - v 6)

/-- Cleared lower tops `M·τ_ℓ` (`M = z₇(z₇ − 1)`) at `z = ![0, a₁, a₂, a₃, a₄, w, 1, z₇, 0, z₇−1, 0]`. -/
private def tQ4 (z7v p₁ : K) (q : Fin 2 → Fin 2 → K) (a1 a2 a3 a4 w : K) : Fin 4 → K :=
  let z : Fin 11 → K := ![0, a1, a2, a3, a4, w, 1, z7v, 0, z7v - 1, 0]
  let M : K := z7v * (z7v - 1)
  ![M * lNq p₁ q (lowerVecVal z 0 0),
    M * lNq p₁ q (lowerVecVal z 0 1),
    (z7v - 1) * lNq p₁ q (lowerVecVal z 0 2),
    z7v * lNq p₁ q (lowerVecVal z 0 3)]

/-- Division-free `J`-free `t⁴`-leading form `Q₄` for pattern `{1,2,3,4}` at `z₇ ∈ {2, 3}`. -/
private def q4Form (z7v p₁ p₂ : K) (q qp : Fin 2 → Fin 2 → K) (j : Fin 4)
    (a1 a2 a3 a4 w : K) : K :=
  let z : Fin 11 → K := ![0, a1, a2, a3, a4, w, 1, z7v, 0, z7v - 1, 0]
  let M : K := z7v * (z7v - 1)
  let t : Fin 4 → K := tQ4 z7v p₁ q a1 a2 a3 a4 w
  let aF (i : Fin 4) : K :=
    let u := t48upv z t i
    (u 4 - M * p₁ * u 0) * (u 5 - u 6)
  let uF (i : Fin 4) : K :=
    let u := t48upv z t i
    0 - p₂ * u 3 * aF i
      + (u 6 - M * p₁ * u 0) * s18bilV qp u
      + (u 4 - u 6) * (u 5 - u 6) *
          ((qp 0 0 + qp 0 1) * (u 1 - u 3) + (qp 1 0 + qp 1 1) * (u 2 - u 3))
  uF 0 * aF j - uF j * aF 0

private theorem pairRel_u3_K {l μ : Fin 4 → K} {p₁ p₂ : K} {κ J Kd : Fin 2 → Fin 2 → K}
    (h : PairConsAll (bRule l ![0, p₁, 0] κ)
      ((X 7 - C p₂ * X 3) * aForm μ p₁ J + u3Form p₁ p₂ μ J Kd))
    (z : Fin 11 → K) (τ : Fin 4 → K)
    (hlin : ∀ ℓ, t48linV l (lowerVecVal z 0 ℓ) ≠ 0)
    (hτ : ∀ ℓ, t48SV l ![0, p₁, 0] κ (lowerVecVal z 0 ℓ) = τ ℓ * t48linV l (lowerVecVal z 0 ℓ))
    (j : Fin 4) :
    u0MV μ p₁ p₂ J Kd (t48upv z τ 0) * s18aV μ p₁ J (t48upv z τ j) -
      u0MV μ p₁ p₂ J Kd (t48upv z τ j) * s18aV μ p₁ J (t48upv z τ 0) = 0 := by
  have hlow : ∀ i k, lowA (evalP (bRule l ![0, p₁, 0] κ)) z (upLow i k) ≠ 0 :=
    fun i k ↦ by rw [t48lowA_bRule]; exact hlin _
  have key := t48pairRelGen (multiAffine_bRule _ _ _) (s18multiAffine_u3 μ p₁ p₂ J Kd) h z 0 j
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

private theorem d4_deg2_div {m M a0 aj u0 uj : K}
    (h : 24 * ((m * u0 / M ^ 2) * (m * aj / M ^ 2) - (m * uj / M ^ 2) * (m * a0 / M ^ 2)) = 0) :
    (24 * m ^ 2 / M ^ 4) * (u0 * aj - uj * a0) = 0 := by
  linear_combination h

private theorem q4Form_eq_zero [CharZero K] {c m p₁ p₂ z7v : K}
    (hc : c ≠ 0) (hm : m ≠ 0) (hz7 : z7v ≠ 0) (hz71 : z7v - 1 ≠ 0)
    {q qp J : Fin 2 → Fin 2 → K}
    (hP : PairConsAll (bRule ![0, 0, 0, c] ![0, p₁, 0] (fun r s ↦ c * q r s))
      ((X 7 - C p₂ * X 3) * aForm ![0, 0, 0, m] p₁ J +
        u3Form p₁ p₂ ![0, 0, 0, m] J (fun r s ↦ m * qp r s)))
    (j : Fin 4) (a1 a2 a3 a4 w : K) :
    q4Form z7v p₁ p₂ q qp j a1 a2 a3 a4 w = 0 := by
  set M : K := z7v * (z7v - 1)
  have hM : M ≠ 0 := mul_ne_zero hz7 hz71
  let zT : K → Fin 11 → K := fun s ↦ ![0, s * a1, s * a2, s * a3, s * a4, w, 1, z7v, 0, z7v - 1, 0]
  let τT : K → Fin 4 → K := fun s ℓ ↦ s * tQ4 z7v p₁ q a1 a2 a3 a4 w ℓ / M
  have hlin : ∀ s ℓ, t48linV ![0, 0, 0, c] (lowerVecVal (zT s) 0 ℓ) ≠ 0 := by
    intro s ℓ
    fin_cases ℓ <;> simp [t48linV, zT, lowerVecVal]
    · exact hc
    · exact hc
    · exact ⟨hc, hz7⟩
    · exact ⟨hc, hz71⟩
  have hτ : ∀ s ℓ,
      t48SV ![0, 0, 0, c] ![0, p₁, 0] (fun r s ↦ c * q r s) (lowerVecVal (zT s) 0 ℓ) =
        τT s ℓ * t48linV ![0, 0, 0, c] (lowerVecVal (zT s) 0 ℓ) := by
    intro s ℓ
    fin_cases ℓ <;> simp [t48SV, t48linV, τT, tQ4, lNq, zT, M, lowerVecVal] <;>
      field_simp [hc, hz7, hz71] <;> ring
  have hrel : ∀ s : K,
      u0MV ![0, 0, 0, m] p₁ p₂ J (fun r s ↦ m * qp r s) (t48upv (zT s) (τT s) 0) *
        s18aV ![0, 0, 0, m] p₁ J (t48upv (zT s) (τT s) j) -
      u0MV ![0, 0, 0, m] p₁ p₂ J (fun r s ↦ m * qp r s) (t48upv (zT s) (τT s) j) *
        s18aV ![0, 0, 0, m] p₁ J (t48upv (zT s) (τT s) 0) = 0 :=
    fun s ↦ pairRel_u3_K hP (zT s) (τT s) (hlin s) (hτ s) j
  let z1 : Fin 11 → K := ![0, a1, a2, a3, a4, w, 1, z7v, 0, z7v - 1, 0]
  let t : Fin 4 → K := tQ4 z7v p₁ q a1 a2 a3 a4 w
  let aF (i : Fin 4) : K :=
    let u := t48upv z1 t i
    (u 4 - M * p₁ * u 0) * (u 5 - u 6)
  let uF (i : Fin 4) : K :=
    let u := t48upv z1 t i
    0 - p₂ * u 3 * aF i
      + (u 6 - M * p₁ * u 0) * s18bilV qp u
      + (u 4 - u 6) * (u 5 - u 6) *
          ((qp 0 0 + qp 0 1) * (u 1 - u 3) + (qp 1 0 + qp 1 1) * (u 2 - u 3))
  let aJ (i : Fin 4) : K := s18bilV J (t48upv z1 t i) / M
  let uJ (i : Fin 4) : K :=
    let u := t48upv z1 t i
    (0 - p₂ * u 3 * s18bilV J u +
      (u 1 - u 3) * (u 2 - u 3) *
        (-(p₂ * (J 0 0 + J 1 0)) * (u 4 - u 6) + -(p₂ * (J 0 1 + J 1 1)) * (u 5 - u 6))) / M
  have ha_poly : ∀ s i,
      s18aV ![0, 0, 0, m] p₁ J (t48upv (zT s) (τT s) i) =
        s ^ 2 * (m * aF i / M ^ 2) + s * aJ i := by
    intro s i
    fin_cases i <;> simp [s18aV, s18bilV, t48linV, aF, aJ, t48upv, t48wv, upLow, zT, τT, z1, t] <;>
      field_simp [hM] <;> ring
  have hu_poly : ∀ s i,
      u0MV ![0, 0, 0, m] p₁ p₂ J (fun r s ↦ m * qp r s) (t48upv (zT s) (τT s) i) =
        s ^ 2 * (m * uF i / M ^ 2) + s * uJ i := by
    intro s i
    fin_cases i <;>
      simp [u0MV, s18aV, s18u3V, s18bilV, t48linV, uF, aF, uJ, t48upv, t48wv, upLow, zT, τT,
        z1, t] <;> field_simp [hM] <;> ring
  have hd4 := d4_deg2 (fun s ↦ hu_poly s 0) (fun s ↦ ha_poly s j)
    (fun s ↦ hu_poly s j) (fun s ↦ ha_poly s 0) hrel
  have h24 : (24 * m ^ 2 / M ^ 4) * (uF 0 * aF j - uF j * aF 0) = 0 := d4_deg2_div hd4
  have hcoeff : 24 * m ^ 2 / M ^ 4 ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hm)) (pow_ne_zero 4 hM)
  exact (mul_eq_zero.mp h24).resolve_left hcoeff

/-- **Pair-level Proposition 87.4** (characteristic zero): on `{1,2,3,4}` with `p₁, p₂ ≠ 0`,
`PairConsAll` between `bRule ![0, 0, 0, c] ![0, p₁, 0] κ` and the Möbius upper 3-jet already
forces `TypeL` (without any `a₁`-differentiation). -/
theorem prop87_4_pair [CharZero K] {c m p₁ p₂ : K} (hc : c ≠ 0) (hm : m ≠ 0)
    (hp1 : p₁ ≠ 0) (hp2 : p₂ ≠ 0) {κ J Kd : Fin 2 → Fin 2 → K}
    (hP : PairConsAll (bRule ![0, 0, 0, c] ![0, p₁, 0] κ)
      ((X 7 - C p₂ * X 3) * aForm ![0, 0, 0, m] p₁ J + u3Form p₁ p₂ ![0, 0, 0, m] J Kd)) :
    TypeL ![0, 0, 0, c] ![0, p₁, 0] κ := by
  let q : Fin 2 → Fin 2 → K := fun r s ↦ κ r s / c
  let qp : Fin 2 → Fin 2 → K := fun r s ↦ Kd r s / m
  have hκ : κ = fun r s ↦ c * q r s := by
    funext r s; simp only [q, mul_div_cancel₀ _ hc]
  have hKd : Kd = fun r s ↦ m * qp r s := by
    funext r s; simp only [qp, mul_div_cancel₀ _ hm]
  rw [hκ, hKd] at hP
  have hQ2 := q4Form_eq_zero hc hm (by norm_num : (2 : K) ≠ 0) (by norm_num : (2 : K) - 1 ≠ 0) hP
  have hQ3 := q4Form_eq_zero hc hm (by norm_num : (3 : K) ≠ 0) (by norm_num : (3 : K) - 1 ≠ 0) hP
  -- Step 1: prove `q 0 0 = 0` from `z₇ = 2, 3`, `j = 1, 2`, `(1, 0, 0, 0)`.
  have hq00 : q 0 0 = 0 := by
    by_contra h00
    have eA1 : -384 * q 0 0 ^ 4 * (p₂ + qp 0 0 + qp 0 1) = 0 := by
      have h := d4_eq_zero (q4Form 2 p₁ p₂ q qp 1 1 0 0 0) (hQ2 1 1 0 0 0)
      simp only [q4Form, tQ4, lNq, s18bilV, t48upv, t48wv, upLow, lowerVecVal,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      linear_combination h
    have hqpS : qp 0 0 + qp 0 1 = -p₂ := by
      have := (mul_eq_zero.mp eA1).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 4 h00))
      linear_combination this
    have eA2 : 192 * q 0 0 ^ 3 * (q 0 0 + 2 * q 0 1) * (-p₂) = 0 := by
      have h := d4_eq_zero (q4Form 2 p₁ p₂ q qp 2 1 0 0 0) (hQ2 2 1 0 0 0)
      simp only [q4Form, tQ4, lNq, s18bilV, t48upv, t48wv, upLow, lowerVecVal,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      linear_combination h - 192 * q 0 0 ^ 3 * (q 0 0 + 2 * q 0 1) * hqpS
    have eA3 : 10368 * q 0 0 ^ 3 * (q 0 0 + 3 * q 0 1) * (-p₂) = 0 := by
      have h := d4_eq_zero (q4Form 3 p₁ p₂ q qp 2 1 0 0 0) (hQ3 2 1 0 0 0)
      simp only [q4Form, tQ4, lNq, s18bilV, t48upv, t48wv, upLow, lowerVecVal,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      linear_combination h - 10368 * q 0 0 ^ 3 * (q 0 0 + 3 * q 0 1) * hqpS
    have h2 : q 0 0 + 2 * q 0 1 = 0 :=
      (mul_eq_zero.mp (show (-192 * q 0 0 ^ 3 * p₂) * (q 0 0 + 2 * q 0 1) = 0 by
        linear_combination eA2)).resolve_left
        (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 h00)) hp2)
    have h3 : q 0 0 + 3 * q 0 1 = 0 :=
      (mul_eq_zero.mp (show (-10368 * q 0 0 ^ 3 * p₂) * (q 0 0 + 3 * q 0 1) = 0 by
        linear_combination eA3)).resolve_left
        (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 h00)) hp2)
    exact h00 (by linear_combination 3 * h2 - 2 * h3)
  -- Step 2: with `q 0 0 = 0`, prove `q 1 0 = 0` from `z₇ = 2`, `j = 1, 2, 3`.
  have hq10 : q 1 0 = 0 := by
    by_contra h10
    have eB1 : -384 * q 1 0 ^ 4 * (p₂ + qp 0 0 + qp 0 1) = 0 := by
      have h := d4_eq_zero (q4Form 2 p₁ p₂ q qp 1 0 1 0 0) (hQ2 1 0 1 0 0)
      simp only [q4Form, tQ4, lNq, s18bilV, t48upv, t48wv, upLow, lowerVecVal, hq00,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      linear_combination h
    have hqp01 : qp 0 1 = -p₂ - qp 0 0 := by
      have := (mul_eq_zero.mp eB1).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 4 h10))
      linear_combination this
    have eB2 : 384 * p₂ * q 1 0 ^ 3 * q 0 1 = 0 := by
      have h := d4_eq_zero (q4Form 2 p₁ p₂ q qp 2 0 1 0 0) (hQ2 2 0 1 0 0)
      simp only [q4Form, tQ4, lNq, s18bilV, t48upv, t48wv, upLow, lowerVecVal, hq00, hqp01,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      linear_combination h
    have hq01 : q 0 1 = 0 :=
      (mul_eq_zero.mp eB2).resolve_left
        (mul_ne_zero (mul_ne_zero (by norm_num) hp2) (pow_ne_zero 3 h10))
    have eB3 : -96 * p₁ * q 1 0 ^ 3 * qp 0 0 = 0 := by
      have h := d3_eq_zero (q4Form 2 p₁ p₂ q qp 1 0 1 0 0) (hQ2 1 0 1 0 0)
      simp only [q4Form, tQ4, lNq, s18bilV, t48upv, t48wv, upLow, lowerVecVal, hq00, hq01, hqp01,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      linear_combination h
    have hqp00 : qp 0 0 = 0 :=
      (mul_eq_zero.mp eB3).resolve_left
        (mul_ne_zero (mul_ne_zero (by norm_num) hp1) (pow_ne_zero 3 h10))
    have hqp01' : qp 0 1 = -p₂ := by rw [hqp01, hqp00, sub_zero]
    have eB4 : 48 * p₁ * p₂ * q 1 0 ^ 3 = 0 := by
      have h := d3_eq_zero (q4Form 2 p₁ p₂ q qp 3 0 1 1 0) (hQ2 3 0 1 1 0)
      simp only [q4Form, tQ4, lNq, s18bilV, t48upv, t48wv, upLow, lowerVecVal, hq00, hq01, hqp00,
        hqp01', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      linear_combination h
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp1) hp2) (pow_ne_zero 3 h10) eB4
  -- Step 3: `q 0 0 = 0 ∧ q 1 0 = 0` gives `TypeL ![0, 0, 0, c] ![0, p₁, 0] κ`.
  refine ⟨X 7 - C p₁ * X 3 + C (q 0 1) * (X 1 - X 3) + C (q 1 1) * (X 2 - X 3), ?_, ?_⟩
  · have hX : ∀ i : Fin 8, (X i : MvPolynomial (Fin 8) K).totalDegree ≤ 1 := fun i ↦ by
      rw [totalDegree_X]
    have hsub : ∀ (a : K) (i : Fin 8), (X 7 - C a * X i : MvPolynomial (Fin 8) K).totalDegree ≤ 1 :=
      fun a i ↦ (totalDegree_sub _ _).trans (max_le (hX 7)
        ((totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hX i)))
    have hlin : ∀ (a : K) (i j : Fin 8),
        (C a * (X i - X j) : MvPolynomial (Fin 8) K).totalDegree ≤ 1 := fun a i j ↦
      (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]
                                      exact (totalDegree_sub _ _).trans (max_le (hX i) (hX j)))
    exact (totalDegree_add _ _).trans (max_le
      ((totalDegree_add _ _).trans (max_le (hsub p₁ 3) (hlin (q 0 1) 1 3))) (hlin (q 1 1) 2 3))
  · rw [hκ]
    simp only [bRule, lamF, hq00, hq10, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_mul, map_zero, zero_mul, mul_zero, sub_zero, add_zero, zero_add]
    ring

/-- **O2F-86p. Proposition 87.4** (characteristic zero): Möbius exit, `Z_lo = {1,2,3,4}`, `K′ = 0`
implies case (L). -/
theorem prop87_4 [CharZero K] : Prop87_4 (K := K) := by
  intro R E m S hmob hG h4 hKp
  have : Infinite K := infinite_of_charZero'
  have hm := S.psi.1
  obtain ⟨w, hw, hwM, -⟩ := lemma65_1b R E m S
  have hw5 : E.lam 5 = nPoly m * w 5 := hw 5 (by decide)
  have hv5 : (2 : Fin 3) ∉ (w 5).vars := fun h ↦ by
    have := ((hwM hmob).2 5 (by decide)).1 h; simp at this
  have hl5 : E.lam 5 ≠ 0 := (lam45_ne_of_notSubC (E := E) S.notC).resolve_left (not_not.mpr h4)
  have hw50 : w 5 ≠ 0 := fun h ↦ hl5 (by rw [hw5, h, mul_zero])
  obtain ⟨gK, hgK, hgKa⟩ := hKp
  have hl3 : Generic3 (fun a ↦ E.lamAt a 3 ≠ 0) :=
    ⟨E.eD * E.lam 5, mul_ne_zero S.eD hl5, fun a ha ↦ by simpa [ExitData.lamAt] using ha⟩
  have hG' := generic3_and (generic3_and (generic3_lin_ne m hm 1) (generic3_lin_ne m hm 2))
    (generic3_and (secondPairBridgeAll R E m S ⟨gK, hgK, hgKa⟩)
      (generic3_and hl3 (generic3_and (generic3_up_ne hv5 hw50 m) ⟨gK, hgK, hgKa⟩)))
  refine generic3_imp (fun a ⟨⟨h1, h2⟩, hbr, hl3a, hw5a, hk0⟩ κ hκ ↦ ?_) hG'
  obtain ⟨J, Kd, h3⟩ := upNF2m R E m S hmob ⟨gK, hgK, hgKa⟩ (upPt3 m a)
    (by simpa [upPt3] using h1) (by simpa [upPt3] using h2) (by simp [upPt3])
    (by simpa [upPt3] using hk0)
  have h3' : jet R (upPt3 m a) (psiV m (a 2)) 3 =
      (X 7 - C (dpsi m (a 2)) * X 3) * aForm (E.muAt (upPt3 m a)) (dpsi m (a 1)) J +
        u3Form (dpsi m (a 1)) (dpsi m (a 2)) (E.muAt (upPt3 m a)) J Kd := by
    simpa [upPt3] using h3
  have hpc : PairConsAll (bRule (E.lamAt a) ![0, dpsi m (a 1), 0] κ)
      ((X 7 - C (dpsi m (a 2)) * X 3) * aForm (E.muAt (upPt3 m a)) (dpsi m (a 1)) J +
        u3Form (dpsi m (a 1)) (dpsi m (a 2)) (E.muAt (upPt3 m a)) J Kd) := by
    rw [← hκ, ← h3']; exact hbr
  have hlam : E.lamAt a = ![0, 0, 0, E.lamAt a 3] := by
    funext i; fin_cases i
    · simp [ExitData.lamAt, hG.1]
    · simp [ExitData.lamAt, hG.2]
    · simp [ExitData.lamAt, h4]
    · rfl
  have hmu : E.muAt (upPt3 m a) = ![0, 0, 0, E.muAt (upPt3 m a) 3] := by
    funext i; fin_cases i
    · simp [ExitData.muAt, hG.1]
    · simp [ExitData.muAt, hG.2]
    · simp [ExitData.muAt, h4]
    · rfl
  have hmu3 : E.muAt (upPt3 m a) 3 ≠ 0 := by
    rw [muAt_up (i := 3) rfl hw5 hv5 a]
    exact mul_ne_zero (eD_up_ne S.psi a h2) (mul_ne_zero h1 hw5a)
  rw [hlam, hmu] at hpc
  rw [hlam]
  exact prop87_4_pair hl3a hmu3 (dpsi_ne_zero_of_mobDet hmob h1)
    (dpsi_ne_zero_of_mobDet hmob h2) hpc

end

end IntegrableSystems.CubeType.O2ConjS1
