module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18R2Mob

/-!
# S1.8, Möbius exit, `Z_lo = {1,2,3,4}`: the second pair of a type-(L) rule at one point (lane L49)

`docs/conjectures/o2-jet-tower.md` Proposition 87.2 (Step 2); tickets `docs/formalization/o2-conjS-S18-tickets.md`
§4 (86o).

Pair level, `μ = (0, 0, 0, μ₅)` (`g′ ≡ 0`, `λ₄ ≡ 0`), lower rule `λ(Δ′)·(X₇ − p₁X₃ − c·Δ)`, upper 3-jet of `UpNF2m`
with unknown `(J, K̇)`, and the second pair at every point (`relM`, lane L32):

* **`c0_eq_zero_of_relM`**: `c 0 = 0` (the paper's `c₁ ≡ 0`; five values of `relM`, linear in `(J, K̇)` after
  removing the factor `c₀^k μ₅`, eliminate `(J, K̇)` and leave `2c₀μ₅p₂ = 0`).
* **`c1_of_relM`**: if moreover `K̇₀₁ = 0` (Lean `Kd 0 1`; at the rule this is Lemma 87.1, see
  `CubeTypeO2ConjS1S18R3Supp`), then `c 1 = 0` or `c 1 = p₁` (two values give `K̇₁₁ = 0` and
  `K̇₁₁ + μ₅p₂ = 0`).

Without `K̇₀₁ = 0` the second claim fails: `c = (0, c₁)` with `c₁ ∉ {0, p₁}` and `K̇ = −p₂μ₅Δ₁Δ′₂` solves the pair
equations (family (d) of §86.5). The witnesses were found and the claims checked with `sympy` and `Singular`
(saturation of the coefficient ideal of all `relM`).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2PairTable
open SymmetricOctic (lowerVecVal)

noncomputable section

variable {K : Type*} [Field K]

section WitnessR3

variable (μ : Fin 4 → K) (p₁ p₂ : K) (J Kd : Fin 2 → Fin 2 → K) (c : Fin 2 → K)

theorem relM_r3a1 (h0 : μ 0 = 0) (h1 : μ 1 = 0) (h2 : μ 2 = 0) :
    relM μ p₁ p₂ J Kd c ![1, 2, 1, 1, 1, 1, 0, 1, 1, 1, 1] 2 1 =
      (-(c 0 ^ 4 * μ 3)) * (Kd 0 0 + Kd 0 1) := by
  simp [relM, u0MV, s18u3V, s18aV, s18bilV, t48linV, t48upv, t48wv, tauL, lowerVecVal, upLow,
    h0, h1, h2]; ring

theorem relM_r3a2 (h0 : μ 0 = 0) (h1 : μ 1 = 0) (h2 : μ 2 = 0) :
    relM μ p₁ p₂ J Kd c ![1, -1, 2, 2, 2, 1, 0, 1, 1, 1, 0] 3 1 =
      (81 * c 0 ^ 4 * μ 3) * (Kd 0 0 + Kd 0 1 + Kd 1 0 + Kd 1 1 + μ 3 * p₂) := by
  simp [relM, u0MV, s18u3V, s18aV, s18bilV, t48linV, t48upv, t48wv, tauL, lowerVecVal, upLow,
    h0, h1, h2]; ring

theorem relM_r3a3 (h0 : μ 0 = 0) (h1 : μ 1 = 0) (h2 : μ 2 = 0) :
    relM μ p₁ p₂ J Kd c ![0, -1, 0, 0, 0, -1, 1, 0, 1, -1, 1] 3 2 =
      (c 0 ^ 3 * μ 3) * (2 * p₂ * (J 0 0 + J 0 1 + J 1 0 + J 1 1) - c 0 * (Kd 0 0 + Kd 0 1) -
        2 * c 0 * (Kd 1 0 + Kd 1 1)) := by
  simp [relM, u0MV, s18u3V, s18aV, s18bilV, t48linV, t48upv, t48wv, tauL, lowerVecVal, upLow,
    h0, h1, h2]; ring

theorem relM_r3a4 (h0 : μ 0 = 0) (h1 : μ 1 = 0) (h2 : μ 2 = 0) :
    relM μ p₁ p₂ J Kd c ![-1, -1, 0, 0, 2, 1, 1, 0, 1, 0, 1] 3 2 =
      (c 0 ^ 3 * μ 3) * (p₂ * (J 0 0 + J 0 1 + J 1 0 + J 1 1) -
        (3 * c 0 + 2 * c 1) * (Kd 0 0 + Kd 0 1 + Kd 1 0 + Kd 1 1)) := by
  simp [relM, u0MV, s18u3V, s18aV, s18bilV, t48linV, t48upv, t48wv, tauL, lowerVecVal, upLow,
    h0, h1, h2]; ring

theorem relM_r3a5 (h0 : μ 0 = 0) (h1 : μ 1 = 0) (h2 : μ 2 = 0) :
    relM μ p₁ p₂ J Kd c ![1, 2, 1, 1, -1, -1, 1, 0, 1, 0, 1] 3 2 =
      (-(c 0 ^ 3 * μ 3)) * (p₂ * (J 0 0 + J 0 1 + J 1 0 + J 1 1) +
        (3 * c 0 + 2 * c 1) * (Kd 0 0 + Kd 0 1 + Kd 1 0 + Kd 1 1)) := by
  simp [relM, u0MV, s18u3V, s18aV, s18bilV, t48linV, t48upv, t48wv, tauL, lowerVecVal, upLow,
    h0, h1, h2]; ring

theorem relM_r3b1 (h0 : μ 0 = 0) (h1 : μ 1 = 0) (h2 : μ 2 = 0) (hc : c 0 = 0) (hK : Kd 0 1 = 0) :
    relM μ p₁ p₂ J Kd c ![0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 1] 0 1 =
      (-(c 1 ^ 2 * μ 3 * (p₁ - c 1) ^ 2)) * Kd 1 1 := by
  simp [relM, u0MV, s18u3V, s18aV, s18bilV, t48linV, t48upv, t48wv, tauL, lowerVecVal, upLow,
    h0, h1, h2, hc, hK]; ring

theorem relM_r3b2 (h0 : μ 0 = 0) (h1 : μ 1 = 0) (h2 : μ 2 = 0) (hc : c 0 = 0) (hK : Kd 0 1 = 0) :
    relM μ p₁ p₂ J Kd c ![1, 1, 1, 0, 1, 0, 0, 0, 0, 2, -1] 1 0 =
      (-(2 * c 1 ^ 2 * μ 3 * (p₁ - c 1) ^ 2)) * (Kd 1 1 + μ 3 * p₂) := by
  simp [relM, u0MV, s18u3V, s18aV, s18bilV, t48linV, t48upv, t48wv, tauL, lowerVecVal, upLow,
    h0, h1, h2, hc, hK]; ring

end WitnessR3

/-- **The second pair on `{1,2,3,4}` forces `c 0 = 0`** (pair level; `μ = (0, 0, 0, μ₅)`, `μ₅p₂ ≠ 0`). -/
theorem c0_eq_zero_of_relM [CharZero K] {μ : Fin 4 → K} {p₁ p₂ : K} {J Kd : Fin 2 → Fin 2 → K}
    {c : Fin 2 → K} (hrel : ∀ z i j, relM μ p₁ p₂ J Kd c z i j = 0) (h0 : μ 0 = 0) (h1 : μ 1 = 0)
    (h2 : μ 2 = 0) (h3 : μ 3 ≠ 0) (_hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) : c 0 = 0 := by
  by_contra hc
  have n3 : c 0 ^ 3 * μ 3 ≠ 0 := mul_ne_zero (pow_ne_zero 3 hc) h3
  have n4 : c 0 ^ 4 * μ 3 ≠ 0 := mul_ne_zero (pow_ne_zero 4 hc) h3
  have e1 := (mul_eq_zero.mp ((relM_r3a1 μ p₁ p₂ J Kd c h0 h1 h2).symm.trans (hrel _ 2 1))).resolve_left
    (neg_ne_zero.mpr n4)
  have e2 := (mul_eq_zero.mp ((relM_r3a2 μ p₁ p₂ J Kd c h0 h1 h2).symm.trans (hrel _ 3 1))).resolve_left
    (by rw [mul_assoc]; exact mul_ne_zero (by norm_num) n4)
  have e3 := (mul_eq_zero.mp ((relM_r3a3 μ p₁ p₂ J Kd c h0 h1 h2).symm.trans (hrel _ 3 2))).resolve_left n3
  have e4 := (mul_eq_zero.mp ((relM_r3a4 μ p₁ p₂ J Kd c h0 h1 h2).symm.trans (hrel _ 3 2))).resolve_left n3
  have e5 := (mul_eq_zero.mp ((relM_r3a5 μ p₁ p₂ J Kd c h0 h1 h2).symm.trans (hrel _ 3 2))).resolve_left
    (neg_ne_zero.mpr n3)
  have : 2 * (c 0 * μ 3 * p₂) = 0 := by linear_combination 2 * c 0 * e2 + e3 - e4 - e5 - c 0 * e1
  exact mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero hc h3) hp₂) this

/-- **With `K̇₀₁ = 0`, the second pair on `{1,2,3,4}` forces `c 1 ∈ {0, p₁}`** (pair level). -/
theorem c1_of_relM [CharZero K] {μ : Fin 4 → K} {p₁ p₂ : K} {J Kd : Fin 2 → Fin 2 → K}
    {c : Fin 2 → K} (hrel : ∀ z i j, relM μ p₁ p₂ J Kd c z i j = 0) (h0 : μ 0 = 0) (h1 : μ 1 = 0)
    (h2 : μ 2 = 0) (h3 : μ 3 ≠ 0) (_hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hc0 : c 0 = 0)
    (hK : Kd 0 1 = 0) : c 1 = 0 ∨ c 1 = p₁ := by
  by_contra hc
  push Not at hc
  have n : c 1 ^ 2 * μ 3 * (p₁ - c 1) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hc.1) h3) (pow_ne_zero 2 (sub_ne_zero.mpr hc.2.symm))
  have e1 := (mul_eq_zero.mp ((relM_r3b1 μ p₁ p₂ J Kd c h0 h1 h2 hc0 hK).symm.trans
    (hrel _ 0 1))).resolve_left (neg_ne_zero.mpr n)
  have e2 := (mul_eq_zero.mp ((relM_r3b2 μ p₁ p₂ J Kd c h0 h1 h2 hc0 hK).symm.trans
    (hrel _ 1 0))).resolve_left (neg_ne_zero.mpr (by
      rw [show 2 * c 1 ^ 2 * μ 3 * (p₁ - c 1) ^ 2 = 2 * (c 1 ^ 2 * μ 3 * (p₁ - c 1) ^ 2) by ring]
      exact mul_ne_zero two_ne_zero n))
  exact mul_ne_zero h3 hp₂ (by linear_combination e2 - e1)

end

end IntegrableSystems.CubeType.O2ConjS1
