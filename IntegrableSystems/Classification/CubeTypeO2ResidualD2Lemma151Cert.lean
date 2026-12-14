module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Finite Orbit Certificate for Lemma 15.1 (`docs/conjectures/o2-rds-astra.md` §15.1)

Unconditional characteristic-zero proof of `Lemma151Cert`: over any `[Field L] [CharZero L]`
with `u + w + v = 1`, `u ≠ 0`, `v ≠ 0`, no 15-parameter squarefree quadratic form `P` satisfies
polar vanishing `B_P(τ, e_k) = 0`, transverse nonvanishing `∑ m_{ij} ≠ 0`, and common-pivot
proportionality `P(V_j) = r_j P(V_0)` (`j = 1, 2, 3`).

## Proof outline
Evaluating `P(V_j) = r_j P(V_0)` at the polynomial preimage `preimageV0 u w v y` (which satisfies
`V_0(preimageV0 u w v y) = v • y` without inverting `v`) yields homogeneous orbit invariance:
`P(y) = 0 → P(T_j y) = 0` for `j ∈ {0, 1, 2}`, where `T_j = V_{j+1} ∘ preimageV0`.
Starting from the coordinate axes `e_0, …, e_5` (where `P(e_i) = 0` since `P` is squarefree),
four explicit linear combinations of at most 9 orbit equations each force `∑ m_{ij} = 0`:
1. Generic locus (`w ≠ 0`, `u ≠ w`): 8 length-1 orbit equations.
2. Line `w = 0` (`v = 1 - u`): 9 orbit equations (8 length-1 + `T_2(T_0(e_4))`), no exceptional points.
3. Line `w = u` (`v = 1 - 2u`, `3u ≠ 1`): 5 orbit equations (4 length-1 + `T_0(T_0(e_0))`).
4. Point `u = w = v = 1/3`: 6 orbit equations (including `T_2(T_1(T_0(e_0)))`).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ResidualD2Moving

open MvPolynomial

noncomputable section

section Definitions

variable {L : Type*} [CommRing L]

/-- Evaluation of the 15-parameter squarefree quadratic form at `y : Fin 6 → L`. -/
def lemma151QuadEval (c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56 : L)
    (y : Fin 6 → L) : L :=
  c12 * y 0 * y 1 + c13 * y 0 * y 2 + c23 * y 1 * y 2 +
  m14 * y 0 * y 3 + m15 * y 0 * y 4 + m16 * y 0 * y 5 +
  m24 * y 1 * y 3 + m25 * y 1 * y 4 + m26 * y 1 * y 5 +
  m34 * y 2 * y 3 + m35 * y 2 * y 4 + m36 * y 2 * y 5 +
  p45 * y 3 * y 4 + p46 * y 3 * y 5 + p56 * y 4 * y 5

/-- Twice the quadratic form `lemma151QuadEval` after substituting the 6 polar-vanishing
equations `B_P(τ, e_k) = 0`. -/
private def quadEval2 (m14 m15 m16 m24 m25 m26 m34 m35 m36 : L) (y : Fin 6 → L) : L :=
  let r1 := m14 + m15 + m16
  let r2 := m24 + m25 + m26
  let r3 := m34 + m35 + m36
  let c4 := m14 + m24 + m34
  let c5 := m15 + m25 + m35
  let c6 := m16 + m26 + m36
  (-r1 - r2 + r3) * y 0 * y 1 + (-r1 + r2 - r3) * y 0 * y 2 + (r1 - r2 - r3) * y 1 * y 2 +
  2 * (m14 * y 0 * y 3 + m15 * y 0 * y 4 + m16 * y 0 * y 5 +
       m24 * y 1 * y 3 + m25 * y 1 * y 4 + m26 * y 1 * y 5 +
       m34 * y 2 * y 3 + m35 * y 2 * y 4 + m36 * y 2 * y 5) +
  (-c4 - c5 + c6) * y 3 * y 4 + (-c4 + c5 - c6) * y 3 * y 5 + (c4 - c5 - c6) * y 4 * y 5

/-- Scalar action of the four linear upper maps `V_0, V_1, V_2, V_3` on `Fin 6 → L`. -/
def lemma151PureVEval (u w v : L) : Fin 4 → (Fin 6 → L) → (Fin 6 → L) :=
  fun j x =>
    let p := u * x 0 + w * x 1 + v * x 3
    let q := u * x 0 + w * x 2 + v * x 4
    let r := u * x 1 + w * x 2 + v * x 5
    let s := u * x 3 + w * x 4 + v * x 5
    (![![x 0, x 1, x 2, p, q, r],
       ![x 0, x 3, x 4, p, q, s],
       ![x 1, x 3, x 5, p, r, s],
       ![x 2, x 4, x 5, q, r, s]] : Fin 4 → Fin 6 → L) j

/-- Polynomial preimage `v * V_0⁻¹` on `Fin 6 → L` (requires no division by `v`). -/
private def preimageV0 (u w v : L) (y : Fin 6 → L) : Fin 6 → L :=
  ![v * y 0, v * y 1, v * y 2,
    y 3 - u * y 0 - w * y 1,
    y 4 - u * y 0 - w * y 2,
    y 5 - u * y 1 - w * y 2]

/-- The three polynomial orbit operators `T_j = V_{j+1} ∘ (v * V_0⁻¹)` (`j : Fin 3`). -/
private def orbitT (u w v : L) (j : Fin 3) (y : Fin 6 → L) : Fin 6 → L :=
  let d := y 3 - u * y 0 - w * y 1
  let e := y 4 - u * y 0 - w * y 2
  let h := y 5 - u * y 1 - w * y 2
  let s := u * d + w * e + v * h
  match j with
  | ⟨0, _⟩ => ![v * y 0, d, e, v * y 3, v * y 4, s]
  | ⟨1, _⟩ => ![v * y 1, d, h, v * y 3, v * y 5, s]
  | ⟨2, _⟩ => ![v * y 2, e, h, v * y 4, v * y 5, s]

private def e0 : Fin 6 → L := ![1, 0, 0, 0, 0, 0]
private def e1 : Fin 6 → L := ![0, 1, 0, 0, 0, 0]
private def e2 : Fin 6 → L := ![0, 0, 1, 0, 0, 0]
private def e3 : Fin 6 → L := ![0, 0, 0, 1, 0, 0]
private def e4 : Fin 6 → L := ![0, 0, 0, 0, 1, 0]
private def e5 : Fin 6 → L := ![0, 0, 0, 0, 0, 1]

/-- Transparent copy of `pureV` (definitionally equal to `O2ResidualD2Moving.pureV`). -/
def lemma151PureV (u w v : L) : Fin 4 → Fin 6 → MvPolynomial (Fin 6) L :=
  let p : MvPolynomial (Fin 6) L := C u * X 0 + C w * X 1 + C v * X 3
  let q : MvPolynomial (Fin 6) L := C u * X 0 + C w * X 2 + C v * X 4
  let r : MvPolynomial (Fin 6) L := C u * X 1 + C w * X 2 + C v * X 5
  let s : MvPolynomial (Fin 6) L := C u * X 3 + C w * X 4 + C v * X 5
  ![![X 0, X 1, X 2, p, q, r],
    ![X 0, X 3, X 4, p, q, s],
    ![X 1, X 3, X 5, p, r, s],
    ![X 2, X 4, X 5, q, r, s]]

/-- Transparent copy of `quadForm15` (definitionally equal to `O2ResidualD2Moving.quadForm15`). -/
def lemma151QuadForm15
    (c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56 : L) :
    MvPolynomial (Fin 6) L :=
  C c12 * X 0 * X 1 + C c13 * X 0 * X 2 + C c23 * X 1 * X 2 +
  C m14 * X 0 * X 3 + C m15 * X 0 * X 4 + C m16 * X 0 * X 5 +
  C m24 * X 1 * X 3 + C m25 * X 1 * X 4 + C m26 * X 1 * X 5 +
  C m34 * X 2 * X 3 + C m35 * X 2 * X 4 + C m36 * X 2 * X 5 +
  C p45 * X 3 * X 4 + C p46 * X 3 * X 5 + C p56 * X 4 * X 5

private lemma pureVEval_zero_preimageV0 (u w v : L) (y : Fin 6 → L) :
    lemma151PureVEval u w v 0 (preimageV0 u w v y) = fun i => v * y i := by
  ext i
  fin_cases i <;> simp [lemma151PureVEval, preimageV0] <;> ring

private lemma pureVEval_succ_preimageV0 (u w v : L) (j : Fin 3) (y : Fin 6 → L) :
    lemma151PureVEval u w v j.succ (preimageV0 u w v y) = orbitT u w v j y := by
  ext i
  fin_cases j <;> fin_cases i <;> simp [lemma151PureVEval, preimageV0, orbitT] <;> ring

private lemma quadEval_smul (c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56 : L)
    (v : L) (y : Fin 6 → L) :
    lemma151QuadEval c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56
      (fun i => v * y i) =
      v ^ 2 * lemma151QuadEval c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56 y := by
  simp only [lemma151QuadEval]
  ring

private lemma quadEval2_eq_two_mul_quadEval
    {c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56 : L}
    (hc1 : c12 + c13 + m14 + m15 + m16 = 0)
    (hc2 : c12 + c23 + m24 + m25 + m26 = 0)
    (hc3 : c13 + c23 + m34 + m35 + m36 = 0)
    (hp4 : m14 + m24 + m34 + p45 + p46 = 0)
    (hp5 : m15 + m25 + m35 + p45 + p56 = 0)
    (hp6 : m16 + m26 + m36 + p46 + p56 = 0)
    (y : Fin 6 → L) :
    quadEval2 m14 m15 m16 m24 m25 m26 m34 m35 m36 y =
      2 * lemma151QuadEval c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56 y := by
  simp only [quadEval2, lemma151QuadEval]
  linear_combination
    -y 0 * y 1 * (hc1 + hc2 - hc3) - y 0 * y 2 * (hc1 - hc2 + hc3) - y 1 * y 2 * (-hc1 + hc2 + hc3)
    - y 3 * y 4 * (hp4 + hp5 - hp6) - y 3 * y 5 * (hp4 - hp5 + hp6) - y 4 * y 5 * (-hp4 + hp5 + hp6)

private lemma eval_aeval_lemma151PureV_quadForm15
    (u w v c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56 : L)
    (j : Fin 4) (x : Fin 6 → L) :
    eval x (aeval (lemma151PureV u w v j)
      (lemma151QuadForm15 c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56)) =
    lemma151QuadEval c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56
      (lemma151PureVEval u w v j x) := by
  fin_cases j <;>
    simp [lemma151QuadForm15, lemma151QuadEval, lemma151PureV, lemma151PureVEval,
      MvPolynomial.algebraMap_eq]

end Definitions

section Regimes

variable {L : Type*} [Field L]

/-- Regime 1 (generic locus `w ≠ 0`, `w ≠ u`): 8 length-1 orbit equations force `∑ m_{ij} = 0`. -/
private lemma regime_generic
    (u v m14 m15 m16 m24 m25 m26 m34 m35 m36 : L)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv1 : u + v - 1 ≠ 0) (h2uv1 : 2 * u + v - 1 ≠ 0)
    (h10 : quadEval2 m14 m15 m16 m24 m25 m26 m34 m35 m36 (orbitT u (1 - u - v) v 0 e0) = 0)
    (h11 : quadEval2 m14 m15 m16 m24 m25 m26 m34 m35 m36 (orbitT u (1 - u - v) v 0 e1) = 0)
    (h13 : quadEval2 m14 m15 m16 m24 m25 m26 m34 m35 m36 (orbitT u (1 - u - v) v 0 e3) = 0)
    (h14 : quadEval2 m14 m15 m16 m24 m25 m26 m34 m35 m36 (orbitT u (1 - u - v) v 0 e4) = 0)
    (h25 : quadEval2 m14 m15 m16 m24 m25 m26 m34 m35 m36 (orbitT u (1 - u - v) v 1 e5) = 0)
    (h31 : quadEval2 m14 m15 m16 m24 m25 m26 m34 m35 m36 (orbitT u (1 - u - v) v 2 e1) = 0)
    (h32 : quadEval2 m14 m15 m16 m24 m25 m26 m34 m35 m36 (orbitT u (1 - u - v) v 2 e2) = 0)
    (h34 : quadEval2 m14 m15 m16 m24 m25 m26 m34 m35 m36 (orbitT u (1 - u - v) v 2 e4) = 0) :
    m14 + m15 + m16 + m24 + m25 + m26 + m34 + m35 + m36 = 0 := by
  have hprod : u ^ 2 * v * (u + v - 1) * (2 * u + v - 1) ^ 2 *
      (m14 + m15 + m16 + m24 + m25 + m26 + m34 + m35 + m36) = 0 := by
    simp only [quadEval2, orbitT, e0, e1, e2, e3, e4, e5,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at h10 h11 h13 h14 h25 h31 h32 h34
    linear_combination
      u * (u - 1) * (u + v - 1) * (2 * u + v - 1) * h10
      - u * (2 * u + v - 1) * (u ^ 2 + u - v ^ 2 + 2 * v - 1) * h11
      + u ^ 2 * (u - 1) * (u + v - 1) * (u + 2 * v - 1) * h13
      - u ^ 2 * (u - 1) * (u + v - 1) * (2 * u + v - 1) * h14
      + u ^ 2 * (u - 1) * (u + v - 1) * (2 * u + v - 1) * h25
      + (u + v - 1) * (2 * u + v - 1) * (u ^ 2 + u - v ^ 2 + 2 * v - 1) * h31
      - u ^ 2 * (u + v) * (2 * u + v - 1) * h32
      - u ^ 2 * (u - 1) * (u + v - 1) * (u + 2 * v - 1) * h34
  have hcoef : u ^ 2 * v * (u + v - 1) * (2 * u + v - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hu) hv) huv1) (pow_ne_zero 2 h2uv1)
  exact (mul_eq_zero.mp hprod).resolve_left hcoef

/-- Regime 2 (line `w = 0`, `v = 1 - u`): 9 orbit equations force `∑ m_{ij} = 0` unconditionally. -/
private lemma regime_w_zero
    (u m14 m15 m16 m24 m25 m26 m34 m35 m36 : L)
    (hu : u ≠ 0) (hu1 : u - 1 ≠ 0)
    (h10 : quadEval2 m14 m15 m16 m24 m25 m26 m34 m35 m36 (orbitT u 0 (1 - u) 0 e0) = 0)
    (h13 : quadEval2 m14 m15 m16 m24 m25 m26 m34 m35 m36 (orbitT u 0 (1 - u) 0 e3) = 0)
    (h14 : quadEval2 m14 m15 m16 m24 m25 m26 m34 m35 m36 (orbitT u 0 (1 - u) 0 e4) = 0)
    (h20 : quadEval2 m14 m15 m16 m24 m25 m26 m34 m35 m36 (orbitT u 0 (1 - u) 1 e0) = 0)
    (h21 : quadEval2 m14 m15 m16 m24 m25 m26 m34 m35 m36 (orbitT u 0 (1 - u) 1 e1) = 0)
    (h25 : quadEval2 m14 m15 m16 m24 m25 m26 m34 m35 m36 (orbitT u 0 (1 - u) 1 e5) = 0)
    (h31 : quadEval2 m14 m15 m16 m24 m25 m26 m34 m35 m36 (orbitT u 0 (1 - u) 2 e1) = 0)
    (h34 : quadEval2 m14 m15 m16 m24 m25 m26 m34 m35 m36 (orbitT u 0 (1 - u) 2 e4) = 0)
    (h3_14 : quadEval2 m14 m15 m16 m24 m25 m26 m34 m35 m36
      (orbitT u 0 (1 - u) 2 (orbitT u 0 (1 - u) 0 e4)) = 0) :
    m14 + m15 + m16 + m24 + m25 + m26 + m34 + m35 + m36 = 0 := by
  have hprod : u ^ 3 * (u - 1) ^ 2 *
      (m14 + m15 + m16 + m24 + m25 + m26 + m34 + m35 + m36) = 0 := by
    simp only [quadEval2, orbitT, e0, e1, e3, e4, e5,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at h10 h13 h14 h20 h21 h25 h31 h34 h3_14
    linear_combination
      -u * (u - 1) ^ 2 * h10
      + u * (u - 1) ^ 3 * h13
      + u ^ 3 * (u - 1) * h14
      + (u - 1) ^ 2 * h20
      - u * (u - 1) * h21
      - u * (u - 1) * (u ^ 2 - u + 1) * h25
      + (u - 1) * h31
      - u * (u - 1) ^ 3 * h34
      - u * h3_14
  have hcoef : u ^ 3 * (u - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 hu) (pow_ne_zero 2 hu1)
  exact (mul_eq_zero.mp hprod).resolve_left hcoef

/-- Regime 3 (line `w = u`, `v = 1 - 2u`, `3u ≠ 1`): 5 orbit equations force `∑ m_{ij} = 0`. -/
private lemma regime_w_eq_u
    (u m14 m15 m16 m24 m25 m26 m34 m35 m36 : L)
    (hu : u ≠ 0) (h2u1 : 2 * u - 1 ≠ 0) (h3u1 : 3 * u - 1 ≠ 0)
    (h10 : quadEval2 m14 m15 m16 m24 m25 m26 m34 m35 m36 (orbitT u u (1 - 2 * u) 0 e0) = 0)
    (h11 : quadEval2 m14 m15 m16 m24 m25 m26 m34 m35 m36 (orbitT u u (1 - 2 * u) 0 e1) = 0)
    (h12 : quadEval2 m14 m15 m16 m24 m25 m26 m34 m35 m36 (orbitT u u (1 - 2 * u) 0 e2) = 0)
    (h21 : quadEval2 m14 m15 m16 m24 m25 m26 m34 m35 m36 (orbitT u u (1 - 2 * u) 1 e1) = 0)
    (h1_10 : quadEval2 m14 m15 m16 m24 m25 m26 m34 m35 m36
      (orbitT u u (1 - 2 * u) 0 (orbitT u u (1 - 2 * u) 0 e0)) = 0) :
    m14 + m15 + m16 + m24 + m25 + m26 + m34 + m35 + m36 = 0 := by
  have hprod : u ^ 3 * (2 * u - 1) * (3 * u - 1) *
      (m14 + m15 + m16 + m24 + m25 + m26 + m34 + m35 + m36) = 0 := by
    simp only [quadEval2, orbitT, e0, e1, e2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at h10 h11 h12 h21 h1_10
    linear_combination
      (u - 1) * (5 * u ^ 2 - 5 * u + 1) * h10
      - 2 * u ^ 2 * (3 * u - 1) * h11
      - 2 * u ^ 2 * (3 * u - 1) * h12
      - 2 * u ^ 3 * h21
      + (1 - u) * h1_10
  have hcoef : u ^ 3 * (2 * u - 1) * (3 * u - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hu) h2u1) h3u1
  exact (mul_eq_zero.mp hprod).resolve_left hcoef

/-- Regime 4 (point `u = w = v = 1/3`): 6 orbit equations force `∑ m_{ij} = 0`. -/
private lemma regime_third [CharZero L]
    (m14 m15 m16 m24 m25 m26 m34 m35 m36 : L)
    (h11 : quadEval2 m14 m15 m16 m24 m25 m26 m34 m35 m36
      (orbitT (3 : L)⁻¹ (3 : L)⁻¹ (3 : L)⁻¹ 0 e1) = 0)
    (h13 : quadEval2 m14 m15 m16 m24 m25 m26 m34 m35 m36
      (orbitT (3 : L)⁻¹ (3 : L)⁻¹ (3 : L)⁻¹ 0 e3) = 0)
    (h2_10 : quadEval2 m14 m15 m16 m24 m25 m26 m34 m35 m36
      (orbitT (3 : L)⁻¹ (3 : L)⁻¹ (3 : L)⁻¹ 1
        (orbitT (3 : L)⁻¹ (3 : L)⁻¹ (3 : L)⁻¹ 0 e0)) = 0)
    (h2_11 : quadEval2 m14 m15 m16 m24 m25 m26 m34 m35 m36
      (orbitT (3 : L)⁻¹ (3 : L)⁻¹ (3 : L)⁻¹ 1
        (orbitT (3 : L)⁻¹ (3 : L)⁻¹ (3 : L)⁻¹ 0 e1)) = 0)
    (h2_12 : quadEval2 m14 m15 m16 m24 m25 m26 m34 m35 m36
      (orbitT (3 : L)⁻¹ (3 : L)⁻¹ (3 : L)⁻¹ 1
        (orbitT (3 : L)⁻¹ (3 : L)⁻¹ (3 : L)⁻¹ 0 e2)) = 0)
    (h3_210 : quadEval2 m14 m15 m16 m24 m25 m26 m34 m35 m36
      (orbitT (3 : L)⁻¹ (3 : L)⁻¹ (3 : L)⁻¹ 2
        (orbitT (3 : L)⁻¹ (3 : L)⁻¹ (3 : L)⁻¹ 1
          (orbitT (3 : L)⁻¹ (3 : L)⁻¹ (3 : L)⁻¹ 0 e0))) = 0) :
    m14 + m15 + m16 + m24 + m25 + m26 + m34 + m35 + m36 = 0 := by
  have h3ne : (3 : L) ≠ 0 := by norm_num
  have hcomb :
      81 * quadEval2 m14 m15 m16 m24 m25 m26 m34 m35 m36
        (orbitT (3 : L)⁻¹ (3 : L)⁻¹ (3 : L)⁻¹ 0 e1)
      - 36 * quadEval2 m14 m15 m16 m24 m25 m26 m34 m35 m36
        (orbitT (3 : L)⁻¹ (3 : L)⁻¹ (3 : L)⁻¹ 0 e3)
      + 243 * quadEval2 m14 m15 m16 m24 m25 m26 m34 m35 m36
        (orbitT (3 : L)⁻¹ (3 : L)⁻¹ (3 : L)⁻¹ 1
          (orbitT (3 : L)⁻¹ (3 : L)⁻¹ (3 : L)⁻¹ 0 e0))
      + 243 * quadEval2 m14 m15 m16 m24 m25 m26 m34 m35 m36
        (orbitT (3 : L)⁻¹ (3 : L)⁻¹ (3 : L)⁻¹ 1
          (orbitT (3 : L)⁻¹ (3 : L)⁻¹ (3 : L)⁻¹ 0 e1))
      + 243 * quadEval2 m14 m15 m16 m24 m25 m26 m34 m35 m36
        (orbitT (3 : L)⁻¹ (3 : L)⁻¹ (3 : L)⁻¹ 1
          (orbitT (3 : L)⁻¹ (3 : L)⁻¹ (3 : L)⁻¹ 0 e2))
      + 6561 * quadEval2 m14 m15 m16 m24 m25 m26 m34 m35 m36
        (orbitT (3 : L)⁻¹ (3 : L)⁻¹ (3 : L)⁻¹ 2
          (orbitT (3 : L)⁻¹ (3 : L)⁻¹ (3 : L)⁻¹ 1
            (orbitT (3 : L)⁻¹ (3 : L)⁻¹ (3 : L)⁻¹ 0 e0))) = 0 := by
    rw [h11, h13, h2_10, h2_11, h2_12, h3_210]
    ring
  simp only [quadEval2, orbitT, e0, e1, e2, e3,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hcomb
  have hgoal : (3 : L) ^ 8 * (m14 + m15 + m16 + m24 + m25 + m26 + m34 + m35 + m36) = 0 := by
    have hsc := congrArg (fun z => (3 : L) ^ 8 * z) hcomb
    simp only [mul_zero] at hsc
    field_simp [h3ne] at hsc
    linear_combination hsc
  exact (mul_eq_zero.mp hgoal).resolve_left (pow_ne_zero 8 h3ne)

end Regimes

section MainProof

variable {L : Type*} [Field L] [CharZero L]

/-- Pure scalar form of Lemma 15.1 (evaluation on `Fin 6 → L`). -/
theorem lemma151_eval_false
    (u w v : L) (hsum : u + w + v = 1) (hu : u ≠ 0) (hv : v ≠ 0)
    (c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56 : L)
    (hc1 : c12 + c13 + m14 + m15 + m16 = 0)
    (hc2 : c12 + c23 + m24 + m25 + m26 = 0)
    (hc3 : c13 + c23 + m34 + m35 + m36 = 0)
    (hp4 : m14 + m24 + m34 + p45 + p46 = 0)
    (hp5 : m15 + m25 + m35 + p45 + p56 = 0)
    (hp6 : m16 + m26 + m36 + p46 + p56 = 0)
    (hS : m14 + m15 + m16 + m24 + m25 + m26 + m34 + m35 + m36 ≠ 0)
    (hprop : ∃ r1 r2 r3 : L,
      (∀ x : Fin 6 → L,
        lemma151QuadEval c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56
          (lemma151PureVEval u w v 1 x) =
        r1 * lemma151QuadEval c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56
          (lemma151PureVEval u w v 0 x)) ∧
      (∀ x : Fin 6 → L,
        lemma151QuadEval c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56
          (lemma151PureVEval u w v 2 x) =
        r2 * lemma151QuadEval c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56
          (lemma151PureVEval u w v 0 x)) ∧
      (∀ x : Fin 6 → L,
        lemma151QuadEval c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56
          (lemma151PureVEval u w v 3 x) =
        r3 * lemma151QuadEval c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56
          (lemma151PureVEval u w v 0 x))) :
    False := by
  rcases hprop with ⟨r1, r2, r3, hr1, hr2, hr3⟩
  let Q := lemma151QuadEval c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56
  let Q2 := quadEval2 m14 m15 m16 m24 m25 m26 m34 m35 m36
  let T := orbitT u w v
  have hQ2_of_Q : ∀ y : Fin 6 → L, Q y = 0 → Q2 y = 0 := fun y hy => by
    have hy' : lemma151QuadEval c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56 y = 0 :=
      hy
    change quadEval2 m14 m15 m16 m24 m25 m26 m34 m35 m36 y = 0
    rw [quadEval2_eq_two_mul_quadEval hc1 hc2 hc3 hp4 hp5 hp6 y, hy', mul_zero]
  have hstep : ∀ (j : Fin 3) (y : Fin 6 → L), Q y = 0 → Q (T j y) = 0 := fun j y hy => by
    have hy' : lemma151QuadEval c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56 y = 0 :=
      hy
    change lemma151QuadEval c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56
      (orbitT u w v j y) = 0
    rw [← pureVEval_succ_preimageV0 u w v j y]
    fin_cases j
    · change lemma151QuadEval c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56
        (lemma151PureVEval u w v 1 (preimageV0 u w v y)) = 0
      rw [hr1 (preimageV0 u w v y), pureVEval_zero_preimageV0, quadEval_smul, hy', mul_zero,
        mul_zero]
    · change lemma151QuadEval c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56
        (lemma151PureVEval u w v 2 (preimageV0 u w v y)) = 0
      rw [hr2 (preimageV0 u w v y), pureVEval_zero_preimageV0, quadEval_smul, hy', mul_zero,
        mul_zero]
    · change lemma151QuadEval c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56
        (lemma151PureVEval u w v 3 (preimageV0 u w v y)) = 0
      rw [hr3 (preimageV0 u w v y), pureVEval_zero_preimageV0, quadEval_smul, hy', mul_zero,
        mul_zero]
  have he0 : Q e0 = 0 := by simp [Q, lemma151QuadEval, e0]
  have he1 : Q e1 = 0 := by simp [Q, lemma151QuadEval, e1]
  have he2 : Q e2 = 0 := by simp [Q, lemma151QuadEval, e2]
  have he3 : Q e3 = 0 := by simp [Q, lemma151QuadEval, e3]
  have he4 : Q e4 = 0 := by simp [Q, lemma151QuadEval, e4]
  have he5 : Q e5 = 0 := by simp [Q, lemma151QuadEval, e5]
  have h10 : Q2 (T 0 e0) = 0 := hQ2_of_Q _ (hstep 0 _ he0)
  have h11 : Q2 (T 0 e1) = 0 := hQ2_of_Q _ (hstep 0 _ he1)
  have h12 : Q2 (T 0 e2) = 0 := hQ2_of_Q _ (hstep 0 _ he2)
  have h13 : Q2 (T 0 e3) = 0 := hQ2_of_Q _ (hstep 0 _ he3)
  have h14 : Q2 (T 0 e4) = 0 := hQ2_of_Q _ (hstep 0 _ he4)
  have h20 : Q2 (T 1 e0) = 0 := hQ2_of_Q _ (hstep 1 _ he0)
  have h21 : Q2 (T 1 e1) = 0 := hQ2_of_Q _ (hstep 1 _ he1)
  have h25 : Q2 (T 1 e5) = 0 := hQ2_of_Q _ (hstep 1 _ he5)
  have h31 : Q2 (T 2 e1) = 0 := hQ2_of_Q _ (hstep 2 _ he1)
  have h32 : Q2 (T 2 e2) = 0 := hQ2_of_Q _ (hstep 2 _ he2)
  have h34 : Q2 (T 2 e4) = 0 := hQ2_of_Q _ (hstep 2 _ he4)
  have h3_14 : Q2 (T 2 (T 0 e4)) = 0 := hQ2_of_Q _ (hstep 2 _ (hstep 0 _ he4))
  have h1_10 : Q2 (T 0 (T 0 e0)) = 0 := hQ2_of_Q _ (hstep 0 _ (hstep 0 _ he0))
  have h2_10 : Q2 (T 1 (T 0 e0)) = 0 := hQ2_of_Q _ (hstep 1 _ (hstep 0 _ he0))
  have h2_11 : Q2 (T 1 (T 0 e1)) = 0 := hQ2_of_Q _ (hstep 1 _ (hstep 0 _ he1))
  have h2_12 : Q2 (T 1 (T 0 e2)) = 0 := hQ2_of_Q _ (hstep 1 _ (hstep 0 _ he2))
  have h3_210 : Q2 (T 2 (T 1 (T 0 e0))) = 0 :=
    hQ2_of_Q _ (hstep 2 _ (hstep 1 _ (hstep 0 _ he0)))
  by_cases hw0 : w = 0
  · have hv_eq : v = 1 - u := by linear_combination hsum - hw0
    have hu1 : u - 1 ≠ 0 := fun h => hv (by linear_combination hv_eq - h)
    apply hS
    refine regime_w_zero u m14 m15 m16 m24 m25 m26 m34 m35 m36 hu hu1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp only [Q2, T, hw0, hv_eq] at h10 h13 h14 h20 h21 h25 h31 h34 h3_14
    · exact h10
    · exact h13
    · exact h14
    · exact h20
    · exact h21
    · exact h25
    · exact h31
    · exact h34
    · exact h3_14
  · by_cases hwu : w = u
    · have hv_eq : v = 1 - 2 * u := by linear_combination hsum - hwu
      by_cases h3u : 3 * u = 1
      · have h3ne : (3 : L) ≠ 0 := by norm_num
        have hu_val : u = (3 : L)⁻¹ := by
          apply mul_left_cancel₀ h3ne
          rw [mul_inv_cancel₀ h3ne]
          exact h3u
        have hw_val : w = (3 : L)⁻¹ := by rw [hwu, hu_val]
        have hv_val : v = (3 : L)⁻¹ := by
          rw [hv_eq, hu_val]
          field_simp [h3ne]
          ring
        apply hS
        refine regime_third m14 m15 m16 m24 m25 m26 m34 m35 m36 ?_ ?_ ?_ ?_ ?_ ?_
        all_goals simp only [Q2, T, hu_val, hw_val, hv_val] at h11 h13 h2_10 h2_11 h2_12 h3_210
        · exact h11
        · exact h13
        · exact h2_10
        · exact h2_11
        · exact h2_12
        · exact h3_210
      · have h2u1 : 2 * u - 1 ≠ 0 := fun h => hv (by linear_combination hv_eq - h)
        have h3u1 : 3 * u - 1 ≠ 0 := sub_ne_zero.mpr h3u
        apply hS
        refine regime_w_eq_u u m14 m15 m16 m24 m25 m26 m34 m35 m36 hu h2u1 h3u1 ?_ ?_ ?_ ?_ ?_
        all_goals simp only [Q2, T, hwu, hv_eq] at h10 h11 h12 h21 h1_10
        · exact h10
        · exact h11
        · exact h12
        · exact h21
        · exact h1_10
    · have hw_eq : w = 1 - u - v := by linear_combination hsum
      have huv1 : u + v - 1 ≠ 0 := fun h => hw0 (by linear_combination hw_eq - h)
      have h2uv1 : 2 * u + v - 1 ≠ 0 := fun h => hwu (by linear_combination hw_eq - h)
      apply hS
      refine regime_generic u v m14 m15 m16 m24 m25 m26 m34 m35 m36 hu hv huv1 h2uv1
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals simp only [Q2, T, hw_eq] at h10 h11 h13 h14 h25 h31 h32 h34
      · exact h10
      · exact h11
      · exact h13
      · exact h14
      · exact h25
      · exact h31
      · exact h32
      · exact h34

/-- **Lemma 15.1 (`docs/conjectures/o2-rds-astra.md` §15.1)** — unconditional `MvPolynomial`
theorem whose type is definitionally identical to `O2ResidualD2Moving.Lemma151Cert L`. -/
theorem lemma151_mvpoly_false :
    ∀ (u w v : L), u + w + v = 1 → u ≠ 0 → v ≠ 0 →
    ∀ (c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56 : L),
      c12 + c13 + m14 + m15 + m16 = 0 →
      c12 + c23 + m24 + m25 + m26 = 0 →
      c13 + c23 + m34 + m35 + m36 = 0 →
      m14 + m24 + m34 + p45 + p46 = 0 →
      m15 + m25 + m35 + p45 + p56 = 0 →
      m16 + m26 + m36 + p46 + p56 = 0 →
      m14 + m15 + m16 + m24 + m25 + m26 + m34 + m35 + m36 ≠ 0 →
      (∃ r1 r2 r3 : L,
        aeval (lemma151PureV u w v 1)
          (lemma151QuadForm15 c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56) =
          C r1 * aeval (lemma151PureV u w v 0)
            (lemma151QuadForm15 c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56) ∧
        aeval (lemma151PureV u w v 2)
          (lemma151QuadForm15 c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56) =
          C r2 * aeval (lemma151PureV u w v 0)
            (lemma151QuadForm15 c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56) ∧
        aeval (lemma151PureV u w v 3)
          (lemma151QuadForm15 c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56) =
          C r3 * aeval (lemma151PureV u w v 0)
            (lemma151QuadForm15 c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56)) →
      False := by
  intro u w v hsum hu hv c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56
    hc1 hc2 hc3 hp4 hp5 hp6 hS ⟨r1, r2, r3, h1, h2, h3⟩
  apply lemma151_eval_false u w v hsum hu hv
    c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56
    hc1 hc2 hc3 hp4 hp5 hp6 hS
  refine ⟨r1, r2, r3, ?_, ?_, ?_⟩
  · intro x
    have hx := congrArg (MvPolynomial.eval x) h1
    rw [eval_aeval_lemma151PureV_quadForm15, map_mul, eval_C,
      eval_aeval_lemma151PureV_quadForm15] at hx
    exact hx
  · intro x
    have hx := congrArg (MvPolynomial.eval x) h2
    rw [eval_aeval_lemma151PureV_quadForm15, map_mul, eval_C,
      eval_aeval_lemma151PureV_quadForm15] at hx
    exact hx
  · intro x
    have hx := congrArg (MvPolynomial.eval x) h3
    rw [eval_aeval_lemma151PureV_quadForm15, map_mul, eval_C,
      eval_aeval_lemma151PureV_quadForm15] at hx
    exact hx

end MainProof

end

end IntegrableSystems.CubeType.O2ResidualD2Moving
