module

public import IntegrableSystems.Classification.O2DirectPhase2.Edge2PairBase

/-!
# Phase 2 (`O2-EDGE2-PAIR`): Pure 4-Variable `Q(Y₀, Y₁, Y₂, Y₃)` Classification

Classifies irreducible, full-support, 4-variable multiaffine polynomials `Q(Y₀, Y₁, Y₂, Y₃)`
satisfying the two 2D cancellation laws arising from `Edge2Pair`:
1. `Q` has rank `≤ 2` with equal column/row span across `{Y₀, Y₂} | {Y₁, Y₃}`, i.e.
   `Q = c₁₁ V₁(Y₀, Y₂) V₁(Y₁, Y₃) + c₁₂ V₁(Y₀, Y₂) V₀(Y₁, Y₃) + c₂₁ V₀(Y₀, Y₂) V₁(Y₁, Y₃) + c₂₂ V₀(Y₀, Y₂) V₀(Y₁, Y₃)`.
2. `rename (Equiv.swap 1 2) Q` (`Symmetry.gen 2`) ALSO has rank `≤ 2` with equal span across
   `{Y₀, Y₂} | {Y₁, Y₃}` (i.e. `Q` has rank `≤ 2` with equal span across `{Y₀, Y₁} | {Y₂, Y₃}`).

Main theorem:
* `edge2_Q_linear_or_binomial`: over `[IsAlgClosed K] [CharZero K]`, there exists a single
  invertible Möbius map `γ ∈ GL₂(K)` such that `mobPull4 Q (fun _ ↦ γ)` is either:
  - **Linear:** `a₀ Y₀ + a₁ Y₁ + a₂ Y₂ + a₃ Y₃ + a₄` (`a₀, a₁, a₂, a₃ ≠ 0`), or
  - **Complementary Binomial:** `c₁ ∏_{j ∈ S} Y_j + c₂ ∏_{j ∉ S} Y_j` (`c₁, c₂ ≠ 0`, `S ⊆ Fin 4`).

Pure 4-variable polynomial algebra using `pair_pencil_dichotomy` and 6 explicit 3×3 minors —
ZERO 1-forms, ZERO divisors, ZERO jet tower.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase2

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open O2MainConditional O2ListLevelTwist O2ListEdgeQuad

noncomputable section

variable {K : Type*} [Field K]

/-- Embed a 2-variable polynomial `p(u, v)` into `MvPolynomial (Fin 4) K` at slots `(i, j)`. -/
def embed24 (i j : Fin 4) (p : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 4) K :=
  rename ![i, j] p

/-- Equal-span rank-`≤ 2` decomposition across `{Y₀, Y₂} | {Y₁, Y₃}`:
`Q(Y₀, Y₁, Y₂, Y₃) = c₁₁ V₁(Y₀,Y₂) V₁(Y₁,Y₃) + c₁₂ V₁(Y₀,Y₂) V₀(Y₁,Y₃)
                   + c₂₁ V₀(Y₀,Y₂) V₁(Y₁,Y₃) + c₂₂ V₀(Y₀,Y₂) V₀(Y₁,Y₃)`
with `V₁, V₀` a non-degenerate 2-variable multiaffine pencil and `c₁₁ c₂₂ - c₁₂ c₂₁ ≠ 0`. -/
def EqualSpan02 (Q : MvPolynomial (Fin 4) K) : Prop :=
  ∃ (a11 a10 a01 a00 b11 b10 b01 b00 c11 c12 c21 c22 : K),
    wronskX a11 a10 a01 a00 b11 b10 b01 b00 ≠ (0, 0, 0) ∧
    wronskY a11 a10 a01 a00 b11 b10 b01 b00 ≠ (0, 0, 0) ∧
    c11 * c22 - c12 * c21 ≠ 0 ∧
    let V1 := ma2 a11 a10 a01 a00
    let V0 := ma2 b11 b10 b01 b00
    Q = C c11 * embed24 0 2 V1 * embed24 1 3 V1 +
        C c12 * embed24 0 2 V1 * embed24 1 3 V0 +
        C c21 * embed24 0 2 V0 * embed24 1 3 V1 +
        C c22 * embed24 0 2 V0 * embed24 1 3 V0

/-- Equal-span rank-`≤ 2` across `{Y₀, Y₁} | {Y₂, Y₃}` (i.e. `EqualSpan02` of `swap 1 2` of `Q`). -/
def EqualSpan01 (Q : MvPolynomial (Fin 4) K) : Prop :=
  EqualSpan02 (rename (Equiv.swap 1 2) Q)

/-- The `4 × 4` flattening matrix of `Q : MvPolynomial (Fin 4) K` across `{Y₀, Y₁} | {Y₂, Y₃}`:
row `(i₀, i₁)` is `Y₀^{i₀} Y₁^{i₁}`, column `(j₀, j₁)` is `Y₂^{j₀} Y₃^{j₁}`. -/
def flat01 (Q : MvPolynomial (Fin 4) K) : Matrix (Fin 4) (Fin 4) K :=
  fun i j ↦
    Q.coeff (Finsupp.single 0 (i.val % 2) + Finsupp.single 1 (i.val / 2) +
             Finsupp.single 2 (j.val % 2) + Finsupp.single 3 (j.val / 2))

private theorem fin4_single_eq_iff (a b c d a' b' c' d' : ℕ) :
    (Finsupp.single (0 : Fin 4) a + Finsupp.single 1 b + Finsupp.single 2 c + Finsupp.single 3 d =
     Finsupp.single 0 a' + Finsupp.single 1 b' + Finsupp.single 2 c' + Finsupp.single 3 d') ↔
      (a = a' ∧ b = b' ∧ c = c' ∧ d = d') := by
  constructor
  · intro heq
    have h0 := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) heq
    have h1 := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 1) heq
    have h2 := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 2) heq
    have h3 := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 3) heq
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
      add_zero, zero_add] at h0 h1 h2 h3
    exact ⟨h0, h1, h2, h3⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

private theorem coeff_embed24_01_23 (p11 p10 p01 p00 q11 q10 q01 q00 : K) (i j : Fin 4) :
    (embed24 0 1 (ma2 p11 p10 p01 p00) * embed24 2 3 (ma2 q11 q10 q01 q00)).coeff
      (Finsupp.single 0 (i.val % 2) + Finsupp.single 1 (i.val / 2) +
       Finsupp.single 2 (j.val % 2) + Finsupp.single 3 (j.val / 2)) =
      ![p00, p10, p01, p11] i * ![q00, q10, q01, q11] j := by
  let e (a b c d : ℕ) : Fin 4 →₀ ℕ :=
    Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c + Finsupp.single 3 d
  have hme : ∀ a b c d : ℕ, ∀ r : K,
      monomial (e a b c d) r = C r * X 0 ^ a * X 1 ^ b * X 2 ^ c * X 3 ^ d := by
    intro a b c d r
    simp only [e, X_pow_eq_monomial, C_apply, monomial_mul_monomial, zero_add, mul_one]
  have hexp : embed24 0 1 (ma2 p11 p10 p01 p00) * embed24 2 3 (ma2 q11 q10 q01 q00) =
      monomial (e 1 1 1 1) (p11 * q11) + monomial (e 1 1 1 0) (p11 * q10) +
      monomial (e 1 1 0 1) (p11 * q01) + monomial (e 1 1 0 0) (p11 * q00) +
      monomial (e 1 0 1 1) (p10 * q11) + monomial (e 1 0 1 0) (p10 * q10) +
      monomial (e 1 0 0 1) (p10 * q01) + monomial (e 1 0 0 0) (p10 * q00) +
      monomial (e 0 1 1 1) (p01 * q11) + monomial (e 0 1 1 0) (p01 * q10) +
      monomial (e 0 1 0 1) (p01 * q01) + monomial (e 0 1 0 0) (p01 * q00) +
      monomial (e 0 0 1 1) (p00 * q11) + monomial (e 0 0 1 0) (p00 * q10) +
      monomial (e 0 0 0 1) (p00 * q01) + monomial (e 0 0 0 0) (p00 * q00) := by
    simp only [hme, embed24, ma2, map_add, map_mul, rename_C, rename_X, Matrix.cons_val,
      pow_zero, pow_one, mul_one]
    ring
  rw [hexp]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, e, fin4_single_eq_iff]
  fin_cases i <;> fin_cases j <;> simp

private theorem coeff_embed24_02_13 (p11 p10 p01 p00 q11 q10 q01 q00 : K) (i j : Fin 4) :
    (embed24 0 2 (ma2 p11 p10 p01 p00) * embed24 1 3 (ma2 q11 q10 q01 q00)).coeff
      (Finsupp.single 0 (i.val % 2) + Finsupp.single 1 (i.val / 2) +
       Finsupp.single 2 (j.val % 2) + Finsupp.single 3 (j.val / 2)) =
      (if i.val % 2 = 0 then (if j.val % 2 = 0 then p00 else p01) else (if j.val % 2 = 0 then p10 else p11)) *
      (if i.val / 2 = 0 then (if j.val / 2 = 0 then q00 else q01) else (if j.val / 2 = 0 then q10 else q11)) := by
  let e (a b c d : ℕ) : Fin 4 →₀ ℕ :=
    Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c + Finsupp.single 3 d
  have hme : ∀ a b c d : ℕ, ∀ r : K,
      monomial (e a b c d) r = C r * X 0 ^ a * X 1 ^ b * X 2 ^ c * X 3 ^ d := by
    intro a b c d r
    simp only [e, X_pow_eq_monomial, C_apply, monomial_mul_monomial, zero_add, mul_one]
  have hexp : embed24 0 2 (ma2 p11 p10 p01 p00) * embed24 1 3 (ma2 q11 q10 q01 q00) =
      monomial (e 1 1 1 1) (p11 * q11) + monomial (e 1 1 1 0) (p11 * q10) +
      monomial (e 1 0 1 1) (p11 * q01) + monomial (e 1 0 1 0) (p11 * q00) +
      monomial (e 1 1 0 1) (p10 * q11) + monomial (e 1 1 0 0) (p10 * q10) +
      monomial (e 1 0 0 1) (p10 * q01) + monomial (e 1 0 0 0) (p10 * q00) +
      monomial (e 0 1 1 1) (p01 * q11) + monomial (e 0 1 1 0) (p01 * q10) +
      monomial (e 0 0 1 1) (p01 * q01) + monomial (e 0 0 1 0) (p01 * q00) +
      monomial (e 0 1 0 1) (p00 * q11) + monomial (e 0 1 0 0) (p00 * q10) +
      monomial (e 0 0 0 1) (p00 * q01) + monomial (e 0 0 0 0) (p00 * q00) := by
    simp only [hme, embed24, ma2, map_add, map_mul, rename_C, rename_X, Matrix.cons_val,
      pow_zero, pow_one, mul_one]
    ring
  rw [hexp]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, e, fin4_single_eq_iff]
  fin_cases i <;> fin_cases j <;> simp

/-- Helper: `mobPull4` on `embed24 i j (ma2 ...)` acts by `mobPull2`! -/
theorem mobPull4_const_embed24 (g : K × K × K × K)
    (a11 a10 a01 a00 b11 b10 b01 b00 c11 c12 c21 c22 : K) :
    mobPull4
      (C c11 * embed24 0 2 (ma2 a11 a10 a01 a00) * embed24 1 3 (ma2 a11 a10 a01 a00) +
       C c12 * embed24 0 2 (ma2 a11 a10 a01 a00) * embed24 1 3 (ma2 b11 b10 b01 b00) +
       C c21 * embed24 0 2 (ma2 b11 b10 b01 b00) * embed24 1 3 (ma2 a11 a10 a01 a00) +
       C c22 * embed24 0 2 (ma2 b11 b10 b01 b00) * embed24 1 3 (ma2 b11 b10 b01 b00))
      (fun _ ↦ g) =
      C c11 * embed24 0 2 (mobPull2 g a11 a10 a01 a00) * embed24 1 3 (mobPull2 g a11 a10 a01 a00) +
      C c12 * embed24 0 2 (mobPull2 g a11 a10 a01 a00) * embed24 1 3 (mobPull2 g b11 b10 b01 b00) +
      C c21 * embed24 0 2 (mobPull2 g b11 b10 b01 b00) * embed24 1 3 (mobPull2 g a11 a10 a01 a00) +
      C c22 * embed24 0 2 (mobPull2 g b11 b10 b01 b00) * embed24 1 3 (mobPull2 g b11 b10 b01 b00) := by
  have hadd : ∀ P Q : MvPolynomial (Fin 4) K,
      mobPull4 (P + Q) (fun _ ↦ g) = mobPull4 P (fun _ ↦ g) + mobPull4 Q (fun _ ↦ g) := fun P Q ↦ by
    simp only [mobPull4, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  have hsmul : ∀ (r : K) (P : MvPolynomial (Fin 4) K),
      mobPull4 (C r * P) (fun _ ↦ g) = C r * mobPull4 P (fun _ ↦ g) := fun r P ↦ by
    simp only [mobPull4, coeff_C_mul, map_mul, mul_assoc, Finset.mul_sum]
  have hprod : ∀ p11 p10 p01 p00 q11 q10 q01 q00 : K,
      mobPull4 (embed24 0 2 (ma2 p11 p10 p01 p00) * embed24 1 3 (ma2 q11 q10 q01 q00)) (fun _ ↦ g) =
        embed24 0 2 (mobPull2 g p11 p10 p01 p00) * embed24 1 3 (mobPull2 g q11 q10 q01 q00) := by
    intro p11 p10 p01 p00 q11 q10 q01 q00
    -- Write both sides explicitly as sums over the 16 subsets `S : Finset (Fin 4)` via `Fintype.prod_add`!
    let L : Fin 4 → MvPolynomial (Fin 4) K := fun j ↦ C g.1 * X j + C g.2.1
    let D : Fin 4 → MvPolynomial (Fin 4) K := fun j ↦ C g.2.2.1 * X j + C g.2.2.2
    have hRHS : embed24 0 2 (mobPull2 g p11 p10 p01 p00) * embed24 1 3 (mobPull2 g q11 q10 q01 q00) =
        (C p11 * L 0 * L 2 + C p10 * L 0 * D 2 + C p01 * D 0 * L 2 + C p00 * D 0 * D 2) *
        (C q11 * L 1 * L 3 + C q10 * L 1 * D 3 + C q01 * D 1 * L 3 + C q00 * D 1 * D 3) := by
      simp only [embed24, mobPull2, L, D, map_add, map_mul, rename_C, rename_X, Matrix.cons_val]
    rw [hRHS, mobPull4]
    have hcoeff_S : ∀ S : Finset (Fin 4),
        (embed24 0 2 (ma2 p11 p10 p01 p00) * embed24 1 3 (ma2 q11 q10 q01 q00)).coeff
          (∑ j ∈ S, Finsupp.single j 1) =
          (if (0 : Fin 4) ∈ S then (if (2 : Fin 4) ∈ S then p11 else p10) else (if (2 : Fin 4) ∈ S then p01 else p00)) *
          (if (1 : Fin 4) ∈ S then (if (3 : Fin 4) ∈ S then q11 else q10) else (if (3 : Fin 4) ∈ S then q01 else q00)) := by
      intro S
      let i : Fin 4 := ⟨(if (0 : Fin 4) ∈ S then 1 else 0) + 2 * (if (1 : Fin 4) ∈ S then 1 else 0), by split_ifs <;> omega⟩
      let j : Fin 4 := ⟨(if (2 : Fin 4) ∈ S then 1 else 0) + 2 * (if (3 : Fin 4) ∈ S then 1 else 0), by split_ifs <;> omega⟩
      have hsum : ∑ k ∈ S, Finsupp.single k 1 =
          Finsupp.single 0 (i.val % 2) + Finsupp.single 1 (i.val / 2) +
          Finsupp.single 2 (j.val % 2) + Finsupp.single 3 (j.val / 2) := by
        ext k
        simp only [Finsupp.finsetSum_apply, Finsupp.add_apply, Finsupp.single_apply,
          Finset.sum_boole, Finset.filter_eq', i, j]
        fin_cases k
        · by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;> simp [h0, h1]
        · by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;> simp [h0, h1]
        · by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;> simp [h2, h3]
        · by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;> simp [h2, h3]
      rw [hsum, coeff_embed24_02_13]
      simp only [i, j]
      by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
        by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
        simp [h0, h1, h2, h3]
    -- Sum over `S : Finset (Fin 4)` splits as `Fin 4 × Fin 4` via `(i, j)` or `Finset.powerset`!
    -- Just compute the 16-element sum via `S ↦ (0 ∈ S, 1 ∈ S, 2 ∈ S, 3 ∈ S)` (using `Fintype.sum_equiv`)!
    have hmem : ∀ (a b : Fin 4) (p : Prop) [Decidable p],
        a ∈ (if p then ({b} : Finset (Fin 4)) else ∅) ↔ p ∧ a = b := fun a b p _ ↦ by
      split_ifs <;> simp [*]
    let eB : Finset (Fin 4) ≃ Bool × Bool × Bool × Bool :=
      { toFun := fun S ↦ (decide ((0 : Fin 4) ∈ S), decide ((1 : Fin 4) ∈ S), decide ((2 : Fin 4) ∈ S), decide ((3 : Fin 4) ∈ S))
        invFun := fun b ↦
          (if b.1 then {0} else ∅) ∪ (if b.2.1 then {1} else ∅) ∪
          (if b.2.2.1 then {2} else ∅) ∪ (if b.2.2.2 then {3} else ∅)
        left_inv := fun S ↦ by ext k; fin_cases k <;> simp [hmem]
        right_inv := fun ⟨b0, b1, b2, b3⟩ ↦ by cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide }
    rw [Fintype.sum_equiv eB _ (fun b ↦
        C ((if b.1 then (if b.2.2.1 then p11 else p10) else (if b.2.2.1 then p01 else p00)) *
           (if b.2.1 then (if b.2.2.2 then q11 else q10) else (if b.2.2.2 then q01 else q00))) *
        (if b.1 then L 0 else D 0) * (if b.2.1 then L 1 else D 1) *
        (if b.2.2.1 then L 2 else D 2) * (if b.2.2.2 then L 3 else D 3))]
    · simp only [Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, map_mul]
      ring
    · intro S
      rw [hcoeff_S S]
      have hpr : (∏ j ∈ S, (C g.1 * X j + C g.2.1)) * (∏ j ∈ Sᶜ, (C g.2.2.1 * X j + C g.2.2.2)) =
          ∏ j : Fin 4, (if j ∈ S then L j else D j) := by
        rw [← Finset.prod_mul_prod_compl S (fun j : Fin 4 ↦ if j ∈ S then L j else D j)]
        congr 1
        · exact Finset.prod_congr rfl fun j hj ↦ by simp [L, hj]
        · exact Finset.prod_congr rfl fun j hj ↦ by simp [D, Finset.mem_compl.mp hj]
      rw [mul_assoc, hpr, Fin.prod_univ_four]
      simp only [eB, Equiv.coe_fn_mk, decide_eq_true_eq]
      ring
  simp only [hadd, mul_assoc, hsmul, hprod]

/-- If `Q` satisfies `EqualSpan01`, then every 3×3 minor of `flat01 Q` vanishes! -/
theorem flat01_det3_eq_zero_of_equalSpan01 {Q : MvPolynomial (Fin 4) K} (h : EqualSpan01 Q)
    (r c : Fin 3 → Fin 4) :
    (Matrix.of (fun i j : Fin 3 ↦ flat01 Q (r i) (c j))).det = 0 := by
  obtain ⟨a11, a10, a01, a00, b11, b10, b01, b00, c11, c12, c21, c22, -, -, -, hQ⟩ := h
  -- Rewrite `Q` from `rename (Equiv.swap 1 2) Q = ...`:
  have hQ' : Q =
      C c11 * embed24 0 1 (ma2 a11 a10 a01 a00) * embed24 2 3 (ma2 a11 a10 a01 a00) +
      C c12 * embed24 0 1 (ma2 a11 a10 a01 a00) * embed24 2 3 (ma2 b11 b10 b01 b00) +
      C c21 * embed24 0 1 (ma2 b11 b10 b01 b00) * embed24 2 3 (ma2 a11 a10 a01 a00) +
      C c22 * embed24 0 1 (ma2 b11 b10 b01 b00) * embed24 2 3 (ma2 b11 b10 b01 b00) := by
    have hsw : rename (Equiv.swap (1 : Fin 4) 2) (rename (Equiv.swap 1 2) Q) = Q := by
      rw [rename_rename]
      have : (⇑(Equiv.swap (1 : Fin 4) 2) ∘ ⇑(Equiv.swap 1 2)) = id :=
        funext fun j ↦ Equiv.swap_apply_self _ _ _
      rw [this, rename_id_apply]
    rw [← hsw, hQ]
    simp only [embed24, ma2, map_add, map_mul, rename_C, rename_X, Matrix.cons_val,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    have s0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
    have s3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
    rw [s0, s3]
  -- Every entry `flat01 Q i j` has the rank-2 factorization `u1 i * w1 j + u2 i * w2 j`!
  let u1 : Fin 4 → K := ![a00, a10, a01, a11]
  let u2 : Fin 4 → K := ![b00, b10, b01, b11]
  let w1 : Fin 4 → K := fun j ↦ c11 * u1 j + c12 * u2 j
  let w2 : Fin 4 → K := fun j ↦ c21 * u1 j + c22 * u2 j
  have hflat : ∀ i j : Fin 4, flat01 Q i j = u1 i * w1 j + u2 i * w2 j := by
    intro i j
    rw [flat01, hQ']
    simp only [mul_assoc, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_embed24_01_23, u1, u2, w1, w2]
    ring
  -- Any `3 × 3` matrix of the form `u1 (r i) * w1 (c j) + u2 (r i) * w2 (c j)` has determinant `0`!
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, hflat]
  ring

/-- Equal-span rank-`≤ 2` is preserved by common Möbius pullbacks `mobPull4 Q (fun _ ↦ g)`. -/
theorem equalSpan01_mobPull4_const [Infinite K] {Q : MvPolynomial (Fin 4) K}
    (h : EqualSpan01 Q) {g : K × K × K × K} (hg : gdet g ≠ 0) :
    EqualSpan01 (mobPull4 Q (fun _ ↦ g)) := by
  obtain ⟨a11, a10, a01, a00, b11, b10, b01, b00, c11, c12, c21, c22, hWx, hWy, hdet, hQ⟩ := h
  have hcomm : rename (Equiv.swap (1 : Fin 4) 2) (mobPull4 Q (fun _ ↦ g)) =
      mobPull4 (rename (Equiv.swap 1 2) Q) (fun _ ↦ g) := by
    classical
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    simp only [mobPull4, map_sum, map_mul, map_prod, map_add, rename_C, rename_X]
    refine Finset.sum_bij (fun S _ ↦ S.image σ) (fun _ _ ↦ mem_univ _)
      (fun S _ T _ hST ↦ Finset.image_injective σ.injective hST)
      (fun T _ ↦ ⟨T.image σ, mem_univ _, by
        ext j; simp only [mem_image]
        exact ⟨fun ⟨a, ⟨b, hb, hab⟩, hba⟩ ↦ by rw [← hba, ← hab, Equiv.swap_apply_self]; exact hb,
          fun hj ↦ ⟨σ j, ⟨j, hj, rfl⟩, Equiv.swap_apply_self _ _ _⟩⟩⟩) ?_
    intro S _
    have hcoeff : (rename σ Q).coeff (∑ j ∈ S.image σ, Finsupp.single j 1) =
        Q.coeff (∑ j ∈ S, Finsupp.single j 1) := by
      have hmap : Finsupp.mapDomain σ (∑ j ∈ S, Finsupp.single j 1) =
          ∑ j ∈ S.image σ, Finsupp.single j 1 := by
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.image_insert,
            Finset.sum_insert (fun h ↦ ha ((Finset.mem_image.mp h).elim fun b ⟨hb, hba⟩ ↦ σ.injective hba ▸ hb)),
            Finsupp.mapDomain_add, Finsupp.mapDomain_single, ih (mem_univ s)]
      rw [← hmap, coeff_rename_mapDomain σ σ.injective]
    rw [hcoeff]
    congr 1
    · congr 1
      rw [Finset.prod_image (fun a _ b _ h ↦ σ.injective h)]
    · have hcompl : (S.image σ)ᶜ = Sᶜ.image σ := by
        ext j; simp only [mem_compl, mem_image]
        constructor
        · intro hj
          refine ⟨σ j, fun hS ↦ hj ⟨σ j, hS, Equiv.swap_apply_self _ _ _⟩,
            Equiv.swap_apply_self _ _ _⟩
        · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
          exact ha (σ.injective hba ▸ hb)
      rw [hcompl, Finset.prod_image (fun a _ b _ h ↦ σ.injective h)]
  rw [EqualSpan01, hcomm, hQ, mobPull4_const_embed24]
  let p := g.1; let q := g.2.1; let r := g.2.2.1; let s := g.2.2.2
  let a11' := a11 * p * p + (a10 + a01) * p * r + a00 * r * r
  let a10' := a11 * p * q + a10 * p * s + a01 * q * r + a00 * r * s
  let a01' := a11 * p * q + a10 * q * r + a01 * p * s + a00 * r * s
  let a00' := a11 * q * q + (a10 + a01) * q * s + a00 * s * s
  let b11' := b11 * p * p + (b10 + b01) * p * r + b00 * r * r
  let b10' := b11 * p * q + b10 * p * s + b01 * q * r + b00 * r * s
  let b01' := b11 * p * q + b10 * q * r + b01 * p * s + b00 * r * s
  let b00' := b11 * q * q + (b10 + b01) * q * s + b00 * s * s
  have hmaA : mobPull2 g a11 a10 a01 a00 = ma2 a11' a10' a01' a00' := by
    simp only [mobPull2, ma2, a11', a10', a01', a00', p, q, r, s, map_add, map_mul]; ring
  have hmaB : mobPull2 g b11 b10 b01 b00 = ma2 b11' b10' b01' b00' := by
    simp only [mobPull2, ma2, b11', b10', b01', b00', p, q, r, s, map_add, map_mul]; ring
  refine ⟨a11', a10', a01', a00', b11', b10', b01', b00', c11, c12, c21, c22, ?_, ?_, hdet, ?_⟩
  · intro h0
    simp only [wronskX, Prod.mk.injEq] at h0
    have hdetg : p * s - q * r ≠ 0 := hg
    set u2 := a11 * b01 - a01 * b11
    set u1 := a11 * b00 + a10 * b01 - a01 * b10 - a00 * b11
    set u0 := a10 * b00 - a00 * b10
    have e2 : (p * s - q * r) * (u2 * p ^ 2 + u1 * p * r + u0 * r ^ 2) = 0 := by
      have := h0.1; linear_combination this
    have e1 : (p * s - q * r) * (2 * u2 * p * q + u1 * (p * s + q * r) + 2 * u0 * r * s) = 0 := by
      have := h0.2.1; linear_combination this
    have e0 : (p * s - q * r) * (u2 * q ^ 2 + u1 * q * s + u0 * s ^ 2) = 0 := by
      have := h0.2.2; linear_combination this
    have f2 := (mul_eq_zero.mp e2).resolve_left hdetg
    have f1 := (mul_eq_zero.mp e1).resolve_left hdetg
    have f0 := (mul_eq_zero.mp e0).resolve_left hdetg
    have hd2 : (p * s - q * r) ^ 2 ≠ 0 := pow_ne_zero 2 hdetg
    have hu2 : (p * s - q * r) ^ 2 * u2 = 0 := by
      linear_combination s ^ 2 * f2 - r * s * f1 + r ^ 2 * f0
    have hu1 : (p * s - q * r) ^ 2 * u1 = 0 := by
      linear_combination -2 * q * s * f2 + (p * s + q * r) * f1 - 2 * p * r * f0
    have hu0 : (p * s - q * r) ^ 2 * u0 = 0 := by
      linear_combination q ^ 2 * f2 - p * q * f1 + p ^ 2 * f0
    exact hWx (by
      simp only [wronskX, Prod.mk.injEq]
      exact ⟨(mul_eq_zero.mp hu2).resolve_left hd2,
        (mul_eq_zero.mp hu1).resolve_left hd2, (mul_eq_zero.mp hu0).resolve_left hd2⟩)
  · intro h0
    simp only [wronskY, Prod.mk.injEq] at h0
    have hdetg : p * s - q * r ≠ 0 := hg
    set u2 := a11 * b10 - a10 * b11
    set u1 := a11 * b00 + a01 * b10 - a10 * b01 - a00 * b11
    set u0 := a01 * b00 - a00 * b01
    have e2 : (p * s - q * r) * (u2 * p ^ 2 + u1 * p * r + u0 * r ^ 2) = 0 := by
      have := h0.1; linear_combination this
    have e1 : (p * s - q * r) * (2 * u2 * p * q + u1 * (p * s + q * r) + 2 * u0 * r * s) = 0 := by
      have := h0.2.1; linear_combination this
    have e0 : (p * s - q * r) * (u2 * q ^ 2 + u1 * q * s + u0 * s ^ 2) = 0 := by
      have := h0.2.2; linear_combination this
    have f2 := (mul_eq_zero.mp e2).resolve_left hdetg
    have f1 := (mul_eq_zero.mp e1).resolve_left hdetg
    have f0 := (mul_eq_zero.mp e0).resolve_left hdetg
    have hd2 : (p * s - q * r) ^ 2 ≠ 0 := pow_ne_zero 2 hdetg
    have hu2 : (p * s - q * r) ^ 2 * u2 = 0 := by
      linear_combination s ^ 2 * f2 - r * s * f1 + r ^ 2 * f0
    have hu1 : (p * s - q * r) ^ 2 * u1 = 0 := by
      linear_combination -2 * q * s * f2 + (p * s + q * r) * f1 - 2 * p * r * f0
    have hu0 : (p * s - q * r) ^ 2 * u0 = 0 := by
      linear_combination q ^ 2 * f2 - p * q * f1 + p ^ 2 * f0
    exact hWy (by
      simp only [wronskY, Prod.mk.injEq]
      exact ⟨(mul_eq_zero.mp hu2).resolve_left hd2,
        (mul_eq_zero.mp hu1).resolve_left hd2, (mul_eq_zero.mp hu0).resolve_left hd2⟩)
  · rw [hmaA, hmaB]

/-- Under `EqualSpan01 Q`, if column `k` of `flat01 Q` is zero, then row `k` of `flat01 Q` is also zero! -/
private theorem flat01_row_zero_of_col_zero {Q : MvPolynomial (Fin 4) K} (h01 : EqualSpan01 Q)
    (k : Fin 4) (hcol : ∀ i : Fin 4, flat01 Q i k = 0) :
    ∀ j : Fin 4, flat01 Q k j = 0 := by
  obtain ⟨u11, u10, u01, u00, v11, v10, v01, v00, e11, e12, e21, e22, hWx2, -, hedet, hQ01⟩ := h01
  have hQ'2 : Q =
      C e11 * embed24 0 1 (ma2 u11 u10 u01 u00) * embed24 2 3 (ma2 u11 u10 u01 u00) +
      C e12 * embed24 0 1 (ma2 u11 u10 u01 u00) * embed24 2 3 (ma2 v11 v10 v01 v00) +
      C e21 * embed24 0 1 (ma2 v11 v10 v01 v00) * embed24 2 3 (ma2 u11 u10 u01 u00) +
      C e22 * embed24 0 1 (ma2 v11 v10 v01 v00) * embed24 2 3 (ma2 v11 v10 v01 v00) := by
    have hsw : rename (Equiv.swap (1 : Fin 4) 2) (rename (Equiv.swap 1 2) Q) = Q := by
      rw [rename_rename]
      have : (⇑(Equiv.swap (1 : Fin 4) 2) ∘ ⇑(Equiv.swap 1 2)) = id :=
        funext fun j ↦ Equiv.swap_apply_self _ _ _
      rw [this, rename_id_apply]
    rw [← hsw, hQ01]
    simp only [embed24, ma2, map_add, map_mul, rename_C, rename_X, Matrix.cons_val,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    have s0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
    have s3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
    rw [s0, s3]
  let f1 : Fin 4 → K := ![u00, u10, u01, u11]
  let f2 : Fin 4 → K := ![v00, v10, v01, v11]
  have hflat2 : ∀ i j : Fin 4,
      flat01 Q i j = e11 * f1 i * f1 j + e12 * f1 i * f2 j +
        e21 * f2 i * f1 j + e22 * f2 i * f2 j := by
    intro i j
    rw [flat01, hQ'2]
    simp only [mul_assoc, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_embed24_01_23, f1, f2]
  have hf_indep : ∀ s1 s2 : K, (∀ j : Fin 4, s1 * f1 j + s2 * f2 j = 0) → s1 = 0 ∧ s2 = 0 := by
    intro s1 s2 hs
    have h0 := hs 0; have h1 := hs 1; have h2' := hs 2; have h3 := hs 3
    simp only [f1, f2, Matrix.cons_val] at h0 h1 h2' h3
    by_contra hne
    have hne' : s1 ≠ 0 ∨ s2 ≠ 0 := not_and_or.mp hne
    apply hWx2
    simp only [wronskX, Prod.mk.injEq]
    rcases hne' with hs1 | hs2
    · refine ⟨(mul_eq_zero.mp (by linear_combination v01 * h3 - v11 * h2' : s1 * _ = 0)).resolve_left hs1,
        (mul_eq_zero.mp (by linear_combination v00 * h3 + v01 * h1 - v10 * h2' - v11 * h0 : s1 * _ = 0)).resolve_left hs1,
        (mul_eq_zero.mp (by linear_combination v00 * h1 - v10 * h0 : s1 * _ = 0)).resolve_left hs1⟩
    · refine ⟨(mul_eq_zero.mp (by linear_combination u11 * h2' - u01 * h3 : s2 * _ = 0)).resolve_left hs2,
        (mul_eq_zero.mp (by linear_combination u11 * h0 + u10 * h2' - u01 * h1 - u00 * h3 : s2 * _ = 0)).resolve_left hs2,
        (mul_eq_zero.mp (by linear_combination u10 * h0 - u00 * h1 : s2 * _ = 0)).resolve_left hs2⟩
  have hsum : ∀ i : Fin 4, (e11 * f1 k + e12 * f2 k) * f1 i + (e21 * f1 k + e22 * f2 k) * f2 i = 0 := by
    intro i; have := hcol i; rw [hflat2] at this; linear_combination this
  obtain ⟨h1, h2'⟩ := hf_indep _ _ hsum
  have hf1k : f1 k = 0 := by
    have : (e11 * e22 - e12 * e21) * f1 k = 0 := by linear_combination e22 * h1 - e12 * h2'
    exact (mul_eq_zero.mp this).resolve_left hedet
  have hf2k : f2 k = 0 := by
    have : (e11 * e22 - e12 * e21) * f2 k = 0 := by linear_combination -e21 * h1 + e11 * h2'
    exact (mul_eq_zero.mp this).resolve_left hedet
  intro j; rw [hflat2, hf1k, hf2k]; ring

set_option maxHeartbeats 800000 in
/-- **Pure 4-variable `Q` classification (`edge2_Q_linear_or_binomial`)**:
If `Q : MvPolynomial (Fin 4) K` satisfies BOTH `EqualSpan02 Q` and `EqualSpan01 Q` over an
algebraically closed field of characteristic `0`, then there exists a single invertible Möbius map
`γ ∈ GL₂(K)` such that `mobPull4 Q (fun _ ↦ γ)` is either:
* **Linear:** `C a₀ * X 0 + C a₁ * X 1 + C a₂ * X 2 + C a₃ * X 3 + C a₄` (`a₀, a₁, a₂, a₃ ≠ 0`), or
* **Complementary Binomial:** `C c₁ * (∏ j ∈ S, X j) + C c₂ * (∏ j ∈ Sᶜ, X j)` (`c₁, c₂ ≠ 0`). -/
theorem edge2_Q_linear_or_binomial [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Fin 4) K} (h02 : EqualSpan02 Q) (h01 : EqualSpan01 Q) :
    ∃ γ : K × K × K × K, gdet γ ≠ 0 ∧
      ((∃ a0 a1 a2 a3 a4 : K, a0 ≠ 0 ∧ a1 ≠ 0 ∧ a2 ≠ 0 ∧ a3 ≠ 0 ∧
          mobPull4 Q (fun _ ↦ γ) =
            C a0 * X 0 + C a1 * X 1 + C a2 * X 2 + C a3 * X 3 + C a4) ∨
       (∃ (S : Finset (Fin 4)) (c1 c2 : K), c1 ≠ 0 ∧ c2 ≠ 0 ∧
          mobPull4 Q (fun _ ↦ γ) =
            C c1 * (∏ j ∈ S, X j) + C c2 * (∏ j ∈ Sᶜ, X j))) := by
  have _ : Infinite K := IsAlgClosed.instInfinite
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  obtain ⟨a11, a10, a01, a00, b11, b10, b01, b00, c11, c12, c21, c22, hWx, hWy, hdet, hQ⟩ := h02
  -- Step 1: Apply `pair_pencil_dichotomy` to `(ma2 a, ma2 b)`!
  obtain ⟨β, h, hβ, hh, α, γ₀, δ, ε, hαε, hcase⟩ :=
    pair_pencil_dichotomy h2 a11 a10 a01 a00 b11 b10 b01 b00 hWx hWy
  set Q' := mobPull4 Q (fun _ ↦ β)
  have h01' : EqualSpan01 Q' := equalSpan01_mobPull4_const h01 hβ
  -- Rewrite `Q'` in terms of `A' = h11 A_β + h12 B_β` and `B' = h21 A_β + h22 B_β`!
  set Aβ := mobPull2 β a11 a10 a01 a00
  set Bβ := mobPull2 β b11 b10 b01 b00
  set A' := C h.1 * Aβ + C h.2.1 * Bβ
  set B' := C h.2.2.1 * Aβ + C h.2.2.2 * Bβ
  have hAB_inv : Aβ = C (h.2.2.2 / gdet h) * A' + C (-h.2.1 / gdet h) * B' ∧
      Bβ = C (-h.2.2.1 / gdet h) * A' + C (h.1 / gdet h) * B' := by
    have hd : h.1 * h.2.2.2 - h.2.1 * h.2.2.1 ≠ 0 := hh
    constructor
    · simp only [A', B', gdet]
      have h1 : (h.2.2.2 / (h.1 * h.2.2.2 - h.2.1 * h.2.2.1)) * h.1 +
          (-h.2.1 / (h.1 * h.2.2.2 - h.2.1 * h.2.2.1)) * h.2.2.1 = 1 := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hd]; ring
      have h2' : (h.2.2.2 / (h.1 * h.2.2.2 - h.2.1 * h.2.2.1)) * h.2.1 +
          (-h.2.1 / (h.1 * h.2.2.2 - h.2.1 * h.2.2.1)) * h.2.2.2 = 0 := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_zero_iff]; left; ring
      have hc1 : (C (h.2.2.2 / (h.1 * h.2.2.2 - h.2.1 * h.2.2.1)) * C h.1 +
          C (-h.2.1 / (h.1 * h.2.2.2 - h.2.1 * h.2.2.1)) * C h.2.2.1 : MvPolynomial (Fin 2) K) = 1 := by
        rw [← C_mul, ← C_mul, ← C_add, h1, map_one]
      have hc2 : (C (h.2.2.2 / (h.1 * h.2.2.2 - h.2.1 * h.2.2.1)) * C h.2.1 +
          C (-h.2.1 / (h.1 * h.2.2.2 - h.2.1 * h.2.2.1)) * C h.2.2.2 : MvPolynomial (Fin 2) K) = 0 := by
        rw [← C_mul, ← C_mul, ← C_add, h2', map_zero]
      linear_combination -Aβ * hc1 - Bβ * hc2
    · simp only [A', B', gdet]
      have h1 : (-h.2.2.1 / (h.1 * h.2.2.2 - h.2.1 * h.2.2.1)) * h.1 +
          (h.1 / (h.1 * h.2.2.2 - h.2.1 * h.2.2.1)) * h.2.2.1 = 0 := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_zero_iff]; left; ring
      have h2' : (-h.2.2.1 / (h.1 * h.2.2.2 - h.2.1 * h.2.2.1)) * h.2.1 +
          (h.1 / (h.1 * h.2.2.2 - h.2.1 * h.2.2.1)) * h.2.2.2 = 1 := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hd]; ring
      have hc1 : (C (-h.2.2.1 / (h.1 * h.2.2.2 - h.2.1 * h.2.2.1)) * C h.1 +
          C (h.1 / (h.1 * h.2.2.2 - h.2.1 * h.2.2.1)) * C h.2.2.1 : MvPolynomial (Fin 2) K) = 0 := by
        rw [← C_mul, ← C_mul, ← C_add, h1, map_zero]
      have hc2 : (C (-h.2.2.1 / (h.1 * h.2.2.2 - h.2.1 * h.2.2.1)) * C h.2.1 +
          C (h.1 / (h.1 * h.2.2.2 - h.2.1 * h.2.2.1)) * C h.2.2.2 : MvPolynomial (Fin 2) K) = 1 := by
        rw [← C_mul, ← C_mul, ← C_add, h2', map_one]
      linear_combination -Aβ * hc1 - Bβ * hc2
  let p1 := h.2.2.2 / gdet h; let p2 := -h.2.1 / gdet h
  let q1 := -h.2.2.1 / gdet h; let q2 := h.1 / gdet h
  let d11 := c11 * p1 * p1 + c12 * p1 * q1 + c21 * q1 * p1 + c22 * q1 * q1
  let d12 := c11 * p1 * p2 + c12 * p1 * q2 + c21 * q1 * p2 + c22 * q1 * q2
  let d21 := c11 * p2 * p1 + c12 * p2 * q1 + c21 * q2 * p1 + c22 * q2 * q1
  let d22 := c11 * p2 * p2 + c12 * p2 * q2 + c21 * q2 * p2 + c22 * q2 * q2
  have hd_det : d11 * d22 - d12 * d21 ≠ 0 := by
    have hid : d11 * d22 - d12 * d21 = (p1 * q2 - p2 * q1) ^ 2 * (c11 * c22 - c12 * c21) := by
      simp only [d11, d12, d21, d22]; ring
    have hpq : p1 * q2 - p2 * q1 = (gdet h)⁻¹ := by
      simp only [p1, p2, q1, q2, gdet]; field_simp [hh]
    rw [hid, hpq]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hh)) hdet
  have hQ'_eq : Q' =
      C d11 * embed24 0 2 A' * embed24 1 3 A' +
      C d12 * embed24 0 2 A' * embed24 1 3 B' +
      C d21 * embed24 0 2 B' * embed24 1 3 A' +
      C d22 * embed24 0 2 B' * embed24 1 3 B' := by
    simp only [Q', hQ, mobPull4_const_embed24]
    change C c11 * embed24 0 2 Aβ * embed24 1 3 Aβ +
        C c12 * embed24 0 2 Aβ * embed24 1 3 Bβ +
        C c21 * embed24 0 2 Bβ * embed24 1 3 Aβ +
        C c22 * embed24 0 2 Bβ * embed24 1 3 Bβ = _
    rw [hAB_inv.1, hAB_inv.2]
    simp only [embed24, map_add, map_mul, rename_C, d11, d12, d21, d22]
    ring
  -- Helper: compute `flat01 Q'` when `A' = ma2 ...` and `B' = ma2 ...`!
  have hflat_formula : ∀ (u11 u10 u01 u00 v11 v10 v01 v00 : K),
      A' = ma2 u11 u10 u01 u00 → B' = ma2 v11 v10 v01 v00 →
      ∀ i j : Fin 4,
        flat01 Q' i j =
          let cA (a b : ℕ) : K := if a = 0 then (if b = 0 then u00 else u01) else (if b = 0 then u10 else u11)
          let cB (a b : ℕ) : K := if a = 0 then (if b = 0 then v00 else v01) else (if b = 0 then v10 else v11)
          d11 * cA (i.val % 2) (j.val % 2) * cA (i.val / 2) (j.val / 2) +
          d12 * cA (i.val % 2) (j.val % 2) * cB (i.val / 2) (j.val / 2) +
          d21 * cB (i.val % 2) (j.val % 2) * cA (i.val / 2) (j.val / 2) +
          d22 * cB (i.val % 2) (j.val % 2) * cB (i.val / 2) (j.val / 2) := by
    intro u11 u10 u01 u00 v11 v10 v01 v00 hA' hB' i j
    rw [flat01, hQ'_eq, hA', hB']
    simp only [mul_assoc, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_embed24_02_13]
  -- Helper: equal-span on `Q'` across `{0, 1} | {2, 3}` means every column of `flat01 Q'` lies in
  -- the row space of `flat01 Q'` (in particular, `flat01 Q'` and `(flat01 Q')ᵀ` share the same
  -- column space, so any linear functional killing all rows of `flat01 Q'` kills all columns!).
  have hcol_in_row : ∀ v : Fin 4 → K, (∀ j : Fin 4, ∑ i : Fin 4, v i * flat01 Q' i j = 0) →
      ∀ i : Fin 4, ∑ j : Fin 4, flat01 Q' i j * v j = 0 := by
    obtain ⟨u11, u10, u01, u00, v11, v10, v01, v00, e11, e12, e21, e22, hWx2, -, hedet, hQ01⟩ := h01'
    have hQ'2 : Q' =
        C e11 * embed24 0 1 (ma2 u11 u10 u01 u00) * embed24 2 3 (ma2 u11 u10 u01 u00) +
        C e12 * embed24 0 1 (ma2 u11 u10 u01 u00) * embed24 2 3 (ma2 v11 v10 v01 v00) +
        C e21 * embed24 0 1 (ma2 v11 v10 v01 v00) * embed24 2 3 (ma2 u11 u10 u01 u00) +
        C e22 * embed24 0 1 (ma2 v11 v10 v01 v00) * embed24 2 3 (ma2 v11 v10 v01 v00) := by
      have hsw : rename (Equiv.swap (1 : Fin 4) 2) (rename (Equiv.swap 1 2) Q') = Q' := by
        rw [rename_rename]
        have : (⇑(Equiv.swap (1 : Fin 4) 2) ∘ ⇑(Equiv.swap 1 2)) = id :=
          funext fun j ↦ Equiv.swap_apply_self _ _ _
        rw [this, rename_id_apply]
      rw [← hsw, hQ01]
      simp only [embed24, ma2, map_add, map_mul, rename_C, rename_X, Matrix.cons_val,
        Equiv.swap_apply_left, Equiv.swap_apply_right]
      have s0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
      have s3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
      rw [s0, s3]
    let f1 : Fin 4 → K := ![u00, u10, u01, u11]
    let f2 : Fin 4 → K := ![v00, v10, v01, v11]
    have hflat2 : ∀ i j : Fin 4,
        flat01 Q' i j = e11 * f1 i * f1 j + e12 * f1 i * f2 j +
          e21 * f2 i * f1 j + e22 * f2 i * f2 j := by
      intro i j
      rw [flat01, hQ'2]
      simp only [mul_assoc, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_embed24_01_23, f1, f2]
    -- Linear independence of `f1, f2` follows from `wronskX ≠ 0`:
    have hf_indep : ∀ s1 s2 : K, (∀ j : Fin 4, s1 * f1 j + s2 * f2 j = 0) → s1 = 0 ∧ s2 = 0 := by
      intro s1 s2 hs
      have h0 := hs 0; have h1 := hs 1; have h2' := hs 2; have h3 := hs 3
      simp only [f1, f2, Matrix.cons_val] at h0 h1 h2' h3
      by_contra hne
      have hne' : s1 ≠ 0 ∨ s2 ≠ 0 := not_and_or.mp hne
      apply hWx2
      simp only [wronskX, Prod.mk.injEq]
      rcases hne' with hs1 | hs2
      · refine ⟨(mul_eq_zero.mp (by linear_combination v01 * h3 - v11 * h2' : s1 * _ = 0)).resolve_left hs1,
          (mul_eq_zero.mp (by linear_combination v00 * h3 + v01 * h1 - v10 * h2' - v11 * h0 : s1 * _ = 0)).resolve_left hs1,
          (mul_eq_zero.mp (by linear_combination v00 * h1 - v10 * h0 : s1 * _ = 0)).resolve_left hs1⟩
      · refine ⟨(mul_eq_zero.mp (by linear_combination u11 * h2' - u01 * h3 : s2 * _ = 0)).resolve_left hs2,
          (mul_eq_zero.mp (by linear_combination u11 * h0 + u10 * h2' - u01 * h1 - u00 * h3 : s2 * _ = 0)).resolve_left hs2,
          (mul_eq_zero.mp (by linear_combination u10 * h0 - u00 * h1 : s2 * _ = 0)).resolve_left hs2⟩
    intro v hv i
    set α1 := ∑ k : Fin 4, v k * f1 k
    set α2 := ∑ k : Fin 4, v k * f2 k
    have hsum0 : ∀ j : Fin 4, (e11 * α1 + e21 * α2) * f1 j + (e12 * α1 + e22 * α2) * f2 j = 0 := by
      intro j
      have h := hv j
      simp_rw [hflat2] at h
      have hre : ∑ k : Fin 4, v k * (e11 * f1 k * f1 j + e12 * f1 k * f2 j +
          e21 * f2 k * f1 j + e22 * f2 k * f2 j) =
          (e11 * α1 + e21 * α2) * f1 j + (e12 * α1 + e22 * α2) * f2 j := by
        simp only [α1, α2, Fin.sum_univ_four]; ring
      rwa [hre] at h
    obtain ⟨h1, h2'⟩ := hf_indep _ _ hsum0
    have hα1 : α1 = 0 := by
      have : (e11 * e22 - e12 * e21) * α1 = 0 := by linear_combination e22 * h1 - e21 * h2'
      exact (mul_eq_zero.mp this).resolve_left hedet
    have hα2 : α2 = 0 := by
      have : (e11 * e22 - e12 * e21) * α2 = 0 := by linear_combination -e12 * h1 + e11 * h2'
      exact (mul_eq_zero.mp this).resolve_left hedet
    simp_rw [hflat2]
    have hre : ∑ j : Fin 4, (e11 * f1 i * f1 j + e12 * f1 i * f2 j +
        e21 * f2 i * f1 j + e22 * f2 i * f2 j) * v j =
        (e11 * f1 i + e21 * f2 i) * α1 + (e12 * f1 i + e22 * f2 i) * α2 := by
      simp only [α1, α2, Fin.sum_univ_four]; ring
    rw [hre, hα1, hα2]; ring
  -- Step 2: Dispatch Case Q-H and Case Q-P!
  rcases hcase with ⟨hA', hB'⟩ | ⟨hA', hB'⟩
  · -- **CASE Q-H**: `A' = X 1 * (C α * X 0 + C γ₀)`, `B' = C δ * X 0 + C ε`!
    have hA'_ma : A' = ma2 α 0 γ₀ 0 := by rw [hA', ma2]; simp; ring
    have hB'_ma : B' = ma2 0 δ 0 ε := by rw [hB', ma2]; simp
    have hf := hflat_formula α 0 γ₀ 0 0 δ 0 ε hA'_ma hB'_ma
    -- Compute the 6 key 3×3 minors of `flat01 Q'`:
    have hm1 := flat01_det3_eq_zero_of_equalSpan01 h01' ![0, 1, 2] ![0, 1, 2]
    have hm2 := flat01_det3_eq_zero_of_equalSpan01 h01' ![0, 1, 2] ![0, 1, 3]
    have hm3 := flat01_det3_eq_zero_of_equalSpan01 h01' ![0, 1, 2] ![0, 2, 3]
    have hm4 := flat01_det3_eq_zero_of_equalSpan01 h01' ![0, 1, 2] ![1, 2, 3]
    have hm5 := flat01_det3_eq_zero_of_equalSpan01 h01' ![0, 1, 3] ![0, 1, 2]
    have hm6 := flat01_det3_eq_zero_of_equalSpan01 h01' ![0, 1, 3] ![0, 1, 3]
    have hm7 := flat01_det3_eq_zero_of_equalSpan01 h01' ![0, 2, 3] ![0, 2, 3]
    have hm8 := flat01_det3_eq_zero_of_equalSpan01 h01' ![0, 1, 3] ![1, 2, 3]
    rw [Matrix.det_fin_three] at hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8
    simp only [Matrix.of_apply, Matrix.cons_val, hf, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl, show 1 / 2 = 0 from rfl,
      show 2 % 2 = 0 from rfl, show 2 / 2 = 1 from rfl, show 3 % 2 = 1 from rfl, ↓reduceIte, Nat.one_ne_zero, zero_mul, mul_zero, add_zero, zero_add] at hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8
    have hd2_ne : (α * ε - γ₀ * δ) ^ 2 ≠ 0 := pow_ne_zero 2 hαε
    have e1 : d12 * d21 * d22 * ε ^ 2 = 0 :=
      (mul_eq_zero.mp (by linear_combination hm1 : (α * ε - γ₀ * δ) ^ 2 * _ = 0)).resolve_left hd2_ne
    have e5 : d12 * d21 * d22 * (δ * ε) = 0 :=
      (mul_eq_zero.mp (by linear_combination hm5 : (α * ε - γ₀ * δ) ^ 2 * _ = 0)).resolve_left hd2_ne
    have e4 : d11 * d12 * d21 * γ₀ ^ 2 = 0 :=
      (mul_eq_zero.mp (by linear_combination -hm4 : (α * ε - γ₀ * δ) ^ 2 * _ = 0)).resolve_left hd2_ne
    have e8 : d11 * d12 * d21 * (α * γ₀) = 0 :=
      (mul_eq_zero.mp (by linear_combination -hm8 : (α * ε - γ₀ * δ) ^ 2 * _ = 0)).resolve_left hd2_ne
    have e2 : d11 * d12 * d22 * (ε * γ₀) = 0 :=
      (mul_eq_zero.mp (by linear_combination hm2 : (α * ε - γ₀ * δ) ^ 2 * _ = 0)).resolve_left hd2_ne
    have e6 : d11 * d12 * d22 * (α * ε) = 0 :=
      (mul_eq_zero.mp (by linear_combination hm6 : (α * ε - γ₀ * δ) ^ 2 * _ = 0)).resolve_left hd2_ne
    have e3 : d11 * d21 * d22 * (ε * γ₀) = 0 :=
      (mul_eq_zero.mp (by linear_combination -hm3 : (α * ε - γ₀ * δ) ^ 2 * _ = 0)).resolve_left hd2_ne
    have e7 : d11 * d21 * d22 * (α * ε) = 0 :=
      (mul_eq_zero.mp (by linear_combination hm7 : (α * ε - γ₀ * δ) ^ 2 * _ = 0)).resolve_left hd2_ne
    -- Also take rows `![1, 2, 3]` for the `δ^2` / `α^2` companions:
    have hm9 := flat01_det3_eq_zero_of_equalSpan01 h01' ![1, 2, 3] ![0, 1, 2]
    have hm10 := flat01_det3_eq_zero_of_equalSpan01 h01' ![1, 2, 3] ![1, 2, 3]
    have hm11 := flat01_det3_eq_zero_of_equalSpan01 h01' ![1, 2, 3] ![0, 1, 3]
    have hm12 := flat01_det3_eq_zero_of_equalSpan01 h01' ![1, 2, 3] ![0, 2, 3]
    rw [Matrix.det_fin_three] at hm9 hm10 hm11 hm12
    simp only [Matrix.of_apply, Matrix.cons_val, hf, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl, show 1 / 2 = 0 from rfl,
      show 2 % 2 = 0 from rfl, show 2 / 2 = 1 from rfl, show 3 % 2 = 1 from rfl, ↓reduceIte, Nat.one_ne_zero, zero_mul, mul_zero, add_zero, zero_add] at hm9 hm10 hm11 hm12
    have e9 : d12 * d21 * d22 * δ ^ 2 = 0 :=
      (mul_eq_zero.mp (by linear_combination -hm9 : (α * ε - γ₀ * δ) ^ 2 * _ = 0)).resolve_left hd2_ne
    have e10 : d11 * d12 * d21 * α ^ 2 = 0 :=
      (mul_eq_zero.mp (by linear_combination hm10 : (α * ε - γ₀ * δ) ^ 2 * _ = 0)).resolve_left hd2_ne
    have e11 : d11 * d12 * d22 * (α * δ) = 0 :=
      (mul_eq_zero.mp (by linear_combination -hm11 : (α * ε - γ₀ * δ) ^ 2 * _ = 0)).resolve_left hd2_ne
    have e12 : d11 * d21 * d22 * (α * δ) = 0 :=
      (mul_eq_zero.mp (by linear_combination hm12 : (α * ε - γ₀ * δ) ^ 2 * _ = 0)).resolve_left hd2_ne
    -- Since `(δ, ε) ≠ (0, 0)` and `(α, γ₀) ≠ (0, 0)`:
    have hδε : δ ≠ 0 ∨ ε ≠ 0 := by
      by_contra h0; push Not at h0; exact hαε (by simp [h0.1, h0.2])
    have hαγ : α ≠ 0 ∨ γ₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hαε (by simp [h0.1, h0.2])
    have hd12_21_22 : d12 * d21 * d22 = 0 :=
      hδε.elim (fun hδ ↦ (mul_eq_zero.mp e9).resolve_right (pow_ne_zero 2 hδ))
        (fun hε ↦ (mul_eq_zero.mp e1).resolve_right (pow_ne_zero 2 hε))
    have hd11_12_21 : d11 * d12 * d21 = 0 :=
      hαγ.elim (fun hα ↦ (mul_eq_zero.mp e10).resolve_right (pow_ne_zero 2 hα))
        (fun hγ ↦ (mul_eq_zero.mp e4).resolve_right (pow_ne_zero 2 hγ))
    -- Also `d11 * d12 * d22 = 0` and `d11 * d21 * d22 = 0`:
    have hm_gd1 := flat01_det3_eq_zero_of_equalSpan01 h01' ![0, 2, 3] ![0, 1, 3]
    have hm_gd2 := flat01_det3_eq_zero_of_equalSpan01 h01' ![0, 1, 3] ![0, 2, 3]
    rw [Matrix.det_fin_three] at hm_gd1 hm_gd2
    simp only [Matrix.of_apply, Matrix.cons_val, hf, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl, show 1 / 2 = 0 from rfl,
      show 2 % 2 = 0 from rfl, show 2 / 2 = 1 from rfl, show 3 % 2 = 1 from rfl, ↓reduceIte, Nat.one_ne_zero, zero_mul, mul_zero, add_zero, zero_add] at hm_gd1 hm_gd2
    have e_gd1 : d11 * d12 * d22 * (γ₀ * δ) = 0 :=
      (mul_eq_zero.mp (by linear_combination -hm_gd1 : (α * ε - γ₀ * δ) ^ 2 * _ = 0)).resolve_left hd2_ne
    have e_gd2 : d11 * d21 * d22 * (γ₀ * δ) = 0 :=
      (mul_eq_zero.mp (by linear_combination -hm_gd2 : (α * ε - γ₀ * δ) ^ 2 * _ = 0)).resolve_left hd2_ne
    have hpair_ne : ε * γ₀ ≠ 0 ∨ α * ε ≠ 0 ∨ α * δ ≠ 0 ∨ γ₀ * δ ≠ 0 := by
      by_contra h0; push Not at h0
      exact hαε (by simp [h0.2.1, h0.2.2.2])
    have hd11_12_22 : d11 * d12 * d22 = 0 :=
      hpair_ne.elim (fun h ↦ (mul_eq_zero.mp e2).resolve_right h)
        (fun h ↦ h.elim (fun h' ↦ (mul_eq_zero.mp e6).resolve_right h')
          (fun h' ↦ h'.elim (fun h'' ↦ (mul_eq_zero.mp e11).resolve_right h'')
            (fun h'' ↦ (mul_eq_zero.mp e_gd1).resolve_right h'')))
    have hd11_21_22 : d11 * d21 * d22 = 0 :=
      hpair_ne.elim (fun h ↦ (mul_eq_zero.mp e3).resolve_right h)
        (fun h ↦ h.elim (fun h' ↦ (mul_eq_zero.mp e7).resolve_right h')
          (fun h' ↦ h'.elim (fun h'' ↦ (mul_eq_zero.mp e12).resolve_right h'')
            (fun h'' ↦ (mul_eq_zero.mp e_gd2).resolve_right h'')))
    -- From the four triple products = 0 and `d11*d22 - d12*d21 ≠ 0`, either `d12 = d21 = 0` or `d11 = d22 = 0`!
    have hdiag_or_anti : (d12 = 0 ∧ d21 = 0) ∨ (d11 = 0 ∧ d22 = 0) := by
      by_cases h11 : d11 = 0
      · have h1221 : d12 * d21 ≠ 0 := neg_ne_zero.mp (by simpa [h11] using hd_det)
        exact Or.inr ⟨h11, (mul_eq_zero.mp hd12_21_22).resolve_left h1221⟩
      · by_cases h22 : d22 = 0
        · have h1221 : d12 * d21 ≠ 0 := neg_ne_zero.mp (by simpa [h22] using hd_det)
          have h11' : d11 * (d12 * d21) = 0 := by linear_combination hd11_12_21
          exact Or.inr ⟨(mul_eq_zero.mp h11').resolve_right h1221, h22⟩
        · have h12 : d12 = 0 := by
            have : (d11 * d22) * d12 = 0 := by linear_combination hd11_12_22
            exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h11 h22)
          have h21 : d21 = 0 := by
            have : (d11 * d22) * d21 = 0 := by linear_combination hd11_21_22
            exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h11 h22)
          exact Or.inl ⟨h12, h21⟩
    rcases hdiag_or_anti with ⟨h12, h21⟩ | ⟨h11, h22⟩
    · -- `d12 = d21 = 0`, `d11, d22 ≠ 0`: column 1 of `flat01 Q'` is ZERO, hence row 1 is ZERO!
      have hd11 : d11 ≠ 0 := left_ne_zero_of_mul (by simpa [h12, h21] using hd_det)
      have hd22 : d22 ≠ 0 := right_ne_zero_of_mul (by simpa [h12, h21] using hd_det)
      have hrow1 := flat01_row_zero_of_col_zero h01' 1 (fun i ↦ by
        rw [hf]; fin_cases i <;> simp [h12, h21])
      have h10 : d22 * (δ * ε) = 0 := by
        have := hrow1 0; rw [hf] at this
        simp only [h12, h21, Fin.val_zero, Fin.val_one, Nat.zero_mod, Nat.one_mod,
          show 1 / 2 = 0 from rfl, ↓reduceIte, Nat.one_ne_zero, zero_mul, mul_zero, add_zero, zero_add] at this
        linear_combination this
      have h13 : d11 * (α * γ₀) = 0 := by
        have := hrow1 3; rw [hf] at this
        simp only [h12, h21, Fin.val_one, show (3 : Fin 4).val = 3 from rfl, show 1 / 2 = 0 from rfl, show 3 % 2 = 1 from rfl, show 3 / 2 = 1 from rfl,
          ↓reduceIte, Nat.one_ne_zero, zero_mul, mul_zero, add_zero] at this
        linear_combination this
      have hδε0 : δ * ε = 0 := (mul_eq_zero.mp h10).resolve_left hd22
      have hαγ0 : α * γ₀ = 0 := (mul_eq_zero.mp h13).resolve_left hd11
      rcases mul_eq_zero.mp hαγ0 with hα0 | hγ0
      · -- `α = 0`, so `γ₀ * δ ≠ 0`, hence `ε = 0`!
        have hγδ : γ₀ * δ ≠ 0 := neg_ne_zero.mp (by simpa [hα0] using hαε)
        have hε0 : ε = 0 := (mul_eq_zero.mp hδε0).resolve_left (right_ne_zero_of_mul hγδ)
        refine ⟨β, hβ, Or.inr ⟨{2, 3}, d11 * γ₀ ^ 2, d22 * δ ^ 2,
          mul_ne_zero hd11 (pow_ne_zero 2 (left_ne_zero_of_mul hγδ)),
          mul_ne_zero hd22 (pow_ne_zero 2 (right_ne_zero_of_mul hγδ)), ?_⟩⟩
        change Q' = _
        rw [hQ'_eq, hA', hB', h12, h21, hα0, hε0]
        have hc23 : ({2, 3} : Finset (Fin 4))ᶜ = {0, 1} := by decide
        rw [hc23, Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3),
          Finset.prod_pair (by decide : (0 : Fin 4) ≠ 1)]
        simp only [embed24, map_mul, map_zero, map_pow, rename_C, rename_X, Matrix.cons_val,
          zero_mul, zero_add, add_zero]
        ring
      · -- `γ₀ = 0`, so `α * ε ≠ 0`, hence `δ = 0`!
        have hαε' : α * ε ≠ 0 := by simpa [hγ0] using hαε
        have hδ0 : δ = 0 := (mul_eq_zero.mp hδε0).resolve_right (right_ne_zero_of_mul hαε')
        refine ⟨β, hβ, Or.inr ⟨Finset.univ, d11 * α ^ 2, d22 * ε ^ 2,
          mul_ne_zero hd11 (pow_ne_zero 2 (left_ne_zero_of_mul hαε')),
          mul_ne_zero hd22 (pow_ne_zero 2 (right_ne_zero_of_mul hαε')), ?_⟩⟩
        change Q' = _
        rw [hQ'_eq, hA', hB', h12, h21, hγ0, hδ0]
        rw [compl_univ, Finset.prod_empty, mul_one, Fin.prod_univ_four]
        simp only [embed24, map_mul, map_zero, map_pow, rename_C, rename_X, Matrix.cons_val,
          zero_mul, zero_add, add_zero]
        ring
    · -- `d11 = d22 = 0`, `d12, d21 ≠ 0`: columns 0 and 3 of `flat01 Q'` are ZERO, hence rows 0 and 3 are ZERO!
      have hd12 : d12 ≠ 0 := left_ne_zero_of_mul (neg_ne_zero.mp (by simpa [h11, h22] using hd_det))
      have hd21 : d21 ≠ 0 := right_ne_zero_of_mul (neg_ne_zero.mp (by simpa [h11, h22] using hd_det))
      have hrow0 : flat01 Q' 0 1 = 0 :=
        flat01_row_zero_of_col_zero h01' 0 (fun i ↦ by rw [hf]; fin_cases i <;> simp [h11, h22]) 1
      have hrow3 : flat01 Q' 3 1 = 0 :=
        flat01_row_zero_of_col_zero h01' 3 (fun i ↦ by rw [hf]; fin_cases i <;> simp [h11, h22]) 1
      rw [hf] at hrow0 hrow3
      simp only [h11, h22, Fin.val_zero, Fin.val_one, show (3 : Fin 4).val = 3 from rfl,
        Nat.zero_mod, show 1 / 2 = 0 from rfl,
        show 3 % 2 = 1 from rfl, show 3 / 2 = 1 from rfl,
        ↓reduceIte, Nat.one_ne_zero, zero_mul, mul_zero, add_zero, zero_add] at hrow0 hrow3
      have hγε0 : γ₀ * ε = 0 :=
        (mul_eq_zero.mp (by linear_combination hrow0 : d12 * (γ₀ * ε) = 0)).resolve_left hd12
      have hαδ0 : α * δ = 0 :=
        (mul_eq_zero.mp (by linear_combination hrow3 : d12 * (α * δ) = 0)).resolve_left hd12
      rcases mul_eq_zero.mp hγε0 with hγ0 | hε0
      · have hαε' : α * ε ≠ 0 := by simpa [hγ0] using hαε
        have hδ0 : δ = 0 := (mul_eq_zero.mp hαδ0).resolve_left (left_ne_zero_of_mul hαε')
        refine ⟨β, hβ, Or.inr ⟨{0, 2}, d12 * α * ε, d21 * α * ε,
          mul_ne_zero (mul_ne_zero hd12 (left_ne_zero_of_mul hαε')) (right_ne_zero_of_mul hαε'),
          mul_ne_zero (mul_ne_zero hd21 (left_ne_zero_of_mul hαε')) (right_ne_zero_of_mul hαε'), ?_⟩⟩
        change Q' = _
        rw [hQ'_eq, hA', hB', h11, h22, hγ0, hδ0]
        have hc02 : ({0, 2} : Finset (Fin 4))ᶜ = {1, 3} := by decide
        rw [hc02, Finset.prod_pair (by decide : (0 : Fin 4) ≠ 2),
          Finset.prod_pair (by decide : (1 : Fin 4) ≠ 3)]
        simp only [embed24, map_mul, map_zero, rename_C, rename_X, Matrix.cons_val,
          zero_mul, zero_add, add_zero]
        ring
      · have hγδ' : γ₀ * δ ≠ 0 := neg_ne_zero.mp (by simpa [hε0] using hαε)
        have hα0 : α = 0 := (mul_eq_zero.mp hαδ0).resolve_right (right_ne_zero_of_mul hγδ')
        refine ⟨β, hβ, Or.inr ⟨{1, 2}, d12 * γ₀ * δ, d21 * γ₀ * δ,
          mul_ne_zero (mul_ne_zero hd12 (left_ne_zero_of_mul hγδ')) (right_ne_zero_of_mul hγδ'),
          mul_ne_zero (mul_ne_zero hd21 (left_ne_zero_of_mul hγδ')) (right_ne_zero_of_mul hγδ'), ?_⟩⟩
        change Q' = _
        rw [hQ'_eq, hA', hB', h11, h22, hα0, hε0]
        have hc12 : ({1, 2} : Finset (Fin 4))ᶜ = {0, 3} := by decide
        rw [hc12, Finset.prod_pair (by decide : (1 : Fin 4) ≠ 2),
          Finset.prod_pair (by decide : (0 : Fin 4) ≠ 3)]
        simp only [embed24, map_mul, map_zero, rename_C, rename_X, Matrix.cons_val,
          zero_mul, zero_add, add_zero]
        ring
  · -- **CASE Q-P**: `A' = X 1 * (C δ * X 0 + C ε) + (C α * X 0 + C γ₀)`, `B' = C δ * X 0 + C ε`!
    have hA'_ma : A' = ma2 δ α ε γ₀ := by rw [hA', ma2]; ring
    have hB'_ma : B' = ma2 0 δ 0 ε := by rw [hB', ma2]; simp
    have hf := hflat_formula δ α ε γ₀ 0 δ 0 ε hA'_ma hB'_ma
    have hm4 := flat01_det3_eq_zero_of_equalSpan01 h01' ![0, 1, 2] ![1, 2, 3]
    have hm10 := flat01_det3_eq_zero_of_equalSpan01 h01' ![1, 2, 3] ![1, 2, 3]
    rw [Matrix.det_fin_three] at hm4 hm10
    simp only [Matrix.of_apply, Matrix.cons_val, hf, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl, show 1 / 2 = 0 from rfl,
      show 2 % 2 = 0 from rfl, show 2 / 2 = 1 from rfl, show 3 % 2 = 1 from rfl, ↓reduceIte, Nat.one_ne_zero, zero_mul, mul_zero, add_zero] at hm4 hm10
    have hd2_ne : (α * ε - γ₀ * δ) ^ 2 ≠ 0 := pow_ne_zero 2 hαε
    have e4 : d11 ^ 3 * ε ^ 2 = 0 :=
      (mul_eq_zero.mp (by linear_combination -hm4 : (α * ε - γ₀ * δ) ^ 2 * _ = 0)).resolve_left hd2_ne
    have e10 : d11 ^ 3 * δ ^ 2 = 0 :=
      (mul_eq_zero.mp (by linear_combination hm10 : (α * ε - γ₀ * δ) ^ 2 * _ = 0)).resolve_left hd2_ne
    have hδε : δ ≠ 0 ∨ ε ≠ 0 := by
      by_contra h0; push Not at h0; exact hαε (by simp [h0.1, h0.2])
    have hd11 : d11 = 0 := eq_zero_of_pow_eq_zero (hδε.elim
      (fun hδ ↦ (mul_eq_zero.mp e10).resolve_right (pow_ne_zero 2 hδ))
      (fun hε ↦ (mul_eq_zero.mp e4).resolve_right (pow_ne_zero 2 hε)))
    have hd12 : d12 ≠ 0 := left_ne_zero_of_mul (neg_ne_zero.mp (by simpa [hd11] using hd_det))
    have hd21 : d21 ≠ 0 := right_ne_zero_of_mul (neg_ne_zero.mp (by simpa [hd11] using hd_det))
    -- Now `d11 = 0` ⇒ column 3 of `flat01 Q'` is ZERO! By `EqualSpan01`, row 3 of `flat01 Q'` is ZERO!
    have hrow3 : flat01 Q' 3 1 = 0 :=
      flat01_row_zero_of_col_zero h01' 3 (fun i ↦ by rw [hf]; fin_cases i <;> simp [hd11]) 1
    rw [hf] at hrow3
    simp only [hd11, Fin.val_one, show (3 : Fin 4).val = 3 from rfl, show 1 / 2 = 0 from rfl, show 3 % 2 = 1 from rfl, show 3 / 2 = 1 from rfl,
      ↓reduceIte, Nat.one_ne_zero, zero_mul, mul_zero, add_zero, zero_add] at hrow3
    have hδ0 : δ = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp (by linear_combination hrow3 : d12 * δ ^ 2 = 0)).resolve_left hd12)
    have hαε' : α * ε ≠ 0 := by simpa [hδ0] using hαε
    have hα : α ≠ 0 := left_ne_zero_of_mul hαε'
    have hε : ε ≠ 0 := right_ne_zero_of_mul hαε'
    refine ⟨β, hβ, Or.inl ⟨d12 * α * ε, d21 * α * ε, d12 * ε ^ 2, d21 * ε ^ 2,
      d12 * γ₀ * ε + d21 * γ₀ * ε + d22 * ε ^ 2,
      mul_ne_zero (mul_ne_zero hd12 hα) hε, mul_ne_zero (mul_ne_zero hd21 hα) hε,
      mul_ne_zero hd12 (pow_ne_zero 2 hε), mul_ne_zero hd21 (pow_ne_zero 2 hε), ?_⟩⟩
    change Q' = _
    rw [hQ'_eq, hA', hB', hd11, hδ0]
    simp only [embed24, map_add, map_mul, map_zero, map_pow, rename_C, rename_X, Matrix.cons_val,
      zero_mul, zero_add]
    ring

end

end IntegrableSystems.CubeType.O2DirectPhase2
