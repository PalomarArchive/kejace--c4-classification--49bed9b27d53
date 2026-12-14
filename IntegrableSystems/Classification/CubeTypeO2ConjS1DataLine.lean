module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Defs

/-!
# S1 sub-case (A): the data-line expansion of `crossPoly` (O2F-66)

Tickets `docs/formalization/o2-conjS-tickets.md` §7.0 and §7.4 items 3 (O2F-66); jet tower
`docs/conjectures/o2-jet-tower.md` Lemma 14.1 and Theorem 40 Step 1.

In sub-case (A) the lower tops are not frame data, so `pairTower_of_frame` does not apply. Instead
the data are put on a line `z = level + ε·ξ` (all 11 coordinates) and substituted into
`crossPoly (evalP R) i j`, which vanishes for a GA rule (`genericAgree_iff`). For a rule of
type (α) the lower constant terms and slopes vanish at the level point, so they are `O(ε)`, and
the multihomogeneity of `homog` (`homog_mul`, degree one in each slot pair) pulls out `ε³` from
each upper term. Results, over any commutative `K`-algebra `A` (so `a`, `ξ` may be symbolic):

* `dataLine a ξ`: the line in `A[ε]`; `constantCoeff_aeval_dataLine`: at `ε = 0` it is the level
  point `levelZ a`.
* `aeval_eq_homog`: `aeval n R = homog (evalP R) n 1` for multi-affine `R` (`K` infinite).
* `aeval_loPt_of_typeAlpha`: `R(a₀, a₁, a₁, a₁, a₂, a₂, a₂, y) = 0` for type (α), in any algebra.
* `coeff_zero_lowerB`, `coeff_zero_lowerA`: the `ε⁰` coefficients of the lower terms vanish.
* `coeff_one_aeval_line` (Taylor): the `ε¹` coefficient of `R(c + εd)` is `Σ_v ∂_vR(c)·d_v`;
  `coeff_one_lowerB`: the gradient formula for the lower constant terms.
* **`aeval_dataLine_crossPoly`**: `crossPoly(level + εξ) = ε⁶ · lineCross a ξ i j`, where
  `lineCross` is the cross polynomial of the upper cubes with the lower slots replaced by the
  `ε`-divided lower terms (the exit pairs `[−B₁ : A₁]`).
* **`coeff_aeval_dataLine_crossPoly_lt_six`**, **`coeff_six_aeval_dataLine_crossPoly`**: the
  coefficients below `ε⁶` vanish, and the `ε⁶` coefficient is the cross polynomial of the upper
  cubes at `(a₁; a₂, a₂, a₂; exit pairs)` (`crossAtExit`), with the exit pairs given by the first
  derivatives of the lower terms (Lemma 14.1's `τ`-identity once the exits are named).
* `coeff_seven_aeval_dataLine_crossPoly`: the `ε⁷` coefficient is the `ε¹` coefficient of
  `lineCross` (Theorem 40 Step 1).

Not claimed: the simplification of the `ε⁷` coefficient in Theorem 40 Step 1 (that the `O(ε)`
corrections of the lower values cancel, using `∂₄P = ∂₅P = ∂₆P = 0` at the upper point), Lemma 14.1,
Theorem 40. These are O2F-67, O2F-69.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open Function Finset MvPolynomial O2MainConditional

noncomputable section

variable {K : Type*} [Field K] {A : Type*} [CommRing A] [Algebra K A]

/-! ## The data line -/

/-- The level of each of the 11 data coordinates (`ξ₀`; `ξ₁ … ξ₄`; `ξ₁₂ … ξ₃₄`). -/
def lvl11 : Fin 11 → Fin 3 := ![0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2]

/-- The level point in data coordinates. -/
def levelZ (a : Fin 3 → A) : Fin 11 → A := fun k ↦ a (lvl11 k)

/-- **The data line** `z = level + ε·ξ` in `A[ε]`. -/
def dataLine (a : Fin 3 → A) (ξ : Fin 11 → A) : Fin 11 → Polynomial A :=
  fun k ↦ Polynomial.C (a (lvl11 k)) + Polynomial.X * Polynomial.C (ξ k)

/-- Evaluation at `ε = 0` as a `K`-algebra map. -/
def evalZero : Polynomial A →ₐ[K] A := (Polynomial.aeval (0 : A)).restrictScalars K

theorem evalZero_apply (p : Polynomial A) : evalZero (K := K) p = p.coeff 0 := by
  simp [evalZero, Polynomial.coeff_zero_eq_aeval_zero]

theorem constantCoeff_aeval_dataLine (a : Fin 3 → A) (ξ : Fin 11 → A) (F : MvPolynomial (Fin 11) K) :
    (aeval (dataLine a ξ) F).coeff 0 = aeval (levelZ a) F := by
  rw [← evalZero_apply (K := K), ← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext k
  simp [evalZero, dataLine, levelZ]

/-! ## Homogenization and type (α) in any algebra -/

/-- A multi-affine `R` is the homogenization of its values, in any algebra. -/
theorem aeval_eq_homog [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (n : Fin 8 → A) :
    aeval n R = homog (evalP R) n 1 := by
  have hX : R = homog (evalP R) (fun j ↦ (X j : MvPolynomial (Fin 8) K)) 1 := by
    apply MvPolynomial.funext
    intro x
    rw [eval_homog]
    simp only [eval_X, Pi.one_apply, map_one]
    exact (homog_one (multiAffine_evalP hR) x).symm
  conv_lhs => rw [hX]
  simp only [homog, map_sum, map_mul, map_prod, map_sub, AlgHom.commutes, aeval_X, Pi.one_apply,
    map_one]

/-- **Type (α) in any algebra**: `R(a₀, a₁, a₁, a₁, a₂, a₂, a₂, y) = 0`. -/
theorem aeval_loPt_of_typeAlpha {R : MvPolynomial (Fin 8) K} (h : TypeAlpha R) (a₀ a₁ a₂ y : A) :
    aeval ![a₀, a₁, a₁, a₁, a₂, a₂, a₂, y] R = 0 := by
  have e : (![a₀, a₁, a₁, a₁, a₂, a₂, a₂, y] : Fin 8 → A) = ![a₀, a₁, a₂, y] ∘ levelMap := by
    funext v; fin_cases v <;> rfl
  rw [e, ← aeval_rename, h, map_zero]

theorem aeval_lowerVec_levelZ (a : Fin 3 → A) (c : MvPolynomial (Fin 11) K) (ℓ : Fin 4) :
    (fun j ↦ aeval (levelZ a) (lowerVec c ℓ j)) =
      ![a 0, a 1, a 1, a 1, a 2, a 2, a 2, aeval (levelZ a) c] := by
  funext j; fin_cases ℓ <;> fin_cases j <;> simp [lowerVec, levelZ, lvl11]

/-- `K`-algebra maps commute with `homog`. -/
theorem map_homog_alg {B C : Type*} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    (φ : B →ₐ[K] C) (Q : (Fin 8 → K) → K) (n d : Fin 8 → B) :
    φ (homog Q n d) = homog Q (fun j ↦ φ (n j)) (fun j ↦ φ (d j)) := by
  simp only [homog, map_sum, map_mul, map_prod, map_sub, AlgHom.commutes]

theorem aeval_levelZ_lowerB [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hα : TypeAlpha R) (a : Fin 3 → A) (ℓ : Fin 4) :
    aeval (levelZ a) (lowerB (evalP R) ℓ) = 0 := by
  rw [lowerB, map_homog_alg, aeval_lowerVec_levelZ, map_zero]
  simp only [Pi.one_apply, map_one]
  rw [show (fun _ : Fin 8 ↦ (1 : A)) = 1 from rfl, ← aeval_eq_homog hR]
  exact aeval_loPt_of_typeAlpha hα _ _ _ _

theorem aeval_levelZ_lowerA [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hα : TypeAlpha R) (a : Fin 3 → A) (ℓ : Fin 4) :
    aeval (levelZ a) (lowerA (evalP R) ℓ) = 0 := by
  rw [lowerA, map_sub, aeval_levelZ_lowerB hR hα, sub_zero, map_homog_alg,
    aeval_lowerVec_levelZ, map_one]
  simp only [Pi.one_apply, map_one]
  rw [show (fun _ : Fin 8 ↦ (1 : A)) = 1 from rfl, ← aeval_eq_homog hR]
  exact aeval_loPt_of_typeAlpha hα _ _ _ _

/-! ## Taylor coefficients along a line -/

/-- The line `c + ε·d` in `A[ε]`. -/
def line8 (c d : Fin 8 → A) : Fin 8 → Polynomial A :=
  fun v ↦ Polynomial.C (c v) + Polynomial.X * Polynomial.C (d v)

theorem coeff_zero_aeval_line8 (c d : Fin 8 → A) (F : MvPolynomial (Fin 8) K) :
    (aeval (line8 c d) F).coeff 0 = aeval c F := by
  rw [← evalZero_apply (K := K), ← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext k
  simp [evalZero, line8]

/-- **Taylor, first order**: the `ε¹` coefficient of `F(c + εd)` is `Σ_v ∂_vF(c)·d_v`. -/
theorem coeff_one_aeval_line8 (c d : Fin 8 → A) (F : MvPolynomial (Fin 8) K) :
    (aeval (line8 c d) F).coeff 1 = ∑ v, aeval c (pderiv v F) * d v := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    simp [Polynomial.algebraMap_apply]
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add, hp, hq, ← Finset.sum_add_distrib, add_mul]
  | mul_X p w hp =>
    have e : aeval (line8 c d) (p * X w) =
        aeval (line8 c d) p * Polynomial.C (c w) +
          Polynomial.X * (aeval (line8 c d) p * Polynomial.C (d w)) := by
      rw [map_mul, aeval_X, line8]; ring
    rw [e, Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.coeff_X_mul,
      Polynomial.coeff_mul_C, hp, coeff_zero_aeval_line8]
    have hv : ∀ v, aeval c (pderiv v (p * X w)) * d v =
        aeval c (pderiv v p) * d v * c w + (if v = w then aeval c p * d w else 0) := by
      intro v
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul]
      by_cases h : v = w
      · subst h; simp; ring
      · simp [Ne.symm h, h]; ring
    rw [Finset.sum_congr rfl (fun v _ ↦ hv v), Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_mul]
    simp

/-! ## The lower terms are `O(ε)` -/

variable [Infinite K] {R : MvPolynomial (Fin 8) K}

/-- The `ε`-divided lower constant term `B_ℓ(level + εξ)/ε`. -/
def lowB1 (R : MvPolynomial (Fin 8) K) (a : Fin 3 → A) (ξ : Fin 11 → A) (ℓ : Fin 4) :
    Polynomial A :=
  (aeval (dataLine a ξ) (lowerB (evalP R) ℓ)).divX

/-- The `ε`-divided lower slope `A_ℓ(level + εξ)/ε`. -/
def lowA1 (R : MvPolynomial (Fin 8) K) (a : Fin 3 → A) (ξ : Fin 11 → A) (ℓ : Fin 4) :
    Polynomial A :=
  (aeval (dataLine a ξ) (lowerA (evalP R) ℓ)).divX

theorem coeff_zero_lowerB (hR : PolyMA R) (hα : TypeAlpha R) (a : Fin 3 → A) (ξ : Fin 11 → A)
    (ℓ : Fin 4) : (aeval (dataLine a ξ) (lowerB (evalP R) ℓ)).coeff 0 = 0 := by
  rw [constantCoeff_aeval_dataLine, aeval_levelZ_lowerB hR hα]

theorem coeff_zero_lowerA (hR : PolyMA R) (hα : TypeAlpha R) (a : Fin 3 → A) (ξ : Fin 11 → A)
    (ℓ : Fin 4) : (aeval (dataLine a ξ) (lowerA (evalP R) ℓ)).coeff 0 = 0 := by
  rw [constantCoeff_aeval_dataLine, aeval_levelZ_lowerA hR hα]

theorem aeval_dataLine_lowerB (hR : PolyMA R) (hα : TypeAlpha R) (a : Fin 3 → A)
    (ξ : Fin 11 → A) (ℓ : Fin 4) :
    aeval (dataLine a ξ) (lowerB (evalP R) ℓ) = Polynomial.X * lowB1 R a ξ ℓ := by
  conv_lhs => rw [← Polynomial.X_mul_divX_add (aeval (dataLine a ξ) (lowerB (evalP R) ℓ))]
  rw [coeff_zero_lowerB hR hα, map_zero, add_zero, lowB1]

theorem aeval_dataLine_lowerA (hR : PolyMA R) (hα : TypeAlpha R) (a : Fin 3 → A)
    (ξ : Fin 11 → A) (ℓ : Fin 4) :
    aeval (dataLine a ξ) (lowerA (evalP R) ℓ) = Polynomial.X * lowA1 R a ξ ℓ := by
  conv_lhs => rw [← Polynomial.X_mul_divX_add (aeval (dataLine a ξ) (lowerA (evalP R) ℓ))]
  rw [coeff_zero_lowerA hR hα, map_zero, add_zero, lowA1]

/-- The data of lower face `ℓ` with last entry `0`, as a line. -/
def lowFaceξ (ξ : Fin 11 → A) (ℓ : Fin 4) : Fin 8 → A :=
  ![![ξ 0, ξ 1, ξ 2, ξ 3, ξ 5, ξ 6, ξ 8, 0],
    ![ξ 0, ξ 1, ξ 2, ξ 4, ξ 5, ξ 7, ξ 9, 0],
    ![ξ 0, ξ 1, ξ 3, ξ 4, ξ 6, ξ 7, ξ 10, 0],
    ![ξ 0, ξ 2, ξ 3, ξ 4, ξ 8, ξ 9, ξ 10, 0]] ℓ

/-- **The gradient formula** for the lower constant terms: the `ε¹` coefficient of `B_ℓ` is
`Σ_v ∂_vR(a₀, a₁, a₁, a₁, a₂, a₂, a₂, 0)·ξ^ℓ_v`. -/
theorem coeff_one_lowerB (hR : PolyMA R) (a : Fin 3 → A) (ξ : Fin 11 → A) (ℓ : Fin 4) :
    (aeval (dataLine a ξ) (lowerB (evalP R) ℓ)).coeff 1 =
      ∑ v, aeval ![a 0, a 1, a 1, a 1, a 2, a 2, a 2, 0] (pderiv v R) * lowFaceξ ξ ℓ v := by
  rw [lowerB, map_homog_alg]
  simp only [Pi.one_apply, map_one]
  rw [show (fun _ : Fin 8 ↦ (1 : Polynomial A)) = 1 from rfl, ← aeval_eq_homog hR]
  rw [show (fun j ↦ aeval (dataLine a ξ) (lowerVec (0 : MvPolynomial (Fin 11) K) ℓ j)) =
      line8 ![a 0, a 1, a 1, a 1, a 2, a 2, a 2, 0] (lowFaceξ ξ ℓ) by
    funext j; fin_cases ℓ <;> fin_cases j <;> simp [lowerVec, dataLine, line8, lowFaceξ, lvl11]]
  exact coeff_one_aeval_line8 _ _ R

/-! ## The upper terms are `ε³` times the upper cube at the exit pairs -/

/-- The slot weights `ε` on the three lower slots. -/
def epsW : Fin 8 → Polynomial A := ![1, 1, 1, 1, Polynomial.X, Polynomial.X, Polynomial.X, 1]

/-- Upper numerators on the line, lower slots divided by `ε`. -/
def upN1 (R : MvPolynomial (Fin 8) K) (a : Fin 3 → A) (ξ : Fin 11 → A) (c : Polynomial A) :
    Fin 4 → Fin 8 → Polynomial A :=
  let L := dataLine a ξ; let B := lowB1 R a ξ
  ![![L 1, L 5, L 6, L 7, -B 0, -B 1, -B 2, c],
    ![L 2, L 5, L 8, L 9, -B 0, -B 1, -B 3, c],
    ![L 3, L 6, L 8, L 10, -B 0, -B 2, -B 3, c],
    ![L 4, L 7, L 9, L 10, -B 1, -B 2, -B 3, c]]

/-- Upper denominators on the line, lower slots divided by `ε`. -/
def upD1 (R : MvPolynomial (Fin 8) K) (a : Fin 3 → A) (ξ : Fin 11 → A) (c : Polynomial A) :
    Fin 4 → Fin 8 → Polynomial A :=
  let D := lowA1 R a ξ
  ![![1, 1, 1, 1, D 0, D 1, D 2, c],
    ![1, 1, 1, 1, D 0, D 1, D 3, c],
    ![1, 1, 1, 1, D 0, D 2, D 3, c],
    ![1, 1, 1, 1, D 1, D 2, D 3, c]]

theorem aeval_upperN (hR : PolyMA R) (hα : TypeAlpha R) (a : Fin 3 → A) (ξ : Fin 11 → A)
    (c : MvPolynomial (Fin 11) K) (i : Fin 4) :
    (fun j ↦ aeval (dataLine a ξ) (upperN (evalP R) c i j)) =
      fun j ↦ epsW j * upN1 R a ξ (aeval (dataLine a ξ) c) i j := by
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [upperN, upN1, epsW, aeval_dataLine_lowerB hR hα]

theorem aeval_upperD (hR : PolyMA R) (hα : TypeAlpha R) (a : Fin 3 → A) (ξ : Fin 11 → A)
    (c : MvPolynomial (Fin 11) K) (i : Fin 4) :
    (fun j ↦ aeval (dataLine a ξ) (upperD (evalP R) c i j)) =
      fun j ↦ epsW j * upD1 R a ξ (aeval (dataLine a ξ) c) i j := by
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [upperD, upD1, epsW, aeval_dataLine_lowerA hR hα]

theorem prod_epsW : ∏ j, (epsW j : Polynomial A) = Polynomial.X ^ 3 := by
  simp [Fin.prod_univ_eight, epsW]; ring

/-- Upper constant term on the line, divided by `ε³`. -/
def lineB (R : MvPolynomial (Fin 8) K) (a : Fin 3 → A) (ξ : Fin 11 → A) (i : Fin 4) : Polynomial A :=
  homog (evalP R) (upN1 R a ξ 0 i) (upD1 R a ξ 1 i)

/-- Upper slope on the line, divided by `ε³`. -/
def lineA (R : MvPolynomial (Fin 8) K) (a : Fin 3 → A) (ξ : Fin 11 → A) (i : Fin 4) : Polynomial A :=
  homog (evalP R) (upN1 R a ξ 1 i) (upD1 R a ξ 0 i)

/-- The cross polynomial on the line, divided by `ε⁶`. -/
def lineCross (R : MvPolynomial (Fin 8) K) (a : Fin 3 → A) (ξ : Fin 11 → A) (i j : Fin 4) :
    Polynomial A :=
  lineB R a ξ i * lineA R a ξ j - lineB R a ξ j * lineA R a ξ i

theorem aeval_dataLine_upperB (hR : PolyMA R) (hα : TypeAlpha R) (a : Fin 3 → A)
    (ξ : Fin 11 → A) (i : Fin 4) :
    aeval (dataLine a ξ) (upperB (evalP R) i) = Polynomial.X ^ 3 * lineB R a ξ i := by
  rw [upperB, map_homog_alg, aeval_upperN hR hα, aeval_upperD hR hα, homog_mul, prod_epsW,
    map_zero, map_one, lineB]

theorem aeval_dataLine_upperA (hR : PolyMA R) (hα : TypeAlpha R) (a : Fin 3 → A)
    (ξ : Fin 11 → A) (i : Fin 4) :
    aeval (dataLine a ξ) (upperA (evalP R) i) = Polynomial.X ^ 3 * lineA R a ξ i := by
  rw [upperA, map_homog_alg, aeval_upperN hR hα, aeval_upperD hR hα, homog_mul, prod_epsW,
    map_zero, map_one, lineA]

/-- **The data-line expansion**: `crossPoly(level + εξ) = ε⁶ · lineCross`. -/
theorem aeval_dataLine_crossPoly (hR : PolyMA R) (hα : TypeAlpha R) (a : Fin 3 → A)
    (ξ : Fin 11 → A) (i j : Fin 4) :
    aeval (dataLine a ξ) (crossPoly (evalP R) i j) = Polynomial.X ^ 6 * lineCross R a ξ i j := by
  have key : ∀ x b₁ a₁ b₂ a₂ : Polynomial A,
      x ^ 3 * b₁ * (x ^ 3 * a₂) - x ^ 3 * b₂ * (x ^ 3 * a₁) = x ^ 6 * (b₁ * a₂ - b₂ * a₁) := by
    intros; ring
  rw [crossPoly, map_sub, map_mul, map_mul, aeval_dataLine_upperB hR hα a ξ i,
    aeval_dataLine_upperB hR hα a ξ j, aeval_dataLine_upperA hR hα a ξ i,
    aeval_dataLine_upperA hR hα a ξ j]
  exact key _ _ _ _ _

theorem coeff_aeval_dataLine_crossPoly_lt_six (hR : PolyMA R) (hα : TypeAlpha R) (a : Fin 3 → A)
    (ξ : Fin 11 → A) (i j : Fin 4) {k : ℕ} (hk : k < 6) :
    (aeval (dataLine a ξ) (crossPoly (evalP R) i j)).coeff k = 0 := by
  rw [aeval_dataLine_crossPoly hR hα, Polynomial.coeff_X_pow_mul', ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]

/-- **Theorem 40 Step 1, raw form**: the `ε⁷` coefficient is the `ε¹` coefficient of `lineCross`. -/
theorem coeff_seven_aeval_dataLine_crossPoly (hR : PolyMA R) (hα : TypeAlpha R) (a : Fin 3 → A)
    (ξ : Fin 11 → A) (i j : Fin 4) :
    (aeval (dataLine a ξ) (crossPoly (evalP R) i j)).coeff 7 = (lineCross R a ξ i j).coeff 1 := by
  rw [aeval_dataLine_crossPoly hR hα, Polynomial.coeff_X_pow_mul']
  simp

/-- The exit pair numerators `−B₁`: the upper cube at `(a₁; a₂, a₂, a₂; exit pairs)`. -/
def exN (R : MvPolynomial (Fin 8) K) (a : Fin 3 → A) (ξ : Fin 11 → A) (c : A) :
    Fin 4 → Fin 8 → A :=
  let b := fun ℓ ↦ (aeval (dataLine a ξ) (lowerB (evalP R) ℓ)).coeff 1
  ![![a 1, a 2, a 2, a 2, -b 0, -b 1, -b 2, c],
    ![a 1, a 2, a 2, a 2, -b 0, -b 1, -b 3, c],
    ![a 1, a 2, a 2, a 2, -b 0, -b 2, -b 3, c],
    ![a 1, a 2, a 2, a 2, -b 1, -b 2, -b 3, c]]

/-- The exit pair denominators `A₁`. -/
def exD (R : MvPolynomial (Fin 8) K) (a : Fin 3 → A) (ξ : Fin 11 → A) (c : A) :
    Fin 4 → Fin 8 → A :=
  let α := fun ℓ ↦ (aeval (dataLine a ξ) (lowerA (evalP R) ℓ)).coeff 1
  ![![1, 1, 1, 1, α 0, α 1, α 2, c],
    ![1, 1, 1, 1, α 0, α 1, α 3, c],
    ![1, 1, 1, 1, α 0, α 2, α 3, c],
    ![1, 1, 1, 1, α 1, α 2, α 3, c]]

/-- The cross polynomial of the upper cubes at `(a₁; a₂, a₂, a₂; exit pairs)`. -/
def crossAtExit (R : MvPolynomial (Fin 8) K) (a : Fin 3 → A) (ξ : Fin 11 → A) (i j : Fin 4) : A :=
  homog (evalP R) (exN R a ξ 0 i) (exD R a ξ 1 i) * homog (evalP R) (exN R a ξ 1 j) (exD R a ξ 0 j) -
    homog (evalP R) (exN R a ξ 0 j) (exD R a ξ 1 j) * homog (evalP R) (exN R a ξ 1 i) (exD R a ξ 0 i)

omit [Infinite K] in
theorem evalZero_upN1 (a : Fin 3 → A) (ξ : Fin 11 → A) (c : Polynomial A) (i : Fin 4) :
    (fun j ↦ evalZero (K := K) (upN1 R a ξ c i j)) = exN R a ξ (c.coeff 0) i := by
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [upN1, exN, evalZero_apply, dataLine, lvl11, lowB1, Polynomial.coeff_divX]

omit [Infinite K] in
theorem evalZero_upD1 (a : Fin 3 → A) (ξ : Fin 11 → A) (c : Polynomial A) (i : Fin 4) :
    (fun j ↦ evalZero (K := K) (upD1 R a ξ c i j)) = exD R a ξ (c.coeff 0) i := by
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [upD1, exD, evalZero_apply, lowA1, Polynomial.coeff_divX]

omit [Infinite K] in
theorem evalZero_lineB (a : Fin 3 → A) (ξ : Fin 11 → A) (i : Fin 4) :
    evalZero (K := K) (lineB R a ξ i) = homog (evalP R) (exN R a ξ 0 i) (exD R a ξ 1 i) := by
  unfold lineB
  rw [map_homog_alg, evalZero_upN1, evalZero_upD1, Polynomial.coeff_zero, Polynomial.coeff_one_zero]

omit [Infinite K] in
theorem evalZero_lineA (a : Fin 3 → A) (ξ : Fin 11 → A) (i : Fin 4) :
    evalZero (K := K) (lineA R a ξ i) = homog (evalP R) (exN R a ξ 1 i) (exD R a ξ 0 i) := by
  unfold lineA
  rw [map_homog_alg, evalZero_upN1, evalZero_upD1, Polynomial.coeff_zero, Polynomial.coeff_one_zero]

/-- **The `ε⁶` coefficient** (Lemma 14.1's identity): the cross polynomial of the upper cubes at
`(a₁; a₂, a₂, a₂; [−B₁ : A₁])`, with `B₁, A₁` the `ε¹` coefficients of the lower terms (gradient
formula `coeff_one_lowerB`). -/
theorem coeff_six_aeval_dataLine_crossPoly (hR : PolyMA R) (hα : TypeAlpha R) (a : Fin 3 → A)
    (ξ : Fin 11 → A) (i j : Fin 4) :
    (aeval (dataLine a ξ) (crossPoly (evalP R) i j)).coeff 6 = crossAtExit R a ξ i j := by
  rw [aeval_dataLine_crossPoly hR hα, Polynomial.coeff_X_pow_mul']
  simp only [le_refl, ite_true, Nat.sub_self]
  rw [← evalZero_apply (K := K)]
  unfold lineCross crossAtExit
  rw [map_sub, map_mul, map_mul, evalZero_lineB, evalZero_lineB, evalZero_lineA, evalZero_lineA]

end

end IntegrableSystems.CubeType.O2ConjS1
