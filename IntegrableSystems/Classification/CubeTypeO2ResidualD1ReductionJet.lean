module

public import IntegrableSystems.Classification.CubeTypeO2ResidualDivisor
public import Mathlib.Algebra.DualNumber

/-!
# Transverse-pivot obstruction (Lemma 19.1) and upstream D1 jet reductions (§§19–21, 23)

This module formalizes the formal-local transverse-pivot obstruction of
`docs/conjectures/o2-rds-astra.md` §19 via `DualNumber` lifts on `Localization.Away h`
and `O2ResidualDivisor.pivot_dvd_of_flat_cross` (requiring no formal power series),
together with the exact linear-algebraic rank, private-singleton, and alternating-hyperplane
theorems used in §§20.1–20.4, §§21.1–21.3, and §23.1:

1. **Lemma 19.1 (`pivot_grad_proportional_of_flat_cross`, `transverse_pivot_false_of_flat_cross`)**:
   For an irreducible multiaffine cube rule `R` with `(7 : Fin 8) ∈ R.vars`, if two rational
   upper input maps `f = ratLocMapHom N₁ _` (with `q * ratJacobianDet N₁ q e ∣ h`) and `g`
   satisfy the cleared cross identity in `Localization.Away h`, `eval w₀ h ≠ 0`, and
   `f (pivot7Free R)` vanishes at `w₀`, then there exists `λ : K` such that the first-order
   directional derivative of `g (pivot7Free R)` at `w₀` equals `λ` times that of
   `f (pivot7Free R)` in every direction `v : Fin m → K`. In particular, a private direction
   annihilating `d(f A)(w₀)` while not annihilating `d(g A)(w₀)` is impossible (`False`).

2. **Upper first-jet linear maps and exact rank/private-singleton witnesses (§§20.1–20.4, §21.1)**:
   For a lower level gradient `G = (g₁, g₂, g₃; g₄, g₅, g₆)`, defines the four upper first-jet
   linear maps `upperJetMap G : Fin 4 → (Fin 10 → K) → (Fin 7 → K)` on the 10-dimensional
   initial-data tangent space `(a, b, c, d; p, q, h, s, t, k)` and proves the exact `7 × 7`
   submersive minor and private-singleton transverse-pivot witnesses for:
   - §20.1 `(0, a₂, a₃; 0, 0, v)` (`a₂ v ≠ 0`),
   - §20.2 `(0, 0, r; u, z, -z)` (`r u ≠ 0`),
   - §20.3 `(0, 0, r; 0, u, v)` (`r (u + v) ≠ 0`),
   - §20.4 `(0, r, 0; u, w, v)` (`r ≠ 0`, `(u, w, v) ≠ 0`),
   - §21.1 `(κ, 0, 0; u, w, v)` (`(u, w, v) ≠ 0`, `u + w + v = 0`).

3. **Binary pure level-one non-dominant dichotomy (§21.3, `binary_pure_level1_nondominant_dichotomy`)**:
   If `G = (a, b, c; 0, 0, 0)` with `a + b + c = κ ≠ 0` has all four `7 × 7` upper minors
   vanishing, then `G` is one of `κ e₁`, `κ e₂`, `κ e₃`, or `κ(1, -1, 1; 0, 0, 0)`.

4. **Alternating hyperplane linear invariant lemma (§23.1, `alternating_H_linear_proportional_eq_zero`)**:
   For `G = κ(1, -1, 1; 0, 0, 0)` (`κ ≠ 0`), any linear form `P` on `H` with zero left and right
   coefficient sums whose four upper pullbacks are pairwise proportional must vanish identically.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ResidualD1Reduction

open Function Finset MvPolynomial DualNumber
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2ResidualPivot
open IntegrableSystems.CubeType.O2ResidualDivisor
open IntegrableSystems.CubeType.O2ResidualJacobianRational

noncomputable section

variable {K : Type*} [Field K]

/-! ## Section 1: Dual-number first-jet lift and Lemma 19.1 -/

/-- First-order jet homomorphism `K[X₁, …, Xₘ] →+* DualNumber K` at base point `w₀` in direction `v`,
sending `X j ↦ w₀ j + (v j) ε`. -/
def polyJet₁ {m : ℕ} (w₀ v : Fin m → K) : MvPolynomial (Fin m) K →+* DualNumber K :=
  MvPolynomial.eval₂Hom (TrivSqZeroExt.inlHom K K)
    (fun j => TrivSqZeroExt.inl (w₀ j) + TrivSqZeroExt.inr (v j))

@[simp]
theorem polyJet₁_fst {m : ℕ} (w₀ v : Fin m → K) (P : MvPolynomial (Fin m) K) :
    (polyJet₁ w₀ v P).fst = MvPolynomial.eval w₀ P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [polyJet₁]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, TrivSqZeroExt.fst_mul, hp]
    simp [polyJet₁]

/-- Evaluation at `w₀` lifted to `Localization.Away h` when `eval w₀ h ≠ 0`. -/
def locEval {m : ℕ} {h : MvPolynomial (Fin m) K} (w₀ : Fin m → K)
    (hh : MvPolynomial.eval w₀ h ≠ 0) : Localization.Away h →+* K :=
  IsLocalization.Away.lift h (g := MvPolynomial.eval w₀) (IsUnit.mk0 _ hh)

@[simp]
theorem locEval_algebraMap {m : ℕ} {h : MvPolynomial (Fin m) K} (w₀ : Fin m → K)
    (hh : MvPolynomial.eval w₀ h ≠ 0) (P : MvPolynomial (Fin m) K) :
    locEval w₀ hh (algebraMap (MvPolynomial (Fin m) K) (Localization.Away h) P) =
      MvPolynomial.eval w₀ P :=
  IsLocalization.Away.lift_eq _ _ _

/-- A dual number with nonzero `.fst` part is a unit in `DualNumber K`. -/
theorem isUnit_dualNumber_of_fst_ne_zero {x : DualNumber K} (hx : x.fst ≠ 0) : IsUnit x := by
  refine ⟨⟨x, TrivSqZeroExt.inl x.fst⁻¹ + TrivSqZeroExt.inr (-(x.fst⁻¹ * x.fst⁻¹ * x.snd)), ?_, ?_⟩, rfl⟩
  · ext
    · simp [mul_inv_cancel₀ hx]
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, zero_add, smul_eq_mul, op_smul_eq_mul, TrivSqZeroExt.snd_one]
      field_simp [hx]; ring
  · ext
    · simp [inv_mul_cancel₀ hx]
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, zero_add, smul_eq_mul, op_smul_eq_mul, TrivSqZeroExt.snd_one]
      field_simp [hx]; ring

/-- First-order jet homomorphism `Localization.Away h →+* DualNumber K` at `w₀` in direction `v`
whenever `eval w₀ h ≠ 0`. -/
def locJet₁ {m : ℕ} {h : MvPolynomial (Fin m) K} (w₀ v : Fin m → K)
    (hh : MvPolynomial.eval w₀ h ≠ 0) : Localization.Away h →+* DualNumber K :=
  IsLocalization.Away.lift h (g := polyJet₁ w₀ v)
    (isUnit_dualNumber_of_fst_ne_zero (by simpa [polyJet₁_fst] using hh))

@[simp]
theorem locJet₁_algebraMap {m : ℕ} {h : MvPolynomial (Fin m) K} (w₀ v : Fin m → K)
    (hh : MvPolynomial.eval w₀ h ≠ 0) (P : MvPolynomial (Fin m) K) :
    locJet₁ w₀ v hh (algebraMap (MvPolynomial (Fin m) K) (Localization.Away h) P) =
      polyJet₁ w₀ v P :=
  IsLocalization.Away.lift_eq _ _ _

/-- The `.fst` part of `locJet₁ w₀ v hh x` equals `locEval w₀ hh x` and is independent of `v`. -/
@[simp]
theorem locJet₁_fst {m : ℕ} {h : MvPolynomial (Fin m) K} (w₀ v : Fin m → K)
    (hh : MvPolynomial.eval w₀ h ≠ 0) (x : Localization.Away h) :
    (locJet₁ w₀ v hh x).fst = locEval w₀ hh x := by
  have hcomp : (TrivSqZeroExt.fstHom K K K).toRingHom.comp (locJet₁ w₀ v hh) = locEval w₀ hh := by
    apply IsLocalization.ringHom_ext (Submonoid.powers h)
    apply RingHom.ext; intro P
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      TrivSqZeroExt.fstHom_apply, locJet₁_algebraMap, locEval_algebraMap, polyJet₁_fst]
  exact RingHom.congr_fun hcomp x

/-- **Lemma 19.1 (Transverse-pivot proportionality from rational flatness, positive form)**:
for an irreducible multiaffine cube rule `R` with `(7 : Fin 8) ∈ R.vars`, if `f = ratLocMapHom N q`
is flat in `Localization.Away h` (`q * ratJacobianDet N q e ∣ h`), `g` satisfies the cleared
cross identity with `f`, `eval w₀ h ≠ 0`, and `f (pivot7Free R)` vanishes at `w₀`, then there
exists a single scalar `λ : K` (independent of `v`) such that for every direction `v : Fin m → K`,
`d_v(g (pivot7Free R))(w₀) = λ * d_v(f (pivot7Free R))(w₀)`. -/
theorem pivot_grad_proportional_of_flat_cross {m : ℕ} {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (hIrr : Irreducible R) (h7 : (7 : Fin 8) ∈ R.vars)
    (N : Fin 7 → MvPolynomial (Fin m) K) (q : MvPolynomial (Fin m) K)
    (e : Fin 7 → Fin m) (he : Function.Injective e)
    {h : MvPolynomial (Fin m) K} (hdvd : q * ratJacobianDet N q e ∣ h)
    (g : MvPolynomial (Fin 7) K →+* Localization.Away h)
    (hcross :
      ratLocMapHom N (dvd_trans (dvd_mul_right q _) hdvd) (const7Free R) *
          g (pivot7Free R) =
        ratLocMapHom N (dvd_trans (dvd_mul_right q _) hdvd) (pivot7Free R) *
          g (const7Free R))
    (w₀ : Fin m → K) (hh : MvPolynomial.eval w₀ h ≠ 0)
    (hzero : locEval w₀ hh (ratLocMapHom N (dvd_trans (dvd_mul_right q _) hdvd) (pivot7Free R)) = 0) :
    ∃ c : K, ∀ v : Fin m → K,
      (locJet₁ w₀ v hh (g (pivot7Free R))).snd =
        c * (locJet₁ w₀ v hh (ratLocMapHom N (dvd_trans (dvd_mul_right q _) hdvd) (pivot7Free R))).snd := by
  have hflat : (ratLocMapHom N (dvd_trans (dvd_mul_right q _) hdvd)).Flat :=
    ringHom_flat_ratLocMapHom_of_dvd N q e he hdvd
  obtain ⟨q₀, hq₀⟩ := pivot_dvd_of_flat_cross hR hIrr h7 _ g hflat hcross
  refine ⟨locEval w₀ hh q₀, fun v => ?_⟩
  have h1 := congrArg (fun x => (locJet₁ w₀ v hh x).snd) hq₀
  simp only [map_mul, TrivSqZeroExt.snd_mul, locJet₁_fst, hzero, smul_eq_mul, op_smul_eq_mul,
    zero_mul, zero_add] at h1
  rw [mul_comm] at h1
  exact h1

/-- **Lemma 19.1 (Contradiction form)**: under the hypotheses of
`pivot_grad_proportional_of_flat_cross`, if there exists a direction `v : Fin m → K` such that
`d_v(f (pivot7Free R))(w₀) = 0` and `d_v(g (pivot7Free R))(w₀) ≠ 0` (e.g. a private singleton
direction for `g` absent from `f`), then `False`. -/
theorem transverse_pivot_false_of_flat_cross {m : ℕ} {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (hIrr : Irreducible R) (h7 : (7 : Fin 8) ∈ R.vars)
    (N : Fin 7 → MvPolynomial (Fin m) K) (q : MvPolynomial (Fin m) K)
    (e : Fin 7 → Fin m) (he : Function.Injective e)
    {h : MvPolynomial (Fin m) K} (hdvd : q * ratJacobianDet N q e ∣ h)
    (g : MvPolynomial (Fin 7) K →+* Localization.Away h)
    (hcross :
      ratLocMapHom N (dvd_trans (dvd_mul_right q _) hdvd) (const7Free R) *
          g (pivot7Free R) =
        ratLocMapHom N (dvd_trans (dvd_mul_right q _) hdvd) (pivot7Free R) *
          g (const7Free R))
    (w₀ : Fin m → K) (hh : MvPolynomial.eval w₀ h ≠ 0)
    (hzero : locEval w₀ hh (ratLocMapHom N (dvd_trans (dvd_mul_right q _) hdvd) (pivot7Free R)) = 0)
    (v : Fin m → K)
    (hfv : (locJet₁ w₀ v hh (ratLocMapHom N (dvd_trans (dvd_mul_right q _) hdvd) (pivot7Free R))).snd = 0)
    (hgv : (locJet₁ w₀ v hh (g (pivot7Free R))).snd ≠ 0) : False := by
  obtain ⟨c, hc⟩ := pivot_grad_proportional_of_flat_cross hR hIrr h7 N q e he hdvd g hcross w₀ hh hzero
  have := hc v
  rw [hfv, mul_zero] at this
  exact hgv this

/-! ## Section 2: Upper first-jet linear maps and exact rank/private-singleton witnesses (§§20–21) -/

/-- Lower first-order output linear forms `(P, Q, R, S)` for a lower level gradient
`G = (g₁, g₂, g₃; g₄, g₅, g₆)` (`Fin 6 → K`) on the 10-dimensional initial-data tangent space
`z = (a, b, c, d; p, q, h, s, t, k)` (`Fin 10 → K`, matching `(1,2,3,4; 12,13,14,23,24,34)`). -/
def lowerOutJet (G : Fin 6 → K) (ℓ : Fin 4) (z : Fin 10 → K) : K :=
  match ℓ with
  | 0 => G 0 * z 0 + G 1 * z 1 + G 2 * z 2 + G 3 * z 4 + G 4 * z 5 + G 5 * z 7
  | 1 => G 0 * z 0 + G 1 * z 1 + G 2 * z 3 + G 3 * z 4 + G 4 * z 6 + G 5 * z 8
  | 2 => G 0 * z 0 + G 1 * z 2 + G 2 * z 3 + G 3 * z 5 + G 4 * z 6 + G 5 * z 9
  | 3 => G 0 * z 1 + G 1 * z 2 + G 2 * z 3 + G 3 * z 7 + G 4 * z 8 + G 5 * z 9

/-- The four upper first-jet linear maps `V₁, V₂, V₃, V₄ : (Fin 10 → K) → (Fin 7 → K)`
associated to a lower level gradient `G : Fin 6 → K`. -/
def upperJetMap (G : Fin 6 → K) (u : Fin 4) (z : Fin 10 → K) : Fin 7 → K :=
  match u with
  | 0 => ![z 0, z 4, z 5, z 6, lowerOutJet G 0 z, lowerOutJet G 1 z, lowerOutJet G 2 z]
  | 1 => ![z 1, z 4, z 7, z 8, lowerOutJet G 0 z, lowerOutJet G 1 z, lowerOutJet G 3 z]
  | 2 => ![z 2, z 5, z 7, z 9, lowerOutJet G 0 z, lowerOutJet G 2 z, lowerOutJet G 3 z]
  | 3 => ![z 3, z 6, z 8, z 9, lowerOutJet G 1 z, lowerOutJet G 2 z, lowerOutJet G 3 z]

/-- The `7 × 7` Jacobian matrix of `upperJetMap G u` with respect to a 7-tuple of initial
coordinates `e : Fin 7 → Fin 10`. -/
def upperJetMatrix (G : Fin 6 → K) (u : Fin 4) (e : Fin 7 → Fin 10) : Matrix (Fin 7) (Fin 7) K :=
  Matrix.of fun i j => upperJetMap G u (Pi.single (e j) 1) i

/-- Helper: determinant of a `7 × 7` block-triangular matrix whose first 4 rows are
`[I₄ | 0]` (each row `i < 4` has a `1` at column `i` and `0` elsewhere) equals the
determinant of the lower-right `3 × 3` block. -/
private theorem det_block_upper7 (M : Matrix (Fin 7) (Fin 7) K)
    (h0 : ∀ j : Fin 7, M 0 j = if j = 0 then 1 else 0)
    (h1 : ∀ j : Fin 7, M 1 j = if j = 1 then 1 else 0)
    (h2 : ∀ j : Fin 7, M 2 j = if j = 2 then 1 else 0)
    (h3 : ∀ j : Fin 7, M 3 j = if j = 3 then 1 else 0) :
    M.det =
      M 4 4 * (M 5 5 * M 6 6 - M 5 6 * M 6 5) -
      M 4 5 * (M 5 4 * M 6 6 - M 5 6 * M 6 4) +
      M 4 6 * (M 5 4 * M 6 5 - M 5 5 * M 6 4) := by
  let B : Matrix (Fin 3) (Fin 3) K :=
    Matrix.of fun i j => M ⟨i.val + 4, by omega⟩ ⟨j.val + 4, by omega⟩
  have hblock : M = Matrix.reindex (finSumFinEquiv (m := 4) (n := 3)) (finSumFinEquiv (m := 4) (n := 3))
      (Matrix.fromBlocks (1 : Matrix (Fin 4) (Fin 4) K) 0
        (Matrix.of fun i j => M ⟨i.val + 4, by omega⟩ ⟨j.val, by omega⟩) B) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, h0, h1, h2, h3, Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv,
        Fin.addCases, Matrix.fromBlocks, Matrix.one_apply]
  conv_lhs => rw [hblock]
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul,
    Matrix.det_fin_three]
  simp only [B, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  change M 4 4 * M 5 5 * M 6 6 - M 4 4 * M 5 6 * M 6 5 - M 4 5 * M 5 4 * M 6 6 +
      M 4 5 * M 5 6 * M 6 4 + M 4 6 * M 5 4 * M 6 5 - M 4 6 * M 5 5 * M 6 4 = _
  ring

/-- **§20.1 (`(0, a₂, a₃; 0, 0, v)`, `v ≠ 0`)**: `V₁` is submersive (`det = v³ ≠ 0`) and
`V₄` has zero `a`-component (so `V₁` has private singleton `a` absent from `V₄`). -/
theorem jet20_1_submersive (a₂ a₃ v : K) :
    (upperJetMatrix ![0, a₂, a₃, 0, 0, v] 0 ![0, 4, 5, 6, 7, 8, 9]).det = v ^ 3 ∧
    upperJetMap ![0, a₂, a₃, 0, 0, v] 3 (Pi.single 0 1) = 0 := by
  constructor
  · rw [det_block_upper7]
    · simp [upperJetMatrix, upperJetMap, lowerOutJet, Pi.single_apply]; ring
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
  · ext i; fin_cases i <;> simp [upperJetMap, lowerOutJet, Pi.single_apply]

/-- **§20.2 (`(0, 0, r; u, z, -z)`, `u ≠ 0`)**: `V₄` is submersive (`det = u³ ≠ 0`) on
`(d, h, t, k; p, q, s)` and vanishes on the private singleton `a` (`0`), while `V₁` has `a` in slot 0. -/
theorem jet20_2_submersive (r u z : K) :
    (upperJetMatrix ![0, 0, r, u, z, -z] 3 ![3, 6, 8, 9, 4, 5, 7]).det = u ^ 3 ∧
    upperJetMap ![0, 0, r, u, z, -z] 3 (Pi.single 0 1) = 0 ∧
    upperJetMap ![0, 0, r, u, z, -z] 0 (Pi.single 0 1) = Pi.single 0 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [det_block_upper7]
    · simp [upperJetMatrix, upperJetMap, lowerOutJet, Pi.single_apply]; ring
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
  · ext i; fin_cases i <;> simp [upperJetMap, lowerOutJet, Pi.single_apply]
  · ext i; fin_cases i <;> simp [upperJetMap, lowerOutJet, Pi.single_apply]

/-- **§20.3 (`(0, 0, r; 0, u, v)`, `r (u + v) ≠ 0`)**: `V₂` is submersive (`det = r² v` on
`(b, p, s, t; c, d, k)` when `v ≠ 0`, and `det = r² u` on `(b, p, s, t; c, d, h)` when `v = 0, u ≠ 0`),
and vanishes on the private singleton `a`, while `V₁` has `a` in slot 0. -/
theorem jet20_3_submersive (r u v : K) :
    (upperJetMatrix ![0, 0, r, 0, u, v] 1 ![1, 4, 7, 8, 2, 3, 9]).det = r ^ 2 * v ∧
    (upperJetMatrix ![0, 0, r, 0, u, 0] 1 ![1, 4, 7, 8, 2, 6, 3]).det = r ^ 2 * u ∧
    upperJetMap ![0, 0, r, 0, u, v] 1 (Pi.single 0 1) = 0 ∧
    upperJetMap ![0, 0, r, 0, u, v] 0 (Pi.single 0 1) = Pi.single 0 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [det_block_upper7]
    · simp [upperJetMatrix, upperJetMap, lowerOutJet, Pi.single_apply]; ring
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
  · rw [det_block_upper7]
    · simp [upperJetMatrix, upperJetMap, lowerOutJet, Pi.single_apply]; ring
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
  · ext i; fin_cases i <;> simp [upperJetMap, lowerOutJet, Pi.single_apply]
  · ext i; fin_cases i <;> simp [upperJetMap, lowerOutJet, Pi.single_apply]

/-- **§20.4 & §21.1 (`(0, r, 0; u, w, v)`, `r ≠ 0`, `(u, w, v) ≠ 0`)**:
- if `v ≠ 0`, `V₁` is submersive (`det = v² r`) and vanishes on private singleton `d` (`3`), while `V₄(e₃) = e₀`;
- if `v = 0, u ≠ 0`, `V₄` is submersive (`det = u³`) and vanishes on private singleton `a` (`0`), while `V₁(e₀) = e₀`;
- if `u = v = 0, w ≠ 0`, `V₂` is submersive (`det = -w² r`) and vanishes on private singleton `a` (`0`), while `V₁(e₀) = e₀`. -/
theorem jet20_4_submersive (r u w v : K) :
    (upperJetMatrix ![0, r, 0, u, w, v] 0 ![0, 4, 5, 6, 7, 8, 2]).det = v ^ 2 * r ∧
    (upperJetMatrix ![0, r, 0, u, w, 0] 3 ![3, 6, 8, 9, 4, 5, 7]).det = u ^ 3 ∧
    (upperJetMatrix ![0, r, 0, 0, w, 0] 1 ![1, 4, 7, 8, 5, 6, 2]).det = w ^ 2 * r ∧
    upperJetMap ![0, r, 0, u, w, v] 0 (Pi.single 3 1) = 0 ∧
    upperJetMap ![0, r, 0, u, w, v] 3 (Pi.single 3 1) = Pi.single 0 1 ∧
    upperJetMap ![0, r, 0, u, w, v] 3 (Pi.single 0 1) = 0 ∧
    upperJetMap ![0, r, 0, u, w, v] 1 (Pi.single 0 1) = 0 ∧
    upperJetMap ![0, r, 0, u, w, v] 0 (Pi.single 0 1) = Pi.single 0 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [det_block_upper7]
    · simp [upperJetMatrix, upperJetMap, lowerOutJet, Pi.single_apply]; ring
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
  · rw [det_block_upper7]
    · simp [upperJetMatrix, upperJetMap, lowerOutJet, Pi.single_apply]; ring
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
  · rw [det_block_upper7]
    · simp [upperJetMatrix, upperJetMap, lowerOutJet, Pi.single_apply]; ring
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
  · ext i; fin_cases i <;> simp [upperJetMap, lowerOutJet, Pi.single_apply]
  · ext i; fin_cases i <;> simp [upperJetMap, lowerOutJet, Pi.single_apply]
  · ext i; fin_cases i <;> simp [upperJetMap, lowerOutJet, Pi.single_apply]
  · ext i; fin_cases i <;> simp [upperJetMap, lowerOutJet, Pi.single_apply]
  · ext i; fin_cases i <;> simp [upperJetMap, lowerOutJet, Pi.single_apply]

/-- **§21.1 (`(κ, 0, 0; u, w, v)`, `(u, w, v) ≠ 0`, `u + w + v = 0`)**:
- if `u ≠ 0`, `V₄` is submersive (`det = u³`) and vanishes on private singleton `c` (`2`), while `V₃(e₂) = e₀`;
- if `u = 0`, then `v = -w ≠ 0`, `V₁` is submersive (`det = v³`) and vanishes on private singleton `c` (`2`), while `V₃(e₂) = e₀`. -/
theorem jet21_1_submersive (κ u w v : K) :
    (upperJetMatrix ![κ, 0, 0, u, w, v] 3 ![3, 6, 8, 9, 4, 5, 7]).det = u ^ 3 ∧
    (upperJetMatrix ![κ, 0, 0, 0, w, v] 0 ![0, 4, 5, 6, 7, 8, 9]).det = v ^ 3 ∧
    upperJetMap ![κ, 0, 0, u, w, v] 3 (Pi.single 2 1) = 0 ∧
    upperJetMap ![κ, 0, 0, u, w, v] 0 (Pi.single 2 1) = 0 ∧
    upperJetMap ![κ, 0, 0, u, w, v] 2 (Pi.single 2 1) = Pi.single 0 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [det_block_upper7]
    · simp [upperJetMatrix, upperJetMap, lowerOutJet, Pi.single_apply]; ring
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
  · rw [det_block_upper7]
    · simp [upperJetMatrix, upperJetMap, lowerOutJet, Pi.single_apply]; ring
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
  · ext i; fin_cases i <;> simp [upperJetMap, lowerOutJet, Pi.single_apply]
  · ext i; fin_cases i <;> simp [upperJetMap, lowerOutJet, Pi.single_apply]
  · ext i; fin_cases i <;> simp [upperJetMap, lowerOutJet, Pi.single_apply]

/-! ## Section 3: Binary pure level-one rank determinants and §21.3 dichotomy -/

/-- Exact `7 × 7` upper first-jet determinants (21.6) for a pure level-one gradient
`G = (a, b, c; 0, 0, 0)`. -/
theorem jet21_3_dets (a b c : K) :
    (upperJetMatrix ![a, b, c, 0, 0, 0] 0 ![0, 4, 5, 6, 1, 2, 3]).det = -(b * c * (b + c)) ∧
    (upperJetMatrix ![a, b, c, 0, 0, 0] 1 ![1, 4, 7, 8, 0, 2, 3]).det = -(a * c * (b + c)) ∧
    (upperJetMatrix ![a, b, c, 0, 0, 0] 2 ![2, 5, 7, 9, 0, 1, 3]).det = -(a * c * (a + b)) ∧
    (upperJetMatrix ![a, b, c, 0, 0, 0] 3 ![3, 6, 8, 9, 0, 1, 2]).det = -(a * b * (a + b)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [det_block_upper7]
    · simp [upperJetMatrix, upperJetMap, lowerOutJet, Pi.single_apply]; ring
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
  · rw [det_block_upper7]
    · simp [upperJetMatrix, upperJetMap, lowerOutJet, Pi.single_apply]; ring
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
  · rw [det_block_upper7]
    · simp [upperJetMatrix, upperJetMap, lowerOutJet, Pi.single_apply]; ring
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
  · rw [det_block_upper7]
    · simp [upperJetMatrix, upperJetMap, lowerOutJet, Pi.single_apply]; ring
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]
    · intro j; fin_cases j <;> simp [upperJetMatrix, upperJetMap, Pi.single_apply]

/-- **§21.3 dichotomy (`binary_pure_level1_nondominant_dichotomy`)**:
if `a + b + c = κ ≠ 0` and all four rank-7 determinants (21.6) vanish, then `(a, b, c)` is one
of `(κ, 0, 0)`, `(0, κ, 0)`, `(0, 0, κ)`, or `(κ, -κ, κ)`. -/
theorem binary_pure_level1_nondominant_dichotomy {a b c κ : K}
    (hsum : a + b + c = κ) (hκ : κ ≠ 0)
    (h1 : b * c * (b + c) = 0) (h2 : a * c * (b + c) = 0)
    (h3 : a * c * (a + b) = 0) (h4 : a * b * (a + b) = 0) :
    (a = κ ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = κ ∧ c = 0) ∨
    (a = 0 ∧ b = 0 ∧ c = κ) ∨ (a = κ ∧ b = -κ ∧ c = κ) := by
  by_cases hac : a * c ≠ 0
  · have hbc : b + c = 0 := (mul_eq_zero.mp h2).resolve_left hac
    have hab : a + b = 0 := (mul_eq_zero.mp h3).resolve_left hac
    right; right; right
    exact ⟨by linear_combination hsum - hbc, by linear_combination -hsum + hbc + hab,
      by linear_combination hsum - hab⟩
  · push Not at hac
    rcases mul_eq_zero.mp hac with ha | hc
    · have hbc_ne : b + c ≠ 0 := fun h0 => hκ (by linear_combination -hsum + ha + h0)
      have hbc0 : b * c = 0 := (mul_eq_zero.mp h1).resolve_right hbc_ne
      rcases mul_eq_zero.mp hbc0 with hb | hc
      · right; right; left; exact ⟨ha, hb, by linear_combination hsum - ha - hb⟩
      · right; left; exact ⟨ha, by linear_combination hsum - ha - hc, hc⟩
    · have hab_ne : a + b ≠ 0 := fun h0 => hκ (by linear_combination -hsum + hc + h0)
      have hab0 : a * b = 0 := (mul_eq_zero.mp h4).resolve_right hab_ne
      rcases mul_eq_zero.mp hab0 with ha | hb
      · right; left; exact ⟨ha, by linear_combination hsum - ha - hc, hc⟩
      · left; exact ⟨by linear_combination hsum - hb - hc, hb, hc⟩

/-! ## Section 4: Alternating hyperplane linear invariant lemma (§23.1) -/

/-- **§23.1 core linear lemma (`alternating_H_linear_proportional_eq_zero`)**:
for `G = κ(1, -1, 1; 0, 0, 0)` (`κ ≠ 0`), let `P(X₁, …, X₆) = ∑ αᵢ Xᵢ` be a linear form on
the hyperplane `H = {X₀ = (X₄ - X₅ + X₆)/κ}` with `α₁ + α₂ + α₃ = 0` and `α₄ + α₅ + α₆ = 0`.
If the four pullbacks `P ∘ Vᵢ` (`i = 0, 1, 2, 3`) are pairwise proportional (all lie in a
common 1-dimensional subspace), then `P = 0`. -/
theorem alternating_H_linear_proportional_eq_zero {κ : K} (hκ : κ ≠ 0)
    (α : Fin 6 → K)
    (hsumL : α 0 + α 1 + α 2 = 0) (hsumR : α 3 + α 4 + α 5 = 0)
    (hprop : ∀ i j : Fin 4, ∀ z w : Fin 10 → K,
      (∑ k : Fin 6, α k * upperJetMap ![κ, -κ, κ, 0, 0, 0] i z k.succ) *
        (∑ k : Fin 6, α k * upperJetMap ![κ, -κ, κ, 0, 0, 0] j w k.succ) =
      (∑ k : Fin 6, α k * upperJetMap ![κ, -κ, κ, 0, 0, 0] j z k.succ) *
        (∑ k : Fin 6, α k * upperJetMap ![κ, -κ, κ, 0, 0, 0] i w k.succ)) :
    α = 0 := by
  let G : Fin 6 → K := ![κ, -κ, κ, 0, 0, 0]
  let L : Fin 4 → (Fin 10 → K) → K := fun i z => ∑ k : Fin 6, α k * upperJetMap G i z k.succ
  have hL_eval : ∀ i j : Fin 4, ∀ z w : Fin 10 → K, L i z * L j w = L j z * L i w := hprop
  -- First show `α 0 = α 1 = α 2 = 0` using the disjointness of raw pair variables across `V₀, V₁, V₂, V₃`
  have hL_pair : ∀ (i : Fin 4) (r : Fin 10),
      L i (Pi.single r 1) = match i, r with
        | 0, 4 => α 0 | 0, 5 => α 1 | 0, 6 => α 2
        | 1, 4 => α 0 | 1, 7 => α 1 | 1, 8 => α 2
        | 2, 5 => α 0 | 2, 7 => α 1 | 2, 9 => α 2
        | 3, 6 => α 0 | 3, 8 => α 1 | 3, 9 => α 2
        | _, _ => L i (Pi.single r 1) := by
    intro i r
    fin_cases i <;> fin_cases r <;>
      simp [L, G, upperJetMap, lowerOutJet, Fin.sum_univ_six, Pi.single_apply]
  have hL0_7 : L 0 (Pi.single 7 1) = 0 := by
    simp [L, G, upperJetMap, lowerOutJet, Fin.sum_univ_six, Pi.single_apply]
  have hL0_8 : L 0 (Pi.single 8 1) = 0 := by
    simp [L, G, upperJetMap, lowerOutJet, Fin.sum_univ_six, Pi.single_apply]
  have hL0_9 : L 0 (Pi.single 9 1) = 0 := by
    simp [L, G, upperJetMap, lowerOutJet, Fin.sum_univ_six, Pi.single_apply]
  have hL3_4 : L 3 (Pi.single 4 1) = 0 := by
    simp [L, G, upperJetMap, lowerOutJet, Fin.sum_univ_six, Pi.single_apply]
  have hL3_5 : L 3 (Pi.single 5 1) = 0 := by
    simp [L, G, upperJetMap, lowerOutJet, Fin.sum_univ_six, Pi.single_apply]
  have hL2_4 : L 2 (Pi.single 4 1) = 0 := by
    simp [L, G, upperJetMap, lowerOutJet, Fin.sum_univ_six, Pi.single_apply]
  have hL1_5 : L 1 (Pi.single 5 1) = 0 := by
    simp [L, G, upperJetMap, lowerOutJet, Fin.sum_univ_six, Pi.single_apply]
  have hL1_6 : L 1 (Pi.single 6 1) = 0 := by
    simp [L, G, upperJetMap, lowerOutJet, Fin.sum_univ_six, Pi.single_apply]
  have hα0 : α 0 = 0 := by
    have h1 := hL_eval 0 3 (Pi.single 4 1) (Pi.single 9 1)
    have h2 := hL_eval 0 3 (Pi.single 4 1) (Pi.single 8 1)
    have h3 := hL_eval 0 2 (Pi.single 4 1) (Pi.single 7 1)
    rw [hL_pair 0 4, hL_pair 3 9, hL3_4, hL0_9, zero_mul] at h1
    rw [hL_pair 0 4, hL_pair 3 8, hL3_4, hL0_8, zero_mul] at h2
    rw [hL_pair 0 4, hL_pair 2 7, hL2_4, hL0_7, zero_mul] at h3
    by_contra hne
    have hα2 : α 2 = 0 := (mul_eq_zero.mp h1).resolve_left hne
    have hα1 : α 1 = 0 := (mul_eq_zero.mp h2).resolve_left hne
    exact hne (by linear_combination hsumL - hα1 - hα2)
  have hα1 : α 1 = 0 := by
    have h1 := hL_eval 0 3 (Pi.single 5 1) (Pi.single 9 1)
    rw [hL_pair 0 5, hL_pair 3 9, hL3_5, hL0_9, zero_mul] at h1
    by_contra hne
    have hα2 : α 2 = 0 := (mul_eq_zero.mp h1).resolve_left hne
    exact hne (by linear_combination hsumL - hα0 - hα2)
  have hα2 : α 2 = 0 := by linear_combination hsumL - hα0 - hα1
  -- Direct values on `e₀, e₁, e₂, e₃`:
  have h00 : L 0 (Pi.single 0 1) = 0 := by
    simp [L, G, upperJetMap, lowerOutJet, Fin.sum_univ_six, hα0, hα1, hα2]
    linear_combination κ * hsumR
  have h01 : L 0 (Pi.single 1 1) = κ * α 5 := by
    simp [L, G, upperJetMap, lowerOutJet, Fin.sum_univ_six, hα0, hα1, hα2]
    linear_combination -κ * hsumR
  have h03 : L 0 (Pi.single 3 1) = -κ * α 3 := by
    simp [L, G, upperJetMap, lowerOutJet, Fin.sum_univ_six, hα0, hα1, hα2]
    linear_combination κ * hsumR
  have h30 : L 3 (Pi.single 0 1) = -κ * α 5 := by
    simp [L, G, upperJetMap, lowerOutJet, Fin.sum_univ_six, hα0, hα1, hα2]
    linear_combination κ * hsumR
  have h32 : L 3 (Pi.single 2 1) = κ * α 3 := by
    simp [L, G, upperJetMap, lowerOutJet, Fin.sum_univ_six, hα0, hα1, hα2]
    linear_combination -κ * hsumR
  have h33 : L 3 (Pi.single 3 1) = 0 := by
    simp [L, G, upperJetMap, lowerOutJet, Fin.sum_univ_six, hα0, hα1, hα2]
    linear_combination κ * hsumR
  have hα5 : α 5 = 0 := by
    have h := hL_eval 0 3 (Pi.single 0 1) (Pi.single 1 1)
    rw [h00, zero_mul, h30, h01] at h
    have h' : -(κ ^ 2) * (α 5 * α 5) = 0 := by linear_combination -h
    exact mul_self_eq_zero.mp ((mul_eq_zero.mp h').resolve_left (neg_ne_zero.mpr (pow_ne_zero 2 hκ)))
  have hα3 : α 3 = 0 := by
    have h := hL_eval 0 3 (Pi.single 2 1) (Pi.single 3 1)
    rw [h33, mul_zero, h32, h03] at h
    have h' : -(κ ^ 2) * (α 3 * α 3) = 0 := by linear_combination -h
    exact mul_self_eq_zero.mp ((mul_eq_zero.mp h').resolve_left (neg_ne_zero.mpr (pow_ne_zero 2 hκ)))
  have hα4 : α 4 = 0 := by linear_combination hsumR - hα3 - hα5
  ext k; fin_cases k <;> assumption

end

end IntegrableSystems.CubeType.O2ResidualD1Reduction
