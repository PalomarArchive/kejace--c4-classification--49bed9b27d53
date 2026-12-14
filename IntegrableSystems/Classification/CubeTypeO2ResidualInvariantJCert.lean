module

public import IntegrableSystems.Classification.CubeTypeO2ResidualInvariant

/-!
# Exact certificate verification for the exceptional `J` Hessian (§37.3)

Reconstructs the four `7 × 10` Jacobians of `hessianW (-1) 1 1 0` and the `30 × 28` block
difference matrix `blockDiffMatrix (hessianW (-1) 1 1 0)` at the source point
`z* = (2, 5, 11, 19, 3, 7, 13, 17, 23, 31)`, and verifies over `ℤ` (without `native_decide`):

* Four `7 × 7` Jacobian minor inverses scaled by `60` (`jacJ7_mul_inv7`), yielding nonzero
  `jacobianDet` and hence dominance of all four maps `W₁, …, W₄` over any characteristic-zero
  field `L` (`hessianJ_jacobianDet_ne_zero`).
* The `25 × 25` submatrix left inverse scaled by `600` (`inv25_mul_M25`) on columns `0..24` of
  `blockDiffMatrix (hessianW (-1) 1 1 0)`, yielding injectivity of the `30 × 25` submatrix over
  `RatFn (Fin 10) L` (`hessianJ_M25_mulVec_injective`).

Certificate source: `scripts/cas/o2-rds-astra/results/zero-gradient-covectors/j-exception.json`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ResidualInvariantJ

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.O2ConjSInfra
open IntegrableSystems.CubeType.O2ResidualJacobian
open IntegrableSystems.CubeType.O2ResidualInvariant

/-! ## Source point and exact integer Jacobians -/

/-- The fixed source point `z* = (2, 5, 11, 19, 3, 7, 13, 17, 23, 31)`. -/
def zStarInt : Fin 10 → ℤ := ![2, 5, 11, 19, 3, 7, 13, 17, 23, 31]

/-- Gradient of `hessianN (-1) 1 1 0 (X u) (X v) (X w) (X E) (X F) (X H)` at a point `z`. -/
def gradNJ {R : Type*} [CommRing R] (z : Fin 10 → R)
    (u v w E F H k : Fin 10) : R :=
  (if k = u then z F - z E else 0) +
  (if k = v then z E - z H else 0) +
  (if k = w then z H - z F else 0) +
  (if k = E then z v - z u else 0) +
  (if k = F then z u - z w else 0) +
  (if k = H then z w - z v else 0)

private theorem eval_pderiv_X_mul_sub {L : Type*} [CommRing L] (z : Fin 10 → L)
    (u F E k : Fin 10) :
    MvPolynomial.eval z (pderiv k (X u * (X F - X E))) =
      (if k = u then z F - z E else 0) + (if k = F then z u else 0) -
        (if k = E then z u else 0) := by
  have hpX : ∀ a : Fin 10,
      MvPolynomial.eval z (pderiv k (X a : MvPolynomial (Fin 10) L)) =
        if k = a then 1 else 0 := fun a ↦ by
    by_cases h : a = k
    · subst h; simp
    · rw [pderiv_X_of_ne h]; simp [Ne.symm h]
  have h1 : ∀ (p : Prop) [Decidable p] (a : L),
      (if p then (1 : L) else 0) * a = if p then a else 0 := fun p _ a ↦ by
    split_ifs <;> ring
  have h2 : ∀ (p : Prop) [Decidable p] (a : L),
      a * (if p then (1 : L) else 0) = if p then a else 0 := fun p _ a ↦ by
    split_ifs <;> ring
  simp only [pderiv_mul, map_sub, map_add, map_mul, eval_X, hpX]
  rw [h1, mul_sub, h2, h2]
  ring

/-- Exact partial derivative evaluation of `hessianN (-1) 1 1 0` on variables. -/
theorem eval_pderiv_hessianNJ {L : Type*} [CommRing L] (z : Fin 10 → L)
    (u v w E F H k : Fin 10) :
    MvPolynomial.eval z
        (pderiv k (hessianN (-1 : L) 1 1 0 (X u) (X v) (X w) (X E) (X F) (X H))) =
      gradNJ z u v w E F H k := by
  have hN : hessianN (-1 : L) 1 1 0 (X u) (X v) (X w) (X E) (X F) (X H) =
      X u * (X F - X E) + X v * (X E - X H) + X w * (X H - X F) := by
    unfold hessianN
    simp only [map_neg, map_one, map_zero]
    ring
  have hite : ∀ (p : Prop) [Decidable p] (a b : L),
      (if p then a else 0) - (if p then b else 0) = if p then a - b else 0 := fun p _ a b ↦ by
    split_ifs <;> ring
  rw [hN, map_add, map_add, map_add, map_add,
    eval_pderiv_X_mul_sub, eval_pderiv_X_mul_sub, eval_pderiv_X_mul_sub]
  unfold gradNJ
  rw [← hite (k = E), ← hite (k = F), ← hite (k = H)]
  ring

/-- Exact `7 × 10` Jacobian matrix of `hessianW (-1) 1 1 0 l` at `zStarInt` over `ℤ`. -/
def jacJInt (l : Fin 4) (i : Fin 7) (k : Fin 10) : ℤ :=
  match l, i with
  | 0, 0 => if k = 0 then 1 else 0
  | 0, 1 => if k = 4 then 1 else 0
  | 0, 2 => if k = 5 then 1 else 0
  | 0, 3 => if k = 6 then 1 else 0
  | 0, 4 => gradNJ zStarInt 0 1 2 4 5 7 k
  | 0, 5 => gradNJ zStarInt 0 1 3 4 6 8 k
  | 0, 6 => gradNJ zStarInt 0 2 3 5 6 9 k
  | 1, 0 => if k = 1 then 1 else 0
  | 1, 1 => if k = 4 then 1 else 0
  | 1, 2 => if k = 7 then 1 else 0
  | 1, 3 => if k = 8 then 1 else 0
  | 1, 4 => gradNJ zStarInt 0 1 2 4 5 7 k
  | 1, 5 => gradNJ zStarInt 0 1 3 4 6 8 k
  | 1, 6 => gradNJ zStarInt 1 2 3 7 8 9 k
  | 2, 0 => if k = 2 then 1 else 0
  | 2, 1 => if k = 5 then 1 else 0
  | 2, 2 => if k = 7 then 1 else 0
  | 2, 3 => if k = 9 then 1 else 0
  | 2, 4 => gradNJ zStarInt 0 1 2 4 5 7 k
  | 2, 5 => gradNJ zStarInt 0 2 3 5 6 9 k
  | 2, 6 => gradNJ zStarInt 1 2 3 7 8 9 k
  | 3, 0 => if k = 3 then 1 else 0
  | 3, 1 => if k = 6 then 1 else 0
  | 3, 2 => if k = 8 then 1 else 0
  | 3, 3 => if k = 9 then 1 else 0
  | 3, 4 => gradNJ zStarInt 0 1 3 4 6 8 k
  | 3, 5 => gradNJ zStarInt 0 2 3 5 6 9 k
  | 3, 6 => gradNJ zStarInt 1 2 3 7 8 9 k

private theorem eval_pderiv_X_zStar {L : Type*} [CommRing L] (k a : Fin 10) :
    MvPolynomial.eval (fun j ↦ (zStarInt j : L)) (pderiv k (X a : MvPolynomial (Fin 10) L)) =
      ((if k = a then (1 : ℤ) else 0 : ℤ) : L) := by
  by_cases h : a = k
  · subst h; simp
  · rw [pderiv_X_of_ne h]; simp [Ne.symm h]

private theorem eval_pderiv_hessianNJ_zStar {L : Type*} [CommRing L]
    (u v w E F H k : Fin 10) :
    MvPolynomial.eval (fun j ↦ (zStarInt j : L))
        (pderiv k (hessianN (-1 : L) 1 1 0 (X u) (X v) (X w) (X E) (X F) (X H))) =
      ((gradNJ (R := ℤ) zStarInt u v w E F H k : ℤ) : L) := by
  rw [eval_pderiv_hessianNJ]
  unfold gradNJ
  simp only [Int.cast_add, Int.cast_sub, apply_ite (Int.cast : ℤ → L), Int.cast_zero]

/-- Evaluating the Jacobian of `hessianW (-1 : L) 1 1 0` at `zStarInt` agrees with `jacJInt`. -/
theorem eval_pderiv_hessianWJ {L : Type*} [CommRing L] (l : Fin 4) (i : Fin 7) (k : Fin 10) :
    MvPolynomial.eval (fun j ↦ (zStarInt j : L))
        (pderiv k (hessianW (-1 : L) 1 1 0 l i)) =
      (jacJInt l i k : L) := by
  match l, i with
  | 0, 0 => exact eval_pderiv_X_zStar k 0
  | 0, 1 => exact eval_pderiv_X_zStar k 4
  | 0, 2 => exact eval_pderiv_X_zStar k 5
  | 0, 3 => exact eval_pderiv_X_zStar k 6
  | 0, 4 => exact eval_pderiv_hessianNJ_zStar 0 1 2 4 5 7 k
  | 0, 5 => exact eval_pderiv_hessianNJ_zStar 0 1 3 4 6 8 k
  | 0, 6 => exact eval_pderiv_hessianNJ_zStar 0 2 3 5 6 9 k
  | 1, 0 => exact eval_pderiv_X_zStar k 1
  | 1, 1 => exact eval_pderiv_X_zStar k 4
  | 1, 2 => exact eval_pderiv_X_zStar k 7
  | 1, 3 => exact eval_pderiv_X_zStar k 8
  | 1, 4 => exact eval_pderiv_hessianNJ_zStar 0 1 2 4 5 7 k
  | 1, 5 => exact eval_pderiv_hessianNJ_zStar 0 1 3 4 6 8 k
  | 1, 6 => exact eval_pderiv_hessianNJ_zStar 1 2 3 7 8 9 k
  | 2, 0 => exact eval_pderiv_X_zStar k 2
  | 2, 1 => exact eval_pderiv_X_zStar k 5
  | 2, 2 => exact eval_pderiv_X_zStar k 7
  | 2, 3 => exact eval_pderiv_X_zStar k 9
  | 2, 4 => exact eval_pderiv_hessianNJ_zStar 0 1 2 4 5 7 k
  | 2, 5 => exact eval_pderiv_hessianNJ_zStar 0 2 3 5 6 9 k
  | 2, 6 => exact eval_pderiv_hessianNJ_zStar 1 2 3 7 8 9 k
  | 3, 0 => exact eval_pderiv_X_zStar k 3
  | 3, 1 => exact eval_pderiv_X_zStar k 6
  | 3, 2 => exact eval_pderiv_X_zStar k 8
  | 3, 3 => exact eval_pderiv_X_zStar k 9
  | 3, 4 => exact eval_pderiv_hessianNJ_zStar 0 1 3 4 6 8 k
  | 3, 5 => exact eval_pderiv_hessianNJ_zStar 0 2 3 5 6 9 k
  | 3, 6 => exact eval_pderiv_hessianNJ_zStar 1 2 3 7 8 9 k

/-! ## Four `7 × 7` Jacobian minor certificates (dominance of `W₁, …, W₄`) -/

/-- The four `7`-column injections from `j-exception.json`. -/
def eJ : Fin 4 → Fin 7 → Fin 10 :=
  ![![0, 1, 2, 3, 4, 5, 6],
    ![0, 1, 2, 3, 4, 7, 8],
    ![0, 1, 2, 3, 5, 7, 9],
    ![0, 1, 2, 3, 6, 8, 9]]

theorem eJ_injective (l : Fin 4) : Function.Injective (eJ l) := by
  fin_cases l <;> decide

/-- The four `7 × 7` inverses from `j-exception.json`, scaled by `60`. -/
def inv7Int : Fin 4 → Fin 7 → Fin 7 → ℤ :=
  ![![![60,    0,    0,    0,   0,   0,   0],
      ![60,  -45,  315, -340,  60, -45,  25],
      ![60,  -81,  495, -476,  90, -63,  35],
      ![60, -108,  630, -578, 120, -84,  50],
      ![ 0,   60,    0,    0,   0,   0,   0],
      ![ 0,    0,   60,    0,   0,   0,   0],
      ![ 0,    0,    0,   60,   0,   0,   0]],
    ![![60,   45,  360, -630, -35,  20, -25],
      ![60,    0,    0,    0,   0,   0,   0],
      ![60,  -36, -180,  252,  20,  -8,  10],
      ![60,  -63, -360,  546,  35, -14,  25],
      ![ 0,   60,    0,    0,   0,   0,   0],
      ![ 0,    0,   60,    0,   0,   0,   0],
      ![ 0,    0,    0,   60,   0,   0,   0]],
    ![![60, -495,  540,  280, -27,  28, -63],
      ![60, -180,  180,   80, -12,   8, -18],
      ![60,    0,    0,    0,   0,   0,   0],
      ![60,  135, -180, -120,   9,  -6,  21],
      ![ 0,   60,    0,    0,   0,   0,   0],
      ![ 0,    0,   60,    0,   0,   0,   0],
      ![ 0,    0,    0,   60,   0,   0,   0]],
    ![![60,  578,-1176,  400, -36,  70,-120],
      ![60,  238, -546,  200, -21,  35, -60],
      ![60,  102, -294,  120,  -9,  15, -30],
      ![60,    0,    0,    0,   0,   0,   0],
      ![ 0,   60,    0,    0,   0,   0,   0],
      ![ 0,    0,   60,    0,   0,   0,   0],
      ![ 0,    0,    0,   60,   0,   0,   0]]]

theorem jacJ7_mul_inv7 :
    ∀ (l : Fin 4) (i j : Fin 7),
      (∑ k : Fin 7, jacJInt l i (eJ l k) * inv7Int l k j) = if i = j then 60 else 0 := by
  decide

/-- All four `7 × 7` Jacobian minors of `hessianW (-1) 1 1 0` are nonzero over any
characteristic-zero field `L`. -/
theorem hessianJ_jacobianDet_ne_zero {L : Type*} [Field L] [CharZero L] (l : Fin 4) :
    jacobianDet (hessianW (-1 : L) 1 1 0 l) (eJ l) ≠ 0 := by
  intro h0
  set zL : Fin 10 → L := fun j ↦ (zStarInt j : L)
  have hev : MvPolynomial.eval zL (jacobianDet (hessianW (-1 : L) 1 1 0 l) (eJ l)) = 0 := by
    rw [h0, map_zero]
  let Jmat : Matrix (Fin 7) (Fin 7) L :=
    Matrix.of fun i j ↦ (jacJInt l i (eJ l j) : L)
  let Imat : Matrix (Fin 7) (Fin 7) L :=
    Matrix.of fun i j ↦ (inv7Int l i j : L)
  have hJeq : (MvPolynomial.eval zL).mapMatrix
      (Matrix.of fun i j : Fin 7 ↦ pderiv (eJ l j) (hessianW (-1 : L) 1 1 0 l i)) = Jmat := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Jmat]
    exact eval_pderiv_hessianWJ l i (eJ l j)
  have hmul : Jmat * Imat = (60 : L) • (1 : Matrix (Fin 7) (Fin 7) L) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Jmat, Imat, Matrix.of_apply]
    have hZ := congrArg (Int.cast : ℤ → L) (jacJ7_mul_inv7 l i j)
    simpa [Int.cast_sum, Int.cast_mul] using hZ
  have hdet0 : Jmat.det = 0 := by
    rw [← hJeq, ← RingHom.map_det]
    exact hev
  have hdet60 := congrArg Matrix.det hmul
  rw [Matrix.det_mul, hdet0, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one,
    Fintype.card_fin] at hdet60
  exact (pow_ne_zero 7 (show (60 : L) ≠ 0 by norm_num)) hdet60.symm

/-! ## `25 × 25` joint submatrix certificate (injectivity of columns `0..24`) -/

/-- Exact `30 × 28` block difference matrix of `hessianW (-1) 1 1 0` at `zStarInt` over `ℤ`. -/
def jointJInt (r : Fin 3 × Fin 10) (c : Fin 4 × Fin 7) : ℤ :=
  if c.1 = r.1.succ then jacJInt r.1.succ c.2 r.2
  else if c.1 = 0 then -jacJInt 0 c.2 r.2
  else 0

theorem eval_blockDiffMatrix_hessianWJ {L : Type*} [Field L]
    (r : Fin 3 × Fin 10) (c : Fin 4 × Fin 7) :
    MvPolynomial.eval (fun j ↦ (zStarInt j : L))
        (blockDiffMatrix (hessianW (-1 : L) 1 1 0) r c) =
      (jointJInt r c : L) := by
  unfold blockDiffMatrix jointJInt
  simp only [Matrix.of_apply]
  split_ifs
  · exact eval_pderiv_hessianWJ r.1.succ c.2 r.2
  · rw [map_neg, eval_pderiv_hessianWJ 0 c.2 r.2, Int.cast_neg]
  · simp

/-- The 25 selected rows of `blockDiffMatrix` (indices `0..15, 17, 19..23, 26, 28, 29`). -/
def rows25 : Fin 25 → Fin 3 × Fin 10 :=
  ![(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9),
    (1,0), (1,1), (1,2), (1,3), (1,4), (1,5), (1,7), (1,9),
    (2,0), (2,1), (2,2), (2,3), (2,6), (2,8), (2,9)]

theorem rows25_injective : Function.Injective rows25 := by decide

/-- The 25 selected columns of `blockDiffMatrix` (all columns except `(3, 4), (3, 5), (3, 6)`). -/
def cols25 : Fin 25 → Fin 4 × Fin 7 :=
  ![(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (0,6),
    (1,0), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6),
    (2,0), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6),
    (3,0), (3,1), (3,2), (3,3)]

/-- The `25 × 25` inverse from `j-exception.json`, scaled by `600`. -/
def inv25Int : Fin 25 → Fin 25 → ℤ :=
  ![![ -600,    0,  240,  600,    0,    0,    0,    0,    0, -180,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0],
    ![  810,    0, -324, -810,    0,    0,    0,    0,    0,  243, -810, -360,    0,  270, -600,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0],
    ![    0,    0, -540,    0,    0, -600,    0,    0,    0, -945,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0],
    ![    0,    0,    0,-1020,    0,    0, -600,    0,    0, 1020,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0],
    ![-1200,    0,  480, 1200,    0,    0,    0,    0,    0, -360,    0,    0,    0,    0,    0,    0,    0,    0, 1200,  600,  300,    0,    0,    0,    0],
    ![  840,    0, -336, -840,    0,    0,    0,    0,    0,  252,    0,    0,    0,    0,    0,    0,    0,    0, -840, -390, -210,    0,    0,    0,    0],
    ![ -500,    0,  200,  500,    0,    0,    0,    0,    0, -150,    0,    0,    0,    0,    0,    0,    0,    0,  500,  250,  150,    0,    0,    0,    0],
    ![    0,  600,  840, 1200,    0,    0,    0,    0,    0, -180,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0],
    ![  810,    0, -504, -990,  600,    0,    0,    0,    0,  108, -810, -360,    0,  270, -600,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0],
    ![    0,    0, -360,    0,    0,    0,    0,  600,    0,-1080,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0],
    ![    0,    0,    0, -840,    0,    0,    0,    0,  600, 1890,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0],
    ![ -700,    0,  340,  700,    0,    0,    0,    0,    0, -105,    0,    0,    0,    0,    0,    0,    0,    0,  700,  350,  150,    0,    0,    0,    0],
    ![  340,    0, -136, -280,    0,    0,    0,    0,    0,   42,    0,    0,    0,    0,    0,    0,    0,    0, -340, -140,  -60,    0,    0,    0,    0],
    ![ -500,    0,  200,  500,    0,    0,    0,    0,    0,  -75,    0,    0,    0,    0,    0,    0,    0,    0,  500,  250,  150,    0,    0,    0,    0],
    ![ -600,    0,  240,  600,    0,    0,    0,    0,    0, -180,  600,  600,  600,  600,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0],
    ![ 4950,    0,-2520,-4950,    0, -600,    0,    0,    0,  540,-4950,-1800,    0, 1350,    0,  600,    0,    0,    0,    0,    0,    0,    0,    0,    0],
    ![-5400,    0, 2160, 5400,    0,    0,    0,    0,    0,-1620, 5400, 1800,    0,-1800,    0,    0,  600,    0,    0,    0,    0,    0,    0,    0,    0],
    ![-2800,    0, 1120, 2800,    0,    0,    0,    0,    0, -840, 2800,  800,    0,-1200,    0,    0,    0,  600,    0,    0,    0,    0,    0,    0,    0],
    ![  -90,    0,   36,   90,    0,    0,    0,    0,    0,  -27, -270, -120,    0,   90,    0,    0,    0,    0,  360,  210,   90,    0,    0,    0,    0],
    ![   60,    0,  -24,  -60,    0,    0,    0,    0,    0,   18,  280,   80,    0,  -60,    0,    0,    0,    0, -340, -140,  -60,    0,    0,    0,    0],
    ![ -210,    0,   84,  210,    0,    0,    0,    0,    0,  -63, -630, -180,    0,  210,    0,    0,    0,    0,  840,  390,  210,    0,    0,    0,    0],
    ![ -600,    0,  240,  600,    0,    0,    0,    0,    0, -180,    0,    0,    0,    0,    0,    0,    0,    0,  600,  600,  600,  600,    0,    0,    0],
    ![-5780,    0, 2312, 4760,    0,    0, -600,    0,    0, -714,    0,    0,    0,    0,    0,    0,    0,    0, 5780, 2380, 1020,    0,  600,    0,    0],
    ![11760,    0,-4704,-11760,   0,    0,    0,    0,    0, 3528,    0,    0,    0,    0,    0,    0,    0,    0,-11760,-5460,-2940,   0,    0,  600,    0],
    ![-4000,    0, 1600, 4000,    0,    0,    0,    0,    0,-1200,    0,    0,    0,    0,    0,    0,    0,    0, 4000, 2000, 1200,    0,    0,    0,  600]]

theorem inv25_mul_M25 :
    ∀ i j : Fin 25,
      (∑ k : Fin 25, inv25Int i k * jointJInt (rows25 k) (cols25 j)) = if i = j then 600 else 0 := by
  decide

/-- The `30 × 25` submatrix of `blockDiffMatrix (hessianW (-1) 1 1 0)` on columns `0..24`. -/
noncomputable def blockDiffMatrixJ25 {L : Type*} [Field L] :
    Matrix (Fin 3 × Fin 10) (Fin 25) (MvPolynomial (Fin 10) L) :=
  Matrix.of fun r c ↦ blockDiffMatrix (hessianW (-1 : L) 1 1 0) r (cols25 c)

/-- The `30 × 25` submatrix `blockDiffMatrixJ25` is injective on covectors over `RatFn (Fin 10) L`. -/
theorem hessianJ_M25_mulVec_injective {L : Type*} [Field L] [CharZero L] :
    Function.Injective
      ((blockDiffMatrixJ25 (L := L)).map
        (algebraMap (MvPolynomial (Fin 10) L) (RatFn (Fin 10) L))).mulVec := by
  let Lmat : Matrix (Fin 25) (Fin 3 × Fin 10) L :=
    Matrix.of fun i r ↦ ∑ k : Fin 25, if rows25 k = r then (inv25Int i k : L) else 0
  refine mulVec_injective_of_leftInverse_eval (blockDiffMatrixJ25 (L := L))
    (fun j ↦ (zStarInt j : L)) Lmat (show (600 : L) ≠ 0 by norm_num) ?_
  ext i j
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Lmat, blockDiffMatrixJ25, Matrix.of_apply]
  have hsum : (∑ x : Fin 3 × Fin 10,
      (∑ k : Fin 25, if rows25 k = x then (inv25Int i k : L) else 0) *
        MvPolynomial.eval (fun j ↦ (zStarInt j : L))
          (blockDiffMatrix (hessianW (-1 : L) 1 1 0) x (cols25 j))) =
      ∑ k : Fin 25, (inv25Int i k : L) * (jointJInt (rows25 k) (cols25 j) : L) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq Finset.univ (rows25 k), ite_eq_left (Finset.mem_univ _),
      eval_blockDiffMatrix_hessianWJ]
  rw [hsum]
  have hZ := congrArg (Int.cast : ℤ → L) (inv25_mul_M25 i j)
  simpa [Int.cast_sum, Int.cast_mul] using hZ

end IntegrableSystems.CubeType.O2ResidualInvariantJ
