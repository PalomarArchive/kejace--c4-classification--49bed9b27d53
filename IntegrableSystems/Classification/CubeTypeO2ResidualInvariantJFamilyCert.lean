module

public import IntegrableSystems.Classification.CubeTypeO2ResidualInvariant

/-!
# Exact `ℤ[t]` left-inverse certificate for the parameter-uniform `J` family (`K = (-1, 1; 1, t)`)

Reconstructs the `30 × 28` block difference matrix `blockDiffMatrix (hessianW (-1 : L) 1 1 t)` at
the source point `z* = (2, 5, 11, 19, 3, 7, 13, 17, 23, 31)` as `jointM0 + t • jointM1` over `ℤ[t]`,
and certifies over `ℤ` (via kernel `decide`, with no `native_decide`) the exact polynomial matrix
identity

`liftT(t) * (jointM0 + t • jointM1) = (certDenom * (t + t²)) • I₂₈`

where `certDenom = 92340` is the common denominator of the sparse `ℚ[t]` certificate in
`scripts/cas/o2-rds-astra/results/zero-gradient-covectors/j-family.json` (477 nonzero entries,
degree ≤ 5).

Specializing to any `[CommRing L]` and `t : L` yields `liftTMat_mul_blockDiffMatrix_eval`, the exact
left-inverse certificate required by `CubeTypeO2ResidualInvariantJacobianRank` and
`CubeTypeO2ResidualInvariantJFamily`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ResidualInvariantJFamily

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.O2ResidualInvariant

/-! ## 1. Source point and exact `ℤ[t]` Jacobian reconstruction for `hessianW (-1) 1 1 t` -/

/-- The fixed source point `z* = (2, 5, 11, 19, 3, 7, 13, 17, 23, 31)`. -/
def zStarInt : Fin 10 → ℤ := ![2, 5, 11, 19, 3, 7, 13, 17, 23, 31]

/-- Common denominator `D = 92340` clearing all rational coefficients in `j-family.json`. -/
def certDenom : ℤ := 92340

/-- `t⁰` part of the gradient of `hessianN (-1) 1 1 t (X u) (X v) (X w) (X E) (X F) (X H)`. -/
def gradNFamily0 {R : Type*} [CommRing R] (z : Fin 10 → R)
    (u v w E F H k : Fin 10) : R :=
  (if k = u then z F - z E else 0) +
  (if k = v then z E - z H else 0) +
  (if k = w then z H - z F else 0) +
  (if k = E then z v - z u else 0) +
  (if k = F then z u - z w else 0) +
  (if k = H then z w - z v else 0)

/-- `t¹` part of the gradient of `hessianN (-1) 1 1 t (X u) (X v) (X w) (X E) (X F) (X H)`. -/
def gradNFamily1 {R : Type*} [CommRing R] (z : Fin 10 → R)
    (v w F H k : Fin 10) : R :=
  (if k = v then z F - z H else 0) +
  (if k = w then z H - z F else 0) +
  (if k = F then z v - z w else 0) +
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

/-- Exact partial derivative evaluation of `hessianN (-1) 1 1 t` on variables. -/
theorem eval_pderiv_hessianNFamily {L : Type*} [CommRing L] (t : L) (z : Fin 10 → L)
    (u v w E F H k : Fin 10) :
    MvPolynomial.eval z
        (pderiv k (hessianN (-1 : L) 1 1 t (X u) (X v) (X w) (X E) (X F) (X H))) =
      gradNFamily0 z u v w E F H k + gradNFamily1 z v w F H k * t := by
  have hN : hessianN (-1 : L) 1 1 t (X u) (X v) (X w) (X E) (X F) (X H) =
      X u * (X F - X E) + X v * (X E - X H) + X w * (X H - X F) +
        C t * (X v * (X F - X H) + X w * (X H - X F)) := by
    unfold hessianN
    simp only [map_neg, map_one]
    ring
  have hite : ∀ (p : Prop) [Decidable p] (a b : L),
      (if p then a else 0) - (if p then b else 0) = if p then a - b else 0 := fun p _ a b ↦ by
    split_ifs <;> ring
  rw [hN, map_add, map_add, map_add, pderiv_C_mul, map_add]
  simp only [map_add, map_mul, eval_C, eval_pderiv_X_mul_sub]
  unfold gradNFamily0 gradNFamily1
  rw [← hite (k = E), ← hite (k = F) (z u) (z w), ← hite (k = H) (z w) (z v),
    ← hite (k = F) (z v) (z w)]
  ring

/-- `t⁰` part of the `7 × 10` Jacobian of `hessianW (-1) 1 1 t l` at `zStarInt` over `ℤ`. -/
def jacFamily0 (l : Fin 4) (i : Fin 7) (k : Fin 10) : ℤ :=
  match l, i with
  | 0, 0 => if k = 0 then 1 else 0
  | 0, 1 => if k = 4 then 1 else 0
  | 0, 2 => if k = 5 then 1 else 0
  | 0, 3 => if k = 6 then 1 else 0
  | 0, 4 => gradNFamily0 zStarInt 0 1 2 4 5 7 k
  | 0, 5 => gradNFamily0 zStarInt 0 1 3 4 6 8 k
  | 0, 6 => gradNFamily0 zStarInt 0 2 3 5 6 9 k
  | 1, 0 => if k = 1 then 1 else 0
  | 1, 1 => if k = 4 then 1 else 0
  | 1, 2 => if k = 7 then 1 else 0
  | 1, 3 => if k = 8 then 1 else 0
  | 1, 4 => gradNFamily0 zStarInt 0 1 2 4 5 7 k
  | 1, 5 => gradNFamily0 zStarInt 0 1 3 4 6 8 k
  | 1, 6 => gradNFamily0 zStarInt 1 2 3 7 8 9 k
  | 2, 0 => if k = 2 then 1 else 0
  | 2, 1 => if k = 5 then 1 else 0
  | 2, 2 => if k = 7 then 1 else 0
  | 2, 3 => if k = 9 then 1 else 0
  | 2, 4 => gradNFamily0 zStarInt 0 1 2 4 5 7 k
  | 2, 5 => gradNFamily0 zStarInt 0 2 3 5 6 9 k
  | 2, 6 => gradNFamily0 zStarInt 1 2 3 7 8 9 k
  | 3, 0 => if k = 3 then 1 else 0
  | 3, 1 => if k = 6 then 1 else 0
  | 3, 2 => if k = 8 then 1 else 0
  | 3, 3 => if k = 9 then 1 else 0
  | 3, 4 => gradNFamily0 zStarInt 0 1 3 4 6 8 k
  | 3, 5 => gradNFamily0 zStarInt 0 2 3 5 6 9 k
  | 3, 6 => gradNFamily0 zStarInt 1 2 3 7 8 9 k

/-- `t¹` part of the `7 × 10` Jacobian of `hessianW (-1) 1 1 t l` at `zStarInt` over `ℤ`. -/
def jacFamily1 (l : Fin 4) (i : Fin 7) (k : Fin 10) : ℤ :=
  match l, i with
  | 0, 4 => gradNFamily1 zStarInt 1 2 5 7 k
  | 0, 5 => gradNFamily1 zStarInt 1 3 6 8 k
  | 0, 6 => gradNFamily1 zStarInt 2 3 6 9 k
  | 1, 4 => gradNFamily1 zStarInt 1 2 5 7 k
  | 1, 5 => gradNFamily1 zStarInt 1 3 6 8 k
  | 1, 6 => gradNFamily1 zStarInt 2 3 8 9 k
  | 2, 4 => gradNFamily1 zStarInt 1 2 5 7 k
  | 2, 5 => gradNFamily1 zStarInt 2 3 6 9 k
  | 2, 6 => gradNFamily1 zStarInt 2 3 8 9 k
  | 3, 4 => gradNFamily1 zStarInt 1 3 6 8 k
  | 3, 5 => gradNFamily1 zStarInt 2 3 6 9 k
  | 3, 6 => gradNFamily1 zStarInt 2 3 8 9 k
  | _, _ => 0

private theorem eval_pderiv_X_zStar {L : Type*} [CommRing L] (t : L) (k a : Fin 10) :
    MvPolynomial.eval (fun j ↦ (zStarInt j : L)) (pderiv k (X a : MvPolynomial (Fin 10) L)) =
      ((if k = a then (1 : ℤ) else 0 : ℤ) : L) + ((0 : ℤ) : L) * t := by
  by_cases h : a = k
  · subst h; simp
  · rw [pderiv_X_of_ne h]; simp [Ne.symm h]

private theorem gradNFamily0_cast {L : Type*} [CommRing L] (u v w E F H k : Fin 10) :
    gradNFamily0 (fun j ↦ (zStarInt j : L)) u v w E F H k =
      ((gradNFamily0 zStarInt u v w E F H k : ℤ) : L) := by
  unfold gradNFamily0
  push_cast
  rfl

private theorem gradNFamily1_cast {L : Type*} [CommRing L] (v w F H k : Fin 10) :
    gradNFamily1 (fun j ↦ (zStarInt j : L)) v w F H k =
      ((gradNFamily1 zStarInt v w F H k : ℤ) : L) := by
  unfold gradNFamily1
  push_cast
  rfl

/-- Reconstructs every partial derivative of `hessianW (-1 : L) 1 1 t` at `zStarInt` from
`jacFamily0` and `jacFamily1`. -/
theorem eval_pderiv_hessianWFamily {L : Type*} [CommRing L] (t : L)
    (l : Fin 4) (i : Fin 7) (k : Fin 10) :
    MvPolynomial.eval (fun j ↦ (zStarInt j : L)) (pderiv k (hessianW (-1 : L) 1 1 t l i)) =
      ((jacFamily0 l i k : ℤ) : L) + ((jacFamily1 l i k : ℤ) : L) * t := by
  match l, i with
  | 0, 0 => exact eval_pderiv_X_zStar t k 0
  | 0, 1 => exact eval_pderiv_X_zStar t k 4
  | 0, 2 => exact eval_pderiv_X_zStar t k 5
  | 0, 3 => exact eval_pderiv_X_zStar t k 6
  | 0, 4 =>
    simpa only [hessianW, Matrix.cons_val_zero, Matrix.cons_val, jacFamily0, jacFamily1,
      gradNFamily0_cast, gradNFamily1_cast] using
      eval_pderiv_hessianNFamily t (fun j ↦ (zStarInt j : L)) 0 1 2 4 5 7 k
  | 0, 5 =>
    simpa only [hessianW, Matrix.cons_val_zero, Matrix.cons_val, jacFamily0, jacFamily1,
      gradNFamily0_cast, gradNFamily1_cast] using
      eval_pderiv_hessianNFamily t (fun j ↦ (zStarInt j : L)) 0 1 3 4 6 8 k
  | 0, 6 =>
    simpa only [hessianW, Matrix.cons_val_zero, Matrix.cons_val, jacFamily0, jacFamily1,
      gradNFamily0_cast, gradNFamily1_cast] using
      eval_pderiv_hessianNFamily t (fun j ↦ (zStarInt j : L)) 0 2 3 5 6 9 k
  | 1, 0 => exact eval_pderiv_X_zStar t k 1
  | 1, 1 => exact eval_pderiv_X_zStar t k 4
  | 1, 2 => exact eval_pderiv_X_zStar t k 7
  | 1, 3 => exact eval_pderiv_X_zStar t k 8
  | 1, 4 =>
    simpa only [hessianW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      jacFamily0, jacFamily1, gradNFamily0_cast, gradNFamily1_cast] using
      eval_pderiv_hessianNFamily t (fun j ↦ (zStarInt j : L)) 0 1 2 4 5 7 k
  | 1, 5 =>
    simpa only [hessianW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      jacFamily0, jacFamily1, gradNFamily0_cast, gradNFamily1_cast] using
      eval_pderiv_hessianNFamily t (fun j ↦ (zStarInt j : L)) 0 1 3 4 6 8 k
  | 1, 6 =>
    simpa only [hessianW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      jacFamily0, jacFamily1, gradNFamily0_cast, gradNFamily1_cast] using
      eval_pderiv_hessianNFamily t (fun j ↦ (zStarInt j : L)) 1 2 3 7 8 9 k
  | 2, 0 => exact eval_pderiv_X_zStar t k 2
  | 2, 1 => exact eval_pderiv_X_zStar t k 5
  | 2, 2 => exact eval_pderiv_X_zStar t k 7
  | 2, 3 => exact eval_pderiv_X_zStar t k 9
  | 2, 4 =>
    simpa only [hessianW, Matrix.cons_val_zero, Matrix.cons_val, jacFamily0, jacFamily1,
      gradNFamily0_cast, gradNFamily1_cast] using
      eval_pderiv_hessianNFamily t (fun j ↦ (zStarInt j : L)) 0 1 2 4 5 7 k
  | 2, 5 =>
    simpa only [hessianW, Matrix.cons_val_zero, Matrix.cons_val, jacFamily0, jacFamily1,
      gradNFamily0_cast, gradNFamily1_cast] using
      eval_pderiv_hessianNFamily t (fun j ↦ (zStarInt j : L)) 0 2 3 5 6 9 k
  | 2, 6 =>
    simpa only [hessianW, Matrix.cons_val_zero, Matrix.cons_val, jacFamily0, jacFamily1,
      gradNFamily0_cast, gradNFamily1_cast] using
      eval_pderiv_hessianNFamily t (fun j ↦ (zStarInt j : L)) 1 2 3 7 8 9 k
  | 3, 0 => exact eval_pderiv_X_zStar t k 3
  | 3, 1 => exact eval_pderiv_X_zStar t k 6
  | 3, 2 => exact eval_pderiv_X_zStar t k 8
  | 3, 3 => exact eval_pderiv_X_zStar t k 9
  | 3, 4 =>
    simpa only [hessianW, Matrix.cons_val_zero, Matrix.cons_val, jacFamily0, jacFamily1,
      gradNFamily0_cast, gradNFamily1_cast] using
      eval_pderiv_hessianNFamily t (fun j ↦ (zStarInt j : L)) 0 1 3 4 6 8 k
  | 3, 5 =>
    simpa only [hessianW, Matrix.cons_val_zero, Matrix.cons_val, jacFamily0, jacFamily1,
      gradNFamily0_cast, gradNFamily1_cast] using
      eval_pderiv_hessianNFamily t (fun j ↦ (zStarInt j : L)) 0 2 3 5 6 9 k
  | 3, 6 =>
    simpa only [hessianW, Matrix.cons_val_zero, Matrix.cons_val, jacFamily0, jacFamily1,
      gradNFamily0_cast, gradNFamily1_cast] using
      eval_pderiv_hessianNFamily t (fun j ↦ (zStarInt j : L)) 1 2 3 7 8 9 k

/-- Row bijection `Fin 30 ≃ Fin 3 × Fin 10`. -/
def rowEquiv : Fin 30 ≃ Fin 3 × Fin 10 := (finProdFinEquiv (m := 3) (n := 10)).symm

/-- Column bijection `Fin 28 ≃ Fin 4 × Fin 7`. -/
def colEquiv : Fin 28 ≃ Fin 4 × Fin 7 := (finProdFinEquiv (m := 4) (n := 7)).symm

/-- `t⁰` part of the `30 × 28` block difference matrix at `zStarInt` over `ℤ`. -/
def jointM0 (k : Fin 30) (c : Fin 28) : ℤ :=
  let r := rowEquiv k
  let col := colEquiv c
  if col.1 = r.1.succ then jacFamily0 col.1 col.2 r.2
  else if col.1 = 0 then -jacFamily0 0 col.2 r.2
  else 0

/-- `t¹` part of the `30 × 28` block difference matrix at `zStarInt` over `ℤ`. -/
def jointM1 (k : Fin 30) (c : Fin 28) : ℤ :=
  let r := rowEquiv k
  let col := colEquiv c
  if col.1 = r.1.succ then jacFamily1 col.1 col.2 r.2
  else if col.1 = 0 then -jacFamily1 0 col.2 r.2
  else 0

/-- Reconstructs every entry of `(blockDiffMatrix (hessianW (-1 : L) 1 1 t)).map (eval zStarInt)`
from `jointM0` and `jointM1`. -/
theorem eval_blockDiffMatrix_hessianWFamily {L : Type*} [Field L] (t : L)
    (k : Fin 30) (c : Fin 28) :
    MvPolynomial.eval (fun j ↦ (zStarInt j : L))
        (blockDiffMatrix (hessianW (-1 : L) 1 1 t) (rowEquiv k) (colEquiv c)) =
      ((jointM0 k c : ℤ) : L) + ((jointM1 k c : ℤ) : L) * t := by
  unfold blockDiffMatrix jointM0 jointM1
  simp only [Matrix.of_apply]
  split_ifs with h1 h2
  · rw [← h1]
    exact eval_pderiv_hessianWFamily t (colEquiv c).1 (colEquiv c).2 (rowEquiv k).2
  · rw [map_neg, eval_pderiv_hessianWFamily t 0 (colEquiv c).2 (rowEquiv k).2]
    push_cast
    ring
  · simp

/-! ## 2. Sparse integer-scaled `28 × 30` left inverse `liftT(t) = 92340 · lift(t)ᵀ` -/

def liftT0 (r : Fin 28) (k : Fin 30) : ℤ :=
  match r.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 =>
    match k.val with
    | 0 => -44550
    | 2 => 61560
    | 3 => 127170
    | 5 => 48600
    | 6 => 48600
    | 9 => -19440
    | 10 => 409050
    | 11 => 129600
    | 13 => -182250
    | 14 => 59400
    | 16 => -48600
    | 18 => -48600
    | 20 => -364500
    | 21 => -191160
    | 22 => -109350
    | 24 => -59400
    | 25 => -48600
    | 27 => -63990
    | _ => 0
  | 5 =>
    match k.val with
    | 0 => 57915
    | 2 => -80028
    | 3 => -165321
    | 5 => -63180
    | 6 => -63180
    | 9 => 25272
    | 10 => -347085
    | 11 => -122310
    | 13 => 175365
    | 14 => -108000
    | 16 => 63180
    | 18 => 47790
    | 20 => 289170
    | 21 => 160785
    | 22 => 95985
    | 24 => 108000
    | 25 => 63180
    | 27 => 63180
    | _ => 0
  | 6 =>
    match k.val with
    | 0 => -70110
    | 2 => 64980
    | 3 => 113715
    | 5 => 41040
    | 6 => 25650
    | 10 => 299250
    | 11 => 105450
    | 13 => -123975
    | 14 => 93100
    | 16 => -25650
    | 18 => -25650
    | 20 => -229140
    | 21 => -128535
    | 22 => -72675
    | 24 => -93100
    | 25 => -41040
    | 27 => -41040
    | _ => 0
  | 7 => 0
  | 8 => 0
  | 9 => 0
  | 10 => 0
  | 11 =>
    match k.val with
    | 0 => 25560
    | 2 => -3420
    | 3 => 13455
    | 5 => 7560
    | 6 => 22950
    | 9 => -19440
    | 10 => 109800
    | 11 => 24150
    | 13 => -58275
    | 14 => -33700
    | 16 => -22950
    | 18 => -22950
    | 20 => -135360
    | 21 => -62625
    | 22 => -36675
    | 24 => 33700
    | 25 => -7560
    | 27 => -22950
    | _ => 0
  | 12 =>
    match k.val with
    | 0 => -12195
    | 2 => -15048
    | 3 => -51606
    | 5 => -22140
    | 6 => -37530
    | 9 => 25272
    | 10 => -47835
    | 11 => -16860
    | 13 => 51390
    | 14 => -14900
    | 16 => 37530
    | 18 => 22140
    | 20 => 60030
    | 21 => 32250
    | 22 => 23310
    | 24 => 14900
    | 25 => 22140
    | 27 => 22140
    | _ => 0
  | 13 =>
    match k.val with
    | 0 => -70110
    | 2 => 64980
    | 3 => 113715
    | 5 => 41040
    | 6 => 25650
    | 10 => 299250
    | 11 => 105450
    | 13 => -123975
    | 14 => 93100
    | 16 => -25650
    | 18 => -25650
    | 20 => -229140
    | 21 => -128535
    | 22 => -72675
    | 24 => -93100
    | 25 => -41040
    | 27 => -41040
    | _ => 0
  | 14 => 0
  | 15 => 0
  | 16 => 0
  | 17 => 0
  | 18 =>
    match k.val with
    | 0 => 13365
    | 2 => -18468
    | 3 => -38151
    | 5 => -14580
    | 6 => -14580
    | 9 => 5832
    | 10 => 61965
    | 11 => 7290
    | 13 => -6885
    | 14 => -48600
    | 16 => 14580
    | 18 => -810
    | 20 => -75330
    | 21 => -30375
    | 22 => -13365
    | 24 => 48600
    | 25 => 14580
    | 27 => -810
    | _ => 0
  | 19 =>
    match k.val with
    | 0 => -12195
    | 2 => -15048
    | 3 => -51606
    | 5 => -22140
    | 6 => -37530
    | 9 => 25272
    | 10 => -47835
    | 11 => -16860
    | 13 => 51390
    | 14 => -14900
    | 16 => 37530
    | 18 => 22140
    | 20 => 60030
    | 21 => 32250
    | 22 => 23310
    | 24 => 14900
    | 25 => 22140
    | 27 => 22140
    | _ => 0
  | 20 =>
    match k.val with
    | 0 => -57915
    | 2 => 80028
    | 3 => 165321
    | 5 => 63180
    | 6 => 63180
    | 9 => -25272
    | 10 => 347085
    | 11 => 122310
    | 13 => -175365
    | 14 => 108000
    | 16 => -63180
    | 18 => -47790
    | 20 => -289170
    | 21 => -160785
    | 22 => -95985
    | 24 => -108000
    | 25 => -63180
    | 27 => -63180
    | _ => 0
  | 21 => 0
  | 22 => 0
  | 23 => 0
  | 24 => 0
  | 25 =>
    match k.val with
    | 0 => 13365
    | 2 => -18468
    | 3 => -38151
    | 5 => -14580
    | 6 => -14580
    | 9 => 5832
    | 10 => 61965
    | 11 => 7290
    | 13 => -6885
    | 14 => -48600
    | 16 => 14580
    | 18 => -810
    | 20 => -75330
    | 21 => -30375
    | 22 => -13365
    | 24 => 48600
    | 25 => 14580
    | 27 => -810
    | _ => 0
  | 26 =>
    match k.val with
    | 0 => -25560
    | 2 => 3420
    | 3 => -13455
    | 5 => -7560
    | 6 => -22950
    | 9 => 19440
    | 10 => -109800
    | 11 => -24150
    | 13 => 58275
    | 14 => 33700
    | 16 => 22950
    | 18 => 22950
    | 20 => 135360
    | 21 => 62625
    | 22 => 36675
    | 24 => -33700
    | 25 => 7560
    | 27 => 22950
    | _ => 0
  | 27 =>
    match k.val with
    | 0 => -44550
    | 2 => 61560
    | 3 => 127170
    | 5 => 48600
    | 6 => 48600
    | 9 => -19440
    | 10 => 409050
    | 11 => 129600
    | 13 => -182250
    | 14 => 59400
    | 16 => -48600
    | 18 => -48600
    | 20 => -364500
    | 21 => -191160
    | 22 => -109350
    | 24 => -59400
    | 25 => -48600
    | 27 => -63990
    | _ => 0
  | _ => 0

def liftT1 (r : Fin 28) (k : Fin 30) : ℤ :=
  match r.val with
  | 0 =>
    match k.val with
    | 10 => 277020
    | 11 => 123120
    | 13 => -92340
    | 14 => 205200
    | 20 => -369360
    | 21 => -215460
    | 22 => -92340
    | 24 => -205200
    | _ => 0
  | 1 =>
    match k.val with
    | 0 => -40095
    | 2 => 55404
    | 3 => 114453
    | 5 => 43740
    | 6 => 43740
    | 9 => -17496
    | 10 => 368145
    | 11 => 116640
    | 13 => -164025
    | 14 => 53460
    | 16 => -43740
    | 18 => -43740
    | 20 => -328050
    | 21 => -185895
    | 22 => -98415
    | 24 => -145800
    | 25 => -43740
    | 27 => -43740
    | _ => 0
  | 2 =>
    match k.val with
    | 0 => -66825
    | 2 => 92340
    | 3 => 190755
    | 5 => 72900
    | 6 => 72900
    | 9 => -29160
    | 10 => 1029105
    | 11 => 379080
    | 13 => -411885
    | 14 => 396900
    | 16 => -72900
    | 18 => -72900
    | 20 => -962280
    | 21 => -540675
    | 22 => -302535
    | 24 => -396900
    | 25 => -165240
    | 27 => -165240
    | _ => 0
  | 3 =>
    match k.val with
    | 0 => 196020
    | 2 => -270864
    | 3 => -559548
    | 5 => -213840
    | 6 => -213840
    | 9 => 85536
    | 10 => -1738260
    | 11 => -642060
    | 13 => 694170
    | 14 => -678600
    | 16 => 121500
    | 18 => 121500
    | 20 => 1542240
    | 21 => 872910
    | 22 => 465750
    | 24 => 678600
    | 25 => 213840
    | 27 => 213840
    | _ => 0
  | 4 =>
    match k.val with
    | 0 => -147825
    | 2 => 92340
    | 3 => 212625
    | 5 => 72900
    | 6 => 72900
    | 9 => -97200
    | 10 => 1022625
    | 11 => 340200
    | 13 => -249075
    | 14 => 656100
    | 16 => -72900
    | 18 => -72900
    | 20 => -874800
    | 21 => -440235
    | 22 => -164025
    | 24 => -656100
    | 25 => -72900
    | 27 => -88290
    | _ => 0
  | 5 =>
    match k.val with
    | 0 => 212220
    | 2 => -147744
    | 3 => -333639
    | 5 => -116640
    | 6 => -116640
    | 9 => 135108
    | 10 => -1005615
    | 11 => -331290
    | 13 => 298080
    | 14 => -612900
    | 16 => 116640
    | 18 => 101250
    | 20 => 793395
    | 21 => 408240
    | 22 => 170100
    | 24 => 612900
    | 25 => 116640
    | 27 => 116640
    | _ => 0
  | 6 =>
    match k.val with
    | 0 => -218025
    | 2 => 129960
    | 3 => 271035
    | 5 => 92340
    | 6 => 76950
    | 9 => -92340
    | 10 => 817380
    | 11 => 261630
    | 13 => -232560
    | 14 => 482600
    | 16 => -76950
    | 18 => -76950
    | 20 => -599355
    | 21 => -307800
    | 22 => -129960
    | 24 => -482600
    | 25 => -92340
    | 27 => -92340
    | _ => 0
  | 7 =>
    match k.val with
    | 0 => 92340
    | 1 => 92340
    | 2 => 92340
    | 3 => 92340
    | 10 => 277020
    | 11 => 123120
    | 13 => -92340
    | 14 => 205200
    | 20 => -369360
    | 21 => -215460
    | 22 => -92340
    | 24 => -205200
    | _ => 0
  | 8 =>
    match k.val with
    | 0 => 227610
    | 2 => -123120
    | 3 => -263574
    | 4 => 92340
    | 5 => -4860
    | 6 => -4860
    | 9 => 48114
    | 10 => 74520
    | 11 => 38340
    | 13 => -20250
    | 14 => 79560
    | 16 => 4860
    | 18 => 4860
    | 20 => -302130
    | 21 => -176850
    | 22 => -73710
    | 24 => -171900
    | 25 => 4860
    | 27 => 4860
    | _ => 0
  | 9 =>
    match k.val with
    | 0 => -790020
    | 2 => 482220
    | 3 => 1051650
    | 5 => 246240
    | 6 => 153900
    | 7 => 92340
    | 9 => -277020
    | 10 => 687420
    | 11 => 140220
    | 13 => -374490
    | 14 => -262200
    | 16 => -153900
    | 18 => -153900
    | 20 => 102600
    | 21 => 90630
    | 22 => -66690
    | 24 => 262200
    | 25 => -246240
    | 27 => -246240
    | _ => 0
  | 10 =>
    match k.val with
    | 0 => 651510
    | 2 => -482220
    | 3 => -1042416
    | 5 => -246240
    | 6 => -153900
    | 8 => 92340
    | 9 => 360126
    | 10 => -1102950
    | 11 => -324900
    | 13 => 513000
    | 14 => -45600
    | 16 => 153900
    | 18 => 153900
    | 20 => 451440
    | 21 => 232560
    | 22 => 205200
    | 24 => 45600
    | 25 => 246240
    | 27 => 246240
    | _ => 0
  | 11 =>
    match k.val with
    | 0 => -93915
    | 2 => 61560
    | 3 => 151605
    | 5 => 7560
    | 6 => 22950
    | 9 => -41310
    | 10 => 322200
    | 11 => 101550
    | 13 => -81000
    | 14 => 124800
    | 16 => -22950
    | 18 => -22950
    | 20 => -228285
    | 21 => -101550
    | 22 => -32400
    | 24 => -124800
    | 25 => -7560
    | 27 => -22950
    | _ => 0
  | 12 =>
    match k.val with
    | 0 => 69075
    | 2 => -57456
    | 3 => -146610
    | 5 => -35100
    | 6 => -50490
    | 9 => 57348
    | 10 => -207315
    | 11 => -66540
    | 13 => 82080
    | 14 => -90300
    | 16 => 50490
    | 18 => 35100
    | 20 => 138240
    | 21 => 66540
    | 22 => 30240
    | 24 => 90300
    | 25 => 35100
    | 27 => 35100
    | _ => 0
  | 13 =>
    match k.val with
    | 0 => -179550
    | 2 => 114570
    | 3 => 232560
    | 5 => 92340
    | 6 => 76950
    | 9 => -69255
    | 10 => 932805
    | 11 => 312930
    | 13 => -271035
    | 14 => 568100
    | 16 => -76950
    | 18 => -76950
    | 20 => -753255
    | 21 => -397575
    | 22 => -168435
    | 24 => -568100
    | 25 => -92340
    | 27 => -92340
    | _ => 0
  | 14 =>
    match k.val with
    | 10 => 369360
    | 11 => 215460
    | 12 => 92340
    | 14 => 205200
    | 20 => -369360
    | 21 => -215460
    | 22 => -92340
    | 24 => -205200
    | _ => 0
  | 15 =>
    match k.val with
    | 0 => 80190
    | 2 => -110808
    | 3 => -228906
    | 5 => -87480
    | 6 => -87480
    | 9 => 34992
    | 10 => 233280
    | 11 => 43740
    | 13 => -41310
    | 14 => 170100
    | 15 => 92340
    | 16 => 87480
    | 18 => -4860
    | 20 => -313470
    | 21 => -182250
    | 22 => -80190
    | 24 => -170100
    | 25 => -4860
    | 27 => -4860
    | _ => 0
  | 16 =>
    match k.val with
    | 0 => -80190
    | 2 => 110808
    | 3 => 228906
    | 5 => 87480
    | 6 => 87480
    | 9 => -34992
    | 10 => -371790
    | 11 => -136080
    | 13 => 41310
    | 14 => -324000
    | 16 => -87480
    | 17 => 92340
    | 18 => 4860
    | 20 => 451980
    | 21 => 274590
    | 22 => 80190
    | 24 => 324000
    | 25 => -87480
    | 27 => -87480
    | _ => 0
  | 17 =>
    match k.val with
    | 0 => 89100
    | 2 => -123120
    | 3 => -254340
    | 5 => -97200
    | 6 => -97200
    | 9 => 38880
    | 10 => -202500
    | 11 => -54000
    | 13 => 118260
    | 14 => 18000
    | 16 => 97200
    | 18 => 97200
    | 19 => 92340
    | 20 => 113400
    | 21 => 54000
    | 22 => 64800
    | 24 => -18000
    | 25 => 97200
    | 27 => 97200
    | _ => 0
  | 18 =>
    match k.val with
    | 0 => 51030
    | 2 => -36936
    | 3 => -82863
    | 5 => -29160
    | 6 => -29160
    | 9 => 32076
    | 10 => 139725
    | 11 => 47790
    | 13 => -5670
    | 14 => 91800
    | 16 => 29160
    | 18 => 13770
    | 20 => -190755
    | 21 => -93960
    | 22 => -26730
    | 24 => -91800
    | 25 => 29160
    | 27 => 13770
    | _ => 0
  | 19 =>
    match k.val with
    | 0 => 3105
    | 2 => -30096
    | 3 => -88038
    | 5 => -34020
    | 6 => -49410
    | 9 => 46656
    | 10 => -208485
    | 11 => -75060
    | 13 => 86580
    | 14 => -128500
    | 16 => 49410
    | 18 => 34020
    | 20 => 205380
    | 21 => 105840
    | 22 => 46620
    | 24 => 128500
    | 25 => 34020
    | 27 => 34020
    | _ => 0
  | 20 =>
    match k.val with
    | 0 => -243405
    | 2 => 190836
    | 3 => 422658
    | 5 => 150660
    | 6 => 150660
    | 9 => -148716
    | 10 => 1291950
    | 11 => 437400
    | 13 => -425655
    | 14 => 726300
    | 16 => -150660
    | 18 => -135270
    | 20 => -1048545
    | 21 => -552825
    | 22 => -246645
    | 24 => -726300
    | 25 => -150660
    | 27 => -150660
    | _ => 0
  | 21 =>
    match k.val with
    | 10 => 277020
    | 11 => 123120
    | 13 => -92340
    | 14 => 205200
    | 20 => -277020
    | 21 => -123120
    | 23 => 92340
    | 24 => -205200
    | _ => 0
  | 22 =>
    match k.val with
    | 0 => 80190
    | 2 => -110808
    | 3 => -228906
    | 5 => -87480
    | 6 => -87480
    | 9 => 34992
    | 10 => 110160
    | 11 => 43740
    | 13 => -41310
    | 14 => 57240
    | 16 => -4860
    | 18 => -4860
    | 20 => -190350
    | 21 => -182250
    | 22 => -80190
    | 24 => -57240
    | 25 => 87480
    | 26 => 92340
    | 27 => -4860
    | _ => 0
  | 23 =>
    match k.val with
    | 0 => -80190
    | 2 => 110808
    | 3 => 228906
    | 5 => 87480
    | 6 => 87480
    | 9 => -34992
    | 10 => -371790
    | 11 => -259200
    | 13 => 41310
    | 14 => -713880
    | 16 => -87480
    | 18 => -87480
    | 20 => 451980
    | 21 => 397710
    | 22 => 80190
    | 24 => 713880
    | 25 => -87480
    | 27 => 4860
    | 28 => 92340
    | _ => 0
  | 24 =>
    match k.val with
    | 0 => 89100
    | 2 => -123120
    | 3 => -254340
    | 5 => -97200
    | 6 => -97200
    | 9 => 38880
    | 10 => -79380
    | 11 => 69120
    | 13 => 118260
    | 14 => 428400
    | 16 => 97200
    | 18 => 97200
    | 20 => -9720
    | 21 => -69120
    | 22 => 64800
    | 24 => -428400
    | 25 => 97200
    | 27 => 97200
    | 29 => 92340
    | _ => 0
  | 25 =>
    match k.val with
    | 0 => 51030
    | 2 => -36936
    | 3 => -82863
    | 5 => -29160
    | 6 => -29160
    | 9 => 32076
    | 10 => 139725
    | 11 => 47790
    | 13 => -5670
    | 14 => 61020
    | 16 => 29160
    | 18 => 13770
    | 20 => -190755
    | 21 => -93960
    | 22 => -26730
    | 24 => -61020
    | 25 => 29160
    | 27 => 13770
    | _ => 0
  | 26 =>
    match k.val with
    | 0 => -47925
    | 2 => 6840
    | 3 => -5175
    | 5 => -4860
    | 6 => -20250
    | 9 => 14580
    | 10 => -363600
    | 11 => -122850
    | 13 => 92250
    | 14 => -169000
    | 16 => 20250
    | 18 => 20250
    | 20 => 411525
    | 21 => 199800
    | 22 => 73350
    | 24 => 169000
    | 25 => 4860
    | 27 => 20250
    | _ => 0
  | 27 =>
    match k.val with
    | 0 => -192375
    | 2 => 153900
    | 3 => 339795
    | 5 => 121500
    | 6 => 121500
    | 9 => -116640
    | 10 => 1431675
    | 11 => 469800
    | 13 => -431325
    | 14 => 715500
    | 16 => -121500
    | 18 => -121500
    | 20 => -1239300
    | 21 => -631395
    | 22 => -273375
    | 24 => -715500
    | 25 => -121500
    | 27 => -136890
    | _ => 0
  | _ => 0

def liftT2 (r : Fin 28) (k : Fin 30) : ℤ :=
  match r.val with
  | 0 =>
    match k.val with
    | 10 => 554040
    | 11 => 246240
    | 13 => -92340
    | 14 => 820800
    | 20 => -646380
    | 21 => -338580
    | 22 => -92340
    | 24 => -820800
    | _ => 0
  | 1 =>
    match k.val with
    | 0 => -112995
    | 2 => 55404
    | 3 => 134136
    | 5 => 43740
    | 6 => 43740
    | 9 => -78732
    | 10 => 736290
    | 11 => 247860
    | 13 => -142155
    | 14 => 563760
    | 16 => -43740
    | 18 => -43740
    | 20 => -623295
    | 21 => -317115
    | 22 => -98415
    | 24 => -656100
    | 25 => -43740
    | 27 => -43740
    | _ => 0
  | 2 =>
    match k.val with
    | 0 => -321975
    | 2 => 277020
    | 3 => 605070
    | 5 => 218700
    | 6 => 218700
    | 9 => -189540
    | 10 => 3285360
    | 11 => 1171260
    | 13 => -922185
    | 14 => 2349000
    | 16 => -218700
    | 18 => -218700
    | 20 => -2963385
    | 21 => -1563705
    | 22 => -630585
    | 24 => -2349000
    | 25 => -311040
    | 27 => -311040
    | _ => 0
  | 3 =>
    match k.val with
    | 0 => 775170
    | 2 => -578664
    | 3 => -1291626
    | 5 => -456840
    | 6 => -456840
    | 9 => 482112
    | 10 => -4921560
    | 11 => -1705860
    | 13 => 1344600
    | 14 => -3538800
    | 16 => 364500
    | 18 => 364500
    | 20 => 4146390
    | 21 => 2167560
    | 22 => 858600
    | 24 => 3538800
    | 25 => 456840
    | 27 => 456840
    | _ => 0
  | 4 =>
    match k.val with
    | 0 => -143775
    | 2 => 30780
    | 3 => 74520
    | 5 => 24300
    | 6 => 24300
    | 9 => -43740
    | 10 => 818100
    | 11 => 283500
    | 13 => -78975
    | 14 => 1366200
    | 16 => -24300
    | 18 => -24300
    | 20 => -674325
    | 21 => -321975
    | 22 => -54675
    | 24 => -1366200
    | 25 => -24300
    | 27 => -24300
    | _ => 0
  | 5 =>
    match k.val with
    | 0 => 243405
    | 2 => -67716
    | 3 => -163944
    | 5 => -53460
    | 6 => -53460
    | 9 => 96228
    | 10 => -969975
    | 11 => -307800
    | 13 => 127575
    | 14 => -1247400
    | 16 => 53460
    | 18 => 53460
    | 20 => 726570
    | 21 => 346275
    | 22 => 74115
    | 24 => 1247400
    | 25 => 53460
    | 27 => 53460
    | _ => 0
  | 6 =>
    match k.val with
    | 0 => -233415
    | 2 => 64980
    | 3 => 157320
    | 5 => 51300
    | 6 => 51300
    | 9 => -92340
    | 10 => 775485
    | 11 => 232560
    | 13 => -108585
    | 14 => 923400
    | 16 => -51300
    | 18 => -51300
    | 20 => -542070
    | 21 => -255645
    | 22 => -57285
    | 24 => -923400
    | 25 => -51300
    | 27 => -51300
    | _ => 0
  | 7 =>
    match k.val with
    | 0 => 92340
    | 1 => 92340
    | 2 => 92340
    | 3 => 92340
    | 10 => 554040
    | 11 => 246240
    | 13 => -92340
    | 14 => 820800
    | 20 => -646380
    | 21 => -338580
    | 22 => -92340
    | 24 => -820800
    | _ => 0
  | 8 =>
    match k.val with
    | 0 => 617220
    | 2 => -246240
    | 3 => -561654
    | 4 => 92340
    | 5 => -102060
    | 6 => -102060
    | 9 => 223074
    | 10 => 346680
    | 11 => 267300
    | 13 => 3240
    | 14 => 912960
    | 16 => 102060
    | 18 => 102060
    | 20 => -963900
    | 21 => -544320
    | 22 => -147420
    | 24 => -1005300
    | 25 => 102060
    | 27 => 102060
    | _ => 0
  | 9 =>
    match k.val with
    | 0 => -2046870
    | 2 => 872100
    | 3 => 1995570
    | 5 => 554040
    | 6 => 461700
    | 7 => 92340
    | 9 => -831060
    | 10 => 1580040
    | 11 => 92340
    | 13 => -656640
    | 14 => -1208400
    | 16 => -461700
    | 18 => -461700
    | 20 => 466830
    | 21 => 369360
    | 22 => -41040
    | 24 => 1208400
    | 25 => -554040
    | 27 => -554040
    | _ => 0
  | 10 =>
    match k.val with
    | 0 => 1769850
    | 2 => -872100
    | 3 => -1986336
    | 5 => -554040
    | 6 => -461700
    | 8 => 92340
    | 9 => 914166
    | 10 => -2826630
    | 11 => -646380
    | 13 => 933660
    | 14 => -330600
    | 16 => 461700
    | 18 => 461700
    | 20 => 1056780
    | 21 => 461700
    | 22 => 318060
    | 24 => 330600
    | 25 => 554040
    | 27 => 554040
    | _ => 0
  | 11 =>
    match k.val with
    | 0 => -331425
    | 2 => 133380
    | 3 => 303750
    | 5 => 54000
    | 6 => 54000
    | 9 => -119070
    | 10 => 166725
    | 11 => -900
    | 13 => -35775
    | 14 => 112000
    | 16 => -54000
    | 18 => -54000
    | 20 => 164700
    | 21 => 116325
    | 22 => 45225
    | 24 => -112000
    | 25 => -54000
    | 27 => -54000
    | _ => 0
  | 12 =>
    match k.val with
    | 0 => 187650
    | 2 => -69768
    | 3 => -161244
    | 5 => -34560
    | 6 => -34560
    | 9 => 70956
    | 10 => -188730
    | 11 => -29880
    | 13 => 35910
    | 14 => -109600
    | 16 => 34560
    | 18 => 34560
    | 20 => 1080
    | 21 => -16290
    | 22 => -9450
    | 24 => 109600
    | 25 => 34560
    | 27 => 34560
    | _ => 0
  | 13 =>
    match k.val with
    | 0 => -156465
    | 2 => 49590
    | 3 => 118845
    | 5 => 51300
    | 6 => 51300
    | 9 => -69255
    | 10 => 1121760
    | 11 => 386460
    | 13 => -185535
    | 14 => 1350900
    | 16 => -51300
    | 18 => -51300
    | 20 => -965295
    | 21 => -486495
    | 22 => -134235
    | 24 => -1350900
    | 25 => -51300
    | 27 => -51300
    | _ => 0
  | 14 =>
    match k.val with
    | 10 => 646380
    | 11 => 338580
    | 12 => 92340
    | 14 => 820800
    | 20 => -646380
    | 21 => -338580
    | 22 => -92340
    | 24 => -820800
    | _ => 0
  | 15 =>
    match k.val with
    | 0 => 306180
    | 2 => -221616
    | 3 => -497178
    | 5 => -174960
    | 6 => -174960
    | 9 => 192456
    | 10 => 699840
    | 11 => 286740
    | 13 => -34020
    | 14 => 1012500
    | 15 => 92340
    | 16 => 174960
    | 18 => 82620
    | 20 => -1006020
    | 21 => -563760
    | 22 => -160380
    | 24 => -1012500
    | 25 => 82620
    | 27 => 82620
    | _ => 0
  | 16 =>
    match k.val with
    | 0 => -306180
    | 2 => 221616
    | 3 => 497178
    | 5 => 174960
    | 6 => 174960
    | 9 => -192456
    | 10 => -838350
    | 11 => -379080
    | 13 => 34020
    | 14 => -1474200
    | 16 => -174960
    | 17 => 92340
    | 18 => -82620
    | 20 => 1144530
    | 21 => 656100
    | 22 => 160380
    | 24 => 1474200
    | 25 => -174960
    | 27 => -174960
    | _ => 0
  | 17 =>
    match k.val with
    | 0 => 340200
    | 2 => -246240
    | 3 => -552420
    | 5 => -194400
    | 6 => -194400
    | 9 => 213840
    | 10 => -761400
    | 11 => -194400
    | 13 => 280260
    | 14 => -72000
    | 16 => 194400
    | 18 => 194400
    | 19 => 92340
    | 20 => 421200
    | 21 => 194400
    | 22 => 129600
    | 24 => 72000
    | 25 => 194400
    | 27 => 194400
    | _ => 0
  | 18 =>
    match k.val with
    | 0 => 61965
    | 2 => -18468
    | 3 => -44712
    | 5 => -14580
    | 6 => -14580
    | 9 => 26244
    | 10 => 93555
    | 11 => 58320
    | 13 => 1215
    | 14 => 337500
    | 16 => 14580
    | 18 => 14580
    | 20 => -155520
    | 21 => -81405
    | 22 => -13365
    | 24 => -337500
    | 25 => 14580
    | 27 => 14580
    | _ => 0
  | 19 =>
    match k.val with
    | 0 => 35100
    | 2 => -15048
    | 3 => -36432
    | 5 => -11880
    | 6 => -11880
    | 9 => 21384
    | 10 => -250380
    | 11 => -89280
    | 13 => 35190
    | 14 => -333000
    | 16 => 11880
    | 18 => 11880
    | 20 => 215280
    | 21 => 104670
    | 22 => 23310
    | 24 => 333000
    | 25 => 11880
    | 27 => 11880
    | _ => 0
  | 20 =>
    match k.val with
    | 0 => -353565
    | 2 => 141588
    | 3 => 331857
    | 5 => 111780
    | 6 => 111780
    | 9 => -167184
    | 10 => 1747170
    | 11 => 580770
    | 13 => -329265
    | 14 => 1838700
    | 16 => -111780
    | 18 => -111780
    | 20 => -1393605
    | 21 => -696195
    | 22 => -205335
    | 24 => -1838700
    | 25 => -111780
    | 27 => -111780
    | _ => 0
  | 21 =>
    match k.val with
    | 10 => 554040
    | 11 => 246240
    | 13 => -92340
    | 14 => 820800
    | 20 => -554040
    | 21 => -246240
    | 23 => 92340
    | 24 => -820800
    | _ => 0
  | 22 =>
    match k.val with
    | 0 => 306180
    | 2 => -221616
    | 3 => -497178
    | 5 => -174960
    | 6 => -174960
    | 9 => 192456
    | 10 => 453600
    | 11 => 286740
    | 13 => -34020
    | 14 => 879120
    | 16 => 82620
    | 18 => 82620
    | 20 => -759780
    | 21 => -563760
    | 22 => -160380
    | 24 => -879120
    | 25 => 174960
    | 26 => 92340
    | 27 => 82620
    | _ => 0
  | 23 =>
    match k.val with
    | 0 => -306180
    | 2 => 221616
    | 3 => 497178
    | 5 => 174960
    | 6 => 174960
    | 9 => -192456
    | 10 => -838350
    | 11 => -625320
    | 13 => 34020
    | 14 => -2664360
    | 16 => -174960
    | 18 => -174960
    | 20 => 1144530
    | 21 => 902340
    | 22 => 160380
    | 24 => 2664360
    | 25 => -174960
    | 27 => -82620
    | 28 => 92340
    | _ => 0
  | 24 =>
    match k.val with
    | 0 => 340200
    | 2 => -246240
    | 3 => -552420
    | 5 => -194400
    | 6 => -194400
    | 9 => 213840
    | 10 => -515160
    | 11 => 51840
    | 13 => 280260
    | 14 => 1159200
    | 16 => 194400
    | 18 => 194400
    | 20 => 174960
    | 21 => -51840
    | 22 => 129600
    | 24 => -1159200
    | 25 => 194400
    | 27 => 194400
    | 29 => 92340
    | _ => 0
  | 25 =>
    match k.val with
    | 0 => 61965
    | 2 => -18468
    | 3 => -44712
    | 5 => -14580
    | 6 => -14580
    | 9 => 26244
    | 10 => 93555
    | 11 => 58320
    | 13 => 1215
    | 14 => 306720
    | 16 => 14580
    | 18 => 14580
    | 20 => -155520
    | 21 => -81405
    | 22 => -13365
    | 24 => -306720
    | 25 => 14580
    | 27 => 14580
    | _ => 0
  | 26 =>
    match k.val with
    | 0 => -26865
    | 2 => 3420
    | 3 => 8280
    | 5 => 2700
    | 6 => 2700
    | 9 => -4860
    | 10 => -359325
    | 11 => -147600
    | 13 => 33975
    | 14 => -619200
    | 16 => -2700
    | 18 => -2700
    | 20 => 386190
    | 21 => 186075
    | 22 => 36675
    | 24 => 619200
    | 25 => -2700
    | 27 => -2700
    | _ => 0
  | 27 =>
    match k.val with
    | 0 => -291600
    | 2 => 123120
    | 3 => 287145
    | 5 => 97200
    | 6 => 97200
    | 9 => -140940
    | 10 => 1840725
    | 11 => 623700
    | 13 => -328050
    | 14 => 2022300
    | 16 => -97200
    | 18 => -97200
    | 20 => -1549125
    | 21 => -762210
    | 22 => -218700
    | 24 => -2022300
    | 25 => -97200
    | 27 => -97200
    | _ => 0
  | _ => 0

def liftT3 (r : Fin 28) (k : Fin 30) : ℤ :=
  match r.val with
  | 0 =>
    match k.val with
    | 10 => 277020
    | 11 => 123120
    | 14 => 1026000
    | 20 => -277020
    | 21 => -123120
    | 24 => -1026000
    | _ => 0
  | 1 =>
    match k.val with
    | 0 => -72900
    | 10 => 368145
    | 11 => 131220
    | 14 => 947700
    | 20 => -295245
    | 21 => -131220
    | 24 => -947700
    | _ => 0
  | 2 =>
    match k.val with
    | 0 => -498150
    | 2 => 184680
    | 3 => 447120
    | 5 => 145800
    | 6 => 145800
    | 9 => -262440
    | 10 => 3483405
    | 11 => 1229580
    | 13 => -473850
    | 14 => 4997700
    | 16 => -145800
    | 18 => -145800
    | 20 => -2985255
    | 21 => -1460430
    | 22 => -328050
    | 24 => -4997700
    | 25 => -145800
    | 27 => -145800
    | _ => 0
  | 3 =>
    match k.val with
    | 0 => 984150
    | 2 => -307800
    | 3 => -745200
    | 5 => -243000
    | 6 => -243000
    | 9 => 437400
    | 10 => -4766850
    | 11 => -1587600
    | 13 => 635850
    | 14 => -6739200
    | 16 => 243000
    | 18 => 243000
    | 20 => 3782700
    | 21 => 1818450
    | 22 => 392850
    | 24 => 6739200
    | 25 => 243000
    | 27 => 243000
    | _ => 0
  | 4 =>
    match k.val with
    | 0 => -40500
    | 10 => 204525
    | 11 => 72900
    | 14 => 1012500
    | 20 => -164025
    | 21 => -72900
    | 24 => -1012500
    | _ => 0
  | 5 =>
    match k.val with
    | 0 => 89100
    | 10 => -311445
    | 11 => -98820
    | 14 => -1071900
    | 20 => 222345
    | 21 => 98820
    | 24 => 1071900
    | _ => 0
  | 6 =>
    match k.val with
    | 0 => -85500
    | 10 => 257355
    | 11 => 76380
    | 14 => 788500
    | 20 => -171855
    | 21 => -76380
    | 24 => -788500
    | _ => 0
  | 7 =>
    match k.val with
    | 10 => 277020
    | 11 => 123120
    | 14 => 1026000
    | 20 => -277020
    | 21 => -123120
    | 24 => -1026000
    | _ => 0
  | 8 =>
    match k.val with
    | 0 => 551610
    | 2 => -123120
    | 3 => -298080
    | 5 => -97200
    | 6 => -97200
    | 9 => 174960
    | 10 => 331290
    | 11 => 327240
    | 13 => 23490
    | 14 => 1976400
    | 16 => 97200
    | 18 => 97200
    | 20 => -882900
    | 21 => -465750
    | 22 => -73710
    | 24 => -1976400
    | 25 => 97200
    | 27 => 97200
    | _ => 0
  | 9 =>
    match k.val with
    | 0 => -1769850
    | 2 => 389880
    | 3 => 943920
    | 5 => 307800
    | 6 => 307800
    | 9 => -554040
    | 10 => 1328670
    | 11 => -82080
    | 13 => -282150
    | 14 => -1846800
    | 16 => -307800
    | 18 => -307800
    | 20 => 441180
    | 21 => 312930
    | 22 => 25650
    | 24 => 1846800
    | 25 => -307800
    | 27 => -307800
    | _ => 0
  | 10 =>
    match k.val with
    | 0 => 1631340
    | 2 => -389880
    | 3 => -943920
    | 5 => -307800
    | 6 => -307800
    | 9 => 554040
    | 10 => -2575260
    | 11 => -471960
    | 13 => 420660
    | 14 => -923400
    | 16 => 307800
    | 18 => 307800
    | 20 => 943920
    | 21 => 379620
    | 22 => 112860
    | 24 => 923400
    | 25 => 307800
    | 27 => 307800
    | _ => 0
  | 11 =>
    match k.val with
    | 0 => -301950
    | 2 => 68400
    | 3 => 165600
    | 5 => 54000
    | 6 => 54000
    | 9 => -97200
    | 10 => -78525
    | 11 => -132900
    | 13 => -13050
    | 14 => -518500
    | 16 => -54000
    | 18 => -54000
    | 20 => 380475
    | 21 => 209850
    | 22 => 40950
    | 24 => 518500
    | 25 => -54000
    | 27 => -54000
    | _ => 0
  | 12 =>
    match k.val with
    | 0 => 142380
    | 2 => -27360
    | 3 => -66240
    | 5 => -21600
    | 6 => -21600
    | 9 => 38880
    | 10 => -16110
    | 11 => 41640
    | 13 => 5220
    | 14 => 116200
    | 16 => 21600
    | 18 => 21600
    | 20 => -126270
    | 21 => -72420
    | 22 => -16380
    | 24 => -116200
    | 25 => 21600
    | 27 => 21600
    | _ => 0
  | 13 =>
    match k.val with
    | 0 => -47025
    | 10 => 603630
    | 11 => 230280
    | 13 => -38475
    | 14 => 1558000
    | 20 => -556605
    | 21 => -268755
    | 22 => -38475
    | 24 => -1558000
    | _ => 0
  | 14 =>
    match k.val with
    | 10 => 277020
    | 11 => 123120
    | 14 => 1026000
    | 20 => -277020
    | 21 => -123120
    | 24 => -1026000
    | _ => 0
  | 15 =>
    match k.val with
    | 0 => 371790
    | 2 => -110808
    | 3 => -268272
    | 5 => -87480
    | 6 => -87480
    | 9 => 157464
    | 10 => 561330
    | 11 => 349920
    | 13 => 7290
    | 14 => 2025000
    | 16 => 87480
    | 18 => 87480
    | 20 => -933120
    | 21 => -488430
    | 22 => -80190
    | 24 => -2025000
    | 25 => 87480
    | 27 => 87480
    | _ => 0
  | 16 =>
    match k.val with
    | 0 => -371790
    | 2 => 110808
    | 3 => 268272
    | 5 => 87480
    | 6 => 87480
    | 9 => -157464
    | 10 => -561330
    | 11 => -349920
    | 13 => -7290
    | 14 => -2332800
    | 16 => -87480
    | 18 => -87480
    | 20 => 933120
    | 21 => 488430
    | 22 => 80190
    | 24 => 2332800
    | 25 => -87480
    | 27 => -87480
    | _ => 0
  | 17 =>
    match k.val with
    | 0 => 413100
    | 2 => -123120
    | 3 => -298080
    | 5 => -97200
    | 6 => -97200
    | 9 => 174960
    | 10 => -915300
    | 11 => -226800
    | 13 => 162000
    | 14 => -486000
    | 16 => 97200
    | 18 => 97200
    | 20 => 502200
    | 21 => 226800
    | 22 => 64800
    | 24 => 486000
    | 25 => 97200
    | 27 => 97200
    | _ => 0
  | 18 =>
    match k.val with
    | 0 => 24300
    | 10 => 15795
    | 11 => 17820
    | 14 => 256500
    | 20 => -40095
    | 21 => -17820
    | 24 => -256500
    | _ => 0
  | 19 =>
    match k.val with
    | 0 => 19800
    | 10 => -89730
    | 11 => -31080
    | 14 => -323000
    | 20 => 69930
    | 21 => 31080
    | 24 => 323000
    | _ => 0
  | 20 =>
    match k.val with
    | 0 => -208575
    | 2 => 30780
    | 3 => 74520
    | 5 => 24300
    | 6 => 24300
    | 9 => -43740
    | 10 => 1006830
    | 11 => 338580
    | 13 => -78975
    | 14 => 2173500
    | 16 => -24300
    | 18 => -24300
    | 20 => -798255
    | 21 => -377055
    | 22 => -54675
    | 24 => -2173500
    | 25 => -24300
    | 27 => -24300
    | _ => 0
  | 21 =>
    match k.val with
    | 10 => 277020
    | 11 => 123120
    | 14 => 1026000
    | 20 => -277020
    | 21 => -123120
    | 24 => -1026000
    | _ => 0
  | 22 =>
    match k.val with
    | 0 => 371790
    | 2 => -110808
    | 3 => -268272
    | 5 => -87480
    | 6 => -87480
    | 9 => 157464
    | 10 => 438210
    | 11 => 349920
    | 13 => 7290
    | 14 => 2004480
    | 16 => 87480
    | 18 => 87480
    | 20 => -810000
    | 21 => -488430
    | 22 => -80190
    | 24 => -2004480
    | 25 => 87480
    | 27 => 87480
    | _ => 0
  | 23 =>
    match k.val with
    | 0 => -371790
    | 2 => 110808
    | 3 => 268272
    | 5 => 87480
    | 6 => 87480
    | 9 => -157464
    | 10 => -561330
    | 11 => -473040
    | 13 => -7290
    | 14 => -3543480
    | 16 => -87480
    | 18 => -87480
    | 20 => 933120
    | 21 => 611550
    | 22 => 80190
    | 24 => 3543480
    | 25 => -87480
    | 27 => -87480
    | _ => 0
  | 24 =>
    match k.val with
    | 0 => 413100
    | 2 => -123120
    | 3 => -298080
    | 5 => -97200
    | 6 => -97200
    | 9 => 174960
    | 10 => -792180
    | 11 => -103680
    | 13 => 162000
    | 14 => 745200
    | 16 => 97200
    | 18 => 97200
    | 20 => 379080
    | 21 => 103680
    | 22 => 64800
    | 24 => -745200
    | 25 => 97200
    | 27 => 97200
    | _ => 0
  | 25 =>
    match k.val with
    | 0 => 24300
    | 10 => 15795
    | 11 => 17820
    | 14 => 256500
    | 20 => -40095
    | 21 => -17820
    | 24 => -256500
    | _ => 0
  | 26 =>
    match k.val with
    | 0 => -4500
    | 10 => -105525
    | 11 => -48900
    | 14 => -579500
    | 20 => 110025
    | 21 => 48900
    | 24 => 579500
    | _ => 0
  | 27 =>
    match k.val with
    | 0 => -184275
    | 2 => 30780
    | 3 => 74520
    | 5 => 24300
    | 6 => 24300
    | 9 => -43740
    | 10 => 1022625
    | 11 => 356400
    | 13 => -78975
    | 14 => 2378700
    | 16 => -24300
    | 18 => -24300
    | 20 => -838350
    | 21 => -394875
    | 22 => -54675
    | 24 => -2378700
    | 25 => -24300
    | 27 => -24300
    | _ => 0
  | _ => 0

def liftT4 (r : Fin 28) (k : Fin 30) : ℤ :=
  match r.val with
  | 0 =>
    match k.val with
    | 14 => 410400
    | 24 => -410400
    | _ => 0
  | 1 =>
    match k.val with
    | 14 => 437400
    | 24 => -437400
    | _ => 0
  | 2 =>
    match k.val with
    | 0 => -243000
    | 10 => 1227150
    | 11 => 437400
    | 14 => 4503600
    | 20 => -984150
    | 21 => -437400
    | 24 => -4503600
    | _ => 0
  | 3 =>
    match k.val with
    | 0 => 405000
    | 10 => -1583550
    | 11 => -523800
    | 14 => -5625000
    | 20 => 1178550
    | 21 => 523800
    | 24 => 5625000
    | _ => 0
  | 4 =>
    match k.val with
    | 14 => 243000
    | 24 => -243000
    | _ => 0
  | 5 =>
    match k.val with
    | 14 => -329400
    | 24 => 329400
    | _ => 0
  | 6 =>
    match k.val with
    | 14 => 254600
    | 24 => -254600
    | _ => 0
  | 7 =>
    match k.val with
    | 14 => 410400
    | 24 => -410400
    | _ => 0
  | 8 =>
    match k.val with
    | 0 => 162000
    | 10 => 59130
    | 11 => 98280
    | 14 => 1470600
    | 20 => -221130
    | 21 => -98280
    | 24 => -1470600
    | _ => 0
  | 9 =>
    match k.val with
    | 0 => -513000
    | 10 => 436050
    | 11 => -34200
    | 14 => -1014600
    | 20 => 76950
    | 21 => 34200
    | 24 => 1014600
    | _ => 0
  | 10 =>
    match k.val with
    | 0 => 513000
    | 10 => -851580
    | 11 => -150480
    | 14 => -1140000
    | 20 => 338580
    | 21 => 150480
    | 24 => 1140000
    | _ => 0
  | 11 =>
    match k.val with
    | 0 => -90000
    | 10 => -32850
    | 11 => -54600
    | 14 => -654000
    | 20 => 122850
    | 21 => 54600
    | 24 => 654000
    | _ => 0
  | 12 =>
    match k.val with
    | 0 => 36000
    | 10 => 13140
    | 11 => 21840
    | 14 => 223200
    | 20 => -49140
    | 21 => -21840
    | 24 => -223200
    | _ => 0
  | 13 =>
    match k.val with
    | 10 => 115425
    | 11 => 51300
    | 14 => 853100
    | 20 => -115425
    | 21 => -51300
    | 24 => -853100
    | _ => 0
  | 14 =>
    match k.val with
    | 14 => 410400
    | 24 => -410400
    | _ => 0
  | 15 =>
    match k.val with
    | 0 => 145800
    | 10 => 94770
    | 11 => 106920
    | 14 => 1539000
    | 20 => -240570
    | 21 => -106920
    | 24 => -1539000
    | _ => 0
  | 16 =>
    match k.val with
    | 0 => -145800
    | 10 => -94770
    | 11 => -106920
    | 14 => -1539000
    | 20 => 240570
    | 21 => 106920
    | 24 => 1539000
    | _ => 0
  | 17 =>
    match k.val with
    | 0 => 162000
    | 10 => -356400
    | 11 => -86400
    | 14 => -684000
    | 20 => 194400
    | 21 => 86400
    | 24 => 684000
    | _ => 0
  | 18 =>
    match k.val with
    | 14 => 59400
    | 24 => -59400
    | _ => 0
  | 19 =>
    match k.val with
    | 14 => -103600
    | 24 => 103600
    | _ => 0
  | 20 =>
    match k.val with
    | 0 => -40500
    | 10 => 204525
    | 11 => 72900
    | 14 => 1196100
    | 20 => -164025
    | 21 => -72900
    | 24 => -1196100
    | _ => 0
  | 21 =>
    match k.val with
    | 14 => 410400
    | 24 => -410400
    | _ => 0
  | 22 =>
    match k.val with
    | 0 => 145800
    | 10 => 94770
    | 11 => 106920
    | 14 => 1539000
    | 20 => -240570
    | 21 => -106920
    | 24 => -1539000
    | _ => 0
  | 23 =>
    match k.val with
    | 0 => -145800
    | 10 => -94770
    | 11 => -106920
    | 14 => -1949400
    | 20 => 240570
    | 21 => 106920
    | 24 => 1949400
    | _ => 0
  | 24 =>
    match k.val with
    | 0 => 162000
    | 10 => -356400
    | 11 => -86400
    | 14 => -273600
    | 20 => 194400
    | 21 => 86400
    | 24 => 273600
    | _ => 0
  | 25 =>
    match k.val with
    | 14 => 59400
    | 24 => -59400
    | _ => 0
  | 26 =>
    match k.val with
    | 14 => -163000
    | 24 => 163000
    | _ => 0
  | 27 =>
    match k.val with
    | 0 => -40500
    | 10 => 204525
    | 11 => 72900
    | 14 => 1255500
    | 20 => -164025
    | 21 => -72900
    | 24 => -1255500
    | _ => 0
  | _ => 0

def liftT5 (r : Fin 28) (k : Fin 30) : ℤ :=
  match r.val with
  | 0 => 0
  | 1 => 0
  | 2 =>
    match k.val with
    | 14 => 1458000
    | 24 => -1458000
    | _ => 0
  | 3 =>
    match k.val with
    | 14 => -1746000
    | 24 => 1746000
    | _ => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 =>
    match k.val with
    | 14 => 327600
    | 24 => -327600
    | _ => 0
  | 9 =>
    match k.val with
    | 14 => -114000
    | 24 => 114000
    | _ => 0
  | 10 =>
    match k.val with
    | 14 => -501600
    | 24 => 501600
    | _ => 0
  | 11 =>
    match k.val with
    | 14 => -182000
    | 24 => 182000
    | _ => 0
  | 12 =>
    match k.val with
    | 14 => 72800
    | 24 => -72800
    | _ => 0
  | 13 =>
    match k.val with
    | 14 => 171000
    | 24 => -171000
    | _ => 0
  | 14 => 0
  | 15 =>
    match k.val with
    | 14 => 356400
    | 24 => -356400
    | _ => 0
  | 16 =>
    match k.val with
    | 14 => -356400
    | 24 => 356400
    | _ => 0
  | 17 =>
    match k.val with
    | 14 => -288000
    | 24 => 288000
    | _ => 0
  | 18 => 0
  | 19 => 0
  | 20 =>
    match k.val with
    | 14 => 243000
    | 24 => -243000
    | _ => 0
  | 21 => 0
  | 22 =>
    match k.val with
    | 14 => 356400
    | 24 => -356400
    | _ => 0
  | 23 =>
    match k.val with
    | 14 => -356400
    | 24 => 356400
    | _ => 0
  | 24 =>
    match k.val with
    | 14 => -288000
    | 24 => 288000
    | _ => 0
  | 25 => 0
  | 26 => 0
  | 27 =>
    match k.val with
    | 14 => 243000
    | 24 => -243000
    | _ => 0
  | _ => 0

/-! ## 3. Exact `ℤ[t]` matrix-product verification (by degree `0..6`, kernel `decide`) -/

private theorem prod_deg0 :
    ∀ r c : Fin 28,
      (∑ k : Fin 30, liftT0 r k * jointM0 k c) =
        0 := by
  decide

private theorem prod_deg1 :
    ∀ r c : Fin 28,
      (∑ k : Fin 30, (liftT1 r k * jointM0 k c + liftT0 r k * jointM1 k c)) =
        if r = c then certDenom else 0 := by
  decide

private theorem prod_deg2 :
    ∀ r c : Fin 28,
      (∑ k : Fin 30, (liftT2 r k * jointM0 k c + liftT1 r k * jointM1 k c)) =
        if r = c then certDenom else 0 := by
  decide

private theorem prod_deg3 :
    ∀ r c : Fin 28,
      (∑ k : Fin 30, (liftT3 r k * jointM0 k c + liftT2 r k * jointM1 k c)) =
        0 := by
  decide

private theorem prod_deg4 :
    ∀ r c : Fin 28,
      (∑ k : Fin 30, (liftT4 r k * jointM0 k c + liftT3 r k * jointM1 k c)) =
        0 := by
  decide

private theorem prod_deg5 :
    ∀ r c : Fin 28,
      (∑ k : Fin 30, (liftT5 r k * jointM0 k c + liftT4 r k * jointM1 k c)) =
        0 := by
  decide

private theorem prod_deg6 :
    ∀ r c : Fin 28,
      (∑ k : Fin 30, liftT5 r k * jointM1 k c) =
        0 := by
  decide

/-! ## 4. Specialized `28 × 30` left inverse over any commutative ring `L` -/

/-- The `28 × 30` left inverse matrix `liftT(t)` indexed by `(Fin 4 × Fin 7) × (Fin 3 × Fin 10)`
over any commutative ring `L`. -/
def liftTMat {L : Type*} [CommRing L] (t : L) :
    Matrix (Fin 4 × Fin 7) (Fin 3 × Fin 10) L :=
  Matrix.of fun col row ↦
    let r := colEquiv.symm col
    let k := rowEquiv.symm row
    (liftT0 r k : L) + (liftT1 r k : L) * t + (liftT2 r k : L) * t ^ 2 + (liftT3 r k : L) * t ^ 3 + (liftT4 r k : L) * t ^ 4 + (liftT5 r k : L) * t ^ 5

/-- **Exact `ℤ[t]` certificate specialization**: for every field `L` and `t : L`,
`liftTMat t * (blockDiffMatrix (hessianW (-1 : L) 1 1 t)).map (eval zStarInt) =
  ((certDenom : L) * t * (t + 1)) • 1`. -/
theorem liftTMat_mul_blockDiffMatrix_eval {L : Type*} [Field L] (t : L) :
    liftTMat t *
        (blockDiffMatrix (hessianW (-1 : L) 1 1 t)).map (MvPolynomial.eval (fun j ↦ (zStarInt j : L))) =
      ((certDenom : L) * t * (t + 1)) •
        (1 : Matrix (Fin 4 × Fin 7) (Fin 4 × Fin 7) L) := by
  ext col₁ col₂
  set r := colEquiv.symm col₁
  set c := colEquiv.symm col₂
  have hcol₁ : colEquiv r = col₁ := colEquiv.apply_symm_apply col₁
  have hcol₂ : colEquiv c = col₂ := colEquiv.apply_symm_apply col₂
  simp only [Matrix.mul_apply, Matrix.map_apply, liftTMat, Matrix.of_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_boole]
  rw [← rowEquiv.sum_comp]
  have hterm : ∀ k : Fin 30,
      ((liftT0 r k : L) + (liftT1 r k : L) * t + (liftT2 r k : L) * t ^ 2 + (liftT3 r k : L) * t ^ 3 + (liftT4 r k : L) * t ^ 4 + (liftT5 r k : L) * t ^ 5) *
        MvPolynomial.eval (fun j ↦ (zStarInt j : L))
          (blockDiffMatrix (hessianW (-1 : L) 1 1 t) (rowEquiv k) col₂) =
      ((liftT0 r k * jointM0 k c : ℤ) : L) +
        ((liftT1 r k * jointM0 k c + liftT0 r k * jointM1 k c : ℤ) : L) * t +
        ((liftT2 r k * jointM0 k c + liftT1 r k * jointM1 k c : ℤ) : L) * t ^ 2 +
        ((liftT3 r k * jointM0 k c + liftT2 r k * jointM1 k c : ℤ) : L) * t ^ 3 +
        ((liftT4 r k * jointM0 k c + liftT3 r k * jointM1 k c : ℤ) : L) * t ^ 4 +
        ((liftT5 r k * jointM0 k c + liftT4 r k * jointM1 k c : ℤ) : L) * t ^ 5 +
        ((liftT5 r k * jointM1 k c : ℤ) : L) * t ^ 6 := fun k ↦ by
    rw [← hcol₂, eval_blockDiffMatrix_hessianWFamily t k c]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun k _ ↦ by rw [rowEquiv.symm_apply_apply, hterm k]]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Int.cast_sum]
  simp only [← Finset.sum_add_distrib]
  rw [prod_deg0 r c, prod_deg1 r c, prod_deg2 r c, prod_deg3 r c, prod_deg4 r c, prod_deg5 r c, prod_deg6 r c]
  have hrc : (r = c) ↔ (col₁ = col₂) := by
    rw [← hcol₁, ← hcol₂]
    exact colEquiv.injective.eq_iff.symm
  by_cases h : r = c
  · simp only [h, ↓reduceIte, hrc.mp h, Int.cast_zero, zero_mul, add_zero, zero_add]
    ring
  · simp only [h, ↓reduceIte, mt hrc.mpr h, Int.cast_zero, zero_mul, add_zero]

end IntegrableSystems.CubeType.O2ResidualInvariantJFamily
