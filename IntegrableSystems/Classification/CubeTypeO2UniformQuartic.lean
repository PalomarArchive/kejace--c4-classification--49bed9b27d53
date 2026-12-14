module

public import IntegrableSystems.Classification.CubeTypeO2Thm12PairA
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic

/-!
Uniform quartic coefficient equations for the three cuts, in numeric bit-mask order.
The selected rows and pivot order are those of Astra 6.3 Appendix A.
All elimination identities below involve one current row and one pivot row.
This module supplies algebraic ingredients; the bridge from `DL2` to the cut rows
and the theorem `pairKerHi_uniform` have not been implemented.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2UniformQuartic

open Finset MvPolynomial

noncomputable section

set_option maxRecDepth 4096

set_option maxHeartbeats 4000000

variable {K : Type*} [Field K]

/-- The 138 constant-coefficient quartic rows of the three rescaled cuts.
Columns are the lexicographically ordered four-subsets of `{0,...,7}` in bit-mask order. -/
def quarticRows (u v : K) (f : Fin 70 → K) : Fin 138 → K :=
  ![((-1) * u) * f 0 + (-1) * f 2 + u * f 4, ((-1) * u) * f 5 + (-1) * f 9 + u * f 11,
    ((-1) * u) * f 7 + (-1) * f 12 + u * f 14, 1 * f 1 + ((-1) * u) * f 15 + (-1) * f 19 + u * f 21,
    1 * f 0 + (-1) * f 16 + u * f 18, 1 * f 2 + ((-1) * u) * f 16 + u * f 23,
    1 * f 3 + ((-1) * u) * f 17 + (-1) * f 22 + u * f 24, 1 * f 4 + ((-1) * u) * f 18 + (-1) * f 23,
    1 * f 5 + (-1) * f 25 + u * f 27, 1 * f 9 + ((-1) * u) * f 25 + u * f 32,
    1 * f 10 + ((-1) * u) * f 26 + (-1) * f 31 + u * f 33, 1 * f 11 + ((-1) * u) * f 27 + (-1) * f 32,
    1 * f 7 + (-1) * f 28 + u * f 30, 1 * f 12 + ((-1) * u) * f 28 + u * f 34,
    1 * f 14 + ((-1) * u) * f 30 + (-1) * f 34, ((-1) * u) * f 35 + (-1) * f 39 + u * f 41,
    ((-1) * u) * f 37 + (-1) * f 42 + u * f 44, ((-1) * u) * f 46 + (-1) * f 51 + u * f 53,
    1 * f 35 + (-1) * f 55 + u * f 57, 1 * f 39 + ((-1) * u) * f 55 + u * f 62,
    1 * f 40 + ((-1) * u) * f 56 + (-1) * f 61 + u * f 63, 1 * f 41 + ((-1) * u) * f 57 + (-1) * f 62,
    1 * f 37 + (-1) * f 58 + u * f 60, 1 * f 42 + ((-1) * u) * f 58 + u * f 64,
    1 * f 44 + ((-1) * u) * f 60 + (-1) * f 64, 1 * f 46 + (-1) * f 65 + u * f 67,
    1 * f 51 + ((-1) * u) * f 65 + u * f 69, 1 * f 53 + ((-1) * u) * f 67 + (-1) * f 69,
    1 * f 6 + ((-1) * u) * f 8 + (-1) * f 36 + u * f 38, 1 * f 6 + ((-1) * u) * f 8 + (-1) * f 45 + u * f 47,
    1 * f 6 + ((-1) * u) * f 8 + (-1) * f 48 + u * f 50, u * f 6 + ((-1) * u) * f 13 + ((-1) * u) * f 36 + u * f 43,
    u * f 6 + ((-1) * u) * f 13 + ((-1) * u) * f 45 + u * f 52, u * f 6 + ((-1) * u) * f 13 + ((-1) * u) * f 48 + u * f 54,
    u * f 8 + 1 * f 13 + ((-1) * u) * f 38 + (-1) * f 43, u * f 8 + 1 * f 13 + ((-1) * u) * f 47 + (-1) * f 52,
    u * f 8 + 1 * f 13 + ((-1) * u) * f 50 + (-1) * f 54, (-1) * f 6 + ((-1) * u) * f 29 + 1 * f 36 + u * f 59,
    (-1) * f 6 + ((-1) * u) * f 29 + 1 * f 45 + u * f 66, (-1) * f 6 + ((-1) * u) * f 29 + 1 * f 48 + u * f 68,
    (-1) * f 8 + 1 * f 29 + 1 * f 38 + (-1) * f 59, (-1) * f 8 + 1 * f 29 + 1 * f 47 + (-1) * f 66,
    (-1) * f 8 + 1 * f 29 + 1 * f 50 + (-1) * f 68, (-1) * f 13 + u * f 29 + 1 * f 43 + ((-1) * u) * f 59,
    (-1) * f 13 + u * f 29 + 1 * f 52 + ((-1) * u) * f 66, (-1) * f 13 + u * f 29 + 1 * f 54 + ((-1) * u) * f 68,
    (-1) * f 0 + (-1) * f 3 + 1 * f 4, 1 * f 1 + (-1) * f 5 + (-1) * f 10 + 1 * f 11,
    1 * f 0 + (-1) * f 7 + 1 * f 8, 1 * f 2 + (-1) * f 6 + (-1) * f 12 + 1 * f 13,
    1 * f 3 + (-1) * f 7 + 1 * f 14, 1 * f 4 + (-1) * f 8 + (-1) * f 14,
    (-1) * f 15 + (-1) * f 20 + 1 * f 21, (-1) * f 16 + (-1) * f 22 + 1 * f 23,
    1 * f 15 + (-1) * f 26 + 1 * f 27, 1 * f 19 + (-1) * f 25 + (-1) * f 31 + 1 * f 32,
    1 * f 20 + (-1) * f 26 + 1 * f 33, 1 * f 21 + (-1) * f 27 + (-1) * f 33,
    1 * f 16 + (-1) * f 28 + 1 * f 29, 1 * f 22 + (-1) * f 28 + 1 * f 34,
    1 * f 23 + (-1) * f 29 + (-1) * f 34, (-1) * f 35 + (-1) * f 40 + 1 * f 41,
    (-1) * f 36 + (-1) * f 42 + 1 * f 43, 1 * f 35 + (-1) * f 46 + 1 * f 47,
    1 * f 39 + (-1) * f 45 + (-1) * f 51 + 1 * f 52, 1 * f 40 + (-1) * f 46 + 1 * f 53,
    1 * f 41 + (-1) * f 47 + (-1) * f 53, 1 * f 36 + (-1) * f 48 + 1 * f 49,
    1 * f 42 + (-1) * f 48 + 1 * f 54, 1 * f 43 + (-1) * f 49 + (-1) * f 54,
    (-1) * f 55 + (-1) * f 61 + 1 * f 62, 1 * f 55 + (-1) * f 65 + 1 * f 66,
    1 * f 61 + (-1) * f 65 + 1 * f 69, 1 * f 62 + (-1) * f 66 + (-1) * f 69,
    1 * f 17 + (-1) * f 18 + (-1) * f 37 + 1 * f 38, 1 * f 17 + (-1) * f 18 + (-1) * f 56 + 1 * f 57,
    1 * f 17 + (-1) * f 18 + (-1) * f 58 + 1 * f 59, 1 * f 17 + (-1) * f 24 + (-1) * f 37 + 1 * f 44,
    1 * f 17 + (-1) * f 24 + (-1) * f 56 + 1 * f 63, 1 * f 17 + (-1) * f 24 + (-1) * f 58 + 1 * f 64,
    1 * f 18 + 1 * f 24 + (-1) * f 38 + (-1) * f 44, 1 * f 18 + 1 * f 24 + (-1) * f 57 + (-1) * f 63,
    1 * f 18 + 1 * f 24 + (-1) * f 59 + (-1) * f 64, (-1) * f 17 + (-1) * f 30 + 1 * f 37 + 1 * f 50,
    (-1) * f 17 + (-1) * f 30 + 1 * f 56 + 1 * f 67, (-1) * f 17 + (-1) * f 30 + 1 * f 58 + 1 * f 68,
    (-1) * f 18 + 1 * f 30 + 1 * f 38 + (-1) * f 50, (-1) * f 18 + 1 * f 30 + 1 * f 57 + (-1) * f 67,
    (-1) * f 18 + 1 * f 30 + 1 * f 59 + (-1) * f 68, (-1) * f 24 + 1 * f 30 + 1 * f 44 + (-1) * f 50,
    (-1) * f 24 + 1 * f 30 + 1 * f 63 + (-1) * f 67, (-1) * f 24 + 1 * f 30 + 1 * f 64 + (-1) * f 68,
    1 * f 1 + (-1) * f 2 + ((-1) * v) * f 3 + v * f 4, (-1) * f 9 + ((-1) * v) * f 10 + v * f 11,
    1 * f 5 + (-1) * f 6 + ((-1) * v) * f 7 + v * f 8, 1 * f 9 + ((-1) * v) * f 12 + v * f 13,
    1 * f 10 + (-1) * f 12 + v * f 14, 1 * f 11 + (-1) * f 13 + ((-1) * v) * f 14,
    (-1) * f 19 + ((-1) * v) * f 20 + v * f 21, 1 * f 15 + (-1) * f 16 + ((-1) * v) * f 17 + v * f 18,
    1 * f 19 + ((-1) * v) * f 22 + v * f 23, 1 * f 20 + (-1) * f 22 + v * f 24,
    1 * f 21 + (-1) * f 23 + ((-1) * v) * f 24, (-1) * f 25 + ((-1) * v) * f 26 + v * f 27,
    1 * f 25 + ((-1) * v) * f 28 + v * f 29, 1 * f 26 + (-1) * f 28 + v * f 30,
    1 * f 27 + (-1) * f 29 + ((-1) * v) * f 30, (-1) * f 39 + ((-1) * v) * f 40 + v * f 41,
    1 * f 35 + (-1) * f 36 + ((-1) * v) * f 37 + v * f 38, 1 * f 39 + ((-1) * v) * f 42 + v * f 43,
    1 * f 40 + (-1) * f 42 + v * f 44, 1 * f 41 + (-1) * f 43 + ((-1) * v) * f 44,
    (-1) * f 45 + ((-1) * v) * f 46 + v * f 47, 1 * f 45 + ((-1) * v) * f 48 + v * f 49,
    1 * f 46 + (-1) * f 48 + v * f 50, 1 * f 47 + (-1) * f 49 + ((-1) * v) * f 50,
    (-1) * f 55 + ((-1) * v) * f 56 + v * f 57, 1 * f 55 + ((-1) * v) * f 58 + v * f 59,
    1 * f 56 + (-1) * f 58 + v * f 60, 1 * f 57 + (-1) * f 59 + ((-1) * v) * f 60,
    v * f 31 + ((-1) * v) * f 32 + ((-1) * v) * f 51 + v * f 52, v * f 31 + ((-1) * v) * f 32 + ((-1) * v) * f 61 + v * f 62,
    v * f 31 + ((-1) * v) * f 32 + ((-1) * v) * f 65 + v * f 66, 1 * f 31 + ((-1) * v) * f 33 + (-1) * f 51 + v * f 53,
    1 * f 31 + ((-1) * v) * f 33 + (-1) * f 61 + v * f 63, 1 * f 31 + ((-1) * v) * f 33 + (-1) * f 65 + v * f 67,
    1 * f 32 + v * f 33 + (-1) * f 52 + ((-1) * v) * f 53, 1 * f 32 + v * f 33 + (-1) * f 62 + ((-1) * v) * f 63,
    1 * f 32 + v * f 33 + (-1) * f 66 + ((-1) * v) * f 67, (-1) * f 31 + ((-1) * v) * f 34 + 1 * f 51 + v * f 54,
    (-1) * f 31 + ((-1) * v) * f 34 + 1 * f 61 + v * f 64, (-1) * f 31 + ((-1) * v) * f 34 + 1 * f 65 + v * f 68,
    (-1) * f 32 + v * f 34 + 1 * f 52 + ((-1) * v) * f 54, (-1) * f 32 + v * f 34 + 1 * f 62 + ((-1) * v) * f 64,
    (-1) * f 32 + v * f 34 + 1 * f 66 + ((-1) * v) * f 68, (-1) * f 33 + 1 * f 34 + 1 * f 53 + (-1) * f 54,
    (-1) * f 33 + 1 * f 34 + 1 * f 63 + (-1) * f 64, (-1) * f 33 + 1 * f 34 + 1 * f 67 + (-1) * f 68]

/-- Cancelling a nonzero scalar in a sparse row. -/
theorem cancel_row {a x : K} (ha : a ≠ 0) (h : a * x = 0) : x = 0 :=
  (mul_eq_zero.mp h).resolve_left ha

/-- The fixed sparse quartic system has trivial kernel everywhere on the parameter torus.
Appendix A gives pivot product `1024 * u^17 * v^7` before row rescaling.
The replay clears denominators and cancels only nonzero monomials. -/
theorem quartic_rows_injective [CharZero K] {u v : K} (hu : u ≠ 0) (hv : v ≠ 0)
    (f : Fin 70 → K) (h : ∀ i, quarticRows u v f i = 0) : ∀ j, f j = 0 := by
  have r0 : ((-1) * u) * f 0 + (-1) * f 2 + u * f 4 = 0 := h 0
  have r1 : ((-1) * u) * f 5 + (-1) * f 9 + u * f 11 = 0 := h 1
  have r2 : ((-1) * u) * f 7 + (-1) * f 12 + u * f 14 = 0 := h 2
  have r3 : 1 * f 1 + ((-1) * u) * f 15 + (-1) * f 19 + u * f 21 = 0 := h 3
  have r4 : 1 * f 0 + (-1) * f 16 + u * f 18 = 0 := h 4
  have r5 : 1 * f 2 + ((-1) * u) * f 16 + u * f 23 = 0 := h 5
  have r6 : 1 * f 3 + ((-1) * u) * f 17 + (-1) * f 22 + u * f 24 = 0 := h 6
  have r7 : 1 * f 4 + ((-1) * u) * f 18 + (-1) * f 23 = 0 := h 7
  have r8 : 1 * f 5 + (-1) * f 25 + u * f 27 = 0 := h 8
  have r9 : 1 * f 9 + ((-1) * u) * f 25 + u * f 32 = 0 := h 9
  have r10 : 1 * f 10 + ((-1) * u) * f 26 + (-1) * f 31 + u * f 33 = 0 := h 10
  have r11 : 1 * f 11 + ((-1) * u) * f 27 + (-1) * f 32 = 0 := h 11
  have r12 : 1 * f 7 + (-1) * f 28 + u * f 30 = 0 := h 12
  have r13 : 1 * f 12 + ((-1) * u) * f 28 + u * f 34 = 0 := h 13
  have r14 : 1 * f 14 + ((-1) * u) * f 30 + (-1) * f 34 = 0 := h 14
  have r15 : ((-1) * u) * f 35 + (-1) * f 39 + u * f 41 = 0 := h 15
  have r16 : ((-1) * u) * f 37 + (-1) * f 42 + u * f 44 = 0 := h 16
  have r17 : ((-1) * u) * f 46 + (-1) * f 51 + u * f 53 = 0 := h 17
  have r18 : 1 * f 35 + (-1) * f 55 + u * f 57 = 0 := h 18
  have r19 : 1 * f 39 + ((-1) * u) * f 55 + u * f 62 = 0 := h 19
  have r20 : 1 * f 40 + ((-1) * u) * f 56 + (-1) * f 61 + u * f 63 = 0 := h 20
  have r21 : 1 * f 41 + ((-1) * u) * f 57 + (-1) * f 62 = 0 := h 21
  have r22 : 1 * f 37 + (-1) * f 58 + u * f 60 = 0 := h 22
  have r23 : 1 * f 42 + ((-1) * u) * f 58 + u * f 64 = 0 := h 23
  have r24 : 1 * f 44 + ((-1) * u) * f 60 + (-1) * f 64 = 0 := h 24
  have r25 : 1 * f 46 + (-1) * f 65 + u * f 67 = 0 := h 25
  have r26 : 1 * f 51 + ((-1) * u) * f 65 + u * f 69 = 0 := h 26
  have r28 : 1 * f 6 + ((-1) * u) * f 8 + (-1) * f 36 + u * f 38 = 0 := h 28
  have r29 : 1 * f 6 + ((-1) * u) * f 8 + (-1) * f 45 + u * f 47 = 0 := h 29
  have r30 : 1 * f 6 + ((-1) * u) * f 8 + (-1) * f 48 + u * f 50 = 0 := h 30
  have r31 : u * f 6 + ((-1) * u) * f 13 + ((-1) * u) * f 36 + u * f 43 = 0 := h 31
  have r34 : u * f 8 + 1 * f 13 + ((-1) * u) * f 38 + (-1) * f 43 = 0 := h 34
  have r37 : (-1) * f 6 + ((-1) * u) * f 29 + 1 * f 36 + u * f 59 = 0 := h 37
  have r46 : (-1) * f 0 + (-1) * f 3 + 1 * f 4 = 0 := h 46
  have r47 : 1 * f 1 + (-1) * f 5 + (-1) * f 10 + 1 * f 11 = 0 := h 47
  have r48 : 1 * f 0 + (-1) * f 7 + 1 * f 8 = 0 := h 48
  have r50 : 1 * f 3 + (-1) * f 7 + 1 * f 14 = 0 := h 50
  have r52 : (-1) * f 15 + (-1) * f 20 + 1 * f 21 = 0 := h 52
  have r53 : (-1) * f 16 + (-1) * f 22 + 1 * f 23 = 0 := h 53
  have r54 : 1 * f 15 + (-1) * f 26 + 1 * f 27 = 0 := h 54
  have r55 : 1 * f 19 + (-1) * f 25 + (-1) * f 31 + 1 * f 32 = 0 := h 55
  have r61 : (-1) * f 35 + (-1) * f 40 + 1 * f 41 = 0 := h 61
  have r62 : (-1) * f 36 + (-1) * f 42 + 1 * f 43 = 0 := h 62
  have r63 : 1 * f 35 + (-1) * f 46 + 1 * f 47 = 0 := h 63
  have r64 : 1 * f 39 + (-1) * f 45 + (-1) * f 51 + 1 * f 52 = 0 := h 64
  have r65 : 1 * f 40 + (-1) * f 46 + 1 * f 53 = 0 := h 65
  have r67 : 1 * f 36 + (-1) * f 48 + 1 * f 49 = 0 := h 67
  have r68 : 1 * f 42 + (-1) * f 48 + 1 * f 54 = 0 := h 68
  have r70 : (-1) * f 55 + (-1) * f 61 + 1 * f 62 = 0 := h 70
  have r71 : 1 * f 55 + (-1) * f 65 + 1 * f 66 = 0 := h 71
  have r74 : 1 * f 17 + (-1) * f 18 + (-1) * f 37 + 1 * f 38 = 0 := h 74
  have r75 : 1 * f 17 + (-1) * f 18 + (-1) * f 56 + 1 * f 57 = 0 := h 75
  have r76 : 1 * f 17 + (-1) * f 18 + (-1) * f 58 + 1 * f 59 = 0 := h 76
  have r77 : 1 * f 17 + (-1) * f 24 + (-1) * f 37 + 1 * f 44 = 0 := h 77
  have r78 : 1 * f 17 + (-1) * f 24 + (-1) * f 56 + 1 * f 63 = 0 := h 78
  have r79 : 1 * f 17 + (-1) * f 24 + (-1) * f 58 + 1 * f 64 = 0 := h 79
  have r83 : (-1) * f 17 + (-1) * f 30 + 1 * f 37 + 1 * f 50 = 0 := h 83
  have r84 : (-1) * f 17 + (-1) * f 30 + 1 * f 56 + 1 * f 67 = 0 := h 84
  have r85 : (-1) * f 17 + (-1) * f 30 + 1 * f 58 + 1 * f 68 = 0 := h 85
  have r92 : 1 * f 1 + (-1) * f 2 + ((-1) * v) * f 3 + v * f 4 = 0 := h 92
  have r93 : (-1) * f 9 + ((-1) * v) * f 10 + v * f 11 = 0 := h 93
  have r94 : 1 * f 5 + (-1) * f 6 + ((-1) * v) * f 7 + v * f 8 = 0 := h 94
  have r95 : 1 * f 9 + ((-1) * v) * f 12 + v * f 13 = 0 := h 95
  have r98 : (-1) * f 19 + ((-1) * v) * f 20 + v * f 21 = 0 := h 98
  have r101 : 1 * f 20 + (-1) * f 22 + v * f 24 = 0 := h 101
  have r107 : (-1) * f 39 + ((-1) * v) * f 40 + v * f 41 = 0 := h 107
  have r109 : 1 * f 39 + ((-1) * v) * f 42 + v * f 43 = 0 := h 109
  have r110 : 1 * f 40 + (-1) * f 42 + v * f 44 = 0 := h 110
  have r113 : 1 * f 45 + ((-1) * v) * f 48 + v * f 49 = 0 := h 113
  have r116 : (-1) * f 55 + ((-1) * v) * f 56 + v * f 57 = 0 := h 116
  have p0 := r0
  have r46_1 : 1 * f 2 + ((-1) * u) * f 3 = 0 := by linear_combination u * r46 - 1 * p0
  have r4_1 : (-1) * f 2 + u * f 4 + ((-1) * u) * f 16 + (u ^ 2) * f 18 = 0 := by linear_combination u * r4 - (-1) * p0
  have r48_1 : (-1) * f 2 + u * f 4 + ((-1) * u) * f 7 + u * f 8 = 0 := by linear_combination u * r48 - (-1) * p0
  have p1 := r46_1
  have r5_1 : 1 * f 3 + (-1) * f 16 + 1 * f 23 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r5 - 1 * p1
  have r4_2 : (-1) * f 3 + 1 * f 4 + (-1) * f 16 + u * f 18 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r4_1 - (-1) * p1
  have r48_2 : (-1) * f 3 + 1 * f 4 + (-1) * f 7 + 1 * f 8 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r48_1 - (-1) * p1
  have r92_1 : 1 * f 1 + (((-1) * u) + ((-1) * v)) * f 3 + v * f 4 = 0 := by linear_combination 1 * r92 - (-1) * p1
  have p2 := r1
  have r8_1 : (-1) * f 9 + u * f 11 + ((-1) * u) * f 25 + (u ^ 2) * f 27 = 0 := by linear_combination u * r8 - (-1) * p2
  have r47_1 : u * f 1 + 1 * f 9 + ((-1) * u) * f 10 = 0 := by linear_combination u * r47 - 1 * p2
  have r94_1 : ((-1) * u) * f 6 + ((-1) * u * v) * f 7 + (u * v) * f 8 + (-1) * f 9 + u * f 11 = 0 := by linear_combination u * r94 - (-1) * p2
  have p3 := r2
  have r50_1 : u * f 3 + 1 * f 12 = 0 := by linear_combination u * r50 - 1 * p3
  have r12_1 : (-1) * f 12 + u * f 14 + ((-1) * u) * f 28 + (u ^ 2) * f 30 = 0 := by linear_combination u * r12 - (-1) * p3
  have r48_3 : ((-1) * u) * f 3 + u * f 4 + u * f 8 + 1 * f 12 + ((-1) * u) * f 14 = 0 := by linear_combination u * r48_2 - 1 * p3
  have r94_2 : ((-1) * u) * f 6 + (u * v) * f 8 + (-1) * f 9 + u * f 11 + v * f 12 + ((-1) * u * v) * f 14 = 0 := by linear_combination 1 * r94_1 - v * p3
  have p4 := r50_1
  have r5_2 : (-1) * f 12 + ((-1) * u) * f 16 + u * f 23 = 0 := by linear_combination u * r5_1 - 1 * p4
  have r4_3 : u * f 4 + 1 * f 12 + ((-1) * u) * f 16 + (u ^ 2) * f 18 = 0 := by linear_combination u * r4_2 - (-1) * p4
  have r6_1 : (-1) * f 12 + ((-1) * (u ^ 2)) * f 17 + ((-1) * u) * f 22 + (u ^ 2) * f 24 = 0 := by linear_combination u * r6 - 1 * p4
  have r48_4 : u * f 4 + u * f 8 + 2 * f 12 + ((-1) * u) * f 14 = 0 := by linear_combination 1 * r48_3 - (-1) * p4
  have r92_2 : u * f 1 + (u * v) * f 4 + (u + v) * f 12 = 0 := by linear_combination u * r92_1 - (((-1) * u) + ((-1) * v)) * p4
  have p5 := r5_2
  have r4_4 : 1 * f 4 + (-2) * f 16 + u * f 18 + 1 * f 23 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r4_3 - (-1) * p5
  have r6_2 : 1 * f 16 + ((-1) * u) * f 17 + (-1) * f 22 + (-1) * f 23 + u * f 24 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r6_1 - 1 * p5
  have r13_1 : (-1) * f 16 + 1 * f 23 + (-1) * f 28 + 1 * f 34 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r13 - (-1) * p5
  have r12_2 : 1 * f 14 + 1 * f 16 + (-1) * f 23 + (-1) * f 28 + u * f 30 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r12_1 - 1 * p5
  have r95_1 : 1 * f 9 + v * f 13 + (u * v) * f 16 + ((-1) * u * v) * f 23 = 0 := by linear_combination 1 * r95 - v * p5
  have r48_5 : 1 * f 4 + 1 * f 8 + (-1) * f 14 + (-2) * f 16 + 2 * f 23 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r48_4 - (-2) * p5
  have r92_3 : 1 * f 1 + v * f 4 + (((-1) * u) + ((-1) * v)) * f 16 + (u + v) * f 23 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r92_2 - (((-1) * u) + ((-1) * v)) * p5
  have r94_3 : ((-1) * u) * f 6 + (u * v) * f 8 + (-1) * f 9 + u * f 11 + ((-1) * u * v) * f 14 + ((-1) * u * v) * f 16 + (u * v) * f 23 = 0 := by linear_combination 1 * r94_2 - ((-1) * v) * p5
  have p6 := r7
  have r4_5 : (-1) * f 16 + u * f 18 + 1 * f 23 = 0 := by apply cancel_row (a := 2) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r4_4 - 1 * p6
  have r48_6 : 1 * f 8 + (-1) * f 14 + (-2) * f 16 + u * f 18 + 3 * f 23 = 0 := by linear_combination 1 * r48_5 - 1 * p6
  have r92_4 : 1 * f 1 + (((-1) * u) + ((-1) * v)) * f 16 + (u * v) * f 18 + (u + (2 * v)) * f 23 = 0 := by linear_combination 1 * r92_3 - v * p6
  have p7 := r4_5
  have r53_1 : ((-1) * u) * f 18 + (-1) * f 22 = 0 := by linear_combination 1 * r53 - 1 * p7
  have r6_3 : ((-1) * u) * f 17 + u * f 18 + (-1) * f 22 + u * f 24 = 0 := by linear_combination 1 * r6_2 - (-1) * p7
  have r13_2 : ((-1) * u) * f 18 + (-1) * f 28 + 1 * f 34 = 0 := by linear_combination 1 * r13_1 - 1 * p7
  have r12_3 : 1 * f 14 + u * f 18 + (-1) * f 28 + u * f 30 = 0 := by linear_combination 1 * r12_2 - (-1) * p7
  have r95_2 : 1 * f 9 + v * f 13 + (v * (u ^ 2)) * f 18 = 0 := by linear_combination 1 * r95_1 - ((-1) * u * v) * p7
  have r48_7 : 1 * f 8 + (-1) * f 14 + ((-1) * u) * f 18 + 1 * f 23 = 0 := by linear_combination 1 * r48_6 - 2 * p7
  have r92_5 : 1 * f 1 + ((-1) * (u ^ 2)) * f 18 + v * f 23 = 0 := by linear_combination 1 * r92_4 - (u + v) * p7
  have r94_4 : ((-1) * u) * f 6 + (u * v) * f 8 + (-1) * f 9 + u * f 11 + ((-1) * u * v) * f 14 + ((-1) * v * (u ^ 2)) * f 18 = 0 := by linear_combination 1 * r94_3 - (u * v) * p7
  have p8 := r53_1
  have r6_4 : ((-1) * u) * f 17 + (-2) * f 22 + u * f 24 = 0 := by linear_combination 1 * r6_3 - (-1) * p8
  have r13_3 : 1 * f 22 + (-1) * f 28 + 1 * f 34 = 0 := by linear_combination 1 * r13_2 - 1 * p8
  have r12_4 : 1 * f 14 + (-1) * f 22 + (-1) * f 28 + u * f 30 = 0 := by linear_combination 1 * r12_3 - (-1) * p8
  have r75_1 : u * f 17 + 1 * f 22 + ((-1) * u) * f 56 + u * f 57 = 0 := by linear_combination u * r75 - 1 * p8
  have r74_1 : u * f 17 + 1 * f 22 + ((-1) * u) * f 37 + u * f 38 = 0 := by linear_combination u * r74 - 1 * p8
  have r76_1 : u * f 17 + 1 * f 22 + ((-1) * u) * f 58 + u * f 59 = 0 := by linear_combination u * r76 - 1 * p8
  have r95_3 : 1 * f 9 + v * f 13 + ((-1) * u * v) * f 22 = 0 := by linear_combination 1 * r95_2 - ((-1) * u * v) * p8
  have r48_8 : 1 * f 8 + (-1) * f 14 + 1 * f 22 + 1 * f 23 = 0 := by linear_combination 1 * r48_7 - 1 * p8
  have r92_6 : 1 * f 1 + u * f 22 + v * f 23 = 0 := by linear_combination 1 * r92_5 - u * p8
  have r94_5 : ((-1) * u) * f 6 + (u * v) * f 8 + (-1) * f 9 + u * f 11 + ((-1) * u * v) * f 14 + (u * v) * f 22 = 0 := by linear_combination 1 * r94_4 - (u * v) * p8
  have p9 := r6_4
  have r77_1 : (-2) * f 22 + ((-1) * u) * f 37 + u * f 44 = 0 := by linear_combination u * r77 - (-1) * p9
  have r78_1 : (-2) * f 22 + ((-1) * u) * f 56 + u * f 63 = 0 := by linear_combination u * r78 - (-1) * p9
  have r75_2 : (-1) * f 22 + u * f 24 + ((-1) * u) * f 56 + u * f 57 = 0 := by linear_combination 1 * r75_1 - (-1) * p9
  have r84_1 : 2 * f 22 + ((-1) * u) * f 24 + ((-1) * u) * f 30 + u * f 56 + u * f 67 = 0 := by linear_combination u * r84 - 1 * p9
  have r74_2 : (-1) * f 22 + u * f 24 + ((-1) * u) * f 37 + u * f 38 = 0 := by linear_combination 1 * r74_1 - (-1) * p9
  have r83_1 : 2 * f 22 + ((-1) * u) * f 24 + ((-1) * u) * f 30 + u * f 37 + u * f 50 = 0 := by linear_combination u * r83 - 1 * p9
  have r79_1 : (-2) * f 22 + ((-1) * u) * f 58 + u * f 64 = 0 := by linear_combination u * r79 - (-1) * p9
  have r76_2 : (-1) * f 22 + u * f 24 + ((-1) * u) * f 58 + u * f 59 = 0 := by linear_combination 1 * r76_1 - (-1) * p9
  have r85_1 : 2 * f 22 + ((-1) * u) * f 24 + ((-1) * u) * f 30 + u * f 58 + u * f 68 = 0 := by linear_combination u * r85 - 1 * p9
  have p10 := r9
  have r8_2 : 1 * f 11 + (-2) * f 25 + u * f 27 + 1 * f 32 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r8_1 - (-1) * p10
  have r95_4 : v * f 13 + ((-1) * u * v) * f 22 + u * f 25 + ((-1) * u) * f 32 = 0 := by linear_combination 1 * r95_3 - 1 * p10
  have r47_2 : 1 * f 1 + (-1) * f 10 + 1 * f 25 + (-1) * f 32 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r47_1 - 1 * p10
  have r93_1 : ((-1) * v) * f 10 + v * f 11 + ((-1) * u) * f 25 + u * f 32 = 0 := by linear_combination 1 * r93 - (-1) * p10
  have r94_6 : (-1) * f 6 + v * f 8 + 1 * f 11 + ((-1) * v) * f 14 + v * f 22 + (-1) * f 25 + 1 * f 32 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r94_5 - (-1) * p10
  have p11 := r11
  have r8_3 : (-1) * f 25 + u * f 27 + 1 * f 32 = 0 := by apply cancel_row (a := 2) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r8_2 - 1 * p11
  have r93_2 : ((-1) * v) * f 10 + ((-1) * u) * f 25 + (u * v) * f 27 + (u + v) * f 32 = 0 := by linear_combination 1 * r93_1 - v * p11
  have r94_7 : (-1) * f 6 + v * f 8 + ((-1) * v) * f 14 + v * f 22 + (-1) * f 25 + u * f 27 + 2 * f 32 = 0 := by linear_combination 1 * r94_6 - 1 * p11
  have p12 := r8_3
  have r95_5 : v * f 13 + ((-1) * u * v) * f 22 + (u ^ 2) * f 27 = 0 := by linear_combination 1 * r95_4 - ((-1) * u) * p12
  have r47_3 : 1 * f 1 + (-1) * f 10 + u * f 27 = 0 := by linear_combination 1 * r47_2 - (-1) * p12
  have r55_1 : 1 * f 19 + ((-1) * u) * f 27 + (-1) * f 31 = 0 := by linear_combination 1 * r55 - 1 * p12
  have r93_3 : ((-1) * v) * f 10 + (((-1) * (u ^ 2)) + (u * v)) * f 27 + v * f 32 = 0 := by linear_combination 1 * r93_2 - u * p12
  have r94_8 : (-1) * f 6 + v * f 8 + ((-1) * v) * f 14 + v * f 22 + 1 * f 32 = 0 := by linear_combination 1 * r94_7 - 1 * p12
  have p13 := r13_3
  have r12_5 : 1 * f 14 + (-2) * f 28 + u * f 30 + 1 * f 34 = 0 := by linear_combination 1 * r12_4 - (-1) * p13
  have r77_2 : (-2) * f 28 + 2 * f 34 + ((-1) * u) * f 37 + u * f 44 = 0 := by linear_combination 1 * r77_1 - (-2) * p13
  have r78_2 : (-2) * f 28 + 2 * f 34 + ((-1) * u) * f 56 + u * f 63 = 0 := by linear_combination 1 * r78_1 - (-2) * p13
  have r75_3 : u * f 24 + (-1) * f 28 + 1 * f 34 + ((-1) * u) * f 56 + u * f 57 = 0 := by linear_combination 1 * r75_2 - (-1) * p13
  have r84_2 : ((-1) * u) * f 24 + 2 * f 28 + ((-1) * u) * f 30 + (-2) * f 34 + u * f 56 + u * f 67 = 0 := by linear_combination 1 * r84_1 - 2 * p13
  have r101_1 : 1 * f 20 + v * f 24 + (-1) * f 28 + 1 * f 34 = 0 := by linear_combination 1 * r101 - (-1) * p13
  have r74_3 : u * f 24 + (-1) * f 28 + 1 * f 34 + ((-1) * u) * f 37 + u * f 38 = 0 := by linear_combination 1 * r74_2 - (-1) * p13
  have r83_2 : ((-1) * u) * f 24 + 2 * f 28 + ((-1) * u) * f 30 + (-2) * f 34 + u * f 37 + u * f 50 = 0 := by linear_combination 1 * r83_1 - 2 * p13
  have r79_2 : (-2) * f 28 + 2 * f 34 + ((-1) * u) * f 58 + u * f 64 = 0 := by linear_combination 1 * r79_1 - (-2) * p13
  have r76_3 : u * f 24 + (-1) * f 28 + 1 * f 34 + ((-1) * u) * f 58 + u * f 59 = 0 := by linear_combination 1 * r76_2 - (-1) * p13
  have r85_2 : ((-1) * u) * f 24 + 2 * f 28 + ((-1) * u) * f 30 + (-2) * f 34 + u * f 58 + u * f 68 = 0 := by linear_combination 1 * r85_1 - 2 * p13
  have r95_6 : v * f 13 + (u ^ 2) * f 27 + ((-1) * u * v) * f 28 + (u * v) * f 34 = 0 := by linear_combination 1 * r95_5 - ((-1) * u * v) * p13
  have r48_9 : 1 * f 8 + (-1) * f 14 + 1 * f 23 + 1 * f 28 + (-1) * f 34 = 0 := by linear_combination 1 * r48_8 - 1 * p13
  have r92_7 : 1 * f 1 + v * f 23 + u * f 28 + ((-1) * u) * f 34 = 0 := by linear_combination 1 * r92_6 - u * p13
  have r94_9 : (-1) * f 6 + v * f 8 + ((-1) * v) * f 14 + v * f 28 + 1 * f 32 + ((-1) * v) * f 34 = 0 := by linear_combination 1 * r94_8 - v * p13
  have p14 := r14
  have r12_6 : (-1) * f 28 + u * f 30 + 1 * f 34 = 0 := by apply cancel_row (a := 2) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r12_5 - 1 * p14
  have r48_10 : 1 * f 8 + 1 * f 23 + 1 * f 28 + ((-1) * u) * f 30 + (-2) * f 34 = 0 := by linear_combination 1 * r48_9 - (-1) * p14
  have r94_10 : (-1) * f 6 + v * f 8 + v * f 28 + ((-1) * u * v) * f 30 + 1 * f 32 + ((-2) * v) * f 34 = 0 := by linear_combination 1 * r94_9 - ((-1) * v) * p14
  have p15 := r12_6
  have r77_3 : (-2) * f 30 + (-1) * f 37 + 1 * f 44 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r77_2 - 2 * p15
  have r78_3 : (-2) * f 30 + (-1) * f 56 + 1 * f 63 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r78_2 - 2 * p15
  have r75_4 : 1 * f 24 + (-1) * f 30 + (-1) * f 56 + 1 * f 57 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r75_3 - 1 * p15
  have r84_3 : (-1) * f 24 + 1 * f 30 + 1 * f 56 + 1 * f 67 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r84_2 - (-2) * p15
  have r101_2 : 1 * f 20 + v * f 24 + ((-1) * u) * f 30 = 0 := by linear_combination 1 * r101_1 - 1 * p15
  have r74_4 : 1 * f 24 + (-1) * f 30 + (-1) * f 37 + 1 * f 38 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r74_3 - 1 * p15
  have r83_3 : (-1) * f 24 + 1 * f 30 + 1 * f 37 + 1 * f 50 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r83_2 - (-2) * p15
  have r79_3 : (-2) * f 30 + (-1) * f 58 + 1 * f 64 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r79_2 - 2 * p15
  have r76_4 : 1 * f 24 + (-1) * f 30 + (-1) * f 58 + 1 * f 59 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r76_3 - 1 * p15
  have r85_3 : (-1) * f 24 + 1 * f 30 + 1 * f 58 + 1 * f 68 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r85_2 - (-2) * p15
  have r95_7 : v * f 13 + (u ^ 2) * f 27 + ((-1) * v * (u ^ 2)) * f 30 = 0 := by linear_combination 1 * r95_6 - (u * v) * p15
  have r48_11 : 1 * f 8 + 1 * f 23 + (-1) * f 34 = 0 := by linear_combination 1 * r48_10 - (-1) * p15
  have r92_8 : 1 * f 1 + v * f 23 + (u ^ 2) * f 30 = 0 := by linear_combination 1 * r92_7 - ((-1) * u) * p15
  have r94_11 : (-1) * f 6 + v * f 8 + 1 * f 32 + ((-1) * v) * f 34 = 0 := by linear_combination 1 * r94_10 - ((-1) * v) * p15
  have p16 := r15
  have r61_1 : 1 * f 39 + ((-1) * u) * f 40 = 0 := by linear_combination u * r61 - 1 * p16
  have r18_1 : (-1) * f 39 + u * f 41 + ((-1) * u) * f 55 + (u ^ 2) * f 57 = 0 := by linear_combination u * r18 - (-1) * p16
  have r63_1 : (-1) * f 39 + u * f 41 + ((-1) * u) * f 46 + u * f 47 = 0 := by linear_combination u * r63 - (-1) * p16
  have p17 := r61_1
  have r107_1 : (((-1) * u) + ((-1) * v)) * f 40 + v * f 41 = 0 := by linear_combination 1 * r107 - (-1) * p17
  have r18_2 : (-1) * f 40 + 1 * f 41 + (-1) * f 55 + u * f 57 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r18_1 - (-1) * p17
  have r19_1 : 1 * f 40 + (-1) * f 55 + 1 * f 62 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r19 - 1 * p17
  have r109_1 : u * f 40 + ((-1) * v) * f 42 + v * f 43 = 0 := by linear_combination 1 * r109 - 1 * p17
  have r63_2 : (-1) * f 40 + 1 * f 41 + (-1) * f 46 + 1 * f 47 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r63_1 - (-1) * p17
  have r64_1 : u * f 40 + (-1) * f 45 + (-1) * f 51 + 1 * f 52 = 0 := by linear_combination 1 * r64 - 1 * p17
  have p18 := r107_1
  have r18_3 : u * f 40 + ((-1) * v) * f 55 + (u * v) * f 57 = 0 := by linear_combination v * r18_2 - 1 * p18
  have r21_1 : (u + v) * f 40 + ((-1) * u * v) * f 57 + ((-1) * v) * f 62 = 0 := by linear_combination v * r21 - 1 * p18
  have r63_3 : u * f 40 + ((-1) * v) * f 46 + v * f 47 = 0 := by linear_combination v * r63_2 - 1 * p18
  have p19 := r16
  have r77_4 : ((-2) * u) * f 30 + 1 * f 42 = 0 := by linear_combination u * r77_3 - 1 * p19
  have r74_5 : u * f 24 + ((-1) * u) * f 30 + u * f 38 + 1 * f 42 + ((-1) * u) * f 44 = 0 := by linear_combination u * r74_4 - 1 * p19
  have r83_4 : ((-1) * u) * f 24 + u * f 30 + (-1) * f 42 + u * f 44 + u * f 50 = 0 := by linear_combination u * r83_3 - (-1) * p19
  have r22_1 : (-1) * f 42 + u * f 44 + ((-1) * u) * f 58 + (u ^ 2) * f 60 = 0 := by linear_combination u * r22 - (-1) * p19
  have p20 := r77_4
  have r78_4 : (-1) * f 42 + ((-1) * u) * f 56 + u * f 63 = 0 := by linear_combination u * r78_3 - 1 * p20
  have r75_5 : (2 * u) * f 24 + (-1) * f 42 + ((-2) * u) * f 56 + (2 * u) * f 57 = 0 := by linear_combination (2 * u) * r75_4 - 1 * p20
  have r84_4 : ((-2) * u) * f 24 + 1 * f 42 + (2 * u) * f 56 + (2 * u) * f 67 = 0 := by linear_combination (2 * u) * r84_3 - (-1) * p20
  have r101_3 : 2 * f 20 + (2 * v) * f 24 + (-1) * f 42 = 0 := by linear_combination 2 * r101_2 - 1 * p20
  have r74_6 : (2 * u) * f 24 + (2 * u) * f 38 + 1 * f 42 + ((-2) * u) * f 44 = 0 := by linear_combination 2 * r74_5 - 1 * p20
  have r83_5 : ((-2) * u) * f 24 + (-1) * f 42 + (2 * u) * f 44 + (2 * u) * f 50 = 0 := by linear_combination 2 * r83_4 - (-1) * p20
  have r79_4 : (-1) * f 42 + ((-1) * u) * f 58 + u * f 64 = 0 := by linear_combination u * r79_3 - 1 * p20
  have r76_5 : (2 * u) * f 24 + (-1) * f 42 + ((-2) * u) * f 58 + (2 * u) * f 59 = 0 := by linear_combination (2 * u) * r76_4 - 1 * p20
  have r85_4 : ((-2) * u) * f 24 + 1 * f 42 + (2 * u) * f 58 + (2 * u) * f 68 = 0 := by linear_combination (2 * u) * r85_3 - (-1) * p20
  have r95_8 : (2 * v) * f 13 + (2 * (u ^ 2)) * f 27 + ((-1) * u * v) * f 42 = 0 := by linear_combination 2 * r95_7 - (u * v) * p20
  have r92_9 : 2 * f 1 + (2 * v) * f 23 + u * f 42 = 0 := by linear_combination 2 * r92_8 - ((-1) * u) * p20
  have p21 := r17
  have r65_1 : u * f 40 + 1 * f 51 = 0 := by linear_combination u * r65 - 1 * p21
  have r25_1 : (-1) * f 51 + u * f 53 + ((-1) * u) * f 65 + (u ^ 2) * f 67 = 0 := by linear_combination u * r25 - (-1) * p21
  have r63_4 : (u ^ 2) * f 40 + (u * v) * f 47 + v * f 51 + ((-1) * u * v) * f 53 = 0 := by linear_combination u * r63_3 - v * p21
  have p22 := r65_1
  have r18_4 : (-1) * f 51 + ((-1) * v) * f 55 + (u * v) * f 57 = 0 := by linear_combination 1 * r18_3 - 1 * p22
  have r19_2 : (-1) * f 51 + ((-1) * u) * f 55 + u * f 62 = 0 := by linear_combination u * r19_1 - 1 * p22
  have r21_2 : (((-1) * u) + ((-1) * v)) * f 51 + ((-1) * v * (u ^ 2)) * f 57 + ((-1) * u * v) * f 62 = 0 := by linear_combination u * r21_1 - (u + v) * p22
  have r20_1 : (-1) * f 51 + ((-1) * (u ^ 2)) * f 56 + ((-1) * u) * f 61 + (u ^ 2) * f 63 = 0 := by linear_combination u * r20 - 1 * p22
  have r109_2 : ((-1) * v) * f 42 + v * f 43 + (-1) * f 51 = 0 := by linear_combination 1 * r109_1 - 1 * p22
  have r110_1 : ((-1) * u) * f 42 + (u * v) * f 44 + (-1) * f 51 = 0 := by linear_combination u * r110 - 1 * p22
  have r63_5 : (u * v) * f 47 + (v + ((-1) * u)) * f 51 + ((-1) * u * v) * f 53 = 0 := by linear_combination 1 * r63_4 - u * p22
  have r64_2 : (-1) * f 45 + (-2) * f 51 + 1 * f 52 = 0 := by linear_combination 1 * r64_1 - 1 * p22
  have p23 := r18_4
  have r19_3 : (v + ((-1) * u)) * f 55 + ((-1) * u * v) * f 57 + u * f 62 = 0 := by linear_combination 1 * r19_2 - 1 * p23
  have r21_3 : (u + v) * f 55 + (((-2) * (u ^ 2)) + ((-1) * u * v)) * f 57 + ((-1) * u) * f 62 = 0 := by apply cancel_row (a := v) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r21_2 - (u + v) * p23
  have r20_2 : v * f 55 + ((-1) * (u ^ 2)) * f 56 + ((-1) * u * v) * f 57 + ((-1) * u) * f 61 + (u ^ 2) * f 63 = 0 := by linear_combination 1 * r20_1 - 1 * p23
  have r25_2 : u * f 53 + v * f 55 + ((-1) * u * v) * f 57 + ((-1) * u) * f 65 + (u ^ 2) * f 67 = 0 := by linear_combination 1 * r25_1 - 1 * p23
  have r109_3 : (-1) * f 42 + 1 * f 43 + 1 * f 55 + ((-1) * u) * f 57 = 0 := by apply cancel_row (a := v) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r109_2 - 1 * p23
  have r110_2 : ((-1) * u) * f 42 + (u * v) * f 44 + v * f 55 + ((-1) * u * v) * f 57 = 0 := by linear_combination 1 * r110_1 - 1 * p23
  have r26_1 : ((-1) * v) * f 55 + (u * v) * f 57 + ((-1) * u) * f 65 + u * f 69 = 0 := by linear_combination 1 * r26 - (-1) * p23
  have r63_6 : u * f 47 + ((-1) * u) * f 53 + (u + ((-1) * v)) * f 55 + (((-1) * (u ^ 2)) + (u * v)) * f 57 = 0 := by apply cancel_row (a := v) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r63_5 - (u + ((-1) * v)) * p23
  have r64_3 : (-1) * f 45 + 1 * f 52 + (2 * v) * f 55 + ((-2) * u * v) * f 57 = 0 := by linear_combination 1 * r64_2 - 2 * p23
  have p24 := r19_3
  have r21_4 : u * f 55 + (((-1) * u) + ((-1) * v)) * f 62 = 0 := by apply cancel_row (a := (2 * u)) (by norm_num [mul_eq_zero, hu, hv]); linear_combination v * r21_3 - (v + (2 * u)) * p24
  have r116_1 : (v + ((-2) * u)) * f 55 + ((-1) * u * v) * f 56 + u * f 62 = 0 := by linear_combination u * r116 - (-1) * p24
  have r20_3 : 1 * f 55 + ((-1) * u) * f 56 + (-1) * f 61 + (-1) * f 62 + u * f 63 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r20_2 - 1 * p24
  have r75_6 : (2 * u * v) * f 24 + ((-1) * v) * f 42 + (((-2) * u) + (2 * v)) * f 55 + ((-2) * u * v) * f 56 + (2 * u) * f 62 = 0 := by linear_combination v * r75_5 - (-2) * p24
  have r25_3 : 1 * f 53 + 1 * f 55 + (-1) * f 62 + (-1) * f 65 + u * f 67 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r25_2 - 1 * p24
  have r109_4 : ((-1) * v) * f 42 + v * f 43 + u * f 55 + ((-1) * u) * f 62 = 0 := by linear_combination v * r109_3 - 1 * p24
  have r110_3 : (-1) * f 42 + v * f 44 + 1 * f 55 + (-1) * f 62 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r110_2 - 1 * p24
  have r26_2 : (-1) * f 55 + 1 * f 62 + (-1) * f 65 + 1 * f 69 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r26_1 - (-1) * p24
  have r63_7 : v * f 47 + ((-1) * v) * f 53 + (u + ((-1) * v)) * f 55 + (v + ((-1) * u)) * f 62 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination v * r63_6 - (u + ((-1) * v)) * p24
  have r64_4 : (-1) * f 45 + 1 * f 52 + (2 * u) * f 55 + ((-2) * u) * f 62 = 0 := by linear_combination 1 * r64_3 - 2 * p24
  have p25 := r21_4
  have r70_1 : ((-1) * u) * f 61 + ((-1) * v) * f 62 = 0 := by linear_combination u * r70 - (-1) * p25
  have r116_2 : ((-1) * v * (u ^ 2)) * f 56 + ((v ^ 2) + ((-1) * (u ^ 2)) + ((-1) * u * v)) * f 62 = 0 := by linear_combination u * r116_1 - (v + ((-2) * u)) * p25
  have r20_4 : ((-1) * (u ^ 2)) * f 56 + ((-1) * u) * f 61 + v * f 62 + (u ^ 2) * f 63 = 0 := by linear_combination u * r20_3 - 1 * p25
  have r75_7 : (2 * (u ^ 2)) * f 24 + ((-1) * u) * f 42 + ((-2) * (u ^ 2)) * f 56 + (2 * v) * f 62 = 0 := by apply cancel_row (a := v) (by norm_num [mul_eq_zero, hu, hv]); linear_combination u * r75_6 - (((-2) * u) + (2 * v)) * p25
  have r25_4 : u * f 53 + v * f 62 + ((-1) * u) * f 65 + (u ^ 2) * f 67 = 0 := by linear_combination u * r25_3 - 1 * p25
  have r109_5 : (-1) * f 42 + 1 * f 43 + 1 * f 62 = 0 := by apply cancel_row (a := v) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r109_4 - 1 * p25
  have r110_4 : ((-1) * u) * f 42 + (u * v) * f 44 + v * f 62 = 0 := by linear_combination u * r110_3 - 1 * p25
  have r26_3 : ((-1) * v) * f 62 + ((-1) * u) * f 65 + u * f 69 = 0 := by linear_combination u * r26_2 - (-1) * p25
  have r63_8 : u * f 47 + ((-1) * u) * f 53 + (u + ((-1) * v)) * f 62 = 0 := by apply cancel_row (a := v) (by norm_num [mul_eq_zero, hu, hv]); linear_combination u * r63_7 - (u + ((-1) * v)) * p25
  have r64_5 : (-1) * f 45 + 1 * f 52 + (2 * v) * f 62 = 0 := by linear_combination 1 * r64_4 - 2 * p25
  have r71_1 : (u + v) * f 62 + ((-1) * u) * f 65 + u * f 66 = 0 := by linear_combination u * r71 - 1 * p25
  have p26 := r70_1
  have r20_5 : ((-1) * (u ^ 2)) * f 56 + (2 * v) * f 62 + (u ^ 2) * f 63 = 0 := by linear_combination 1 * r20_4 - 1 * p26
  have p27 := r116_2
  have r20_6 : ((u ^ 2) + (v ^ 2) + (u * v)) * f 62 + (v * (u ^ 2)) * f 63 = 0 := by linear_combination v * r20_5 - 1 * p27
  have r78_5 : ((-1) * u * v) * f 42 + ((u ^ 2) + ((-1) * (v ^ 2)) + (u * v)) * f 62 + (v * (u ^ 2)) * f 63 = 0 := by linear_combination (u * v) * r78_4 - 1 * p27
  have r75_8 : (2 * u * v) * f 24 + ((-1) * v) * f 42 + ((2 * u) + (2 * v)) * f 62 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination v * r75_7 - 2 * p27
  have r84_5 : ((-2) * v * (u ^ 2)) * f 24 + (u * v) * f 42 + (((-2) * (u ^ 2)) + (2 * (v ^ 2)) + ((-2) * u * v)) * f 62 + (2 * v * (u ^ 2)) * f 67 = 0 := by linear_combination (u * v) * r84_4 - (-2) * p27
  have p28 := r20_6
  have r78_6 : ((-1) * u) * f 42 + ((-2) * v) * f 62 = 0 := by apply cancel_row (a := v) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r78_5 - 1 * p28
  have p29 := r78_6
  have r75_9 : (v * (u ^ 2)) * f 24 + ((u ^ 2) + (v ^ 2) + (u * v)) * f 62 = 0 := by apply cancel_row (a := 2) (by norm_num [mul_eq_zero, hu, hv]); linear_combination u * r75_8 - v * p29
  have r84_6 : ((-1) * u * v) * f 24 + (((-1) * u) + ((-1) * v)) * f 62 + (u * v) * f 67 = 0 := by apply cancel_row (a := (2 * u)) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r84_5 - ((-1) * v) * p29
  have r101_4 : u * f 20 + (u * v) * f 24 + v * f 62 = 0 := by apply cancel_row (a := 2) (by norm_num [mul_eq_zero, hu, hv]); linear_combination u * r101_3 - 1 * p29
  have r109_6 : u * f 43 + (u + (2 * v)) * f 62 = 0 := by linear_combination u * r109_5 - 1 * p29
  have r62_1 : ((-1) * u) * f 36 + u * f 43 + (2 * v) * f 62 = 0 := by linear_combination u * r62 - 1 * p29
  have r110_5 : u * f 44 + 3 * f 62 = 0 := by apply cancel_row (a := v) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r110_4 - 1 * p29
  have r74_7 : (u ^ 2) * f 24 + (u ^ 2) * f 38 + ((-1) * (u ^ 2)) * f 44 + ((-1) * v) * f 62 = 0 := by apply cancel_row (a := 2) (by norm_num [mul_eq_zero, hu, hv]); linear_combination u * r74_6 - (-1) * p29
  have r83_6 : ((-1) * (u ^ 2)) * f 24 + (u ^ 2) * f 44 + (u ^ 2) * f 50 + v * f 62 = 0 := by apply cancel_row (a := 2) (by norm_num [mul_eq_zero, hu, hv]); linear_combination u * r83_5 - 1 * p29
  have r22_2 : (u ^ 2) * f 44 + ((-1) * (u ^ 2)) * f 58 + (u ^ 3) * f 60 + (2 * v) * f 62 = 0 := by linear_combination u * r22_1 - 1 * p29
  have r23_1 : ((-1) * (u ^ 2)) * f 58 + ((-2) * v) * f 62 + (u ^ 2) * f 64 = 0 := by linear_combination u * r23 - (-1) * p29
  have r79_5 : ((-1) * (u ^ 2)) * f 58 + (2 * v) * f 62 + (u ^ 2) * f 64 = 0 := by linear_combination u * r79_4 - 1 * p29
  have r76_6 : (u ^ 2) * f 24 + ((-1) * (u ^ 2)) * f 58 + (u ^ 2) * f 59 + v * f 62 = 0 := by apply cancel_row (a := 2) (by norm_num [mul_eq_zero, hu, hv]); linear_combination u * r76_5 - 1 * p29
  have r85_5 : ((-1) * (u ^ 2)) * f 24 + (u ^ 2) * f 58 + ((-1) * v) * f 62 + (u ^ 2) * f 68 = 0 := by apply cancel_row (a := 2) (by norm_num [mul_eq_zero, hu, hv]); linear_combination u * r85_4 - (-1) * p29
  have r68_1 : ((-1) * u) * f 48 + u * f 54 + ((-2) * v) * f 62 = 0 := by linear_combination u * r68 - (-1) * p29
  have r95_9 : v * f 13 + (u ^ 2) * f 27 + (v ^ 2) * f 62 = 0 := by apply cancel_row (a := 2) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r95_8 - v * p29
  have r92_10 : 1 * f 1 + v * f 23 + ((-1) * v) * f 62 = 0 := by apply cancel_row (a := 2) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r92_9 - (-1) * p29
  have p30 := r75_9
  have r84_7 : v * f 62 + (u ^ 2) * f 67 = 0 := by apply cancel_row (a := v) (by norm_num [mul_eq_zero, hu, hv]); linear_combination u * r84_6 - (-1) * p30
  have r101_5 : (u ^ 2) * f 20 + (((-1) * (u ^ 2)) + ((-1) * (v ^ 2))) * f 62 = 0 := by linear_combination u * r101_4 - 1 * p30
  have r74_8 : (v * (u ^ 2)) * f 38 + ((-1) * v * (u ^ 2)) * f 44 + (((-1) * (u ^ 2)) + ((-2) * (v ^ 2)) + ((-1) * u * v)) * f 62 = 0 := by linear_combination v * r74_7 - 1 * p30
  have r83_7 : (v * (u ^ 2)) * f 44 + (v * (u ^ 2)) * f 50 + ((u ^ 2) + (2 * (v ^ 2)) + (u * v)) * f 62 = 0 := by linear_combination v * r83_6 - (-1) * p30
  have r76_7 : ((-1) * u * v) * f 58 + (u * v) * f 59 + (((-1) * u) + ((-1) * v)) * f 62 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination v * r76_6 - 1 * p30
  have r85_6 : (u * v) * f 58 + (u + v) * f 62 + (u * v) * f 68 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination v * r85_5 - (-1) * p30
  have p31 := r84_7
  have r25_5 : 1 * f 53 + (-1) * f 65 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r25_4 - 1 * p31
  have r101_6 : v * f 20 + ((u ^ 2) + (v ^ 2)) * f 67 = 0 := by apply cancel_row (a := (u ^ 2)) (by norm_num [mul_eq_zero, hu, hv]); linear_combination v * r101_5 - (((-1) * (u ^ 2)) + ((-1) * (v ^ 2))) * p31
  have r109_7 : v * f 43 + (((-1) * (u ^ 2)) + ((-2) * u * v)) * f 67 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination v * r109_6 - (u + (2 * v)) * p31
  have r62_2 : (-1) * f 36 + 1 * f 43 + ((-2) * u) * f 67 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r62_1 - 2 * p31
  have r110_6 : v * f 44 + ((-3) * u) * f 67 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination v * r110_5 - 3 * p31
  have r74_9 : (v ^ 2) * f 38 + ((-1) * (v ^ 2)) * f 44 + ((u ^ 2) + (2 * (v ^ 2)) + (u * v)) * f 67 = 0 := by apply cancel_row (a := (u ^ 2)) (by norm_num [mul_eq_zero, hu, hv]); linear_combination v * r74_8 - (((-1) * (u ^ 2)) + ((-2) * (v ^ 2)) + ((-1) * u * v)) * p31
  have r83_8 : (v ^ 2) * f 44 + (v ^ 2) * f 50 + (((-1) * (u ^ 2)) + ((-2) * (v ^ 2)) + ((-1) * u * v)) * f 67 = 0 := by apply cancel_row (a := (u ^ 2)) (by norm_num [mul_eq_zero, hu, hv]); linear_combination v * r83_7 - ((u ^ 2) + (2 * (v ^ 2)) + (u * v)) * p31
  have r22_3 : 1 * f 44 + (-1) * f 58 + u * f 60 + (-2) * f 67 = 0 := by apply cancel_row (a := (u ^ 2)) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r22_2 - 2 * p31
  have r23_2 : (-1) * f 58 + 1 * f 64 + 2 * f 67 = 0 := by apply cancel_row (a := (u ^ 2)) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r23_1 - (-2) * p31
  have r79_6 : (-1) * f 58 + 1 * f 64 + (-2) * f 67 = 0 := by apply cancel_row (a := (u ^ 2)) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r79_5 - 2 * p31
  have r76_8 : ((-1) * (v ^ 2)) * f 58 + (v ^ 2) * f 59 + ((u ^ 2) + (u * v)) * f 67 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination v * r76_7 - (((-1) * u) + ((-1) * v)) * p31
  have r85_7 : (v ^ 2) * f 58 + (((-1) * (u ^ 2)) + ((-1) * u * v)) * f 67 + (v ^ 2) * f 68 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination v * r85_6 - (u + v) * p31
  have r26_4 : (-1) * f 65 + u * f 67 + 1 * f 69 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r26_3 - (-1) * p31
  have r68_2 : (-1) * f 48 + 1 * f 54 + (2 * u) * f 67 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r68_1 - (-2) * p31
  have r63_9 : v * f 47 + ((-1) * v) * f 53 + (((-1) * (u ^ 2)) + (u * v)) * f 67 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination v * r63_8 - (u + ((-1) * v)) * p31
  have r64_6 : (-1) * f 45 + 1 * f 52 + ((-2) * (u ^ 2)) * f 67 = 0 := by linear_combination 1 * r64_5 - 2 * p31
  have r71_2 : ((-1) * v) * f 65 + v * f 66 + (((-1) * (u ^ 2)) + ((-1) * u * v)) * f 67 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination v * r71_1 - (u + v) * p31
  have r95_10 : v * f 13 + (u ^ 2) * f 27 + ((-1) * v * (u ^ 2)) * f 67 = 0 := by linear_combination 1 * r95_9 - v * p31
  have r92_11 : 1 * f 1 + v * f 23 + (u ^ 2) * f 67 = 0 := by linear_combination 1 * r92_10 - (-1) * p31
  have p32 := r25_5
  have r63_10 : v * f 47 + ((-1) * v) * f 65 + (((-1) * (u ^ 2)) + (u * v)) * f 67 = 0 := by linear_combination 1 * r63_9 - ((-1) * v) * p32
  have p33 := r101_6
  have r52_1 : ((-1) * v) * f 15 + v * f 21 + ((u ^ 2) + (v ^ 2)) * f 67 = 0 := by linear_combination v * r52 - (-1) * p33
  have r98_1 : (-1) * f 19 + v * f 21 + ((u ^ 2) + (v ^ 2)) * f 67 = 0 := by linear_combination 1 * r98 - (-1) * p33
  have p34 := r109_7
  have r62_3 : ((-1) * v) * f 36 + (u ^ 2) * f 67 = 0 := by linear_combination v * r62_2 - 1 * p34
  have r31_1 : v * f 6 + ((-1) * v) * f 13 + ((-1) * v) * f 36 + ((u ^ 2) + (2 * u * v)) * f 67 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination v * r31 - u * p34
  have r34_1 : (u * v) * f 8 + v * f 13 + ((-1) * u * v) * f 38 + (((-1) * (u ^ 2)) + ((-2) * u * v)) * f 67 = 0 := by linear_combination v * r34 - (-1) * p34
  have p35 := r62_3
  have r28_1 : v * f 6 + ((-1) * u * v) * f 8 + (u * v) * f 38 + ((-1) * (u ^ 2)) * f 67 = 0 := by linear_combination v * r28 - 1 * p35
  have r67_1 : ((-1) * v) * f 48 + v * f 49 + (u ^ 2) * f 67 = 0 := by linear_combination v * r67 - (-1) * p35
  have r31_2 : 1 * f 6 + (-1) * f 13 + (2 * u) * f 67 = 0 := by apply cancel_row (a := v) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r31_1 - 1 * p35
  have r37_1 : ((-1) * v) * f 6 + ((-1) * u * v) * f 29 + (u * v) * f 59 + (u ^ 2) * f 67 = 0 := by linear_combination v * r37 - (-1) * p35
  have p36 := r110_6
  have r74_10 : (v ^ 2) * f 38 + ((u ^ 2) + (2 * (v ^ 2)) + ((-2) * u * v)) * f 67 = 0 := by linear_combination 1 * r74_9 - ((-1) * v) * p36
  have r83_9 : (v ^ 2) * f 50 + (((-1) * (u ^ 2)) + ((-2) * (v ^ 2)) + (2 * u * v)) * f 67 = 0 := by linear_combination 1 * r83_8 - v * p36
  have r22_4 : ((-1) * v) * f 58 + (u * v) * f 60 + (((-2) * v) + (3 * u)) * f 67 = 0 := by linear_combination v * r22_3 - 1 * p36
  have r24_1 : ((-1) * u * v) * f 60 + ((-1) * v) * f 64 + (3 * u) * f 67 = 0 := by linear_combination v * r24 - 1 * p36
  have p37 := r74_10
  have r28_2 : (v ^ 2) * f 6 + ((-1) * u * (v ^ 2)) * f 8 + (((-1) * (u ^ 3)) + (v * (u ^ 2)) + ((-2) * u * (v ^ 2))) * f 67 = 0 := by linear_combination v * r28_1 - u * p37
  have r34_2 : (u * (v ^ 2)) * f 8 + (v ^ 2) * f 13 + ((u ^ 3) + ((-3) * v * (u ^ 2))) * f 67 = 0 := by linear_combination v * r34_1 - ((-1) * u) * p37
  have p38 := r83_9
  have r30_1 : (v ^ 2) * f 6 + ((-1) * u * (v ^ 2)) * f 8 + ((-1) * (v ^ 2)) * f 48 + ((u ^ 3) + ((-2) * v * (u ^ 2)) + (2 * u * (v ^ 2))) * f 67 = 0 := by linear_combination (v ^ 2) * r30 - u * p38
  have p39 := r22_4
  have r23_3 : ((-1) * u * v) * f 60 + v * f 64 + (((-3) * u) + (4 * v)) * f 67 = 0 := by linear_combination v * r23_2 - 1 * p39
  have r79_7 : ((-1) * u * v) * f 60 + v * f 64 + ((-3) * u) * f 67 = 0 := by linear_combination v * r79_6 - 1 * p39
  have r76_9 : (v ^ 2) * f 59 + ((-1) * u * (v ^ 2)) * f 60 + ((u ^ 2) + (2 * (v ^ 2)) + ((-2) * u * v)) * f 67 = 0 := by linear_combination 1 * r76_8 - v * p39
  have r85_8 : (u * (v ^ 2)) * f 60 + (((-1) * (u ^ 2)) + ((-2) * (v ^ 2)) + (2 * u * v)) * f 67 + (v ^ 2) * f 68 = 0 := by linear_combination 1 * r85_7 - ((-1) * v) * p39
  have p40 := r23_3
  have r79_8 : (-1) * f 67 = 0 := by apply cancel_row (a := (4 * v)) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r79_7 - 1 * p40
  have r24_2 : ((-1) * v) * f 64 + (((-2) * v) + (3 * u)) * f 67 = 0 := by apply cancel_row (a := 2) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r24_1 - 1 * p40
  have r76_10 : (v ^ 2) * f 59 + ((-1) * (v ^ 2)) * f 64 + ((u ^ 2) + ((-2) * (v ^ 2)) + (u * v)) * f 67 = 0 := by linear_combination 1 * r76_9 - v * p40
  have r85_9 : (v ^ 2) * f 64 + (((-1) * (u ^ 2)) + (2 * (v ^ 2)) + ((-1) * u * v)) * f 67 + (v ^ 2) * f 68 = 0 := by linear_combination 1 * r85_8 - ((-1) * v) * p40
  have p41 := r79_8
  have r24_3 : (-1) * f 64 = 0 := by apply cancel_row (a := v) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r24_2 - (((-3) * u) + (2 * v)) * p41
  have r76_11 : 1 * f 59 + (-1) * f 64 = 0 := by apply cancel_row (a := (v ^ 2)) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r76_10 - (((-1) * (u ^ 2)) + (2 * (v ^ 2)) + ((-1) * u * v)) * p41
  have r85_10 : 1 * f 64 + 1 * f 68 = 0 := by apply cancel_row (a := (v ^ 2)) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r85_9 - ((u ^ 2) + ((-2) * (v ^ 2)) + (u * v)) * p41
  have r26_5 : (-1) * f 65 + 1 * f 69 = 0 := by linear_combination 1 * r26_4 - ((-1) * u) * p41
  have r28_3 : 1 * f 6 + ((-1) * u) * f 8 = 0 := by apply cancel_row (a := (v ^ 2)) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r28_2 - ((u ^ 3) + ((-1) * v * (u ^ 2)) + (2 * u * (v ^ 2))) * p41
  have r30_2 : 1 * f 6 + ((-1) * u) * f 8 + (-1) * f 48 = 0 := by apply cancel_row (a := (v ^ 2)) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r30_1 - (((-1) * (u ^ 3)) + ((-2) * u * (v ^ 2)) + (2 * v * (u ^ 2))) * p41
  have r67_2 : (-1) * f 48 + 1 * f 49 = 0 := by apply cancel_row (a := v) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r67_1 - ((-1) * (u ^ 2)) * p41
  have r68_3 : (-1) * f 48 + 1 * f 54 = 0 := by linear_combination 1 * r68_2 - ((-2) * u) * p41
  have r63_11 : 1 * f 47 + (-1) * f 65 = 0 := by apply cancel_row (a := v) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r63_10 - ((u ^ 2) + ((-1) * u * v)) * p41
  have r64_7 : (-1) * f 45 + 1 * f 52 = 0 := by linear_combination 1 * r64_6 - (2 * (u ^ 2)) * p41
  have r71_3 : (-1) * f 65 + 1 * f 66 = 0 := by apply cancel_row (a := v) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r71_2 - ((u ^ 2) + (u * v)) * p41
  have r31_3 : 1 * f 6 + (-1) * f 13 = 0 := by linear_combination 1 * r31_2 - ((-2) * u) * p41
  have r34_3 : u * f 8 + 1 * f 13 = 0 := by apply cancel_row (a := (v ^ 2)) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r34_2 - (((-1) * (u ^ 3)) + (3 * v * (u ^ 2))) * p41
  have r37_2 : (-1) * f 6 + ((-1) * u) * f 29 + u * f 59 = 0 := by apply cancel_row (a := v) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r37_1 - ((-1) * (u ^ 2)) * p41
  have r95_11 : v * f 13 + (u ^ 2) * f 27 = 0 := by linear_combination 1 * r95_10 - (v * (u ^ 2)) * p41
  have r52_2 : (-1) * f 15 + 1 * f 21 = 0 := by apply cancel_row (a := v) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r52_1 - (((-1) * (u ^ 2)) + ((-1) * (v ^ 2))) * p41
  have r92_12 : 1 * f 1 + v * f 23 = 0 := by linear_combination 1 * r92_11 - ((-1) * (u ^ 2)) * p41
  have r98_2 : (-1) * f 19 + v * f 21 = 0 := by linear_combination 1 * r98_1 - (((-1) * (u ^ 2)) + ((-1) * (v ^ 2))) * p41
  have p42 := r24_3
  have r76_12 : 1 * f 59 = 0 := by linear_combination 1 * r76_11 - 1 * p42
  have r85_11 : 1 * f 68 = 0 := by linear_combination 1 * r85_10 - (-1) * p42
  have p43 := r76_12
  have r37_3 : (-1) * f 6 + ((-1) * u) * f 29 = 0 := by linear_combination 1 * r37_2 - u * p43
  have p44 := r85_11
  have p45 := r26_5
  have r63_12 : 1 * f 47 + (-1) * f 69 = 0 := by linear_combination 1 * r63_11 - 1 * p45
  have r71_4 : 1 * f 66 + (-1) * f 69 = 0 := by linear_combination 1 * r71_3 - 1 * p45
  have p46 := r28_3
  have r30_3 : (-1) * f 48 = 0 := by linear_combination 1 * r30_2 - 1 * p46
  have r29_1 : (-1) * f 45 + u * f 47 = 0 := by linear_combination 1 * r29 - 1 * p46
  have r31_4 : u * f 8 + (-1) * f 13 = 0 := by linear_combination 1 * r31_3 - 1 * p46
  have r37_4 : (-1) * f 8 + (-1) * f 29 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r37_3 - (-1) * p46
  have r94_12 : (v + ((-1) * u)) * f 8 + 1 * f 32 + ((-1) * v) * f 34 = 0 := by linear_combination 1 * r94_11 - (-1) * p46
  have p47 := r30_3
  have r67_3 : 1 * f 49 = 0 := by linear_combination 1 * r67_2 - 1 * p47
  have r68_4 : 1 * f 54 = 0 := by linear_combination 1 * r68_3 - 1 * p47
  have r113_1 : 1 * f 45 + v * f 49 = 0 := by linear_combination 1 * r113 - v * p47
  have p48 := r67_3
  have r113_2 : 1 * f 45 = 0 := by linear_combination 1 * r113_1 - v * p48
  have p49 := r68_4
  have p50 := r113_2
  have r29_2 : 1 * f 47 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r29_1 - (-1) * p50
  have r64_8 : 1 * f 52 = 0 := by linear_combination 1 * r64_7 - (-1) * p50
  have p51 := r29_2
  have r63_13 : (-1) * f 69 = 0 := by linear_combination 1 * r63_12 - 1 * p51
  have p52 := r63_13
  have r71_5 : 1 * f 66 = 0 := by linear_combination 1 * r71_4 - 1 * p52
  have p53 := r64_8
  have p54 := r71_5
  have p55 := r31_4
  have r34_4 : 1 * f 13 = 0 := by apply cancel_row (a := 2) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r34_3 - 1 * p55
  have r37_5 : (-1) * f 13 + ((-1) * u) * f 29 = 0 := by linear_combination u * r37_4 - (-1) * p55
  have r48_12 : 1 * f 13 + u * f 23 + ((-1) * u) * f 34 = 0 := by linear_combination u * r48_11 - 1 * p55
  have r94_13 : (v + ((-1) * u)) * f 13 + u * f 32 + ((-1) * u * v) * f 34 = 0 := by linear_combination u * r94_12 - (v + ((-1) * u)) * p55
  have p56 := r34_4
  have r37_6 : (-1) * f 29 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r37_5 - (-1) * p56
  have r95_12 : 1 * f 27 = 0 := by apply cancel_row (a := (u ^ 2)) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r95_11 - v * p56
  have r48_13 : 1 * f 23 + (-1) * f 34 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r48_12 - 1 * p56
  have r94_14 : 1 * f 32 + ((-1) * v) * f 34 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r94_13 - (v + ((-1) * u)) * p56
  have p57 := r37_6
  have p58 := r95_12
  have r47_4 : 1 * f 1 + (-1) * f 10 = 0 := by linear_combination 1 * r47_3 - u * p58
  have r54_1 : 1 * f 15 + (-1) * f 26 = 0 := by linear_combination 1 * r54 - 1 * p58
  have r55_2 : 1 * f 19 + (-1) * f 31 = 0 := by linear_combination 1 * r55_1 - ((-1) * u) * p58
  have r93_4 : (-1) * f 10 + 1 * f 32 = 0 := by apply cancel_row (a := v) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r93_3 - (((-1) * (u ^ 2)) + (u * v)) * p58
  have p59 := r47_4
  have r3_1 : 1 * f 10 + ((-1) * u) * f 15 + (-1) * f 19 + u * f 21 = 0 := by linear_combination 1 * r3 - 1 * p59
  have r92_13 : 1 * f 10 + v * f 23 = 0 := by linear_combination 1 * r92_12 - 1 * p59
  have p60 := r48_13
  have r92_14 : 1 * f 10 + v * f 34 = 0 := by linear_combination 1 * r92_13 - v * p60
  have p61 := r52_2
  have r3_2 : 1 * f 10 + (-1) * f 19 = 0 := by linear_combination 1 * r3_1 - u * p61
  have r54_2 : 1 * f 21 + (-1) * f 26 = 0 := by linear_combination 1 * r54_1 - (-1) * p61
  have p62 := r3_2
  have r10_1 : 1 * f 19 + ((-1) * u) * f 26 + (-1) * f 31 + u * f 33 = 0 := by linear_combination 1 * r10 - 1 * p62
  have r92_15 : 1 * f 19 + v * f 34 = 0 := by linear_combination 1 * r92_14 - 1 * p62
  have r93_5 : (-1) * f 19 + 1 * f 32 = 0 := by linear_combination 1 * r93_4 - (-1) * p62
  have p63 := r54_2
  have r98_3 : (-1) * f 19 + v * f 26 = 0 := by linear_combination 1 * r98_2 - v * p63
  have p64 := r55_2
  have r10_2 : (-1) * f 26 + 1 * f 33 = 0 := by apply cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r10_1 - 1 * p64
  have r92_16 : 1 * f 31 + v * f 34 = 0 := by linear_combination 1 * r92_15 - 1 * p64
  have r93_6 : (-1) * f 31 + 1 * f 32 = 0 := by linear_combination 1 * r93_5 - (-1) * p64
  have r98_4 : v * f 26 + (-1) * f 31 = 0 := by linear_combination 1 * r98_3 - (-1) * p64
  have p65 := r10_2
  have r98_5 : (-1) * f 31 + v * f 33 = 0 := by linear_combination 1 * r98_4 - ((-1) * v) * p65
  have p66 := r92_16
  have r93_7 : 1 * f 32 + v * f 34 = 0 := by linear_combination 1 * r93_6 - (-1) * p66
  have r98_6 : 1 * f 33 + 1 * f 34 = 0 := by apply cancel_row (a := v) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r98_5 - (-1) * p66
  have p67 := r93_7
  have r94_15 : (-1) * f 34 = 0 := by apply cancel_row (a := (2 * v)) (by norm_num [mul_eq_zero, hu, hv]); linear_combination 1 * r94_14 - 1 * p67
  have p68 := r94_15
  have r98_7 : 1 * f 33 = 0 := by linear_combination 1 * r98_6 - (-1) * p68
  have p69 := r98_7
  have z33 : f 33 = 0 := cancel_row (a := 1) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [mul_zero, add_zero, zero_add, one_mul] using p69)
  have z34 : f 34 = 0 := cancel_row (a := (-1)) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [mul_zero, add_zero, zero_add, one_mul] using p68)
  have z32 : f 32 = 0 := cancel_row (a := 1) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z34, mul_zero, add_zero, zero_add, one_mul] using p67)
  have z31 : f 31 = 0 := cancel_row (a := 1) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z34, mul_zero, add_zero, zero_add, one_mul] using p66)
  have z26 : f 26 = 0 := cancel_row (a := (-1)) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z33, mul_zero, add_zero, zero_add, one_mul] using p65)
  have z19 : f 19 = 0 := cancel_row (a := 1) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z31, mul_zero, add_zero, zero_add, one_mul] using p64)
  have z21 : f 21 = 0 := cancel_row (a := 1) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z26, mul_zero, add_zero, zero_add, one_mul] using p63)
  have z10 : f 10 = 0 := cancel_row (a := 1) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z19, mul_zero, add_zero, zero_add, one_mul] using p62)
  have z15 : f 15 = 0 := cancel_row (a := (-1)) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z21, mul_zero, add_zero, zero_add, one_mul] using p61)
  have z23 : f 23 = 0 := cancel_row (a := 1) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z34, mul_zero, add_zero, zero_add, one_mul] using p60)
  have z1 : f 1 = 0 := cancel_row (a := 1) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z10, mul_zero, add_zero, zero_add, one_mul] using p59)
  have z27 : f 27 = 0 := cancel_row (a := 1) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [mul_zero, add_zero, zero_add, one_mul] using p58)
  have z29 : f 29 = 0 := cancel_row (a := (-1)) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [mul_zero, add_zero, zero_add, one_mul] using p57)
  have z13 : f 13 = 0 := cancel_row (a := 1) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [mul_zero, add_zero, zero_add, one_mul] using p56)
  have z8 : f 8 = 0 := cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z13, mul_zero, add_zero, zero_add, one_mul] using p55)
  have z66 : f 66 = 0 := cancel_row (a := 1) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [mul_zero, add_zero, zero_add, one_mul] using p54)
  have z52 : f 52 = 0 := cancel_row (a := 1) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [mul_zero, add_zero, zero_add, one_mul] using p53)
  have z69 : f 69 = 0 := cancel_row (a := (-1)) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [mul_zero, add_zero, zero_add, one_mul] using p52)
  have z47 : f 47 = 0 := cancel_row (a := 1) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [mul_zero, add_zero, zero_add, one_mul] using p51)
  have z45 : f 45 = 0 := cancel_row (a := 1) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [mul_zero, add_zero, zero_add, one_mul] using p50)
  have z54 : f 54 = 0 := cancel_row (a := 1) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [mul_zero, add_zero, zero_add, one_mul] using p49)
  have z49 : f 49 = 0 := cancel_row (a := 1) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [mul_zero, add_zero, zero_add, one_mul] using p48)
  have z48 : f 48 = 0 := cancel_row (a := (-1)) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [mul_zero, add_zero, zero_add, one_mul] using p47)
  have z6 : f 6 = 0 := cancel_row (a := 1) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z8, mul_zero, add_zero, zero_add, one_mul] using p46)
  have z65 : f 65 = 0 := cancel_row (a := (-1)) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z69, mul_zero, add_zero, zero_add, one_mul] using p45)
  have z68 : f 68 = 0 := cancel_row (a := 1) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [mul_zero, add_zero, zero_add, one_mul] using p44)
  have z59 : f 59 = 0 := cancel_row (a := 1) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [mul_zero, add_zero, zero_add, one_mul] using p43)
  have z64 : f 64 = 0 := cancel_row (a := (-1)) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [mul_zero, add_zero, zero_add, one_mul] using p42)
  have z67 : f 67 = 0 := cancel_row (a := (-1)) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [mul_zero, add_zero, zero_add, one_mul] using p41)
  have z60 : f 60 = 0 := cancel_row (a := ((-1) * u * v)) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z64, z67, mul_zero, add_zero, zero_add, one_mul] using p40)
  have z58 : f 58 = 0 := cancel_row (a := ((-1) * v)) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z60, z67, mul_zero, add_zero, zero_add, one_mul] using p39)
  have z50 : f 50 = 0 := cancel_row (a := (v ^ 2)) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z67, mul_zero, add_zero, zero_add, one_mul] using p38)
  have z38 : f 38 = 0 := cancel_row (a := (v ^ 2)) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z67, mul_zero, add_zero, zero_add, one_mul] using p37)
  have z44 : f 44 = 0 := cancel_row (a := v) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z67, mul_zero, add_zero, zero_add, one_mul] using p36)
  have z36 : f 36 = 0 := cancel_row (a := ((-1) * v)) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z67, mul_zero, add_zero, zero_add, one_mul] using p35)
  have z43 : f 43 = 0 := cancel_row (a := v) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z67, mul_zero, add_zero, zero_add, one_mul] using p34)
  have z20 : f 20 = 0 := cancel_row (a := v) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z67, mul_zero, add_zero, zero_add, one_mul] using p33)
  have z53 : f 53 = 0 := cancel_row (a := 1) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z65, mul_zero, add_zero, zero_add, one_mul] using p32)
  have z62 : f 62 = 0 := cancel_row (a := v) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z67, mul_zero, add_zero, zero_add, one_mul] using p31)
  have z24 : f 24 = 0 := cancel_row (a := (v * (u ^ 2))) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z62, mul_zero, add_zero, zero_add, one_mul] using p30)
  have z42 : f 42 = 0 := cancel_row (a := ((-1) * u)) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z62, mul_zero, add_zero, zero_add, one_mul] using p29)
  have z63 : f 63 = 0 := cancel_row (a := (v * (u ^ 2))) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z62, mul_zero, add_zero, zero_add, one_mul] using p28)
  have z56 : f 56 = 0 := cancel_row (a := ((-1) * v * (u ^ 2))) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z62, mul_zero, add_zero, zero_add, one_mul] using p27)
  have z61 : f 61 = 0 := cancel_row (a := ((-1) * u)) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z62, mul_zero, add_zero, zero_add, one_mul] using p26)
  have z55 : f 55 = 0 := cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z62, mul_zero, add_zero, zero_add, one_mul] using p25)
  have z57 : f 57 = 0 := cancel_row (a := ((-1) * u * v)) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z55, z62, mul_zero, add_zero, zero_add, one_mul] using p24)
  have z51 : f 51 = 0 := cancel_row (a := (-1)) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z55, z57, mul_zero, add_zero, zero_add, one_mul] using p23)
  have z40 : f 40 = 0 := cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z51, mul_zero, add_zero, zero_add, one_mul] using p22)
  have z46 : f 46 = 0 := cancel_row (a := ((-1) * u)) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z51, z53, mul_zero, add_zero, zero_add, one_mul] using p21)
  have z30 : f 30 = 0 := cancel_row (a := ((-2) * u)) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z42, mul_zero, add_zero, zero_add, one_mul] using p20)
  have z37 : f 37 = 0 := cancel_row (a := ((-1) * u)) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z42, z44, mul_zero, add_zero, zero_add, one_mul] using p19)
  have z41 : f 41 = 0 := cancel_row (a := v) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z40, mul_zero, add_zero, zero_add, one_mul] using p18)
  have z39 : f 39 = 0 := cancel_row (a := 1) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z40, mul_zero, add_zero, zero_add, one_mul] using p17)
  have z35 : f 35 = 0 := cancel_row (a := ((-1) * u)) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z39, z41, mul_zero, add_zero, zero_add, one_mul] using p16)
  have z28 : f 28 = 0 := cancel_row (a := (-1)) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z30, z34, mul_zero, add_zero, zero_add, one_mul] using p15)
  have z14 : f 14 = 0 := cancel_row (a := 1) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z30, z34, mul_zero, add_zero, zero_add, one_mul] using p14)
  have z22 : f 22 = 0 := cancel_row (a := 1) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z28, z34, mul_zero, add_zero, zero_add, one_mul] using p13)
  have z25 : f 25 = 0 := cancel_row (a := (-1)) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z27, z32, mul_zero, add_zero, zero_add, one_mul] using p12)
  have z11 : f 11 = 0 := cancel_row (a := 1) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z27, z32, mul_zero, add_zero, zero_add, one_mul] using p11)
  have z9 : f 9 = 0 := cancel_row (a := 1) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z25, z32, mul_zero, add_zero, zero_add, one_mul] using p10)
  have z17 : f 17 = 0 := cancel_row (a := ((-1) * u)) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z22, z24, mul_zero, add_zero, zero_add, one_mul] using p9)
  have z18 : f 18 = 0 := cancel_row (a := ((-1) * u)) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z22, mul_zero, add_zero, zero_add, one_mul] using p8)
  have z16 : f 16 = 0 := cancel_row (a := (-1)) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z18, z23, mul_zero, add_zero, zero_add, one_mul] using p7)
  have z4 : f 4 = 0 := cancel_row (a := 1) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z18, z23, mul_zero, add_zero, zero_add, one_mul] using p6)
  have z12 : f 12 = 0 := cancel_row (a := (-1)) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z16, z23, mul_zero, add_zero, zero_add, one_mul] using p5)
  have z3 : f 3 = 0 := cancel_row (a := u) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z12, mul_zero, add_zero, zero_add, one_mul] using p4)
  have z7 : f 7 = 0 := cancel_row (a := ((-1) * u)) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z12, z14, mul_zero, add_zero, zero_add, one_mul] using p3)
  have z5 : f 5 = 0 := cancel_row (a := ((-1) * u)) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z9, z11, mul_zero, add_zero, zero_add, one_mul] using p2)
  have z2 : f 2 = 0 := cancel_row (a := 1) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z3, mul_zero, add_zero, zero_add, one_mul] using p1)
  have z0 : f 0 = 0 := cancel_row (a := ((-1) * u)) (by norm_num [mul_eq_zero, hu, hv]) (by simpa only [z2, z4, mul_zero, add_zero, zero_add, one_mul] using p0)
  intro j
  fin_cases j <;> assumption


def linearForm (c : Fin 8 → K) : MvPolynomial (Fin 8) K :=
  ∑ j, C (c j) * X j

theorem linearForm_coeff (c : Fin 8 → K) (j : Fin 8) :
    (linearForm c).coeff (Finsupp.single j 1) = c j := by
  simp [linearForm, coeff_X, Finsupp.single_left_inj]

theorem linearForm_homogeneous (c : Fin 8 → K) : (linearForm c).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ ↦ isHomogeneous_C_mul_X _ _

theorem linearForm_degreeOf (c : Fin 8 → K) (hc : ∀ j, c j ≠ 0) (j : Fin 8) :
    (linearForm c).degreeOf j = 1 := by
  apply le_antisymm
  · exact (degreeOf_le_totalDegree _ _).trans (linearForm_homogeneous c).totalDegree_le
  · have := monomial_le_degreeOf j (show Finsupp.single j 1 ∈ (linearForm c).support from mem_support_iff.mpr (by rw [linearForm_coeff]; exact hc j))
    simpa using this

/-- A multiaffine multiple of a full-support linear form has degree at most one. -/
theorem eq_zero_of_linearForm_dvd {Q : MvPolynomial (Fin 8) K} {k : ℕ}
    (hQ : PolyMA Q) (hQh : Q.IsHomogeneous k) (hk : 2 ≤ k)
    {c : Fin 8 → K} (hc : ∀ j, c j ≠ 0) (hd : linearForm c ∣ Q) : Q = 0 := by
  by_contra hQ0
  obtain ⟨R, hR⟩ := hd
  have hL0 : linearForm c ≠ 0 := by
    intro h
    have := linearForm_coeff c 0
    simp only [h] at this
    exact hc 0 this.symm
  have hR0 : R ≠ 0 := by rintro rfl; simp_all
  have hr : ∀ j, R.degreeOf j = 0 := by
    intro j
    have h := hQ j
    rw [hR, degreeOf_mul_eq hL0 hR0, linearForm_degreeOf c hc] at h
    omega
  have hRc : R = C (R.coeff 0) := by
    ext d
    by_cases hd : d = 0
    · subst d; simp
    · rw [coeff_C, ite_eq_right (Ne.symm hd)]
      by_contra hn
      have hz : d = 0 := by
        ext j
        have := monomial_le_degreeOf j (mem_support_iff.mpr hn)
        simp only [hr j, Finsupp.zero_apply] at *
        omega
      exact hd hz
  have h1 : Q.IsHomogeneous 1 := by
    rw [hR, hRc]
    simpa only [add_zero] using (linearForm_homogeneous c).mul (isHomogeneous_C (Fin 8) (R.coeff 0))
  have := h1.inj_right hQh hQ0
  omega

/-- Replacing one variable changes a polynomial by a multiple of its defining relation. -/
theorem dvd_sub_substitute (i : Fin 8) (A P : MvPolynomial (Fin 8) K) :
    X i - A ∣ P - aeval (Function.update X i A) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ =>
    simpa only [map_add, add_sub_add_comm] using dvd_add hP hQ
  | mul_X P j hP =>
    rw [map_mul, aeval_X]
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      have hd := dvd_add (dvd_mul_of_dvd_left hP (X i)) (dvd_mul_of_dvd_right (dvd_refl (X i - A)) (aeval (Function.update X i A) P))
      convert hd using 1; ring
    · rw [Function.update_of_ne hj]
      simpa only [sub_mul] using dvd_mul_of_dvd_left hP (X j)

/-- Pointwise vanishing on a full-support hyperplane implies divisibility by its linear form. -/
theorem linearForm_dvd_of_vanish [Infinite K] (c : Fin 8 → K) (hc : c 0 ≠ 0)
    (P : MvPolynomial (Fin 8) K)
    (h : ∀ x : Fin 8 → K, (∑ j, c j * x j) = 0 → eval x P = 0) :
    linearForm c ∣ P := by
  let B : MvPolynomial (Fin 8) K := ∑ j ∈ univ.erase 0, C (c j) * X j
  let A : MvPolynomial (Fin 8) K := -C ((c 0)⁻¹) * B
  have he : linearForm c = C (c 0) * X 0 + B :=
    (sum_erase_add _ _ (mem_univ 0)).symm.trans (add_comm _ _)
  have hrel : X 0 - A = C ((c 0)⁻¹) * linearForm c := by
    rw [he]
    dsimp [A]
    rw [mul_add, ← mul_assoc, ← map_mul]
    simp [hc]
  have hz : aeval (Function.update X 0 A) P = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    change eval x (eval₂ C (Function.update X 0 A) P) = 0
    rw [eval_eval₂]
    have heval : (eval x).comp C = RingHom.id K := by ext; simp
    rw [heval, eval₂_id]
    apply h
    rw [← add_sum_erase _ _ (mem_univ 0)]
    simp only [Function.update_self]
    have hsum : (∑ j ∈ univ.erase 0, c j * eval x (Function.update X 0 A j)) = eval x B := by
      simp only [B, map_sum, map_mul, eval_C, eval_X]
      apply sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (mem_erase.mp hj).1, eval_X]
    rw [hsum]
    dsimp [A]
    simp only [map_neg, map_mul, eval_C]
    field_simp [hc]
    ring
  have hd := dvd_sub_substitute 0 A P
  rw [hz, sub_zero] at hd
  exact (show linearForm c ∣ X 0 - A from hrel.symm ▸ dvd_mul_left (linearForm c) (C ((c 0)⁻¹))).trans hd

/-- Ordinary partial derivatives preserve multiaffinity. -/
theorem polyMA_partial {Q : MvPolynomial (Fin 8) K} (hQ : PolyMA Q) (i : Fin 8) :
    PolyMA (pderiv i Q) := by
  intro j
  apply degreeOf_le_iff.mpr
  intro d hd
  have hn := mem_support_iff.mp hd
  rw [coeff_pderiv] at hn
  have hc := (mul_ne_zero_iff.mp hn).1
  have hm := monomial_le_degreeOf j (mem_support_iff.mpr hc)
  have hle := hQ j
  simp only [Finsupp.add_apply] at hm
  omega

/-- Any system of constant-coefficient equations closed under partial derivatives reduces
its homogeneous multiaffine kernels in all degrees at least four to the quartic kernel. -/
theorem homogeneous_kernel_of_quartics [CharZero K]
    (E : MvPolynomial (Fin 8) K → Prop)
    (hpartial : ∀ Q, E Q → ∀ i, E (pderiv i Q))
    (hfour : ∀ Q, PolyMA Q → Q.IsHomogeneous 4 → E Q → Q = 0)
    (k : ℕ) (hk : 4 ≤ k) (Q : MvPolynomial (Fin 8) K)
    (hQ : PolyMA Q) (hQh : Q.IsHomogeneous k) (hE : E Q) : Q = 0 := by
  induction k using Nat.strong_induction_on generalizing Q with
  | ind k ih =>
    by_cases hk4 : k = 4
    · subst k; exact hfour Q hQ hQh hE
    have hd : ∀ i, pderiv i Q = 0 := fun i ↦
      ih (k - 1) (by omega) (by omega) (pderiv i Q) (polyMA_partial hQ i)
        hQh.pderiv (hpartial Q hE i)
    have he := hQh.sum_X_mul_pderiv
    simp only [hd, mul_zero, sum_const_zero] at he
    have hmul : (k : MvPolynomial (Fin 8) K) * Q = 0 := by
      simpa only [nsmul_eq_mul] using he.symm
    exact (mul_eq_zero.mp hmul).resolve_left (Nat.cast_ne_zero.mpr (by omega))

/-- A constant-coefficient directional derivative. -/
def directional (b : Fin 8 → K) (Q : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  ∑ j, C (b j) * pderiv j Q

theorem directional_partial (b : Fin 8 → K) (Q : MvPolynomial (Fin 8) K) (i : Fin 8) :
    pderiv i (directional b Q) = directional b (pderiv i Q) := by
  simp only [directional, map_sum, pderiv_C_mul, pderiv_comm i]

theorem directional_polyMA {Q : MvPolynomial (Fin 8) K} (hQ : PolyMA Q) (b : Fin 8 → K) :
    PolyMA (directional b Q) := by
  intro i
  apply (degreeOf_sum_le i _ _).trans
  apply Finset.sup_le
  intro j _
  exact (degreeOf_C_mul_le _ _ _).trans (polyMA_partial hQ j i)

theorem directional_homogeneous {Q : MvPolynomial (Fin 8) K} {n : ℕ}
    (hQ : Q.IsHomogeneous n) (b : Fin 8 → K) : (directional b Q).IsHomogeneous (n - 1) := by
  apply IsHomogeneous.sum
  intro j _
  simpa only [zero_add] using (isHomogeneous_C (Fin 8) (b j)).mul (hQ.pderiv (i := j))

/-- The mixed equations become polynomial identities after removing the full-support
hyperplane. This is what makes subsequent unrestricted partial derivatives legitimate. -/
theorem mixed_eq_zero_of_hyperplane [Infinite K] {Q : MvPolynomial (Fin 8) K} {k : ℕ}
    (hQ : PolyMA Q) (hQh : Q.IsHomogeneous k) (hk : 4 ≤ k)
    {c : Fin 8 → K} (hc : ∀ j, c j ≠ 0) (b d : Fin 8 → K)
    (h : ∀ x : Fin 8 → K, (∑ j, c j * x j) = 0 →
      eval x (directional b (directional d Q)) = 0) :
    directional b (directional d Q) = 0 := by
  exact eq_zero_of_linearForm_dvd
    (directional_polyMA (directional_polyMA hQ d) b)
    (directional_homogeneous (directional_homogeneous hQh d) b) (by omega) hc
    (linearForm_dvd_of_vanish c (hc 0) _ h)

/-- A family of unrestricted mixed directional equations. -/
def MixedKernel {ι : Type*} (b d : ι → Fin 8 → K) (Q : MvPolynomial (Fin 8) K) : Prop :=
  ∀ i, directional (b i) (directional (d i) Q) = 0

theorem MixedKernel.partial {ι : Type*} {b d : ι → Fin 8 → K}
    {Q : MvPolynomial (Fin 8) K} (h : MixedKernel b d Q) (j : Fin 8) :
    MixedKernel b d (pderiv j Q) := by
  intro i
  rw [← directional_partial, ← directional_partial, h i, map_zero]

theorem coeff_zero_of_gt_one {Q : MvPolynomial (Fin 8) K} (hQ : PolyMA Q)
    (m : Fin 8 →₀ ℕ) (i : Fin 8) (hi : 1 < m i) : Q.coeff m = 0 := by
  by_contra hn
  have hm := monomial_le_degreeOf i (mem_support_iff.mpr hn)
  have := hQ i
  omega

/-- Coefficients of two partials, with repeated variables eliminated by multiaffinity. -/
theorem coeff_mixed {Q : MvPolynomial (Fin 8) K} (hQ : PolyMA Q)
    (h l : Fin 8) (T : Finset (Fin 8)) :
    (pderiv h (pderiv l Q)).coeff (Multiaffine.squarefreeExponent T) =
      if h ∈ T ∨ l ∈ T ∨ h = l then 0
      else Q.coeff (Multiaffine.squarefreeExponent (insert h (insert l T))) := by
  rw [coeff_pderiv, coeff_pderiv]
  by_cases hb : h ∈ T ∨ l ∈ T ∨ h = l
  · rw [ite_eq_left hb]
    have hz : Q.coeff (Multiaffine.squarefreeExponent T + Finsupp.single h 1 + Finsupp.single l 1) = 0 := by
      rcases hb with hh | hl | rfl
      · apply coeff_zero_of_gt_one hQ _ h
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, Multiaffine.squarefreeExponent_apply, ite_eq_left hh]
        omega
      · apply coeff_zero_of_gt_one hQ _ l
        simp [Multiaffine.squarefreeExponent_apply, hl]
      · apply coeff_zero_of_gt_one hQ _ h
        simp [Multiaffine.squarefreeExponent_apply]
    rw [hz, zero_mul, zero_mul]
  · rw [ite_eq_right hb]
    obtain ⟨hh, hl, hne⟩ := not_or.mp hb |>.imp_right not_or.mp
    have he : Multiaffine.squarefreeExponent T + Finsupp.single h 1 + Finsupp.single l 1 =
        Multiaffine.squarefreeExponent (insert h (insert l T)) := by
      ext x
      by_cases hx : x = h
      · subst x; simp [Multiaffine.squarefreeExponent_apply, hh, hne]
      · by_cases hxl : x = l
        · subst x; simp [Multiaffine.squarefreeExponent_apply, hl, hx]
        · simp [Multiaffine.squarefreeExponent_apply, hx, hxl]
    rw [he]
    simp [Multiaffine.squarefreeExponent_apply, hh, hl, hne]
/-- Four-subsets in numeric bit-mask lexicographic order, converted to local slot order. -/
def quarticSupport : Fin 70 → Finset (Fin 8) :=
  ![{0, 1, 2, 4}, {0, 1, 2, 3},
    {0, 1, 2, 5}, {0, 1, 2, 6},
    {0, 1, 2, 7}, {0, 1, 3, 4},
    {0, 1, 4, 5}, {0, 1, 4, 6},
    {0, 1, 4, 7}, {0, 1, 3, 5},
    {0, 1, 3, 6}, {0, 1, 3, 7},
    {0, 1, 5, 6}, {0, 1, 5, 7},
    {0, 1, 6, 7}, {0, 2, 3, 4},
    {0, 2, 4, 5}, {0, 2, 4, 6},
    {0, 2, 4, 7}, {0, 2, 3, 5},
    {0, 2, 3, 6}, {0, 2, 3, 7},
    {0, 2, 5, 6}, {0, 2, 5, 7},
    {0, 2, 6, 7}, {0, 3, 4, 5},
    {0, 3, 4, 6}, {0, 3, 4, 7},
    {0, 4, 5, 6}, {0, 4, 5, 7},
    {0, 4, 6, 7}, {0, 3, 5, 6},
    {0, 3, 5, 7}, {0, 3, 6, 7},
    {0, 5, 6, 7}, {1, 2, 3, 4},
    {1, 2, 4, 5}, {1, 2, 4, 6},
    {1, 2, 4, 7}, {1, 2, 3, 5},
    {1, 2, 3, 6}, {1, 2, 3, 7},
    {1, 2, 5, 6}, {1, 2, 5, 7},
    {1, 2, 6, 7}, {1, 3, 4, 5},
    {1, 3, 4, 6}, {1, 3, 4, 7},
    {1, 4, 5, 6}, {1, 4, 5, 7},
    {1, 4, 6, 7}, {1, 3, 5, 6},
    {1, 3, 5, 7}, {1, 3, 6, 7},
    {1, 5, 6, 7}, {2, 3, 4, 5},
    {2, 3, 4, 6}, {2, 3, 4, 7},
    {2, 4, 5, 6}, {2, 4, 5, 7},
    {2, 4, 6, 7}, {2, 3, 5, 6},
    {2, 3, 5, 7}, {2, 3, 6, 7},
    {2, 5, 6, 7}, {3, 4, 5, 6},
    {3, 4, 5, 7}, {3, 4, 6, 7},
    {4, 5, 6, 7}, {3, 5, 6, 7}]

theorem quarticSupport_cover : ∀ S : Finset (Fin 8), S.card = 4 →
    ∃ i : Fin 70, quarticSupport i = S := by decide

/-- Quartic coefficients in the order of the sparse system. -/
def quarticCoeffs (Q : MvPolynomial (Fin 8) K) (i : Fin 70) : K :=
  Q.coeff (Multiaffine.squarefreeExponent (quarticSupport i))

theorem eq_zero_of_quarticCoeffs {Q : MvPolynomial (Fin 8) K}
    (hQ : PolyMA Q) (hQh : Q.IsHomogeneous 4) (h : ∀ i, quarticCoeffs Q i = 0) : Q = 0 := by
  have hz : ∀ S : Finset (Fin 8), Q.coeff (Multiaffine.squarefreeExponent S) = 0 := by
    intro S
    by_cases hS : S.card = 4
    · obtain ⟨i, rfl⟩ := quarticSupport_cover S hS
      exact h i
    · exact O2Thm5KernelBridge.coeff_squarefree_eq_zero hQh hS
  rw [← Multiaffine.polynomial_recover Q hQ]
  have he : Multiaffine.recover Q = 0 := funext hz
  rw [he]
  simp [Multiaffine.polynomial]

/-- A homogeneous multiaffine quartic vanishes if its rescaled coefficients satisfy
all 138 of the cut rows. -/
theorem quartic_eq_zero [CharZero K] {u v : K} (hu : u ≠ 0) (hv : v ≠ 0)
    {Q : MvPolynomial (Fin 8) K} (hQ : PolyMA Q) (hQh : Q.IsHomogeneous 4)
    (h : ∀ i, quarticRows u v (quarticCoeffs Q) i = 0) : Q = 0 :=
  eq_zero_of_quarticCoeffs hQ hQh (quartic_rows_injective hu hv _ h)

/-- A coefficientwise `DL2` kernel also vanishes after every constant initial-data substitution.
This step requires no condition on the constant terms or consistency of the base rules. -/
theorem first_cross_eq_zero_of_DL2 {Plo Pup Qlo Qup : MvPolynomial (Fin 8) K}
    (hDL : ∀ j m, O2Thm12Rigidity.DL2 Plo Pup Qlo Qup j m = 0)
    (z : Fin 11 → K) (j : Fin 4) :
    (MvPolynomial.eval (fun i ↦ Polynomial.C (z i))
      (O2PairTable.crossPolyV2 (O2Thm5Tower.dTab Plo Qlo) (O2Thm5Tower.dTab Pup Qup) 0 j)).coeff 1 = 0 := by
  rw [MvPolynomial.eval_eq, Polynomial.finsetSum_coeff]
  refine sum_eq_zero fun m _ ↦ ?_
  simp only [← map_pow, ← map_prod]
  rw [Polynomial.coeff_mul_C]
  change O2Thm12Rigidity.DL2 Plo Pup Qlo Qup j m * _ = 0
  rw [hDL j m, zero_mul]
def cutB : Fin 3 → Finset (Fin 8) := ![{0,2,3,6}, {0,1,3,5}, {0,1,2,4}]
def cutD (u v : K) : Fin 3 → Fin 8 → K :=
  ![![0,1,0,0,-u,-1,0,u], ![0,0,1,0,-1,0,-1,1], ![0,0,0,1,0,-1,-v,v]]
def CutKernel (u v : K) (Q : MvPolynomial (Fin 8) K) : Prop :=
  ∀ i h, h ∈ cutB i → ∀ j, j ∈ cutB i →
    pderiv h (directional (cutD u v i) Q) = pderiv j (directional (cutD u v i) Q)

theorem cut_coeff {u v : K} {Q : MvPolynomial (Fin 8) K} (hQ : CutKernel u v Q)
    (i : Fin 3) (h j : Fin 8) (T : Finset (Fin 8)) (hh : h ∈ cutB i) (hj : j ∈ cutB i) :
    (pderiv h (directional (cutD u v i) Q)).coeff (Multiaffine.squarefreeExponent T) -
      (pderiv j (directional (cutD u v i) Q)).coeff (Multiaffine.squarefreeExponent T) = 0 :=
  sub_eq_zero.mpr (congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent T)) (hQ i h hh j hj))

/-- The coefficient tests giving the 138 input rows, before any elimination. -/
def rowTest : Fin 138 → Fin 3 × Fin 8 × Fin 8 × Finset (Fin 8) :=
  ![(0, 0, 2, {1, 2}), (0, 0, 3, {1, 3}),
    (0, 0, 6, {1, 6}), (0, 0, 2, {2, 3}),
    (0, 0, 2, {2, 4}), (0, 0, 2, {2, 5}),
    (0, 0, 2, {2, 6}), (0, 0, 2, {2, 7}),
    (0, 0, 3, {3, 4}), (0, 0, 3, {3, 5}),
    (0, 0, 3, {3, 6}), (0, 0, 3, {3, 7}),
    (0, 0, 6, {4, 6}), (0, 0, 6, {5, 6}),
    (0, 0, 6, {6, 7}), (0, 2, 3, {1, 3}),
    (0, 2, 6, {1, 6}), (0, 3, 6, {1, 6}),
    (0, 2, 3, {3, 4}), (0, 2, 3, {3, 5}),
    (0, 2, 3, {3, 6}), (0, 2, 3, {3, 7}),
    (0, 2, 6, {4, 6}), (0, 2, 6, {5, 6}),
    (0, 2, 6, {6, 7}), (0, 3, 6, {4, 6}),
    (0, 3, 6, {5, 6}), (0, 3, 6, {6, 7}),
    (0, 2, 0, {1, 4}), (0, 3, 0, {1, 4}),
    (0, 6, 0, {1, 4}), (0, 2, 0, {1, 5}),
    (0, 3, 0, {1, 5}), (0, 6, 0, {1, 5}),
    (0, 2, 0, {1, 7}), (0, 3, 0, {1, 7}),
    (0, 6, 0, {1, 7}), (0, 2, 0, {4, 5}),
    (0, 3, 0, {4, 5}), (0, 6, 0, {4, 5}),
    (0, 2, 0, {4, 7}), (0, 3, 0, {4, 7}),
    (0, 6, 0, {4, 7}), (0, 2, 0, {5, 7}),
    (0, 3, 0, {5, 7}), (0, 6, 0, {5, 7}),
    (1, 0, 1, {1, 2}), (1, 0, 1, {1, 3}),
    (1, 0, 1, {1, 4}), (1, 0, 1, {1, 5}),
    (1, 0, 1, {1, 6}), (1, 0, 1, {1, 7}),
    (1, 0, 3, {2, 3}), (1, 0, 5, {2, 5}),
    (1, 0, 3, {3, 4}), (1, 0, 3, {3, 5}),
    (1, 0, 3, {3, 6}), (1, 0, 3, {3, 7}),
    (1, 0, 5, {4, 5}), (1, 0, 5, {5, 6}),
    (1, 0, 5, {5, 7}), (1, 1, 3, {2, 3}),
    (1, 1, 5, {2, 5}), (1, 1, 3, {3, 4}),
    (1, 1, 3, {3, 5}), (1, 1, 3, {3, 6}),
    (1, 1, 3, {3, 7}), (1, 1, 5, {4, 5}),
    (1, 1, 5, {5, 6}), (1, 1, 5, {5, 7}),
    (1, 3, 5, {2, 5}), (1, 3, 5, {4, 5}),
    (1, 3, 5, {5, 6}), (1, 3, 5, {5, 7}),
    (1, 1, 0, {2, 4}), (1, 3, 0, {2, 4}),
    (1, 5, 0, {2, 4}), (1, 1, 0, {2, 6}),
    (1, 3, 0, {2, 6}), (1, 5, 0, {2, 6}),
    (1, 1, 0, {2, 7}), (1, 3, 0, {2, 7}),
    (1, 5, 0, {2, 7}), (1, 1, 0, {4, 6}),
    (1, 3, 0, {4, 6}), (1, 5, 0, {4, 6}),
    (1, 1, 0, {4, 7}), (1, 3, 0, {4, 7}),
    (1, 5, 0, {4, 7}), (1, 1, 0, {6, 7}),
    (1, 3, 0, {6, 7}), (1, 5, 0, {6, 7}),
    (2, 0, 1, {1, 2}), (2, 0, 1, {1, 3}),
    (2, 0, 1, {1, 4}), (2, 0, 1, {1, 5}),
    (2, 0, 1, {1, 6}), (2, 0, 1, {1, 7}),
    (2, 0, 2, {2, 3}), (2, 0, 2, {2, 4}),
    (2, 0, 2, {2, 5}), (2, 0, 2, {2, 6}),
    (2, 0, 2, {2, 7}), (2, 0, 4, {3, 4}),
    (2, 0, 4, {4, 5}), (2, 0, 4, {4, 6}),
    (2, 0, 4, {4, 7}), (2, 1, 2, {2, 3}),
    (2, 1, 2, {2, 4}), (2, 1, 2, {2, 5}),
    (2, 1, 2, {2, 6}), (2, 1, 2, {2, 7}),
    (2, 1, 4, {3, 4}), (2, 1, 4, {4, 5}),
    (2, 1, 4, {4, 6}), (2, 1, 4, {4, 7}),
    (2, 2, 4, {3, 4}), (2, 2, 4, {4, 5}),
    (2, 2, 4, {4, 6}), (2, 2, 4, {4, 7}),
    (2, 1, 0, {3, 5}), (2, 2, 0, {3, 5}),
    (2, 4, 0, {3, 5}), (2, 1, 0, {3, 6}),
    (2, 2, 0, {3, 6}), (2, 4, 0, {3, 6}),
    (2, 1, 0, {3, 7}), (2, 2, 0, {3, 7}),
    (2, 4, 0, {3, 7}), (2, 1, 0, {5, 6}),
    (2, 2, 0, {5, 6}), (2, 4, 0, {5, 6}),
    (2, 1, 0, {5, 7}), (2, 2, 0, {5, 7}),
    (2, 4, 0, {5, 7}), (2, 1, 0, {6, 7}),
    (2, 2, 0, {6, 7}), (2, 4, 0, {6, 7})]

theorem rowTest_ok : ∀ i : Fin 138, (rowTest i).2.1 ∈ cutB (rowTest i).1 ∧
    (rowTest i).2.2.1 ∈ cutB (rowTest i).1 := by decide

/-- A fixed coordinate representation avoids any dependence on insertion order. -/
theorem squarefreeExponent_fin8 (S : Finset (Fin 8)) :
    Multiaffine.squarefreeExponent S =
      ∑ i : Fin 8, Finsupp.single i (if i ∈ S then 1 else 0) := by
  ext i
  simp [Multiaffine.squarefreeExponent_apply, Finsupp.single_apply]

/-- Coefficient extraction for cut 0. -/
theorem cut_rows_0 {u v : K} {Q : MvPolynomial (Fin 8) K} (hQ : PolyMA Q)
    (h : CutKernel u v Q) (i : Fin 46) :
    quarticRows u v (quarticCoeffs Q) ⟨i.val, by omega⟩ = 0 := by
  let j : Fin 138 := ⟨i.val, by omega⟩
  have he := cut_coeff h (rowTest j).1 (rowTest j).2.1 (rowTest j).2.2.1
    (rowTest j).2.2.2 (rowTest_ok j).1 (rowTest_ok j).2
  fin_cases i <;>
    (dsimp only [j, rowTest, quarticRows, quarticCoeffs, quarticSupport] at he ⊢
     simp [cutD, directional, coeff_C_mul, Fin.sum_univ_succ, coeff_mixed hQ] at he ⊢
     simp [squarefreeExponent_fin8, Fin.sum_univ_succ] at he ⊢
     linear_combination he)

/-- Coefficient extraction for cut 1. -/
theorem cut_rows_1 {u v : K} {Q : MvPolynomial (Fin 8) K} (hQ : PolyMA Q)
    (h : CutKernel u v Q) (i : Fin 46) :
    quarticRows u v (quarticCoeffs Q) ⟨46 + i.val, by omega⟩ = 0 := by
  let j : Fin 138 := ⟨46 + i.val, by omega⟩
  have he := cut_coeff h (rowTest j).1 (rowTest j).2.1 (rowTest j).2.2.1
    (rowTest j).2.2.2 (rowTest_ok j).1 (rowTest_ok j).2
  fin_cases i <;>
    (dsimp only [j, rowTest, quarticRows, quarticCoeffs, quarticSupport] at he ⊢
     simp [cutD, directional, coeff_C_mul, Fin.sum_univ_succ, coeff_mixed hQ] at he ⊢
     simp [squarefreeExponent_fin8, Fin.sum_univ_succ] at he ⊢
     linear_combination he)

/-- Coefficient extraction for cut 2. -/
theorem cut_rows_2 {u v : K} {Q : MvPolynomial (Fin 8) K} (hQ : PolyMA Q)
    (h : CutKernel u v Q) (i : Fin 46) :
    quarticRows u v (quarticCoeffs Q) ⟨92 + i.val, by omega⟩ = 0 := by
  let j : Fin 138 := ⟨92 + i.val, by omega⟩
  have he := cut_coeff h (rowTest j).1 (rowTest j).2.1 (rowTest j).2.2.1
    (rowTest j).2.2.2 (rowTest_ok j).1 (rowTest_ok j).2
  fin_cases i <;>
    (dsimp only [j, rowTest, quarticRows, quarticCoeffs, quarticSupport] at he ⊢
     simp [cutD, directional, coeff_C_mul, Fin.sum_univ_succ, coeff_mixed hQ] at he ⊢
     simp [squarefreeExponent_fin8, Fin.sum_univ_succ] at he ⊢
     linear_combination he)

/-- All 138 sparse rows follow from the three rescaled unrestricted cut systems. -/
theorem cut_rows {u v : K} {Q : MvPolynomial (Fin 8) K} (hQ : PolyMA Q)
    (h : CutKernel u v Q) (i : Fin 138) : quarticRows u v (quarticCoeffs Q) i = 0 := by
  by_cases h0 : i.val < 46
  · exact cut_rows_0 hQ h ⟨i.val, h0⟩
  by_cases h1 : i.val < 92
  · have hi : (⟨46 + (i.val - 46), by omega⟩ : Fin 138) = i := by
      apply Fin.ext; dsimp; omega
    simpa only [hi] using cut_rows_1 hQ h ⟨i.val - 46, by omega⟩
  · have hi : (⟨92 + (i.val - 92), by omega⟩ : Fin 138) = i := by
      apply Fin.ext; dsimp; omega
    simpa only [hi] using cut_rows_2 hQ h ⟨i.val - 92, by omega⟩


/-- Unrestricted cut equations commute with every further partial derivative. -/
theorem CutKernel.partial {u v : K} {Q : MvPolynomial (Fin 8) K}
    (hK : CutKernel u v Q) (l : Fin 8) : CutKernel u v (pderiv l Q) := by
  intro i h hh j hj
  have he := congrArg (pderiv l) (hK i h hh j hj)
  simpa only [pderiv_comm l, directional_partial] using he

/-- Every homogeneous multiaffine kernel of the rescaled unrestricted cuts in degree
at least four is zero, including all of degrees four through eight. -/
theorem cutKernel_zero [CharZero K] {u v : K} (hu : u ≠ 0) (hv : v ≠ 0)
    {Q : MvPolynomial (Fin 8) K} {k : ℕ} (hk : 4 ≤ k)
    (hQ : PolyMA Q) (hQh : Q.IsHomogeneous k) (hK : CutKernel u v Q) : Q = 0 :=
  homogeneous_kernel_of_quartics (CutKernel u v) (fun _ h j ↦ h.partial j)
    (fun _ hMA hHom h ↦ quartic_eq_zero hu hv hMA hHom (cut_rows hMA h))
    k hk Q hQ hQh hK

/-- The high-degree conclusion also follows from cut equations initially known only
on a full-support hyperplane; the removal is performed before the degree descent. -/
theorem cutKernel_of_hyperplane [Infinite K] {u v : K} {Q : MvPolynomial (Fin 8) K}
    {k : ℕ} (hk : 4 ≤ k) (hQ : PolyMA Q) (hQh : Q.IsHomogeneous k)
    {c : Fin 8 → K} (hc : ∀ j, c j ≠ 0)
    (h : ∀ i a, a ∈ cutB i → ∀ b, b ∈ cutB i → ∀ x : Fin 8 → K,
      (∑ j, c j * x j) = 0 → eval x (pderiv a (directional (cutD u v i) Q) -
        pderiv b (directional (cutD u v i) Q)) = 0) : CutKernel u v Q := by
  intro i a ha b hb
  apply sub_eq_zero.mp
  exact eq_zero_of_linearForm_dvd
    (O2Thm5Tower.polyMA_sub (polyMA_partial (directional_polyMA hQ _) a)
      (polyMA_partial (directional_polyMA hQ _) b))
    ((directional_homogeneous hQh _).pderiv.sub (directional_homogeneous hQh _).pderiv)
    (by omega) hc (linearForm_dvd_of_vanish c (hc 0) _ (h i a ha b hb))

end

end IntegrableSystems.CubeType.O2UniformQuartic
