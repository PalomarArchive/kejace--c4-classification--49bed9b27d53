module

public import IntegrableSystems.Classification.CubeTypeSparseInitial

/-!
# A necessary coefficient relation on the full homogeneous cubic space

This module uses all 56 squarefree cubic monomials, with no straight-limit or
symmetry restriction. A weighted one-variable substitution in one cleared cross
forces a product of four coefficient powers to vanish. Zero coefficients are
allowed throughout the certificate. This is a necessary relation, not the C3
classification or an exclusion of all full-support cubics.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.CubeType.HomCubicInitial

open Polynomial Finset CubicFamilies
open SymmetricOctic (lowerVecVal)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Lexicographic list of all squarefree cubic supports in the eight slots. -/
def support : Fin 56 → Finset (Fin 8) :=
  ![{0, 1, 2},
    {0, 1, 3},
    {0, 1, 4},
    {0, 1, 5},
    {0, 1, 6},
    {0, 1, 7},
    {0, 2, 3},
    {0, 2, 4},
    {0, 2, 5},
    {0, 2, 6},
    {0, 2, 7},
    {0, 3, 4},
    {0, 3, 5},
    {0, 3, 6},
    {0, 3, 7},
    {0, 4, 5},
    {0, 4, 6},
    {0, 4, 7},
    {0, 5, 6},
    {0, 5, 7},
    {0, 6, 7},
    {1, 2, 3},
    {1, 2, 4},
    {1, 2, 5},
    {1, 2, 6},
    {1, 2, 7},
    {1, 3, 4},
    {1, 3, 5},
    {1, 3, 6},
    {1, 3, 7},
    {1, 4, 5},
    {1, 4, 6},
    {1, 4, 7},
    {1, 5, 6},
    {1, 5, 7},
    {1, 6, 7},
    {2, 3, 4},
    {2, 3, 5},
    {2, 3, 6},
    {2, 3, 7},
    {2, 4, 5},
    {2, 4, 6},
    {2, 4, 7},
    {2, 5, 6},
    {2, 5, 7},
    {2, 6, 7},
    {3, 4, 5},
    {3, 4, 6},
    {3, 4, 7},
    {3, 5, 6},
    {3, 5, 7},
    {3, 6, 7},
    {4, 5, 6},
    {4, 5, 7},
    {4, 6, 7},
    {5, 6, 7}]

/-- Every listed support has three vertices. -/
theorem support_card : ∀ i : Fin 56, (support i).card = 3 := by decide

/-- Every squarefree cubic monomial occurs in the list. -/
theorem support_covers : ∀ S : Finset (Fin 8), S.card = 3 → ∃ i, support i = S := by decide

/-- The full 56-coefficient homogeneous cubic equation. -/
def equation {R : Type*} [CommRing R] (c : Fin 56 → R) : (Fin 8 → R) → R :=
  sparseEquation (List.ofFn fun i ↦ (support i, c i))

/-- Pair homogenization of the full cubic equation. -/
def form {R : Type*} [CommRing R] (c : Fin 56 → R) :=
  sparseForm (List.ofFn fun i ↦ (support i, c i))

def weights : Fin 11 → ℕ := ![8, 0, 3, 5, 2, 9, 1, 4, 7, 10, 6]

def packet {R : Type*} [CommRing R] : Fin 11 → R[X] :=
  fun i ↦ X ^ weights i

variable {R : Type*} [CommRing R] (c : Fin 56 → R)

private theorem lowerA_0 : LowestCoefficient.Initial
    (lowerAG (form (fun i ↦ C (c i))) packet 1 0) 1 (c 34) := by
  have hn : ∀ k, LowestCoefficient.Initial ((lowerVecVal (packet (R := R)) 1 0) k) (![8, 0, 3, 5, 9, 1, 7, 0] k) (![1, 1, 1, 1, 1, 1, 1, 1] k) := by
    intro k
    fin_cases k
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 8
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 0
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 3
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 5
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 9
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 1
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 7
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.one (R := R)
  have hd : ∀ k, LowestCoefficient.Initial ((lowerVecVal (1 : Fin 11 → R[X]) 0 0) k) (![0, 0, 0, 0, 0, 0, 0, 1000] k) (![1, 1, 1, 1, 1, 1, 1, 0] k) := by
    intro k
    fin_cases k
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.zero (R := R) 1000
  have h := sparseForm_initial support c (lowerVecVal (packet (R := R)) 1 0) (lowerVecVal (1 : Fin 11 → R[X]) 0 0) ![8, 0, 3, 5, 9, 1, 7, 0] ![0, 0, 0, 0, 0, 0, 0, 1000]
    ![1, 1, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 0] hn hd 34 (by decide)
  simpa [lowerAG, form, support, Fin.sum_univ_eight, Fin.prod_univ_eight] using h

private theorem lowerB_0 : LowestCoefficient.Initial
    (lowerBG (form (fun i ↦ C (c i))) packet 1 0) 4 (c 23) := by
  have hn : ∀ k, LowestCoefficient.Initial ((lowerVecVal (packet (R := R)) 0 0) k) (![8, 0, 3, 5, 9, 1, 7, 1000] k) (![1, 1, 1, 1, 1, 1, 1, 0] k) := by
    intro k
    fin_cases k
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 8
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 0
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 3
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 5
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 9
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 1
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 7
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.zero (R := R) 1000
  have hd : ∀ k, LowestCoefficient.Initial ((lowerVecVal (1 : Fin 11 → R[X]) 1 0) k) (![0, 0, 0, 0, 0, 0, 0, 0] k) (![1, 1, 1, 1, 1, 1, 1, 1] k) := by
    intro k
    fin_cases k
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
  have h := sparseForm_initial support c (lowerVecVal (packet (R := R)) 0 0) (lowerVecVal (1 : Fin 11 → R[X]) 1 0) ![8, 0, 3, 5, 9, 1, 7, 1000] ![0, 0, 0, 0, 0, 0, 0, 0]
    ![1, 1, 1, 1, 1, 1, 1, 0] ![1, 1, 1, 1, 1, 1, 1, 1] hn hd 23 (by decide)
  simpa [lowerBG, form, support, Fin.sum_univ_eight, Fin.prod_univ_eight] using h

private theorem lowerA_1 : LowestCoefficient.Initial
    (lowerAG (form (fun i ↦ C (c i))) packet 1 1) 2 (c 29) := by
  have hn : ∀ k, LowestCoefficient.Initial ((lowerVecVal (packet (R := R)) 1 1) k) (![8, 0, 3, 2, 9, 4, 10, 0] k) (![1, 1, 1, 1, 1, 1, 1, 1] k) := by
    intro k
    fin_cases k
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 8
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 0
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 3
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 2
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 9
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 4
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 10
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.one (R := R)
  have hd : ∀ k, LowestCoefficient.Initial ((lowerVecVal (1 : Fin 11 → R[X]) 0 1) k) (![0, 0, 0, 0, 0, 0, 0, 1000] k) (![1, 1, 1, 1, 1, 1, 1, 0] k) := by
    intro k
    fin_cases k
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.zero (R := R) 1000
  have h := sparseForm_initial support c (lowerVecVal (packet (R := R)) 1 1) (lowerVecVal (1 : Fin 11 → R[X]) 0 1) ![8, 0, 3, 2, 9, 4, 10, 0] ![0, 0, 0, 0, 0, 0, 0, 1000]
    ![1, 1, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 0] hn hd 29 (by decide)
  simpa [lowerAG, form, support, Fin.sum_univ_eight, Fin.prod_univ_eight] using h

private theorem lowerB_1 : LowestCoefficient.Initial
    (lowerBG (form (fun i ↦ C (c i))) packet 1 1) 5 (c 21) := by
  have hn : ∀ k, LowestCoefficient.Initial ((lowerVecVal (packet (R := R)) 0 1) k) (![8, 0, 3, 2, 9, 4, 10, 1000] k) (![1, 1, 1, 1, 1, 1, 1, 0] k) := by
    intro k
    fin_cases k
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 8
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 0
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 3
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 2
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 9
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 4
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 10
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.zero (R := R) 1000
  have hd : ∀ k, LowestCoefficient.Initial ((lowerVecVal (1 : Fin 11 → R[X]) 1 1) k) (![0, 0, 0, 0, 0, 0, 0, 0] k) (![1, 1, 1, 1, 1, 1, 1, 1] k) := by
    intro k
    fin_cases k
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
  have h := sparseForm_initial support c (lowerVecVal (packet (R := R)) 0 1) (lowerVecVal (1 : Fin 11 → R[X]) 1 1) ![8, 0, 3, 2, 9, 4, 10, 1000] ![0, 0, 0, 0, 0, 0, 0, 0]
    ![1, 1, 1, 1, 1, 1, 1, 0] ![1, 1, 1, 1, 1, 1, 1, 1] hn hd 21 (by decide)
  simpa [lowerBG, form, support, Fin.sum_univ_eight, Fin.prod_univ_eight] using h

private theorem lowerA_2 : LowestCoefficient.Initial
    (lowerAG (form (fun i ↦ C (c i))) packet 1 2) 1 (c 32) := by
  have hn : ∀ k, LowestCoefficient.Initial ((lowerVecVal (packet (R := R)) 1 2) k) (![8, 0, 5, 2, 1, 4, 6, 0] k) (![1, 1, 1, 1, 1, 1, 1, 1] k) := by
    intro k
    fin_cases k
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 8
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 0
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 5
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 2
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 1
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 4
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 6
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.one (R := R)
  have hd : ∀ k, LowestCoefficient.Initial ((lowerVecVal (1 : Fin 11 → R[X]) 0 2) k) (![0, 0, 0, 0, 0, 0, 0, 1000] k) (![1, 1, 1, 1, 1, 1, 1, 0] k) := by
    intro k
    fin_cases k
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.zero (R := R) 1000
  have h := sparseForm_initial support c (lowerVecVal (packet (R := R)) 1 2) (lowerVecVal (1 : Fin 11 → R[X]) 0 2) ![8, 0, 5, 2, 1, 4, 6, 0] ![0, 0, 0, 0, 0, 0, 0, 1000]
    ![1, 1, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 0] hn hd 32 (by decide)
  simpa [lowerAG, form, support, Fin.sum_univ_eight, Fin.prod_univ_eight] using h

private theorem lowerB_2 : LowestCoefficient.Initial
    (lowerBG (form (fun i ↦ C (c i))) packet 1 2) 3 (c 26) := by
  have hn : ∀ k, LowestCoefficient.Initial ((lowerVecVal (packet (R := R)) 0 2) k) (![8, 0, 5, 2, 1, 4, 6, 1000] k) (![1, 1, 1, 1, 1, 1, 1, 0] k) := by
    intro k
    fin_cases k
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 8
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 0
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 5
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 2
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 1
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 4
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 6
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.zero (R := R) 1000
  have hd : ∀ k, LowestCoefficient.Initial ((lowerVecVal (1 : Fin 11 → R[X]) 1 2) k) (![0, 0, 0, 0, 0, 0, 0, 0] k) (![1, 1, 1, 1, 1, 1, 1, 1] k) := by
    intro k
    fin_cases k
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
  have h := sparseForm_initial support c (lowerVecVal (packet (R := R)) 0 2) (lowerVecVal (1 : Fin 11 → R[X]) 1 2) ![8, 0, 5, 2, 1, 4, 6, 1000] ![0, 0, 0, 0, 0, 0, 0, 0]
    ![1, 1, 1, 1, 1, 1, 1, 0] ![1, 1, 1, 1, 1, 1, 1, 1] hn hd 26 (by decide)
  simpa [lowerBG, form, support, Fin.sum_univ_eight, Fin.prod_univ_eight] using h

private theorem lowerA_3 : LowestCoefficient.Initial
    (lowerAG (form (fun i ↦ C (c i))) packet 1 3) 5 (c 29) := by
  have hn : ∀ k, LowestCoefficient.Initial ((lowerVecVal (packet (R := R)) 1 3) k) (![8, 3, 5, 2, 7, 10, 6, 0] k) (![1, 1, 1, 1, 1, 1, 1, 1] k) := by
    intro k
    fin_cases k
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 8
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 3
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 5
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 2
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 7
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 10
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 6
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.one (R := R)
  have hd : ∀ k, LowestCoefficient.Initial ((lowerVecVal (1 : Fin 11 → R[X]) 0 3) k) (![0, 0, 0, 0, 0, 0, 0, 1000] k) (![1, 1, 1, 1, 1, 1, 1, 0] k) := by
    intro k
    fin_cases k
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.zero (R := R) 1000
  have h := sparseForm_initial support c (lowerVecVal (packet (R := R)) 1 3) (lowerVecVal (1 : Fin 11 → R[X]) 0 3) ![8, 3, 5, 2, 7, 10, 6, 0] ![0, 0, 0, 0, 0, 0, 0, 1000]
    ![1, 1, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 0] hn hd 29 (by decide)
  simpa [lowerAG, form, support, Fin.sum_univ_eight, Fin.prod_univ_eight] using h

private theorem lowerB_3 : LowestCoefficient.Initial
    (lowerBG (form (fun i ↦ C (c i))) packet 1 3) 10 (c 21) := by
  have hn : ∀ k, LowestCoefficient.Initial ((lowerVecVal (packet (R := R)) 0 3) k) (![8, 3, 5, 2, 7, 10, 6, 1000] k) (![1, 1, 1, 1, 1, 1, 1, 0] k) := by
    intro k
    fin_cases k
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 8
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 3
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 5
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 2
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 7
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 10
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.X_pow (R := R) 6
    · simpa [packet, weights, lowerVecVal] using LowestCoefficient.Initial.zero (R := R) 1000
  have hd : ∀ k, LowestCoefficient.Initial ((lowerVecVal (1 : Fin 11 → R[X]) 1 3) k) (![0, 0, 0, 0, 0, 0, 0, 0] k) (![1, 1, 1, 1, 1, 1, 1, 1] k) := by
    intro k
    fin_cases k
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
    · simpa [lowerVecVal] using LowestCoefficient.Initial.one (R := R)
  have h := sparseForm_initial support c (lowerVecVal (packet (R := R)) 0 3) (lowerVecVal (1 : Fin 11 → R[X]) 1 3) ![8, 3, 5, 2, 7, 10, 6, 1000] ![0, 0, 0, 0, 0, 0, 0, 0]
    ![1, 1, 1, 1, 1, 1, 1, 0] ![1, 1, 1, 1, 1, 1, 1, 1] hn hd 21 (by decide)
  simpa [lowerBG, form, support, Fin.sum_univ_eight, Fin.prod_univ_eight] using h

private theorem upperA_0 : LowestCoefficient.Initial
    (upperAG (form (fun i ↦ C (c i))) packet 1 0) 5 (c 10 * ((1) * (1) * (1) * (1) * (c 34) * (c 29) * (c 32) * (1))) := by
  have hn : ∀ k, LowestCoefficient.Initial ((upperNG (form (fun i ↦ C (c i))) packet 1 1 0) k) (![0, 9, 1, 4, 4, 5, 3, 0] k) (![1, 1, 1, 1, -(c 23), -(c 21), -(c 26), 1] k) := by
    intro k
    fin_cases k
    · simpa [upperNG, packet, weights] using LowestCoefficient.Initial.X_pow (R := R) 0
    · simpa [upperNG, packet, weights] using LowestCoefficient.Initial.X_pow (R := R) 9
    · simpa [upperNG, packet, weights] using LowestCoefficient.Initial.X_pow (R := R) 1
    · simpa [upperNG, packet, weights] using LowestCoefficient.Initial.X_pow (R := R) 4
    · simpa [upperNG, packet, weights] using (lowerB_0 c).neg
    · simpa [upperNG, packet, weights] using (lowerB_1 c).neg
    · simpa [upperNG, packet, weights] using (lowerB_2 c).neg
    · simpa [upperNG, packet, weights] using LowestCoefficient.Initial.one (R := R)
  have hd : ∀ k, LowestCoefficient.Initial ((upperDG (form (fun i ↦ C (c i))) packet 1 0 0) k) (![0, 0, 0, 0, 1, 2, 1, 1000] k) (![1, 1, 1, 1, c 34, c 29, c 32, 0] k) := by
    intro k
    fin_cases k
    · simpa [upperDG] using LowestCoefficient.Initial.one (R := R)
    · simpa [upperDG] using LowestCoefficient.Initial.one (R := R)
    · simpa [upperDG] using LowestCoefficient.Initial.one (R := R)
    · simpa [upperDG] using LowestCoefficient.Initial.one (R := R)
    · simpa [upperDG] using lowerA_0 c
    · simpa [upperDG] using lowerA_1 c
    · simpa [upperDG] using lowerA_2 c
    · simpa [upperDG] using LowestCoefficient.Initial.zero (R := R) 1000
  have h := sparseForm_initial support c (upperNG (form (fun i ↦ C (c i))) packet 1 1 0) (upperDG (form (fun i ↦ C (c i))) packet 1 0 0) ![0, 9, 1, 4, 4, 5, 3, 0] ![0, 0, 0, 0, 1, 2, 1, 1000]
    ![1, 1, 1, 1, -(c 23), -(c 21), -(c 26), 1] ![1, 1, 1, 1, c 34, c 29, c 32, 0] hn hd 10 (by decide)
  simpa [upperAG, form, support, Fin.sum_univ_eight, Fin.prod_univ_eight] using h

private theorem upperB_0 : LowestCoefficient.Initial
    (upperBG (form (fun i ↦ C (c i))) packet 1 0) 7 (c 9 * ((1) * (1) * (1) * (1) * (c 34) * (c 29) * (-(c 26)) * (1))) := by
  have hn : ∀ k, LowestCoefficient.Initial ((upperNG (form (fun i ↦ C (c i))) packet 1 0 0) k) (![0, 9, 1, 4, 4, 5, 3, 1000] k) (![1, 1, 1, 1, -(c 23), -(c 21), -(c 26), 0] k) := by
    intro k
    fin_cases k
    · simpa [upperNG, packet, weights] using LowestCoefficient.Initial.X_pow (R := R) 0
    · simpa [upperNG, packet, weights] using LowestCoefficient.Initial.X_pow (R := R) 9
    · simpa [upperNG, packet, weights] using LowestCoefficient.Initial.X_pow (R := R) 1
    · simpa [upperNG, packet, weights] using LowestCoefficient.Initial.X_pow (R := R) 4
    · simpa [upperNG, packet, weights] using (lowerB_0 c).neg
    · simpa [upperNG, packet, weights] using (lowerB_1 c).neg
    · simpa [upperNG, packet, weights] using (lowerB_2 c).neg
    · simpa [upperNG, packet, weights] using LowestCoefficient.Initial.zero (R := R) 1000
  have hd : ∀ k, LowestCoefficient.Initial ((upperDG (form (fun i ↦ C (c i))) packet 1 1 0) k) (![0, 0, 0, 0, 1, 2, 1, 0] k) (![1, 1, 1, 1, c 34, c 29, c 32, 1] k) := by
    intro k
    fin_cases k
    · simpa [upperDG] using LowestCoefficient.Initial.one (R := R)
    · simpa [upperDG] using LowestCoefficient.Initial.one (R := R)
    · simpa [upperDG] using LowestCoefficient.Initial.one (R := R)
    · simpa [upperDG] using LowestCoefficient.Initial.one (R := R)
    · simpa [upperDG] using lowerA_0 c
    · simpa [upperDG] using lowerA_1 c
    · simpa [upperDG] using lowerA_2 c
    · simpa [upperDG] using LowestCoefficient.Initial.one (R := R)
  have h := sparseForm_initial support c (upperNG (form (fun i ↦ C (c i))) packet 1 0 0) (upperDG (form (fun i ↦ C (c i))) packet 1 1 0) ![0, 9, 1, 4, 4, 5, 3, 1000] ![0, 0, 0, 0, 1, 2, 1, 0]
    ![1, 1, 1, 1, -(c 23), -(c 21), -(c 26), 0] ![1, 1, 1, 1, c 34, c 29, c 32, 1] hn hd 9 (by decide)
  simpa [upperBG, form, support, Fin.sum_univ_eight, Fin.prod_univ_eight] using h

private theorem upperA_2 : LowestCoefficient.Initial
    (upperAG (form (fun i ↦ C (c i))) packet 1 2) 10 (c 34 * ((1) * (1) * (1) * (1) * (c 34) * (-(c 26)) * (c 29) * (1))) := by
  have hn : ∀ k, LowestCoefficient.Initial ((upperNG (form (fun i ↦ C (c i))) packet 1 1 2) k) (![5, 1, 7, 6, 4, 3, 10, 0] k) (![1, 1, 1, 1, -(c 23), -(c 26), -(c 21), 1] k) := by
    intro k
    fin_cases k
    · simpa [upperNG, packet, weights] using LowestCoefficient.Initial.X_pow (R := R) 5
    · simpa [upperNG, packet, weights] using LowestCoefficient.Initial.X_pow (R := R) 1
    · simpa [upperNG, packet, weights] using LowestCoefficient.Initial.X_pow (R := R) 7
    · simpa [upperNG, packet, weights] using LowestCoefficient.Initial.X_pow (R := R) 6
    · simpa [upperNG, packet, weights] using (lowerB_0 c).neg
    · simpa [upperNG, packet, weights] using (lowerB_2 c).neg
    · simpa [upperNG, packet, weights] using (lowerB_3 c).neg
    · simpa [upperNG, packet, weights] using LowestCoefficient.Initial.one (R := R)
  have hd : ∀ k, LowestCoefficient.Initial ((upperDG (form (fun i ↦ C (c i))) packet 1 0 2) k) (![0, 0, 0, 0, 1, 1, 5, 1000] k) (![1, 1, 1, 1, c 34, c 32, c 29, 0] k) := by
    intro k
    fin_cases k
    · simpa [upperDG] using LowestCoefficient.Initial.one (R := R)
    · simpa [upperDG] using LowestCoefficient.Initial.one (R := R)
    · simpa [upperDG] using LowestCoefficient.Initial.one (R := R)
    · simpa [upperDG] using LowestCoefficient.Initial.one (R := R)
    · simpa [upperDG] using lowerA_0 c
    · simpa [upperDG] using lowerA_2 c
    · simpa [upperDG] using lowerA_3 c
    · simpa [upperDG] using LowestCoefficient.Initial.zero (R := R) 1000
  have h := sparseForm_initial support c (upperNG (form (fun i ↦ C (c i))) packet 1 1 2) (upperDG (form (fun i ↦ C (c i))) packet 1 0 2) ![5, 1, 7, 6, 4, 3, 10, 0] ![0, 0, 0, 0, 1, 1, 5, 1000]
    ![1, 1, 1, 1, -(c 23), -(c 26), -(c 21), 1] ![1, 1, 1, 1, c 34, c 32, c 29, 0] hn hd 34 (by decide)
  simpa [upperAG, form, support, Fin.sum_univ_eight, Fin.prod_univ_eight] using h

private theorem upperB_2 : LowestCoefficient.Initial
    (upperBG (form (fun i ↦ C (c i))) packet 1 2) 13 (c 30 * ((1) * (1) * (1) * (1) * (-(c 23)) * (-(c 26)) * (c 29) * (1))) := by
  have hn : ∀ k, LowestCoefficient.Initial ((upperNG (form (fun i ↦ C (c i))) packet 1 0 2) k) (![5, 1, 7, 6, 4, 3, 10, 1000] k) (![1, 1, 1, 1, -(c 23), -(c 26), -(c 21), 0] k) := by
    intro k
    fin_cases k
    · simpa [upperNG, packet, weights] using LowestCoefficient.Initial.X_pow (R := R) 5
    · simpa [upperNG, packet, weights] using LowestCoefficient.Initial.X_pow (R := R) 1
    · simpa [upperNG, packet, weights] using LowestCoefficient.Initial.X_pow (R := R) 7
    · simpa [upperNG, packet, weights] using LowestCoefficient.Initial.X_pow (R := R) 6
    · simpa [upperNG, packet, weights] using (lowerB_0 c).neg
    · simpa [upperNG, packet, weights] using (lowerB_2 c).neg
    · simpa [upperNG, packet, weights] using (lowerB_3 c).neg
    · simpa [upperNG, packet, weights] using LowestCoefficient.Initial.zero (R := R) 1000
  have hd : ∀ k, LowestCoefficient.Initial ((upperDG (form (fun i ↦ C (c i))) packet 1 1 2) k) (![0, 0, 0, 0, 1, 1, 5, 0] k) (![1, 1, 1, 1, c 34, c 32, c 29, 1] k) := by
    intro k
    fin_cases k
    · simpa [upperDG] using LowestCoefficient.Initial.one (R := R)
    · simpa [upperDG] using LowestCoefficient.Initial.one (R := R)
    · simpa [upperDG] using LowestCoefficient.Initial.one (R := R)
    · simpa [upperDG] using LowestCoefficient.Initial.one (R := R)
    · simpa [upperDG] using lowerA_0 c
    · simpa [upperDG] using lowerA_2 c
    · simpa [upperDG] using lowerA_3 c
    · simpa [upperDG] using LowestCoefficient.Initial.one (R := R)
  have h := sparseForm_initial support c (upperNG (form (fun i ↦ C (c i))) packet 1 0 2) (upperDG (form (fun i ↦ C (c i))) packet 1 1 2) ![5, 1, 7, 6, 4, 3, 10, 1000] ![0, 0, 0, 0, 1, 1, 5, 0]
    ![1, 1, 1, 1, -(c 23), -(c 26), -(c 21), 0] ![1, 1, 1, 1, c 34, c 32, c 29, 1] hn hd 30 (by decide)
  simpa [upperBG, form, support, Fin.sum_univ_eight, Fin.prod_univ_eight] using h

set_option maxHeartbeats 200000

/-- The power-17 coefficient of the chosen full cleared cross. -/
theorem cubic_cross_coeff :
    (crossG (form (fun i ↦ C (c i))) packet 1 0 2).coeff 17 =
      c 9 * c 26 ^ 2 * c 29 ^ 2 * c 34 ^ 3 := by
  have hl := (upperB_0 c).mul (upperA_2 c)
  have hr := ((upperB_2 c).mul (upperA_0 c)).lower (m := 17) (by decide)
  have h := hl.sub hr
  have hc := h.coeff
  simp only [Nat.reduceAdd] at hc
  unfold crossG
  with_reducible exact hc.trans (by ring)



/-- Generic agreement forces a coefficient product to vanish on the full cubic space.
The indices are lexicographic: 9 = 026, 26 = 134, 29 = 137, 34 = 157. -/
theorem coefficient_product_eq_zero {K : Type*} [Field K] [Infinite K]
    (c : Fin 56 → K) (h : GenericAgree (equation c)) :
    c 9 * c 26 ^ 2 * c 29 ^ 2 * c 34 ^ 3 = 0 := by
  have hzero : crossG (form (fun i ↦ C (c i))) packet 1 0 2 = 0 := by
    apply Polynomial.funext
    intro t
    have hf : ∀ n d : Fin 8 → K[X],
        Polynomial.evalRingHom t (form (fun i ↦ C (c i)) n d) =
          form c (fun i ↦ Polynomial.evalRingHom t (n i))
            (fun i ↦ Polynomial.evalRingHom t (d i)) := by
      intro n d
      simpa only [form, List.map_ofFn, Function.comp_def,
        Polynomial.coe_evalRingHom, Polynomial.eval_C] using
        sparseForm_map (Polynomial.evalRingHom t)
          (List.ofFn fun i ↦ (support i, C (c i))) n d
    have hm := crossG_map (H := form (fun i ↦ C (c i))) packet 1
      (Polynomial.evalRingHom t) hf 0 2
    have hg := (sparse_crosses_zero_of_genericAgree h (fun i ↦ t ^ weights i)).2.1
    have hn : (fun i : Fin 11 ↦ Polynomial.evalRingHom t (packet (R := K) i)) =
        (fun i ↦ t ^ weights i) := by
      funext i
      simp only [packet, Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X]
    have hd : (fun i : Fin 11 ↦ Polynomial.evalRingHom t ((1 : Fin 11 → K[X]) i)) = 1 := by
      funext i
      exact map_one _
    rw [hn, hd] at hm
    simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_zero] using hm.trans hg
  calc
    _ = (crossG (form (fun i ↦ C (c i))) packet 1 0 2).coeff 17 := by
      with_reducible exact (cubic_cross_coeff c).symm
    _ = 0 := by simpa only [Polynomial.coeff_zero] using congrArg (fun p : K[X] ↦ p.coeff 17) hzero

/-- At least one of four explicit cubic coefficients vanishes under generic agreement. -/
theorem coefficient_zero_cases {K : Type*} [Field K] [Infinite K]
    (c : Fin 56 → K) (h : GenericAgree (equation c)) :
    c 9 = 0 ∨ c 26 = 0 ∨ c 29 = 0 ∨ c 34 = 0 := by
  simpa only [mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0),
    pow_eq_zero_iff (by decide : 3 ≠ 0), or_assoc] using coefficient_product_eq_zero c h

end IntegrableSystems.CubeType.HomCubicInitial
