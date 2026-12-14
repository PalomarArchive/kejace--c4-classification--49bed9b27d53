module

public import IntegrableSystems.Classification.CubeTypeSparseInitialArithmetic

/-!
# Finite expression certificates for cleared cube crosses

The lower and upper face constructors are represented as ring expressions.
Polynomial interpretation agrees with the existing cleared-cross formulas,
so executable initial arithmetic can produce necessary coefficient conditions.
No leading coefficient is assumed nonzero, and no classification is asserted.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.CubicFamilies

open Polynomial LowestCoefficient
open SymmetricOctic (lowerVecVal)

variable {R ι : Type*} [CommRing R]

/-- The constant part of a lower face as a finite ring expression. -/
def lowerExprB (H : (Fin 8 → InitialExpr R ι) → (Fin 8 → InitialExpr R ι) → InitialExpr R ι)
    (n e : Fin 11 → InitialExpr R ι) (i : Fin 4) : InitialExpr R ι :=
  H (lowerVecVal n InitialExpr.zero i) (lowerVecVal e (InitialExpr.constant 1) i)

/-- The last-slot slope of a lower face as a finite ring expression. -/
def lowerExprA (H : (Fin 8 → InitialExpr R ι) → (Fin 8 → InitialExpr R ι) → InitialExpr R ι)
    (n e : Fin 11 → InitialExpr R ι) (i : Fin 4) : InitialExpr R ι :=
  H (lowerVecVal n (InitialExpr.constant 1) i) (lowerVecVal e InitialExpr.zero i)

private theorem polynomial_lowerVec (n : Fin 11 → InitialExpr R ι) (c : InitialExpr R ι)
    (x : ι → R[X]) (i : Fin 4) :
    (fun k ↦ (lowerVecVal n c i k).polynomial x) =
      lowerVecVal (fun k ↦ (n k).polynomial x) (c.polynomial x) i := by
  funext k
  fin_cases i <;> fin_cases k <;> rfl

private theorem polynomial_lowerExprB
    (H : (Fin 8 → InitialExpr R ι) → (Fin 8 → InitialExpr R ι) → InitialExpr R ι)
    (P : (Fin 8 → R[X]) → (Fin 8 → R[X]) → R[X]) (x : ι → R[X])
    (hH : ∀ n e, (H n e).polynomial x =
      P (fun k ↦ (n k).polynomial x) (fun k ↦ (e k).polynomial x))
    (n e : Fin 11 → InitialExpr R ι) (i : Fin 4) :
    (lowerExprB H n e i).polynomial x =
      lowerBG P (fun k ↦ (n k).polynomial x) (fun k ↦ (e k).polynomial x) i := by
  simp only [lowerExprB, hH, polynomial_lowerVec, InitialExpr.polynomial, map_one, lowerBG]

private theorem polynomial_lowerExprA
    (H : (Fin 8 → InitialExpr R ι) → (Fin 8 → InitialExpr R ι) → InitialExpr R ι)
    (P : (Fin 8 → R[X]) → (Fin 8 → R[X]) → R[X]) (x : ι → R[X])
    (hH : ∀ n e, (H n e).polynomial x =
      P (fun k ↦ (n k).polynomial x) (fun k ↦ (e k).polynomial x))
    (n e : Fin 11 → InitialExpr R ι) (i : Fin 4) :
    (lowerExprA H n e i).polynomial x =
      lowerAG P (fun k ↦ (n k).polynomial x) (fun k ↦ (e k).polynomial x) i := by
  simp only [lowerExprA, hH, polynomial_lowerVec, InitialExpr.polynomial, map_one, lowerAG]

/-- Upper-face numerators before division, as finite expressions. -/
def upperExprN (H : (Fin 8 → InitialExpr R ι) → (Fin 8 → InitialExpr R ι) → InitialExpr R ι)
    (n e : Fin 11 → InitialExpr R ι) (c : InitialExpr R ι) : Fin 4 → Fin 8 → InitialExpr R ι :=
  ![![n 1, n 5, n 6, n 7, (lowerExprB H n e 0).neg, (lowerExprB H n e 1).neg,
      (lowerExprB H n e 2).neg, c],
    ![n 2, n 5, n 8, n 9, (lowerExprB H n e 0).neg, (lowerExprB H n e 1).neg,
      (lowerExprB H n e 3).neg, c],
    ![n 3, n 6, n 8, n 10, (lowerExprB H n e 0).neg, (lowerExprB H n e 2).neg,
      (lowerExprB H n e 3).neg, c],
    ![n 4, n 7, n 9, n 10, (lowerExprB H n e 1).neg, (lowerExprB H n e 2).neg,
      (lowerExprB H n e 3).neg, c]]

/-- Upper-face denominators before division, as finite expressions. -/
def upperExprD (H : (Fin 8 → InitialExpr R ι) → (Fin 8 → InitialExpr R ι) → InitialExpr R ι)
    (n e : Fin 11 → InitialExpr R ι) (c : InitialExpr R ι) : Fin 4 → Fin 8 → InitialExpr R ι :=
  ![![e 1, e 5, e 6, e 7, lowerExprA H n e 0, lowerExprA H n e 1, lowerExprA H n e 2, c],
    ![e 2, e 5, e 8, e 9, lowerExprA H n e 0, lowerExprA H n e 1, lowerExprA H n e 3, c],
    ![e 3, e 6, e 8, e 10, lowerExprA H n e 0, lowerExprA H n e 2, lowerExprA H n e 3, c],
    ![e 4, e 7, e 9, e 10, lowerExprA H n e 1, lowerExprA H n e 2, lowerExprA H n e 3, c]]

private theorem polynomial_upperExprN
    (H : (Fin 8 → InitialExpr R ι) → (Fin 8 → InitialExpr R ι) → InitialExpr R ι)
    (P : (Fin 8 → R[X]) → (Fin 8 → R[X]) → R[X]) (x : ι → R[X])
    (hH : ∀ n e, (H n e).polynomial x =
      P (fun k ↦ (n k).polynomial x) (fun k ↦ (e k).polynomial x))
    (n e : Fin 11 → InitialExpr R ι) (c : InitialExpr R ι) (i : Fin 4) :
    (fun k ↦ (upperExprN H n e c i k).polynomial x) =
      upperNG P (fun k ↦ (n k).polynomial x) (fun k ↦ (e k).polynomial x)
        (c.polynomial x) i := by
  funext k
  fin_cases i <;> fin_cases k <;>
    simp [upperExprN, upperNG, InitialExpr.polynomial, polynomial_lowerExprB H P x hH]

private theorem polynomial_upperExprD
    (H : (Fin 8 → InitialExpr R ι) → (Fin 8 → InitialExpr R ι) → InitialExpr R ι)
    (P : (Fin 8 → R[X]) → (Fin 8 → R[X]) → R[X]) (x : ι → R[X])
    (hH : ∀ n e, (H n e).polynomial x =
      P (fun k ↦ (n k).polynomial x) (fun k ↦ (e k).polynomial x))
    (n e : Fin 11 → InitialExpr R ι) (c : InitialExpr R ι) (i : Fin 4) :
    (fun k ↦ (upperExprD H n e c i k).polynomial x) =
      upperDG P (fun k ↦ (n k).polynomial x) (fun k ↦ (e k).polynomial x)
        (c.polynomial x) i := by
  funext k
  fin_cases i <;> fin_cases k <;>
    simp [upperExprD, upperDG, polynomial_lowerExprA H P x hH]

/-- Upper constant terms as finite expressions. -/
def upperExprB (H : (Fin 8 → InitialExpr R ι) → (Fin 8 → InitialExpr R ι) → InitialExpr R ι)
    (n e : Fin 11 → InitialExpr R ι) (i : Fin 4) : InitialExpr R ι :=
  H (upperExprN H n e InitialExpr.zero i) (upperExprD H n e (InitialExpr.constant 1) i)

/-- Upper last-slot slopes as finite expressions. -/
def upperExprA (H : (Fin 8 → InitialExpr R ι) → (Fin 8 → InitialExpr R ι) → InitialExpr R ι)
    (n e : Fin 11 → InitialExpr R ι) (i : Fin 4) : InitialExpr R ι :=
  H (upperExprN H n e (InitialExpr.constant 1) i) (upperExprD H n e InitialExpr.zero i)

/-- The cleared cross as finite ring syntax. -/
def crossExpr (H : (Fin 8 → InitialExpr R ι) → (Fin 8 → InitialExpr R ι) → InitialExpr R ι)
    (n e : Fin 11 → InitialExpr R ι) (i j : Fin 4) : InitialExpr R ι :=
  .add (.mul (upperExprB H n e i) (upperExprA H n e j))
    (.neg (.mul (upperExprB H n e j) (upperExprA H n e i)))

/-- Polynomial interpretation commutes with the entire cleared-cross construction. -/
theorem crossExpr_polynomial
    (H : (Fin 8 → InitialExpr R ι) → (Fin 8 → InitialExpr R ι) → InitialExpr R ι)
    (P : (Fin 8 → R[X]) → (Fin 8 → R[X]) → R[X]) (x : ι → R[X])
    (hH : ∀ n e, (H n e).polynomial x =
      P (fun k ↦ (n k).polynomial x) (fun k ↦ (e k).polynomial x))
    (n e : Fin 11 → InitialExpr R ι) (i j : Fin 4) :
    (crossExpr H n e i j).polynomial x =
      crossG P (fun k ↦ (n k).polynomial x) (fun k ↦ (e k).polynomial x) i j := by
  simp only [crossExpr, InitialExpr.polynomial, upperExprA, upperExprB, hH,
    polynomial_upperExprN H P x hH, polynomial_upperExprD H P x hH,
    map_one, crossG, upperAG, upperBG, sub_eq_add_neg]

/-- A sparse cleared cross in eleven formal initial coordinates. -/
def sparseCrossExpr (L : List (Finset (Fin 8) × R)) (i j : Fin 4) : InitialExpr R (Fin 11) :=
  crossExpr (sparseFormExpr L) InitialExpr.atom (fun _ ↦ InitialExpr.constant 1) i j

/-- The sparse expression represents exactly the existing cleared cross. -/
theorem sparseCrossExpr_polynomial (L : List (Finset (Fin 8) × R))
    (x : Fin 11 → R[X]) (i j : Fin 4) :
    (sparseCrossExpr L i j).polynomial x =
      crossG (sparseForm (L.map fun p ↦ (p.1, C p.2))) x 1 i j := by
  have hp := crossExpr_polynomial (sparseFormExpr L)
      (sparseForm (L.map fun p ↦ (p.1, C p.2))) x
      (fun n e ↦ sparseFormExpr_polynomial L n e x)
      InitialExpr.atom (fun _ ↦ InitialExpr.constant 1) i j
  simp only [InitialExpr.polynomial, map_one] at hp
  have hone : (fun _ : Fin 11 ↦ (1 : R[X])) = (1 : Fin 11 → R[X]) := by
    funext k
    rfl
  rw [hone] at hp
  exact hp

/-- Generic agreement annihilates every initial coefficient computed from monomial packets. -/
theorem sparseCrossExpr_coefficient_eq_zero_of_genericAgree
    {K : Type*} [Field K] [Infinite K] {L : List (Finset (Fin 8) × K)}
    (h : GenericAgree (sparseEquation L)) (weights : Fin 11 → ℕ) (i j : Fin 4)
    (weight : ℕ) (c : K)
    (he : (sparseCrossExpr L i j).initial (fun k ↦ Approximation.term (weights k) 1) =
      Approximation.term weight c) : c = 0 := by
  apply (sparseCrossExpr L i j).coefficient_eq_zero
    (fun k ↦ X ^ weights k) (fun k ↦ Approximation.term (weights k) 1)
    (fun k ↦ Approximation.Sound.X_pow (weights k)) weight c he
  rw [sparseCrossExpr_polynomial]
  exact sparse_polynomial_cross_zero_of_genericAgree h _ i j

end IntegrableSystems.CubeType.CubicFamilies
