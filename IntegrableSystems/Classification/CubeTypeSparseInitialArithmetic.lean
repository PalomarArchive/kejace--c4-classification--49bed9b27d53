module

public import IntegrableSystems.Classification.CubeTypeAllCrosses
public import IntegrableSystems.Classification.CubeTypeInitialArithmetic

/-!
# Arithmetic-expression certificates for sparse cube forms

The expression builder keeps a sparse pair-homogenized form as finite ring
syntax. Its polynomial interpretation is exactly the existing sparse form,
including repeated supports and zero denominators. Computed initial arithmetic
therefore retains all ties and remains valid on every coefficient stratum.
This is certificate infrastructure, not a classification result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.CubicFamilies

open Polynomial LowestCoefficient

variable {R ι : Type*} [CommRing R]

/-- Build the finite ring expression for pair homogenization. -/
def sparseFormExpr (L : List (Finset (Fin 8) × R))
    (n d : Fin 8 → InitialExpr R ι) : InitialExpr R ι :=
  InitialExpr.sum (L.map fun p ↦ InitialExpr.mul (InitialExpr.constant p.2)
    (InitialExpr.prod (List.ofFn fun i ↦ if i ∈ p.1 then n i else d i)))

/-- Polynomial interpretation of the expression is the sparse pair form. -/
theorem sparseFormExpr_polynomial (L : List (Finset (Fin 8) × R))
    (n d : Fin 8 → InitialExpr R ι) (x : ι → R[X]) :
    (sparseFormExpr L n d).polynomial x =
      sparseForm (L.map fun p ↦ (p.1, C p.2))
        (fun i ↦ (n i).polynomial x) (fun i ↦ (d i).polynomial x) := by
  simp only [sparseFormExpr, InitialExpr.polynomial_sum, List.map_map,
    Function.comp_def, InitialExpr.polynomial, InitialExpr.polynomial_prod,
    List.map_ofFn, List.prod_ofFn, sparseForm]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  apply congrArg (fun z : R[X] ↦ C p.2 * z)
  apply Finset.prod_congr rfl
  intro i _
  split_ifs <;> rfl

/-- Computed initial arithmetic is sound for arbitrary sparse pair forms. -/
theorem sparseFormExpr_sound (L : List (Finset (Fin 8) × R))
    (n d : Fin 8 → InitialExpr R ι) (x : ι → R[X]) (a : ι → Approximation R)
    (h : ∀ i, Approximation.Sound (x i) (a i)) :
    Approximation.Sound
      (sparseForm (L.map fun p ↦ (p.1, C p.2))
        (fun i ↦ (n i).polynomial x) (fun i ↦ (d i).polynomial x))
      ((sparseFormExpr L n d).initial a) := by
  rw [← sparseFormExpr_polynomial]
  exact (sparseFormExpr L n d).sound x a h

/-- A finite computed approximation gives the exact coefficient of the sparse form. -/
theorem sparseFormExpr_coefficient (L : List (Finset (Fin 8) × R))
    (n d : Fin 8 → InitialExpr R ι) (x : ι → R[X]) (a : ι → Approximation R)
    (h : ∀ i, Approximation.Sound (x i) (a i)) (weight : ℕ) (c : R)
    (he : (sparseFormExpr L n d).initial a = Approximation.term weight c) :
    (sparseForm (L.map fun p ↦ (p.1, C p.2))
      (fun i ↦ (n i).polynomial x) (fun i ↦ (d i).polynomial x)).coeff weight = c := by
  rw [← sparseFormExpr_polynomial]
  exact (sparseFormExpr L n d).coefficient x a h weight c he

end IntegrableSystems.CubeType.CubicFamilies
