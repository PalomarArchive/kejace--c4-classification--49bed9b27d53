/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotCocycle
public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotRational

/-!
# Common rational factor of the affine one-slot coefficients

This module connects the actual cube coefficient identities to the abstract
multiplicative cocycle theorem. It develops the first-order separation step
of the reviewed dossier §10.8.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotSeparation

open Function Finset MvPolynomial O2Direct RationalSupport OneSlotCocycle OneSlotRational

noncomputable section

variable {K : Type*} [Field K]

/-- The four independent variables of the four-six cocycle. -/
def grid46 : Fin 4 ↪ Fin 11 := ⟨![0, 1, 4, 7], by decide⟩

/-- The four independent variables of the five-six cocycle. -/
def grid56 : Fin 4 ↪ Fin 11 := ⟨![0, 1, 3, 6], by decide⟩

/-- Compatibility of a cube base embedding with a two-variable cocycle embedding. -/
theorem atCube_rename_eq (c : Fin 8) (e : Fin 2 ↪ Fin 4) (g : Fin 4 ↪ Fin 11)
    (i j : Fin 4) (hij : i ≠ j) (hf : e.trans (baseEmb c) = (pairEmb i j hij).trans g)
    (r : RatF (Fin 2) K) : atCube c (ratRename e r) = ratRename g (pair i j hij r) := by
  change ratRename (baseEmb c) (ratRename e r) = ratRename g (ratRename (pairEmb i j hij) r)
  rw [ratRename_comp, ratRename_comp, hf]

/-- The four-six cube identity becomes the abstract cocycle on four independent coordinates. -/
theorem cocycle_of_four_six {R S : RatF (Fin 2) K}
    (h : atCube 4 (ratRename pair03 R) * atCube 0 (ratRename pair01 S) =
      atCube 7 (ratRename pair01 S) * atCube 3 (ratRename pair03 R)) : Cocycle R S := by
  have h13 := atCube_rename_eq 4 pair03 grid46 1 3 (by decide) (by decide) R
  have h01 := atCube_rename_eq 0 pair01 grid46 0 1 (by decide) (by decide) S
  have h23 := atCube_rename_eq 7 pair01 grid46 2 3 (by decide) (by decide) S
  have h02 := atCube_rename_eq 3 pair03 grid46 0 2 (by decide) (by decide) R
  rw [h13, h01, h23, h02] at h
  apply ratRename_injective grid46
  change ratRename grid46 (pair 1 3 (by decide) R * pair 0 1 (by decide) S) =
    ratRename grid46 (pair 2 3 (by decide) S * pair 0 2 (by decide) R)
  simpa only [map_mul] using h

/-- The five-six cube identity has the same abstract cocycle form. -/
theorem cocycle_of_five_six {R S : RatF (Fin 2) K}
    (h : atCube 4 (ratRename pair02 R) * atCube 1 (ratRename pair01 S) =
      atCube 6 (ratRename pair01 S) * atCube 3 (ratRename pair02 R)) : Cocycle R S := by
  have h13 := atCube_rename_eq 4 pair02 grid56 1 3 (by decide) (by decide) R
  have h01 := atCube_rename_eq 1 pair01 grid56 0 1 (by decide) (by decide) S
  have h23 := atCube_rename_eq 6 pair01 grid56 2 3 (by decide) (by decide) S
  have h02 := atCube_rename_eq 3 pair02 grid56 0 2 (by decide) (by decide) R
  rw [h13, h01, h23, h02] at h
  apply ratRename_injective grid56
  change ratRename grid56 (pair 1 3 (by decide) R * pair 0 1 (by decide) S) =
    ratRename grid56 (pair 2 3 (by decide) S * pair 0 2 (by decide) R)
  simpa only [map_mul] using h

/-- Actual generic agreement forces all three lower coefficients to use one common
one-variable rational factor, with nonzero scalar multipliers. -/
theorem exists_common_factor [Infinite K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (hvars : P.vars = univ) (hGA : GenericAgree (evalP P))
    {A B G4 G5 G6 : MvPolynomial (Fin 4) K} (hform : P = OneSlotPolynomial.rule A B G4 G5 G6) :
    ∃ a : RatF (Fin 1) K, ∃ k4 k5 k6 : K,
      a ≠ 0 ∧ k4 ≠ 0 ∧ k5 ≠ 0 ∧ k6 ≠ 0 ∧
      ratio A G4 = algebraMap K (RatF (Fin 4) K) k4 * single (0 : Fin 4) a / single (3 : Fin 4) a ∧
      ratio A G5 = algebraMap K (RatF (Fin 4) K) k5 * single (0 : Fin 4) a / single (2 : Fin 4) a ∧
      ratio A G6 = algebraMap K (RatF (Fin 4) K) k6 * single (0 : Fin 4) a / single (1 : Fin 4) a := by
  have hd := OneSlotPolynomial.pderiv_rule A B G4 G5 G6
  rw [← hform] at hd
  have hA := baseCoefficient_ne_zero_of_fullSupport hMA hvars hd.1
  have hr4 := ratio_ne_zero hA (baseCoefficient_ne_zero_of_fullSupport hMA hvars hd.2.1)
  have hr5 := ratio_ne_zero hA (baseCoefficient_ne_zero_of_fullSupport hMA hvars hd.2.2.1)
  have hr6 := ratio_ne_zero hA (baseCoefficient_ne_zero_of_fullSupport hMA hvars hd.2.2.2)
  obtain ⟨R4, R5, R6, hR4, hR5, hR6⟩ := coefficient_two_variable_forms hMA hvars hGA hform
  have hR40 : R4 ≠ 0 := by intro h0; exact hr4 (by rw [hR4, h0, map_zero])
  have hR50 : R5 ≠ 0 := by intro h0; exact hr5 (by rw [hR5, h0, map_zero])
  have hR60 : R6 ≠ 0 := by intro h0; exact hr6 (by rw [hR6, h0, map_zero])
  have h46 := two_path_four_six hMA hGA hform hA
  rw [hR4, hR6] at h46
  have h56 := two_path_five_six hMA hGA hform hA
  rw [hR5, hR6] at h56
  obtain ⟨a, k4, k6, ha, hk4, hk6, hR4a, hR6a⟩ :=
    exists_common_ratio_of_cocycle hR40 hR60 (cocycle_of_four_six h46)
  obtain ⟨k5, hk5, hR5a⟩ := exists_ratio_of_cocycle_with_second hR50
    (cocycle_of_five_six h56) ha hk6 hR6a
  refine ⟨a, k4, k5, k6, ha, hk4, hk5, hk6, ?_, ?_, ?_⟩
  · rw [hR4, hR4a]
    simp only [map_div₀, map_mul, AlgHom.commutes, ratRename_single]
    rfl
  · rw [hR5, hR5a]
    simp only [map_div₀, map_mul, AlgHom.commutes, ratRename_single]
    rfl
  · rw [hR6, hR6a]
    simp only [map_div₀, map_mul, AlgHom.commutes, ratRename_single]
    rfl

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotSeparation
