/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorCoordinates

/-!
# Implicit coordinate derivatives of lower roots

The normalized tangent derivative differentiates a lower root by the
quotient rule. If that cube omits the pivot coordinate, the implicit
correction vanishes. No rational parametrization of the divisor is needed.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase3.FaceLemmaAux
open IntegrableSystems.CubeType.O2DirectPhase3.DiagTypeAux

noncomputable section

variable {K : Type*} [Field K]

private theorem pderiv_rename_out {ℓ : Fin 4} {w : Fin 11}
    (hout : outB ℓ w = true) {G : MvPolynomial (Fin 8) K}
    (hG7 : (7 : Fin 8) ∉ G.vars) :
    pderiv w (rename (faceMap ℓ) G) = 0 := by
  refine pderiv_eq_zero_of_notMem_vars fun hw ↦ ?_
  obtain ⟨s, hs, hsw⟩ := Finset.mem_image.mp (vars_rename _ _ hw)
  exact of_decide_eq_true hout s (fun e ↦ hG7 (e ▸ hs)) hsw

/-- The implicit quotient rule, including its pivot correction. -/
theorem coordinateDeriv_root
    (H : MvPolynomial (Fin 11) K) [(Ideal.span {H}).IsPrime]
    (pivot i : Fin 11) (hp : (ofPrime H).ψ (pderiv pivot H) ≠ 0)
    (P : MvPolynomial (Fin 8) K) (ℓ : Fin 4)
    (ha : (ofPrime H).aL P ℓ ≠ 0) :
    coordinateDeriv H pivot i ((ofPrime H).root P ℓ) =
      -((ofPrime H).ψ (lowerW (evalP P) i ℓ) -
        ((ofPrime H).ψ (pderiv i H) / (ofPrime H).ψ (pderiv pivot H)) *
          (ofPrime H).ψ (lowerW (evalP P) pivot ℓ)) /
        (ofPrime H).aL P ℓ ^ 2 := by
  rw [Context.root, Derivation.leibniz_div, map_neg]
  simp only [Context.aL, Context.bL, coordinateDeriv_psi H pivot i hp,
    lowerW, map_sub, map_mul, smul_eq_mul]
  unfold Context.aL at ha
  field_simp
  ring

/-- On a cube omitting the pivot, the implicit derivative is the usual one. -/
theorem coordinateDeriv_root_pivot_out [Infinite K]
    (H : MvPolynomial (Fin 11) K) [(Ideal.span {H}).IsPrime]
    (pivot i : Fin 11) (hp : (ofPrime H).ψ (pderiv pivot H) ≠ 0)
    {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) {ℓ : Fin 4}
    (ha : (ofPrime H).aL P ℓ ≠ 0) (hout : outB ℓ pivot = true) :
    coordinateDeriv H pivot i ((ofPrime H).root P ℓ) =
      -(ofPrime H).ψ (lowerW (evalP P) i ℓ) / (ofPrime H).aL P ℓ ^ 2 := by
  rw [coordinateDeriv_root H pivot i hp P ℓ ha]
  have hz : lowerW (evalP P) pivot ℓ = 0 := by
    rw [lowerW, lowerA_eq_rename hMA, lowerB_eq_rename hMA,
      pderiv_rename_out hout (notMem_vars_pderiv_of_deg_le_one (hMA 7)),
      pderiv_rename_out hout (notMem_vars_evalVarZero 7 P)]
    ring
  rw [hz, map_zero, mul_zero, sub_zero]

/-- A nonzero Wronskian gives a nonzero implicit coordinate derivative. -/
theorem coordinateDeriv_root_ne [Infinite K]
    (H : MvPolynomial (Fin 11) K) [(Ideal.span {H}).IsPrime]
    (pivot i : Fin 11) (hp : (ofPrime H).ψ (pderiv pivot H) ≠ 0)
    {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) {ℓ : Fin 4}
    (ha : (ofPrime H).aL P ℓ ≠ 0) (hout : outB ℓ pivot = true)
    (hW : (ofPrime H).ψ (lowerW (evalP P) i ℓ) ≠ 0) :
    coordinateDeriv H pivot i ((ofPrime H).root P ℓ) ≠ 0 := by
  rw [coordinateDeriv_root_pivot_out H pivot i hp hMA ha hout]
  exact div_ne_zero (neg_ne_zero.mpr hW) (pow_ne_zero 2 ha)

/-- If both the coordinate and implicit pivot are omitted by a lower
cube, its root is constant under the implicit derivative. -/
theorem coordinateDeriv_root_out [Infinite K]
    (H : MvPolynomial (Fin 11) K) [(Ideal.span {H}).IsPrime]
    (pivot i : Fin 11) (hp : (ofPrime H).ψ (pderiv pivot H) ≠ 0)
    {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) {ℓ : Fin 4}
    (houtp : outB ℓ pivot = true) (houti : outB ℓ i = true) :
    coordinateDeriv H pivot i ((ofPrime H).root P ℓ) = 0 := by
  by_cases ha : (ofPrime H).aL P ℓ = 0
  · simp [Context.root, ha]
  rw [coordinateDeriv_root_pivot_out H pivot i hp hMA ha houtp]
  have hz : lowerW (evalP P) i ℓ = 0 := by
    rw [lowerW, lowerA_eq_rename hMA, lowerB_eq_rename hMA,
      pderiv_rename_out houti (notMem_vars_pderiv_of_deg_le_one (hMA 7)),
      pderiv_rename_out houti (notMem_vars_evalVarZero 7 P)]
    ring
  rw [hz, map_zero, neg_zero, zero_div]

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
