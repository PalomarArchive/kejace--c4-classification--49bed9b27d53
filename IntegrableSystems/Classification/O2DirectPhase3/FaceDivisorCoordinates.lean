/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorDominance
public import IntegrableSystems.Classification.O2DirectPhase3.DerivationAdjoin

/-!
# Normalized coordinate derivatives on a divisor

Normalize the existing tangent derivation by a nonzero pivot partial.
It acts as an ordinary partial derivative on every coordinate other than
the pivot. Any injective family of nonpivot coordinates is algebraically
independent. This works before linearity or rationality of the divisor
has been proved, and does not assert independence including the pivot.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase3.FaceLemmaAux
open IntegrableSystems.CubeType.O2DirectPhase3.DiagTypeAux
open IntegrableSystems.CubeType.O2DirectPhase3.DerivationAdjoin

noncomputable section

variable {K : Type*} [Field K]

/-- The coordinate derivative with a distinguished implicit pivot. -/
def coordinateDeriv (H : MvPolynomial (Fin 11) K) [(Ideal.span {H}).IsPrime]
    (pivot i : Fin 11) : Derivation K (resF (Ideal.span {H})) (resF (Ideal.span {H})) :=
  ((ofPrime H).ψ (pderiv pivot H))⁻¹ • tanLDer H i pivot

/-- Implicit differentiation on a polynomial image. -/
theorem coordinateDeriv_psi (H : MvPolynomial (Fin 11) K) [(Ideal.span {H}).IsPrime]
    (pivot i : Fin 11) (hp : (ofPrime H).ψ (pderiv pivot H) ≠ 0)
    (r : MvPolynomial (Fin 11) K) :
    coordinateDeriv H pivot i ((ofPrime H).ψ r) =
      (ofPrime H).ψ (pderiv i r) -
        ((ofPrime H).ψ (pderiv i H) / (ofPrime H).ψ (pderiv pivot H)) *
          (ofPrime H).ψ (pderiv pivot r) := by
  simp only [coordinateDeriv, Derivation.smul_apply, smul_eq_mul, tanLDer_psi,
    map_sub, map_mul]
  field_simp

/-- Every nonpivot raw coordinate has the expected Kronecker derivative. -/
theorem coordinateDeriv_X (H : MvPolynomial (Fin 11) K) [(Ideal.span {H}).IsPrime]
    (pivot i : Fin 11) (hp : (ofPrime H).ψ (pderiv pivot H) ≠ 0)
    {j : Fin 11} (hj : j ≠ pivot) :
    coordinateDeriv H pivot i ((ofPrime H).ψ (X j)) = if j = i then 1 else 0 := by
  rw [coordinateDeriv_psi H pivot i hp]
  simp [pderiv_X, Pi.single_apply, hj]

/-- The pivot coordinate has the usual implicit derivative in another coordinate. -/
theorem coordinateDeriv_pivot (H : MvPolynomial (Fin 11) K) [(Ideal.span {H}).IsPrime]
    (pivot i : Fin 11) (hp : (ofPrime H).ψ (pderiv pivot H) ≠ 0) (hi : i ≠ pivot) :
    coordinateDeriv H pivot i ((ofPrime H).ψ (X pivot)) =
      -(ofPrime H).ψ (pderiv i H) / (ofPrime H).ψ (pderiv pivot H) := by
  rw [coordinateDeriv_psi H pivot i hp]
  simp [pderiv_X, Ne.symm hi, neg_div]

private theorem tri_of_kronecker {L ι : Type*} [Field L] [Algebra K L] [DecidableEq ι]
    (δ : ι → Derivation K L L) (g : ι → L)
    (hd : ∀ i j, δ i (g j) = if j = i then 1 else 0)
    (l : List ι) (hl : l.Nodup) : TriOK δ g l := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    have hn := List.nodup_cons.mp hl
    refine ⟨?_, ?_, ih hn.2⟩
    · simp [hd]
    · intro j hj
      rw [hd, ite_eq_right]
      intro he
      exact hn.1 (he ▸ hj)

/-- Nonpivot coordinates indexed injectively by a finite type are independent. -/
theorem coordinates_away_algebraicIndependent [CharZero K]
    (H : MvPolynomial (Fin 11) K) [(Ideal.span {H}).IsPrime]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (pivot : Fin 11) (hp : pivot ∈ H.vars) (f : ι → Fin 11)
    (hf : Injective f) (hout : ∀ i, f i ≠ pivot) :
    AlgebraicIndependent K (fun i ↦ (ofPrime H).ψ (X (f i))) := by
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  let δ : ι → Derivation K (resF (Ideal.span {H})) (resF (Ideal.span {H})) :=
    fun i ↦ coordinateDeriv H pivot (f i)
  have hden := psi_pderiv_ne_zero H hp
  have hd : ∀ i j, δ i ((ofPrime H).ψ (X (f j))) = if j = i then 1 else 0 := by
    intro i j
    simpa only [δ, hf.eq_iff] using coordinateDeriv_X H pivot (f i) hden (hout j)
  apply algebraicIndependent_of_tri δ _ Finset.univ.toList (Finset.nodup_toList _)
    (fun i ↦ by simp)
  exact tri_of_kronecker δ _ hd _ (Finset.nodup_toList _)

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
