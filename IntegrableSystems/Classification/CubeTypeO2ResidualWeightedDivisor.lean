module

public import IntegrableSystems.Classification.CubeTypeO2ResidualDivisor
public import IntegrableSystems.Classification.CubeTypeO2ResidualWeighted
public import Mathlib.RingTheory.Flat.TorsionFree

/-!
# The weighted obstruction after extending the coefficient field

The original cube pivot and constant term are relatively prime. After freezing
level parameters in a larger field and translating the upper point, the needed
cancellation is transported by flatness. No preservation of irreducibility or
relative primality in the larger ring is assumed.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ResidualWeightedDivisor
open MvPolynomial O2ResidualFlat O2ResidualPivot O2ResidualWeighted
noncomputable section
attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- A flat map from a domain to a nonzero ring is injective. -/
theorem injective_of_flat {A B : Type*} [CommRing A] [IsDomain A]
    [CommRing B] [Nontrivial B] (f : A →+* B) (hf : f.Flat) : Function.Injective f := by
  let := f.toAlgebra
  let : Module.Flat A B := hf
  rw [injective_iff_map_eq_zero]
  intro a ha
  have hz : a • (1 : B) = 0 := by
    change f a * 1 = 0
    rw [ha, zero_mul]
  exact (smul_eq_zero_iff_left (one_ne_zero : (1 : B) ≠ 0)).mp hz

variable {K L : Type*} [Field K] [Field L]

/-- Translation of the seven independent upper inputs. -/
def shiftHom (z : Fin 7 → L) : MvPolynomial (Fin 7) L →ₐ[L] MvPolynomial (Fin 7) L :=
  aeval fun i ↦ X i + C (z i)

theorem shiftHom_bijective (z : Fin 7 → L) : Function.Bijective (shiftHom z) := by
  have hcomp (z : Fin 7 → L) : (shiftHom (-z)).comp (shiftHom z) = AlgHom.id L _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [shiftHom]
  have hleft : Function.LeftInverse (shiftHom (-z)) (shiftHom z) :=
    fun p ↦ AlgHom.congr_fun (hcomp z) p
  have hright : Function.RightInverse (shiftHom (-z)) (shiftHom z) := by
    intro p
    simpa using AlgHom.congr_fun (hcomp (-z)) p
  exact ⟨hleft.injective, hright.surjective⟩

variable [Algebra K L]

/-- Extend coefficients and translate the upper point in the larger field. -/
def coefficientShift (z : Fin 7 → L) :
    MvPolynomial (Fin 7) K →+* MvPolynomial (Fin 7) L :=
  (shiftHom z).toRingHom.comp (algebraMap (MvPolynomial (Fin 7) K) (MvPolynomial (Fin 7) L))

theorem coefficientShift_flat (z : Fin 7 → L) : (coefficientShift (K := K) z).Flat := by
  apply RingHom.Flat.comp
  · apply RingHom.flat_algebraMap_iff.mpr
    exact polynomial_flat_of_flat
  · exact RingHom.Flat.of_bijective (shiftHom_bijective z)

omit [Algebra K L] in
/-- Actual cube pivots cannot satisfy the rigid weighted cross system after a flat
coefficient map and translation. The upper formal inputs and their leading terms
remain explicit, while the original cube supplies all coprimality hypotheses. -/
theorem false_of_flat_weighted_pivot
    {S ι : Type*} [CommRing S] [IsDomain S] [Algebra L S]
    {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hIrr : Irreducible R) (h7 : (7 : Fin 8) ∈ R.vars)
    (f : MvPolynomial (Fin 7) K →+* MvPolynomial (Fin 7) L) (hf : f.Flat)
    {w : Fin 7 → ℕ} {W : ι → Fin 7 → S} {U : ι → Fin 7 → PowerSeries S}
    (hU : ∀ l, HasWeightedLead w (W l) (U l))
    (hdom : ∀ l, Function.Injective (aeval (W l) : MvPolynomial (Fin 7) L →ₐ[L] S))
    (hrigid : CommonRatInvariantRigidFrac (L := L) W)
    (hzero : eval (0 : Fin 7 → L) (f (pivot7Free R)) = 0)
    (hcross : ∀ l m,
      aeval (U l) (f (pivot7Free R)) * aeval (U m) (f (const7Free R)) =
        aeval (U m) (f (pivot7Free R)) * aeval (U l) (f (const7Free R))) : False := by
  have hA : f (pivot7Free R) ≠ 0 :=
    (map_ne_zero_iff f (injective_of_flat f hf)).mpr (pivot7Free_ne_zero hR h7)
  have forbid (c : L) (hBA : f (const7Free R) = C c * f (pivot7Free R)) : False := by
    have hunit : f (pivot7Free R) ∣ 1 := dvd_of_cross_of_flat_hom f hf
      (dvd_of_dvd_const7Free_mul hR hIrr h7) (by rw [mul_one, hBA, mul_comm])
    exact not_isUnit_of_eval_zero hzero (isUnit_of_dvd_one hunit)
  by_cases hB : f (const7Free R) = 0
  · exact forbid 0 (by simpa using hB)
  · obtain ⟨c, _, hBA⟩ := exists_eq_C_mul_of_weightedCross hU hdom hrigid hA hB hcross
    exact forbid c hBA

/-- The flat map in the preceding obstruction is available for every extension of
coefficient fields and every translated upper point. -/
theorem false_of_coefficientShift_weighted_pivot
    {S ι : Type*} [CommRing S] [IsDomain S] [Algebra L S]
    {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hIrr : Irreducible R) (h7 : (7 : Fin 8) ∈ R.vars) (z : Fin 7 → L)
    {w : Fin 7 → ℕ} {W : ι → Fin 7 → S} {U : ι → Fin 7 → PowerSeries S}
    (hU : ∀ l, HasWeightedLead w (W l) (U l))
    (hdom : ∀ l, Function.Injective (aeval (W l) : MvPolynomial (Fin 7) L →ₐ[L] S))
    (hrigid : CommonRatInvariantRigidFrac (L := L) W)
    (hzero : eval (0 : Fin 7 → L) (coefficientShift z (pivot7Free R)) = 0)
    (hcross : ∀ l m,
      aeval (U l) (coefficientShift z (pivot7Free R)) *
          aeval (U m) (coefficientShift z (const7Free R)) =
        aeval (U m) (coefficientShift z (pivot7Free R)) *
          aeval (U l) (coefficientShift z (const7Free R))) : False :=
  false_of_flat_weighted_pivot hR hIrr h7 (coefficientShift z) (coefficientShift_flat z)
    hU hdom hrigid hzero hcross

end
end IntegrableSystems.CubeType.O2ResidualWeightedDivisor
