module

public import IntegrableSystems.Classification.CubeTypeO2ResidualFlat
public import IntegrableSystems.Classification.CubeTypeO2ResidualPivot
public import IntegrableSystems.Classification.CubeTypeO2ResidualJacobianRational

/-!
# Transport of the actual cube pivot along a flat input map

This connects the endpoint-free pivot of an irreducible multiaffine cube rule to the
flat cross-identity argument of `o2-rds-astra.md` §§31.1–31.2 and 39.1. The final theorem
supplies flatness from a rational Jacobian minor. The cube-specific cross identity,
zero-pivot specialization and dominance of the other upper input remain explicit obligations.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ResidualDivisor

open MvPolynomial O2MainConditional O2ResidualPivot O2ResidualFlat
open O2ResidualJacobianRational

noncomputable section

variable {K : Type*} [Field K] {R : MvPolynomial (Fin 8) K}

/-- The original cube pivot divides the other upper pivot after flat pullback. -/
theorem pivot_dvd_of_flat_cross {S : Type*} [CommRing S]
    (hR : PolyMA R) (hIrr : Irreducible R) (h7 : (7 : Fin 8) ∈ R.vars)
    (f g : MvPolynomial (Fin 7) K →+* S) (hf : f.Flat)
    (hcross : f (const7Free R) * g (pivot7Free R) =
      f (pivot7Free R) * g (const7Free R)) :
    f (pivot7Free R) ∣ g (pivot7Free R) :=
  dvd_of_cross_of_flat_hom f hf (dvd_of_dvd_const7Free_mul hR hIrr h7) hcross

/-- A dominant second input cannot coexist with a flat first input whose pivot specializes
to zero, when the actual upper cross identity holds. -/
theorem false_of_flat_pivot_specialization {S T : Type*} [CommRing S] [CommRing T]
    (hR : PolyMA R) (hIrr : Irreducible R) (h7 : (7 : Fin 8) ∈ R.vars)
    (f g : MvPolynomial (Fin 7) K →+* S) (π : S →+* T) (hf : f.Flat)
    (hcross : f (const7Free R) * g (pivot7Free R) =
      f (pivot7Free R) * g (const7Free R))
    (hzero : π (f (pivot7Free R)) = 0) (hdominant : Function.Injective (π.comp g)) :
    False :=
  false_of_flat_cross_specialization f g π hf (pivot7Free_ne_zero hR h7)
    (dvd_of_dvd_const7Free_mul hR hIrr h7) hcross hzero hdominant

/-- The rational Jacobian criterion discharges the flatness assumption. The localization
may invert additional factors, provided its defining element is a multiple of `q * D`.
The injectivity hypothesis also prevents a vacuous specialization through the zero ring. -/
theorem false_of_rational_pivot_specialization {m : ℕ} {T : Type*} [CommRing T]
    (hR : PolyMA R) (hIrr : Irreducible R) (h7 : (7 : Fin 8) ∈ R.vars)
    (N : Fin 7 → MvPolynomial (Fin m) K) (q : MvPolynomial (Fin m) K)
    (e : Fin 7 → Fin m) (he : Function.Injective e)
    {h : MvPolynomial (Fin m) K} (hdvd : q * ratJacobianDet N q e ∣ h)
    (g : MvPolynomial (Fin 7) K →+* Localization.Away h)
    (π : Localization.Away h →+* T)
    (hcross :
      ratLocMapHom N (dvd_trans (dvd_mul_right q _) hdvd) (const7Free R) *
          g (pivot7Free R) =
        ratLocMapHom N (dvd_trans (dvd_mul_right q _) hdvd) (pivot7Free R) *
          g (const7Free R))
    (hzero : π (ratLocMapHom N (dvd_trans (dvd_mul_right q _) hdvd) (pivot7Free R)) = 0)
    (hdominant : Function.Injective (π.comp g)) : False :=
  false_of_flat_pivot_specialization hR hIrr h7 _ g π
    (ringHom_flat_ratLocMapHom_of_dvd N q e he hdvd) hcross hzero hdominant

end

end IntegrableSystems.CubeType.O2ResidualDivisor
