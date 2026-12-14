/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.TwoTermDeterminants
public import IntegrableSystems.Classification.O2DirectPhase3.NoE3Pull

/-!
# Literal C two-term determinant identities

Direct differentiation gives D1 and D5 for the05/27 two-cycle.
No consistency or coordinate symmetry is used in these polynomial identities.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.MiddleTwoTermDeterminants

open Function Finset MvPolynomial O2Direct O2DirectPhase2
open MobiusGraphFactor TwoTermDeterminants
open O2MainConditional O2Thm5Statement O2ListLevelTwist ParityPencil

noncomputable section

variable {K : Type*} [Field K]

private theorem coeff_free {q : MvPolynomial (Fin 8) K} (hs : q.vars ⊆ {1,3,4,6})
    {j : Fin 8} (hj : j ∉ ({1,3,4,6} : Finset (Fin 8))) : pderiv j q = 0 :=
  pderiv_eq_zero_of_notMem_vars (fun hm ↦ hj (hs hm))

theorem splitDet_five {P q r : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hqs : q.vars ⊆ {1,3,4,6}) (hrs : r.vars ⊆ {1,3,4,6})
    {φ ψ : K × K × K × K}
    (he : P = mobGraph φ 0 5 * q * mobGraph φ 2 7 +
      mobGraph ψ 0 5 * r * mobGraph ψ 2 7) :
    splitDet P 5 = -graphCross φ ψ 2 * graphCross φ ψ 0 * q * r := by
  rw [splitDet_eq_pderiv_mul hMA (by decide), he]
  simp [mobGraph, graphCross, graphNum, graphDen,
    coeff_free hqs (show (7 : Fin 8) ∉ ({1,3,4,6} : Finset (Fin 8)) by decide),
    coeff_free hrs (show (7 : Fin 8) ∉ ({1,3,4,6} : Finset (Fin 8)) by decide),
    coeff_free hqs (show (5 : Fin 8) ∉ ({1,3,4,6} : Finset (Fin 8)) by decide),
    coeff_free hrs (show (5 : Fin 8) ∉ ({1,3,4,6} : Finset (Fin 8)) by decide)]
  ring

theorem splitDet_one {P q r : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hqs : q.vars ⊆ {1,3,4,6}) (hrs : r.vars ⊆ {1,3,4,6})
    {φ ψ : K × K × K × K}
    (he : P = mobGraph φ 0 5 * q * mobGraph φ 2 7 +
      mobGraph ψ 0 5 * r * mobGraph ψ 2 7) :
    splitDet P 1 = graphCross φ ψ 2 * mobGraph φ 0 5 * mobGraph ψ 0 5 *
      (q * pderiv 1 r - r * pderiv 1 q) := by
  rw [splitDet_eq_pderiv_mul hMA (by decide), he]
  simp [mobGraph, graphCross, graphNum, graphDen,
    coeff_free hqs (show (7 : Fin 8) ∉ ({1,3,4,6} : Finset (Fin 8)) by decide),
    coeff_free hrs (show (7 : Fin 8) ∉ ({1,3,4,6} : Finset (Fin 8)) by decide)]
  ring

end
end IntegrableSystems.CubeType.O2DirectPhase3.MiddleTwoTermDeterminants
