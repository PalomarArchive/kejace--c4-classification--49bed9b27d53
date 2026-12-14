/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.MobiusGraphFactor
public import IntegrableSystems.Classification.O2DirectPhase3.NoE3Pull

/-!
# Split determinants of a two-term graph form

Direct polynomial differentiation gives the D2 and D4 factorizations
used in the final two-term E2 escape. The identities hold over every
field with the displayed normal form, multiaffinity of P and coefficient
support in {1,2,5,6}; no generic agreement or irreducibility is needed.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.TwoTermDeterminants

open Function Finset MvPolynomial O2Direct O2DirectPhase2
open MobiusGraphFactor
open O2MainConditional O2Thm5Statement O2ListLevelTwist ParityPencil

noncomputable section

variable {K : Type*} [Field K]

/-- Numerator of the graph map at one ambient variable. -/
def graphNum (g : K × K × K × K) (i : Fin 8) : MvPolynomial (Fin 8) K :=
  C g.1 * X i + C g.2.1

/-- Denominator of the graph map at one ambient variable. -/
def graphDen (g : K × K × K × K) (i : Fin 8) : MvPolynomial (Fin 8) K :=
  C g.2.2.1 * X i + C g.2.2.2

/-- Cross product of the two graph maps at one ambient variable. -/
def graphCross (φ ψ : K × K × K × K) (i : Fin 8) : MvPolynomial (Fin 8) K :=
  graphNum φ i * graphDen ψ i - graphDen φ i * graphNum ψ i

theorem coeff_free {q : MvPolynomial (Fin 8) K} (hs : q.vars ⊆ {1, 2, 5, 6})
    {j : Fin 8} (hj : j ∉ ({1, 2, 5, 6} : Finset (Fin 8))) : pderiv j q = 0 :=
  pderiv_eq_zero_of_notMem_vars (fun hm ↦ hj (hs hm))

theorem splitDet_four {P q r : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hqs : q.vars ⊆ {1, 2, 5, 6}) (hrs : r.vars ⊆ {1, 2, 5, 6})
    {φ ψ : K × K × K × K}
    (he : P = mobGraph φ 0 4 * q * mobGraph φ 3 7 +
      mobGraph ψ 0 4 * r * mobGraph ψ 3 7) :
    splitDet P 4 = -graphCross φ ψ 3 * graphCross φ ψ 0 * q * r := by
  rw [splitDet_eq_pderiv_mul hMA (by decide), he]
  simp [mobGraph, graphCross, graphNum, graphDen,
    coeff_free hqs (show (7 : Fin 8) ∉ ({1, 2, 5, 6} : Finset (Fin 8)) by decide),
    coeff_free hrs (show (7 : Fin 8) ∉ ({1, 2, 5, 6} : Finset (Fin 8)) by decide),
    coeff_free hqs (show (4 : Fin 8) ∉ ({1, 2, 5, 6} : Finset (Fin 8)) by decide),
    coeff_free hrs (show (4 : Fin 8) ∉ ({1, 2, 5, 6} : Finset (Fin 8)) by decide)]
  ring

theorem splitDet_two {P q r : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hqs : q.vars ⊆ {1, 2, 5, 6}) (hrs : r.vars ⊆ {1, 2, 5, 6})
    {φ ψ : K × K × K × K}
    (he : P = mobGraph φ 0 4 * q * mobGraph φ 3 7 +
      mobGraph ψ 0 4 * r * mobGraph ψ 3 7) :
    splitDet P 2 = graphCross φ ψ 3 * mobGraph φ 0 4 * mobGraph ψ 0 4 *
      (q * pderiv 2 r - r * pderiv 2 q) := by
  rw [splitDet_eq_pderiv_mul hMA (by decide), he]
  simp [mobGraph, graphCross, graphNum, graphDen,
    coeff_free hqs (show (7 : Fin 8) ∉ ({1, 2, 5, 6} : Finset (Fin 8)) by decide),
    coeff_free hrs (show (7 : Fin 8) ∉ ({1, 2, 5, 6} : Finset (Fin 8)) by decide)]
  ring

end
end IntegrableSystems.CubeType.O2DirectPhase3.TwoTermDeterminants
