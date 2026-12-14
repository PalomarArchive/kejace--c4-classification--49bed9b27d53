module

public import IntegrableSystems.Classification.CubeTypeSparseInitial

/-!
# All cleared crosses under generic agreement

Over an infinite field, every pair of upper-face cleared cross polynomials
vanishes for a multiaffine generically agreeing rule. The regularity polynomial
provides the nonzero pivot needed to pass from the three defining crosses to
all pairs. Sparse polynomial substitutions therefore vanish for every pair,
including outside the regular locus. These are certificate bridges only.
The all-pairs vanishing helper is private here; the public lemma is
`crossPoly_eq_zero_of_genericAgree` in `CubeTypeN2T0`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial Finset

variable {K : Type*} [Field K] [Infinite K] {Q : (Fin 8 → K) → K}

/-- Generic agreement kills every cleared cross polynomial. -/
private theorem ac_crossPoly_eq_zero_of_genericAgree (hQ : MultiAffine Q)
    (h : GenericAgree Q) (i j : Fin 4) : crossPoly Q i j = 0 := by
  obtain ⟨hr, h1, h2, h3⟩ := (genericAgree_iff hQ).mp h
  have ha : upperA Q 0 ≠ 0 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hr).2) 0
    (Finset.mem_univ 0)
  have h0 : ∀ k : Fin 4, crossPoly Q 0 k = 0 :=
    Fin.cases (by simp only [crossPoly, sub_self])
      (Fin.cases h1 (Fin.cases h2 (Fin.cases h3 fun k ↦ Fin.elim0 k)))
  apply (mul_eq_zero.mp (show upperA Q 0 * crossPoly Q i j = 0 from ?_)).resolve_left ha
  dsimp only [crossPoly] at h0 ⊢
  with_reducible linear_combination upperA Q i * h0 j - upperA Q j * h0 i

namespace CubicFamilies

/-- Every sparse cleared cross vanishes at every packet under generic agreement. -/
theorem sparse_cross_zero_of_genericAgree {L : List (Finset (Fin 8) × K)}
    (h : GenericAgree (sparseEquation L)) (z : Fin 11 → K) (i j : Fin 4) :
    crossG (sparseForm L) z 1 i j = 0 := by
  simpa only [eval_crossPoly_eq_crossG, homog_sparseEquation, map_zero] using
    congrArg (eval z) (ac_crossPoly_eq_zero_of_genericAgree (sparseEquation_multiAffine L) h i j)

/-- Arbitrary one-variable polynomial packets annihilate every sparse cleared cross. -/
theorem sparse_polynomial_cross_zero_of_genericAgree {L : List (Finset (Fin 8) × K)}
    (h : GenericAgree (sparseEquation L)) (z : Fin 11 → Polynomial K) (i j : Fin 4) :
    crossG (sparseForm (L.map fun p ↦ (p.1, Polynomial.C p.2))) z 1 i j = 0 := by
  apply Polynomial.funext
  intro t
  have hf (n d : Fin 8 → Polynomial K) :
      Polynomial.evalRingHom t
          (sparseForm (L.map fun p ↦ (p.1, Polynomial.C p.2)) n d) =
        sparseForm L (fun k ↦ Polynomial.evalRingHom t (n k))
          (fun k ↦ Polynomial.evalRingHom t (d k)) := by
    simpa only [List.map_map, Function.comp_def, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Prod.mk.eta, List.map_id'] using sparseForm_map (Polynomial.evalRingHom t)
        (L.map fun p ↦ (p.1, Polynomial.C p.2)) n d
  have hm := crossG_map (H := sparseForm (L.map fun p ↦ (p.1, Polynomial.C p.2)))
    z 1 (Polynomial.evalRingHom t) hf i j
  simp only [Pi.one_apply, map_one] at hm
  simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_zero] using hm.trans
    (sparse_cross_zero_of_genericAgree h (fun k ↦ Polynomial.evalRingHom t (z k)) i j)

end CubicFamilies

end IntegrableSystems.CubeType
