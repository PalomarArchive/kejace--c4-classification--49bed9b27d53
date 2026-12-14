module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Thm48
public import IntegrableSystems.Classification.CubeTypeO2ConjS1LevelScale

/-!
# Class representatives: the pair equations at a numeric point (O2F-84)

The generated certificate modules `CubeTypeO2ConjS1Class*` (Theorem 55.1, the eight classes without
moduli) use the equations of `PairCons` at numeric points `z`: this file packages the pointwise
form `pairCons_cross_eq` for two `bRule`s.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-- The pair equation `(0, j)` of `PairCons` of two `bRule`s at the point `z`, for lower slopes
that are nonzero. -/
theorem bRule_pair_eq {l l' : Fin 4 → K} {e e' : Fin 3 → K} {κ κ' : Fin 2 → Fin 2 → K}
    (h : PairCons (bRule l e κ) (bRule l' e' κ')) (z : Fin 11 → K) (j : Fin 4)
    (h0 : ∀ k, lowA (evalP (bRule l e κ)) z (upLow 0 k) ≠ 0)
    (hj : ∀ k, lowA (evalP (bRule l e κ)) z (upLow j k) ≠ 0) :
    dProd (evalP (bRule l e κ)) z 0 * dProd (evalP (bRule l e κ)) z j *
        (evalP (bRule l' e' κ') (upVec (evalP (bRule l e κ)) z 0 0) *
            (evalP (bRule l' e' κ') (upVec (evalP (bRule l e κ)) z j 1) -
              evalP (bRule l' e' κ') (upVec (evalP (bRule l e κ)) z j 0)) -
          evalP (bRule l' e' κ') (upVec (evalP (bRule l e κ)) z j 0) *
            (evalP (bRule l' e' κ') (upVec (evalP (bRule l e κ)) z 0 1) -
              evalP (bRule l' e' κ') (upVec (evalP (bRule l e κ)) z 0 0))) = 0 :=
  pairCons_cross_eq h (multiAffine_bRule _ _ _) (multiAffine_bRule _ _ _) z j h0 hj

/-- A `bRule` evaluated at a point. -/
theorem evalP_bRule (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) (v : Fin 8 → K) :
    evalP (bRule l e κ) v =
      (v 7 - e 0 * v 0 - e 1 * v 3 - e 2 * v 6) *
          (l 0 * (v 1 - v 3) + l 1 * (v 2 - v 3) + l 2 * (v 4 - v 6) + l 3 * (v 5 - v 6)) -
        e 1 * (l 0 + l 1) * (v 1 - v 3) * (v 2 - v 3) -
        e 2 * (l 2 + l 3) * (v 4 - v 6) * (v 5 - v 6) +
        κ 0 0 * (v 1 - v 3) * (v 4 - v 6) + κ 0 1 * (v 1 - v 3) * (v 5 - v 6) +
        κ 1 0 * (v 2 - v 3) * (v 4 - v 6) + κ 1 1 * (v 2 - v 3) * (v 5 - v 6) := by
  simp [evalP, bRule]

section Pt

open SymmetricOctic (lowerVecVal)

theorem lowerVecVal_ne_seven (z : Fin 11 → K) (c : K) (ℓ : Fin 4) (j : Fin 8) (hj : j ≠ 7) :
    lowerVecVal z c ℓ j = lowerVecVal z 0 ℓ j := by
  fin_cases ℓ <;> fin_cases j <;> simp_all [lowerVecVal]

omit [Field K] in
theorem lowerVecVal_seven (z : Fin 11 → K) (c : K) (ℓ : Fin 4) : lowerVecVal z c ℓ 7 = c := by
  fin_cases ℓ <;> simp [lowerVecVal]

/-- The lower slope of a `bRule` is `λ` at the cube. -/
theorem lowA_bRule (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) (z : Fin 11 → K)
    (ℓ : Fin 4) :
    lowA (evalP (bRule l e κ)) z ℓ =
      l 0 * (lowerVecVal z 0 ℓ 1 - lowerVecVal z 0 ℓ 3) +
        l 1 * (lowerVecVal z 0 ℓ 2 - lowerVecVal z 0 ℓ 3) +
        l 2 * (lowerVecVal z 0 ℓ 4 - lowerVecVal z 0 ℓ 6) +
        l 3 * (lowerVecVal z 0 ℓ 5 - lowerVecVal z 0 ℓ 6) := by
  rw [lowA, evalP_bRule, evalP_bRule, lowerVecVal_seven, lowerVecVal_seven]
  have h : ∀ j : Fin 8, j ≠ 7 → lowerVecVal z 1 ℓ j = lowerVecVal z 0 ℓ j :=
    fun j hj ↦ lowerVecVal_ne_seven z 1 ℓ j hj
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide)]
  ring

end Pt


end

end IntegrableSystems.CubeType.O2ConjS1
