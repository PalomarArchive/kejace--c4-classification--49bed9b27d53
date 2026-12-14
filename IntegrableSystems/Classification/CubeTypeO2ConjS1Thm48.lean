module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Defs

/-!
# S1: the pair bridge for Theorem 48.2 (O2F-73, partial)

Infrastructure for the pair technique of §§48, 55 of the jet tower (shared with O2F-75, O2F-78).

* `eval_crossPolyV2_tab`: for two multiaffine rules `Qlo`, `Qup` and a point `z` of the ten
  deviations, if the lower slopes entering upper faces `i`, `j` are nonzero, the evaluation of
  `crossPolyV2` is `D_i D_j (B'_i A'_j - B'_j A'_i)` with `B'_i = Qup(upVec i 0)`,
  `A'_i = Qup(upVec i 1) - Qup(upVec i 0)`, `upVec` the vertex data of upper face `i` with the lower
  tops `sTop = -B/A` inserted, and `D_i` the product of the entering lower slopes.
* `pairCons_cross_eq`: the pointwise form of `PairCons`.
* `multiAffine_bRule`: `bRule` is multiaffine.

`Thm48_2` itself is proved in `CubeTypeO2ConjS1Thm48Proof` (`thm48_2`).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open Function Finset MvPolynomial O2PairTable O2PairTower O2Thm12Pair
open SymmetricOctic (lowerVecVal)

noncomputable section

variable {K : Type*} [Field K]

/-- Lower constant term. -/
def lowB (Q : (Fin 8 → K) → K) (z : Fin 11 → K) (ℓ : Fin 4) : K := Q (lowerVecVal z 0 ℓ)
/-- Lower slope. -/
def lowA (Q : (Fin 8 → K) → K) (z : Fin 11 → K) (ℓ : Fin 4) : K :=
  Q (lowerVecVal z 1 ℓ) - Q (lowerVecVal z 0 ℓ)

variable {Q Qlo Qup : (Fin 8 → K) → K}

theorem lowerBG_eq (hQ : MultiAffine Q) (z : Fin 11 → K) (ℓ : Fin 4) :
    lowerBG (homog (A := K) Q) z 1 ℓ = lowB Q z ℓ := by
  rw [lowerBG, lowB]
  have : (lowerVecVal (1 : Fin 11 → K) 1 ℓ) = 1 := by
    fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal]
  rw [this]; exact homog_one hQ _

theorem lowerAG_eq (hQ : MultiAffine Q) (z : Fin 11 → K) (ℓ : Fin 4) :
    lowerAG (homog (A := K) Q) z 1 ℓ = lowA Q z ℓ := by
  rw [lowerAG, lowA]
  have h := homog_update_seven Q (lowerVecVal z 1 ℓ) (lowerVecVal (1 : Fin 11 → K) 1 ℓ) 1 0
  simp only [lowerVecVal_update2] at h
  have h1 : (lowerVecVal (1 : Fin 11 → K) 1 ℓ) = 1 := by
    fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal]
  rw [h, h1, homog_one hQ, homog_one hQ]; ring

/-- Lower faces entering upper face `i`. -/
def upLow : Fin 4 → Fin 3 → Fin 4 := ![![0, 1, 2], ![0, 1, 3], ![0, 2, 3], ![1, 2, 3]]

/-- The solved top of lower face `ℓ`. -/
def sTop (Q : (Fin 8 → K) → K) (z : Fin 11 → K) (ℓ : Fin 4) : K := -lowB Q z ℓ / lowA Q z ℓ

/-- The product of the lower slopes entering upper face `i`. -/
def dProd (Q : (Fin 8 → K) → K) (z : Fin 11 → K) (i : Fin 4) : K :=
  lowA Q z (upLow i 0) * lowA Q z (upLow i 1) * lowA Q z (upLow i 2)

/-- The vertex data of upper face `i` with top `c`. -/
def upVec (Q : (Fin 8 → K) → K) (z : Fin 11 → K) (i : Fin 4) (c : K) : Fin 8 → K :=
  ![z ((![1, 2, 3, 4] : Fin 4 → Fin 11) i), z ((![5, 5, 6, 7] : Fin 4 → Fin 11) i),
    z ((![6, 8, 8, 9] : Fin 4 → Fin 11) i), z ((![7, 9, 10, 10] : Fin 4 → Fin 11) i),
    sTop Q z (upLow i 0), sTop Q z (upLow i 1), sTop Q z (upLow i 2), c]

theorem upper_scaled' (hQl : MultiAffine Qlo) (hQu : MultiAffine Qup) (z : Fin 11 → K) (i : Fin 4)
    (h : ∀ k, lowA Qlo z (upLow i k) ≠ 0) (c : K) :
    homog (A := K) Qup (upperNG (homog (A := K) Qlo) z 1 c i)
        (upperDG (homog (A := K) Qlo) z 1 1 i) = dProd Qlo z i * Qup (upVec Qlo z i c) := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rw [homog_scaled hQu (f := upVec Qlo z i c)]
  · fin_cases i <;> simp [upperDG, lowerAG_eq hQl, dProd, upLow, Fin.prod_univ_eight]
  · intro j
    fin_cases i <;> fin_cases j <;> simp_all [upperDG, lowerAG_eq hQl, upLow]
  · intro j
    fin_cases i <;> fin_cases j <;>
      simp_all [upperDG, upperNG, upVec, lowerAG_eq hQl, lowerBG_eq hQl, sTop, upLow] <;>
      field_simp

theorem upperBG2_eq (hQl : MultiAffine Qlo) (hQu : MultiAffine Qup) (z : Fin 11 → K) (i : Fin 4)
    (h : ∀ k, lowA Qlo z (upLow i k) ≠ 0) :
    upperBG2 (homog (A := K) Qlo) (homog (A := K) Qup) z 1 i =
      dProd Qlo z i * Qup (upVec Qlo z i 0) :=
  upper_scaled' hQl hQu z i h 0

theorem upperAG2_eq (hQl : MultiAffine Qlo) (hQu : MultiAffine Qup) (z : Fin 11 → K) (i : Fin 4)
    (h : ∀ k, lowA Qlo z (upLow i k) ≠ 0) :
    upperAG2 (homog (A := K) Qlo) (homog (A := K) Qup) z 1 i =
      dProd Qlo z i * (Qup (upVec Qlo z i 1) - Qup (upVec Qlo z i 0)) := by
  rw [upperAG2]
  have hu := homog_update_seven Qup (upperNG (homog (A := K) Qlo) z 1 0 i)
    (upperDG (homog (A := K) Qlo) z 1 1 i) 1 0
  have e1 := upperNG_update2 (homog (A := K) Qlo) z 1 0 1 i
  have e2 := upperNG_update2 (homog (A := K) Qlo) z 1 0 0 i
  have e3 := upperDG_update2 (homog (A := K) Qlo) z 1 1 1 i
  have e4 := upperDG_update2 (homog (A := K) Qlo) z 1 1 0 i
  rw [← e4, ← e1, hu, e3, e2, e1, upper_scaled' hQl hQu z i h, upper_scaled' hQl hQu z i h]
  ring

/-- **The pair bridge.** With the lower slopes entering faces `i`, `j` nonzero, the evaluation of the
pair cross polynomial of two rules is the cleared equality of the two upper tops, in terms of the
solved lower tops `sTop`. -/
theorem eval_crossPolyV2_tab (hQl : MultiAffine Qlo) (hQu : MultiAffine Qup) (z : Fin 11 → K)
    (i j : Fin 4) (hi : ∀ k, lowA Qlo z (upLow i k) ≠ 0) (hj : ∀ k, lowA Qlo z (upLow j k) ≠ 0) :
    eval z (crossPolyV2 (fun S ↦ Qlo (boolVec S)) (fun S ↦ Qup (boolVec S)) i j) =
      dProd Qlo z i * dProd Qlo z j *
        (Qup (upVec Qlo z i 0) * (Qup (upVec Qlo z j 1) - Qup (upVec Qlo z j 0)) -
          Qup (upVec Qlo z j 0) * (Qup (upVec Qlo z i 1) - Qup (upVec Qlo z i 0))) := by
  rw [eval_crossPolyV2, crossG2, upperBG2_eq hQl hQu z i hi, upperAG2_eq hQl hQu z j hj,
    upperBG2_eq hQl hQu z j hj, upperAG2_eq hQl hQu z i hi]
  ring

/-- `bRule` is multiaffine in each variable. -/
theorem multiAffine_bRule (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) :
    MultiAffine (evalP (bRule l e κ)) := by
  intro f i y
  fin_cases i <;> simp [evalP, bRule] <;> ring

/-- **Pointwise form of `PairCons` for two multiaffine rules**: at every point `z` whose lower slopes
entering faces `0` and `j` are nonzero, the cleared equality of the tops of upper faces `0` and `j`
holds. -/
theorem pairCons_cross_eq {Plo Pup : MvPolynomial (Fin 8) K} (h : O2ConjS1.PairCons Plo Pup)
    (hQl : MultiAffine (evalP Plo)) (hQu : MultiAffine (evalP Pup)) (z : Fin 11 → K) (j : Fin 4)
    (h0 : ∀ k, lowA (evalP Plo) z (upLow 0 k) ≠ 0) (hj : ∀ k, lowA (evalP Plo) z (upLow j k) ≠ 0) :
    dProd (evalP Plo) z 0 * dProd (evalP Plo) z j *
        (evalP Pup (upVec (evalP Plo) z 0 0) *
            (evalP Pup (upVec (evalP Plo) z j 1) - evalP Pup (upVec (evalP Plo) z j 0)) -
          evalP Pup (upVec (evalP Plo) z j 0) *
            (evalP Pup (upVec (evalP Plo) z 0 1) - evalP Pup (upVec (evalP Plo) z 0 0))) = 0 := by
  rw [← eval_crossPolyV2_tab hQl hQu z 0 j h0 hj]
  have := congrArg (MvPolynomial.eval z) (h j)
  rw [map_zero] at this
  exact this

end

end IntegrableSystems.CubeType.O2ConjS1
