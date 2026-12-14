module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Thm48Pair
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Zup

/-!
# S1: pair relations at points for general rules, and the first pair `PolarCons` (O2F-86a/b infra)

The Theorem 48.2 technique (`CubeTypeO2ConjS1Thm48Pair`) for arbitrary multiaffine tables, so that it
applies to the pair-level Props 86a–86d of `docs/formalization/o2-conjS-S18-tickets.md`.

* `t48eval_upperBV2`: evaluation of `upperBV2` of two vertex tables (companion of
  `t48eval_upperAV2`).
* `t48polar_allPairs`, `t48pairCons_allPairs`: the pairs `(0, j)` give all pairs `(i, j)` once the
  upper slope polynomial of face `0` is nonzero; `t48upperAV2_ne_of_eval` gives that from one point.
* `t48polarRel` (first pair, `PolarCons Plo U0 U1`) and `t48pairRelGen` (`PairCons Plo Pup`): at a
  point `z` of a field where the lower slopes entering faces `i`, `j` are nonzero, the cleared
  equality of the two upper tops, `U0(u_i)·∂₇U1(u_j) = U0(u_j)·∂₇U1(u_i)` resp.
  `Pup(u_i)·∂₇Pup(u_j) = Pup(u_j)·∂₇Pup(u_i)`, with `u_i = upVec (evalP Plo) z i 0` and
  `∂₇Q(u) = Q(u with X₇ = 1) − Q(u with X₇ = 0)`.
* `t48tab_mapP`: change of coefficient field for any table.

Not claimed: any of the Props 86a–86d.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open Function Finset MvPolynomial O2PairTable O2PairTower O2Thm12Pair
open SymmetricOctic (lowerVecVal)

noncomputable section

variable {K : Type*} [Field K]

theorem t48eval_upperBV2 (Qlo Qup : (Fin 8 → K) → K) (z : Fin 11 → K) (i : Fin 4) :
    MvPolynomial.eval z (upperBV2 (fun S ↦ Qlo (boolVec S)) (fun S ↦ Qup (boolVec S)) i) =
      upperBG2 (homog (A := K) Qlo) (homog (A := K) Qup) z 1 i := by
  have hB : ∀ ℓ, MvPolynomial.eval z (lowerB Qlo ℓ) = lowerBG (homog (A := K) Qlo) z 1 ℓ :=
    fun ℓ ↦ by
      rw [lowerB, eval_homog, lowerBG]
      congr 1 <;> fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVec, lowerVecVal]
  have hA : ∀ ℓ, MvPolynomial.eval z (lowerA Qlo ℓ) = lowerAG (homog (A := K) Qlo) z 1 ℓ :=
    fun ℓ ↦ by
      rw [lowerA, map_sub, eval_homog, hB, lowerBG, lowerAG]
      have h := homog_update_seven Qlo (lowerVecVal z 1 ℓ) (lowerVecVal (1 : Fin 11 → K) 1 ℓ) 1 0
      simp only [lowerVecVal_update2] at h
      rw [h, show (fun j ↦ MvPolynomial.eval z (lowerVec (1 : MvPolynomial (Fin 11) K) ℓ j)) =
          lowerVecVal z 1 ℓ by
            fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVec, lowerVecVal],
        show (fun j ↦ MvPolynomial.eval z ((1 : Fin 8 → MvPolynomial (Fin 11) K) j)) =
          lowerVecVal (1 : Fin 11 → K) 1 ℓ by
            fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal]]
      ring
  show MvPolynomial.eval z (homog Qup (upperN Qlo 0 i) (upperD Qlo 1 i)) = _
  rw [eval_homog, upperBG2]
  congr 1 <;> fin_cases i <;> ext j <;> fin_cases j <;>
    simp [upperN, upperD, upperNG, upperDG, hB, hA]

/-! ## All pairs -/

/-- The first-pair identity for the pairs `(0, j)` gives all pairs, once `A₀ ≠ 0`. -/
theorem t48polar_allPairs {Plo U0 U1 : MvPolynomial (Fin 8) K} (h : PolarCons Plo U0 U1)
    (hA0 : upperAV2 (tab Plo) (tab U1) 0 ≠ 0) (i j : Fin 4) :
    upperBV2 (tab Plo) (tab U0) i * upperAV2 (tab Plo) (tab U1) j -
      upperBV2 (tab Plo) (tab U0) j * upperAV2 (tab Plo) (tab U1) i = 0 := by
  have key : upperAV2 (tab Plo) (tab U1) 0 * (upperBV2 (tab Plo) (tab U0) i *
      upperAV2 (tab Plo) (tab U1) j - upperBV2 (tab Plo) (tab U0) j * upperAV2 (tab Plo) (tab U1) i) =
      upperAV2 (tab Plo) (tab U1) i * (upperBV2 (tab Plo) (tab U0) 0 * upperAV2 (tab Plo) (tab U1) j -
        upperBV2 (tab Plo) (tab U0) j * upperAV2 (tab Plo) (tab U1) 0) -
      upperAV2 (tab Plo) (tab U1) j * (upperBV2 (tab Plo) (tab U0) 0 * upperAV2 (tab Plo) (tab U1) i -
        upperBV2 (tab Plo) (tab U0) i * upperAV2 (tab Plo) (tab U1) 0) := by ring
  rw [h i, h j, mul_zero, mul_zero, sub_zero] at key
  exact (mul_eq_zero.mp key).resolve_left hA0

/-- `PairCons` gives all pairs, once `A₀ ≠ 0`. -/
theorem t48pairCons_allPairs {Plo Pup : MvPolynomial (Fin 8) K} (h : PairCons Plo Pup)
    (hA0 : upperAV2 (tab Plo) (tab Pup) 0 ≠ 0) (i j : Fin 4) :
    crossPolyV2 (tab Plo) (tab Pup) i j = 0 := by
  have hP : PolarCons Plo Pup Pup := fun j ↦ h j
  exact t48polar_allPairs hP hA0 i j

/-- `A₀ ≠ 0` from one point with the lower slopes of face `0` and the upper `X₇`-slope nonzero. -/
theorem t48upperAV2_ne_of_eval {Plo U1 : MvPolynomial (Fin 8) K} (hlo : MultiAffine (evalP Plo))
    (h1 : MultiAffine (evalP U1)) (z : Fin 11 → K)
    (hlow : ∀ k, lowA (evalP Plo) z (upLow 0 k) ≠ 0)
    (hz : evalP U1 (upVec (evalP Plo) z 0 1) - evalP U1 (upVec (evalP Plo) z 0 0) ≠ 0) :
    upperAV2 (tab Plo) (tab U1) 0 ≠ 0 := by
  intro h0
  have := t48eval_upperAV2 (evalP Plo) (evalP U1) z 0
  rw [show (fun S ↦ evalP Plo (boolVec S)) = tab Plo from rfl,
    show (fun S ↦ evalP U1 (boolVec S)) = tab U1 from rfl, h0, map_zero,
    upperAG2_eq hlo h1 z 0 hlow] at this
  have hd : dProd (evalP Plo) z 0 ≠ 0 := by
    have := hlow 0; have := hlow 1; have := hlow 2
    simp only [dProd]; positivity
  exact (mul_ne_zero hd hz) this.symm

/-! ## The relations at a point -/

/-- **First pair at a point**: `PolarCons` (all pairs) gives the cleared equality of the tops
`−U0/∂₇U1` of upper faces `i`, `j`. -/
theorem t48polarRel {Plo U0 U1 : MvPolynomial (Fin 8) K} (hlo : MultiAffine (evalP Plo))
    (h0 : MultiAffine (evalP U0)) (h1 : MultiAffine (evalP U1))
    (hX : ∀ i j, upperBV2 (tab Plo) (tab U0) i * upperAV2 (tab Plo) (tab U1) j -
      upperBV2 (tab Plo) (tab U0) j * upperAV2 (tab Plo) (tab U1) i = 0)
    (z : Fin 11 → K) (i j : Fin 4) (hi : ∀ k, lowA (evalP Plo) z (upLow i k) ≠ 0)
    (hj : ∀ k, lowA (evalP Plo) z (upLow j k) ≠ 0) :
    evalP U0 (upVec (evalP Plo) z i 0) *
        (evalP U1 (upVec (evalP Plo) z j 1) - evalP U1 (upVec (evalP Plo) z j 0)) =
      evalP U0 (upVec (evalP Plo) z j 0) *
        (evalP U1 (upVec (evalP Plo) z i 1) - evalP U1 (upVec (evalP Plo) z i 0)) := by
  have h := congrArg (MvPolynomial.eval z) (hX i j)
  rw [map_sub, map_mul, map_mul, map_zero] at h
  have eB := fun k ↦ t48eval_upperBV2 (evalP Plo) (evalP U0) z k
  have eA := fun k ↦ t48eval_upperAV2 (evalP Plo) (evalP U1) z k
  simp only [show (fun S ↦ evalP Plo (boolVec S)) = tab Plo from rfl,
    show (fun S ↦ evalP U0 (boolVec S)) = tab U0 from rfl,
    show (fun S ↦ evalP U1 (boolVec S)) = tab U1 from rfl] at eB eA
  rw [eB i, eB j, eA i, eA j, upperBG2_eq hlo h0 z i hi, upperBG2_eq hlo h0 z j hj,
    upperAG2_eq hlo h1 z i hi, upperAG2_eq hlo h1 z j hj] at h
  have hd : ∀ k, (∀ m, lowA (evalP Plo) z (upLow k m) ≠ 0) → dProd (evalP Plo) z k ≠ 0 :=
    fun k hk ↦ by
      have := hk 0; have := hk 1; have := hk 2
      simp only [dProd]; positivity
  have hdd : dProd (evalP Plo) z i * dProd (evalP Plo) z j ≠ 0 := mul_ne_zero (hd i hi) (hd j hj)
  apply mul_left_cancel₀ hdd
  linear_combination h

/-- **`PairCons` at a point** for arbitrary multiaffine rules. -/
theorem t48pairRelGen {Plo Pup : MvPolynomial (Fin 8) K} (hlo : MultiAffine (evalP Plo))
    (hup : MultiAffine (evalP Pup)) (hX : ∀ i j, crossPolyV2 (tab Plo) (tab Pup) i j = 0)
    (z : Fin 11 → K) (i j : Fin 4) (hi : ∀ k, lowA (evalP Plo) z (upLow i k) ≠ 0)
    (hj : ∀ k, lowA (evalP Plo) z (upLow j k) ≠ 0) :
    evalP Pup (upVec (evalP Plo) z i 0) *
        (evalP Pup (upVec (evalP Plo) z j 1) - evalP Pup (upVec (evalP Plo) z j 0)) =
      evalP Pup (upVec (evalP Plo) z j 0) *
        (evalP Pup (upVec (evalP Plo) z i 1) - evalP Pup (upVec (evalP Plo) z i 0)) :=
  t48polarRel hlo hup hup (fun i j ↦ hX i j) z i j hi hj

/-! ## Change of coefficient field -/

theorem t48tab_mapP {F : Type*} [Field F] (f : K →+* F) (P : MvPolynomial (Fin 8) K) :
    tab (MvPolynomial.map f P) = f ∘ tab P := by
  ext S
  have hb : (boolVec S : Fin 8 → F) = f ∘ boolVec S := by
    ext j; simp only [boolVec, comp_apply]; split_ifs <;> simp
  simp only [tab, comp_apply]
  rw [hb, MvPolynomial.eval_map, show (MvPolynomial.eval (boolVec S)) P =
    eval₂ (RingHom.id K) (boolVec S) P from rfl, MvPolynomial.eval₂_comp_left]
  rfl

/-- The all-pairs first-pair identity survives a change of coefficient field. -/
theorem t48polar_map {F : Type*} [Field F] (f : K →+* F) {Plo U0 U1 : MvPolynomial (Fin 8) K}
    (hX : ∀ i j, upperBV2 (tab Plo) (tab U0) i * upperAV2 (tab Plo) (tab U1) j -
      upperBV2 (tab Plo) (tab U0) j * upperAV2 (tab Plo) (tab U1) i = 0) (i j : Fin 4) :
    upperBV2 (tab (MvPolynomial.map f Plo)) (tab (MvPolynomial.map f U0)) i *
        upperAV2 (tab (MvPolynomial.map f Plo)) (tab (MvPolynomial.map f U1)) j -
      upperBV2 (tab (MvPolynomial.map f Plo)) (tab (MvPolynomial.map f U0)) j *
        upperAV2 (tab (MvPolynomial.map f Plo)) (tab (MvPolynomial.map f U1)) i = 0 := by
  rw [t48tab_mapP, t48tab_mapP, t48tab_mapP, ← map_upperBV2, ← map_upperBV2, ← map_upperAV2,
    ← map_upperAV2, ← map_mul, ← map_mul, ← map_sub, hX i j, map_zero]

end

end IntegrableSystems.CubeType.O2ConjS1
