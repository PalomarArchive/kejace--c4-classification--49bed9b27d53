module

public import IntegrableSystems.Classification.CubeTypeFirstOrder
public import IntegrableSystems.Classification.CubeTypeN2SupportRules
public import IntegrableSystems.Classification.CubeTypeN2Coincide

/-!
# A nonzero first-order vector for irreducible cube equations

The existing realization of upper face one supplies a nonzero slot determinant.
Its precise relation with the new first-order determinant makes every admissible
twelve-row minor vanish for an originally agreeing irreducible equation with an
essential sixth slot. No homogeneity or symmetry is assumed.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.FirstOrderNondegenerate

open Function Finset MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-- The first-order slot determinant and the earlier root determinant have opposite
signs at the actual top pair `(0,1)`. This is an algebraic identity, with no MA premise. -/
theorem slotDisc_eq_neg_slotDet {A : Type*} [CommRing A] [Algebra K A]
    (Q : (Fin 8 → K) → K) (n d : Fin 8 → A) {j : Fin 8} (hj : j ≠ 7)
    (hn : n 7 = 0) (hd : d 7 = 1) : slotDisc Q n d j = -slotDet Q j n d := by
  have hN : update n 7 0 = n := update_eq_self_iff.mpr hn.symm
  have hD : update d 7 1 = d := update_eq_self_iff.mpr hd.symm
  have hn' (a : A) : update (update n j a) 7 0 = update n j a := by
    rw [update_comm hj, hN]
  have hd' : update (update d j 1) 7 1 = update d j 1 := by
    rw [update_comm hj, hD]
  have he (a : A) :
      homog Q (update (update n j a) 7 1) (update (update d j 1) 7 0) =
        homog Q (update (update n j a) 7 1) (update d j 1) -
          homog Q (update n j a) (update d j 1) := by
    rw [homog_update_seven, hn', hd']
    ring
  simp only [slotDisc, slotDet, he, hd', hn']
  simp only [update_comm hj.symm]
  ring

/-- Evaluation commutes with the first-order slot determinant. -/
theorem eval_slotDisc_comm {τ : Type*} (Q : (Fin 8 → K) → K) (j : Fin 8)
    (n d : Fin 8 → MvPolynomial τ K) (z : τ → K) :
    eval z (slotDisc Q n d j) =
      slotDisc Q (fun k ↦ eval z (n k)) (fun k ↦ eval z (d k)) j := by
  simp only [slotDisc, map_sub, map_mul, eval_homog]
  have he (v : Fin 8 → MvPolynomial τ K) (i : Fin 8) (a : MvPolynomial τ K) :
      (fun k ↦ eval z (update v i a k)) = update (fun k ↦ eval z (v k)) i (eval z a) := by
    funext k
    by_cases hk : k = i <;> simp [hk]
  simp only [he, map_zero, map_one]

private theorem eval_upperDisc_nonzero {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (z : Fin 11 → K) (hz : (initialOfCoords z).EightSlopeRegular (evalP R))
    (hD : eval ((initialOfCoords z).upperFace (evalP R) 0)
      (splitA₀ R 6 * splitB₁ R 6 - splitA₁ R 6 * splitB₀ R 6) ≠ 0) :
    eval z (upperDisc (evalP R) 0 2) ≠ 0 := by
  have hQ := multiAffine_evalP hR
  have hl := ((eightSlopeRegular_iff _).mp hz).1
  let n : Fin 8 → K := fun j ↦ eval z (upperN (evalP R) 0 0 j)
  let d : Fin 8 → K := fun j ↦ eval z (upperD (evalP R) 1 0 j)
  have hd : ∀ v, v ≠ (6 : Fin 8) → v ≠ 7 → d v ≠ 0 := by
    intro v hv hv7
    fin_cases v <;> simp_all [d, upperD, eval_lowerA hQ]
  have he : eval (fun v ↦ n v / d v)
      (splitA₀ R 6 * splitB₁ R 6 - splitA₁ R 6 * splitB₀ R 6) =
      eval ((initialOfCoords z).upperFace (evalP R) 0)
        (splitA₀ R 6 * splitB₁ R 6 - splitA₁ R 6 * splitB₀ R 6) := by
    apply evalP_congr_vars
    intro v hv
    obtain ⟨hv6, hv7, -⟩ := mem_vars_splitDet hv
    fin_cases v <;> first
      | exact (hv6 rfl).elim
      | exact (hv7 rfl).elim
      | simp [n, d, upperN, upperD, eval_lowerA hQ, eval_lowerB hQ,
          Initial.upperFace, Initial.faceUpper₁, Initial.x₁₂₃, Initial.x₁₂₄,
          Initial.lowerFace, solve, face, initialOfCoords]
  have hp : (∏ k, update (update d 6 1) 7 1 k) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro k _
    by_cases h7 : k = 7
    · simp [h7]
    · by_cases h6 : k = 6
      · simp [h6]
      · simpa [update_of_ne h7, update_of_ne h6] using hd k h6 h7
  rw [upperDisc, show (![4, 5, 6] : Fin 3 → Fin 8) 2 = 6 from rfl, eval_slotDisc_comm]
  change slotDisc (evalP R) n d 6 ≠ 0
  rw [slotDisc_eq_neg_slotDet _ n d (by decide)
    (by simp [n, upperN]) (by simp [d, upperD]), neg_ne_zero,
    eval_slotDet hR (by decide) n d hd, he]
  exact mul_ne_zero (pow_ne_zero 2 hp) hD

/-- Original regularity suffices for upper first-order nonvanishing. Agreement of the
four upper values is not needed. The essential top and sixth slots remain explicit. -/
theorem upperDisc_ne_zero_of_irreducible_regular [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (h7 : R.degreeOf 7 = 1)
    (h6 : (6 : Fin 8) ∈ R.vars) (hreg : regPoly (evalP R) ≠ 0) :
    upperDisc (evalP R) 0 2 ≠ 0 := by
  have hD0 := upperDetAt_ne_zero_one hirr hR h7 h6 (u := 6) (by decide) h6
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr (mul_ne_zero hreg hD0)
  rw [map_mul] at hz
  have hr := (eval_regPoly_ne_zero_iff (multiAffine_evalP hR) z).mp (left_ne_zero_of_mul hz)
  have hl := ((eightSlopeRegular_iff _).mp hr).1
  have hD := right_ne_zero_of_mul hz
  rw [eval_upperDetAt hR z 6 0 (fun _ ↦ hl _)] at hD
  intro h0
  exact eval_upperDisc_nonzero hR z hr (right_ne_zero_of_mul hD) (by rw [h0, map_zero])

/-- An originally agreeing irreducible multiaffine equation with essential slot six
has a genuinely nonzero upper first-order determinant. No full-support, homogeneity,
or characteristic-zero hypothesis is needed. -/
theorem upperDisc_ne_zero_of_irreducible [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (h6 : (6 : Fin 8) ∈ R.vars)
    (hG : GenericAgree (evalP R)) : upperDisc (evalP R) 0 2 ≠ 0 :=
  upperDisc_ne_zero_of_irreducible_regular hirr hR (degreeOf_seven_of_genericAgree hR hG)
    h6 ((genericAgree_iff (multiAffine_evalP hR)).mp hG).1

/-- The actual first-order kernel vector is nonzero for this original sector. Its
nonvanishing is proved from the original regularity polynomial and an essential slot. -/
theorem firstOrderVec_ne_zero_of_irreducible [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (h6 : (6 : Fin 8) ∈ R.vars)
    (hG : GenericAgree (evalP R)) : firstOrderVec (evalP R) ≠ 0 := by
  have hreg := ((genericAgree_iff (multiAffine_evalP hR)).mp hG).1
  have hA : ∀ m, upperA (evalP R) m ≠ 0 := fun m hm ↦ hreg (by
    rw [regPoly, prod_eq_zero (mem_univ m) hm, mul_zero])
  intro hv
  have hz := congrFun hv (0, 2)
  exact mul_ne_zero (upperDisc_ne_zero_of_irreducible hirr hR h6 hG)
    (prod_ne_zero_iff.mpr fun m _ ↦ pow_ne_zero 2 (hA m)) hz

/-- Every admissible twelve-row minor of the lower-face first-order system vanishes
for the original irreducible agreeing equation with essential slot six. -/
theorem firstOrder_det_eq_zero_of_irreducible [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (h6 : (6 : Fin 8) ∈ R.vars)
    (hG : GenericAgree (evalP R)) (rows : Fin 4 × Fin 3 → Fin 11 × Fin 4 × Fin 4)
    (hrows : ∀ a, (∀ s, upperRaw (rows a).2.1 s ≠ (rows a).1) ∧
      ∀ s, upperRaw (rows a).2.2 s ≠ (rows a).1) :
    (Matrix.of fun a p ↦ firstOrderRow (evalP R) (rows a).1 (rows a).2.1 (rows a).2.2 p).det = 0 := by
  by_contra hd
  exact upperDisc_ne_zero_of_irreducible hirr hR h6 hG
    (upperDisc_eq_zero_of_genericAgree (multiAffine_evalP hR) hG rows hrows hd 0 2)

/-- In particular the necessary rank obstruction applies to every irreducible
full-support cube equation in O2, regardless of total degree or symmetry. -/
theorem firstOrder_det_eq_zero_of_fullSupport [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (hvars : R.vars = univ)
    (hG : GenericAgree (evalP R)) (rows : Fin 4 × Fin 3 → Fin 11 × Fin 4 × Fin 4)
    (hrows : ∀ a, (∀ s, upperRaw (rows a).2.1 s ≠ (rows a).1) ∧
      ∀ s, upperRaw (rows a).2.2 s ≠ (rows a).1) :
    (Matrix.of fun a p ↦ firstOrderRow (evalP R) (rows a).1 (rows a).2.1 (rows a).2.2 p).det = 0 :=
  firstOrder_det_eq_zero_of_irreducible hirr hR (by rw [hvars]; exact mem_univ _) hG rows hrows

/-- A nonzero admissible lower-face minor now excludes original generic agreement
without a separate upper-determinant nonvanishing hypothesis. -/
theorem not_genericAgree_of_firstOrder_det [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (h6 : (6 : Fin 8) ∈ R.vars)
    (rows : Fin 4 × Fin 3 → Fin 11 × Fin 4 × Fin 4)
    (hrows : ∀ a, (∀ s, upperRaw (rows a).2.1 s ≠ (rows a).1) ∧
      ∀ s, upperRaw (rows a).2.2 s ≠ (rows a).1)
    (hdet : (Matrix.of fun a p ↦
      firstOrderRow (evalP R) (rows a).1 (rows a).2.1 (rows a).2.2 p).det ≠ 0) :
    ¬ GenericAgree (evalP R) := fun hG ↦
  hdet (firstOrder_det_eq_zero_of_irreducible hirr hR h6 hG rows hrows)

end

end IntegrableSystems.CubeType.FirstOrderNondegenerate
