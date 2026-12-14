module

public import IntegrableSystems.Classification.CubeTypeFirstOrderNondegenerate
public import IntegrableSystems.Classification.CubeTypeN2MoveTwo
public import IntegrableSystems.Classification.MiwaCube
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# A polynomial star-cycle obstruction on the four lower faces

The identity below involves only lower-face Wronskians. Its proof uses the actual
first-order solution, proves the three components at upper face one nonzero, and
cancels them after multiplying three cofactor identities. No local cofactor is
assumed nonzero, so all rank-drop cases remain included.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.FirstOrderStarCycle

open Function Finset MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-- A lower Wronskian is the renamed split determinant at its local slot. -/
theorem lowerW_faceMap [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (ℓ : Fin 4) {s : Fin 8} (hs : s ≠ 7) :
    lowerW (evalP R) (faceMap ℓ s) ℓ =
      rename (faceMap ℓ) (splitA₀ R s * splitB₁ R s - splitA₁ R s * splitB₀ R s) := by
  have he : lowerW (evalP R) (faceMap ℓ s) ℓ =
      -slotDisc (evalP R) (lowerVec 0 ℓ) 1 s := by
    rw [lowerW_eq, Fin.sum_univ_eight]
    fin_cases ℓ <;> fin_cases s <;>
      (as_aux_lemma => simp_all [faceMap, lowerVec])
  rw [he]
  apply MvPolynomial.funext
  intro z
  rw [map_neg, FirstOrderNondegenerate.eval_slotDisc_comm]
  rw [FirstOrderNondegenerate.slotDisc_eq_neg_slotDet _ _ _ hs
    (by fin_cases ℓ <;> simp [lowerVec]) (by simp), neg_neg]
  rw [eval_slotDet hR hs _ _ (by simp)]
  simp only [Pi.one_apply, map_one]
  have hc : update (update (fun _ : Fin 8 ↦ (1 : K)) s 1) 7 1 = fun _ ↦ 1 := by
    funext v
    simp [update_apply]
  rw [hc]
  simp only [prod_const_one, one_pow, one_mul, div_one, eval_rename]
  apply evalP_congr_vars
  intro v hv
  have hv7 := (mem_vars_splitDet hv).2.1
  fin_cases ℓ <;> fin_cases v <;>
    (as_aux_lemma => simp_all [lowerVec, faceMap])

/-- Essential slots give nonzero lower Wronskians on every lower face. -/
theorem lowerW_ne_zero [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (h7 : R.degreeOf 7 = 1)
    (ℓ : Fin 4) {s : Fin 8} (hs : s ≠ 7) (hsR : s ∈ R.vars) :
    lowerW (evalP R) (faceMap ℓ s) ℓ ≠ 0 := by
  rw [lowerW_faceMap hR ℓ hs]
  exact rename_ne_zero_of_injective (faceMap_injective ℓ)
    (splitDet_ne_zero hirr hR h7 hs hsR)

private theorem eval_upperDisc_nonzero {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (z : Fin 11 → K) (hz : (initialOfCoords z).EightSlopeRegular (evalP R))
    (k : Fin 3)
    (hD : eval ((initialOfCoords z).upperFace (evalP R) 0)
      (splitA₀ R (![4, 5, 6] k) * splitB₁ R (![4, 5, 6] k) -
        splitA₁ R (![4, 5, 6] k) * splitB₀ R (![4, 5, 6] k)) ≠ 0) :
    eval z (upperDisc (evalP R) 0 k) ≠ 0 := by
  have hQ := multiAffine_evalP hR
  have hl := ((eightSlopeRegular_iff _).mp hz).1
  let s : Fin 8 := ![4, 5, 6] k
  have hs : s ≠ 7 := by fin_cases k <;> decide
  let n : Fin 8 → K := fun j ↦ eval z (upperN (evalP R) 0 0 j)
  let d : Fin 8 → K := fun j ↦ eval z (upperD (evalP R) 1 0 j)
  have hd : ∀ v, v ≠ s → v ≠ 7 → d v ≠ 0 := by
    intro v hv hv7
    fin_cases v <;> simp_all [d, upperD, eval_lowerA hQ]
  have he : eval (fun v ↦ n v / d v)
      (splitA₀ R s * splitB₁ R s - splitA₁ R s * splitB₀ R s) =
      eval ((initialOfCoords z).upperFace (evalP R) 0)
        (splitA₀ R s * splitB₁ R s - splitA₁ R s * splitB₀ R s) := by
    apply evalP_congr_vars
    intro v hv
    have hv7 := (mem_vars_splitDet hv).2.1
    fin_cases v <;> first
      | exact (hv7 rfl).elim
      | simp [n, d, upperN, upperD, eval_lowerA hQ, eval_lowerB hQ,
          Initial.upperFace, Initial.faceUpper₁, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄,
          Initial.lowerFace, solve, face, initialOfCoords]
  have hp : (∏ v, update (update d s 1) 7 1 v) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro v _
    by_cases h7 : v = 7
    · simp [h7]
    · by_cases hvs : v = s
      · simp [hvs, hs]
      · simpa [update_of_ne h7, update_of_ne hvs] using hd v hvs h7
  rw [upperDisc, FirstOrderNondegenerate.eval_slotDisc_comm]
  change slotDisc (evalP R) n d s ≠ 0
  rw [FirstOrderNondegenerate.slotDisc_eq_neg_slotDet _ n d hs
    (by simp [n, upperN]) (by simp [d, upperD]), neg_ne_zero,
    eval_slotDet hR hs n d hd, he]
  exact mul_ne_zero (pow_ne_zero 2 hp) hD

/-- All three actual upper components at face one are nonzero. Original regularity
and essential slots suffice; this lemma does not assume agreement. -/
theorem upperDisc_one_ne_zero [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (h7 : R.degreeOf 7 = 1)
    (h6 : (6 : Fin 8) ∈ R.vars) (hreg : regPoly (evalP R) ≠ 0)
    (k : Fin 3) (hk : (![4, 5, 6] k : Fin 8) ∈ R.vars) :
    upperDisc (evalP R) 0 k ≠ 0 := by
  have hD0 := upperDetAt_ne_zero_one hirr hR h7 h6
    (u := ![4, 5, 6] k) (by fin_cases k <;> decide) hk
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr (mul_ne_zero hreg hD0)
  rw [map_mul] at hz
  have hr := (eval_regPoly_ne_zero_iff (multiAffine_evalP hR) z).mp (left_ne_zero_of_mul hz)
  have hl := ((eightSlopeRegular_iff _).mp hr).1
  have hD := right_ne_zero_of_mul hz
  rw [eval_upperDetAt hR z _ 0 (fun _ ↦ hl _)] at hD
  intro h0
  exact eval_upperDisc_nonzero hR z hr k (right_ne_zero_of_mul hD) (by rw [h0, map_zero])

/-- The initial coordinate opposite the pair of upper directions `i,j`.
Diagonal entries are unused. -/
def pairCoord : Fin 4 → Fin 4 → Fin 11 :=
  ![![0, 10, 9, 8], ![10, 0, 7, 6], ![9, 7, 0, 5], ![8, 6, 5, 0]]

/-- The lower face omitting the indicated upper direction. -/
def lowerFace : Fin 4 → Fin 4 := ![3, 2, 1, 0]

/-- The coefficient of a symmetric edge variable in a singleton equation, with
the pair denominators cleared. It uses two actual lower Wronskians. -/
def triangleEntry {A : Type*} [CommRing A] (W : Fin 11 → Fin 4 → A)
    (k i j : Fin 4) : A :=
  W ⟨k.val + 1, by omega⟩ (lowerFace j) * W (pairCoord i j) (lowerFace i)

/-- The cofactor associated with edge `i,j` in the triangle on `i,j,l`,
using the singleton coordinate in direction `k`. No nonzero-rank guard is imposed. -/
def triangleCofactor {A : Type*} [CommRing A] (W : Fin 11 → Fin 4 → A)
    (k i j l : Fin 4) : A :=
  triangleEntry W k i l * triangleEntry W k j l -
    triangleEntry W k i l * triangleEntry W k l j -
    triangleEntry W k j l * triangleEntry W k l i

/-- The denominator-cleared cycle around upper direction one. This is a polynomial
in lower-face data, including every zero-cofactor stratum. -/
def starCycle {A : Type*} [CommRing A] (W : Fin 11 → Fin 4 → A) : A :=
  triangleCofactor W 3 0 1 2 * triangleCofactor W 1 0 2 3 * triangleCofactor W 2 0 3 1 -
    triangleCofactor W 3 0 2 1 * triangleCofactor W 1 0 3 2 * triangleCofactor W 2 0 1 3

private theorem triangle_cross {A : Type*} [CommRing A]
    (a b c p q r s t u : A)
    (h1 : a * p + b * q = a * r + c * s)
    (h2 : a * p + b * q = b * t + c * u) :
    a * (p * u - p * s - u * r) = b * (q * s - q * u - s * t) := by
  linear_combination u * h1 - s * h2

private theorem starCycle_of_solution {A : Type*} [CommRing A] [IsDomain A]
    (W : Fin 11 → Fin 4 → A) (x : Fin 4 → Fin 4 → A)
    (hsym : ∀ i j, x i j = x j i)
    (h01 : x 0 1 ≠ 0) (h02 : x 0 2 ≠ 0) (h03 : x 0 3 ≠ 0)
    (htri : ∀ k j l : Fin 4, k ≠ 0 → k ≠ j → k ≠ l →
      0 ≠ j → 0 ≠ l → j ≠ l →
      x 0 j * triangleEntry W k 0 j + x 0 l * triangleEntry W k 0 l =
        x j 0 * triangleEntry W k j 0 + x j l * triangleEntry W k j l) :
    starCycle W = 0 := by
  have hc (k j l : Fin 4) (hk0 : k ≠ 0) (hkj : k ≠ j) (hkl : k ≠ l)
      (h0j : 0 ≠ j) (h0l : 0 ≠ l) (hjl : j ≠ l) :
      x 0 j * triangleCofactor W k 0 l j = x 0 l * triangleCofactor W k 0 j l := by
    have h1 := htri k j l hk0 hkj hkl h0j h0l hjl
    have h2 := htri k l j hk0 hkl hkj h0l h0j hjl.symm
    rw [hsym j 0] at h1
    rw [hsym l 0, hsym l j] at h2
    exact triangle_cross _ _ _ _ _ _ _ _ _ h1 (by simpa only [add_comm] using h2)
  have h1 := hc 3 1 2 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have h2 := hc 1 2 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have h3 := hc 2 3 1 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have he : (x 0 1 * x 0 2 * x 0 3) *
      (triangleCofactor W 3 0 2 1 * triangleCofactor W 1 0 3 2 *
        triangleCofactor W 2 0 1 3) =
      (x 0 1 * x 0 2 * x 0 3) *
      (triangleCofactor W 3 0 1 2 * triangleCofactor W 1 0 2 3 *
        triangleCofactor W 2 0 3 1) := by
    calc
      _ = (x 0 1 * triangleCofactor W 3 0 2 1) *
          (x 0 2 * triangleCofactor W 1 0 3 2) *
          (x 0 3 * triangleCofactor W 2 0 1 3) := by ring
      _ = (x 0 2 * triangleCofactor W 3 0 1 2) *
          (x 0 3 * triangleCofactor W 1 0 2 3) *
          (x 0 1 * triangleCofactor W 2 0 3 1) := by rw [h1, h2, h3]
      _ = _ := by ring
  exact sub_eq_zero.mpr (mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h01 h02) h03) he).symm

private def upperColumn : Fin 4 → Fin 4 → Fin 3 :=
  ![![0, 2, 1, 0], ![2, 0, 1, 0], ![2, 1, 0, 0], ![2, 1, 0, 0]]

private theorem lowerW_zero (Q : (Fin 8 → K) → K) (u : Fin 11) (ℓ : Fin 4)
    (hu : ∀ s : Fin 8, s ≠ 7 → faceMap ℓ s ≠ u) : lowerW Q u ℓ = 0 := by
  rw [lowerW_eq]
  have he : ∀ s : Fin 8, pderiv u (lowerVec (K := K) 0 ℓ s) = 0 := by
    intro s
    by_cases hs : s = 7
    · subst hs
      fin_cases ℓ <;> simp [lowerVec]
    · have hsu := hu s hs
      fin_cases ℓ <;> fin_cases s <;> simp_all [faceMap, lowerVec, eq_comm]
  simp [he]

private theorem firstOrder_sums [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (hG : GenericAgree (evalP R))
    (u : Fin 11) (i j : Fin 4)
    (hi : ∀ s, upperRaw i s ≠ u) (hj : ∀ s, upperRaw j s ≠ u) :
    ∑ k, lowerW (evalP R) u (upperLow i k) * firstOrderVec (evalP R) (i, k) =
      ∑ k, lowerW (evalP R) u (upperLow j k) * firstOrderVec (evalP R) (j, k) := by
  have hcross := crossPoly_eq_zero_of_genericAgree (multiAffine_evalP hR) hG i j
  have he := firstOrderRow_dotProduct (evalP R) u i j hi hj hcross
  have key (m : Fin 4) :
      ∑ p : Fin 4 × Fin 3,
        (if p.1 = m then lowerW (evalP R) u (upperLow m p.2) else 0) *
          firstOrderVec (evalP R) p =
        ∑ k, lowerW (evalP R) u (upperLow m k) * firstOrderVec (evalP R) (m, k) := by
    rw [Fintype.sum_prod_type, sum_eq_single m]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  simp only [firstOrderRow, sub_mul, sum_sub_distrib, key] at he
  exact sub_eq_zero.mp he

private theorem pair_relation [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (hG : GenericAgree (evalP R))
    (i j : Fin 4) (hij : i ≠ j) :
    firstOrderVec (evalP R) (i, upperColumn i j) *
        lowerW (evalP R) (pairCoord i j) (lowerFace j) =
      firstOrderVec (evalP R) (j, upperColumn j i) *
        lowerW (evalP R) (pairCoord i j) (lowerFace i) := by
  have hi : ∀ s, upperRaw i s ≠ pairCoord i j := by
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
  have hj : ∀ s, upperRaw j s ≠ pairCoord i j := by
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
  have he := firstOrder_sums hR hG (pairCoord i j) i j hi hj
  have hz (ℓ : Fin 4) (hl : ℓ ≠ lowerFace i) (hl' : ℓ ≠ lowerFace j) :
      lowerW (evalP R) (pairCoord i j) ℓ = 0 := by
    apply lowerW_zero
    fin_cases i <;> fin_cases j <;> fin_cases ℓ <;>
      first | exact (hij rfl).elim | exact (hl rfl).elim | exact (hl' rfl).elim | decide
  have hz0 := hz 0
  have hz1 := hz 1
  have hz2 := hz 2
  have hz3 := hz 3
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  all_goals norm_num [lowerFace, pairCoord] at hz0 hz1 hz2 hz3
  all_goals simpa [Fin.sum_univ_three, upperLow, upperColumn, pairCoord, lowerFace,
    hz0, hz1, hz2, hz3, mul_comm] using he

private theorem singleton_sums {A : Type*} [CommRing A]
    (W : Fin 11 → Fin 4 → A) (v : Fin 4 × Fin 3 → A)
    (k j l : Fin 4) (hk0 : k ≠ 0) (hkj : k ≠ j) (hkl : k ≠ l)
    (h0j : 0 ≠ j) (h0l : 0 ≠ l) (hjl : j ≠ l)
    (hz : W ⟨k.val + 1, by omega⟩ (lowerFace k) = 0)
    (he : ∑ a, W ⟨k.val + 1, by omega⟩ (upperLow 0 a) * v (0, a) =
      ∑ a, W ⟨k.val + 1, by omega⟩ (upperLow j a) * v (j, a)) :
    v (0, upperColumn 0 j) * W ⟨k.val + 1, by omega⟩ (lowerFace j) +
      v (0, upperColumn 0 l) * W ⟨k.val + 1, by omega⟩ (lowerFace l) =
    v (j, upperColumn j 0) * W ⟨k.val + 1, by omega⟩ (lowerFace 0) +
      v (j, upperColumn j l) * W ⟨k.val + 1, by omega⟩ (lowerFace l) := by
  fin_cases k <;> fin_cases j <;> fin_cases l <;> first
    | exact (hk0 rfl).elim
    | exact (hkj rfl).elim
    | exact (hkl rfl).elim
    | exact (h0j rfl).elim
    | exact (h0l rfl).elim
    | exact (hjl rfl).elim
    | skip
  all_goals norm_num [lowerFace] at hz
  all_goals simpa [Fin.sum_univ_three, upperLow, upperColumn, lowerFace,
    hz, mul_comm, add_comm] using he

private theorem singleton_relation [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (hG : GenericAgree (evalP R))
    (k j l : Fin 4) (hk0 : k ≠ 0) (hkj : k ≠ j) (hkl : k ≠ l)
    (h0j : 0 ≠ j) (h0l : 0 ≠ l) (hjl : j ≠ l) :
    firstOrderVec (evalP R) (0, upperColumn 0 j) *
        lowerW (evalP R) ⟨k.val + 1, by omega⟩ (lowerFace j) +
      firstOrderVec (evalP R) (0, upperColumn 0 l) *
        lowerW (evalP R) ⟨k.val + 1, by omega⟩ (lowerFace l) =
    firstOrderVec (evalP R) (j, upperColumn j 0) *
        lowerW (evalP R) ⟨k.val + 1, by omega⟩ (lowerFace 0) +
      firstOrderVec (evalP R) (j, upperColumn j l) *
        lowerW (evalP R) ⟨k.val + 1, by omega⟩ (lowerFace l) := by
  let u : Fin 11 := ⟨k.val + 1, by omega⟩
  have hi : ∀ s, upperRaw 0 s ≠ u := by
    fin_cases k <;> first | exact (hk0 rfl).elim | decide
  have hj : ∀ s, upperRaw j s ≠ u := by
    fin_cases k <;> fin_cases j <;> first | exact (hkj rfl).elim | decide
  have hz : lowerW (evalP R) u (lowerFace k) = 0 := by
    apply lowerW_zero
    fin_cases k <;> decide
  exact singleton_sums _ _ k j l hk0 hkj hkl h0j h0l hjl hz
    (firstOrder_sums hR hG u 0 j hi hj)

/-- Original generic agreement forces the explicit lower-face star-cycle polynomial
to vanish. Only essential slots `4,5,6` are needed in addition to irreducibility and
multiaffinity. There is no homogeneity, characteristic, or nonzero-cofactor premise. -/
theorem starCycle_eq_zero_of_genericAgree [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R)
    (h4 : (4 : Fin 8) ∈ R.vars) (h5 : (5 : Fin 8) ∈ R.vars)
    (h6 : (6 : Fin 8) ∈ R.vars) (hG : GenericAgree (evalP R)) :
    starCycle (lowerW (evalP R)) = 0 := by
  let P := MvPolynomial (Fin 11) K
  let F := FractionRing P
  let φ : P →+* F := algebraMap P F
  have hφ : Injective φ := IsFractionRing.injective P F
  let W : Fin 11 → Fin 4 → F := fun u ℓ ↦ φ (lowerW (evalP R) u ℓ)
  let v : Fin 4 × Fin 3 → F := fun p ↦ φ (firstOrderVec (evalP R) p)
  let L : Fin 4 → Fin 4 → F := fun i j ↦ W (pairCoord i j) (lowerFace j)
  let x : Fin 4 → Fin 4 → F := fun i j ↦ v (i, upperColumn i j) / L j i
  have h7 := degreeOf_seven_of_genericAgree hR hG
  have h456 (s : Fin 8) (hs : s ∈ ({4, 5, 6} : Finset (Fin 8))) : s ∈ R.vars := by
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> assumption
  have hL (i j : Fin 4) (hij : i ≠ j) : L i j ≠ 0 := by
    have he : ∃ s : Fin 8, s ∈ ({4, 5, 6} : Finset (Fin 8)) ∧
        faceMap (lowerFace j) s = pairCoord i j := by
      fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
    obtain ⟨s, hs, he⟩ := he
    have hs7 : s ≠ 7 := by
      intro h
      subst h
      exact (by decide : (7 : Fin 8) ∉ ({4, 5, 6} : Finset (Fin 8))) hs
    have hn := lowerW_ne_zero hirr hR h7 (lowerFace j) hs7 (h456 s hs)
    rw [he] at hn
    exact fun hz ↦ hn (hφ (by simpa only [map_zero] using hz))
  have hp (i j : Fin 4) : pairCoord i j = pairCoord j i := by
    fin_cases i <;> fin_cases j <;> rfl
  have hsym (i j : Fin 4) : x i j = x j i := by
    by_cases hij : i = j
    · subst hij
      rfl
    apply (div_eq_div_iff (hL j i (Ne.symm hij)) (hL i j hij)).mpr
    have he := congrArg φ (pair_relation hR hG i j hij)
    simpa only [map_mul, x, v, L, W, hp j i] using he
  have hreg := ((genericAgree_iff (multiAffine_evalP hR)).mp hG).1
  have hA (m : Fin 4) : upperA (evalP R) m ≠ 0 := fun hm ↦ hreg (by
    rw [regPoly, prod_eq_zero (mem_univ m) hm, mul_zero])
  have hv (k : Fin 3) : v (0, k) ≠ 0 := by
    have hk : (![4, 5, 6] k : Fin 8) ∈ R.vars := by
      fin_cases k <;> assumption
    have hn : firstOrderVec (evalP R) (0, k) ≠ 0 :=
      mul_ne_zero (upperDisc_one_ne_zero hirr hR h7 h6 hreg k hk)
        (prod_ne_zero_iff.mpr fun m _ ↦ pow_ne_zero 2 (hA m))
    exact fun hz ↦ hn (hφ (by simpa only [map_zero] using hz))
  have hx (j : Fin 4) (hj : 0 ≠ j) : x 0 j ≠ 0 :=
    div_ne_zero (hv (upperColumn 0 j)) (hL j 0 hj.symm)
  have he (k i j : Fin 4) (hij : i ≠ j) :
      x i j * triangleEntry W k i j =
        v (i, upperColumn i j) * W ⟨k.val + 1, by omega⟩ (lowerFace j) := by
    dsimp only [x, triangleEntry, L]
    rw [hp j i]
    have hn : W (pairCoord i j) (lowerFace i) ≠ 0 := by
      simpa only [L, hp j i] using hL j i hij.symm
    rw [mul_comm _ (W _ (lowerFace i)), ← mul_assoc, div_mul_cancel₀ _ hn]
  have htri (k j l : Fin 4) (hk0 : k ≠ 0) (hkj : k ≠ j) (hkl : k ≠ l)
      (h0j : 0 ≠ j) (h0l : 0 ≠ l) (hjl : j ≠ l) :
      x 0 j * triangleEntry W k 0 j + x 0 l * triangleEntry W k 0 l =
        x j 0 * triangleEntry W k j 0 + x j l * triangleEntry W k j l := by
    rw [he k 0 j h0j, he k 0 l h0l, he k j 0 h0j.symm, he k j l hjl]
    simpa only [map_add, map_mul, v, W] using
      congrArg φ (singleton_relation hR hG k j l hk0 hkj hkl h0j h0l hjl)
  have hc := starCycle_of_solution W x hsym (hx 1 (by decide)) (hx 2 (by decide))
    (hx 3 (by decide)) htri
  apply hφ
  simpa only [starCycle, triangleCofactor, triangleEntry, map_sub, map_mul, map_zero, W] using hc

/-- In particular, the concrete star-cycle obstruction holds throughout the
irreducible full-support locus of original O2, in every total degree. -/
theorem starCycle_eq_zero_of_fullSupport [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (hvars : R.vars = univ)
    (hG : GenericAgree (evalP R)) : starCycle (lowerW (evalP R)) = 0 :=
  starCycle_eq_zero_of_genericAgree hirr hR (by rw [hvars]; exact mem_univ _)
    (by rw [hvars]; exact mem_univ _) (by rw [hvars]; exact mem_univ _) hG

/-- A nonzero value of this single explicit lower-data polynomial excludes original
generic agreement, without an upper nonvanishing witness or local cofactor chart. -/
theorem not_genericAgree_of_starCycle [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R)
    (h4 : (4 : Fin 8) ∈ R.vars) (h5 : (5 : Fin 8) ∈ R.vars)
    (h6 : (6 : Fin 8) ∈ R.vars) (hcycle : starCycle (lowerW (evalP R)) ≠ 0) :
    ¬ GenericAgree (evalP R) := fun hG ↦
  hcycle (starCycle_eq_zero_of_genericAgree hirr hR h4 h5 h6 hG)

private def allPlusLowerB : Fin 4 → MvPolynomial (Fin 11) K :=
  ![X 1 * X 8 + X 2 * X 6 + X 3 * X 5,
    X 1 * X 9 + X 2 * X 7 + X 4 * X 5,
    X 1 * X 10 + X 3 * X 7 + X 4 * X 6,
    X 2 * X 10 + X 3 * X 9 + X 4 * X 8]

private theorem allPlus_lowerA [Infinite K] (ℓ : Fin 4) :
    lowerA (miwa (1 : K) 1 1 1) ℓ = X 0 := by
  apply MvPolynomial.funext
  intro z
  rw [eval_lowerA (miwa_multiAffine _ _ _ _)]
  fin_cases ℓ <;> simp [miwa_slope, Initial.lowerFace, Initial.faceLower₁₂₃,
    Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, initialOfCoords]

private theorem allPlus_lowerB [Infinite K] (ℓ : Fin 4) :
    lowerB (miwa (1 : K) 1 1 1) ℓ = allPlusLowerB ℓ := by
  apply MvPolynomial.funext
  intro z
  rw [eval_lowerB (miwa_multiAffine _ _ _ _)]
  fin_cases ℓ <;> simp [miwa, allPlusLowerB, Initial.lowerFace, Initial.faceLower₁₂₃,
    Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, initialOfCoords]

/-- Exact nontriviality control: the all-plus Miwa form fails this specific
star polynomial at a fixed packet. Its prior inconsistency theorem is not used. -/
theorem eval_starCycle_allPlus [Infinite K] :
    eval (![1, 1, 1, 1, 1, 1, 2, 4, 3, 5, 7] : Fin 11 → K)
      (starCycle (lowerW (miwa (1 : K) 1 1 1))) = 64 := by
  norm_num [starCycle, triangleCofactor, triangleEntry, lowerFace, pairCoord,
    lowerW, allPlus_lowerA, allPlus_lowerB, allPlusLowerB, Derivation.leibniz,
    smul_eq_mul, pderiv_X]

/-- In characteristic zero the lower-face star-cycle obstruction is a genuinely
nonzero polynomial on this multiaffine control. -/
theorem starCycle_allPlus_ne_zero [CharZero K] :
    starCycle (lowerW (miwa (1 : K) 1 1 1)) ≠ 0 := by
  intro h
  have he := eval_starCycle_allPlus (K := K)
  rw [h, map_zero] at he
  norm_num at he

end

end IntegrableSystems.CubeType.FirstOrderStarCycle
