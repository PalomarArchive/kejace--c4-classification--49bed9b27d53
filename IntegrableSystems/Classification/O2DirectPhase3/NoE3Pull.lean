/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase2.Phase2Main
public import IntegrableSystems.Classification.O2Direct.ParityRank2Mob

/-!
# O2 Direct-Proof Phase 3 — `NoE3Pull`: Split Determinants & Generic Common Möbius Pullback

Defines the `j`-th split determinant
```lean
def splitDet (P : MvPolynomial (Fin 8) K) (j : Fin 8) : MvPolynomial (Fin 8) K :=
  pderiv 7 P * pderiv j (evalVarZero 7 P) - evalVarZero 7 P * pderiv j (pderiv 7 P)
```
and proves:
1. `splitDet_eq_pderiv_mul`, `notMem_vars_splitDet_seven`, `notMem_vars_splitDet_self`,
   `degreeOf_splitDet_le_two`, `isUnit_of_dvd_pderiv7_and_evalVarZero7`,
   `splitDet_ne_zero_of_irrFull`, `aeval_splitDet_eq_gradP_mul`.
2. **`exists_commonMob_no_e3`**: for any irreducible, full-support, multi-affine, generically
   agreeing `P : MvPolynomial (Fin 8) K` over `[Field K] [Infinite K]`, there exists an
   invertible common Möbius map `g = (t, 1, 1, 0)` (`gdet g = -1 ≠ 0`) such that for
   `P' := cubePull P (fun _ ↦ g)`:
   * `Irreducible P'`, `PolyMA P'`, `P'.vars = Finset.univ`, `GenericAgree (evalP P')`,
     `O2TriRankLE2 P' ↔ O2TriRankLE2 P`;
   * **No** irreducible factor `h` of `splitDet P' j` (`j ≠ 7`) divides `pderiv 7 P'`.

Dependency discipline: ZERO import of `CubeTypeO2MainProof*`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob*`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open IntegrableSystems.CubeType.HomRedFactor
open O2MainConditional O2Thm5Statement O2ListLevelTwist

noncomputable section

variable {K : Type*} [Field K]

/-! ## §1. Split Determinant `splitDet P j` -/

/-- The `j`-th split determinant `D_j(P) = A · (∂_j B) - B · (∂_j A)` where `P = A · X_7 + B`. -/
def splitDet (P : MvPolynomial (Fin 8) K) (j : Fin 8) : MvPolynomial (Fin 8) K :=
  pderiv 7 P * pderiv j (evalVarZero 7 P) - evalVarZero 7 P * pderiv j (pderiv 7 P)

private theorem polyMA_evalVarZero {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (s : Fin 8) :
    PolyMA (evalVarZero s P) := fun v ↦
  MvPolynomial.degreeOf_le_iff.mpr fun m hm ↦ by
    rw [MvPolynomial.mem_support_iff, coeff_evalVarZero] at hm
    split_ifs at hm with h0
    · exact (MvPolynomial.le_degreeOf_of_mem_support v (MvPolynomial.mem_support_iff.mpr hm)).trans (hMA v)
    · exact absurd rfl hm

theorem splitDet_eq_pderiv_mul {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) {j : Fin 8} (hj : j ≠ 7) :
    splitDet P j = pderiv 7 P * pderiv j P - P * pderiv j (pderiv 7 P) := by
  have hP := eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)
  have hpdj : pderiv j P = pderiv j (pderiv 7 P) * X 7 + pderiv j (evalVarZero 7 P) := by
    conv_lhs => rw [hP]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_eq_of_ne hj.symm,
      mul_zero, zero_add]
    ring
  conv_rhs => rw [hpdj]
  have h1 : P * pderiv j (pderiv 7 P) = (pderiv 7 P * X 7 + evalVarZero 7 P) * pderiv j (pderiv 7 P) :=
    congrArg (· * _) hP
  rw [h1]
  unfold splitDet; ring

private lemma coeff_add_apply (p q : MvPolynomial (Fin 8) K) (m : Fin 8 →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m := by simp

theorem notMem_vars_splitDet_seven {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (j : Fin 8) :
    (7 : Fin 8) ∉ (splitDet P j).vars := by
  have hA7 : (7 : Fin 8) ∉ (pderiv 7 P).vars := notMem_vars_pderiv_of_deg_le_one (hMA 7)
  have hB7 : (7 : Fin 8) ∉ (evalVarZero 7 P).vars := notMem_vars_evalVarZero 7 P
  have hAj7 : (7 : Fin 8) ∉ (pderiv j (pderiv 7 P)).vars := fun h ↦ hA7 (vars_pderiv_subset j _ h)
  have hBj7 : (7 : Fin 8) ∉ (pderiv j (evalVarZero 7 P)).vars := fun h ↦ hB7 (vars_pderiv_subset j _ h)
  intro h
  unfold splitDet at h
  rw [sub_eq_add_neg] at h
  rcases Finset.mem_union.mp (vars_add_subset _ _ h) with h1 | h2
  · rcases Finset.mem_union.mp (vars_mul _ _ h1) with ha | hb
    · exact hA7 ha
    · exact hBj7 hb
  · rw [vars_neg] at h2
    rcases Finset.mem_union.mp (vars_mul _ _ h2) with ha | hb
    · exact hB7 ha
    · exact hAj7 hb

theorem notMem_vars_splitDet_self {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (j : Fin 8) :
    j ∉ (splitDet P j).vars := by
  have hA_deg : (pderiv 7 P).degreeOf j ≤ 1 := (degreeOf_pderiv_le_self 7 j P).trans (hMA j)
  have hB_deg : (evalVarZero 7 P).degreeOf j ≤ 1 := polyMA_evalVarZero hMA 7 j
  have hA := eq_pderiv_mul_X_add_of_deg_le_one hA_deg
  have hB := eq_pderiv_mul_X_add_of_deg_le_one hB_deg
  have hsplit : splitDet P j =
      evalVarZero j (pderiv 7 P) * pderiv j (evalVarZero 7 P) -
      evalVarZero j (evalVarZero 7 P) * pderiv j (pderiv 7 P) := by
    unfold splitDet
    have h1 : pderiv 7 P * pderiv j (evalVarZero 7 P) =
        (pderiv j (pderiv 7 P) * X j + evalVarZero j (pderiv 7 P)) * pderiv j (evalVarZero 7 P) :=
      congrArg (· * _) hA
    have h2 : evalVarZero 7 P * pderiv j (pderiv 7 P) =
        (pderiv j (evalVarZero 7 P) * X j + evalVarZero j (evalVarZero 7 P)) * pderiv j (pderiv 7 P) :=
      congrArg (· * _) hB
    rw [h1, h2]; ring
  rw [hsplit]
  have h1 : j ∉ (evalVarZero j (pderiv 7 P)).vars := notMem_vars_evalVarZero j _
  have h2 : j ∉ (pderiv j (evalVarZero 7 P)).vars := notMem_vars_pderiv_of_deg_le_one hB_deg
  have h3 : j ∉ (evalVarZero j (evalVarZero 7 P)).vars := notMem_vars_evalVarZero j _
  have h4 : j ∉ (pderiv j (pderiv 7 P)).vars := notMem_vars_pderiv_of_deg_le_one hA_deg
  intro h
  rw [sub_eq_add_neg] at h
  rcases Finset.mem_union.mp (vars_add_subset _ _ h) with ha | hb
  · rcases Finset.mem_union.mp (vars_mul _ _ ha) with h' | h'
    · exact h1 h'
    · exact h2 h'
  · rw [vars_neg] at hb
    rcases Finset.mem_union.mp (vars_mul _ _ hb) with h' | h'
    · exact h3 h'
    · exact h4 h'

theorem degreeOf_splitDet_le_two {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (j v : Fin 8) :
    (splitDet P j).degreeOf v ≤ 2 := by
  have hA : (pderiv 7 P).degreeOf v ≤ 1 := (degreeOf_pderiv_le_self 7 v P).trans (hMA v)
  have hB : (evalVarZero 7 P).degreeOf v ≤ 1 := polyMA_evalVarZero hMA 7 v
  have hAj : (pderiv j (pderiv 7 P)).degreeOf v ≤ 1 := (degreeOf_pderiv_le_self j v _).trans hA
  have hBj : (pderiv j (evalVarZero 7 P)).degreeOf v ≤ 1 := (degreeOf_pderiv_le_self j v _).trans hB
  unfold splitDet
  exact (degreeOf_sub_le v _ _).trans (max_le
    ((degreeOf_mul_le v _ _).trans (by omega))
    ((degreeOf_mul_le v _ _).trans (by omega)))

/-- For an irreducible, full-support, multi-affine `P` (with `7 ∈ P.vars`), `pderiv 7 P` and
`evalVarZero 7 P` have no common non-unit divisor. -/
theorem isUnit_of_dvd_pderiv7_and_evalVarZero7 {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (h7 : (7 : Fin 8) ∈ P.vars)
    {d : MvPolynomial (Fin 8) K} (hdA : d ∣ pderiv 7 P) (hdB : d ∣ evalVarZero 7 P) :
    IsUnit d := by
  have hdP : d ∣ P := by
    rw [eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)]
    exact dvd_add (dvd_mul_of_dvd_left hdA (X 7)) hdB
  rcases hirr.dvd_iff.mp hdP with hunit | hassoc
  · exact hunit
  · exfalso
    obtain ⟨q, hq⟩ := dvd_trans hassoc.dvd hdA
    have hA0 : pderiv 7 P ≠ 0 := by
      intro h0
      have hP := eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)
      rw [h0, zero_mul, zero_add] at hP
      exact notMem_vars_evalVarZero 7 P (hP ▸ h7)
    have hq0 : q ≠ 0 := fun h0 ↦ hA0 (by rw [hq, h0, mul_zero])
    have hdeg7 : (pderiv 7 P).degreeOf 7 = 0 :=
      (mem_vars_iff_degreeOf_ne_zero.not.mp (notMem_vars_pderiv_of_deg_le_one (hMA 7))) |> not_not.mp
    have hP_deg7 : P.degreeOf 7 = 1 := degreeOf_eq_one_of_mem_vars hMA h7
    have hmul := degreeOf_mul_eq_add (v := 7) hirr.ne_zero hq0
    rw [← hq, hdeg7, hP_deg7] at hmul
    omega

/-- Every split determinant `splitDet P j` (`j ≠ 7`) is nonzero for irreducible full-support `P`. -/
theorem splitDet_ne_zero_of_irrFull {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    {j : Fin 8} (hj : j ≠ 7) : splitDet P j ≠ 0 := by
  intro h0
  have heq : pderiv 7 P * pderiv j (evalVarZero 7 P) = evalVarZero 7 P * pderiv j (pderiv 7 P) :=
    sub_eq_zero.mp h0
  have h7 : (7 : Fin 8) ∈ P.vars := by rw [hvars]; exact mem_univ 7
  have hjv : j ∈ P.vars := by rw [hvars]; exact mem_univ j
  have hA0 : pderiv 7 P ≠ 0 := fun hz ↦ by
    have hP := eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)
    rw [hz, zero_mul, zero_add] at hP
    exact notMem_vars_evalVarZero 7 P (hP ▸ h7)
  have hB0 : evalVarZero 7 P ≠ 0 := fun hz ↦ by
    have hP := eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)
    rw [hz, add_zero] at hP
    have hX7_dvd : X 7 ∣ P := ⟨pderiv 7 P, by rw [mul_comm, ← hP]⟩
    rcases hirr.dvd_iff.mp hX7_dvd with hu | hass
    · have : (X 7 : MvPolynomial (Fin 8) K).vars = ∅ := vars_eq_empty_of_isUnit hu
      rw [vars_X] at this; exact Finset.singleton_ne_empty _ this
    · obtain ⟨u, hu⟩ := hass.symm
      have hP_eq : P = X 7 * (u : MvPolynomial (Fin 8) K) := hu.symm
      have hu_v : (u : MvPolynomial (Fin 8) K).vars = ∅ := vars_eq_empty_of_isUnit u.isUnit
      have hsub : P.vars ⊆ {7} := by
        rw [hP_eq]; exact (vars_mul _ _).trans (by rw [vars_X, hu_v, Finset.union_empty])
      exact hj (Finset.mem_singleton.mp (hsub hjv))
  have hA_dvd : pderiv 7 P ∣ pderiv j (pderiv 7 P) := by
    have hcop : IsRelPrime (pderiv 7 P) (evalVarZero 7 P) := fun d hdA hdB ↦
      isUnit_of_dvd_pderiv7_and_evalVarZero7 hirr hMA h7 hdA hdB
    have hdvd : pderiv 7 P ∣ evalVarZero 7 P * pderiv j (pderiv 7 P) := ⟨pderiv j (evalVarZero 7 P), heq.symm⟩
    exact hcop.dvd_of_dvd_mul_left hdvd
  have hAj0 : pderiv j (pderiv 7 P) = 0 := by
    by_contra hne
    obtain ⟨q, hq⟩ := hA_dvd
    have hq0 : q ≠ 0 := fun hz ↦ hne (by rw [hq, hz, mul_zero])
    have hA_deg : (pderiv 7 P).degreeOf j ≤ 1 := (degreeOf_pderiv_le_self 7 j P).trans (hMA j)
    have hAj_deg : (pderiv j (pderiv 7 P)).degreeOf j = 0 :=
      (mem_vars_iff_degreeOf_ne_zero.not.mp (notMem_vars_pderiv_of_deg_le_one hA_deg)) |> not_not.mp
    have hmul := degreeOf_mul_eq_add (v := j) hA0 hq0
    rw [← hq, hAj_deg] at hmul
    have hA_j0 : (pderiv 7 P).degreeOf j = 0 := by omega
    have hj_notA : j ∉ (pderiv 7 P).vars := mem_vars_iff_degreeOf_ne_zero.not.mpr (not_not.mpr hA_j0)
    exact hne (pderiv_eq_zero_of_notMem_vars hj_notA)
  rw [hAj0, mul_zero] at heq
  have hBj0 : pderiv j (evalVarZero 7 P) = 0 := (mul_eq_zero.mp heq).resolve_left hA0
  have hPj0 : pderiv j P = 0 := by
    rw [eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_eq_of_ne hj.symm,
      mul_zero, zero_add, hAj0, hBj0]
  have hP_j := eq_pderiv_mul_X_add_of_deg_le_one (hMA j)
  rw [hPj0, zero_mul, zero_add] at hP_j
  exact notMem_vars_evalVarZero j P (hP_j ▸ hjv)

theorem aeval_splitDet_eq_gradP_mul [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (hGA : GenericAgree (evalP P)) (c : Fin 8) {j : Fin 8} (hj : j ≠ 7) :
    aeval (cubeRestrict P c) (splitDet P j) = gradP P c 7 * gradP P c j := by
  rw [splitDet_eq_pderiv_mul hMA hj, map_sub, map_mul, map_mul,
    aeval_cubeRestrict_eq_zero hMA hGA c, zero_mul, sub_zero]
  rfl

/-! ## §2. Generic Common Möbius Pullback Eliminating All `h ∣ A` Factors (`NoE3Pull`) -/

private theorem cubePull_t110_split {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (t : K) :
    let g : K × K × K × K := (t, 1, 1, 0)
    let As := facePull (Finset.univ.erase 7) (fun _ ↦ g) (pderiv 7 P)
    let Bs := facePull (Finset.univ.erase 7) (fun _ ↦ g) (evalVarZero 7 P)
    cubePull P (fun _ ↦ g) = (C t * As + Bs) * X 7 + As ∧
    pderiv 7 (cubePull P (fun _ ↦ g)) = C t * As + Bs ∧
    evalVarZero 7 (cubePull P (fun _ ↦ g)) = As := by
  classical
  intro g As Bs
  have hP := eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)
  have hA_sub : (pderiv 7 P).vars ⊆ Finset.univ.erase 7 := fun v hv ↦
    Finset.mem_erase.mpr ⟨fun h ↦ notMem_vars_pderiv_of_deg_le_one (hMA 7) (h ▸ hv), mem_univ v⟩
  have hB_sub : (evalVarZero 7 P).vars ⊆ Finset.univ.erase 7 := fun v hv ↦
    Finset.mem_erase.mpr ⟨fun h ↦ notMem_vars_evalVarZero 7 P (h ▸ hv), mem_univ v⟩
  have hA_MA : PolyMA (pderiv 7 P) := fun v ↦ (degreeOf_pderiv_le_self 7 v P).trans (hMA v)
  have hB_MA : PolyMA (evalVarZero 7 P) := polyMA_evalVarZero hMA 7
  have hAs_not7 : (7 : Fin 8) ∉ As.vars := fun h ↦
    (Finset.mem_erase.mp (vars_facePull_subset _ _ _ h)).1 rfl
  have hBs_not7 : (7 : Fin 8) ∉ Bs.vars := fun h ↦
    (Finset.mem_erase.mp (vars_facePull_subset _ _ _ h)).1 rfl
  have hpull : cubePull P (fun _ ↦ g) = (C t * As + Bs) * X 7 + As := by
    have hX7 : PolyMA (X 7 : MvPolynomial (Fin 8) K) := fun v ↦ by
      rw [degreeOf_X]; split_ifs <;> omega
    have h1 : cubePull P (fun _ ↦ g) =
        cubePull (pderiv 7 P * X 7) (fun _ ↦ g) + cubePull (evalVarZero 7 P) (fun _ ↦ g) := by
      conv_lhs => rw [hP]
      unfold cubePull
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [coeff_add_apply, map_add]; ring
    have h2 : cubePull (pderiv 7 P * X 7) (fun _ ↦ g) = As * (C t * X 7 + 1) := by
      rw [cubePull_mul_of_disjoint hA_MA hX7 hA_sub (by rw [vars_X]) (by simp)]
      have hfpX : facePull ({7} : Finset (Fin 8)) (fun _ ↦ g) (X 7) = C t * X 7 + 1 := by
        have hpws : ({7} : Finset (Fin 8)).powerset = {∅, {7}} := by
          ext u; simp [Finset.subset_singleton_iff]
        simp only [facePull, hpws, sum_pair (Finset.empty_ne_singleton (7 : Fin 8)),
          sdiff_empty, sdiff_self, bot_eq_empty, prod_empty, prod_singleton, mul_one]
        have he1 : Multiaffine.squarefreeExponent ({7} : Finset (Fin 8)) = Finsupp.single 7 1 := by
          ext v; simp [Multiaffine.squarefreeExponent, Finsupp.indicator_apply, Finsupp.single_apply, eq_comm]
        have he0 : Multiaffine.squarefreeExponent (∅ : Finset (Fin 8)) = 0 := by
          ext v; simp [Multiaffine.squarefreeExponent]
        have hc1 : (X 7 : MvPolynomial (Fin 8) K).coeff (Finsupp.single 7 1) = 1 := by simp [coeff_X]
        have hc0 : (X 7 : MvPolynomial (Fin 8) K).coeff 0 = 0 := by
          simp [coeff_X]
        rw [he1, he0, hc1, hc0]; simp [g]
      have hunion : (Finset.univ.erase (7 : Fin 8) ∪ {7})ᶜ = ∅ := by ext x; simp
      rw [hfpX, hunion, prod_empty, mul_one]
    have h3 : cubePull (evalVarZero 7 P) (fun _ ↦ g) = Bs * X 7 := by
      have hcb := cubePull_eq_facePull_mul (Finset.univ.erase 7) (fun _ ↦ g) (evalVarZero 7 P)
        (fun T hT ↦ by
          by_contra h0
          have hmem : Multiaffine.squarefreeExponent T ∈ (evalVarZero 7 P).support :=
            MvPolynomial.mem_support_iff.mpr h0
          have hsub' : T ⊆ (evalVarZero 7 P).vars := fun j hj ↦ by
            rw [mem_vars_iff_degreeOf_ne_zero]
            have hle := MvPolynomial.le_degreeOf_of_mem_support j hmem
            have : Multiaffine.squarefreeExponent T j = 1 := by simp [Multiaffine.squarefreeExponent, hj]
            omega
          exact hT (hsub'.trans hB_sub))
      rw [hcb]
      have hcompl : (Finset.univ.erase (7 : Fin 8))ᶜ = {7} := by ext x; simp
      rw [hcompl, prod_singleton]; simp [g, Bs]
    rw [h1, h2, h3]; ring
  refine ⟨hpull, ?_, ?_⟩
  · rw [hpull, map_add, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_eq_same, mul_one]
    have hpdA : pderiv 7 As = 0 := pderiv_eq_zero_of_notMem_vars hAs_not7
    have hpdB : pderiv 7 Bs = 0 := pderiv_eq_zero_of_notMem_vars hBs_not7
    simp [hpdA, hpdB]
  · rw [hpull]
    ext m
    rw [coeff_evalVarZero, coeff_add_apply]
    split_ifs with h0
    · have hm : ((C t * As + Bs) * X 7).coeff m = 0 := by rw [coeff_mul_X']; simp [h0]
      rw [hm, zero_add]
    · have hm : As.coeff m = 0 := by
        by_contra hne
        have hdeg := MvPolynomial.le_degreeOf_of_mem_support 7 (MvPolynomial.mem_support_iff.mpr hne)
        have hdeg0 : As.degreeOf 7 = 0 := not_not.mp (mem_vars_iff_degreeOf_ne_zero.not.mp hAs_not7)
        omega
      exact hm.symm

private lemma facePull_C_mul_add (S : Finset (Fin 8)) (g : Fin 8 → K × K × K × K)
    (t : K) (A B : MvPolynomial (Fin 8) K) :
    facePull S g (C t * A + B) = C t * facePull S g A + facePull S g B := by
  unfold facePull
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [coeff_add_apply, coeff_C_mul, map_add, map_mul]; ring

/-- If `X i ∣ pderiv 7 (cubePull P (fun _ ↦ (t, 1, 1, 0)))` for some `i ≠ 7`, then
`C t * pderiv i (pderiv 7 P) + pderiv i (evalVarZero 7 P) = 0`. -/
private theorem coeff_X_zero_of_dvd_pderiv7_t110 {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (t : K) {i : Fin 8} (hi : i ≠ 7)
    (hdvd : X i ∣ pderiv 7 (cubePull P (fun _ ↦ (t, 1, 1, 0)))) :
    C t * pderiv i (pderiv 7 P) + pderiv i (evalVarZero 7 P) = 0 := by
  classical
  let g : K × K × K × K := (t, 1, 1, 0)
  have hsp := cubePull_t110_split hMA t
  rw [hsp.2.1] at hdvd
  have hfp_ev0 : ∀ Q : MvPolynomial (Fin 8) K,
      evalVarZero i (facePull (Finset.univ.erase 7) (fun _ ↦ g) Q) =
        facePull ((Finset.univ.erase 7).erase i) (fun _ ↦ g) (pderiv i Q) := by
    intro Q
    let ev0 : MvPolynomial (Fin 8) K →+* MvPolynomial (Fin 8) K :=
      (aeval (fun k : Fin 8 ↦ if k = i then (0 : MvPolynomial (Fin 8) K) else X k)).toRingHom
    have hev0_C : ∀ c : K, ev0 (C c) = C c := fun c ↦ by simp [ev0, MvPolynomial.algebraMap_eq]
    have hev0_X : ∀ k : Fin 8, ev0 (X k) = if k = i then 0 else X k := fun k ↦ by simp [ev0]
    have hev_eq : ∀ R : MvPolynomial (Fin 8) K, evalVarZero i R = ev0 R := fun R ↦ by
      ext m
      rw [coeff_evalVarZero]
      have h1 : ∀ (R : MvPolynomial (Fin 8) K) (m : Fin 8 →₀ ℕ),
          (ev0 R).coeff m = if m i = 0 then R.coeff m else 0 := by
        intro R
        induction R using MvPolynomial.induction_on with
        | C a =>
          intro m
          rw [hev0_C, coeff_C]
          by_cases hm0 : m = 0
          · subst hm0; simp
          · simp [Ne.symm hm0]
        | add p q hp hq =>
          intro m
          rw [map_add, coeff_add_apply, coeff_add_apply, hp, hq]
          split_ifs <;> ring
        | mul_X p k ih =>
          intro m
          rw [map_mul, hev0_X]
          by_cases hki : k = i
          · subst hki
            rw [if_pos rfl, mul_zero, MvPolynomial.coeff_zero, coeff_mul_X']
            split_ifs with h1 h2 <;> simp_all
          · rw [if_neg hki, coeff_mul_X', coeff_mul_X']
            by_cases hmk : k ∈ m.support
            · rw [if_pos hmk, if_pos hmk]
              have hmi : (m - Finsupp.single k 1 : Fin 8 →₀ ℕ) i = m i := by
                simp [Finsupp.tsub_apply, Ne.symm hki]
              rw [ih (m - Finsupp.single k 1), hmi]
            · simp [hmk]
      exact (h1 R m).symm
    rw [hev_eq]
    simp only [facePull, map_sum, map_mul, map_prod, map_add, hev0_C, hev0_X, map_one, map_zero,
      g, one_mul, add_zero]
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun T : Finset (Fin 8) ↦ i ∈ T)]
    have hnot : ∑ T ∈ (Finset.univ.erase 7).powerset.filter (fun T ↦ i ∉ T),
        C (Q.coeff (Multiaffine.squarefreeExponent T)) *
          (∏ j ∈ T, (C t * (if j = i then (0 : MvPolynomial (Fin 8) K) else X j) + 1)) *
          (∏ j ∈ Finset.univ.erase 7 \ T, (if j = i then 0 else X j)) = 0 := by
      refine Finset.sum_eq_zero fun T hT ↦ ?_
      have hi_mem : i ∈ Finset.univ.erase 7 \ T :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hi, mem_univ i⟩, (Finset.mem_filter.mp hT).2⟩
      have hprod0 : (∏ j ∈ Finset.univ.erase 7 \ T, (if j = i then (0 : MvPolynomial (Fin 8) K) else X j)) = 0 :=
        Finset.prod_eq_zero hi_mem (by simp)
      rw [hprod0, mul_zero]
    rw [hnot, add_zero]
    refine Finset.sum_bij (fun T _ ↦ T.erase i) ?_ ?_ ?_ ?_
    · intro T hT
      exact Finset.mem_powerset.mpr (Finset.erase_subset_erase i (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1))
    · intro T1 hT1 T2 hT2 heq
      rw [← Finset.insert_erase (Finset.mem_filter.mp hT1).2,
        ← Finset.insert_erase (Finset.mem_filter.mp hT2).2, heq]
    · intro S hS
      have hSU := Finset.mem_powerset.mp hS
      refine ⟨insert i S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.insert_subset (Finset.mem_erase.mpr ⟨hi, mem_univ i⟩)
          (hSU.trans (Finset.erase_subset i _))), Finset.mem_insert_self i S⟩, ?_⟩
      exact Finset.erase_insert (fun h ↦ (Finset.notMem_erase i _) (hSU h))
    · intro T hT
      have hiT : i ∈ T := (Finset.mem_filter.mp hT).2
      have hcoeff : Q.coeff (Multiaffine.squarefreeExponent T) =
          (pderiv i Q).coeff (Multiaffine.squarefreeExponent (T.erase i)) := by
        rw [coeff_pderiv]
        have heq_exp : Multiaffine.squarefreeExponent (T.erase i) + Finsupp.single i 1 =
            Multiaffine.squarefreeExponent T := by
          ext v; simp [Multiaffine.squarefreeExponent, Finsupp.indicator_apply, Finsupp.single_apply]
          by_cases hvi : v = i
          · subst hvi; simp [hiT]
          · simp [hvi, Ne.symm hvi]
        rw [heq_exp]; simp [Multiaffine.squarefreeExponent, hiT]
      have hprod1 : ∏ j ∈ T, (C t * (if j = i then (0 : MvPolynomial (Fin 8) K) else X j) + 1) =
          ∏ j ∈ T.erase i, (C t * X j + 1) := by
        rw [← Finset.mul_prod_erase T _ hiT]; simp only [↓reduceIte, mul_zero, zero_add, one_mul]
        exact Finset.prod_congr rfl fun j hj ↦ by rw [if_neg (Finset.mem_erase.mp hj).1]
      have hsdiff : Finset.univ.erase 7 \ T = (Finset.univ.erase 7).erase i \ T.erase i := by
        ext v; simp only [Finset.mem_sdiff, Finset.mem_erase, mem_univ, and_true]
        by_cases hvi : v = i
        · subst hvi; simp [hiT]
        · simp [hvi]
      have hprod2 : ∏ j ∈ Finset.univ.erase 7 \ T, (if j = i then (0 : MvPolynomial (Fin 8) K) else X j) =
          ∏ j ∈ (Finset.univ.erase 7).erase i \ T.erase i, X j := by
        rw [hsdiff]
        exact Finset.prod_congr rfl fun j hj ↦ by
          rw [if_neg (Finset.mem_erase.mp (Finset.mem_sdiff.mp hj).1).1]
      rw [hcoeff, hprod1, hprod2]
  have hev0_zero : evalVarZero i (C t * facePull (Finset.univ.erase 7) (fun _ ↦ g) (pderiv 7 P) +
      facePull (Finset.univ.erase 7) (fun _ ↦ g) (evalVarZero 7 P)) = 0 := by
    obtain ⟨q, hq⟩ := hdvd
    rw [hq]; ext m; rw [coeff_evalVarZero, coeff_X_mul']
    split_ifs <;> simp_all
  have hev0_lin : ∀ a b : MvPolynomial (Fin 8) K, evalVarZero i (C t * a + b) = C t * evalVarZero i a + evalVarZero i b := by
    intro a b; ext m
    simp only [coeff_evalVarZero, coeff_add_apply, coeff_C_mul]
    split_ifs <;> ring
  rw [hev0_lin, hfp_ev0, hfp_ev0] at hev0_zero
  let Q0 := C t * pderiv i (pderiv 7 P) + pderiv i (evalVarZero 7 P)
  have hA_MA : PolyMA (pderiv 7 P) := fun v ↦ (degreeOf_pderiv_le_self 7 v P).trans (hMA v)
  have hB_MA : PolyMA (evalVarZero 7 P) := polyMA_evalVarZero hMA 7
  have hQ0_MA : PolyMA Q0 := fun v ↦ (degreeOf_add_le v _ _).trans (max_le
    ((degreeOf_C_mul_le _ _ _).trans ((degreeOf_pderiv_le_self i v _).trans (hA_MA v)))
    ((degreeOf_pderiv_le_self i v _).trans (hB_MA v)))
  have hQ0_sub : Q0.vars ⊆ (Finset.univ.erase 7).erase i := fun v hv ↦ by
    have h7 : v ≠ 7 := fun h ↦ by
      subst h
      rcases Finset.mem_union.mp (vars_add_subset _ _ hv) with h1 | h2
      · rcases Finset.mem_union.mp (vars_mul _ _ h1) with hc | ha
        · simp at hc
        · exact notMem_vars_pderiv_of_deg_le_one (hMA 7) (vars_pderiv_subset i _ ha)
      · exact notMem_vars_evalVarZero 7 P (vars_pderiv_subset i _ h2)
    have hi' : v ≠ i := fun h ↦ by
      subst h
      rcases Finset.mem_union.mp (vars_add_subset _ _ hv) with h1 | h2
      · rcases Finset.mem_union.mp (vars_mul _ _ h1) with hc | ha
        · simp at hc
        · exact notMem_vars_pderiv_of_deg_le_one (hA_MA v) ha
      · exact notMem_vars_pderiv_of_deg_le_one (hB_MA v) h2
    exact Finset.mem_erase.mpr ⟨hi', Finset.mem_erase.mpr ⟨h7, mem_univ v⟩⟩
  have hfp_Q0 : facePull ((Finset.univ.erase 7).erase i) (fun _ ↦ g) Q0 = 0 := by
    rw [facePull_C_mul_add, hev0_zero]
  have hcp0 : cubePull Q0 (fun _ ↦ g) = 0 := by
    have hcb := cubePull_eq_facePull_mul ((Finset.univ.erase 7).erase i) (fun _ ↦ g) Q0 (fun T hT ↦ by
      by_contra hne
      have hsub : T ⊆ Q0.vars := fun j hj ↦ by
        rw [mem_vars_iff_degreeOf_ne_zero]
        have hle := MvPolynomial.le_degreeOf_of_mem_support j (MvPolynomial.mem_support_iff.mpr hne)
        have : Multiaffine.squarefreeExponent T j = 1 := by simp [Multiaffine.squarefreeExponent, hj]
        omega
      exact hT (hsub.trans hQ0_sub))
    rw [hcb, hfp_Q0, zero_mul]
  have hinv := cubePull_cubePull hQ0_MA (fun _ ↦ g) (fun _ ↦ gadj g)
  rw [hcp0] at hinv
  have hzero_pull : cubePull (0 : MvPolynomial (Fin 8) K) (fun _ ↦ gadj g) = 0 := by simp [cubePull]
  rw [hzero_pull] at hinv
  have hgmul : (fun _ : Fin 8 ↦ gmul g (gadj g)) = (fun _ : Fin 8 ↦ (gdet g, 0, 0, gdet g)) :=
    funext fun _ ↦ gmul_gadj g
  rw [hgmul, cubePull_scalar_all hQ0_MA] at hinv
  have hdet8 : (C (∏ _k : Fin 8, gdet g) : MvPolynomial (Fin 8) K) ≠ 0 := by
    rw [map_ne_zero]; simp [g, gdet]
  exact (mul_eq_zero.mp hinv.symm).resolve_left hdet8

set_option maxHeartbeats 600000 in
/-- **Pushforward lemma for `g_t = (t, 1, 1, 0)`**: if an irreducible `h'` is NOT divisible by any
`X k` (`k ∈ Fin 8`) and divides both `pderiv 7 P'` and `splitDet P' j` (`P' = cubePull P (fun _ ↦ g_t)`),
then there exists an irreducible factor `q` of `splitDet P j` dividing `C t * pderiv 7 P + evalVarZero 7 P`. -/
private theorem exists_irred_factor_of_common_dvd_t110 {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (t : K) {j : Fin 8} (hj : j ≠ 7)
    {h' : MvPolynomial (Fin 8) K} (hh'_irr : Irreducible h')
    (hh'_notX : ∀ k : Fin 8, ¬ (X k ∣ h'))
    (hdvdA : h' ∣ pderiv 7 (cubePull P (fun _ ↦ (t, 1, 1, 0))))
    (hdvdD : h' ∣ splitDet (cubePull P (fun _ ↦ (t, 1, 1, 0))) j) :
    ∃ q : MvPolynomial (Fin 8) K, Irreducible q ∧ q ∣ splitDet P j ∧
      q ∣ (C t * pderiv 7 P + evalVarZero 7 P) := by
  classical
  let L : Fin 8 → MvPolynomial (Fin 8) K := fun k ↦ X k - C t
  have hL_ne : ∀ k : Fin 8, L k ≠ 0 := fun k h0 ↦ by
    have := congrArg (MvPolynomial.eval (fun _ ↦ t + 1)) h0; simp [L] at this
  have hL_irr : ∀ k : Fin 8, Irreducible (L k) := fun k ↦ by
    have hLk_v : ∀ v : Fin 8, (L k).degreeOf v = if v = k then 1 else 0 := fun v ↦ by
      by_cases hvk : v = k
      · subst hvk
        have hle' : (L v).degreeOf v ≤ 1 := (degreeOf_sub_le v _ _).trans (max_le (by rw [degreeOf_X]; simp) (by simp))
        have hge' : 1 ≤ (L v).degreeOf v := by
          have hm : Finsupp.single v 1 ∈ (L v).support := by
            rw [MvPolynomial.mem_support_iff]; simp [L, coeff_X, coeff_C, (Finsupp.single_ne_zero.mpr one_ne_zero).symm]
          simpa using MvPolynomial.le_degreeOf_of_mem_support v hm
        rw [if_pos rfl]; omega
      · rw [if_neg hvk]
        have hle' : (L k).degreeOf v ≤ 0 := (degreeOf_sub_le v _ _).trans
          (max_le (by rw [degreeOf_X, if_neg hvk]) (by simp))
        omega
    refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
    · have hv := vars_eq_empty_of_isUnit hu
      have hmem : k ∈ (L k).vars := by
        rw [mem_vars_iff_degreeOf_ne_zero, hLk_v k, if_pos rfl]; exact one_ne_zero
      rw [hv] at hmem; simp at hmem
    · have ha0 : a ≠ 0 := fun h0 ↦ hL_ne k (by rw [hab, h0, zero_mul])
      have hb0 : b ≠ 0 := fun h0 ↦ hL_ne k (by rw [hab, h0, mul_zero])
      have hsum : ∀ v : Fin 8, a.degreeOf v + b.degreeOf v = (L k).degreeOf v := fun v ↦
        (degreeOf_mul_eq_add (v := v) ha0 hb0).symm.trans (congrArg (degreeOf v) hab.symm)
      have hk1 := hsum k; rw [hLk_v k, if_pos rfl] at hk1
      by_cases hak : a.degreeOf k = 0
      · have ha_v : a.vars = ∅ := by
          ext v; simp only [mem_vars_iff_degreeOf_ne_zero, notMem_empty, iff_false, not_not]
          by_cases hvk : v = k
          · exact hvk ▸ hak
          · have := hsum v; rw [hLk_v v, if_neg hvk] at this; omega
        have hc : a = C (a.coeff 0) := eq_C_of_vars_empty ha_v
        have hc0 : a.coeff 0 ≠ 0 := fun h ↦ ha0 (by rw [hc, h, map_zero])
        exact Or.inl (hc ▸ RingHom.isUnit_map C (isUnit_iff_ne_zero.mpr hc0))
      · have hbk : b.degreeOf k = 0 := by omega
        have hb_v : b.vars = ∅ := by
          ext v; simp only [mem_vars_iff_degreeOf_ne_zero, notMem_empty, iff_false, not_not]
          by_cases hvk : v = k
          · exact hvk ▸ hbk
          · have := hsum v; rw [hLk_v v, if_neg hvk] at this; omega
        have hc : b = C (b.coeff 0) := eq_C_of_vars_empty hb_v
        have hc0 : b.coeff 0 ≠ 0 := fun h ↦ hb0 (by rw [hc, h, map_zero])
        exact Or.inr (hc ▸ RingHom.isUnit_map C (isUnit_iff_ne_zero.mpr hc0))
  let pushPoly (d : Fin 8 → ℕ) (R : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
    ∑ m ∈ R.support, C (R.coeff m) * ∏ k : Fin 8, L k ^ (d k - m k)
  let xinv : Fin 8 → RatF (Fin 8) K := fun k ↦ 1 / toRat (L k)
  have hpush_rat : ∀ (d : Fin 8 → ℕ) (R : MvPolynomial (Fin 8) K), (∀ k, R.degreeOf k ≤ d k) →
      toRat (pushPoly d R) = (∏ k : Fin 8, toRat (L k) ^ d k) * aeval xinv R := by
    intro d R hd
    simp only [pushPoly]
    conv_rhs => rw [R.as_sum]
    simp only [map_sum, map_mul, map_prod, map_pow, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hle : ∀ k, m k ≤ d k := fun k ↦ (MvPolynomial.le_degreeOf_of_mem_support k hm).trans (hd k)
    have hprod : (∏ k : Fin 8, toRat (L k) ^ d k) * (∏ k : Fin 8, xinv k ^ m k) =
        ∏ k : Fin 8, toRat (L k) ^ (d k - m k) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      dsimp only [xinv]
      have hLk : toRat (L k) ≠ 0 := toRat_ne_zero_iff.mpr (hL_ne k)
      rw [one_div, inv_pow, ← pow_sub₀ _ hLk (hle k)]
    calc toRat (C (R.coeff m) : MvPolynomial (Fin 8) K) * ∏ k : Fin 8, toRat (L k) ^ (d k - m k)
        = algebraMap K (RatF (Fin 8) K) (R.coeff m) * ((∏ k : Fin 8, toRat (L k) ^ d k) * ∏ k : Fin 8, xinv k ^ m k) := by
          rw [hprod]; rfl
      _ = _ := by ring
  have hpush_mul : ∀ (f1 f2 : MvPolynomial (Fin 8) K) (d1 d2 : Fin 8 → ℕ),
      (∀ k, f1.degreeOf k ≤ d1 k) → (∀ k, f2.degreeOf k ≤ d2 k) →
      pushPoly (fun k ↦ d1 k + d2 k) (f1 * f2) = pushPoly d1 f1 * pushPoly d2 f2 := by
    intro f1 f2 d1 d2 hd1 hd2
    refine toRat_injective ?_
    rw [toRat_mul, hpush_rat _ f1 hd1, hpush_rat _ f2 hd2,
      hpush_rat _ (f1 * f2) (fun k ↦ (degreeOf_mul_le k f1 f2).trans (Nat.add_le_add (hd1 k) (hd2 k))), map_mul]
    have hp : (∏ k : Fin 8, toRat (L k) ^ (d1 k + d2 k)) =
        (∏ k : Fin 8, toRat (L k) ^ d1 k) * (∏ k : Fin 8, toRat (L k) ^ d2 k) := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun k _ ↦ pow_add _ _ _
    rw [hp]; ring
  have hpush_mono : ∀ (f : MvPolynomial (Fin 8) K) (d1 d2 : Fin 8 → ℕ),
      (∀ k, f.degreeOf k ≤ d1 k) → (∀ k, d1 k ≤ d2 k) →
      pushPoly d2 f = (∏ k : Fin 8, L k ^ (d2 k - d1 k)) * pushPoly d1 f := by
    intro f d1 d2 hd1 h12
    refine toRat_injective ?_
    rw [toRat_mul, hpush_rat d1 f hd1, hpush_rat d2 f (fun k ↦ (hd1 k).trans (h12 k))]
    have hmp : toRat (∏ k : Fin 8, L k ^ (d2 k - d1 k)) = ∏ k : Fin 8, toRat (L k) ^ (d2 k - d1 k) := by
      simp only [toRat, map_prod, map_pow]
    rw [hmp]
    have hp : (∏ k : Fin 8, toRat (L k) ^ d2 k) =
        (∏ k : Fin 8, toRat (L k) ^ (d2 k - d1 k)) * (∏ k : Fin 8, toRat (L k) ^ d1 k) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ ↦ by rw [← pow_add, Nat.sub_add_cancel (h12 k)]
    rw [hp, mul_assoc]
  -- Exact `aeval xinv` of `facePull (univ.erase 7) (t,1,1,0) Q`:
  have hfp_xinv : ∀ Q : MvPolynomial (Fin 8) K, PolyMA Q → Q.vars ⊆ Finset.univ.erase 7 →
      aeval xinv (facePull (Finset.univ.erase 7) (fun _ ↦ (t, 1, 1, 0)) Q) =
        (∏ k ∈ Finset.univ.erase 7, xinv k) * toRat Q := by
    intro Q hQMA hQv
    conv_rhs => rw [← cubePull_id hQMA]
    unfold facePull cubePull
    simp only [map_sum, map_mul, map_prod, map_add, aeval_C, aeval_X, map_one, map_zero,
      one_mul, add_zero, zero_mul, zero_add, prod_const_one, mul_one, Finset.mul_sum]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ ((Finset.univ.erase 7).powerset))]
    · refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hTU : T ⊆ Finset.univ.erase 7 := Finset.mem_powerset.mp hT
      have hsplit : (∏ k ∈ Finset.univ.erase 7, xinv k) = (∏ k ∈ T, xinv k) * (∏ k ∈ Finset.univ.erase 7 \ T, xinv k) := by
        rw [mul_comm]; exact (Finset.prod_sdiff hTU).symm
      rw [hsplit]
      have hT_eq : (∏ k ∈ T, (algebraMap K (RatF (Fin 8) K) t * xinv k + 1)) =
          (∏ k ∈ T, xinv k) * (∏ k ∈ T, toRat (X k)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        dsimp only [xinv, L]
        have hLk : toRat (X k - C t : MvPolynomial (Fin 8) K) ≠ 0 := toRat_ne_zero_iff.mpr (hL_ne k)
        have hLk' : toRat (X k) - algebraMap K (RatF (Fin 8) K) t ≠ 0 := by
          change toRat (X k) - toRat (C t) ≠ 0; rwa [← toRat_sub]
        rw [toRat_sub]
        change algebraMap K _ t * (1 / (toRat (X k) - algebraMap K _ t)) + 1 =
          1 / (toRat (X k) - algebraMap K _ t) * toRat (X k)
        field_simp [hLk']; ring
      rw [hT_eq]
      have hc_eq : algebraMap (MvPolynomial (Fin 8) K) (RatF (Fin 8) K) (C (Q.coeff (Multiaffine.squarefreeExponent T))) =
          algebraMap K (RatF (Fin 8) K) (Q.coeff (Multiaffine.squarefreeExponent T)) := rfl
      rw [hc_eq]; change _ = _; ring
    · intro T _ hT
      have hcoeff0 : Q.coeff (Multiaffine.squarefreeExponent T) = 0 := by
        by_contra hne
        have hsub : T ⊆ Q.vars := fun v hv ↦ by
          rw [mem_vars_iff_degreeOf_ne_zero]
          have hle := MvPolynomial.le_degreeOf_of_mem_support v (MvPolynomial.mem_support_iff.mpr hne)
          have : Multiaffine.squarefreeExponent T v = 1 := by simp [Multiaffine.squarefreeExponent, hv]
          omega
        exact hT (Finset.mem_powerset.mpr (hsub.trans hQv))
      rw [hcoeff0, map_zero, map_zero, zero_mul, mul_zero]
  -- Let `h := pushPoly (fun k ↦ h'.degreeOf k) h'`!
  let h := pushPoly (fun k ↦ h'.degreeOf k) h'
  -- Step A: `L k ∤ h` for every `k : Fin 8`.
  have hh_notL : ∀ k : Fin 8, ¬ (L k ∣ h) := by
    intro k hdvd
    let evk : MvPolynomial (Fin 8) K →+* MvPolynomial (Fin 8) K :=
      (aeval (fun v : Fin 8 ↦ if v = k then C t else X v)).toRingHom
    have hevk_L : ∀ v : Fin 8, evk (L v) = if v = k then 0 else L v := fun v ↦ by
      simp only [evk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, L, map_sub, aeval_X, aeval_C]
      split_ifs with hvk
      · simp
      · rfl
    have hevk_C : ∀ c : K, evk (C c) = C c := fun c ↦ by simp [evk, MvPolynomial.algebraMap_eq]
    have hevk_h : evk h = 0 := by
      obtain ⟨q, hq⟩ := hdvd
      rw [hq, map_mul, hevk_L k, if_pos rfl, zero_mul]
    let dk := h'.degreeOf k
    let lead_h' : MvPolynomial (Fin 8) K :=
      ∑ m ∈ h'.support.filter (fun m ↦ m k = dk), monomial (m - Finsupp.single k dk) (h'.coeff m)
    have hlead_ne : lead_h' ≠ 0 := by
      obtain ⟨m0, hm0_sup, hm0_k⟩ : ∃ m ∈ h'.support, m k = dk := by
        have hne_sup : h'.support.Nonempty := MvPolynomial.support_nonempty.mpr hh'_irr.ne_zero
        have hmem := MvPolynomial.degreeOf_eq_sup k h'
        obtain ⟨m0, hm0, hval⟩ := Finset.exists_mem_eq_sup h'.support hne_sup (fun m : Fin 8 →₀ ℕ ↦ m k)
        exact ⟨m0, hm0, by rw [← hval, ← hmem]⟩
      intro h0
      have hc := congrArg (fun R : MvPolynomial (Fin 8) K ↦ R.coeff (m0 - Finsupp.single k dk)) h0
      rw [MvPolynomial.coeff_zero, coeff_sum] at hc
      rw [Finset.sum_eq_single m0] at hc
      · rw [coeff_monomial, if_pos rfl] at hc
        exact (MvPolynomial.mem_support_iff.mp hm0_sup) hc
      · intro m hm hm0'
        rw [coeff_monomial, if_neg]
        intro heq; apply hm0'; ext v
        have hv := congrArg (fun f : Fin 8 →₀ ℕ ↦ f v) heq
        simp only [Finsupp.tsub_apply, Finsupp.single_apply] at hv
        by_cases hvk : v = k
        · subst hvk; rw [(Finset.mem_filter.mp hm).2, hm0_k]
        · simp only [Ne.symm hvk, ↓reduceIte, Nat.sub_zero] at hv; exact hv
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hm0_sup, hm0_k⟩) hnot
    have hevk_eq : toRat (evk h) = (∏ v ∈ Finset.univ.erase k, toRat (L v) ^ h'.degreeOf v) * aeval xinv lead_h' := by
      have h1 : evk h = ∑ m ∈ h'.support.filter (fun m ↦ m k = dk),
          C (h'.coeff m) * ∏ v ∈ Finset.univ.erase k, L v ^ (h'.degreeOf v - m v) := by
        dsimp only [h, pushPoly]
        simp only [map_sum, map_mul, map_prod, map_pow, hevk_C]
        rw [← Finset.sum_filter_add_sum_filter_not _ (fun m ↦ m k = dk)]
        have hzero : ∑ m ∈ h'.support.filter (fun m ↦ m k ≠ dk),
            C (h'.coeff m) * ∏ v : Fin 8, (evk (L v)) ^ (h'.degreeOf v - m v) = 0 := by
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          have hsup := (Finset.mem_filter.mp hm).1
          have hne := (Finset.mem_filter.mp hm).2
          have hle := MvPolynomial.le_degreeOf_of_mem_support k hsup
          have hpos : h'.degreeOf k - m k ≠ 0 := by dsimp only [dk] at hne; omega
          have hp0 : (∏ v : Fin 8, (evk (L v)) ^ (h'.degreeOf v - m v)) = 0 :=
            Finset.prod_eq_zero (mem_univ k) (by rw [hevk_L k, if_pos rfl, zero_pow hpos])
          rw [hp0, mul_zero]
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmk := (Finset.mem_filter.mp hm).2
        congr 1
        rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ k),
          show h'.degreeOf k - m k = 0 by dsimp only [dk] at hmk; omega, pow_zero, one_mul]
        exact Finset.prod_congr rfl fun v hv ↦ by rw [hevk_L v, if_neg (Finset.mem_erase.mp hv).1]
      rw [h1]
      dsimp only [lead_h']
      simp only [map_sum, map_mul, map_prod, map_pow, aeval_monomial,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hsup := (Finset.mem_filter.mp hm).1
      have hmk := (Finset.mem_filter.mp hm).2
      have hpow_k : (m - Finsupp.single k dk) k = 0 := by simp [Finsupp.tsub_apply, hmk]
      rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ k), hpow_k, pow_zero, one_mul]
      have hprod : (∏ v ∈ Finset.univ.erase k, toRat (L v) ^ h'.degreeOf v) *
          (∏ v ∈ Finset.univ.erase k, xinv v ^ (m - Finsupp.single k dk) v) =
          ∏ v ∈ Finset.univ.erase k, toRat (L v) ^ (h'.degreeOf v - m v) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun v hv ↦ ?_
        have hvk : v ≠ k := (Finset.mem_erase.mp hv).1
        have hmv : (m - Finsupp.single k dk) v = m v := by simp [Finsupp.tsub_apply, Ne.symm hvk]
        rw [hmv]; dsimp only [xinv]
        have hLv : toRat (L v) ≠ 0 := toRat_ne_zero_iff.mpr (hL_ne v)
        rw [one_div, inv_pow, ← pow_sub₀ _ hLv (MvPolynomial.le_degreeOf_of_mem_support v hsup)]
      calc toRat (C (h'.coeff m) : MvPolynomial (Fin 8) K) * ∏ v ∈ Finset.univ.erase k, toRat (L v) ^ (h'.degreeOf v - m v)
          = algebraMap K (RatF (Fin 8) K) (h'.coeff m) *
              ((∏ v ∈ Finset.univ.erase k, toRat (L v) ^ h'.degreeOf v) *
                ∏ v ∈ Finset.univ.erase k, xinv v ^ (m - Finsupp.single k dk) v) := by rw [hprod]; rfl
        _ = _ := by ring
    rw [hevk_h, toRat_zero] at hevk_eq
    have hprod_ne : (∏ v ∈ Finset.univ.erase k, toRat (L v) ^ h'.degreeOf v) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero _ (toRat_ne_zero_iff.mpr (hL_ne v))
    have hlead_aev0 : aeval xinv lead_h' = 0 := (mul_eq_zero.mp hevk_eq.symm).resolve_left hprod_ne
    have hshift0 : pushPoly (fun v ↦ lead_h'.degreeOf v) lead_h' = 0 := toRat_injective (by
      rw [hpush_rat _ lead_h' (fun _ ↦ le_rfl), hlead_aev0, mul_zero, toRat_zero])
    let sh : MvPolynomial (Fin 8) K →+* MvPolynomial (Fin 8) K := (aeval (fun v : Fin 8 ↦ X v + C t)).toRingHom
    have hsh_L : ∀ v : Fin 8, sh (L v) = X v := fun v ↦ by simp [sh, L]
    have hsh_C : ∀ c : K, sh (C c) = C c := fun c ↦ by simp [sh, MvPolynomial.algebraMap_eq]
    have hsh0 : ∑ m ∈ lead_h'.support, C (lead_h'.coeff m) * ∏ v : Fin 8, (X v : MvPolynomial (Fin 8) K) ^ (lead_h'.degreeOf v - m v) = 0 := by
      have h1 := congrArg sh hshift0
      simp only [pushPoly, map_sum, map_mul, map_prod, map_pow, map_zero, hsh_C, hsh_L] at h1
      exact h1
    obtain ⟨m0, hm0⟩ := MvPolynomial.support_nonempty.mpr hlead_ne
    let e0 : Fin 8 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun v ↦ lead_h'.degreeOf v - m0 v)
    have hcoeff0 := congrArg (fun R : MvPolynomial (Fin 8) K ↦ R.coeff e0) hsh0
    rw [MvPolynomial.coeff_zero, coeff_sum] at hcoeff0
    rw [Finset.sum_eq_single m0] at hcoeff0
    · have hmon : (∏ v : Fin 8, (X v : MvPolynomial (Fin 8) K) ^ (lead_h'.degreeOf v - m0 v)) = monomial e0 1 := by
        rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
        exact Finset.prod_congr rfl fun v _ ↦ by simp [e0]
      rw [hmon, C_mul_monomial, mul_one, coeff_monomial, if_pos rfl] at hcoeff0
      exact (MvPolynomial.mem_support_iff.mp hm0) hcoeff0
    · intro m hm hm0'
      let em : Fin 8 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun v ↦ lead_h'.degreeOf v - m v)
      have hmon : (∏ v : Fin 8, (X v : MvPolynomial (Fin 8) K) ^ (lead_h'.degreeOf v - m v)) = monomial em 1 := by
        rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
        exact Finset.prod_congr rfl fun v _ ↦ by simp [em]
      rw [hmon, C_mul_monomial, mul_one, coeff_monomial, if_neg]
      intro heq; apply hm0'; ext v
      have hv : lead_h'.degreeOf v - m v = lead_h'.degreeOf v - m0 v := congrArg (fun f : Fin 8 →₀ ℕ ↦ f v) heq
      have hle1 := MvPolynomial.le_degreeOf_of_mem_support v hm
      have hle2 := MvPolynomial.le_degreeOf_of_mem_support v hm0
      omega
    · intro hnot; exact absurd hm0 hnot
  -- Step B: `h` is NOT a unit!
  have hh_notUnit : ¬ IsUnit h := by
    intro hu
    have hc : h = C (h.coeff 0) := eq_C_of_vars_empty (vars_eq_empty_of_isUnit hu)
    let sh : MvPolynomial (Fin 8) K →+* MvPolynomial (Fin 8) K := (aeval (fun v : Fin 8 ↦ X v + C t)).toRingHom
    have hsh_L : ∀ v : Fin 8, sh (L v) = X v := fun v ↦ by simp [sh, L]
    have hsh_C : ∀ c : K, sh (C c) = C c := fun c ↦ by simp [sh, MvPolynomial.algebraMap_eq]
    have hshc : ∑ m ∈ h'.support, C (h'.coeff m) * ∏ v : Fin 8, (X v : MvPolynomial (Fin 8) K) ^ (h'.degreeOf v - m v) = C (h.coeff 0) := by
      have h1 := congrArg sh hc
      simp only [h, pushPoly, map_sum, map_mul, map_prod, map_pow, hsh_C, hsh_L] at h1
      exact h1
    have hall_eq : ∀ m ∈ h'.support, ∀ v : Fin 8, m v = h'.degreeOf v := by
      intro m hm v
      by_contra hne
      have hle := MvPolynomial.le_degreeOf_of_mem_support v hm
      let em : Fin 8 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun w ↦ h'.degreeOf w - m w)
      have hem0 : em ≠ 0 := fun h0 ↦ hne (by
        have hvv : h'.degreeOf v - m v = 0 := congrArg (fun f : Fin 8 →₀ ℕ ↦ f v) h0
        omega)
      have hcoeff := congrArg (fun R : MvPolynomial (Fin 8) K ↦ R.coeff em) hshc
      rw [coeff_C, if_neg hem0.symm, coeff_sum] at hcoeff
      rw [Finset.sum_eq_single m] at hcoeff
      · have hmon : (∏ w : Fin 8, (X w : MvPolynomial (Fin 8) K) ^ (h'.degreeOf w - m w)) = monomial em 1 := by
          rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
          exact Finset.prod_congr rfl fun w _ ↦ by simp [em]
        rw [hmon, C_mul_monomial, mul_one, coeff_monomial, if_pos rfl] at hcoeff
        exact (MvPolynomial.mem_support_iff.mp hm) hcoeff
      · intro m' hm' hmm'
        let em' : Fin 8 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun w ↦ h'.degreeOf w - m' w)
        have hmon : (∏ w : Fin 8, (X w : MvPolynomial (Fin 8) K) ^ (h'.degreeOf w - m' w)) = monomial em' 1 := by
          rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
          exact Finset.prod_congr rfl fun w _ ↦ by simp [em']
        rw [hmon, C_mul_monomial, mul_one, coeff_monomial, if_neg]
        intro heq; apply hmm'; ext w
        have hw : h'.degreeOf w - m' w = h'.degreeOf w - m w := congrArg (fun f : Fin 8 →₀ ℕ ↦ f w) heq
        have hle1 := MvPolynomial.le_degreeOf_of_mem_support w hm'
        have hle2 := MvPolynomial.le_degreeOf_of_mem_support w hm
        omega
      · intro hnot; exact absurd hm hnot
    by_cases hpos : ∃ k : Fin 8, 0 < h'.degreeOf k
    · obtain ⟨k, hk⟩ := hpos
      apply hh'_notX k
      rw [h'.as_sum]
      refine Finset.dvd_sum fun m hm ↦ ?_
      have hmk : 1 ≤ m k := by rw [hall_eq m hm k]; omega
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        ← Finset.mul_prod_erase Finset.univ _ (mem_univ k),
        show m k = (m k - 1) + 1 by omega, pow_succ]
      exact ⟨C (h'.coeff m) * X k ^ (m k - 1) * ∏ w ∈ Finset.univ.erase k, X w ^ m w, by ring⟩
    · push Not at hpos
      have hv0 : h'.vars = ∅ := by
        ext k; simp only [mem_vars_iff_degreeOf_ne_zero, notMem_empty, iff_false, not_not]
        exact Nat.eq_zero_of_le_zero (hpos k)
      have hc0 : h' = C (h'.coeff 0) := eq_C_of_vars_empty hv0
      have hc0_ne : h'.coeff 0 ≠ 0 := fun h0 ↦ hh'_irr.ne_zero (by rw [hc0, h0, map_zero])
      exact hh'_irr.not_isUnit (hc0 ▸ RingHom.isUnit_map C (isUnit_iff_ne_zero.mpr hc0_ne))
  -- Step C: pick any irreducible factor `q` of `h`; `L k ∤ q`, so `q` divides BOTH `C t * A + B` and `splitDet P j`!
  have hh_ne : h ≠ 0 := fun h0 ↦ hh_notL 0 (by rw [h0]; exact dvd_zero _)
  obtain ⟨q, hq_irr, hq_dvd_h⟩ := WfDvdMonoid.exists_irreducible_factor hh_notUnit hh_ne
  have hq_notL : ∀ k : Fin 8, ¬ (L k ∣ q) := fun k hdvd ↦ hh_notL k (dvd_trans hdvd hq_dvd_h)
  have hq_cop_prod : ∀ (S : Finset (Fin 8)) (e : Fin 8 → ℕ) (R : MvPolynomial (Fin 8) K),
      q ∣ (∏ k ∈ S, L k ^ e k) * R → q ∣ R := by
    intro S e R hdvd
    induction S using Finset.induction_on with
    | empty => simpa using hdvd
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, mul_assoc] at hdvd
      have hcop : IsRelPrime q (L a ^ e a) := by
        have h1 : IsRelPrime q (L a) := fun d hdq hdL ↦ by
          rcases (hL_irr a).dvd_iff.mp hdL with hu | hass
          · exact hu
          · exact absurd (dvd_trans hass.dvd hdq) (hq_notL a)
        exact h1.pow_right
      exact ih (hcop.dvd_of_dvd_mul_left hdvd)
  have hA_MA : PolyMA (pderiv 7 P) := fun v ↦ (degreeOf_pderiv_le_self 7 v P).trans (hMA v)
  have hB_MA : PolyMA (evalVarZero 7 P) := polyMA_evalVarZero hMA 7
  have hA_sub : (pderiv 7 P).vars ⊆ Finset.univ.erase 7 := fun v hv ↦
    Finset.mem_erase.mpr ⟨fun h7 ↦ notMem_vars_pderiv_of_deg_le_one (hMA 7) (h7 ▸ hv), mem_univ v⟩
  have hB_sub : (evalVarZero 7 P).vars ⊆ Finset.univ.erase 7 := fun v hv ↦
    Finset.mem_erase.mpr ⟨fun h7 ↦ notMem_vars_evalVarZero 7 P (h7 ▸ hv), mem_univ v⟩
  -- Divisibility of `C t * pderiv 7 P + evalVarZero 7 P`:
  have hq_dvd_A : q ∣ (C t * pderiv 7 P + evalVarZero 7 P) := by
    obtain ⟨r, hr⟩ := hdvdA
    have hsp := cubePull_t110_split hMA t
    let d1 : Fin 8 → ℕ := fun k ↦ h'.degreeOf k + r.degreeOf k
    let dA : Fin 8 → ℕ := fun k ↦ max (d1 k) 1
    have hMA_tAB : PolyMA (C t * pderiv 7 P + evalVarZero 7 P) := fun v ↦
      (degreeOf_add_le v _ _).trans (max_le ((degreeOf_C_mul_le _ _ _).trans (hA_MA v)) (hB_MA v))
    have hv_tAB : (C t * pderiv 7 P + evalVarZero 7 P).vars ⊆ Finset.univ.erase 7 := fun v hv ↦
      Finset.mem_erase.mpr ⟨fun h7 ↦ by
        subst h7
        rcases Finset.mem_union.mp (vars_add_subset _ _ hv) with h1 | h2
        · rcases Finset.mem_union.mp (vars_mul _ _ h1) with hc | ha
          · simp at hc
          · exact notMem_vars_pderiv_of_deg_le_one (hMA 7) ha
        · exact notMem_vars_evalVarZero 7 P h2, mem_univ v⟩
    have hA_eq_fp : pderiv 7 (cubePull P (fun _ ↦ (t, 1, 1, 0))) =
        facePull (Finset.univ.erase 7) (fun _ ↦ (t, 1, 1, 0)) (C t * pderiv 7 P + evalVarZero 7 P) := by
      rw [hsp.2.1, facePull_C_mul_add]
    have hdeg_le : ∀ k, (pderiv 7 (cubePull P (fun _ ↦ (t, 1, 1, 0)))).degreeOf k ≤ d1 k := fun k ↦ by
      rw [hr]; exact degreeOf_mul_le k h' r
    have h1 : pushPoly dA (pderiv 7 (cubePull P (fun _ ↦ (t, 1, 1, 0)))) =
        (∏ k : Fin 8, L k ^ (dA k - d1 k)) * (h * pushPoly (fun k ↦ r.degreeOf k) r) := by
      rw [hpush_mono _ d1 dA hdeg_le (fun k ↦ le_max_left _ _), hr,
        hpush_mul h' r (fun k ↦ h'.degreeOf k) (fun k ↦ r.degreeOf k) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)]
    have h2 : pushPoly dA (pderiv 7 (cubePull P (fun _ ↦ (t, 1, 1, 0)))) =
        (∏ k : Fin 8, L k ^ (if k = 7 then dA 7 else dA k - 1)) * (C t * pderiv 7 P + evalVarZero 7 P) := by
      refine toRat_injective ?_
      rw [hpush_rat dA _ (fun k ↦ (hdeg_le k).trans (le_max_left _ _)), hA_eq_fp, hfp_xinv _ hMA_tAB hv_tAB,
        toRat_mul]
      have hmp : toRat (∏ k : Fin 8, L k ^ (if k = 7 then dA 7 else dA k - 1)) =
          toRat (L 7) ^ dA 7 * ∏ k ∈ Finset.univ.erase 7, toRat (L k) ^ (dA k - 1) := by
        simp only [toRat, map_prod, map_pow]
        rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ 7), if_pos rfl]
        refine congrArg (algebraMap (MvPolynomial (Fin 8) K) (RatF (Fin 8) K) (L 7) ^ dA 7 * ·)
          (Finset.prod_congr rfl fun k hk ↦ by rw [if_neg (Finset.mem_erase.mp hk).1])
      rw [hmp, ← Finset.mul_prod_erase Finset.univ _ (mem_univ 7)]
      have hcancel : (∏ k ∈ Finset.univ.erase 7, toRat (L k) ^ dA k) * (∏ k ∈ Finset.univ.erase 7, xinv k) =
          ∏ k ∈ Finset.univ.erase 7, toRat (L k) ^ (dA k - 1) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        dsimp only [xinv]
        have hLk : toRat (L k) ≠ 0 := toRat_ne_zero_iff.mpr (hL_ne k)
        have h1 : 1 ≤ dA k := le_max_right _ _
        conv_lhs => rw [show dA k = (dA k - 1) + 1 by omega, pow_succ]
        field_simp [hLk]
      calc toRat (L 7) ^ dA 7 * (∏ k ∈ Finset.univ.erase 7, toRat (L k) ^ dA k) *
            ((∏ k ∈ Finset.univ.erase 7, xinv k) * toRat (C t * pderiv 7 P + evalVarZero 7 P))
          = toRat (L 7) ^ dA 7 * ((∏ k ∈ Finset.univ.erase 7, toRat (L k) ^ dA k) *
            (∏ k ∈ Finset.univ.erase 7, xinv k)) * toRat (C t * pderiv 7 P + evalVarZero 7 P) := by ring
        _ = _ := by rw [hcancel]
    have hq_dvd_prod : q ∣ (∏ k : Fin 8, L k ^ (if k = 7 then dA 7 else dA k - 1)) *
        (C t * pderiv 7 P + evalVarZero 7 P) := by
      rw [← h2, h1]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hq_dvd_h _) _
    exact hq_cop_prod Finset.univ _ _ hq_dvd_prod
  -- Divisibility of `splitDet P j`:
  have hq_dvd_D : q ∣ splitDet P j := by
    obtain ⟨r, hr⟩ := hdvdD
    let d1 : Fin 8 → ℕ := fun k ↦ h'.degreeOf k + r.degreeOf k
    let dD : Fin 8 → ℕ := fun k ↦ max (d1 k) 2
    have hdeg_le : ∀ k, (splitDet (cubePull P (fun _ ↦ (t, 1, 1, 0))) j).degreeOf k ≤ d1 k := fun k ↦ by
      rw [hr]; exact degreeOf_mul_le k h' r
    have h1 : pushPoly dD (splitDet (cubePull P (fun _ ↦ (t, 1, 1, 0))) j) =
        (∏ k : Fin 8, L k ^ (dD k - d1 k)) * (h * pushPoly (fun k ↦ r.degreeOf k) r) := by
      rw [hpush_mono _ d1 dD hdeg_le (fun k ↦ le_max_left _ _), hr,
        hpush_mul h' r (fun k ↦ h'.degreeOf k) (fun k ↦ r.degreeOf k) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)]
    have hSD_xinv : aeval xinv (splitDet (cubePull P (fun _ ↦ (t, 1, 1, 0))) j) =
        (∏ k ∈ (Finset.univ.erase 7).erase j, xinv k ^ 2) * toRat (splitDet P j) := by
      have hsp := cubePull_t110_split hMA t
      let g : K × K × K × K := (t, 1, 1, 0)
      let As := facePull (Finset.univ.erase 7) (fun _ ↦ g) (pderiv 7 P)
      let Bs := facePull (Finset.univ.erase 7) (fun _ ↦ g) (evalVarZero 7 P)
      have hSD_eq : splitDet (cubePull P (fun _ ↦ g)) j = Bs * pderiv j As - As * pderiv j Bs := by
        unfold splitDet; rw [hsp.2.1, hsp.2.2, map_add, pderiv_C_mul]; ring
      have hAs_xinv : aeval xinv As = (∏ k ∈ Finset.univ.erase 7, xinv k) * toRat (pderiv 7 P) :=
        hfp_xinv _ hA_MA hA_sub
      have hBs_xinv : aeval xinv Bs = (∏ k ∈ Finset.univ.erase 7, xinv k) * toRat (evalVarZero 7 P) :=
        hfp_xinv _ hB_MA hB_sub
      have hpd_xinv : ∀ k : Fin 8, pderivFrac j (xinv k) = if k = j then -(xinv j ^ 2) else 0 := fun k ↦ by
        dsimp only [xinv, L]
        rw [pderivFrac_div, pderivFrac_one, pderivFrac_toRat, map_sub, pderiv_X, pderiv_C, sub_zero, Pi.single_apply]
        split_ifs with hk
        · subst hk; rw [toRat_one]; field_simp [toRat_ne_zero_iff.mpr (hL_ne k)]; ring
        · rw [toRat_zero]; ring
      have hpd_aeval_xinv : ∀ R : MvPolynomial (Fin 8) K,
          pderivFrac j (aeval xinv R) = -(xinv j ^ 2) * aeval xinv (pderiv j R) := fun R ↦ by
        rw [pderivFrac_aeval, Finset.sum_eq_single j]
        · rw [hpd_xinv j, if_pos rfl]; ring
        · intro k _ hkj; rw [hpd_xinv k, if_neg hkj, mul_zero]
        · intro h0; exact absurd (mem_univ j) h0
      have hU_split : (∏ k ∈ Finset.univ.erase 7, xinv k) =
          xinv j * ∏ k ∈ (Finset.univ.erase 7).erase j, xinv k :=
        (Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hj, mem_univ j⟩)).symm
      have hpd_prod : pderivFrac j (∏ k ∈ (Finset.univ.erase 7).erase j, xinv k) = 0 := by
        have h1' : ∀ S : Finset (Fin 8), j ∉ S → pderivFrac j (∏ k ∈ S, xinv k) = 0 := by
          intro S hS
          induction S using Finset.induction_on with
          | empty => simp [pderivFrac_one]
          | insert a s ha ih =>
            have haj : a ≠ j := fun h0 ↦ hS (h0 ▸ Finset.mem_insert_self a s)
            rw [Finset.prod_insert ha, pderivFrac_mul, ih (fun h0 ↦ hS (Finset.mem_insert_of_mem h0)),
              hpd_xinv a, if_neg haj]; ring
        exact h1' _ (Finset.notMem_erase j _)
      have hxinv_j_ne : xinv j ≠ 0 := one_div_ne_zero (toRat_ne_zero_iff.mpr (hL_ne j))
      have hpd_As_xinv : aeval xinv (pderiv j As) =
          (∏ k ∈ (Finset.univ.erase 7).erase j, xinv k) *
            (toRat (pderiv 7 P) - (1 / xinv j) * toRat (pderiv j (pderiv 7 P))) := by
        have h'0 := congrArg (pderivFrac j) hAs_xinv
        rw [hpd_aeval_xinv, hU_split, pderivFrac_mul, pderivFrac_mul, hpd_xinv j, if_pos rfl,
          hpd_prod, pderivFrac_toRat] at h'0
        refine mul_left_cancel₀ (neg_ne_zero.mpr (pow_ne_zero 2 hxinv_j_ne)) ?_
        rw [h'0]; field_simp [hxinv_j_ne]; ring
      have hpd_Bs_xinv : aeval xinv (pderiv j Bs) =
          (∏ k ∈ (Finset.univ.erase 7).erase j, xinv k) *
            (toRat (evalVarZero 7 P) - (1 / xinv j) * toRat (pderiv j (evalVarZero 7 P))) := by
        have h'0 := congrArg (pderivFrac j) hBs_xinv
        rw [hpd_aeval_xinv, hU_split, pderivFrac_mul, pderivFrac_mul, hpd_xinv j, if_pos rfl,
          hpd_prod, pderivFrac_toRat] at h'0
        refine mul_left_cancel₀ (neg_ne_zero.mpr (pow_ne_zero 2 hxinv_j_ne)) ?_
        rw [h'0]; field_simp [hxinv_j_ne]; ring
      rw [hSD_eq, map_sub, map_mul, map_mul, hAs_xinv, hBs_xinv, hpd_As_xinv, hpd_Bs_xinv, hU_split]
      unfold splitDet; rw [toRat_sub, toRat_mul, toRat_mul, Finset.prod_pow]
      field_simp [hxinv_j_ne]; ring
    have h2 : pushPoly dD (splitDet (cubePull P (fun _ ↦ (t, 1, 1, 0))) j) =
        (∏ k : Fin 8, L k ^ (if k = 7 ∨ k = j then dD k else dD k - 2)) * splitDet P j := by
      refine toRat_injective ?_
      rw [hpush_rat dD _ (fun k ↦ (hdeg_le k).trans (le_max_left _ _)), hSD_xinv, toRat_mul]
      have hS_split : (∏ k : Fin 8, toRat (L k) ^ dD k) =
          (toRat (L 7) ^ dD 7 * toRat (L j) ^ dD j) * ∏ k ∈ (Finset.univ.erase 7).erase j, toRat (L k) ^ dD k := by
        rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ 7),
          ← Finset.mul_prod_erase (Finset.univ.erase 7) _ (Finset.mem_erase.mpr ⟨hj, mem_univ j⟩), mul_assoc]
      have hS_rhs : toRat (∏ k : Fin 8, L k ^ (if k = 7 ∨ k = j then dD k else dD k - 2)) =
          (toRat (L 7) ^ dD 7 * toRat (L j) ^ dD j) *
            ∏ k ∈ (Finset.univ.erase 7).erase j, toRat (L k) ^ (dD k - 2) := by
        simp only [toRat, map_prod, map_pow]
        rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ 7),
          ← Finset.mul_prod_erase (Finset.univ.erase 7) _ (Finset.mem_erase.mpr ⟨hj, mem_univ j⟩), mul_assoc]
        simp only [true_or, or_true, ↓reduceIte]
        refine congrArg (algebraMap (MvPolynomial (Fin 8) K) (RatF (Fin 8) K) (L 7) ^ dD 7 * ·)
          (congrArg (algebraMap (MvPolynomial (Fin 8) K) (RatF (Fin 8) K) (L j) ^ dD j * ·)
            (Finset.prod_congr rfl fun k hk ↦ ?_))
        have hk1 := (Finset.mem_erase.mp hk).1
        have hk2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        rw [if_neg (by tauto)]
      rw [hS_split, hS_rhs]
      have hcancel : (∏ k ∈ (Finset.univ.erase 7).erase j, toRat (L k) ^ dD k) *
          (∏ k ∈ (Finset.univ.erase 7).erase j, xinv k ^ 2) =
          ∏ k ∈ (Finset.univ.erase 7).erase j, toRat (L k) ^ (dD k - 2) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        dsimp only [xinv]
        have hLk : toRat (L k) ≠ 0 := toRat_ne_zero_iff.mpr (hL_ne k)
        rw [one_div, inv_pow, ← pow_sub₀ _ hLk (le_max_right _ _)]
      calc (toRat (L 7) ^ dD 7 * toRat (L j) ^ dD j) *
            (∏ k ∈ (Finset.univ.erase 7).erase j, toRat (L k) ^ dD k) *
            ((∏ k ∈ (Finset.univ.erase 7).erase j, xinv k ^ 2) * toRat (splitDet P j))
          = (toRat (L 7) ^ dD 7 * toRat (L j) ^ dD j) *
            ((∏ k ∈ (Finset.univ.erase 7).erase j, toRat (L k) ^ dD k) *
              (∏ k ∈ (Finset.univ.erase 7).erase j, xinv k ^ 2)) * toRat (splitDet P j) := by ring
        _ = _ := by rw [hcancel]
    have hq_dvd_prod : q ∣ (∏ k : Fin 8, L k ^ (if k = 7 ∨ k = j then dD k else dD k - 2)) * splitDet P j := by
      rw [← h2, h1]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hq_dvd_h _) _
    exact hq_cop_prod Finset.univ _ _ hq_dvd_prod
  exact ⟨q, hq_irr, hq_dvd_D, hq_dvd_A⟩

/-- **Generic Common Möbius No-E3 Theorem, cofinite form (`exists_bad_commonMob_no_e3`)**:
For any irreducible, full-support, multi-affine, generically agreeing `P : MvPolynomial (Fin 8) K`
over an infinite field `K`, there is a finite set `bad` such that for every `t ∉ bad` for `g := (t, 1, 1, 0)` (`gdet g = -1 ≠ 0`)
and `P' := cubePull P (fun _ ↦ g)`:
1. `Irreducible P'`, `PolyMA P'`, `P'.vars = Finset.univ`, `GenericAgree (evalP P')`,
   and `O2TriRankLE2 P' ↔ O2TriRankLE2 P`;
2. For every `j : Fin 8` with `j ≠ 7` and every irreducible `h : MvPolynomial (Fin 8) K` dividing
   `splitDet P' j`, `¬ (h ∣ pderiv 7 P')`. -/
theorem exists_bad_commonMob_no_e3 [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) :
    ∃ bad : Finset K, ∀ t ∉ bad,
      let g : K × K × K × K := (t, 1, 1, 0)
      let P' := cubePull P (fun _ ↦ g)
      gdet g ≠ 0 ∧
      Irreducible P' ∧ PolyMA P' ∧ P'.vars = Finset.univ ∧ GenericAgree (evalP P') ∧
      (O2TriRankLE2 P' ↔ O2TriRankLE2 P) ∧
      ∀ (j : Fin 8), j ≠ 7 → ∀ h : MvPolynomial (Fin 8) K, Irreducible h →
        h ∣ splitDet P' j → ¬ (h ∣ pderiv 7 P') := by
  classical
  have h7 : (7 : Fin 8) ∈ P.vars := by rw [hvars]; exact mem_univ 7
  let Dprod : MvPolynomial (Fin 8) K := ∏ j ∈ Finset.univ.erase 7, splitDet P j
  have hDprod_ne : Dprod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj ↦
    splitDet_ne_zero_of_irrFull hirr hMA hvars (Finset.mem_erase.mp hj).1
  have huniq_q : ∀ q : MvPolynomial (Fin 8) K, Irreducible q →
      ∀ t1 t2 : K, q ∣ (C t1 * pderiv 7 P + evalVarZero 7 P) →
        q ∣ (C t2 * pderiv 7 P + evalVarZero 7 P) → t1 = t2 := by
    intro q hq t1 t2 h1 h2
    by_contra hne
    have hsub : q ∣ C (t1 - t2) * pderiv 7 P := by
      have : C (t1 - t2) * pderiv 7 P = (C t1 * pderiv 7 P + evalVarZero 7 P) - (C t2 * pderiv 7 P + evalVarZero 7 P) := by
        rw [map_sub]; ring
      rw [this]; exact dvd_sub h1 h2
    have hA : q ∣ pderiv 7 P := by
      have hunit : IsUnit (C (t1 - t2) : MvPolynomial (Fin 8) K) :=
        RingHom.isUnit_map C (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
      exact (IsUnit.dvd_mul_left hunit).mp hsub
    have hB : q ∣ evalVarZero 7 P := by
      have : evalVarZero 7 P = (C t1 * pderiv 7 P + evalVarZero 7 P) - C t1 * pderiv 7 P := by ring
      rw [this]; exact dvd_sub h1 (dvd_mul_of_dvd_right hA _)
    exact hq.not_isUnit (isUnit_of_dvd_pderiv7_and_evalVarZero7 hirr hMA h7 hA hB)
  have huniq_i : ∀ i : Fin 8, i ≠ 7 → ∀ t1 t2 : K,
      C t1 * pderiv i (pderiv 7 P) + pderiv i (evalVarZero 7 P) = 0 →
      C t2 * pderiv i (pderiv 7 P) + pderiv i (evalVarZero 7 P) = 0 → t1 = t2 := by
    intro i hi t1 t2 h1 h2
    by_contra hne
    have hsub : C (t1 - t2) * pderiv i (pderiv 7 P) = 0 := by
      rw [map_sub]; linear_combination h1 - h2
    have hCne : (C (t1 - t2) : MvPolynomial (Fin 8) K) ≠ 0 :=
      (map_ne_zero _).mpr (sub_ne_zero.mpr hne)
    have hAi0 : pderiv i (pderiv 7 P) = 0 := (mul_eq_zero.mp hsub).resolve_left hCne
    rw [hAi0, mul_zero, zero_add] at h1
    have hPi0 : pderiv i P = 0 := by
      rw [eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)]
      simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_eq_of_ne hi.symm,
        mul_zero, zero_add, hAi0, h1]
    have hPi := eq_pderiv_mul_X_add_of_deg_le_one (hMA i)
    rw [hPi0, zero_mul, zero_add] at hPi
    exact notMem_vars_evalVarZero i P (hPi ▸ (by rw [hvars]; exact mem_univ i))
  let badQ : Finset K := (UniqueFactorizationMonoid.factors Dprod).toFinset.biUnion fun q ↦
    if h : ∃ t : K, q ∣ (C t * pderiv 7 P + evalVarZero 7 P) then {h.choose} else ∅
  let badI : Finset K := (Finset.univ.erase (7 : Fin 8)).biUnion fun i ↦
    if h : ∃ t : K, C t * pderiv i (pderiv 7 P) + pderiv i (evalVarZero 7 P) = 0 then {h.choose} else ∅
  refine ⟨badQ ∪ badI, fun t ht ↦ ?_⟩
  have htQ : t ∉ badQ := fun h ↦ ht (Finset.mem_union_left _ h)
  have htI : t ∉ badI := fun h ↦ ht (Finset.mem_union_right _ h)
  let g : K × K × K × K := (t, 1, 1, 0)
  have hg : gdet g ≠ 0 := by simp [g, gdet]
  let P' := cubePull P (fun _ ↦ g)
  have hMA' : PolyMA P' := polyMA_cubePull P (fun _ ↦ g)
  have hirr' : Irreducible P' := irreducible_cubePull_const hirr hMA hvars hg
  have hvars' : P'.vars = Finset.univ := vars_cubePull_const hirr hMA hvars hg
  have hGA' : GenericAgree (evalP P') := genericAgree_cubePull_const_of_irrFull hirr hMA hvars hGA hg
  have hO2_iff : O2TriRankLE2 P' ↔ O2TriRankLE2 P :=
    (o2TriRankLE2_iff_of_u0DeclEquiv hMA hMA' (u0DeclEquiv_cubePull_const_of_irrFull hirr hMA hvars hGA hg)).symm
  refine ⟨hg, hirr', hMA', hvars', hGA', hO2_iff, ?_⟩
  intro j hj h hh_irr hh_dvdD hh_dvdA
  by_cases hX : ∃ k : Fin 8, X k ∣ h
  · obtain ⟨k, hk_dvd⟩ := hX
    have hkA : X k ∣ pderiv 7 P' := dvd_trans hk_dvd hh_dvdA
    have hk7 : k ≠ 7 := fun hk7 ↦ by
      subst hk7
      have hnot7 : (7 : Fin 8) ∉ (pderiv 7 P').vars := notMem_vars_pderiv_of_deg_le_one (hMA' 7)
      have hA'0 : pderiv 7 P' ≠ 0 := fun h0 ↦ by
        have hP' := eq_pderiv_mul_X_add_of_deg_le_one (hMA' 7)
        rw [h0, zero_mul, zero_add] at hP'
        exact notMem_vars_evalVarZero 7 P' (hP' ▸ (by rw [hvars']; exact mem_univ 7))
      obtain ⟨r, hr⟩ := hkA
      have hr0 : r ≠ 0 := fun h0 ↦ hA'0 (by rw [hr, h0, mul_zero])
      have hmul := degreeOf_mul_eq_add (v := 7) (MvPolynomial.X_ne_zero (7 : Fin 8)) hr0
      rw [← hr, degreeOf_X, if_pos rfl] at hmul
      have hdeg0 : (pderiv 7 P').degreeOf 7 = 0 := not_not.mp (mem_vars_iff_degreeOf_ne_zero.not.mp hnot7)
      omega
    have hcoeff0 := coeff_X_zero_of_dvd_pderiv7_t110 hMA t hk7 hkA
    apply htI
    rw [Finset.mem_biUnion]
    refine ⟨k, Finset.mem_erase.mpr ⟨hk7, mem_univ k⟩, ?_⟩
    have hex : ∃ t0 : K, C t0 * pderiv k (pderiv 7 P) + pderiv k (evalVarZero 7 P) = 0 := ⟨t, hcoeff0⟩
    rw [dif_pos hex, Finset.mem_singleton]
    exact huniq_i k hk7 t hex.choose hcoeff0 hex.choose_spec
  · push Not at hX
    obtain ⟨q, hq_irr, hq_dvdD, hq_dvdA⟩ := exists_irred_factor_of_common_dvd_t110 hMA t hj
      hh_irr hX hh_dvdA hh_dvdD
    have hq_dvd_prod : q ∣ Dprod :=
      dvd_trans hq_dvdD (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hj, mem_univ j⟩))
    obtain ⟨q0, hq0_mem, hq0_ass⟩ :=
      UniqueFactorizationMonoid.exists_mem_factors_of_dvd hDprod_ne hq_irr hq_dvd_prod
    have hq0_irr : Irreducible q0 := UniqueFactorizationMonoid.irreducible_of_factor q0 hq0_mem
    have hq0_dvdA : q0 ∣ (C t * pderiv 7 P + evalVarZero 7 P) := dvd_trans hq0_ass.symm.dvd hq_dvdA
    apply htQ
    rw [Finset.mem_biUnion]
    refine ⟨q0, Multiset.mem_toFinset.mpr hq0_mem, ?_⟩
    have hex : ∃ t0 : K, q0 ∣ (C t0 * pderiv 7 P + evalVarZero 7 P) := ⟨t, hq0_dvdA⟩
    rw [dif_pos hex, Finset.mem_singleton]
    exact huniq_q q0 hq0_irr t hex.choose hq0_dvdA hex.choose_spec

/-- **Generic common Möbius pullback kills `h ∣ A` factors** (existential form of
`exists_bad_commonMob_no_e3`). -/
theorem exists_commonMob_no_e3 [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) :
    ∃ t : K,
      let g : K × K × K × K := (t, 1, 1, 0)
      let P' := cubePull P (fun _ ↦ g)
      gdet g ≠ 0 ∧
      Irreducible P' ∧ PolyMA P' ∧ P'.vars = Finset.univ ∧ GenericAgree (evalP P') ∧
      (O2TriRankLE2 P' ↔ O2TriRankLE2 P) ∧
      ∀ (j : Fin 8), j ≠ 7 → ∀ h : MvPolynomial (Fin 8) K, Irreducible h →
        h ∣ splitDet P' j → ¬ (h ∣ pderiv 7 P') := by
  obtain ⟨bad, hbad⟩ := exists_bad_commonMob_no_e3 hirr hMA hvars hGA
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  exact ⟨t, hbad t ht⟩

end

end IntegrableSystems.CubeType.O2DirectPhase3
