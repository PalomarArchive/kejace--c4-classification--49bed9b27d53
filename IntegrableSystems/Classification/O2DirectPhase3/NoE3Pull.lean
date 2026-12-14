module

public import IntegrableSystems.Classification.O2DirectPhase3.NoE3PullCore
public import IntegrableSystems.Classification.O2DirectPhase2.Phase2Main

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
