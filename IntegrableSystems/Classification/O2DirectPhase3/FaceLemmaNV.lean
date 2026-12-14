/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceLemmaLoc

/-!
# O2 Direct-Proof Phase 3 — `FaceLemmaNV`: the non-divisibility steps of the face lemma

* `tri_nondeg`: the block-triangular Jacobians of Corollary 6′ and Lemma 7 (draft 1) are
  nondegenerate;
* `e2_of_dvd` (Lemma 6 of draft 1, in divisibility form): if a prime `h` (free of the three
  index-4 coordinates of a lower cube `M`) divides `h_p D₄(v_M) − h_q D_s(v_M)` (`p, q` the
  coordinates of `M` at the slots `s, 4`), then `h` is free of `p, q`, or the variables of `h` lie on
  the face `{0,1,2,4}` of `M`, or `D_s / D₄ ∈ K(X₀, X₁, X₂, X₄)` (an E2 escape). The paper's
  coefficient extraction is replaced by a specialisation of the index-4 coordinates to a point
  where `D₄` does not vanish.

Dependency discipline: ZERO import of `CubeTypeO2MainProof*`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob*`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceLemmaAux

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open O2MainConditional O2Thm5Statement O2ListLevelTwist ParityPencil FirstOrderStarCycle

noncomputable section

/-! ## §1. Triangular Jacobians -/

/-- A block-triangular Jacobian is nondegenerate: raw slots `Rs` with their own coordinate
derivations, and two pivot slots `a, b` with derivations `ia, ib` that kill every other entry. -/
theorem tri_nondeg {K L : Type*} [CommRing K] [Field L] [Algebra K L] {ι σ : Type*}
    [DecidableEq σ] (δ : ι → Derivation K L L) (g : σ → L) (S Rs : Finset σ) (a b : σ)
    (r : σ → ι) (ia ib : ι)
    (hS : ∀ k ∈ S, k ∈ Rs ∨ k = a ∨ k = b) (haR : a ∉ Rs) (hbR : b ∉ Rs) (hab : a ≠ b)
    (hia : ∀ k ∈ S, k ≠ a → δ ia (g k) = 0) (hia' : δ ia (g a) ≠ 0)
    (hib : ∀ k ∈ S, k ≠ b → δ ib (g k) = 0) (hib' : δ ib (g b) ≠ 0)
    (hr : ∀ k ∈ Rs, δ (r k) (g k) ≠ 0)
    (hr' : ∀ k ∈ Rs, ∀ k' ∈ S, k' ∈ Rs → k' ≠ k → δ (r k) (g k') = 0) :
    ∀ v : σ → L, (∀ i, ∑ k ∈ S, v k * δ i (g k) = 0) → ∀ k ∈ S, v k = 0 := by
  intro v hv
  have hva : a ∈ S → v a = 0 := fun haS ↦ by
    have h := hv ia
    rw [Finset.sum_eq_single_of_mem a haS fun k hk hka ↦ by rw [hia k hk hka, mul_zero]] at h
    exact (mul_eq_zero.mp h).resolve_right hia'
  have hvb : b ∈ S → v b = 0 := fun hbS ↦ by
    have h := hv ib
    rw [Finset.sum_eq_single_of_mem b hbS fun k hk hkb ↦ by rw [hib k hk hkb, mul_zero]] at h
    exact (mul_eq_zero.mp h).resolve_right hib'
  intro k hk
  rcases hS k hk with hkR | rfl | rfl
  · have h := hv (r k)
    rw [Finset.sum_eq_single_of_mem k hk fun k' hk' hkk' ↦ by
      rcases hS k' hk' with hk'R | rfl | rfl
      · rw [hr' k hkR k' hk' hk'R hkk', mul_zero]
      · rw [hva hk', zero_mul]
      · rw [hvb hk', zero_mul]] at h
    exact (mul_eq_zero.mp h).resolve_right (hr k hkR)
  · exact hva hk
  · exact hvb hk

/-! ## §2. Variables under renaming -/

section Vars

variable {K : Type*} [Field K]

theorem vars_rename_inj {σ τ : Type*} [DecidableEq τ] {f : σ → τ} (hf : Injective f)
    (p : MvPolynomial σ K) : (rename f p).vars = p.vars.image f := by
  classical
  ext u
  simp only [vars, degrees_rename_of_injective hf, Multiset.mem_toFinset, Multiset.mem_map,
    Finset.mem_image]

/-- If a polynomial divides a nonzero renamed polynomial, its variables are renamed variables. -/
theorem vars_subset_of_dvd_rename {σ τ : Type*} [DecidableEq σ] [DecidableEq τ] {f : σ → τ}
    {hh : MvPolynomial τ K} {q : MvPolynomial σ K} (hq : q ≠ 0) (hf : Injective f)
    (hd : hh ∣ rename f q) : hh.vars ⊆ q.vars.image f := by
  have hq' : rename f q ≠ 0 := fun h0 ↦ hq (rename_injective f hf (by rw [h0, map_zero]))
  exact (vars_subset_of_dvd hq' hd).trans (vars_rename f q)

end Vars

/-! ## §3. The E2 step (Lemma 6 of draft 1) -/

section E2

variable {K : Type*} [Field K]

/-- Specialisation of the slots `3, 5, 6` to the values of `z`. -/
def spec356 (z : Fin 8 → K) : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 8) K :=
  aeval fun t ↦ if t ∈ ({3, 5, 6} : Finset (Fin 8)) then C (z t) else X t

theorem eval_spec356 (z : Fin 8 → K) (Q : MvPolynomial (Fin 8) K) :
    eval z (spec356 z Q) = eval z Q := by
  rw [spec356, eval_aeval_eq]
  congr 2
  funext t
  split_ifs <;> simp

theorem vars_spec356 (z : Fin 8 → K) (Q : MvPolynomial (Fin 8) K) :
    (spec356 z Q).vars ⊆ Q.vars.filter fun t ↦ t ∉ ({3, 5, 6} : Finset (Fin 8)) := by
  classical
  rw [spec356, aeval_eq_bind₁]
  refine (vars_bind₁ _ _).trans fun u hu ↦ ?_
  simp only [Finset.mem_biUnion] at hu
  obtain ⟨t, ht, hu⟩ := hu
  split_ifs at hu with h
  · simp at hu
  · rw [vars_X, Finset.mem_singleton] at hu
    subst hu
    exact Finset.mem_filter.mpr ⟨ht, h⟩

/-- The renamed specialisation on `K[z]`: the coordinates `faceMap M t` (`t = 3, 5, 6`) go to the
constants `z t`. -/
def specM (M : Fin 4) (z : Fin 8 → K) :
    MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 11) K :=
  aeval fun u ↦ if h : ∃ t ∈ ({3, 5, 6} : Finset (Fin 8)), faceMap M t = u then
    C (z h.choose) else X u

theorem specM_rename (M : Fin 4) (z : Fin 8 → K) (Q : MvPolynomial (Fin 8) K) :
    specM M z (rename (faceMap M) Q) = rename (faceMap M) (spec356 z Q) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun t ↦ ?_
  simp only [AlgHom.comp_apply, rename_X, specM, spec356, aeval_X]
  by_cases ht : t ∈ ({3, 5, 6} : Finset (Fin 8))
  · have hex : ∃ t' ∈ ({3, 5, 6} : Finset (Fin 8)), faceMap M t' = faceMap M t := ⟨t, ht, rfl⟩
    rw [dif_pos hex, if_pos ht, rename_C]
    have := hex.choose_spec.2
    rw [faceMap_injective M this]
  · have hex : ¬ ∃ t' ∈ ({3, 5, 6} : Finset (Fin 8)), faceMap M t' = faceMap M t := by
      rintro ⟨t', ht', he⟩
      exact ht (faceMap_injective M he ▸ ht')
    rw [dif_neg hex, if_neg ht, rename_X]

theorem specM_fix (M : Fin 4) (z : Fin 8 → K) {Q : MvPolynomial (Fin 11) K}
    (hQ : ∀ t ∈ ({3, 5, 6} : Finset (Fin 8)), faceMap M t ∉ Q.vars) : specM M z Q = Q := by
  conv_rhs => rw [← aeval_X_left_apply Q]
  refine aeval_congr_vars fun u hu ↦ ?_
  have hex : ¬ ∃ t ∈ ({3, 5, 6} : Finset (Fin 8)), faceMap M t = u := by
    rintro ⟨t, ht, rfl⟩
    exact hQ t ht hu
  rw [dif_neg hex]

/-- **The E2 step.** -/
theorem e2_of_dvd [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hD4 : splitDet P 4 ≠ 0) {hh : MvPolynomial (Fin 11) K} (hpr : Prime hh) (M : Fin 4)
    (s : Fin 8) (hfree : ∀ t ∈ ({3, 5, 6} : Finset (Fin 8)), faceMap M t ∉ hh.vars)
    (hdvd : hh ∣ pderiv (faceMap M s) hh * rename (faceMap M) (splitDet P 4) -
      pderiv (faceMap M 4) hh * rename (faceMap M) (splitDet P s)) :
    (pderiv (faceMap M s) hh = 0 ∧ pderiv (faceMap M 4) hh = 0) ∨
      hh.vars ⊆ ({0, 1, 2, 4} : Finset (Fin 8)).image (faceMap M) ∨
      ∃ nΦ dΦ : MvPolynomial (Fin 4) K, dΦ ≠ 0 ∧
        splitDet P s * rename face12LoMap dΦ = splitDet P 4 * rename face12LoMap nΦ := by
  classical
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr hD4
  set d := spec356 z (splitDet P 4)
  set n := spec356 z (splitDet P s)
  have hd0 : d ≠ 0 := fun h0 ↦ hz (by
    rw [← eval_spec356 z]; change eval z d = 0; rw [h0, map_zero])
  set hp := pderiv (faceMap M s) hh
  set hq := pderiv (faceMap M 4) hh
  set a := rename (faceMap M) (splitDet P 4)
  set b := rename (faceMap M) (splitDet P s)
  have hfix : ∀ Q : MvPolynomial (Fin 11) K, Q.vars ⊆ hh.vars → specM M z Q = Q := fun Q hQ ↦
    specM_fix M z fun t ht hm ↦ hfree t ht (hQ hm)
  have hdvd0 : hh ∣ hp * rename (faceMap M) d - hq * rename (faceMap M) n := by
    have := map_dvd (specM M z) hdvd
    rwa [hfix hh subset_rfl, map_sub, map_mul, map_mul, hfix hp (vars_pderiv_subset' _ _),
      hfix hq (vars_pderiv_subset' _ _), specM_rename, specM_rename] at this
  set Ω := splitDet P 4 * n - d * splitDet P s
  have hq_dvd : hh ∣ hq * rename (faceMap M) Ω := by
    have := dvd_sub (dvd_mul_of_dvd_right hdvd (rename (faceMap M) d))
      (dvd_mul_of_dvd_right hdvd0 a)
    convert this using 1
    simp only [Ω, map_sub, map_mul]; ring
  have hp_dvd : hh ∣ hp * rename (faceMap M) Ω := by
    have := dvd_sub (dvd_mul_of_dvd_right hdvd (rename (faceMap M) n))
      (dvd_mul_of_dvd_right hdvd0 b)
    convert this using 1
    simp only [Ω, map_sub, map_mul]; ring
  by_cases hpq : hp = 0 ∧ hq = 0
  · exact Or.inl hpq
  have hΩ : hh ∣ rename (faceMap M) Ω := by
    by_cases hp0 : hp = 0
    · have hq0 : hq ≠ 0 := fun h ↦ hpq ⟨hp0, h⟩
      exact (hpr.dvd_or_dvd hq_dvd).resolve_left (not_dvd_pderiv_self hq0)
    · exact (hpr.dvd_or_dvd hp_dvd).resolve_left (not_dvd_pderiv_self hp0)
  by_cases hΩ0 : Ω = 0
  · right; right
    have hsub : ∀ Q : MvPolynomial (Fin 8) K, (7 : Fin 8) ∉ Q.vars →
        ↑(spec356 z Q).vars ⊆ Set.range face12LoMap := by
      intro Q hQ u hu
      have hu' := Finset.mem_filter.mp (vars_spec356 z Q hu)
      have hu7 : u ≠ 7 := fun h ↦ hQ (h ▸ hu'.1)
      have hu2 := hu'.2
      have key : ∀ u : Fin 8, u ∉ ({3, 5, 6} : Finset (Fin 8)) → u ≠ 7 →
          ∃ i, face12LoMap i = u := by decide
      exact key u hu2 hu7
    have hinj : Injective face12LoMap := by decide
    obtain ⟨dΦ, hdΦ⟩ := exists_rename_eq_of_vars_subset_range d face12LoMap hinj
      (hsub _ (notMem_vars_splitDet_seven hMA 4))
    obtain ⟨nΦ, hnΦ⟩ := exists_rename_eq_of_vars_subset_range n face12LoMap hinj
      (hsub _ (notMem_vars_splitDet_seven hMA s))
    refine ⟨nΦ, dΦ, fun h0 ↦ hd0 (by rw [← hdΦ, h0, map_zero]), ?_⟩
    rw [hdΦ, hnΦ]
    linear_combination -hΩ0
  · right; left
    have h1 := vars_subset_of_dvd_rename hΩ0 (faceMap_injective M) hΩ
    intro u hu
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (h1 hu)
    have ht7 : t ≠ 7 := by
      intro h7; subst h7
      have hΩ7 : (7 : Fin 8) ∉ Ω.vars := by
        intro hm
        have h4 := notMem_vars_splitDet_seven hMA (P := P) 4
        have hs7 := notMem_vars_splitDet_seven hMA (P := P) s
        have hn7 : (7 : Fin 8) ∉ n.vars := fun h ↦ hs7 (Finset.mem_filter.mp (vars_spec356 z _ h)).1
        have hd7 : (7 : Fin 8) ∉ d.vars := fun h ↦ h4 (Finset.mem_filter.mp (vars_spec356 z _ h)).1
        have := vars_sub_subset (p := splitDet P 4 * n) (q := d * splitDet P s) hm
        rcases Finset.mem_union.mp this with h | h
        · rcases Finset.mem_union.mp (vars_mul _ _ h) with h' | h'
          · exact h4 h'
          · exact hn7 h'
        · rcases Finset.mem_union.mp (vars_mul _ _ h) with h' | h'
          · exact hd7 h'
          · exact hs7 h'
      exact hΩ7 ht
    have ht356 : t ∉ ({3, 5, 6} : Finset (Fin 8)) := fun h ↦ hfree t h hu
    refine Finset.mem_image.mpr ⟨t, ?_, rfl⟩
    fin_cases t <;> simp_all

end E2

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceLemmaAux
