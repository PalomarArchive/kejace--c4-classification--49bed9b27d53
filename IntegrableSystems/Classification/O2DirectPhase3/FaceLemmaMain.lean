/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceLemmaE3
public import IntegrableSystems.Classification.O2DirectPhase3.FaceLemma

/-!
# O2 Direct-Proof Phase 3 — `FaceLemmaMain`: the face lemma (Theorem A of draft 1)

`faceLemma : FaceLemmaProp K` over every field of characteristic zero.

For `j ∈ {4, 5, 6}` and an irreducible factor `h` of `D_j` whose variables lie in none of the four
admissible slot sets, take the pair `(12,123)`, `(13,123)` or `(23,123)` (lower cube `123`, upper
cubes `up-3, up-2, up-1`, slot `t = 4`). Reduce the two-path identity modulo the prime
`hh = h(v₁₂₃)` (`two_path_res`): the left side vanishes because `hh ∣ D_j(v₁₂₃)`, and the three
factors of the right side do not (`D₄(v_{L2})`: variables; `D_{t'}(u₄)`: `e7_ne_zero`, using
`¬ EscapeE2_12_14`, `¬ EscapeE2_12_24`; `A(u_c) A₁₂₃`: `n_ne_zero`, using `¬ E3Face4`).
The slot bookkeeping of each pair is checked by `decide` (`face_pair` with its three instances).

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

variable {K : Type*} [Field K]

/-- **One pair of the face lemma**, with its slot bookkeeping as hypotheses. -/
theorem face_pair [CharZero K] {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
    (hMA : PolyMA P) (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P))
    (hE3 : ¬ E3Face4 P)
    (j : Fin 8) (ic L2 : Fin 4) (k4 k₁ k₂ : Fin 3) (s₁ s₂ : Fin 8) (w₅ w₆ : Fin 11)
    (σ₅ σ₆ : Fin 8) (ρ : Fin 8 → Fin 11) (C Pis F₁ F₂ : Finset (Fin 8))
    -- two-path identity
    (hj7 : j ≠ 7) (hL2 : faceMap L2 4 = faceMap 0 j)
    (hic : upperLow ic 0 = 0) (hk4 : upperLow 3 k4 = L2)
    (hrawc : ∀ s, upperRaw ic s ≠ faceMap 0 j)
    (hlowc : ∀ k, k ≠ 0 → ∀ s : Fin 8, s ≠ 7 → faceMap (upperLow ic k) s ≠ faceMap 0 j)
    (hraw4 : ∀ s, upperRaw 3 s ≠ faceMap 0 j)
    (hlow4 : ∀ k, k ≠ k4 → ∀ s : Fin 8, s ≠ 7 → faceMap (upperLow 3 k) s ≠ faceMap 0 j)
    (hothc : ∀ k : Fin 3, k ≠ 0 → upperLow ic k ≠ 0 ∧ upperLow ic k ≠ L2)
    (hoth4 : ∀ k : Fin 3, k ≠ k4 → upperLow 3 k ≠ 0 ∧ upperLow 3 k ≠ L2)
    (hAface : ∀ ℓ : Fin 4, ℓ ≠ 0 → ℓ ≠ L2 →
      slotsIn (faceMap ℓ) (univ.erase 7) ⊆ F₁ ∨ slotsIn (faceMap ℓ) (univ.erase 7) ⊆ F₂)
    (hCface : slotsIn (faceMap L2) ((univ.erase 4).erase 7) ⊆ C)
    -- the E2 step
    (hS : ∀ k : Fin 8, k ≠ ⟨4 + k4.val, by omega⟩ → k ≠ 7 →
      k.val < 4 ∨ k = ⟨4 + k₁.val, by omega⟩ ∨ k = ⟨4 + k₂.val, by omega⟩)
    (h12 : k₁ ≠ k₂) (h14 : k₁ ≠ k4) (h24 : k₂ ≠ k4)
    (hraw : ∀ s : Fin 4, ∀ t : Fin 8, faceMap 0 t = upperRaw 3 s → t = 7)
    (hpq_raw : ∀ s : Fin 4, upperRaw 3 s ≠ faceMap (upperLow 3 k₁) s₁ ∧
      upperRaw 3 s ≠ faceMap (upperLow 3 k₁) 4 ∧ upperRaw 3 s ≠ faceMap (upperLow 3 k₂) s₂ ∧
      upperRaw 3 s ≠ faceMap (upperLow 3 k₂) 4)
    (hpq₁₂ : ∀ t, t ≠ 7 → faceMap (upperLow 3 k₂) t ≠ faceMap (upperLow 3 k₁) s₁ ∧
      faceMap (upperLow 3 k₂) t ≠ faceMap (upperLow 3 k₁) 4)
    (hpq₂₁ : ∀ t, t ≠ 7 → faceMap (upperLow 3 k₁) t ≠ faceMap (upperLow 3 k₂) s₂ ∧
      faceMap (upperLow 3 k₁) t ≠ faceMap (upperLow 3 k₂) 4)
    (hfree₁ : ∀ t ∈ ({3, 5, 6} : Finset (Fin 8)), ∀ t0 : Fin 8,
      faceMap 0 t0 = faceMap (upperLow 3 k₁) t → t0 = 7)
    (hfree₂ : ∀ t ∈ ({3, 5, 6} : Finset (Fin 8)), ∀ t0 : Fin 8,
      faceMap 0 t0 = faceMap (upperLow 3 k₂) t → t0 = 7)
    (hface₁ : slotsIn (faceMap (upperLow 3 k₁)) {0, 1, 2, 4} ⊆ F₁ ∨
      slotsIn (faceMap (upperLow 3 k₁)) {0, 1, 2, 4} ⊆ F₂)
    (hface₂ : slotsIn (faceMap (upperLow 3 k₂)) {0, 1, 2, 4} ⊆ F₁ ∨
      slotsIn (faceMap (upperLow 3 k₂)) {0, 1, 2, 4} ⊆ F₂)
    (hpqF₁ : univ.filter (fun t ↦ t ≠ j ∧ t ≠ 7 ∧ faceMap 0 t ≠ faceMap (upperLow 3 k₁) s₁ ∧
        faceMap 0 t ≠ faceMap (upperLow 3 k₁) 4) ⊆ F₁ ∨
      univ.filter (fun t ↦ t ≠ j ∧ t ≠ 7 ∧ faceMap 0 t ≠ faceMap (upperLow 3 k₁) s₁ ∧
        faceMap 0 t ≠ faceMap (upperLow 3 k₁) 4) ⊆ F₂)
    (hpqF₂ : univ.filter (fun t ↦ t ≠ j ∧ t ≠ 7 ∧ faceMap 0 t ≠ faceMap (upperLow 3 k₂) s₂ ∧
        faceMap 0 t ≠ faceMap (upperLow 3 k₂) 4) ⊆ F₁ ∨
      univ.filter (fun t ↦ t ≠ j ∧ t ≠ 7 ∧ faceMap 0 t ≠ faceMap (upperLow 3 k₂) s₂ ∧
        faceMap 0 t ≠ faceMap (upperLow 3 k₂) 4) ⊆ F₂)
    (hE2₁ : ¬ ∃ nΦ dΦ : MvPolynomial (Fin 4) K, dΦ ≠ 0 ∧
      splitDet P s₁ * rename face12LoMap dΦ = splitDet P 4 * rename face12LoMap nΦ)
    (hE2₂ : ¬ ∃ nΦ dΦ : MvPolynomial (Fin 4) K, dΦ ≠ 0 ∧
      splitDet P s₂ * rename face12LoMap dΦ = splitDet P 4 * rename face12LoMap nΦ)
    -- the E3 step
    (hρ : Injective ρ)
    (hxc : ∀ t : Fin 8, faceMap 0 t = upperRaw ic 3 → t = 7)
    (hw₅ : ∀ t : Fin 8, faceMap 0 t = w₅ → t = 7) (hw₆ : ∀ t : Fin 8, faceMap 0 t = w₆ → t = 7)
    (hrawE : ∀ s : Fin 4, s.val < 3 →
      upperRaw ic s ≠ upperRaw ic 3 ∧ upperRaw ic s ≠ w₅ ∧ upperRaw ic s ≠ w₆)
    (hxw₅ : upperRaw ic 3 ≠ w₅) (hxw₆ : upperRaw ic 3 ≠ w₆)
    (hw₅₆ : ∀ t, faceMap (upperLow ic 2) t ≠ w₅) (hw₆₅ : ∀ t, faceMap (upperLow ic 1) t ≠ w₆)
    (hσ₅7 : σ₅ ≠ 7) (hσ₆7 : σ₆ ≠ 7)
    (hσ₅ : faceMap (upperLow ic 1) σ₅ = w₅) (hσ₆ : faceMap (upperLow ic 2) σ₆ = w₆)
    (hface₅ : slotsIn (faceMap (upperLow ic 1)) ((univ.erase σ₅).erase 7) ⊆ F₁ ∨
      slotsIn (faceMap (upperLow ic 1)) ((univ.erase σ₅).erase 7) ⊆ F₂)
    (hface₆ : slotsIn (faceMap (upperLow ic 2)) ((univ.erase σ₆).erase 7) ⊆ F₁ ∨
      slotsIn (faceMap (upperLow ic 2)) ((univ.erase σ₆).erase 7) ⊆ F₂)
    (hρraw : ∀ s : Fin 4, s.val < 3 → ρ ⟨s.val, by omega⟩ = upperRaw ic s)
    (hPiface : slotsIn ρ {0, 1, 2, 3, 5, 6} ⊆ Pis)
    -- the factor
    {h : MvPolynomial (Fin 8) K} (hirrh : Irreducible h) (hdvd : h ∣ splitDet P j)
    (hC : ¬ h.vars ⊆ C) (hPi : ¬ h.vars ⊆ Pis) (hF₁ : ¬ h.vars ⊆ F₁) (hF₂ : ¬ h.vars ⊆ F₂) :
    False := by
  classical
  have notsub : ∀ X : Finset (Fin 8), X ⊆ F₁ ∨ X ⊆ F₂ → ¬ h.vars ⊆ X := fun X hX hs ↦
    hX.elim (fun h1 ↦ hF₁ (hs.trans h1)) fun h2 ↦ hF₂ (hs.trans h2)
  have hDj := splitDet_ne_zero_of_irrFull hirr hMA hvars hj7
  have hvh : h.vars ⊆ (splitDet P j).vars := vars_subset_of_dvd hDj hdvd
  have h7 : (7 : Fin 8) ∉ h.vars := fun hm ↦ notMem_vars_splitDet_seven hMA j (hvh hm)
  have hjv : j ∉ h.vars := fun hm ↦ notMem_vars_splitDet_self hMA j (hvh hm)
  set hh := rename (faceMap 0) h with hhdef
  have hpr : Prime hh :=
    prime_rename_of_injective (faceMap_injective 0)
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirrh)
  haveI : (Ideal.span {hh}).IsPrime := (Ideal.span_singleton_prime hpr.ne_zero).mpr hpr
  set I := Ideal.span {hh}
  have h7P : (7 : Fin 8) ∈ P.vars := by rw [hvars]; exact mem_univ 7
  have hA0 : pderiv 7 P ≠ 0 := fun hz ↦ by
    have hP := eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)
    rw [hz, zero_mul, zero_add] at hP
    exact notMem_vars_evalVarZero 7 P (hP ▸ h7P)
  have hA7 : (7 : Fin 8) ∉ (pderiv 7 P).vars := notMem_vars_pderiv_of_deg_le_one (hMA 7)
  have hA : ∀ ℓ : Fin 4, ℓ ≠ 0 → ℓ ≠ L2 → lowerA (evalP P) ℓ ∉ I := by
    intro ℓ h0 hL hmem
    rw [mem_span_iff_dvd, lowerA_eq_rename hMA] at hmem
    exact notsub _ (hAface ℓ h0 hL) (vars_subset_slotsIn (faceMap_injective ℓ) h7 hA0
      (fun t ht ↦ Finset.mem_erase.mpr ⟨fun e ↦ hA7 (e ▸ ht), mem_univ _⟩) hmem)
  have hW0 : lowerW (evalP P) (faceMap 0 j) 0 ∈ I := by
    rw [lowerW_eq_rename_splitDet hMA 0 j, mem_span_iff_dvd]
    exact map_dvd _ hdvd
  have hkey := two_path_res (I := I) hMA hGA ic L2 (faceMap 0 j) k4 hic hk4 hrawc hlowc hraw4
    hlow4 (fun k hk ↦ hA _ (hothc k hk).1 (hothc k hk).2)
    (fun k hk ↦ hA _ (hoth4 k hk).1 (hoth4 k hk).2) hW0
  -- the three factors
  have hD4 : splitDet P 4 ≠ 0 := splitDet_ne_zero_of_irrFull hirr hMA hvars (by decide)
  have hWL2 : psi I (lowerW (evalP P) (faceMap 0 j) L2) ≠ 0 := by
    rw [← hL2, lowerW_eq_rename_splitDet hMA L2 4, Ne, psi_eq_zero_iff, mem_span_iff_dvd]
    intro hd
    exact hC ((vars_subset_slotsIn (faceMap_injective L2) h7 hD4
      (fun t ht ↦ Finset.mem_erase.mpr
        ⟨fun e ↦ by subst e; exact notMem_vars_splitDet_seven hMA 4 ht,
          Finset.mem_erase.mpr ⟨fun e ↦ by subst e; exact notMem_vars_splitDet_self hMA 4 ht,
            mem_univ _⟩⟩)
      hd).trans hCface)
  have hpqsub : ∀ (p q : Fin 11), (univ.filter (fun t ↦ t ≠ j ∧ t ≠ 7 ∧ faceMap 0 t ≠ p ∧
        faceMap 0 t ≠ q) ⊆ F₁ ∨ univ.filter (fun t ↦ t ≠ j ∧ t ≠ 7 ∧ faceMap 0 t ≠ p ∧
        faceMap 0 t ≠ q) ⊆ F₂) →
      ¬ h.vars ⊆ univ.filter fun t ↦ faceMap 0 t ≠ p ∧ faceMap 0 t ≠ q := by
    intro p q hX hs
    refine notsub _ hX fun t ht ↦ ?_
    have := Finset.mem_filter.mp (hs ht)
    exact Finset.mem_filter.mpr ⟨mem_univ _, fun e ↦ hjv (e ▸ ht), fun e ↦ h7 (e ▸ ht),
      this.2.1, this.2.2⟩
  have hE7 := e7_ne_zero hirr hMA hvars hpr h7 k4 k₁ k₂ s₁ s₂ hS h12 h14 h24 hraw hpq_raw
    hpq₁₂ hpq₂₁ hfree₁ hfree₂ (hA _ (hoth4 k₁ h14).1 (hoth4 k₁ h14).2)
    (hA _ (hoth4 k₂ h24).1 (hoth4 k₂ h24).2) hE2₁ hE2₂ (notsub _ hface₁) (notsub _ hface₂)
    (hpqsub _ _ hpqF₁) (hpqsub _ _ hpqF₂)
  -- `A₁₂₃` and `B₁₂₃` are not both divisible by `hh`
  have hAB : ¬ (lowerA (evalP P) 0 ∈ I ∧ lowerB (evalP P) 0 ∈ I) := by
    rintro ⟨hA1, hB1⟩
    rw [mem_span_iff_dvd, lowerA_eq_rename hMA] at hA1
    rw [mem_span_iff_dvd, lowerB_eq_rename hMA] at hB1
    have hhA := dvd_of_rename_dvd_rename (faceMap_injective 0) hA1
    have hhB := dvd_of_rename_dvd_rename (faceMap_injective 0) hB1
    have hhP : h ∣ P := by
      rw [eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)]
      exact dvd_add (dvd_mul_of_dvd_left hhA _) hhB
    rcases hirr.dvd_iff.mp hhP with hu | hass
    · exact hirrh.not_isUnit hu
    · have hPh : P ∣ splitDet P j := hass.dvd.trans hdvd
      exact notMem_vars_splitDet_seven hMA j (vars_subset_of_dvd hDj hPh h7P)
  have hN := n_ne_zero hirr hMA hvars h7 ic w₅ w₆ σ₅ σ₆ ρ hρ hAB hxc hw₅ hw₆ hrawE hxw₅ hxw₆
    hw₅₆ hw₆₅ hσ₅7 hσ₆7 hσ₅ hσ₆ (hA _ (hothc 1 (by decide)).1 (hothc 1 (by decide)).2)
    (hA _ (hothc 2 (by decide)).1 (hothc 2 (by decide)).2) (notsub _ hface₅) (notsub _ hface₆)
    hρraw (fun hs ↦ hPi (hs.trans hPiface)) hE3
  exact mul_ne_zero (mul_ne_zero hE7 (pow_ne_zero 2 hN)) hWL2 hkey

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceLemmaAux

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial FaceLemmaAux
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open O2Thm5Statement

variable {K : Type*} [Field K]

/-- **The face lemma** (Theorem 1 of `o2-split-determinant-factorization.md` in the exact form of
`FaceLemmaProp`; Theorem A of draft 1 of the round `o2-face-lemma-exact-20261129`), over every
field of characteristic zero. -/
theorem faceLemma [CharZero K] : FaceLemmaProp K := by
  intro P hirr hMA hvars hGA hE14 hE24 hE3 j hj h hirrh hdvd
  by_contra hcon
  push Not at hcon
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl
  · -- `j = 4`: the pair `(12, 123)`, upper cube `up-3`
    have hS := fun S hS ↦ hcon S hS
    exact face_pair (ρ := ![3, 6, 8, 4, 0, 7, 9, 10]) hirr hMA hvars hGA hE3 4 2 1 0 1 2 1 1 7 9
      5 5 {0, 1, 2} {3, 5, 6} {0, 1, 3, 5} {0, 2, 3, 6}
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hE14 hE14
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hirrh hdvd
      (hS _ (by decide)) (hS _ (by decide)) (hS _ (by decide)) (hS _ (by decide))
  · -- `j = 5`: the pair `(13, 123)`, upper cube `up-2`
    have hS := fun S hS ↦ hcon S hS
    exact face_pair (ρ := ![2, 5, 8, 4, 0, 7, 10, 1]) hirr hMA hvars hGA hE3 5 1 2 1 0 2 1 2 7 10
      5 6 {0, 1, 3} {2, 4, 6} {0, 1, 2, 4} {0, 2, 3, 6}
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hE14 hE24
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hirrh hdvd
      (hS _ (by decide)) (hS _ (by decide)) (hS _ (by decide)) (hS _ (by decide))
  · -- `j = 6`: the pair `(23, 123)`, upper cube `up-1`
    have hS := fun S hS ↦ hcon S hS
    exact face_pair (ρ := ![1, 5, 6, 4, 0, 9, 10, 2]) hirr hMA hvars hGA hE3 6 0 3 2 0 1 2 2 9 10
      6 6 {0, 2, 3} {1, 4, 5} {0, 1, 2, 4} {0, 1, 3, 5}
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hE24 hE24
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hirrh hdvd
      (hS _ (by decide)) (hS _ (by decide)) (hS _ (by decide)) (hS _ (by decide))

end IntegrableSystems.CubeType.O2DirectPhase3
