/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotComposedRatios
public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotPoleTools
public import Mathlib.Algebra.MvPolynomial.Nilpotent

/-!
# Private-coordinate factors of a separated composed ratio

The divisor step in the reviewed zero/pole argument, dossier Lemma 10.3.
A prime factor depending on a private coordinate must come from its
one-coordinate factor, unless it cancels against the denominator.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotPrivateFactors

open Function Finset MvPolynomial O2Direct RationalSupport
open OneSlotSeparatedProducts OneSlotCocycle

noncomputable section

variable {K : Type*} [Field K] {σ : Type*} [DecidableEq σ]

theorem pderivFrac_prod_zero {ι : Type*} (s : Finset ι) (f : ι → RatF σ K) (t : σ)
    (hf : ∀ i ∈ s, pderivFrac t (f i) = 0) : pderivFrac t (∏ i ∈ s, f i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty, pderivFrac_one]
  | @insert i s hi ih =>
    rw [prod_insert hi, pderivFrac_mul, hf i (mem_insert_self i s),
      ih (fun j hj ↦ hf j (mem_insert_of_mem hj)), zero_mul, mul_zero, add_zero]

/-- Split a nonzero separated product into its private coordinate and the omitted coordinates. -/
theorem separated_strip [Fintype σ] {r : RatF σ K} (hr : r ≠ 0) (hs : Separated r) (t : σ) :
    ∃ u : RatF (Fin 1) K, ∃ v : RatF σ K, u ≠ 0 ∧ v ≠ 0 ∧
      r = single t u * v ∧ pderivFrac t v = 0 := by
  obtain ⟨f, hf⟩ := hs
  let v := ∏ i ∈ univ.erase t, single i (f i)
  have he : r = single t (f t) * v := by
    rw [hf, ← mul_prod_erase univ (fun i ↦ single i (f i)) (mem_univ t)]
  have hn : single t (f t) * v ≠ 0 := he ▸ hr
  have hu : f t ≠ 0 := by intro hz; exact (left_ne_zero_of_mul hn) (by simp [hz])
  refine ⟨f t, v, hu, right_ne_zero_of_mul hn, he, ?_⟩
  exact pderivFrac_prod_zero _ _ t (fun i hi ↦ pderivFrac_single_omitted
    (Ne.symm (mem_erase.mp hi).1) (f i))

/-- Clear a separated ratio with a private-coordinate-free multiplier, preserving the omitted support. -/
theorem private_clearing [Fintype σ] [CharZero K] {F G : MvPolynomial σ K}
    (hF : F ≠ 0) (hG : G ≠ 0) {H : RatF σ K} (hH : H ≠ 0) {t : σ}
    (hHt : pderivFrac t H = 0) (hs : Separated (toRat F / toRat G * H)) :
    ∃ N D : MvPolynomial σ K, ∃ n d : MvPolynomial (Fin 1) K,
      N ≠ 0 ∧ D ≠ 0 ∧ n ≠ 0 ∧ d ≠ 0 ∧ t ∉ N.vars ∧ t ∉ D.vars ∧
        F * D * rename (fun _ : Fin 1 ↦ t) d = G * N * rename (fun _ : Fin 1 ↦ t) n := by
  have hFr := toRat_ne_zero_iff.mpr hF
  have hGr := toRat_ne_zero_iff.mpr hG
  obtain ⟨u, v, hu, hv, he, hvt⟩ := separated_strip (mul_ne_zero (div_ne_zero hFr hGr) hH) hs t
  let w := v / H
  have hw : w ≠ 0 := div_ne_zero hv hH
  have hwt : pderivFrac t w = 0 := by simp [w, pderivFrac_div, hvt, hHt]
  obtain ⟨N, D, hD, _, hNv, hDv, hwrep⟩ :=
    exists_vars_subset_of_pderivFrac_eq_zero (S := univ.erase t) (f := w) (by
      intro i hi
      have hit : i = t := by simpa using hi
      simpa [hit] using hwt)
  have hN : N ≠ 0 := by intro hz; exact hw (by simp [hwrep, hz])
  obtain ⟨n, d, hd', hurep⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin 1) K) u
  have hd : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd'
  have hurep : u = toRat n / toRat d := hurep.symm
  have hn : n ≠ 0 := by intro hz; exact hu (by simp [hurep, hz])
  have hnd : rename (fun _ : Fin 1 ↦ t) d ≠ 0 := by
    intro hz
    exact hd (rename_injective _ (fun _ _ _ ↦ Subsingleton.elim _ _) (by simpa using hz))
  have hr : toRat F / toRat G = single t u * w := by
    have h := congrArg (fun z ↦ z / H) he
    simpa [w, mul_div_assoc, hH] using h
  rw [hurep, hwrep, map_div₀, single, ratRename_toRat, ratRename_toRat] at hr
  change toRat F / toRat G =
    (toRat (rename (fun _ : Fin 1 ↦ t) n) / toRat (rename (fun _ : Fin 1 ↦ t) d)) *
    (toRat N / toRat D) at hr
  have hDr := toRat_ne_zero_iff.mpr hD
  have hndr := toRat_ne_zero_iff.mpr hnd
  refine ⟨N, D, n, d, hN, hD, hn, hd, ?_, ?_, ?_⟩
  · exact fun h ↦ (mem_erase.mp (hNv h)).1 rfl
  · exact fun h ↦ (mem_erase.mp (hDv h)).1 rfl
  · apply toRat_injective
    simp only [map_mul]
    change toRat F * toRat D * toRat (rename (fun _ : Fin 1 ↦ t) d) =
      toRat G * toRat N * toRat (rename (fun _ : Fin 1 ↦ t) n)
    field_simp [hGr, hDr, hndr] at hr
    linear_combination hr

/-- A private prime factor which does not cancel against the denominator is one-coordinate. -/
theorem private_prime_vars [Fintype σ] [CharZero K] {F G : MvPolynomial σ K}
    (hF : F ≠ 0) (hG : G ≠ 0) {H : RatF σ K} (hH : H ≠ 0) {t : σ}
    (hHt : pderivFrac t H = 0) (hs : Separated (toRat F / toRat G * H))
    {p : MvPolynomial σ K} (hp : Irreducible p) (hpt : t ∈ p.vars)
    (hpF : p ∣ F) (hpG : ¬ p ∣ G) : p.vars ⊆ {t} := by
  obtain ⟨N, D, n, d, hN, _, hn, _, hNt, _, he⟩ := private_clearing hF hG hH hHt hs
  have hright : p ∣ G * N * rename (fun _ : Fin 1 ↦ t) n := by
    rw [← he]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpF D) _
  have hpn : p ∣ rename (fun _ : Fin 1 ↦ t) n := by
    rcases hp.prime.dvd_mul.mp hright with hGN | hpn
    · rcases hp.prime.dvd_mul.mp hGN with hG' | hN'
      · exact (hpG hG').elim
      · exact (hNt (FaceLemmaAux.vars_subset_of_dvd hN hN' hpt)).elim
    · exact hpn
  have hnn : rename (fun _ : Fin 1 ↦ t) n ≠ 0 := by
    intro hz
    exact hn (rename_injective _ (fun _ _ _ ↦ Subsingleton.elim _ _) (by simpa using hz))
  intro i hi
  have hv := FaceLemmaAux.vars_subset_of_dvd hnn hpn hi
  obtain ⟨_, _, heq⟩ := mem_image.mp (vars_rename (fun _ : Fin 1 ↦ t) n hv)
  exact mem_singleton.mpr heq.symm

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotPrivateFactors
