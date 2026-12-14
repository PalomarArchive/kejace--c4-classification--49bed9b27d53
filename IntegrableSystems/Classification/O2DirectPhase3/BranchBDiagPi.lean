/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.BranchBDiagC

/-!
# O2 Direct-Proof Phase 3 — `BranchBDiagPi`: the type-Π transfers of Theorem 9.1 (affine maps)

Lane P12 (`docs/conjectures/o2-direct-phase3.md` §9.2, Theorem 9.1). For an invertible **affine**
Möbius map `g` (`g.2.2.1 = 0`) and an irreducible, multi-affine, full-support, generically agreeing
`P` over an infinite field:

* `diag_P6_C4`: `h_g(4,5) ∣ D₆ → h_g(1,2) ∣ D₄` (slice `x₁₃ = g(x₁₂)`);
* `diag_P5_C4`: `h_g(4,6) ∣ D₅ → h_g(1,2) ∣ D₄` (slice `x₂₃ = g(x₁₂)`);
* `diag_P4_C4`: `h_g(5,6) ∣ D₄ → h_g(1,2) ∣ D₄` (slice `x₂₃ = g(x₁₃)`);
* `diagTriple_of_diagFactorAff`: **Theorem 9.1 for affine `g`**: a diagonal factor with an affine
  Möbius map gives the diagonal triple with the same map.

In the Π cases the upper cube `u` carrying the root has the diagonal pair `(a, g(a))` in its slots
`1, 2`, so the discriminant `Δ₄₇` there is `D₄` on `X₂ = g(X₁)` (`bd_del_base`); if the slice does
not kill `D₄`, the transfer step `transfer_core'` gives a contradiction. This replaces the
`W^♭ = 0` / `(Irr)` argument of the dossier by a direct one.

Dependency discipline: ZERO import of `CubeTypeO2MainProof*`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob*`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open ParityPencil

noncomputable section

variable {K : Type*} [Field K]

section Transfer

variable [Infinite K] {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
  (hvars : P.vars = Finset.univ) (hMA : PolyMA P) (hGA : GenericAgree (evalP P))
include hirr hvars hMA hGA

/-- **(Π6) ⟹ (C4)** on the slice `x₁₃ = l x₁₂ + m`. -/
theorem bd_P6_C4_sl {l m : K} (hl : l ≠ 0) (h6 : bdSl 4 5 l m (splitDet P 6) = 0) :
    bdSl 1 2 l m (splitDet P 4) = 0 := by
  obtain ⟨n, d, hnd, hn, hd, hX⟩ := bd_slice_cross hirr hvars hMA hGA (cu := 5) (cv := 6) l m
    (ℓd := 0) (u := 4) (v := 5) (j := 6) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) h6
  by_contra hne
  have hmov : RMob 8 (bdRn P 5 6 l m 3) (bdRd P 5 6 l m 3) :=
    bd_gen_mob hirr hMA hvars (ℓ := 3) (by decide) (s := 4) (by decide) (by decide)
  have m26 : RMob 10 (bdRn P 5 6 l m 2) (bdRd P 5 6 l m 2) :=
    bd_one_mob hirr hMA hvars hl (ℓ := 2) (v := 4) (by decide) (by decide) (by decide) 2
      (by decide) (s := 6) (by decide) (by decide) (by decide)
  have m22 : RMob 3 (bdRn P 5 6 l m 2) (bdRd P 5 6 l m 2) :=
    bd_one_mob hirr hMA hvars hl (ℓ := 2) (v := 4) (by decide) (by decide) (by decide) 2
      (by decide) (s := 2) (by decide) (by decide) (by decide)
  have m16 : RMob 9 (bdRn P 5 6 l m 1) (bdRd P 5 6 l m 1) :=
    bd_gen_mob hirr hMA hvars (ℓ := 1) (by decide) (s := 6) (by decide) (by decide)
  have m12 : RMob 2 (bdRn P 5 6 l m 1) (bdRd P 5 6 l m 1) :=
    bd_gen_mob hirr hMA hvars (ℓ := 1) (by decide) (s := 2) (by decide) (by decide)
  have r : ∀ c : Fin 11, c ≠ 6 → RMob c (bdXi 5 6 l m c) (1 : MvPolynomial (Fin 11) K) :=
    fun c hc ↦ bd_raw_mob hc
  have tab := bd_tab hMA 5 6 l m 0 hn hd
  have hΔ := bd_del_base hMA (f := ![1, 5, 6, 7, 0, 9, 10, 2]) (r0 := 1) (cu := 5) (r3 := 7)
    (by decide) rfl rfl rfl (by simp [rrUN, bdXi]) (by simp [rrUN, bdXi]) (by simp [rrUN, bdXi])
    (by simp [rrUN, bdXi]) (by simp [rrUD]) (by simp [rrUD]) (by simp [rrUD]) (by simp [rrUD])
    (.cons 6 10 (by decide) m26 (by decide) (by decide) <|
      .cons 5 9 (by decide) m16 (by decide) (by decide) .nil) (fun j _ ↦ tab 0 j) hne
  refine transfer_core' hirr hMA hvars hX (i₀ := 0) (i₁ := 3) (k₀ := 4) (s₁ := 6) (by decide)
    (by decide) (c := 8) (tab 0) (tab 3) (by decide) (by decide) hnd hΔ
    (J₁ := insert 5 (insert 4 (insert 3 (insert 2 (insert 1 (insert 0 ∅)))))) (by decide) ?_ hmov
  exact .cons 5 3 (by decide) m22 (by decide) <| .cons 4 2 (by decide) m12 (by decide) <|
    .cons 3 10 (by decide) (r 10 (by decide)) (by decide) <|
    .cons 2 9 (by decide) (r 9 (by decide)) (by decide) <|
    .cons 1 7 (by decide) (r 7 (by decide)) (by decide) <|
    .cons 0 4 (by decide) (r 4 (by decide)) (by decide) .nil

/-- **(Π5) ⟹ (C4)** on the slice `x₂₃ = l x₁₂ + m`. -/
theorem bd_P5_C4_sl {l m : K} (hl : l ≠ 0) (h5 : bdSl 4 6 l m (splitDet P 5) = 0) :
    bdSl 1 2 l m (splitDet P 4) = 0 := by
  obtain ⟨n, d, hnd, hn, hd, hX⟩ := bd_slice_cross hirr hvars hMA hGA (cu := 5) (cv := 8) l m
    (ℓd := 0) (u := 4) (v := 6) (j := 5) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) h5
  by_contra hne
  have hmov : RMob 6 (bdRn P 5 8 l m 2) (bdRd P 5 8 l m 2) :=
    bd_gen_mob hirr hMA hvars (ℓ := 2) (by decide) (s := 4) (by decide) (by decide)
  have m36 : RMob 10 (bdRn P 5 8 l m 3) (bdRd P 5 8 l m 3) :=
    bd_one_mob hirr hMA hvars hl (ℓ := 3) (v := 4) (by decide) (by decide) (by decide) 1
      (by decide) (s := 6) (by decide) (by decide) (by decide)
  have m32 : RMob 3 (bdRn P 5 8 l m 3) (bdRd P 5 8 l m 3) :=
    bd_one_mob hirr hMA hvars hl (ℓ := 3) (v := 4) (by decide) (by decide) (by decide) 1
      (by decide) (s := 2) (by decide) (by decide) (by decide)
  have m15 : RMob 7 (bdRn P 5 8 l m 1) (bdRd P 5 8 l m 1) :=
    bd_gen_mob hirr hMA hvars (ℓ := 1) (by decide) (s := 5) (by decide) (by decide)
  have m11 : RMob 1 (bdRn P 5 8 l m 1) (bdRd P 5 8 l m 1) :=
    bd_gen_mob hirr hMA hvars (ℓ := 1) (by decide) (s := 1) (by decide) (by decide)
  have r : ∀ c : Fin 11, c ≠ 8 → RMob c (bdXi 5 8 l m c) (1 : MvPolynomial (Fin 11) K) :=
    fun c hc ↦ bd_raw_mob hc
  have tab := bd_tab hMA 5 8 l m 0 hn hd
  have hΔ := bd_del_base hMA (f := ![2, 5, 8, 9, 0, 7, 10, 1]) (r0 := 2) (cu := 5) (r3 := 9)
    (by decide) rfl rfl rfl (by simp [rrUN, bdXi]) (by simp [rrUN, bdXi]) (by simp [rrUN, bdXi])
    (by simp [rrUN, bdXi]) (by simp [rrUD]) (by simp [rrUD]) (by simp [rrUD]) (by simp [rrUD])
    (.cons 6 10 (by decide) m36 (by decide) (by decide) <|
      .cons 5 7 (by decide) m15 (by decide) (by decide) .nil) (fun j _ ↦ tab 1 j) hne
  refine transfer_core' hirr hMA hvars hX (i₀ := 1) (i₁ := 3) (k₀ := 4) (s₁ := 5) (by decide)
    (by decide) (c := 6) (tab 1) (tab 3) (by decide) (by decide) hnd hΔ
    (J₁ := insert 6 (insert 4 (insert 3 (insert 2 (insert 1 (insert 0 ∅)))))) (by decide) ?_ hmov
  exact .cons 6 3 (by decide) m32 (by decide) <| .cons 4 1 (by decide) m11 (by decide) <|
    .cons 3 10 (by decide) (r 10 (by decide)) (by decide) <|
    .cons 2 9 (by decide) (r 9 (by decide)) (by decide) <|
    .cons 1 7 (by decide) (r 7 (by decide)) (by decide) <|
    .cons 0 4 (by decide) (r 4 (by decide)) (by decide) .nil

/-- **(Π4) ⟹ (C4)** on the slice `x₂₃ = l x₁₃ + m`. -/
theorem bd_P4_C4_sl {l m : K} (hl : l ≠ 0) (h4 : bdSl 5 6 l m (splitDet P 4) = 0) :
    bdSl 1 2 l m (splitDet P 4) = 0 := by
  obtain ⟨n, d, hnd, hn, hd, hX⟩ := bd_slice_cross hirr hvars hMA hGA (cu := 6) (cv := 8) l m
    (ℓd := 0) (u := 5) (v := 6) (j := 4) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) h4
  by_contra hne
  have hmov : RMob 5 (bdRn P 6 8 l m 1) (bdRd P 6 8 l m 1) :=
    bd_gen_mob hirr hMA hvars (ℓ := 1) (by decide) (s := 4) (by decide) (by decide)
  have m35 : RMob 9 (bdRn P 6 8 l m 3) (bdRd P 6 8 l m 3) :=
    bd_one_mob hirr hMA hvars hl (ℓ := 3) (v := 4) (by decide) (by decide) (by decide) 1
      (by decide) (s := 5) (by decide) (by decide) (by decide)
  have m31 : RMob 2 (bdRn P 6 8 l m 3) (bdRd P 6 8 l m 3) :=
    bd_one_mob hirr hMA hvars hl (ℓ := 3) (v := 4) (by decide) (by decide) (by decide) 1
      (by decide) (s := 1) (by decide) (by decide) (by decide)
  have m25 : RMob 7 (bdRn P 6 8 l m 2) (bdRd P 6 8 l m 2) :=
    bd_gen_mob hirr hMA hvars (ℓ := 2) (by decide) (s := 5) (by decide) (by decide)
  have m21 : RMob 1 (bdRn P 6 8 l m 2) (bdRd P 6 8 l m 2) :=
    bd_gen_mob hirr hMA hvars (ℓ := 2) (by decide) (s := 1) (by decide) (by decide)
  have r : ∀ c : Fin 11, c ≠ 8 → RMob c (bdXi 6 8 l m c) (1 : MvPolynomial (Fin 11) K) :=
    fun c hc ↦ bd_raw_mob hc
  have tab := bd_tab hMA 6 8 l m 0 hn hd
  have hΔ := bd_del_base hMA (f := ![3, 6, 8, 10, 0, 7, 9, 1]) (r0 := 3) (cu := 6) (r3 := 10)
    (by decide) rfl rfl rfl (by simp [rrUN, bdXi]) (by simp [rrUN, bdXi]) (by simp [rrUN, bdXi])
    (by simp [rrUN, bdXi]) (by simp [rrUD]) (by simp [rrUD]) (by simp [rrUD]) (by simp [rrUD])
    (.cons 6 9 (by decide) m35 (by decide) (by decide) <|
      .cons 5 7 (by decide) m25 (by decide) (by decide) .nil) (fun j _ ↦ tab 2 j) hne
  refine transfer_core' hirr hMA hvars hX (i₀ := 2) (i₁ := 3) (k₀ := 4) (s₁ := 4) (by decide)
    (by decide) (c := 5) (tab 2) (tab 3) (by decide) (by decide) hnd hΔ
    (J₁ := insert 6 (insert 5 (insert 3 (insert 2 (insert 1 (insert 0 ∅)))))) (by decide) ?_ hmov
  exact .cons 6 2 (by decide) m31 (by decide) <| .cons 5 1 (by decide) m21 (by decide) <|
    .cons 3 10 (by decide) (r 10 (by decide)) (by decide) <|
    .cons 2 9 (by decide) (r 9 (by decide)) (by decide) <|
    .cons 1 7 (by decide) (r 7 (by decide)) (by decide) <|
    .cons 0 4 (by decide) (r 4 (by decide)) (by decide) .nil

end Transfer

/-! ## The divisibility form and Theorem 9.1 for affine maps -/

section Dvd

variable [Infinite K] {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
  (hvars : P.vars = Finset.univ) (hMA : PolyMA P) (hGA : GenericAgree (evalP P))
  {g : K × K × K × K} (hg : gdet g ≠ 0) (hr : g.2.2.1 = 0)
include hirr hvars hMA hGA hg hr

theorem diag_P6_C4 (h : mobGraph g 4 5 ∣ splitDet P 6) : mobGraph g 1 2 ∣ splitDet P 4 := by
  rw [mobGraph_dvd_iff_bdSl hg hr (by decide)] at h ⊢
  exact bd_P6_C4_sl hirr hvars hMA hGA
    (div_ne_zero (affine_p_ne_zero hg hr) (affine_s_ne_zero hg hr)) h

theorem diag_P5_C4 (h : mobGraph g 4 6 ∣ splitDet P 5) : mobGraph g 1 2 ∣ splitDet P 4 := by
  rw [mobGraph_dvd_iff_bdSl hg hr (by decide)] at h ⊢
  exact bd_P5_C4_sl hirr hvars hMA hGA
    (div_ne_zero (affine_p_ne_zero hg hr) (affine_s_ne_zero hg hr)) h

theorem diag_P4_C4 (h : mobGraph g 5 6 ∣ splitDet P 4) : mobGraph g 1 2 ∣ splitDet P 4 := by
  rw [mobGraph_dvd_iff_bdSl hg hr (by decide)] at h ⊢
  exact bd_P4_C4_sl hirr hvars hMA hGA
    (div_ne_zero (affine_p_ne_zero hg hr) (affine_s_ne_zero hg hr)) h

/-- **Theorem 9.1 for one affine map**: any of the six diagonal divisibilities gives (C4), (C5), (C6). -/
theorem diag_transfer_affine
    (h : mobGraph g 1 2 ∣ splitDet P 4 ∨ mobGraph g 1 3 ∣ splitDet P 5 ∨
      mobGraph g 2 3 ∣ splitDet P 6 ∨ mobGraph g 5 6 ∣ splitDet P 4 ∨
      mobGraph g 4 6 ∣ splitDet P 5 ∨ mobGraph g 4 5 ∣ splitDet P 6) :
    mobGraph g 1 2 ∣ splitDet P 4 ∧ mobGraph g 1 3 ∣ splitDet P 5 ∧
      mobGraph g 2 3 ∣ splitDet P 6 := by
  have h4 : mobGraph g 1 2 ∣ splitDet P 4 := by
    rcases h with h | h | h | h | h | h
    · exact h
    · exact diag_C5_C4 hirr hvars hMA hGA hg hr h
    · exact diag_C6_C4 hirr hvars hMA hGA hg hr h
    · exact diag_P4_C4 hirr hvars hMA hGA hg hr h
    · exact diag_P5_C4 hirr hvars hMA hGA hg hr h
    · exact diag_P6_C4 hirr hvars hMA hGA hg hr h
  exact ⟨h4, diag_C4_C5 hirr hvars hMA hGA hg hr h4, diag_C4_C6 hirr hvars hMA hGA hg hr h4⟩

end Dvd

/-- A **diagonal factor with an affine map** (`g.2.2.1 = 0`). -/
def DiagFactorAff (P : MvPolynomial (Fin 8) K) : Prop :=
  ∃ g : K × K × K × K, gdet g ≠ 0 ∧ g.2.2.1 = 0 ∧
    (mobGraph g 1 2 ∣ splitDet P 4 ∨ mobGraph g 1 3 ∣ splitDet P 5 ∨ mobGraph g 2 3 ∣ splitDet P 6 ∨
      mobGraph g 5 6 ∣ splitDet P 4 ∨ mobGraph g 4 6 ∣ splitDet P 5 ∨ mobGraph g 4 5 ∣ splitDet P 6)

/-- **Theorem 9.1 (transfer) for affine Möbius maps**, kernel-checked: an irreducible, full-support,
generically agreeing rule with a diagonal factor of an affine map has the diagonal triple. -/
theorem diagTriple_of_diagFactorAff [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (h : DiagFactorAff P) : DiagTriple P := by
  obtain ⟨g, hg, hr, hd⟩ := h
  obtain ⟨h4, h5, h6⟩ := diag_transfer_affine hirr hvars hMA hGA hg hr hd
  exact ⟨g, hg, h4, h5, h6⟩

end

end IntegrableSystems.CubeType.O2DirectPhase3
