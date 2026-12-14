/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.BranchBDiagSlice

/-!
# O2 Direct-Proof Phase 3 — `BranchBDiagC`: the type-C transfers of Theorem 9.1 (affine maps)

Lane P12 (`docs/conjectures/o2-direct-phase3.md` §9.2, Theorem 9.1). For an invertible **affine**
Möbius map `g` (`g.2.2.1 = 0`) and an irreducible, multi-affine, full-support, generically agreeing
`P` over an infinite field:

* `diag_C6_C4`: `h_g(2,3) ∣ D₆ → h_g(1,2) ∣ D₄` (slice `x₃ = g(x₂)`);
* `diag_C4_C6`: `h_g(1,2) ∣ D₄ → h_g(2,3) ∣ D₆` (same slice);
* `diag_C5_C4`: `h_g(1,3) ∣ D₅ → h_g(1,2) ∣ D₄` (slice `x₃ = g(x₁)`);
* `diag_C4_C5`: `h_g(1,2) ∣ D₄ → h_g(1,3) ∣ D₅` (same slice).

Each is one application of `transfer_core`: the upper vector of the cube carrying the root is
nonzero by (Δ)(i), and the lower pair that moves in the eliminated coordinate is degenerate by
(Δ)(ii), which is the claimed divisibility.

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

/-- **(C6) ⟹ (C4)** on the slice `x₃ = l x₂ + m`. -/
theorem bd_C6_C4_sl {l m : K} (hl : l ≠ 0) (h6 : bdSl 2 3 l m (splitDet P 6) = 0) :
    bdSl 1 2 l m (splitDet P 4) = 0 := by
  obtain ⟨n, d, hnd, hn, hd, hX⟩ := bd_slice_cross hirr hvars hMA hGA (cu := 2) (cv := 3) l m
    (ℓd := 0) (u := 2) (v := 3) (j := 6) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) h6
  by_contra hne
  have hmov : RMob 8 (bdRn P 2 3 l m 3) (bdRd P 2 3 l m 3) :=
    bd_target_mob hMA (ℓ := 3) (u := 1) (v := 2) (j := 4) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hne
  have m24 : RMob 6 (bdRn P 2 3 l m 2) (bdRd P 2 3 l m 2) :=
    bd_one_mob hirr hMA hvars hl (ℓ := 2) (v := 2) (by decide) (by decide) (by decide) 5
      (by decide) (s := 4) (by decide) (by decide) (by decide)
  have m26 : RMob 10 (bdRn P 2 3 l m 2) (bdRd P 2 3 l m 2) :=
    bd_one_mob hirr hMA hvars hl (ℓ := 2) (v := 2) (by decide) (by decide) (by decide) 5
      (by decide) (s := 6) (by decide) (by decide) (by decide)
  have m14 : RMob 5 (bdRn P 2 3 l m 1) (bdRd P 2 3 l m 1) :=
    bd_gen_mob hirr hMA hvars (ℓ := 1) (by decide) (s := 4) (by decide) (by decide)
  have m16 : RMob 9 (bdRn P 2 3 l m 1) (bdRd P 2 3 l m 1) :=
    bd_gen_mob hirr hMA hvars (ℓ := 1) (by decide) (s := 6) (by decide) (by decide)
  have r : ∀ c : Fin 11, c ≠ 3 → RMob c (bdXi 2 3 l m c) (1 : MvPolynomial (Fin 11) K) :=
    fun c hc ↦ bd_raw_mob hc
  have tab := bd_tab hMA 2 3 l m 0 hn hd
  refine transfer_core hirr hMA hvars hX (i₀ := 0) (i₁ := 3) (k₀ := 4) (s₁ := 6) (by decide)
    (by decide) (c := 8) (tab 0) (tab 3) (by decide) (by decide) ?_
    (J₀ := insert 6 (insert 5 (insert 3 (insert 2 (insert 1 (insert 0 ∅))))))
    (J₁ := insert 5 (insert 4 (insert 3 (insert 2 (insert 1 (insert 0 ∅)))))) (by decide)
    (by decide) ?_ ?_ hmov
  · exact hnd
  · exact .cons 6 10 (by decide) m26 (by decide) <| .cons 5 9 (by decide) m16 (by decide) <|
      .cons 3 7 (by decide) (r 7 (by decide)) (by decide) <|
      .cons 2 6 (by decide) (r 6 (by decide)) (by decide) <|
      .cons 1 5 (by decide) (r 5 (by decide)) (by decide) <|
      .cons 0 1 (by decide) (r 1 (by decide)) (by decide) .nil
  · exact .cons 5 6 (by decide) m24 (by decide) <| .cons 4 5 (by decide) m14 (by decide) <|
      .cons 3 10 (by decide) (r 10 (by decide)) (by decide) <|
      .cons 2 9 (by decide) (r 9 (by decide)) (by decide) <|
      .cons 1 7 (by decide) (r 7 (by decide)) (by decide) <|
      .cons 0 4 (by decide) (r 4 (by decide)) (by decide) .nil

/-- **(C4) ⟹ (C6)** on the slice `x₃ = l x₂ + m`. -/
theorem bd_C4_C6_sl {l m : K} (hl : l ≠ 0) (h4 : bdSl 1 2 l m (splitDet P 4) = 0) :
    bdSl 2 3 l m (splitDet P 6) = 0 := by
  obtain ⟨n, d, hnd, hn, hd, hX⟩ := bd_slice_cross hirr hvars hMA hGA (cu := 2) (cv := 3) l m
    (ℓd := 3) (u := 1) (v := 2) (j := 4) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) h4
  by_contra hne
  have hmov : RMob 8 (bdRn P 2 3 l m 0) (bdRd P 2 3 l m 0) :=
    bd_target_mob hMA (ℓ := 0) (u := 2) (v := 3) (j := 6) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hne
  have m24 : RMob 6 (bdRn P 2 3 l m 2) (bdRd P 2 3 l m 2) :=
    bd_one_mob hirr hMA hvars hl (ℓ := 2) (v := 2) (by decide) (by decide) (by decide) 5
      (by decide) (s := 4) (by decide) (by decide) (by decide)
  have m26 : RMob 10 (bdRn P 2 3 l m 2) (bdRd P 2 3 l m 2) :=
    bd_one_mob hirr hMA hvars hl (ℓ := 2) (v := 2) (by decide) (by decide) (by decide) 5
      (by decide) (s := 6) (by decide) (by decide) (by decide)
  have m14 : RMob 5 (bdRn P 2 3 l m 1) (bdRd P 2 3 l m 1) :=
    bd_gen_mob hirr hMA hvars (ℓ := 1) (by decide) (s := 4) (by decide) (by decide)
  have m16 : RMob 9 (bdRn P 2 3 l m 1) (bdRd P 2 3 l m 1) :=
    bd_gen_mob hirr hMA hvars (ℓ := 1) (by decide) (s := 6) (by decide) (by decide)
  have r : ∀ c : Fin 11, c ≠ 3 → RMob c (bdXi 2 3 l m c) (1 : MvPolynomial (Fin 11) K) :=
    fun c hc ↦ bd_raw_mob hc
  have tab := bd_tab hMA 2 3 l m 3 hn hd
  refine transfer_core hirr hMA hvars hX (i₀ := 3) (i₁ := 0) (k₀ := 6) (s₁ := 4) (by decide)
    (by decide) (c := 8) (tab 3) (tab 0) (by decide) (by decide) ?_
    (J₀ := insert 5 (insert 4 (insert 3 (insert 2 (insert 1 (insert 0 ∅))))))
    (J₁ := insert 6 (insert 5 (insert 3 (insert 2 (insert 1 (insert 0 ∅)))))) (by decide)
    (by decide) ?_ ?_ hmov
  · exact hnd
  · exact .cons 5 6 (by decide) m24 (by decide) <| .cons 4 5 (by decide) m14 (by decide) <|
      .cons 3 10 (by decide) (r 10 (by decide)) (by decide) <|
      .cons 2 9 (by decide) (r 9 (by decide)) (by decide) <|
      .cons 1 7 (by decide) (r 7 (by decide)) (by decide) <|
      .cons 0 4 (by decide) (r 4 (by decide)) (by decide) .nil
  · exact .cons 6 10 (by decide) m26 (by decide) <| .cons 5 9 (by decide) m16 (by decide) <|
      .cons 3 7 (by decide) (r 7 (by decide)) (by decide) <|
      .cons 2 6 (by decide) (r 6 (by decide)) (by decide) <|
      .cons 1 5 (by decide) (r 5 (by decide)) (by decide) <|
      .cons 0 1 (by decide) (r 1 (by decide)) (by decide) .nil

omit hGA in
/-- Members of the slice `x₃ = l x₁ + m`. -/
private theorem s13_members {l m : K} (hl : l ≠ 0) :
    RMob 10 (bdRn P 1 3 l m 3) (bdRd P 1 3 l m 3) ∧ RMob 8 (bdRn P 1 3 l m 3) (bdRd P 1 3 l m 3) ∧
      RMob 7 (bdRn P 1 3 l m 1) (bdRd P 1 3 l m 1) ∧ RMob 5 (bdRn P 1 3 l m 1) (bdRd P 1 3 l m 1) :=
  ⟨bd_one_mob hirr hMA hvars hl (ℓ := 3) (v := 2) (by decide) (by decide) (by decide) 5
      (by decide) (s := 6) (by decide) (by decide) (by decide),
    bd_one_mob hirr hMA hvars hl (ℓ := 3) (v := 2) (by decide) (by decide) (by decide) 5
      (by decide) (s := 4) (by decide) (by decide) (by decide),
    bd_gen_mob hirr hMA hvars (ℓ := 1) (by decide) (s := 5) (by decide) (by decide),
    bd_gen_mob hirr hMA hvars (ℓ := 1) (by decide) (s := 4) (by decide) (by decide)⟩

/-- **(C5) ⟹ (C4)** on the slice `x₃ = l x₁ + m`. -/
theorem bd_C5_C4_sl {l m : K} (hl : l ≠ 0) (h5 : bdSl 1 3 l m (splitDet P 5) = 0) :
    bdSl 1 2 l m (splitDet P 4) = 0 := by
  obtain ⟨n, d, hnd, hn, hd, hX⟩ := bd_slice_cross hirr hvars hMA hGA (cu := 1) (cv := 3) l m
    (ℓd := 0) (u := 1) (v := 3) (j := 5) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) h5
  by_contra hne
  have hmov : RMob 6 (bdRn P 1 3 l m 2) (bdRd P 1 3 l m 2) :=
    bd_target_mob hMA (ℓ := 2) (u := 1) (v := 2) (j := 4) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hne
  obtain ⟨m36, m34, m15, m14⟩ := s13_members hirr hvars hMA hl (m := m)
  have r : ∀ c : Fin 11, c ≠ 3 → RMob c (bdXi 1 3 l m c) (1 : MvPolynomial (Fin 11) K) :=
    fun c hc ↦ bd_raw_mob hc
  have tab := bd_tab hMA 1 3 l m 0 hn hd
  refine transfer_core hirr hMA hvars hX (i₀ := 1) (i₁ := 3) (k₀ := 4) (s₁ := 5) (by decide)
    (by decide) (c := 6) (tab 1) (tab 3) (by decide) (by decide) ?_
    (J₀ := insert 6 (insert 5 (insert 3 (insert 2 (insert 1 (insert 0 ∅))))))
    (J₁ := insert 6 (insert 4 (insert 3 (insert 2 (insert 1 (insert 0 ∅)))))) (by decide)
    (by decide) ?_ ?_ hmov
  · exact hnd
  · exact .cons 6 10 (by decide) m36 (by decide) <| .cons 5 7 (by decide) m15 (by decide) <|
      .cons 3 9 (by decide) (r 9 (by decide)) (by decide) <|
      .cons 2 8 (by decide) (r 8 (by decide)) (by decide) <|
      .cons 1 5 (by decide) (r 5 (by decide)) (by decide) <|
      .cons 0 2 (by decide) (r 2 (by decide)) (by decide) .nil
  · exact .cons 6 8 (by decide) m34 (by decide) <| .cons 4 5 (by decide) m14 (by decide) <|
      .cons 3 10 (by decide) (r 10 (by decide)) (by decide) <|
      .cons 2 9 (by decide) (r 9 (by decide)) (by decide) <|
      .cons 1 7 (by decide) (r 7 (by decide)) (by decide) <|
      .cons 0 4 (by decide) (r 4 (by decide)) (by decide) .nil

/-- **(C4) ⟹ (C5)** on the slice `x₃ = l x₁ + m`. -/
theorem bd_C4_C5_sl {l m : K} (hl : l ≠ 0) (h4 : bdSl 1 2 l m (splitDet P 4) = 0) :
    bdSl 1 3 l m (splitDet P 5) = 0 := by
  obtain ⟨n, d, hnd, hn, hd, hX⟩ := bd_slice_cross hirr hvars hMA hGA (cu := 1) (cv := 3) l m
    (ℓd := 2) (u := 1) (v := 2) (j := 4) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) h4
  by_contra hne
  have hmov : RMob 6 (bdRn P 1 3 l m 0) (bdRd P 1 3 l m 0) :=
    bd_target_mob hMA (ℓ := 0) (u := 1) (v := 3) (j := 5) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hne
  obtain ⟨m36, m34, m15, m14⟩ := s13_members hirr hvars hMA hl (m := m)
  have r : ∀ c : Fin 11, c ≠ 3 → RMob c (bdXi 1 3 l m c) (1 : MvPolynomial (Fin 11) K) :=
    fun c hc ↦ bd_raw_mob hc
  have tab := bd_tab hMA 1 3 l m 2 hn hd
  refine transfer_core hirr hMA hvars hX (i₀ := 3) (i₁ := 1) (k₀ := 5) (s₁ := 4) (by decide)
    (by decide) (c := 6) (tab 3) (tab 1) (by decide) (by decide) ?_
    (J₀ := insert 6 (insert 4 (insert 3 (insert 2 (insert 1 (insert 0 ∅))))))
    (J₁ := insert 6 (insert 5 (insert 3 (insert 2 (insert 1 (insert 0 ∅)))))) (by decide)
    (by decide) ?_ ?_ hmov
  · exact hnd
  · exact .cons 6 8 (by decide) m34 (by decide) <| .cons 4 5 (by decide) m14 (by decide) <|
      .cons 3 10 (by decide) (r 10 (by decide)) (by decide) <|
      .cons 2 9 (by decide) (r 9 (by decide)) (by decide) <|
      .cons 1 7 (by decide) (r 7 (by decide)) (by decide) <|
      .cons 0 4 (by decide) (r 4 (by decide)) (by decide) .nil
  · exact .cons 6 10 (by decide) m36 (by decide) <| .cons 5 7 (by decide) m15 (by decide) <|
      .cons 3 9 (by decide) (r 9 (by decide)) (by decide) <|
      .cons 2 8 (by decide) (r 8 (by decide)) (by decide) <|
      .cons 1 5 (by decide) (r 5 (by decide)) (by decide) <|
      .cons 0 2 (by decide) (r 2 (by decide)) (by decide) .nil

end Transfer

/-! ## The divisibility form -/

section Dvd

variable [Infinite K] {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
  (hvars : P.vars = Finset.univ) (hMA : PolyMA P) (hGA : GenericAgree (evalP P))
  {g : K × K × K × K} (hg : gdet g ≠ 0) (hr : g.2.2.1 = 0)
include hirr hvars hMA hGA hg hr

theorem diag_C6_C4 (h : mobGraph g 2 3 ∣ splitDet P 6) : mobGraph g 1 2 ∣ splitDet P 4 := by
  rw [mobGraph_dvd_iff_bdSl hg hr (by decide)] at h ⊢
  exact bd_C6_C4_sl hirr hvars hMA hGA (div_ne_zero (affine_p_ne_zero hg hr) (affine_s_ne_zero hg hr)) h

theorem diag_C4_C6 (h : mobGraph g 1 2 ∣ splitDet P 4) : mobGraph g 2 3 ∣ splitDet P 6 := by
  rw [mobGraph_dvd_iff_bdSl hg hr (by decide)] at h ⊢
  exact bd_C4_C6_sl hirr hvars hMA hGA (div_ne_zero (affine_p_ne_zero hg hr) (affine_s_ne_zero hg hr)) h

theorem diag_C5_C4 (h : mobGraph g 1 3 ∣ splitDet P 5) : mobGraph g 1 2 ∣ splitDet P 4 := by
  rw [mobGraph_dvd_iff_bdSl hg hr (by decide)] at h ⊢
  exact bd_C5_C4_sl hirr hvars hMA hGA (div_ne_zero (affine_p_ne_zero hg hr) (affine_s_ne_zero hg hr)) h

theorem diag_C4_C5 (h : mobGraph g 1 2 ∣ splitDet P 4) : mobGraph g 1 3 ∣ splitDet P 5 := by
  rw [mobGraph_dvd_iff_bdSl hg hr (by decide)] at h ⊢
  exact bd_C4_C5_sl hirr hvars hMA hGA (div_ne_zero (affine_p_ne_zero hg hr) (affine_s_ne_zero hg hr)) h

end Dvd

end

end IntegrableSystems.CubeType.O2DirectPhase3
