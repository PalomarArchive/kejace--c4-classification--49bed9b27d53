/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.BranchBDiagRoot

/-!
# O2 Direct-Proof Phase 3 — `BranchBDiagRho4`: rigidity of the root `ρ₄` (affine maps)

Lane P12 (`docs/conjectures/o2-direct-phase3.md` §9.3, Theorem 9.2, the root `ρ₄`). Slice
`x₂ = l x₁ + m` (`a = x₁`); the lower faces `123` and `124` are degenerate with the same root
`ρ₄ = -N/D` (slots `(u, v, j) = (1, 2, 4)` of the cube). Steps 1–4 of the dossier:

* `rho4_W3_ne`: `W₃^♭ ≠ 0` (tool (Δ)(i) on `u₃`);
* `rho4_wr36`: `ρ₄` is free of `X₃, X₆` (identity of `u₁`);
* `rho4_wr5`: then free of `X₅` (identity of `u₂`);
* `rho4_wr0`: then free of `X₀` (the hyperplane step on `u₁` and (Δ)(ii) on `u₃`);
* `rho4_root`: the root is a pair of one-variable polynomials in `X₁` of degree `≤ 2`.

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

/-- Lower numerators on the slice `x₂ = l x₁ + m` with the root `(-N, D)` on faces `0, 1`. -/
def r4N (P : MvPolynomial (Fin 8) K) (l m : K) (N : MvPolynomial (Fin 8) K) :
    Fin 4 → MvPolynomial (Fin 11) K :=
  update (update (bdRn P 1 2 l m) 0 (-rename (faceMap 0) N)) 1 (-rename (faceMap 1) N)

/-- Lower denominators on the slice `x₂ = l x₁ + m`. -/
def r4D (P : MvPolynomial (Fin 8) K) (l m : K) (D : MvPolynomial (Fin 8) K) :
    Fin 4 → MvPolynomial (Fin 11) K :=
  update (update (bdRd P 1 2 l m) 0 (rename (faceMap 0) D)) 1 (rename (faceMap 1) D)

section Rho4

variable [Infinite K] {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
  (hvars : P.vars = Finset.univ) (hMA : PolyMA P) (hGA : GenericAgree (evalP P))
  {l m : K} (hl : l ≠ 0)
include hirr hvars hMA hGA hl

/-- The cross on the slice. -/
theorem rho4_cross {N D : MvPolynomial (Fin 8) K} (hND : ¬(N = 0 ∧ D = 0))
    (hpar : bdSl 1 2 l m (evalVarZero 7 P) * D = N * bdSl 1 2 l m (pderiv 7 P)) :
    RCross P (bdXi 1 2 l m) (r4N P l m N) (r4D P l m D) :=
  bd_cross2 hirr hvars hMA hGA l m (ℓ₁ := 0) (ℓ₂ := 1) (by decide) (u := 1) (v := 2) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hND hpar

omit hGA in
/-- The members of the slice. -/
theorem rho4_members :
    RMob 7 (bdRn P 1 2 l m 2) (bdRd P 1 2 l m 2) ∧ RMob 10 (bdRn P 1 2 l m 2) (bdRd P 1 2 l m 2) ∧
      RMob 9 (bdRn P 1 2 l m 3) (bdRd P 1 2 l m 3) ∧
      RMob 10 (bdRn P 1 2 l m 3) (bdRd P 1 2 l m 3) :=
  ⟨bd_gen_mob hirr hMA hvars (ℓ := 2) (by decide) (s := 5) (by decide) (by decide),
    bd_gen_mob hirr hMA hvars (ℓ := 2) (by decide) (s := 6) (by decide) (by decide),
    bd_one_mob hirr hMA hvars hl (ℓ := 3) (v := 1) (by decide) (by decide) (by decide) 5
      (by decide) (s := 5) (by decide) (by decide) (by decide),
    bd_one_mob hirr hMA hvars hl (ℓ := 3) (v := 1) (by decide) (by decide) (by decide) 5
      (by decide) (s := 6) (by decide) (by decide) (by decide)⟩

omit hirr hvars hMA hGA hl in
theorem rho4_raw (l m : K) : ∀ c : Fin 11, c ≠ 2 →
    RMob c (bdXi 1 2 l m c) (1 : MvPolynomial (Fin 11) K) := fun _ hc ↦ bd_raw_mob hc

/-- **Step 1**: `W₃^♭ ≠ 0`. -/
theorem rho4_W3_ne {N D : MvPolynomial (Fin 8) K} (hND : ¬(N = 0 ∧ D = 0))
    (hpar : bdSl 1 2 l m (evalVarZero 7 P) * D = N * bdSl 1 2 l m (pderiv 7 P))
    {W : Finset (Fin 8)} (hN : N.vars ⊆ W) (hD : D.vars ⊆ W) (hW : W ⊆ {0, 1, 3, 5, 6}) :
    ¬(rrWB P (bdXi 1 2 l m) (r4N P l m N) (r4D P l m D) 2 = 0 ∧
      rrWA P (bdXi 1 2 l m) (r4N P l m N) (r4D P l m D) 2 = 0) := by
  rintro ⟨hB, hA⟩
  obtain ⟨m25, -, m35, -⟩ := rho4_members hirr hvars hMA hl (m := m)
  have r := rho4_raw (K := K) l m
  have tab := bd_tab2 hMA 1 2 l m 0 1 (hN.trans hW) (hD.trans hW)
  have h0 := rrDel_of_zero hMA (u := 4) (by decide)
    (n := rrUN (bdXi 1 2 l m) (r4N P l m N) 0 2) (d := rrUD (r4D P l m D) 1 2)
    (by rw [← rrWB_eq]; exact hB) (by rw [← rrWA_eq]; exact hA)
    (pair_rename_ne (faceMap_injective 0) hND)
  refine rrDel_ne_zero hirr hMA hvars (u := 4) (by decide) (V := bdV2 1 2 0 1 {0, 1, 3, 5, 6} 2)
    (J := insert 6 (insert 5 (insert 3 (insert 2 (insert 1 (insert 0 ∅)))))) (by decide) ?_
    (fun j _ ↦ tab 2 j) h0
  exact .cons 6 9 (by decide) m35 (by decide) <| .cons 5 7 (by decide) m25 (by decide) <|
    .cons 3 10 (by decide) (r 10 (by decide)) (by decide) <|
    .cons 2 8 (by decide) (r 8 (by decide)) (by decide) <|
    .cons 1 6 (by decide) (r 6 (by decide)) (by decide) <|
    .cons 0 3 (by decide) (r 3 (by decide)) (by decide) .nil

/-- **Steps 2–3, first identity**: the root is free of `X₃` and `X₆`. -/
theorem rho4_wr36 {N D : MvPolynomial (Fin 8) K} (hND : ¬(N = 0 ∧ D = 0))
    (hpar : bdSl 1 2 l m (evalVarZero 7 P) * D = N * bdSl 1 2 l m (pderiv 7 P))
    (hN : N.vars ⊆ {0, 1, 3, 5, 6}) (hD : D.vars ⊆ {0, 1, 3, 5, 6})
    (hdeg : ∀ w, w ≠ 1 → N.degreeOf w ≤ 1 ∧ D.degreeOf w ≤ 1) :
    w2Wr 3 N D = 0 ∧ w2Wr 6 N D = 0 := by
  have hX := rho4_cross hirr hvars hMA hGA hl hND hpar
  have hT := rho4_W3_ne hirr hvars hMA hGA hl hND hpar hN hD subset_rfl
  obtain ⟨-, m26, -, -⟩ := rho4_members hirr hvars hMA hl (m := m)
  have r := rho4_raw (K := K) l m
  have tab := bd_tab2 hMA 1 2 l m 0 1 hN hD
  have hr := rr_root hMA hX 0 2
  obtain ⟨fB, fA⟩ := rFree_rrWB (P := P) (c := 5) (tab 2) (by decide)
  have hDel := rrDel_of_moving' hMA (u := 1) (by decide) (c := 5) (r 5 (by decide))
    (rFree_of_table (fun j ↦ (tab 0 j).1) (by decide))
    (rFree_of_table (fun j ↦ (tab 0 j).2) (by decide)) fB.neg fA
    (fun h ↦ hT ⟨neg_eq_zero.mp h.1, h.2⟩) hr
  constructor
  · by_contra h3
    refine rrDel_ne_zero hirr hMA hvars (u := 1) (by decide) (V := bdV2 1 2 0 1 {0, 1, 3, 5, 6} 0)
      (J := insert 6 (insert 5 (insert 4 (insert 3 (insert 2 (insert 0 ∅)))))) (by decide) ?_
      (fun j _ ↦ tab 0 j) hDel
    exact .cons 6 10 (by decide) m26 (by decide) <|
      .cons 5 4 (by decide) (rMob_root (faceMap_injective 1) (v := 3) (hdeg 3 (by decide)).1
        (hdeg 3 (by decide)).2 h3) (by decide) <|
      .cons 4 3 (by decide) (rMob_root (faceMap_injective 0) (v := 3) (hdeg 3 (by decide)).1
        (hdeg 3 (by decide)).2 h3) (by decide) <|
      .cons 3 7 (by decide) (r 7 (by decide)) (by decide) <|
      .cons 2 6 (by decide) (r 6 (by decide)) (by decide) <|
      .cons 0 1 (by decide) (r 1 (by decide)) (by decide) .nil
  · by_contra h6
    refine rrDel_ne_zero hirr hMA hvars (u := 1) (by decide) (V := bdV2 1 2 0 1 {0, 1, 3, 5, 6} 0)
      (J := insert 6 (insert 5 (insert 4 (insert 3 (insert 2 (insert 0 ∅)))))) (by decide) ?_
      (fun j _ ↦ tab 0 j) hDel
    exact .cons 6 10 (by decide) m26 (by decide) <|
      .cons 5 9 (by decide) (rMob_root (faceMap_injective 1) (v := 6) (hdeg 6 (by decide)).1
        (hdeg 6 (by decide)).2 h6) (by decide) <|
      .cons 4 8 (by decide) (rMob_root (faceMap_injective 0) (v := 6) (hdeg 6 (by decide)).1
        (hdeg 6 (by decide)).2 h6) (by decide) <|
      .cons 3 7 (by decide) (r 7 (by decide)) (by decide) <|
      .cons 2 6 (by decide) (r 6 (by decide)) (by decide) <|
      .cons 0 1 (by decide) (r 1 (by decide)) (by decide) .nil

/-- **Step 3, second identity**: a root in `X₀, X₁, X₅` is free of `X₅`. -/
theorem rho4_wr5 {N D : MvPolynomial (Fin 8) K} (hND : ¬(N = 0 ∧ D = 0))
    (hpar : bdSl 1 2 l m (evalVarZero 7 P) * D = N * bdSl 1 2 l m (pderiv 7 P))
    (hN : N.vars ⊆ {0, 1, 5}) (hD : D.vars ⊆ {0, 1, 5})
    (hdeg : N.degreeOf 5 ≤ 1 ∧ D.degreeOf 5 ≤ 1) : w2Wr 5 N D = 0 := by
  have hX := rho4_cross hirr hvars hMA hGA hl hND hpar
  have hT := rho4_W3_ne hirr hvars hMA hGA hl hND hpar hN hD (by decide)
  obtain ⟨-, -, -, m36⟩ := rho4_members hirr hvars hMA hl (m := m)
  have r := rho4_raw (K := K) l m
  have tab := bd_tab2 hMA 1 2 l m 0 1 hN hD
  have hr := rr_root hMA hX 1 2
  obtain ⟨fB, fA⟩ := rFree_rrWB (P := P) (c := 5) (tab 2) (by decide)
  have hDel := rrDel_of_moving' hMA (u := 1) (by decide) (c := 5) (r 5 (by decide))
    (rFree_of_table (fun j ↦ (tab 1 j).1) (by decide))
    (rFree_of_table (fun j ↦ (tab 1 j).2) (by decide)) fB.neg fA
    (fun h ↦ hT ⟨neg_eq_zero.mp h.1, h.2⟩) hr
  by_contra h5
  refine rrDel_ne_zero hirr hMA hvars (u := 1) (by decide) (V := bdV2 1 2 0 1 {0, 1, 5} 1)
    (J := insert 6 (insert 5 (insert 4 (insert 3 (insert 2 (insert 0 ∅)))))) (by decide) ?_
    (fun j _ ↦ tab 1 j) hDel
  exact .cons 6 10 (by decide) m36 (by decide) <|
    .cons 5 7 (by decide) (rMob_root (faceMap_injective 1) (v := 5) hdeg.1 hdeg.2 h5) (by decide) <|
    .cons 4 6 (by decide) (rMob_root (faceMap_injective 0) (v := 5) hdeg.1 hdeg.2 h5) (by decide) <|
    .cons 3 9 (by decide) (r 9 (by decide)) (by decide) <|
    .cons 2 8 (by decide) (r 8 (by decide)) (by decide) <|
    .cons 0 1 (by decide) (bd_aff_mob (cu := 1) (cv := 2) hl m) (by decide) .nil

/-- **Step 4**: a root in `X₀, X₁` is free of `X₀`. -/
theorem rho4_wr0 {N D : MvPolynomial (Fin 8) K} (hND : ¬(N = 0 ∧ D = 0))
    (hpar : bdSl 1 2 l m (evalVarZero 7 P) * D = N * bdSl 1 2 l m (pderiv 7 P))
    (hN : N.vars ⊆ {0, 1}) (hD : D.vars ⊆ {0, 1})
    (hdeg : N.degreeOf 0 ≤ 1 ∧ D.degreeOf 0 ≤ 1) : w2Wr 0 N D = 0 := by
  by_contra h0
  have hX := rho4_cross hirr hvars hMA hGA hl hND hpar
  have hT := rho4_W3_ne hirr hvars hMA hGA hl hND hpar hN hD (by decide)
  obtain ⟨m25, m26, m35, -⟩ := rho4_members hirr hvars hMA hl (m := m)
  have r := rho4_raw (K := K) l m
  have tab := bd_tab2 hMA 1 2 l m 0 1 hN hD
  have mρ := rMob_root (faceMap_injective 0) (v := 0) hdeg.1 hdeg.2 h0
  have hr := rr_root hMA hX 0 2
  obtain ⟨fB, fA⟩ := rFree_rrWB (P := P) (c := 5) (tab 2) (by decide)
  have h01 : ∀ i ∈ ({0, 1} : Finset (Fin 8)), faceMap 1 i = faceMap 0 i := by decide
  have eN : rename (faceMap 1) N = rename (faceMap 0) N :=
    rename_congr_vars fun i hi ↦ h01 i (hN hi)
  have eD : rename (faceMap 1) D = rename (faceMap 0) D :=
    rename_congr_vars fun i hi ↦ h01 i (hD hi)
  have hfn : ∀ j, j ≠ 1 → j ≠ 7 → RFree 5 (rrUN (bdXi 1 2 l m) (r4N P l m N) 0 0 j) :=
    rFree_of_table (fun j ↦ (tab 0 j).1) (by decide)
  have hfd : ∀ j, j ≠ 1 → j ≠ 7 → RFree 5 (rrUD (r4D P l m D) 1 0 j) :=
    rFree_of_table (fun j ↦ (tab 0 j).2) (by decide)
  have fB' : RFree 5 (-rrWB P (bdXi 1 2 l m) (r4N P l m N) (r4D P l m D) 2) := fB.neg
  have fA' : RFree 5 (rrWA P (bdXi 1 2 l m) (r4N P l m N) (r4D P l m D) 2) := fA
  obtain ⟨E1', E0'⟩ := rr_moving_coeffs hMA (u := 1) (by decide) (n := rrUN (bdXi 1 2 l m) (r4N P l m N) 0 0) (d := rrUD (r4D P l m D) 1 0) (c := 5)
    (by simp [rrUN, bdXi]) (by simp [rrUD]) hfn hfd fB' fA' hr
  have tab0 : ∀ j, (rrUN (bdXi 1 2 l m) (r4N P l m N) 0 0 j).vars ⊆ bdV2 1 2 0 1 {0, 1} 0 j ∧
      (rrUD (r4D P l m D) 1 0 j).vars ⊆ bdV2 1 2 0 1 {0, 1} 0 j := tab 0
  generalize hTn : -rrWB P (bdXi 1 2 l m) (r4N P l m N) (r4D P l m D) 2 = Tn at E1' E0'
  generalize hTd : rrWA P (bdXi 1 2 l m) (r4N P l m N) (r4D P l m D) 2 = Td at E1' E0'
  generalize hal : homog (evalP (rrAl P 1)) (rrN0 1 (rrUN (bdXi 1 2 l m) (r4N P l m N) 0 0)) (rrD0 1 (rrUD (r4D P l m D) 1 0)) = al at E1'
  generalize hbe : homog (evalP (rrBe P 1)) (rrN0 1 (rrUN (bdXi 1 2 l m) (r4N P l m N) 0 0)) (rrD0 1 (rrUD (r4D P l m D) 1 0)) = be at E1'
  generalize hga : homog (evalP (rrGa P 1)) (rrN0 1 (rrUN (bdXi 1 2 l m) (r4N P l m N) 0 0)) (rrD0 1 (rrUD (r4D P l m D) 1 0)) = ga at E0'
  generalize hde : homog (evalP (rrDe P 1)) (rrN0 1 (rrUN (bdXi 1 2 l m) (r4N P l m N) 0 0)) (rrD0 1 (rrUD (r4D P l m D) 1 0)) = de at E0'
  have f9 : ∀ G : MvPolynomial (Fin 8) K, RFree 9 (homog (evalP G) (rrN0 1 (rrUN (bdXi 1 2 l m) (r4N P l m N) 0 0)) (rrD0 1 (rrUD (r4D P l m D) 1 0))) :=
    fun G ↦ rFree_homog _ (rFree_rrN0 (rFree_of_table (fun j ↦ (tab0 j).1) (by decide)))
      (rFree_rrD0 (rFree_of_table (fun j ↦ (tab0 j).2) (by decide)))
  -- the four coefficient forms do not all vanish (else `P|_{X₅ = X₄} = 0`)
  have hnz : ¬(al = 0 ∧ be = 0 ∧ ga = 0 ∧ de = 0) := by
    rintro ⟨h1, h2, h3, h4⟩
    have hn45 : (rrUN (bdXi 1 2 l m) (r4N P l m N) 0 0) 5 = (rrUN (bdXi 1 2 l m) (r4N P l m N) 0 0) 4 := by simp [rrUN, r4N, eN]
    have hd45 : (rrUD (r4D P l m D) 1 0) 5 = (rrUD (r4D P l m D) 1 0) 4 := by simp [rrUD, r4D, eD]
    refine w2_hyper_contra hirr hvars hMA (u := 5) (w := 4) (by decide) (by decide) (by decide)
      (rr_hyper_step hMA (u := 1) (a := 4) (b := 5) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hn45 hd45 (V := bdV2 1 2 0 1 {0, 1} 0)
        (J := insert 6 (insert 4 (insert 3 (insert 2 (insert 0 ∅))))) (by decide) ?_
        (fun j _ ↦ tab0 j) ?_ ?_ ?_)
    · exact .cons 6 10 (by decide) m26 (by decide) <| .cons 4 0 (by decide) mρ (by decide) <|
        .cons 3 7 (by decide) (r 7 (by decide)) (by decide) <|
        .cons 2 6 (by decide) (r 6 (by decide)) (by decide) <|
        .cons 0 1 (by decide) (r 1 (by decide)) (by decide) .nil
    · funext j; fin_cases j <;> simp [rrN0, rrMaskN]
    · funext j; fin_cases j <;> simp [rrD0, rrMaskD]
    · intro G hG
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hG
      rcases hG with rfl | rfl | rfl | rfl
      · rw [hal]; exact h1
      · rw [hbe]; exact h2
      · rw [hga]; exact h3
      · rw [hde]; exact h4
  -- a nonzero vector free of `x₂₄` parallel to `W₃^♭`
  obtain ⟨wn, wd, hw, fwn, fwd, hpw⟩ : ∃ wn wd : MvPolynomial (Fin 11) K, ¬(wn = 0 ∧ wd = 0) ∧
      RFree 9 wn ∧ RFree 9 wd ∧ Tn * wd = wn * Td := by
    by_cases hab : al = 0 ∧ be = 0
    · refine ⟨-de, ga, fun h ↦ hnz ⟨hab.1, hab.2, h.2, neg_eq_zero.mp h.1⟩,
        hde ▸ (f9 _).neg, hga ▸ f9 _, ?_⟩
      linear_combination E0'
    · refine ⟨-be, al, fun h ↦ hab ⟨h.2, neg_eq_zero.mp h.1⟩, hbe ▸ (f9 _).neg, hal ▸ f9 _, ?_⟩
      linear_combination E1'
  have hr3 := rr_root hMA hX 2 2
  rw [hTn, hTd] at hr3
  have hr3' := homog_seven_par hMA (fun h ↦ hT ⟨neg_eq_zero.mp (hTn.trans h.1), hTd.trans h.2⟩)
    hpw hr3
  have hDel := rrDel_of_moving' hMA (u := 6) (by decide) (c := 9) m35
    (rFree_of_table (fun j ↦ (tab 2 j).1) (by decide))
    (rFree_of_table (fun j ↦ (tab 2 j).2) (by decide)) fwn fwd hw hr3'
  refine rrDel_ne_zero hirr hMA hvars (u := 6) (by decide) (V := bdV2 1 2 0 1 {0, 1} 2)
    (J := insert 5 (insert 4 (insert 3 (insert 2 (insert 1 (insert 0 ∅)))))) (by decide) ?_
    (fun j _ ↦ tab 2 j) hDel
  exact .cons 5 7 (by decide) m25 (by decide) <| .cons 4 0 (by decide) mρ (by decide) <|
    .cons 3 10 (by decide) (r 10 (by decide)) (by decide) <|
    .cons 2 8 (by decide) (r 8 (by decide)) (by decide) <|
    .cons 1 6 (by decide) (r 6 (by decide)) (by decide) <|
    .cons 0 3 (by decide) (r 3 (by decide)) (by decide) .nil

/-- **Root rigidity of `ρ₄`** (Theorem 9.2, the diagonal `X₂ = l X₁ + m`): if the slice kills `D₄`,
`P` vanishes on `{X₂ = l X₁ + m, X₇ = n(X₁)/d(X₁)}` for a nonzero pair of one-variable polynomials
of degree `≤ 2`. -/
theorem rho4_root (h4 : bdSl 1 2 l m (splitDet P 4) = 0) :
    ∃ n d : Polynomial K, ¬(n = 0 ∧ d = 0) ∧ n.natDegree ≤ 2 ∧ d.natDegree ≤ 2 ∧
      ∀ x : Fin 8 → K, x 2 = l * x 1 + m →
        MvPolynomial.eval x (pderiv 7 P) * n.eval (x 1) +
          MvPolynomial.eval x (evalVarZero 7 P) * d.eval (x 1) = 0 := by
  obtain ⟨N₀, D₀, hnd0, hN0, hD0, hdeg0, hNu, hDu, hpar0⟩ := bd_root_init hirr hvars hMA
    (u := 1) (v := 2) (j := 4) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) l m h4
  have hN0' : N₀.vars ⊆ {0, 1, 3, 5, 6} := hN0.trans (by decide)
  have hD0' : D₀.vars ⊆ {0, 1, 3, 5, 6} := hD0.trans (by decide)
  obtain ⟨w3, w6⟩ := rho4_wr36 hirr hvars hMA hGA hl hnd0 hpar0 hN0' hD0' hdeg0
  obtain ⟨N₁, D₁, hnd1, hp1, hN1, hD1, hdN1, hdD1⟩ := exists_parallel_spec {3, 6} N₀ D₀
    (fun w hw ↦ by
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact ⟨(hdeg0 3 (by decide)).1, (hdeg0 3 (by decide)).2, w3⟩
      · rw [Finset.mem_singleton.mp hw]
        exact ⟨(hdeg0 6 (by decide)).1, (hdeg0 6 (by decide)).2, w6⟩) hnd0
  have hpar1 := par_trans hnd0 hpar0 hp1
  have hN1' : N₁.vars ⊆ {0, 1, 5} :=
    (hN1.trans (Finset.sdiff_subset_sdiff hN0' subset_rfl)).trans (by decide)
  have hD1' : D₁.vars ⊆ {0, 1, 5} :=
    (hD1.trans (Finset.sdiff_subset_sdiff hD0' subset_rfl)).trans (by decide)
  have w5 := rho4_wr5 hirr hvars hMA hGA hl hnd1 hpar1 hN1' hD1'
    ⟨(hdN1 5).trans (hdeg0 5 (by decide)).1, (hdD1 5).trans (hdeg0 5 (by decide)).2⟩
  obtain ⟨N₂, D₂, hnd2, hp2, hN2, hD2, hdN2, hdD2⟩ := exists_parallel_spec {5} N₁ D₁
    (fun w hw ↦ by
      rw [Finset.mem_singleton.mp hw]
      exact ⟨(hdN1 5).trans (hdeg0 5 (by decide)).1, (hdD1 5).trans (hdeg0 5 (by decide)).2, w5⟩)
    hnd1
  have hpar2 := par_trans hnd1 hpar1 hp2
  have hN2' : N₂.vars ⊆ {0, 1} :=
    (hN2.trans (Finset.sdiff_subset_sdiff hN1' subset_rfl)).trans (by decide)
  have hD2' : D₂.vars ⊆ {0, 1} :=
    (hD2.trans (Finset.sdiff_subset_sdiff hD1' subset_rfl)).trans (by decide)
  have w0 := rho4_wr0 hirr hvars hMA hGA hl hnd2 hpar2 hN2' hD2'
    ⟨((hdN2 0).trans (hdN1 0)).trans (hdeg0 0 (by decide)).1,
      ((hdD2 0).trans (hdD1 0)).trans (hdeg0 0 (by decide)).2⟩
  obtain ⟨N₃, D₃, hnd3, hp3, hN3, hD3, hdN3, hdD3⟩ := exists_parallel_spec {0} N₂ D₂
    (fun w hw ↦ by
      rw [Finset.mem_singleton.mp hw]
      exact ⟨((hdN2 0).trans (hdN1 0)).trans (hdeg0 0 (by decide)).1,
        ((hdD2 0).trans (hdD1 0)).trans (hdeg0 0 (by decide)).2, w0⟩) hnd2
  have hpar3 := par_trans hnd2 hpar2 hp3
  have hN3' : N₃.vars ⊆ {1} :=
    (hN3.trans (Finset.sdiff_subset_sdiff hN2' subset_rfl)).trans (by decide)
  have hD3' : D₃.vars ⊆ {1} :=
    (hD3.trans (Finset.sdiff_subset_sdiff hD2' subset_rfl)).trans (by decide)
  obtain ⟨n₀, hn₀, en⟩ := exists_univariate hN3'
  obtain ⟨d₀, hd₀, ed⟩ := exists_univariate hD3'
  refine ⟨-n₀, d₀, ?_, ?_, ?_, fun x hx ↦ ?_⟩
  · rintro ⟨h1, h2⟩
    apply hnd3
    constructor
    · refine MvPolynomial.funext fun x ↦ ?_
      rw [← en x, neg_eq_zero.mp h1]; simp
    · refine MvPolynomial.funext fun x ↦ ?_
      rw [← ed x, h2]; simp
  · rw [Polynomial.natDegree_neg]
    exact hn₀.trans ((((hdN3 1).trans (hdN2 1)).trans (hdN1 1)).trans hNu)
  · exact hd₀.trans ((((hdD3 1).trans (hdD2 1)).trans (hdD1 1)).trans hDu)
  · have e := congrArg (MvPolynomial.eval x) hpar3
    simp only [map_mul, eval_bdSl_of (by decide) hx] at e
    rw [Polynomial.eval_neg, en x, ed x]
    linear_combination e

end Rho4

end

end IntegrableSystems.CubeType.O2DirectPhase3
