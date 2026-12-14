/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.BranchBDiagRoot

/-!
# O2 Direct-Proof Phase 3 — `BranchBDiagRho5`: rigidity of the root `ρ₅` (affine maps)

Lane P12 (`docs/conjectures/o2-direct-phase3.md` §9.3, Theorem 9.2, the root `ρ₅`). Slice
`x₄ = l x₁ + m` (`a = x₁`); the lower faces `124` and `134` are degenerate with the same root
`ρ₅ = -N/D` (cube slots `(u, v, j) = (1, 3, 5)`).

* `rho5_W2_ne`: `W₂^♭ ≠ 0`;
* `rho5_wr26`: `ρ₅` is free of `X₂, X₆` (identity of `u₁`, moving `x₁₄`);
* `rho5_wr4`: then free of `X₄` (identity of `u₄`);
* `rho5_wr0`: then free of `X₀` (hyperplane `X₅ = X₆` in `u₁`, then (Δ)(ii) in `u₂` along `x₃₄`);
* `rho5_root`: the root is a pair of one-variable polynomials in `X₁` of degree `≤ 2`.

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

/-- Lower numerators on the slice `x₄ = l x₁ + m` with the root `(-N, D)` on faces `1, 2`. -/
def r5N (P : MvPolynomial (Fin 8) K) (l m : K) (N : MvPolynomial (Fin 8) K) :
    Fin 4 → MvPolynomial (Fin 11) K :=
  update (update (bdRn P 1 4 l m) 1 (-rename (faceMap 1) N)) 2 (-rename (faceMap 2) N)

/-- Lower denominators on the slice `x₄ = l x₁ + m`. -/
def r5D (P : MvPolynomial (Fin 8) K) (l m : K) (D : MvPolynomial (Fin 8) K) :
    Fin 4 → MvPolynomial (Fin 11) K :=
  update (update (bdRd P 1 4 l m) 1 (rename (faceMap 1) D)) 2 (rename (faceMap 2) D)

section Rho5

variable [Infinite K] {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
  (hvars : P.vars = Finset.univ) (hMA : PolyMA P) (hGA : GenericAgree (evalP P))
  {l m : K} (hl : l ≠ 0)
include hirr hvars hMA hGA hl

omit hl in
theorem rho5_cross {N D : MvPolynomial (Fin 8) K} (hND : ¬(N = 0 ∧ D = 0))
    (hpar : bdSl 1 3 l m (evalVarZero 7 P) * D = N * bdSl 1 3 l m (pderiv 7 P)) :
    RCross P (bdXi 1 4 l m) (r5N P l m N) (r5D P l m D) :=
  bd_cross2 hirr hvars hMA hGA l m (ℓ₁ := 1) (ℓ₂ := 2) (by decide) (u := 1) (v := 3) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hND hpar

omit hGA in
theorem rho5_members :
    RMob 6 (bdRn P 1 4 l m 0) (bdRd P 1 4 l m 0) ∧ RMob 8 (bdRn P 1 4 l m 0) (bdRd P 1 4 l m 0) ∧
      RMob 8 (bdRn P 1 4 l m 3) (bdRd P 1 4 l m 3) ∧
      RMob 10 (bdRn P 1 4 l m 3) (bdRd P 1 4 l m 3) :=
  ⟨bd_gen_mob hirr hMA hvars (ℓ := 0) (by decide) (s := 5) (by decide) (by decide),
    bd_gen_mob hirr hMA hvars (ℓ := 0) (by decide) (s := 6) (by decide) (by decide),
    bd_one_mob hirr hMA hvars hl (ℓ := 3) (v := 3) (by decide) (by decide) (by decide) 5
      (by decide) (s := 4) (by decide) (by decide) (by decide),
    bd_one_mob hirr hMA hvars hl (ℓ := 3) (v := 3) (by decide) (by decide) (by decide) 5
      (by decide) (s := 6) (by decide) (by decide) (by decide)⟩

omit hirr hvars hMA hGA hl in
theorem rho5_raw (l m : K) : ∀ c : Fin 11, c ≠ 4 →
    RMob c (bdXi 1 4 l m c) (1 : MvPolynomial (Fin 11) K) := fun _ hc ↦ bd_raw_mob hc

/-- **Step 1**: `W₂^♭ ≠ 0`. -/
theorem rho5_W2_ne {N D : MvPolynomial (Fin 8) K} (hND : ¬(N = 0 ∧ D = 0))
    (hpar : bdSl 1 3 l m (evalVarZero 7 P) * D = N * bdSl 1 3 l m (pderiv 7 P))
    {W : Finset (Fin 8)} (hN : N.vars ⊆ W) (hD : D.vars ⊆ W) (hW : W ⊆ {0, 1, 2, 4, 6}) :
    ¬(rrWB P (bdXi 1 4 l m) (r5N P l m N) (r5D P l m D) 1 = 0 ∧
      rrWA P (bdXi 1 4 l m) (r5N P l m N) (r5D P l m D) 1 = 0) := by
  rintro ⟨hB, hA⟩
  obtain ⟨m05, -, -, m36⟩ := rho5_members hirr hvars hMA hl (m := m)
  have r := rho5_raw (K := K) l m
  have tab := bd_tab2 hMA 1 4 l m 1 2 (hN.trans hW) (hD.trans hW)
  have h0 := rrDel_of_zero hMA (u := 5) (by decide)
    (n := rrUN (bdXi 1 4 l m) (r5N P l m N) 0 1) (d := rrUD (r5D P l m D) 1 1)
    (by rw [← rrWB_eq]; exact hB) (by rw [← rrWA_eq]; exact hA)
    (pair_rename_ne (faceMap_injective 1) hND)
  refine rrDel_ne_zero hirr hMA hvars (u := 5) (by decide) (V := bdV2 1 4 1 2 {0, 1, 2, 4, 6} 1)
    (J := insert 6 (insert 4 (insert 3 (insert 2 (insert 1 (insert 0 ∅)))))) (by decide) ?_
    (fun j _ ↦ tab 1 j) h0
  exact .cons 6 10 (by decide) m36 (by decide) <| .cons 4 6 (by decide) m05 (by decide) <|
    .cons 3 9 (by decide) (r 9 (by decide)) (by decide) <|
    .cons 2 8 (by decide) (r 8 (by decide)) (by decide) <|
    .cons 1 5 (by decide) (r 5 (by decide)) (by decide) <|
    .cons 0 2 (by decide) (r 2 (by decide)) (by decide) .nil

/-- **Steps 2–3, first identity**: the root is free of `X₂` and `X₆`. -/
theorem rho5_wr26 {N D : MvPolynomial (Fin 8) K} (hND : ¬(N = 0 ∧ D = 0))
    (hpar : bdSl 1 3 l m (evalVarZero 7 P) * D = N * bdSl 1 3 l m (pderiv 7 P))
    (hN : N.vars ⊆ {0, 1, 2, 4, 6}) (hD : D.vars ⊆ {0, 1, 2, 4, 6})
    (hdeg : ∀ w, w ≠ 1 → N.degreeOf w ≤ 1 ∧ D.degreeOf w ≤ 1) :
    w2Wr 2 N D = 0 ∧ w2Wr 6 N D = 0 := by
  have hX := rho5_cross hirr hvars hMA hGA hND hpar
  have hT := rho5_W2_ne hirr hvars hMA hGA hl hND hpar hN hD subset_rfl
  obtain ⟨-, m06, -, -⟩ := rho5_members hirr hvars hMA hl (m := m)
  have r := rho5_raw (K := K) l m
  have tab := bd_tab2 hMA 1 4 l m 1 2 hN hD
  have hr := rr_root hMA hX 0 1
  obtain ⟨fB, fA⟩ := rFree_rrWB (P := P) (c := 7) (tab 1) (by decide)
  have hDel := rrDel_of_moving' hMA (u := 3) (by decide) (c := 7) (r 7 (by decide))
    (rFree_of_table (fun j ↦ (tab 0 j).1) (by decide))
    (rFree_of_table (fun j ↦ (tab 0 j).2) (by decide)) fB.neg fA
    (fun h ↦ hT ⟨neg_eq_zero.mp h.1, h.2⟩) hr
  constructor
  · by_contra h2
    refine rrDel_ne_zero hirr hMA hvars (u := 3) (by decide) (V := bdV2 1 4 1 2 {0, 1, 2, 4, 6} 0)
      (J := insert 4 (insert 6 (insert 5 (insert 2 (insert 1 (insert 0 ∅)))))) (by decide) ?_
      (fun j _ ↦ tab 0 j) hDel
    exact .cons 4 8 (by decide) m06 (by decide) <|
      .cons 6 3 (by decide) (rMob_root (faceMap_injective 2) (v := 2) (hdeg 2 (by decide)).1
        (hdeg 2 (by decide)).2 h2) (by decide) <|
      .cons 5 2 (by decide) (rMob_root (faceMap_injective 1) (v := 2) (hdeg 2 (by decide)).1
        (hdeg 2 (by decide)).2 h2) (by decide) <|
      .cons 2 6 (by decide) (r 6 (by decide)) (by decide) <|
      .cons 1 5 (by decide) (r 5 (by decide)) (by decide) <|
      .cons 0 1 (by decide) (r 1 (by decide)) (by decide) .nil
  · by_contra h6
    refine rrDel_ne_zero hirr hMA hvars (u := 3) (by decide) (V := bdV2 1 4 1 2 {0, 1, 2, 4, 6} 0)
      (J := insert 4 (insert 6 (insert 5 (insert 2 (insert 1 (insert 0 ∅)))))) (by decide) ?_
      (fun j _ ↦ tab 0 j) hDel
    exact .cons 4 8 (by decide) m06 (by decide) <|
      .cons 6 10 (by decide) (rMob_root (faceMap_injective 2) (v := 6) (hdeg 6 (by decide)).1
        (hdeg 6 (by decide)).2 h6) (by decide) <|
      .cons 5 9 (by decide) (rMob_root (faceMap_injective 1) (v := 6) (hdeg 6 (by decide)).1
        (hdeg 6 (by decide)).2 h6) (by decide) <|
      .cons 2 6 (by decide) (r 6 (by decide)) (by decide) <|
      .cons 1 5 (by decide) (r 5 (by decide)) (by decide) <|
      .cons 0 1 (by decide) (r 1 (by decide)) (by decide) .nil

/-- **Step 3, second identity**: a root in `X₀, X₁, X₄` is free of `X₄`. -/
theorem rho5_wr4 {N D : MvPolynomial (Fin 8) K} (hND : ¬(N = 0 ∧ D = 0))
    (hpar : bdSl 1 3 l m (evalVarZero 7 P) * D = N * bdSl 1 3 l m (pderiv 7 P))
    (hN : N.vars ⊆ {0, 1, 4}) (hD : D.vars ⊆ {0, 1, 4})
    (hdeg : N.degreeOf 4 ≤ 1 ∧ D.degreeOf 4 ≤ 1) : w2Wr 4 N D = 0 := by
  have hX := rho5_cross hirr hvars hMA hGA hND hpar
  have hT := rho5_W2_ne hirr hvars hMA hGA hl hND hpar hN hD (by decide)
  obtain ⟨-, -, m34, -⟩ := rho5_members hirr hvars hMA hl (m := m)
  have r := rho5_raw (K := K) l m
  have tab := bd_tab2 hMA 1 4 l m 1 2 hN hD
  have hr := rr_root hMA hX 3 1
  obtain ⟨fB, fA⟩ := rFree_rrWB (P := P) (c := 7) (tab 1) (by decide)
  have hDel := rrDel_of_moving' hMA (u := 1) (by decide) (c := 7) (r 7 (by decide))
    (rFree_of_table (fun j ↦ (tab 3 j).1) (by decide))
    (rFree_of_table (fun j ↦ (tab 3 j).2) (by decide)) fB.neg fA
    (fun h ↦ hT ⟨neg_eq_zero.mp h.1, h.2⟩) hr
  by_contra h4
  refine rrDel_ne_zero hirr hMA hvars (u := 1) (by decide) (V := bdV2 1 4 1 2 {0, 1, 4} 3)
    (J := insert 6 (insert 5 (insert 4 (insert 3 (insert 2 (insert 0 ∅)))))) (by decide) ?_
    (fun j _ ↦ tab 3 j) hDel
  exact .cons 6 8 (by decide) m34 (by decide) <|
    .cons 5 6 (by decide) (rMob_root (faceMap_injective 2) (v := 4) hdeg.1 hdeg.2 h4) (by decide) <|
    .cons 4 5 (by decide) (rMob_root (faceMap_injective 1) (v := 4) hdeg.1 hdeg.2 h4) (by decide) <|
    .cons 3 10 (by decide) (r 10 (by decide)) (by decide) <|
    .cons 2 9 (by decide) (r 9 (by decide)) (by decide) <|
    .cons 0 1 (by decide) (bd_aff_mob (cu := 1) (cv := 4) hl m) (by decide) .nil

/-- **Step 4**: a root in `X₀, X₁` is free of `X₀`. -/
theorem rho5_wr0 {N D : MvPolynomial (Fin 8) K} (hND : ¬(N = 0 ∧ D = 0))
    (hpar : bdSl 1 3 l m (evalVarZero 7 P) * D = N * bdSl 1 3 l m (pderiv 7 P))
    (hN : N.vars ⊆ {0, 1}) (hD : D.vars ⊆ {0, 1})
    (hdeg : N.degreeOf 0 ≤ 1 ∧ D.degreeOf 0 ≤ 1) : w2Wr 0 N D = 0 := by
  by_contra h0
  have hX := rho5_cross hirr hvars hMA hGA hND hpar
  have hT := rho5_W2_ne hirr hvars hMA hGA hl hND hpar hN hD (by decide)
  obtain ⟨m05, m06, -, m36⟩ := rho5_members hirr hvars hMA hl (m := m)
  have r := rho5_raw (K := K) l m
  have tab := bd_tab2 hMA 1 4 l m 1 2 hN hD
  have mρ := rMob_root (faceMap_injective 1) (v := 0) hdeg.1 hdeg.2 h0
  have hr := rr_root hMA hX 0 1
  obtain ⟨fB, fA⟩ := rFree_rrWB (P := P) (c := 7) (tab 1) (by decide)
  have h12 : ∀ i ∈ ({0, 1} : Finset (Fin 8)), faceMap 2 i = faceMap 1 i := by decide
  have eN : rename (faceMap 2) N = rename (faceMap 1) N :=
    rename_congr_vars fun i hi ↦ h12 i (hN hi)
  have eD : rename (faceMap 2) D = rename (faceMap 1) D :=
    rename_congr_vars fun i hi ↦ h12 i (hD hi)
  have hfn : ∀ j, j ≠ 3 → j ≠ 7 → RFree 7 (rrUN (bdXi 1 4 l m) (r5N P l m N) 0 0 j) :=
    rFree_of_table (fun j ↦ (tab 0 j).1) (by decide)
  have hfd : ∀ j, j ≠ 3 → j ≠ 7 → RFree 7 (rrUD (r5D P l m D) 1 0 j) :=
    rFree_of_table (fun j ↦ (tab 0 j).2) (by decide)
  have fB' : RFree 7 (-rrWB P (bdXi 1 4 l m) (r5N P l m N) (r5D P l m D) 1) := fB.neg
  have fA' : RFree 7 (rrWA P (bdXi 1 4 l m) (r5N P l m N) (r5D P l m D) 1) := fA
  obtain ⟨E1', E0'⟩ := rr_moving_coeffs hMA (u := 3) (by decide)
    (n := rrUN (bdXi 1 4 l m) (r5N P l m N) 0 0) (d := rrUD (r5D P l m D) 1 0) (c := 7)
    (by simp [rrUN, bdXi]) (by simp [rrUD]) hfn hfd fB' fA' hr
  have tab0 : ∀ j, (rrUN (bdXi 1 4 l m) (r5N P l m N) 0 0 j).vars ⊆ bdV2 1 4 1 2 {0, 1} 0 j ∧
      (rrUD (r5D P l m D) 1 0 j).vars ⊆ bdV2 1 4 1 2 {0, 1} 0 j := tab 0
  generalize hTn : -rrWB P (bdXi 1 4 l m) (r5N P l m N) (r5D P l m D) 1 = Tn at E1' E0'
  generalize hTd : rrWA P (bdXi 1 4 l m) (r5N P l m N) (r5D P l m D) 1 = Td at E1' E0'
  generalize hal : homog (evalP (rrAl P 3)) (rrN0 3 (rrUN (bdXi 1 4 l m) (r5N P l m N) 0 0))
    (rrD0 3 (rrUD (r5D P l m D) 1 0)) = al at E1'
  generalize hbe : homog (evalP (rrBe P 3)) (rrN0 3 (rrUN (bdXi 1 4 l m) (r5N P l m N) 0 0))
    (rrD0 3 (rrUD (r5D P l m D) 1 0)) = be at E1'
  generalize hga : homog (evalP (rrGa P 3)) (rrN0 3 (rrUN (bdXi 1 4 l m) (r5N P l m N) 0 0))
    (rrD0 3 (rrUD (r5D P l m D) 1 0)) = ga at E0'
  generalize hde : homog (evalP (rrDe P 3)) (rrN0 3 (rrUN (bdXi 1 4 l m) (r5N P l m N) 0 0))
    (rrD0 3 (rrUD (r5D P l m D) 1 0)) = de at E0'
  have f10 : ∀ G : MvPolynomial (Fin 8) K, RFree 10 (homog (evalP G)
      (rrN0 3 (rrUN (bdXi 1 4 l m) (r5N P l m N) 0 0)) (rrD0 3 (rrUD (r5D P l m D) 1 0))) :=
    fun G ↦ rFree_homog _ (rFree_rrN0 (rFree_of_table (fun j ↦ (tab0 j).1) (by decide)))
      (rFree_rrD0 (rFree_of_table (fun j ↦ (tab0 j).2) (by decide)))
  have hnz : ¬(al = 0 ∧ be = 0 ∧ ga = 0 ∧ de = 0) := by
    rintro ⟨h1, h2, h3, h4⟩
    have hn56 : (rrUN (bdXi 1 4 l m) (r5N P l m N) 0 0) 6 =
        (rrUN (bdXi 1 4 l m) (r5N P l m N) 0 0) 5 := by simp [rrUN, r5N, eN]
    have hd56 : (rrUD (r5D P l m D) 1 0) 6 = (rrUD (r5D P l m D) 1 0) 5 := by
      simp [rrUD, r5D, eD]
    refine w2_hyper_contra hirr hvars hMA (u := 6) (w := 5) (by decide) (by decide) (by decide)
      (rr_hyper_step hMA (u := 3) (a := 5) (b := 6) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hn56 hd56 (V := bdV2 1 4 1 2 {0, 1} 0)
        (J := insert 4 (insert 5 (insert 2 (insert 1 (insert 0 ∅))))) (by decide) ?_
        (fun j _ ↦ tab0 j) ?_ ?_ ?_)
    · exact .cons 4 8 (by decide) m06 (by decide) <| .cons 5 0 (by decide) mρ (by decide) <|
        .cons 2 6 (by decide) (r 6 (by decide)) (by decide) <|
        .cons 1 5 (by decide) (r 5 (by decide)) (by decide) <|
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
  obtain ⟨wn, wd, hw, fwn, fwd, hpw⟩ : ∃ wn wd : MvPolynomial (Fin 11) K, ¬(wn = 0 ∧ wd = 0) ∧
      RFree 10 wn ∧ RFree 10 wd ∧ Tn * wd = wn * Td := by
    by_cases hab : al = 0 ∧ be = 0
    · refine ⟨-de, ga, fun h ↦ hnz ⟨hab.1, hab.2, h.2, neg_eq_zero.mp h.1⟩,
        hde ▸ (f10 _).neg, hga ▸ f10 _, ?_⟩
      linear_combination E0'
    · refine ⟨-be, al, fun h ↦ hab ⟨h.2, neg_eq_zero.mp h.1⟩, hbe ▸ (f10 _).neg, hal ▸ f10 _, ?_⟩
      linear_combination E1'
  have hr2 := rr_root hMA hX 1 1
  rw [hTn, hTd] at hr2
  have hr2' := homog_seven_par hMA (fun h ↦ hT ⟨neg_eq_zero.mp (hTn.trans h.1), hTd.trans h.2⟩)
    hpw hr2
  have hDel := rrDel_of_moving' hMA (u := 6) (by decide) (c := 10) m36
    (rFree_of_table (fun j ↦ (tab 1 j).1) (by decide))
    (rFree_of_table (fun j ↦ (tab 1 j).2) (by decide)) fwn fwd hw hr2'
  refine rrDel_ne_zero hirr hMA hvars (u := 6) (by decide) (V := bdV2 1 4 1 2 {0, 1} 1)
    (J := insert 4 (insert 5 (insert 3 (insert 2 (insert 1 (insert 0 ∅)))))) (by decide) ?_
    (fun j _ ↦ tab 1 j) hDel
  exact .cons 4 6 (by decide) m05 (by decide) <| .cons 5 0 (by decide) mρ (by decide) <|
    .cons 3 9 (by decide) (r 9 (by decide)) (by decide) <|
    .cons 2 8 (by decide) (r 8 (by decide)) (by decide) <|
    .cons 1 5 (by decide) (r 5 (by decide)) (by decide) <|
    .cons 0 2 (by decide) (r 2 (by decide)) (by decide) .nil

/-- **Root rigidity of `ρ₅`** (Theorem 9.2, the diagonal `X₃ = l X₁ + m`). -/
theorem rho5_root (h5 : bdSl 1 3 l m (splitDet P 5) = 0) :
    ∃ n d : Polynomial K, ¬(n = 0 ∧ d = 0) ∧ n.natDegree ≤ 2 ∧ d.natDegree ≤ 2 ∧
      ∀ x : Fin 8 → K, x 3 = l * x 1 + m →
        MvPolynomial.eval x (pderiv 7 P) * n.eval (x 1) +
          MvPolynomial.eval x (evalVarZero 7 P) * d.eval (x 1) = 0 := by
  obtain ⟨N₀, D₀, hnd0, hN0, hD0, hdeg0, hNu, hDu, hpar0⟩ := bd_root_init hirr hvars hMA
    (u := 1) (v := 3) (j := 5) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) l m h5
  have hN0' : N₀.vars ⊆ {0, 1, 2, 4, 6} := hN0.trans (by decide)
  have hD0' : D₀.vars ⊆ {0, 1, 2, 4, 6} := hD0.trans (by decide)
  obtain ⟨w2, w6⟩ := rho5_wr26 hirr hvars hMA hGA hl hnd0 hpar0 hN0' hD0' hdeg0
  obtain ⟨N₁, D₁, hnd1, hp1, hN1, hD1, hdN1, hdD1⟩ := exists_parallel_spec {2, 6} N₀ D₀
    (fun w hw ↦ by
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact ⟨(hdeg0 2 (by decide)).1, (hdeg0 2 (by decide)).2, w2⟩
      · rw [Finset.mem_singleton.mp hw]
        exact ⟨(hdeg0 6 (by decide)).1, (hdeg0 6 (by decide)).2, w6⟩) hnd0
  have hpar1 := par_trans hnd0 hpar0 hp1
  have hN1' : N₁.vars ⊆ {0, 1, 4} :=
    (hN1.trans (Finset.sdiff_subset_sdiff hN0' subset_rfl)).trans (by decide)
  have hD1' : D₁.vars ⊆ {0, 1, 4} :=
    (hD1.trans (Finset.sdiff_subset_sdiff hD0' subset_rfl)).trans (by decide)
  have w4 := rho5_wr4 hirr hvars hMA hGA hl hnd1 hpar1 hN1' hD1'
    ⟨(hdN1 4).trans (hdeg0 4 (by decide)).1, (hdD1 4).trans (hdeg0 4 (by decide)).2⟩
  obtain ⟨N₂, D₂, hnd2, hp2, hN2, hD2, hdN2, hdD2⟩ := exists_parallel_spec {4} N₁ D₁
    (fun w hw ↦ by
      rw [Finset.mem_singleton.mp hw]
      exact ⟨(hdN1 4).trans (hdeg0 4 (by decide)).1, (hdD1 4).trans (hdeg0 4 (by decide)).2, w4⟩)
    hnd1
  have hpar2 := par_trans hnd1 hpar1 hp2
  have hN2' : N₂.vars ⊆ {0, 1} :=
    (hN2.trans (Finset.sdiff_subset_sdiff hN1' subset_rfl)).trans (by decide)
  have hD2' : D₂.vars ⊆ {0, 1} :=
    (hD2.trans (Finset.sdiff_subset_sdiff hD1' subset_rfl)).trans (by decide)
  have w0 := rho5_wr0 hirr hvars hMA hGA hl hnd2 hpar2 hN2' hD2'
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

end Rho5

end

end IntegrableSystems.CubeType.O2DirectPhase3
