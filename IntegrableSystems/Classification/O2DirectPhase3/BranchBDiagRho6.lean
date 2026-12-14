/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.BranchBDiagRoot

/-!
# O2 Direct-Proof Phase 3 — `BranchBDiagRho6`: rigidity of the root `ρ₆` (affine maps)

Lane P12 (`docs/conjectures/o2-direct-phase3.md` §9.3, Theorem 9.2, the root `ρ₆`). Slice
`x₄ = l x₃ + m` (`a = x₃`); the lower faces `134` and `234` are degenerate with the same root
`ρ₆ = -N/D` (cube slots `(u, v, j) = (2, 3, 6)`).

* `rho6_W1_ne`: `W₁^♭ ≠ 0`;
* `rho6_wr15`: `ρ₆` is free of `X₁, X₅` (identity of `u₃`, moving `x₃₄`);
* `rho6_wr4`: then free of `X₄` (identity of `u₄`);
* `rho6_wr0`: then free of `X₀` (hyperplane `X₅ = X₆` in `u₃`, then (Δ)(ii) in `u₁` along `x₂₄`);
* `rho6_root`: the root is a pair of one-variable polynomials in `X₂` of degree `≤ 2`.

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

/-- Lower numerators on the slice `x₄ = l x₃ + m` with the root `(-N, D)` on faces `2, 3`. -/
def r6N (P : MvPolynomial (Fin 8) K) (l m : K) (N : MvPolynomial (Fin 8) K) :
    Fin 4 → MvPolynomial (Fin 11) K :=
  update (update (bdRn P 3 4 l m) 2 (-rename (faceMap 2) N)) 3 (-rename (faceMap 3) N)

/-- Lower denominators on the slice `x₄ = l x₃ + m`. -/
def r6D (P : MvPolynomial (Fin 8) K) (l m : K) (D : MvPolynomial (Fin 8) K) :
    Fin 4 → MvPolynomial (Fin 11) K :=
  update (update (bdRd P 3 4 l m) 2 (rename (faceMap 2) D)) 3 (rename (faceMap 3) D)

section Rho6

variable [Infinite K] {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
  (hvars : P.vars = Finset.univ) (hMA : PolyMA P) (hGA : GenericAgree (evalP P))
  {l m : K} (hl : l ≠ 0)
include hirr hvars hMA hGA hl

omit hl in
theorem rho6_cross {N D : MvPolynomial (Fin 8) K} (hND : ¬(N = 0 ∧ D = 0))
    (hpar : bdSl 2 3 l m (evalVarZero 7 P) * D = N * bdSl 2 3 l m (pderiv 7 P)) :
    RCross P (bdXi 3 4 l m) (r6N P l m N) (r6D P l m D) :=
  bd_cross2 hirr hvars hMA hGA l m (ℓ₁ := 2) (ℓ₂ := 3) (by decide) (u := 2) (v := 3) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hND hpar

omit hGA in
theorem rho6_members :
    RMob 8 (bdRn P 3 4 l m 0) (bdRd P 3 4 l m 0) ∧ RMob 5 (bdRn P 3 4 l m 0) (bdRd P 3 4 l m 0) ∧
      RMob 9 (bdRn P 3 4 l m 1) (bdRd P 3 4 l m 1) ∧
      RMob 5 (bdRn P 3 4 l m 1) (bdRd P 3 4 l m 1) :=
  ⟨bd_gen_mob hirr hMA hvars (ℓ := 0) (by decide) (s := 6) (by decide) (by decide),
    bd_gen_mob hirr hMA hvars (ℓ := 0) (by decide) (s := 4) (by decide) (by decide),
    bd_one_mob hirr hMA hvars hl (ℓ := 1) (v := 3) (by decide) (by decide) (by decide) 6
      (by decide) (s := 6) (by decide) (by decide) (by decide),
    bd_one_mob hirr hMA hvars hl (ℓ := 1) (v := 3) (by decide) (by decide) (by decide) 6
      (by decide) (s := 4) (by decide) (by decide) (by decide)⟩

omit hirr hvars hMA hGA hl in
theorem rho6_raw (l m : K) : ∀ c : Fin 11, c ≠ 4 →
    RMob c (bdXi 3 4 l m c) (1 : MvPolynomial (Fin 11) K) := fun _ hc ↦ bd_raw_mob hc

/-- **Step 1**: `W₁^♭ ≠ 0`. -/
theorem rho6_W1_ne {N D : MvPolynomial (Fin 8) K} (hND : ¬(N = 0 ∧ D = 0))
    (hpar : bdSl 2 3 l m (evalVarZero 7 P) * D = N * bdSl 2 3 l m (pderiv 7 P))
    {W : Finset (Fin 8)} (hN : N.vars ⊆ W) (hD : D.vars ⊆ W) (hW : W ⊆ {0, 1, 2, 4, 5}) :
    ¬(rrWB P (bdXi 3 4 l m) (r6N P l m N) (r6D P l m D) 0 = 0 ∧
      rrWA P (bdXi 3 4 l m) (r6N P l m N) (r6D P l m D) 0 = 0) := by
  rintro ⟨hB, hA⟩
  obtain ⟨m06, -, m16, -⟩ := rho6_members hirr hvars hMA hl (m := m)
  have r := rho6_raw (K := K) l m
  have tab := bd_tab2 hMA 3 4 l m 2 3 (hN.trans hW) (hD.trans hW)
  have h0 := rrDel_of_zero hMA (u := 6) (by decide)
    (n := rrUN (bdXi 3 4 l m) (r6N P l m N) 0 0) (d := rrUD (r6D P l m D) 1 0)
    (by rw [← rrWB_eq]; exact hB) (by rw [← rrWA_eq]; exact hA)
    (pair_rename_ne (faceMap_injective 2) hND)
  refine rrDel_ne_zero hirr hMA hvars (u := 6) (by decide) (V := bdV2 3 4 2 3 {0, 1, 2, 4, 5} 0)
    (J := insert 5 (insert 4 (insert 3 (insert 2 (insert 1 (insert 0 ∅)))))) (by decide) ?_
    (fun j _ ↦ tab 0 j) h0
  exact .cons 5 9 (by decide) m16 (by decide) <| .cons 4 8 (by decide) m06 (by decide) <|
    .cons 3 7 (by decide) (r 7 (by decide)) (by decide) <|
    .cons 2 6 (by decide) (r 6 (by decide)) (by decide) <|
    .cons 1 5 (by decide) (r 5 (by decide)) (by decide) <|
    .cons 0 1 (by decide) (r 1 (by decide)) (by decide) .nil

/-- **Steps 2–3, first identity**: the root is free of `X₁` and `X₅`. -/
theorem rho6_wr15 {N D : MvPolynomial (Fin 8) K} (hND : ¬(N = 0 ∧ D = 0))
    (hpar : bdSl 2 3 l m (evalVarZero 7 P) * D = N * bdSl 2 3 l m (pderiv 7 P))
    (hN : N.vars ⊆ {0, 1, 2, 4, 5}) (hD : D.vars ⊆ {0, 1, 2, 4, 5})
    (hdeg : ∀ w, w ≠ 2 → N.degreeOf w ≤ 1 ∧ D.degreeOf w ≤ 1) :
    w2Wr 1 N D = 0 ∧ w2Wr 5 N D = 0 := by
  have hX := rho6_cross hirr hvars hMA hGA hND hpar
  have hT := rho6_W1_ne hirr hvars hMA hGA hl hND hpar hN hD subset_rfl
  obtain ⟨-, m04, -, -⟩ := rho6_members hirr hvars hMA hl (m := m)
  have r := rho6_raw (K := K) l m
  have tab := bd_tab2 hMA 3 4 l m 2 3 hN hD
  have hr := rr_root hMA hX 2 0
  obtain ⟨fB, fA⟩ := rFree_rrWB (P := P) (c := 10) (tab 0) (by decide)
  have hDel := rrDel_of_moving' hMA (u := 3) (by decide) (c := 10) (r 10 (by decide))
    (rFree_of_table (fun j ↦ (tab 2 j).1) (by decide))
    (rFree_of_table (fun j ↦ (tab 2 j).2) (by decide)) fB.neg fA
    (fun h ↦ hT ⟨neg_eq_zero.mp h.1, h.2⟩) hr
  constructor
  · by_contra h1
    refine rrDel_ne_zero hirr hMA hvars (u := 3) (by decide) (V := bdV2 3 4 2 3 {0, 1, 2, 4, 5} 2)
      (J := insert 4 (insert 6 (insert 5 (insert 2 (insert 1 (insert 0 ∅)))))) (by decide) ?_
      (fun j _ ↦ tab 2 j) hDel
    exact .cons 4 5 (by decide) m04 (by decide) <|
      .cons 6 2 (by decide) (rMob_root (faceMap_injective 3) (v := 1) (hdeg 1 (by decide)).1
        (hdeg 1 (by decide)).2 h1) (by decide) <|
      .cons 5 1 (by decide) (rMob_root (faceMap_injective 2) (v := 1) (hdeg 1 (by decide)).1
        (hdeg 1 (by decide)).2 h1) (by decide) <|
      .cons 2 8 (by decide) (r 8 (by decide)) (by decide) <|
      .cons 1 6 (by decide) (r 6 (by decide)) (by decide) <|
      .cons 0 3 (by decide) (r 3 (by decide)) (by decide) .nil
  · by_contra h5
    refine rrDel_ne_zero hirr hMA hvars (u := 3) (by decide) (V := bdV2 3 4 2 3 {0, 1, 2, 4, 5} 2)
      (J := insert 4 (insert 6 (insert 5 (insert 2 (insert 1 (insert 0 ∅)))))) (by decide) ?_
      (fun j _ ↦ tab 2 j) hDel
    exact .cons 4 5 (by decide) m04 (by decide) <|
      .cons 6 9 (by decide) (rMob_root (faceMap_injective 3) (v := 5) (hdeg 5 (by decide)).1
        (hdeg 5 (by decide)).2 h5) (by decide) <|
      .cons 5 7 (by decide) (rMob_root (faceMap_injective 2) (v := 5) (hdeg 5 (by decide)).1
        (hdeg 5 (by decide)).2 h5) (by decide) <|
      .cons 2 8 (by decide) (r 8 (by decide)) (by decide) <|
      .cons 1 6 (by decide) (r 6 (by decide)) (by decide) <|
      .cons 0 3 (by decide) (r 3 (by decide)) (by decide) .nil

/-- **Step 3, second identity**: a root in `X₀, X₂, X₄` is free of `X₄`. -/
theorem rho6_wr4 {N D : MvPolynomial (Fin 8) K} (hND : ¬(N = 0 ∧ D = 0))
    (hpar : bdSl 2 3 l m (evalVarZero 7 P) * D = N * bdSl 2 3 l m (pderiv 7 P))
    (hN : N.vars ⊆ {0, 2, 4}) (hD : D.vars ⊆ {0, 2, 4})
    (hdeg : N.degreeOf 4 ≤ 1 ∧ D.degreeOf 4 ≤ 1) : w2Wr 4 N D = 0 := by
  have hX := rho6_cross hirr hvars hMA hGA hND hpar
  have hT := rho6_W1_ne hirr hvars hMA hGA hl hND hpar hN hD (by decide)
  obtain ⟨-, -, -, m14⟩ := rho6_members hirr hvars hMA hl (m := m)
  have r := rho6_raw (K := K) l m
  have tab := bd_tab2 hMA 3 4 l m 2 3 hN hD
  have hr := rr_root hMA hX 3 0
  obtain ⟨fB, fA⟩ := rFree_rrWB (P := P) (c := 10) (tab 0) (by decide)
  have hDel := rrDel_of_moving' hMA (u := 3) (by decide) (c := 10) (r 10 (by decide))
    (rFree_of_table (fun j ↦ (tab 3 j).1) (by decide))
    (rFree_of_table (fun j ↦ (tab 3 j).2) (by decide)) fB.neg fA
    (fun h ↦ hT ⟨neg_eq_zero.mp h.1, h.2⟩) hr
  by_contra h4
  refine rrDel_ne_zero hirr hMA hvars (u := 3) (by decide) (V := bdV2 3 4 2 3 {0, 2, 4} 3)
    (J := insert 4 (insert 6 (insert 5 (insert 2 (insert 1 (insert 0 ∅)))))) (by decide) ?_
    (fun j _ ↦ tab 3 j) hDel
  exact .cons 4 5 (by decide) m14 (by decide) <|
    .cons 6 8 (by decide) (rMob_root (faceMap_injective 3) (v := 4) hdeg.1 hdeg.2 h4) (by decide) <|
    .cons 5 6 (by decide) (rMob_root (faceMap_injective 2) (v := 4) hdeg.1 hdeg.2 h4) (by decide) <|
    .cons 2 9 (by decide) (r 9 (by decide)) (by decide) <|
    .cons 1 7 (by decide) (r 7 (by decide)) (by decide) <|
    .cons 0 3 (by decide) (bd_aff_mob (cu := 3) (cv := 4) hl m) (by decide) .nil

/-- **Step 4**: a root in `X₀, X₂` is free of `X₀`. -/
theorem rho6_wr0 {N D : MvPolynomial (Fin 8) K} (hND : ¬(N = 0 ∧ D = 0))
    (hpar : bdSl 2 3 l m (evalVarZero 7 P) * D = N * bdSl 2 3 l m (pderiv 7 P))
    (hN : N.vars ⊆ {0, 2}) (hD : D.vars ⊆ {0, 2})
    (hdeg : N.degreeOf 0 ≤ 1 ∧ D.degreeOf 0 ≤ 1) : w2Wr 0 N D = 0 := by
  by_contra h0
  have hX := rho6_cross hirr hvars hMA hGA hND hpar
  have hT := rho6_W1_ne hirr hvars hMA hGA hl hND hpar hN hD (by decide)
  obtain ⟨m06, m04, m16, -⟩ := rho6_members hirr hvars hMA hl (m := m)
  have r := rho6_raw (K := K) l m
  have tab := bd_tab2 hMA 3 4 l m 2 3 hN hD
  have mρ := rMob_root (faceMap_injective 2) (v := 0) hdeg.1 hdeg.2 h0
  have hr := rr_root hMA hX 2 0
  obtain ⟨fB, fA⟩ := rFree_rrWB (P := P) (c := 10) (tab 0) (by decide)
  have h23 : ∀ i ∈ ({0, 2} : Finset (Fin 8)), faceMap 3 i = faceMap 2 i := by decide
  have eN : rename (faceMap 3) N = rename (faceMap 2) N :=
    rename_congr_vars fun i hi ↦ h23 i (hN hi)
  have eD : rename (faceMap 3) D = rename (faceMap 2) D :=
    rename_congr_vars fun i hi ↦ h23 i (hD hi)
  have hfn : ∀ j, j ≠ 3 → j ≠ 7 → RFree 10 (rrUN (bdXi 3 4 l m) (r6N P l m N) 0 2 j) :=
    rFree_of_table (fun j ↦ (tab 2 j).1) (by decide)
  have hfd : ∀ j, j ≠ 3 → j ≠ 7 → RFree 10 (rrUD (r6D P l m D) 1 2 j) :=
    rFree_of_table (fun j ↦ (tab 2 j).2) (by decide)
  have fB' : RFree 10 (-rrWB P (bdXi 3 4 l m) (r6N P l m N) (r6D P l m D) 0) := fB.neg
  have fA' : RFree 10 (rrWA P (bdXi 3 4 l m) (r6N P l m N) (r6D P l m D) 0) := fA
  obtain ⟨E1', E0'⟩ := rr_moving_coeffs hMA (u := 3) (by decide)
    (n := rrUN (bdXi 3 4 l m) (r6N P l m N) 0 2) (d := rrUD (r6D P l m D) 1 2) (c := 10)
    (by simp [rrUN, bdXi]) (by simp [rrUD]) hfn hfd fB' fA' hr
  have tab2 : ∀ j, (rrUN (bdXi 3 4 l m) (r6N P l m N) 0 2 j).vars ⊆ bdV2 3 4 2 3 {0, 2} 2 j ∧
      (rrUD (r6D P l m D) 1 2 j).vars ⊆ bdV2 3 4 2 3 {0, 2} 2 j := tab 2
  generalize hTn : -rrWB P (bdXi 3 4 l m) (r6N P l m N) (r6D P l m D) 0 = Tn at E1' E0'
  generalize hTd : rrWA P (bdXi 3 4 l m) (r6N P l m N) (r6D P l m D) 0 = Td at E1' E0'
  generalize hal : homog (evalP (rrAl P 3)) (rrN0 3 (rrUN (bdXi 3 4 l m) (r6N P l m N) 0 2))
    (rrD0 3 (rrUD (r6D P l m D) 1 2)) = al at E1'
  generalize hbe : homog (evalP (rrBe P 3)) (rrN0 3 (rrUN (bdXi 3 4 l m) (r6N P l m N) 0 2))
    (rrD0 3 (rrUD (r6D P l m D) 1 2)) = be at E1'
  generalize hga : homog (evalP (rrGa P 3)) (rrN0 3 (rrUN (bdXi 3 4 l m) (r6N P l m N) 0 2))
    (rrD0 3 (rrUD (r6D P l m D) 1 2)) = ga at E0'
  generalize hde : homog (evalP (rrDe P 3)) (rrN0 3 (rrUN (bdXi 3 4 l m) (r6N P l m N) 0 2))
    (rrD0 3 (rrUD (r6D P l m D) 1 2)) = de at E0'
  have f9 : ∀ G : MvPolynomial (Fin 8) K, RFree 9 (homog (evalP G)
      (rrN0 3 (rrUN (bdXi 3 4 l m) (r6N P l m N) 0 2)) (rrD0 3 (rrUD (r6D P l m D) 1 2))) :=
    fun G ↦ rFree_homog _ (rFree_rrN0 (rFree_of_table (fun j ↦ (tab2 j).1) (by decide)))
      (rFree_rrD0 (rFree_of_table (fun j ↦ (tab2 j).2) (by decide)))
  have hnz : ¬(al = 0 ∧ be = 0 ∧ ga = 0 ∧ de = 0) := by
    rintro ⟨h1, h2, h3, h4⟩
    have hn56 : (rrUN (bdXi 3 4 l m) (r6N P l m N) 0 2) 6 =
        (rrUN (bdXi 3 4 l m) (r6N P l m N) 0 2) 5 := by simp [rrUN, r6N, eN]
    have hd56 : (rrUD (r6D P l m D) 1 2) 6 = (rrUD (r6D P l m D) 1 2) 5 := by
      simp [rrUD, r6D, eD]
    refine w2_hyper_contra hirr hvars hMA (u := 6) (w := 5) (by decide) (by decide) (by decide)
      (rr_hyper_step hMA (u := 3) (a := 5) (b := 6) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hn56 hd56 (V := bdV2 3 4 2 3 {0, 2} 2)
        (J := insert 4 (insert 5 (insert 2 (insert 1 (insert 0 ∅))))) (by decide) ?_
        (fun j _ ↦ tab2 j) ?_ ?_ ?_)
    · exact .cons 4 5 (by decide) m04 (by decide) <| .cons 5 0 (by decide) mρ (by decide) <|
        .cons 2 8 (by decide) (r 8 (by decide)) (by decide) <|
        .cons 1 6 (by decide) (r 6 (by decide)) (by decide) <|
        .cons 0 3 (by decide) (r 3 (by decide)) (by decide) .nil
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
      RFree 9 wn ∧ RFree 9 wd ∧ Tn * wd = wn * Td := by
    by_cases hab : al = 0 ∧ be = 0
    · refine ⟨-de, ga, fun h ↦ hnz ⟨hab.1, hab.2, h.2, neg_eq_zero.mp h.1⟩,
        hde ▸ (f9 _).neg, hga ▸ f9 _, ?_⟩
      linear_combination E0'
    · refine ⟨-be, al, fun h ↦ hab ⟨h.2, neg_eq_zero.mp h.1⟩, hbe ▸ (f9 _).neg, hal ▸ f9 _, ?_⟩
      linear_combination E1'
  have hr1 := rr_root hMA hX 0 0
  rw [hTn, hTd] at hr1
  have hr1' := homog_seven_par hMA (fun h ↦ hT ⟨neg_eq_zero.mp (hTn.trans h.1), hTd.trans h.2⟩)
    hpw hr1
  have hDel := rrDel_of_moving' hMA (u := 5) (by decide) (c := 9) m16
    (rFree_of_table (fun j ↦ (tab 0 j).1) (by decide))
    (rFree_of_table (fun j ↦ (tab 0 j).2) (by decide)) fwn fwd hw hr1'
  refine rrDel_ne_zero hirr hMA hvars (u := 5) (by decide) (V := bdV2 3 4 2 3 {0, 2} 0)
    (J := insert 4 (insert 6 (insert 3 (insert 2 (insert 1 (insert 0 ∅)))))) (by decide) ?_
    (fun j _ ↦ tab 0 j) hDel
  exact .cons 4 8 (by decide) m06 (by decide) <| .cons 6 0 (by decide) mρ (by decide) <|
    .cons 3 7 (by decide) (r 7 (by decide)) (by decide) <|
    .cons 2 6 (by decide) (r 6 (by decide)) (by decide) <|
    .cons 1 5 (by decide) (r 5 (by decide)) (by decide) <|
    .cons 0 1 (by decide) (r 1 (by decide)) (by decide) .nil

/-- **Root rigidity of `ρ₆`** (Theorem 9.2, the diagonal `X₃ = l X₂ + m`). -/
theorem rho6_root (h6 : bdSl 2 3 l m (splitDet P 6) = 0) :
    ∃ n d : Polynomial K, ¬(n = 0 ∧ d = 0) ∧ n.natDegree ≤ 2 ∧ d.natDegree ≤ 2 ∧
      ∀ x : Fin 8 → K, x 3 = l * x 2 + m →
        MvPolynomial.eval x (pderiv 7 P) * n.eval (x 2) +
          MvPolynomial.eval x (evalVarZero 7 P) * d.eval (x 2) = 0 := by
  obtain ⟨N₀, D₀, hnd0, hN0, hD0, hdeg0, hNu, hDu, hpar0⟩ := bd_root_init hirr hvars hMA
    (u := 2) (v := 3) (j := 6) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) l m h6
  have hN0' : N₀.vars ⊆ {0, 1, 2, 4, 5} := hN0.trans (by decide)
  have hD0' : D₀.vars ⊆ {0, 1, 2, 4, 5} := hD0.trans (by decide)
  obtain ⟨w1, w5⟩ := rho6_wr15 hirr hvars hMA hGA hl hnd0 hpar0 hN0' hD0' hdeg0
  obtain ⟨N₁, D₁, hnd1, hp1, hN1, hD1, hdN1, hdD1⟩ := exists_parallel_spec {1, 5} N₀ D₀
    (fun w hw ↦ by
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact ⟨(hdeg0 1 (by decide)).1, (hdeg0 1 (by decide)).2, w1⟩
      · rw [Finset.mem_singleton.mp hw]
        exact ⟨(hdeg0 5 (by decide)).1, (hdeg0 5 (by decide)).2, w5⟩) hnd0
  have hpar1 := par_trans hnd0 hpar0 hp1
  have hN1' : N₁.vars ⊆ {0, 2, 4} :=
    (hN1.trans (Finset.sdiff_subset_sdiff hN0' subset_rfl)).trans (by decide)
  have hD1' : D₁.vars ⊆ {0, 2, 4} :=
    (hD1.trans (Finset.sdiff_subset_sdiff hD0' subset_rfl)).trans (by decide)
  have w4 := rho6_wr4 hirr hvars hMA hGA hl hnd1 hpar1 hN1' hD1'
    ⟨(hdN1 4).trans (hdeg0 4 (by decide)).1, (hdD1 4).trans (hdeg0 4 (by decide)).2⟩
  obtain ⟨N₂, D₂, hnd2, hp2, hN2, hD2, hdN2, hdD2⟩ := exists_parallel_spec {4} N₁ D₁
    (fun w hw ↦ by
      rw [Finset.mem_singleton.mp hw]
      exact ⟨(hdN1 4).trans (hdeg0 4 (by decide)).1, (hdD1 4).trans (hdeg0 4 (by decide)).2, w4⟩)
    hnd1
  have hpar2 := par_trans hnd1 hpar1 hp2
  have hN2' : N₂.vars ⊆ {0, 2} :=
    (hN2.trans (Finset.sdiff_subset_sdiff hN1' subset_rfl)).trans (by decide)
  have hD2' : D₂.vars ⊆ {0, 2} :=
    (hD2.trans (Finset.sdiff_subset_sdiff hD1' subset_rfl)).trans (by decide)
  have w0 := rho6_wr0 hirr hvars hMA hGA hl hnd2 hpar2 hN2' hD2'
    ⟨((hdN2 0).trans (hdN1 0)).trans (hdeg0 0 (by decide)).1,
      ((hdD2 0).trans (hdD1 0)).trans (hdeg0 0 (by decide)).2⟩
  obtain ⟨N₃, D₃, hnd3, hp3, hN3, hD3, hdN3, hdD3⟩ := exists_parallel_spec {0} N₂ D₂
    (fun w hw ↦ by
      rw [Finset.mem_singleton.mp hw]
      exact ⟨((hdN2 0).trans (hdN1 0)).trans (hdeg0 0 (by decide)).1,
        ((hdD2 0).trans (hdD1 0)).trans (hdeg0 0 (by decide)).2, w0⟩) hnd2
  have hpar3 := par_trans hnd2 hpar2 hp3
  have hN3' : N₃.vars ⊆ {2} :=
    (hN3.trans (Finset.sdiff_subset_sdiff hN2' subset_rfl)).trans (by decide)
  have hD3' : D₃.vars ⊆ {2} :=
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
    exact hn₀.trans ((((hdN3 2).trans (hdN2 2)).trans (hdN1 2)).trans hNu)
  · exact hd₀.trans ((((hdD3 2).trans (hdD2 2)).trans (hdD1 2)).trans hDu)
  · have e := congrArg (MvPolynomial.eval x) hpar3
    simp only [map_mul, eval_bdSl_of (by decide) hx] at e
    rw [Polynomial.eval_neg, en x, ed x]
    linear_combination e

end Rho6

end

end IntegrableSystems.CubeType.O2DirectPhase3
