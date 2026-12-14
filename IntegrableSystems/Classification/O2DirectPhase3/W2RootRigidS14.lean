module

public import IntegrableSystems.Classification.O2DirectPhase3.W2RootRigidV

/-!
# Phase 3 (`W2RootRigidS14`): the slice `S₁₄ = {x₁ = x₄}` and lemma G2

Lane P6 (`docs/conjectures/o2-direct-phase3.md` §5.4, lemma G2, correction C3). On `S₁₄` the lower
faces `124` and `134` are degenerate of type 2; their values are the diagonal root `r₂ = -N₂/D₂` at
`(x; x₁₂, x₁₄, x₂₄; a)` and `(x; x₁₃, x₁₄, x₃₄; a)` (`a = x₁`).

**G2.** If `r₂` is free of its own slot `X₅`, then it is free of `X₀, X₄, X₆` (`w2_G2`).

The (Ind) chains are ordered so that each new coordinate occurs in no earlier member; in the last
step this puts the root `ρ(x; a)` before the lower solve `y₁₂₃` (correction C3).

Dependency discipline: ZERO import of `CubeTypeO2MainProof`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob`.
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

/-- The substitution `x₄ ↦ x₁`. -/
def rrT14 : Fin 11 → Fin 11 := ![0, 1, 2, 3, 1, 5, 6, 7, 8, 9, 10]
/-- Lower face `234` on `S₁₄` (injective; slot `7` is a dummy). -/
def rrH234 : Fin 8 → Fin 11 := ![0, 2, 3, 1, 8, 9, 10, 4]

theorem rrH234_inj : Injective rrH234 := by decide
theorem faceMap3_inj : Injective (faceMap 3) := faceMap_injective 3

/-- Raw coordinates on `S₁₄`. -/
def s14X : Fin 11 → MvPolynomial (Fin 11) K := fun c ↦ X (rrT14 c)

/-- Lower numerators on `S₁₄` with reduced pair `(n, d)` for `r₂`. -/
def s14N (P n : MvPolynomial (Fin 8) K) : Fin 4 → MvPolynomial (Fin 11) K :=
  ![-rename (faceMap 0) (evalVarZero 7 P), -rename (faceMap 1) n, -rename (faceMap 2) n,
    -rename rrH234 (evalVarZero 7 P)]

/-- Lower denominators on `S₁₄`. -/
def s14D (P d : MvPolynomial (Fin 8) K) : Fin 4 → MvPolynomial (Fin 11) K :=
  ![rename (faceMap 0) (pderiv 7 P), rename (faceMap 1) d, rename (faceMap 2) d,
    rename rrH234 (pderiv 7 P)]

/-- **(★) on `S₁₄`.** -/
theorem s14_cross [Infinite K] {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
    (hvars : P.vars = Finset.univ) (hMA : PolyMA P) (hGA : GenericAgree (evalP P)) (hW : MemW2 P)
    {n d : MvPolynomial (Fin 8) K} (hnd : ¬(n = 0 ∧ d = 0))
    (hpar : w2A2 P * d = n * w2B2 P) :
    RCross P s14X (s14N P n) (s14D P d) := by
  have h0 := (rCross_of_genericAgree hMA hGA).map (rename rrT14)
  have hξ : (rename rrT14 : MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 11) K) ∘ X = s14X :=
    funext fun c ↦ by simp [s14X]
  rw [hξ] at h0
  obtain ⟨l, m, hl, hm, e1, e2⟩ := par_scalars (w2_pair2_ne hirr hvars hMA hW.1) hnd hpar
  obtain ⟨t0n, t0d⟩ := slice_lower_generic hMA (P := P) rrT14 0 (faceMap 0) (by decide)
  obtain ⟨t1n, t1d⟩ := slice_lower_type2 hMA hW.1 rrT14 1 (faceMap 1) 2 1 (by decide) (by decide)
    (by decide) (by decide)
  obtain ⟨t2n, t2d⟩ := slice_lower_type2 hMA hW.1 rrT14 2 (faceMap 2) 3 1 (by decide) (by decide)
    (by decide) (by decide)
  obtain ⟨t3n, t3d⟩ := slice_lower_generic hMA (P := P) rrT14 3 rrH234 (by decide)
  have r1 := congrArg (rename (faceMap 1) : MvPolynomial (Fin 8) K →ₐ[K] _) e1
  have r2 := congrArg (rename (faceMap 1) : MvPolynomial (Fin 8) K →ₐ[K] _) e2
  have r3 := congrArg (rename (faceMap 2) : MvPolynomial (Fin 8) K →ₐ[K] _) e1
  have r4 := congrArg (rename (faceMap 2) : MvPolynomial (Fin 8) K →ₐ[K] _) e2
  simp only [map_mul] at r1 r2 r3 r4
  refine h0.replace ![1, rename (faceMap 1) l, rename (faceMap 2) l, 1]
    ![1, (X 2 - X 1) * rename (faceMap 1) m, (X 3 - X 1) * rename (faceMap 2) m, 1] ?_ ?_ ?_
  · intro ℓ; fin_cases ℓ
    · exact one_ne_zero
    · exact mul_ne_zero (X_sub_X_ne_zero' (by decide)) (rename_ne_zero_of faceMap1_inj hm)
    · exact mul_ne_zero (X_sub_X_ne_zero' (by decide)) (rename_ne_zero_of faceMap2_inj hm)
    · exact one_ne_zero
  · intro ℓ; fin_cases ℓ
    · show 1 * rename rrT14 (-lowerB (evalP P) 0) = 1 * -rename (faceMap 0) (evalVarZero 7 P)
      rw [map_neg, t0n]
    · show rename (faceMap 1) l * rename rrT14 (-lowerB (evalP P) 1) =
        ((X 2 - X 1) * rename (faceMap 1) m) * -rename (faceMap 1) n
      rw [map_neg, t1n]; linear_combination (-(X 2 - X 1 : MvPolynomial (Fin 11) K)) * r1
    · show rename (faceMap 2) l * rename rrT14 (-lowerB (evalP P) 2) =
        ((X 3 - X 1) * rename (faceMap 2) m) * -rename (faceMap 2) n
      rw [map_neg, t2n]; linear_combination (-(X 3 - X 1 : MvPolynomial (Fin 11) K)) * r3
    · show 1 * rename rrT14 (-lowerB (evalP P) 3) = 1 * -rename rrH234 (evalVarZero 7 P)
      rw [map_neg, t3n]
  · intro ℓ; fin_cases ℓ
    · show 1 * rename rrT14 (lowerA (evalP P) 0) = 1 * rename (faceMap 0) (pderiv 7 P)
      rw [t0d]
    · show rename (faceMap 1) l * rename rrT14 (lowerA (evalP P) 1) =
        ((X 2 - X 1) * rename (faceMap 1) m) * rename (faceMap 1) d
      rw [t1d]; linear_combination (X 2 - X 1 : MvPolynomial (Fin 11) K) * r2
    · show rename (faceMap 2) l * rename rrT14 (lowerA (evalP P) 2) =
        ((X 3 - X 1) * rename (faceMap 2) m) * rename (faceMap 2) d
      rw [t2d]; linear_combination (X 3 - X 1 : MvPolynomial (Fin 11) K) * r4
    · show 1 * rename rrT14 (lowerA (evalP P) 3) = 1 * rename rrH234 (pderiv 7 P)
      rw [t3d]

/-- The lower-pair table on `S₁₄`. -/
def s14Vρ (W : Finset (Fin 8)) : Fin 4 → Finset (Fin 11) :=
  ![({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 8)).image (faceMap 0), W.image (faceMap 1),
    W.image (faceMap 2), ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 8)).image rrH234]

/-- The table of `S₁₄`. -/
def s14V (W : Finset (Fin 8)) : Fin 4 → Fin 8 → Finset (Fin 11) :=
  rrUV (fun c ↦ {rrT14 c}) (s14Vρ W)

theorem s14_tab {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) {n d : MvPolynomial (Fin 8) K}
    {W : Finset (Fin 8)} (hn : n.vars ⊆ W) (hd : d.vars ⊆ W) (i : Fin 4) (j : Fin 8) :
    (rrUN s14X (s14N P n) 0 i j).vars ⊆ s14V W i j ∧ (rrUD (s14D P d) 1 i j).vars ⊆ s14V W i j := by
  refine rr_tab (vars_sliceX rrT14) (fun ℓ ↦ ?_) (fun ℓ ↦ ?_) i j
  · fin_cases ℓ
    · exact vars_neg_rename_sub (vars_face_B P) subset_rfl
    · exact vars_neg_rename_sub hn subset_rfl
    · exact vars_neg_rename_sub hn subset_rfl
    · exact vars_neg_rename_sub (vars_face_B P) subset_rfl
  · fin_cases ℓ
    · exact vars_rename_sub' (vars_face_A hMA) subset_rfl
    · exact vars_rename_sub' hd subset_rfl
    · exact vars_rename_sub' hd subset_rfl
    · exact vars_rename_sub' (vars_face_A hMA) subset_rfl

section G2

variable [Infinite K] {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
  (hvars : P.vars = Finset.univ) (hMA : PolyMA P) (hGA : GenericAgree (evalP P)) (hW : MemW2 P)
include hirr hvars hMA hGA hW

/-- On `S₁₄`, the upper vector of cube `2` (`u₂`) is nonzero. -/
theorem s14_W2_ne {n d : MvPolynomial (Fin 8) K} (hnd : ¬(n = 0 ∧ d = 0))
    (hn : n.vars ⊆ {0, 1, 4, 5, 6}) (hd : d.vars ⊆ {0, 1, 4, 5, 6}) :
    ¬(rrWB P s14X (s14N P n) (s14D P d) 1 = 0 ∧ rrWA P s14X (s14N P n) (s14D P d) 1 = 0) := by
  rintro ⟨hB, hA⟩
  have h0 := rrDel_of_zero hMA (u := 5) (by decide) (n := rrUN s14X (s14N P n) 0 1)
    (d := rrUD (s14D P d) 1 1) (by rw [← rrWB_eq]; exact hB) (by rw [← rrWA_eq]; exact hA)
    (pair_rename_ne faceMap1_inj hnd)
  have tab := s14_tab hMA hn hd 1
  refine rrDel_ne_zero hirr hMA hvars (u := 5) (by decide) (V := s14V {0, 1, 4, 5, 6} 1)
    (J := insert 6 (insert 4 (insert 3 (insert 2 (insert 1 (insert 0 ∅)))))) (by decide) ?_
    (fun j _ ↦ tab j) h0
  exact .cons 6 10 (by decide) (rMob_face hirr hMA hvars rrH234_inj (s := 6) (by decide)) (by decide) <|
    .cons 4 6 (by decide) (rMob_face hirr hMA hvars faceMap0_inj (s := 5) (by decide)) (by decide) <|
    .cons 3 9 (by decide) (rMob_X 9) (by decide) <| .cons 2 8 (by decide) (rMob_X 8) (by decide) <|
    .cons 1 5 (by decide) (rMob_X 5) (by decide) <| .cons 0 2 (by decide) (rMob_X 2) (by decide) .nil

/-- G2, `X₆`. -/
theorem s14_wr6 {n d : MvPolynomial (Fin 8) K} (hnd : ¬(n = 0 ∧ d = 0))
    (hpar : w2A2 P * d = n * w2B2 P) (hn : n.vars ⊆ {0, 1, 4, 6})
    (hd : d.vars ⊆ {0, 1, 4, 6}) (hn6 : n.degreeOf 6 ≤ 1) (hd6 : d.degreeOf 6 ≤ 1) :
    w2Wr 6 n d = 0 := by
  by_contra h6
  have hX := s14_cross hirr hvars hMA hGA hW hnd hpar
  have hT := s14_W2_ne hirr hvars hMA hGA hW hnd (hn.trans (by decide)) (hd.trans (by decide))
  have hr := rr_root hMA hX 0 1
  have tab0 := s14_tab hMA hn hd 0
  have tab1 := s14_tab hMA hn hd 1
  obtain ⟨fB, fA⟩ := rFree_rrWB (P := P) (c := 7) tab1 (by decide)
  have hD := rrDel_of_moving hMA (u := 3) (by decide) (c := 7) (α := 1) (β := 0) (γ := 0) (δ := 1)
    (rFree_one 7) (rFree_zero 7) (rFree_zero 7) (rFree_one 7) (by simp)
    (by simp [rrUN, s14X, rrT14]) (by simp [rrUD])
    (rFree_of_table (fun j ↦ (tab0 j).1) (by decide)) (rFree_of_table (fun j ↦ (tab0 j).2) (by decide))
    fB.neg fA (fun h ↦ hT ⟨neg_eq_zero.mp h.1, h.2⟩) hr
  refine rrDel_ne_zero hirr hMA hvars (u := 3) (by decide) (V := s14V {0, 1, 4, 6} 0)
    (J := insert 6 (insert 5 (insert 4 (insert 2 (insert 1 (insert 0 ∅)))))) (by decide) ?_
    (fun j _ ↦ tab0 j) hD
  exact .cons 6 10 (by decide) (rMob_root faceMap2_inj (v := 6) hn6 hd6 h6) (by decide) <|
    .cons 5 9 (by decide) (rMob_root faceMap1_inj (v := 6) hn6 hd6 h6) (by decide) <|
    .cons 4 8 (by decide) (rMob_face hirr hMA hvars faceMap0_inj (s := 6) (by decide)) (by decide) <|
    .cons 2 6 (by decide) (rMob_X 6) (by decide) <| .cons 1 5 (by decide) (rMob_X 5) (by decide) <|
    .cons 0 1 (by decide) (rMob_X 1) (by decide) .nil

/-- G2, `X₄`. -/
theorem s14_wr4 {n d : MvPolynomial (Fin 8) K} (hnd : ¬(n = 0 ∧ d = 0))
    (hpar : w2A2 P * d = n * w2B2 P) (hn : n.vars ⊆ {0, 1, 4, 6})
    (hd : d.vars ⊆ {0, 1, 4, 6}) (hn4 : n.degreeOf 4 ≤ 1) (hd4 : d.degreeOf 4 ≤ 1) :
    w2Wr 4 n d = 0 := by
  by_contra h4
  have hX := s14_cross hirr hvars hMA hGA hW hnd hpar
  have hT := s14_W2_ne hirr hvars hMA hGA hW hnd (hn.trans (by decide)) (hd.trans (by decide))
  have hr := rr_root hMA hX 3 1
  have tab3 := s14_tab hMA hn hd 3
  have tab1 := s14_tab hMA hn hd 1
  obtain ⟨fB, fA⟩ := rFree_rrWB (P := P) (c := 7) tab1 (by decide)
  have hD := rrDel_of_moving hMA (u := 1) (by decide) (c := 7) (α := 1) (β := 0) (γ := 0) (δ := 1)
    (rFree_one 7) (rFree_zero 7) (rFree_zero 7) (rFree_one 7) (by simp)
    (by simp [rrUN, s14X, rrT14]) (by simp [rrUD])
    (rFree_of_table (fun j ↦ (tab3 j).1) (by decide)) (rFree_of_table (fun j ↦ (tab3 j).2) (by decide))
    fB.neg fA (fun h ↦ hT ⟨neg_eq_zero.mp h.1, h.2⟩) hr
  refine rrDel_ne_zero hirr hMA hvars (u := 1) (by decide) (V := s14V {0, 1, 4, 6} 3)
    (J := insert 5 (insert 4 (insert 6 (insert 3 (insert 2 (insert 0 ∅)))))) (by decide) ?_
    (fun j _ ↦ tab3 j) hD
  exact .cons 5 6 (by decide) (rMob_root faceMap2_inj (v := 4) hn4 hd4 h4) (by decide) <|
    .cons 4 5 (by decide) (rMob_root faceMap1_inj (v := 4) hn4 hd4 h4) (by decide) <|
    .cons 6 8 (by decide) (rMob_face hirr hMA hvars rrH234_inj (s := 4) (by decide)) (by decide) <|
    .cons 3 10 (by decide) (rMob_X 10) (by decide) <| .cons 2 9 (by decide) (rMob_X 9) (by decide) <|
    .cons 0 1 (by decide) (rMob_X 1) (by decide) .nil

/-- G2, `X₀`. -/
theorem s14_wr0 {n d : MvPolynomial (Fin 8) K} (hnd : ¬(n = 0 ∧ d = 0))
    (hpar : w2A2 P * d = n * w2B2 P) (hn : n.vars ⊆ {0, 1})
    (hd : d.vars ⊆ {0, 1}) (hn0 : n.degreeOf 0 ≤ 1) (hd0 : d.degreeOf 0 ≤ 1) :
    w2Wr 0 n d = 0 := by
  by_contra h0
  have hX := s14_cross hirr hvars hMA hGA hW hnd hpar
  have hT := s14_W2_ne hirr hvars hMA hGA hW hnd (hn.trans (by decide)) (hd.trans (by decide))
  have hr := rr_root hMA hX 0 1
  have hr2 := rr_root hMA hX 1 1
  have tab0 := s14_tab hMA hn hd 0
  have tab1 := s14_tab hMA hn hd 1
  obtain ⟨fB, fA⟩ := rFree_rrWB (P := P) (c := 7) tab1 (by decide)
  set NN := rrUN s14X (s14N P n) 0 0 with hNN
  set DD := rrUD (s14D P d) 1 0 with hDD
  obtain ⟨E1, E0⟩ := rr_moving_coeffs hMA (u := 3) (by decide) (n := NN) (d := DD) (c := 7)
    (by simp [hNN, rrUN, s14X, rrT14]) (by simp [hDD, rrUD])
    (rFree_of_table (fun j ↦ (tab0 j).1) (by decide)) (rFree_of_table (fun j ↦ (tab0 j).2) (by decide))
    fB.neg fA hr
  have f10 : ∀ G : MvPolynomial (Fin 8) K, RFree 10 (homog (evalP G) (rrN0 3 NN) (rrD0 3 DD)) :=
    fun G ↦ rFree_homog _ (rFree_rrN0 (rFree_of_table (fun j ↦ (tab0 j).1) (by decide)))
      (rFree_rrD0 (rFree_of_table (fun j ↦ (tab0 j).2) (by decide)))
  have hT' : ¬(-rrWB P s14X (s14N P n) (s14D P d) 1 = 0 ∧ rrWA P s14X (s14N P n) (s14D P d) 1 = 0) :=
    fun h ↦ hT ⟨neg_eq_zero.mp h.1, h.2⟩
  have key : ∀ Tn Td : MvPolynomial (Fin 11) K, RFree 10 Tn → RFree 10 Td → ¬(Tn = 0 ∧ Td = 0) →
      -rrWB P s14X (s14N P n) (s14D P d) 1 * Td = Tn * rrWA P s14X (s14N P n) (s14D P d) 1 →
      False := by
    intro Tn Td fTn fTd hTne hpT
    have h3 := homog_seven_par hMA hT' hpT hr2
    have hD := rrDel_of_moving' hMA (u := 6) (by decide) (c := 10)
      (n := rrUN s14X (s14N P n) 0 1) (d := rrUD (s14D P d) 1 1)
      (rMob_face hirr hMA hvars rrH234_inj (s := 6) (by decide))
      (rFree_of_table (fun j ↦ (tab1 j).1) (by decide)) (rFree_of_table (fun j ↦ (tab1 j).2) (by decide))
      fTn fTd hTne h3
    refine rrDel_ne_zero hirr hMA hvars (u := 6) (by decide) (V := s14V {0, 1} 1)
      (J := insert 4 (insert 5 (insert 3 (insert 2 (insert 1 (insert 0 ∅)))))) (by decide) ?_
      (fun j _ ↦ tab1 j) hD
    exact .cons 4 6 (by decide) (rMob_face hirr hMA hvars faceMap0_inj (s := 5) (by decide)) (by decide) <|
      .cons 5 0 (by decide) (rMob_root faceMap1_inj (v := 0) hn0 hd0 h0) (by decide) <|
      .cons 3 9 (by decide) (rMob_X 9) (by decide) <| .cons 2 8 (by decide) (rMob_X 8) (by decide) <|
      .cons 1 5 (by decide) (rMob_X 5) (by decide) <| .cons 0 2 (by decide) (rMob_X 2) (by decide) .nil
  set al := homog (evalP (rrAl P 3)) (rrN0 3 NN) (rrD0 3 DD)
  set be := homog (evalP (rrBe P 3)) (rrN0 3 NN) (rrD0 3 DD)
  set ga := homog (evalP (rrGa P 3)) (rrN0 3 NN) (rrD0 3 DD)
  set de := homog (evalP (rrDe P 3)) (rrN0 3 NN) (rrD0 3 DD)
  by_cases c1 : al = 0 ∧ be = 0
  · by_cases c2 : ga = 0 ∧ de = 0
    · have e56 : rename (faceMap 2) n = rename (faceMap 1) n :=
        rename_congr_vars fun i hi ↦ by have := hn hi; fin_cases i <;> simp_all <;> decide
      have e56' : rename (faceMap 2) d = rename (faceMap 1) d :=
        rename_congr_vars fun i hi ↦ by have := hd hi; fin_cases i <;> simp_all <;> decide
      have hP := rr_hyper_step hMA (u := 3) (a := 5) (b := 6) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (n := NN) (d := DD)
        (by simp [hNN, rrUN, s14N, e56]) (by simp [hDD, rrUD, s14D, e56'])
        (V := s14V {0, 1} 0) (J := insert 4 (insert 5 (insert 2 (insert 1 (insert 0 ∅)))))
        (by decide)
        (.cons 4 8 (by decide) (rMob_face hirr hMA hvars faceMap0_inj (s := 6) (by decide)) (by decide) <|
          .cons 5 0 (by decide) (rMob_root faceMap1_inj (v := 0) hn0 hd0 h0) (by decide) <|
          .cons 2 6 (by decide) (rMob_X 6) (by decide) <| .cons 1 5 (by decide) (rMob_X 5) (by decide) <|
          .cons 0 1 (by decide) (rMob_X 1) (by decide) .nil)
        (fun j _ ↦ tab0 j)
        (by funext j; fin_cases j <;> simp [rrN0, rrMaskN, hNN, rrUN])
        (by funext j; fin_cases j <;> simp [rrD0, rrMaskD, hDD, rrUD])
        (by
          intro G hG
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hG
          rcases hG with rfl | rfl | rfl | rfl
          · exact c1.1
          · exact c1.2
          · exact c2.1
          · exact c2.2)
      exact w2_hyper_contra hirr hvars hMA (u := 6) (w := 5) (by decide) (by decide) (by decide) hP
    · exact key (-de) ga (f10 _).neg (f10 _) (fun h ↦ c2 ⟨h.2, neg_eq_zero.mp h.1⟩)
        (by linear_combination E0)
  · exact key (-be) al (f10 _).neg (f10 _) (fun h ↦ c1 ⟨h.2, neg_eq_zero.mp h.1⟩)
      (by linear_combination E1)

/-- **Lemma G2.** If the diagonal root `r₂` is free of its own slot `X₅`, then it is free of
`X₀, X₄, X₆`. -/
theorem w2_G2 (h5 : w2Wr 5 (w2A2 P) (w2B2 P) = 0) :
    w2Wr 0 (w2A2 P) (w2B2 P) = 0 ∧ w2Wr 4 (w2A2 P) (w2B2 P) = 0 ∧
      w2Wr 6 (w2A2 P) (w2B2 P) = 0 := by
  obtain ⟨⟨hNm, hNv⟩, ⟨hDm, hDv⟩⟩ := pmv_w2N2 hMA
  have hne := w2_pair2_ne hirr hvars hMA hW.1
  obtain ⟨n1, d1, hne1, hpar1, hv1, hv1', hdeg1, hdeg1'⟩ :=
    exists_parallel_spec {5} _ _ (fun v hv ↦ by
      rw [Finset.mem_singleton] at hv; subst hv; exact ⟨hNm 5, hDm 5, h5⟩) hne
  have hs1 : n1.vars ⊆ {0, 1, 4, 6} :=
    (hv1.trans (Finset.sdiff_subset_sdiff hNv le_rfl)).trans (by decide)
  have hs1' : d1.vars ⊆ {0, 1, 4, 6} :=
    (hv1'.trans (Finset.sdiff_subset_sdiff hDv le_rfl)).trans (by decide)
  have w6 := s14_wr6 hirr hvars hMA hGA hW hne1 hpar1 hs1 hs1' ((hdeg1 6).trans (hNm 6))
    ((hdeg1' 6).trans (hDm 6))
  have w4 := s14_wr4 hirr hvars hMA hGA hW hne1 hpar1 hs1 hs1' ((hdeg1 4).trans (hNm 4))
    ((hdeg1' 4).trans (hDm 4))
  have W6 := w2Wr_transfer hne1 hpar1 ((hdeg1 6).trans (hNm 6)) ((hdeg1' 6).trans (hDm 6)) w6
  have W4 := w2Wr_transfer hne1 hpar1 ((hdeg1 4).trans (hNm 4)) ((hdeg1' 4).trans (hDm 4)) w4
  obtain ⟨n2, d2, hne2, hpar2, hv2, hv2', hdeg2, hdeg2'⟩ :=
    exists_parallel_spec {4, 5, 6} _ _ (fun v hv ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨hNm 4, hDm 4, W4⟩
      · exact ⟨hNm 5, hDm 5, h5⟩
      · exact ⟨hNm 6, hDm 6, W6⟩) hne
  have hs2 : n2.vars ⊆ {0, 1} :=
    (hv2.trans (Finset.sdiff_subset_sdiff hNv le_rfl)).trans (by decide)
  have hs2' : d2.vars ⊆ {0, 1} :=
    (hv2'.trans (Finset.sdiff_subset_sdiff hDv le_rfl)).trans (by decide)
  have w0 := s14_wr0 hirr hvars hMA hGA hW hne2 hpar2 hs2 hs2' ((hdeg2 0).trans (hNm 0))
    ((hdeg2' 0).trans (hDm 0))
  exact ⟨w2Wr_transfer hne2 hpar2 ((hdeg2 0).trans (hNm 0)) ((hdeg2' 0).trans (hDm 0)) w0, W4, W6⟩

end G2

end

end IntegrableSystems.CubeType.O2DirectPhase3
