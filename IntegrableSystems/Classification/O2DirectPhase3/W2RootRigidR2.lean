module

public import IntegrableSystems.Classification.O2DirectPhase3.W2RootRigidS14

/-!
# Phase 3 (`W2RootRigidR2`): lemmas G4, G5 and the rigidity of `r₂`

Lane P6 (`docs/conjectures/o2-direct-phase3.md` §5.4).

* Slice `S₁₃ = {x₁ = x₃}`: face `123` is degenerate of type 2 (root `r₂`), face `134` of type 3
  (root `r₃`). **G4** (`w2_G4`): if `r₂` depends on `X₅`, then `r₃` depends on `X₄`.
* Triple slice `V′ = {x₁ = x₂ = x₄}`, reached inside `S₁₄` (correction C4): face `123` carries `r₃`,
  faces `124, 134, 234` carry `r₂`. **G5** (`w2_G5`): if `r₂` depends on `X₅` and `r₃` on `X₄`, then
  `r₂` is free of `X₄, X₆`.
* `w2_r2_rigid`: G2, or G4 then G5.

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

/-! ## §1. The slice `S₁₃` -/

/-- Lower face `234` on `S₁₃` (injective; slot `7` is a dummy). -/
def rrK234 : Fin 8 → Fin 11 := ![0, 2, 1, 4, 8, 9, 10, 3]

theorem rrK234_inj : Injective rrK234 := by decide

/-- Raw coordinates on `S₁₃`. -/
def s13X : Fin 11 → MvPolynomial (Fin 11) K := fun c ↦ X (rrT3 c)

/-- Lower numerators on `S₁₃`: `r₂` (full) at face `123`, a reduced `r₃` pair `(n, d)` at `134`. -/
def s13N (P n : MvPolynomial (Fin 8) K) : Fin 4 → MvPolynomial (Fin 11) K :=
  ![-rename (faceMap 0) (w2A2 P), -rename (faceMap 1) (evalVarZero 7 P), -rename (faceMap 2) n,
    -rename rrK234 (evalVarZero 7 P)]

/-- Lower denominators on `S₁₃`. -/
def s13D (P d : MvPolynomial (Fin 8) K) : Fin 4 → MvPolynomial (Fin 11) K :=
  ![rename (faceMap 0) (w2B2 P), rename (faceMap 1) (pderiv 7 P), rename (faceMap 2) d,
    rename rrK234 (pderiv 7 P)]

/-- **(★) on `S₁₃`.** -/
theorem s13_cross [Infinite K] {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
    (hvars : P.vars = Finset.univ) (hMA : PolyMA P) (hGA : GenericAgree (evalP P)) (hW : MemW2 P)
    {n d : MvPolynomial (Fin 8) K} (hnd : ¬(n = 0 ∧ d = 0))
    (hpar : (w2A1 P + w2A2 P) * d = n * (w2B1 P + w2B2 P)) :
    RCross P s13X (s13N P n) (s13D P d) := by
  have h0 := (rCross_of_genericAgree hMA hGA).map (rename rrT3)
  have hξ : (rename rrT3 : MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 11) K) ∘ X = s13X :=
    funext fun c ↦ by simp [s13X]
  rw [hξ] at h0
  obtain ⟨l, m, hl, hm, e1, e2⟩ := par_scalars (w2_pair3_ne hirr hvars hMA hW.1) hnd hpar
  obtain ⟨t0n, t0d⟩ := slice_lower_type2 hMA hW.1 rrT3 0 (faceMap 0) 2 1 (by decide) (by decide)
    (by decide) (by decide)
  obtain ⟨t1n, t1d⟩ := slice_lower_generic hMA (P := P) rrT3 1 (faceMap 1) (by decide)
  obtain ⟨t2n, t2d⟩ := slice_lower_type3 hMA hW.1 rrT3 2 (faceMap 2) 1 4 (by decide) (by decide)
    (by decide) (by decide)
  obtain ⟨t3n, t3d⟩ := slice_lower_generic hMA (P := P) rrT3 3 rrK234 (by decide)
  have r1 := congrArg (rename (faceMap 2) : MvPolynomial (Fin 8) K →ₐ[K] _) e1
  have r2 := congrArg (rename (faceMap 2) : MvPolynomial (Fin 8) K →ₐ[K] _) e2
  simp only [map_mul] at r1 r2
  refine h0.replace ![1, 1, rename (faceMap 2) l, 1]
    ![X 2 - X 1, 1, (X 1 - X 4) * rename (faceMap 2) m, 1] ?_ ?_ ?_
  · intro ℓ; fin_cases ℓ
    · exact X_sub_X_ne_zero' (by decide)
    · exact one_ne_zero
    · exact mul_ne_zero (X_sub_X_ne_zero' (by decide)) (rename_ne_zero_of faceMap2_inj hm)
    · exact one_ne_zero
  · intro ℓ; fin_cases ℓ
    · show 1 * rename rrT3 (-lowerB (evalP P) 0) = (X 2 - X 1) * -rename (faceMap 0) (w2A2 P)
      rw [map_neg, t0n]; ring
    · show 1 * rename rrT3 (-lowerB (evalP P) 1) = 1 * -rename (faceMap 1) (evalVarZero 7 P)
      rw [map_neg, t1n]
    · show rename (faceMap 2) l * rename rrT3 (-lowerB (evalP P) 2) =
        ((X 1 - X 4) * rename (faceMap 2) m) * -rename (faceMap 2) n
      rw [map_neg, t2n]; linear_combination (-(X 1 - X 4 : MvPolynomial (Fin 11) K)) * r1
    · show 1 * rename rrT3 (-lowerB (evalP P) 3) = 1 * -rename rrK234 (evalVarZero 7 P)
      rw [map_neg, t3n]
  · intro ℓ; fin_cases ℓ
    · show 1 * rename rrT3 (lowerA (evalP P) 0) = (X 2 - X 1) * rename (faceMap 0) (w2B2 P)
      rw [t0d]; ring
    · show 1 * rename rrT3 (lowerA (evalP P) 1) = 1 * rename (faceMap 1) (pderiv 7 P)
      rw [t1d]
    · show rename (faceMap 2) l * rename rrT3 (lowerA (evalP P) 2) =
        ((X 1 - X 4) * rename (faceMap 2) m) * rename (faceMap 2) d
      rw [t2d]; linear_combination (X 1 - X 4 : MvPolynomial (Fin 11) K) * r2
    · show 1 * rename rrT3 (lowerA (evalP P) 3) = 1 * rename rrK234 (pderiv 7 P)
      rw [t3d]

/-- The lower-pair table on `S₁₃`. -/
def s13Vρ (W : Finset (Fin 8)) : Fin 4 → Finset (Fin 11) :=
  ![({0, 1, 4, 5, 6} : Finset (Fin 8)).image (faceMap 0),
    ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 8)).image (faceMap 1), W.image (faceMap 2),
    ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 8)).image rrK234]

/-- The table of `S₁₃`. -/
def s13V (W : Finset (Fin 8)) : Fin 4 → Fin 8 → Finset (Fin 11) :=
  rrUV (fun c ↦ {rrT3 c}) (s13Vρ W)

theorem s13_tab {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) {n d : MvPolynomial (Fin 8) K}
    {W : Finset (Fin 8)} (hn : n.vars ⊆ W) (hd : d.vars ⊆ W) (i : Fin 4) (j : Fin 8) :
    (rrUN s13X (s13N P n) 0 i j).vars ⊆ s13V W i j ∧ (rrUD (s13D P d) 1 i j).vars ⊆ s13V W i j := by
  refine rr_tab (vars_sliceX rrT3) (fun ℓ ↦ ?_) (fun ℓ ↦ ?_) i j
  · fin_cases ℓ
    · exact vars_neg_rename_sub (vars_w2N2 P) subset_rfl
    · exact vars_neg_rename_sub (vars_face_B P) subset_rfl
    · exact vars_neg_rename_sub hn subset_rfl
    · exact vars_neg_rename_sub (vars_face_B P) subset_rfl
  · fin_cases ℓ
    · exact vars_rename_sub' (vars_w2D2 P) subset_rfl
    · exact vars_rename_sub' (vars_face_A hMA) subset_rfl
    · exact vars_rename_sub' hd subset_rfl
    · exact vars_rename_sub' (vars_face_A hMA) subset_rfl

/-! ## §2. The triple slice `V′` -/

/-- The substitution `x₂ ↦ x₁`, applied on `S₁₄`. -/
def rrT2 : Fin 11 → Fin 11 := ![0, 1, 1, 3, 4, 5, 6, 7, 8, 9, 10]
/-- The substitution `x₂, x₄ ↦ x₁`. -/
def rrTV' : Fin 11 → Fin 11 := ![0, 1, 1, 3, 1, 5, 6, 7, 8, 9, 10]

/-- Raw coordinates on `V′`. -/
def vpX : Fin 11 → MvPolynomial (Fin 11) K := fun c ↦ X (rrTV' c)

/-- Lower numerators on `V′`: `r₃` at face `123`, `r₂` at faces `124, 134, 234`. -/
def vpN (P : MvPolynomial (Fin 8) K) : Fin 4 → MvPolynomial (Fin 11) K :=
  ![-rename (faceMap 0) (w2A1 P + w2A2 P), -rename (faceMap 1) (w2A2 P),
    -rename (faceMap 2) (w2A2 P), -rename rrG234 (w2A2 P)]

/-- Lower denominators on `V′`. -/
def vpD (P : MvPolynomial (Fin 8) K) : Fin 4 → MvPolynomial (Fin 11) K :=
  ![rename (faceMap 0) (w2B1 P + w2B2 P), rename (faceMap 1) (w2B2 P),
    rename (faceMap 2) (w2B2 P), rename rrG234 (w2B2 P)]

/-- **(★) on `V′`**, reached inside `S₁₄`. -/
theorem vp_cross [Infinite K] {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
    (hvars : P.vars = Finset.univ) (hMA : PolyMA P) (hGA : GenericAgree (evalP P)) (hW : MemW2 P) :
    RCross P vpX (vpN P) (vpD P) := by
  have hne := w2_pair2_ne hirr hvars hMA hW.1
  have h0 := (s14_cross hirr hvars hMA hGA hW hne (by ring)).map (rename rrT2)
  have hξ : (rename rrT2 : MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 11) K) ∘ s14X = vpX := by
    funext c; fin_cases c <;> simp [s14X, vpX, rrT2, rrT14, rrTV']
  rw [hξ] at h0
  obtain ⟨t0n, t0d⟩ := rename_type3_at hMA hW.1 (rrT2 ∘ faceMap 0) (faceMap 0) 1 3 (by decide)
    (by decide) (by decide) (by decide)
  obtain ⟨t3n, t3d⟩ := rename_type2_at hMA hW.1 (rrT2 ∘ rrH234) rrG234 3 1 (by decide)
    (by decide) (by decide) (by decide)
  have f1n := rename_rename_fix (τ := rrT2) (f := faceMap 1) (vars_w2N2 P) (by decide)
  have f2n := rename_rename_fix (τ := rrT2) (f := faceMap 2) (vars_w2N2 P) (by decide)
  have f1d := rename_rename_fix (τ := rrT2) (f := faceMap 1) (vars_w2D2 P) (by decide)
  have f2d := rename_rename_fix (τ := rrT2) (f := faceMap 2) (vars_w2D2 P) (by decide)
  refine h0.replace 1 ![X 1 - X 3, 1, 1, X 3 - X 1] ?_ ?_ ?_
  · intro ℓ; fin_cases ℓ
    · exact X_sub_X_ne_zero' (by decide)
    · exact one_ne_zero
    · exact one_ne_zero
    · exact X_sub_X_ne_zero' (by decide)
  · intro ℓ; fin_cases ℓ
    · show 1 * rename rrT2 (-rename (faceMap 0) (evalVarZero 7 P)) =
        (X 1 - X 3) * -rename (faceMap 0) (w2A1 P + w2A2 P)
      rw [map_neg, rename_rename, t0n]; ring
    · show 1 * rename rrT2 (-rename (faceMap 1) (w2A2 P)) = 1 * -rename (faceMap 1) (w2A2 P)
      rw [map_neg, f1n]
    · show 1 * rename rrT2 (-rename (faceMap 2) (w2A2 P)) = 1 * -rename (faceMap 2) (w2A2 P)
      rw [map_neg, f2n]
    · show 1 * rename rrT2 (-rename rrH234 (evalVarZero 7 P)) =
        (X 3 - X 1) * -rename rrG234 (w2A2 P)
      rw [map_neg, rename_rename, t3n]; ring
  · intro ℓ; fin_cases ℓ
    · show 1 * rename rrT2 (rename (faceMap 0) (pderiv 7 P)) =
        (X 1 - X 3) * rename (faceMap 0) (w2B1 P + w2B2 P)
      rw [rename_rename, t0d]; ring
    · show 1 * rename rrT2 (rename (faceMap 1) (w2B2 P)) = 1 * rename (faceMap 1) (w2B2 P)
      rw [f1d]
    · show 1 * rename rrT2 (rename (faceMap 2) (w2B2 P)) = 1 * rename (faceMap 2) (w2B2 P)
      rw [f2d]
    · show 1 * rename rrT2 (rename rrH234 (pderiv 7 P)) = (X 3 - X 1) * rename rrG234 (w2B2 P)
      rw [rename_rename, t3d]; ring

/-- The lower-pair table on `V′`. -/
def vpVρ : Fin 4 → Finset (Fin 11) :=
  ![({0, 1, 4, 5, 6} : Finset (Fin 8)).image (faceMap 0),
    ({0, 1, 4, 5, 6} : Finset (Fin 8)).image (faceMap 1),
    ({0, 1, 4, 5, 6} : Finset (Fin 8)).image (faceMap 2),
    ({0, 1, 4, 5, 6} : Finset (Fin 8)).image rrG234]

/-- The table of `V′`. -/
def vpV : Fin 4 → Fin 8 → Finset (Fin 11) := rrUV (fun c ↦ {rrTV' c}) vpVρ

theorem vp_tab (P : MvPolynomial (Fin 8) K) (i : Fin 4) (j : Fin 8) :
    (rrUN vpX (vpN P) 0 i j).vars ⊆ vpV i j ∧ (rrUD (vpD P) 1 i j).vars ⊆ vpV i j := by
  refine rr_tab (vars_sliceX rrTV') (fun ℓ ↦ ?_) (fun ℓ ↦ ?_) i j
  · fin_cases ℓ
    · exact vars_neg_rename_sub (vars_w2N3 P) subset_rfl
    · exact vars_neg_rename_sub (vars_w2N2 P) subset_rfl
    · exact vars_neg_rename_sub (vars_w2N2 P) subset_rfl
    · exact vars_neg_rename_sub (vars_w2N2 P) subset_rfl
  · fin_cases ℓ
    · exact vars_rename_sub' (vars_w2D3 P) subset_rfl
    · exact vars_rename_sub' (vars_w2D2 P) subset_rfl
    · exact vars_rename_sub' (vars_w2D2 P) subset_rfl
    · exact vars_rename_sub' (vars_w2D2 P) subset_rfl

/-! ## §3. Lemmas G4, G5 -/

section G45

variable [Infinite K] {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
  (hvars : P.vars = Finset.univ) (hMA : PolyMA P) (hGA : GenericAgree (evalP P)) (hW : MemW2 P)
include hirr hvars hMA hGA hW

/-- **Lemma G4.** If `r₂` depends on its own slot `X₅`, then `r₃` depends on its own slot `X₄`. -/
theorem w2_G4 (h5 : w2Wr 5 (w2A2 P) (w2B2 P) ≠ 0) :
    w2Wr 4 (w2A1 P + w2A2 P) (w2B1 P + w2B2 P) ≠ 0 := by
  intro h4
  obtain ⟨⟨hNm, hNv⟩, ⟨hDm, hDv⟩⟩ := pmv_w2N3 hMA
  obtain ⟨⟨hN2m, -⟩, ⟨hD2m, -⟩⟩ := pmv_w2N2 hMA
  have hne := w2_pair3_ne hirr hvars hMA hW.1
  obtain ⟨n, d, hnd, hpar, hv, hv', -, -⟩ :=
    exists_parallel_spec {4} _ _ (fun v hv ↦ by
      rw [Finset.mem_singleton] at hv; subst hv; exact ⟨hNm 4, hDm 4, h4⟩) hne
  have hn : n.vars ⊆ {0, 1, 5, 6} :=
    (hv.trans (Finset.sdiff_subset_sdiff hNv le_rfl)).trans (by decide)
  have hd : d.vars ⊆ {0, 1, 5, 6} :=
    (hv'.trans (Finset.sdiff_subset_sdiff hDv le_rfl)).trans (by decide)
  have hX := s13_cross hirr hvars hMA hGA hW hnd hpar
  have tab1 := s13_tab hMA hn hd 1
  have tab3 := s13_tab hMA hn hd 3
  by_cases hW4 : rrWB P s13X (s13N P n) (s13D P d) 3 = 0 ∧ rrWA P s13X (s13N P n) (s13D P d) 3 = 0
  · have hD := rrDel_of_zero hMA (u := 5) (by decide) (n := rrUN s13X (s13N P n) 0 3)
      (d := rrUD (s13D P d) 1 3) (by rw [← rrWB_eq]; exact hW4.1) (by rw [← rrWA_eq]; exact hW4.2)
      (pair_rename_ne faceMap2_inj hnd)
    refine rrDel_ne_zero hirr hMA hvars (u := 5) (by decide) (V := s13V {0, 1, 5, 6} 3)
      (J := insert 6 (insert 4 (insert 3 (insert 2 (insert 1 (insert 0 ∅)))))) (by decide) ?_
      (fun j _ ↦ tab3 j) hD
    exact .cons 6 8 (by decide) (rMob_face hirr hMA hvars rrK234_inj (s := 4) (by decide)) (by decide) <|
      .cons 4 5 (by decide) (rMob_face hirr hMA hvars faceMap1_inj (s := 4) (by decide)) (by decide) <|
      .cons 3 10 (by decide) (rMob_X 10) (by decide) <| .cons 2 9 (by decide) (rMob_X 9) (by decide) <|
      .cons 1 7 (by decide) (rMob_X 7) (by decide) <| .cons 0 4 (by decide) (rMob_X 4) (by decide) .nil
  · have hr := rr_root hMA hX 1 3
    obtain ⟨fB, fA⟩ := rFree_rrWB (P := P) (c := 6) tab3 (by decide)
    have hD := rrDel_of_moving' hMA (u := 4) (by decide) (c := 6)
      (n := rrUN s13X (s13N P n) 0 1) (d := rrUD (s13D P d) 1 1)
      (rMob_root faceMap0_inj (v := 5) (hN2m 5) (hD2m 5) h5)
      (rFree_of_table (fun j ↦ (tab1 j).1) (by decide)) (rFree_of_table (fun j ↦ (tab1 j).2) (by decide))
      fB.neg fA (fun h ↦ hW4 ⟨neg_eq_zero.mp h.1, h.2⟩) hr
    refine rrDel_ne_zero hirr hMA hvars (u := 4) (by decide) (V := s13V {0, 1, 5, 6} 1)
      (J := insert 6 (insert 5 (insert 3 (insert 2 (insert 1 (insert 0 ∅)))))) (by decide) ?_
      (fun j _ ↦ tab1 j) hD
    exact .cons 6 10 (by decide) (rMob_face hirr hMA hvars rrK234_inj (s := 6) (by decide)) (by decide) <|
      .cons 5 7 (by decide) (rMob_face hirr hMA hvars faceMap1_inj (s := 5) (by decide)) (by decide) <|
      .cons 3 9 (by decide) (rMob_X 9) (by decide) <| .cons 2 8 (by decide) (rMob_X 8) (by decide) <|
      .cons 1 5 (by decide) (rMob_X 5) (by decide) <| .cons 0 2 (by decide) (rMob_X 2) (by decide) .nil

/-- On `V′`, if `r₂` depends on `X₅` and `r₃` on `X₄`, the upper vectors of cubes `1, 4` vanish. -/
theorem vp_W_zero (h5 : w2Wr 5 (w2A2 P) (w2B2 P) ≠ 0)
    (h4 : w2Wr 4 (w2A1 P + w2A2 P) (w2B1 P + w2B2 P) ≠ 0) (i : Fin 4) (hi : i ≠ 2) :
    rrWB P vpX (vpN P) (vpD P) i = 0 ∧ rrWA P vpX (vpN P) (vpD P) i = 0 := by
  obtain ⟨⟨hNm, -⟩, ⟨hDm, -⟩⟩ := pmv_w2N3 hMA
  obtain ⟨⟨hN2m, -⟩, ⟨hD2m, -⟩⟩ := pmv_w2N2 hMA
  have hX := vp_cross hirr hvars hMA hGA hW
  by_contra hne
  have hr := rr_root hMA hX 2 i
  have tab2 := vp_tab P 2
  have tabi := vp_tab P i
  obtain ⟨fB, fA⟩ := rFree_rrWB (P := P) (c := 3) tabi (by fin_cases i <;> simp at hi ⊢ <;> decide)
  have hD := rrDel_of_moving hMA (u := 0) (by decide) (c := 3) (α := 1) (β := 0) (γ := 0) (δ := 1)
    (rFree_one 3) (rFree_zero 3) (rFree_zero 3) (rFree_one 3) (by simp)
    (by simp [rrUN, vpX, rrTV']) (by simp [rrUD])
    (rFree_of_table (fun j ↦ (tab2 j).1) (by decide)) (rFree_of_table (fun j ↦ (tab2 j).2) (by decide))
    fB.neg fA (fun h ↦ hne ⟨neg_eq_zero.mp h.1, h.2⟩) hr
  refine rrDel_ne_zero hirr hMA hvars (u := 0) (by decide) (V := vpV 2)
    (J := insert 6 (insert 5 (insert 4 (insert 3 (insert 2 (insert 1 ∅)))))) (by decide) ?_
    (fun j _ ↦ tab2 j) hD
  exact .cons 6 9 (by decide) (rMob_root rrG234_inj (v := 5) (hN2m 5) (hD2m 5) h5) (by decide) <|
    .cons 5 7 (by decide) (rMob_root faceMap2_inj (v := 5) (hN2m 5) (hD2m 5) h5) (by decide) <|
    .cons 4 5 (by decide) (rMob_root faceMap0_inj (v := 4) (hNm 4) (hDm 4) h4) (by decide) <|
    .cons 3 10 (by decide) (rMob_X 10) (by decide) <| .cons 2 8 (by decide) (rMob_X 8) (by decide) <|
    .cons 1 6 (by decide) (rMob_X 6) (by decide) .nil

/-- **Lemma G5.** If `r₂` depends on `X₅` and `r₃` depends on `X₄`, then `r₂` is free of `X₄, X₆`. -/
theorem w2_G5 (h5 : w2Wr 5 (w2A2 P) (w2B2 P) ≠ 0)
    (h4 : w2Wr 4 (w2A1 P + w2A2 P) (w2B1 P + w2B2 P) ≠ 0) :
    w2Wr 4 (w2A2 P) (w2B2 P) = 0 ∧ w2Wr 6 (w2A2 P) (w2B2 P) = 0 := by
  obtain ⟨⟨hN2m, -⟩, ⟨hD2m, -⟩⟩ := pmv_w2N2 hMA
  have hne3 := w2_pair3_ne hirr hvars hMA hW.1
  obtain ⟨hB0, hA0⟩ := vp_W_zero hirr hvars hMA hGA hW h5 h4 0 (by decide)
  obtain ⟨hB3, hA3⟩ := vp_W_zero hirr hvars hMA hGA hW h5 h4 3 (by decide)
  have tab0 := vp_tab P 0
  have tab3 := vp_tab P 3
  constructor
  · by_contra h42
    have hD := rrDel_of_zero hMA (u := 0) (by decide) (n := rrUN vpX (vpN P) 0 3)
      (d := rrUD (vpD P) 1 3) (by rw [← rrWB_eq]; exact hB3) (by rw [← rrWA_eq]; exact hA3)
      (fun h ↦ one_ne_zero h.2)
    refine rrDel_ne_zero hirr hMA hvars (u := 0) (by decide) (V := vpV 3)
      (J := insert 6 (insert 5 (insert 4 (insert 3 (insert 2 (insert 1 ∅)))))) (by decide) ?_
      (fun j _ ↦ tab3 j) hD
    exact .cons 6 8 (by decide) (rMob_root rrG234_inj (v := 4) (hN2m 4) (hD2m 4) h42) (by decide) <|
      .cons 5 6 (by decide) (rMob_root faceMap2_inj (v := 4) (hN2m 4) (hD2m 4) h42) (by decide) <|
      .cons 4 5 (by decide) (rMob_root faceMap1_inj (v := 4) (hN2m 4) (hD2m 4) h42) (by decide) <|
      .cons 3 10 (by decide) (rMob_X 10) (by decide) <| .cons 2 9 (by decide) (rMob_X 9) (by decide) <|
      .cons 1 7 (by decide) (rMob_X 7) (by decide) .nil
  · by_contra h6
    have hD := rrDel_of_zero hMA (u := 4) (by decide) (n := rrUN vpX (vpN P) 0 0)
      (d := rrUD (vpD P) 1 0) (by rw [← rrWB_eq]; exact hB0) (by rw [← rrWA_eq]; exact hA0)
      (pair_rename_ne faceMap0_inj hne3)
    refine rrDel_ne_zero hirr hMA hvars (u := 4) (by decide) (V := vpV 0)
      (J := insert 6 (insert 5 (insert 3 (insert 2 (insert 1 (insert 0 ∅)))))) (by decide) ?_
      (fun j _ ↦ tab0 j) hD
    exact .cons 6 10 (by decide) (rMob_root faceMap2_inj (v := 6) (hN2m 6) (hD2m 6) h6) (by decide) <|
      .cons 5 9 (by decide) (rMob_root faceMap1_inj (v := 6) (hN2m 6) (hD2m 6) h6) (by decide) <|
      .cons 3 7 (by decide) (rMob_X 7) (by decide) <| .cons 2 6 (by decide) (rMob_X 6) (by decide) <|
      .cons 1 5 (by decide) (rMob_X 5) (by decide) <| .cons 0 1 (by decide) (rMob_X 1) (by decide) .nil

/-- **Rigidity of `r₂`** (G2, or G4 and G5). -/
theorem w2_r2_rigid :
    w2Wr 4 (w2A2 P) (w2B2 P) = 0 ∧ w2Wr 6 (w2A2 P) (w2B2 P) = 0 ∧
      (w2Wr 5 (w2A2 P) (w2B2 P) = 0 → w2Wr 0 (w2A2 P) (w2B2 P) = 0) := by
  by_cases h5 : w2Wr 5 (w2A2 P) (w2B2 P) = 0
  · obtain ⟨h0, h4, h6⟩ := w2_G2 hirr hvars hMA hGA hW h5
    exact ⟨h4, h6, fun _ ↦ h0⟩
  · obtain ⟨h4, h6⟩ := w2_G5 hirr hvars hMA hGA hW h5 (w2_G4 hirr hvars hMA hGA hW h5)
    exact ⟨h4, h6, fun h ↦ absurd h h5⟩

end G45

end

end IntegrableSystems.CubeType.O2DirectPhase3
