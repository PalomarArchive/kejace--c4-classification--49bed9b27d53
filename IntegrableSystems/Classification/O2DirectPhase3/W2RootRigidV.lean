module

public import IntegrableSystems.Classification.O2DirectPhase3.W2RootRigidS12

/-!
# Phase 3 (`W2RootRigidV`): the triple slice `V = {x₁ = x₂ = x₃}` and lemma G3

Lane P6 (`docs/conjectures/o2-direct-phase3.md` §5.4, lemma G3, correction C4). The slice `V` is
reached inside `S₁₂` (setting `x₃ = x₁` in the reduced identity of `S₁₂`): all four lower values are
then the diagonal root `r₃` at `(x; x_{ij}, x_{ik}, x_{jk}; a)`.

**G3.** If `r₃` depends on its own slot `X₄`, then it is free of `X₅, X₆` (`w2_G3`).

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

/-- The substitution `x₃ ↦ x₁`. -/
def rrT3 : Fin 11 → Fin 11 := ![0, 1, 2, 1, 4, 5, 6, 7, 8, 9, 10]
/-- The substitution `x₂, x₃ ↦ x₁`. -/
def rrTV : Fin 11 → Fin 11 := ![0, 1, 1, 1, 4, 5, 6, 7, 8, 9, 10]
/-- The root coordinates of face `234` with `a = x₁`. -/
def rrG234 : Fin 8 → Fin 11 := ![0, 1, 2, 3, 8, 9, 10, 4]

theorem rrG234_inj : Injective rrG234 := by decide
theorem faceMap2_inj : Injective (faceMap 2) := faceMap_injective 2

/-- A renamed degenerate face of type 3. -/
theorem rename_type3_at {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (hodd : VanishOddDiag P)
    (h g : Fin 8 → Fin 11) (a b : Fin 11) (h21 : h 2 = h 1) (ha : h 1 = a) (hb : h 3 = b)
    (hg : ∀ i ∈ ({0, 1, 4, 5, 6} : Finset (Fin 8)), h i = g i) :
    rename h (evalVarZero 7 P) = (X a - X b) * rename g (w2A1 P + w2A2 P) ∧
      rename h (pderiv 7 P) = (X a - X b) * rename g (w2B1 P + w2B2 P) := by
  obtain ⟨e1, e2⟩ := rename_w2_type3 hMA hodd h21
  rw [ha, hb] at e1 e2
  rw [e1, e2, rename_congr_vars (f := h) (g := g) fun i hi ↦ hg i (vars_w2N3 P hi),
    rename_congr_vars (f := h) (g := g) fun i hi ↦ hg i (vars_w2D3 P hi)]
  exact ⟨rfl, rfl⟩

/-- A renamed degenerate face of type 2. -/
theorem rename_type2_at {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (hodd : VanishOddDiag P)
    (h g : Fin 8 → Fin 11) (a b : Fin 11) (h31 : h 3 = h 1) (ha : h 2 = a) (hb : h 1 = b)
    (hg : ∀ i ∈ ({0, 1, 4, 5, 6} : Finset (Fin 8)), h i = g i) :
    rename h (evalVarZero 7 P) = (X a - X b) * rename g (w2A2 P) ∧
      rename h (pderiv 7 P) = (X a - X b) * rename g (w2B2 P) := by
  obtain ⟨e1, e2⟩ := rename_w2_type2 hMA hodd h31
  rw [ha, hb] at e1 e2
  rw [e1, e2, rename_congr_vars (f := h) (g := g) fun i hi ↦ hg i (vars_w2N2 P hi),
    rename_congr_vars (f := h) (g := g) fun i hi ↦ hg i (vars_w2D2 P hi)]
  exact ⟨rfl, rfl⟩

/-- Renaming a renamed polynomial whose variables are fixed. -/
theorem rename_rename_fix {f : Fin 8 → Fin 11} {τ : Fin 11 → Fin 11} {p : MvPolynomial (Fin 8) K}
    {W : Finset (Fin 8)} (hp : p.vars ⊆ W) (h : ∀ i ∈ W, τ (f i) = f i) :
    rename τ (rename f p) = rename f p := by
  rw [rename_rename]; exact rename_congr_vars fun i hi ↦ h i (hp hi)

/-- Raw coordinates on `V`. -/
def vX : Fin 11 → MvPolynomial (Fin 11) K := fun c ↦ X (rrTV c)

/-- Lower numerators on `V` (all four are the root `r₃`). -/
def vN (P : MvPolynomial (Fin 8) K) : Fin 4 → MvPolynomial (Fin 11) K :=
  ![-rename (faceMap 0) (w2A1 P + w2A2 P), -rename (faceMap 1) (w2A1 P + w2A2 P),
    -rename (faceMap 2) (w2A1 P + w2A2 P), -rename rrG234 (w2A1 P + w2A2 P)]

/-- Lower denominators on `V`. -/
def vD (P : MvPolynomial (Fin 8) K) : Fin 4 → MvPolynomial (Fin 11) K :=
  ![rename (faceMap 0) (w2B1 P + w2B2 P), rename (faceMap 1) (w2B1 P + w2B2 P),
    rename (faceMap 2) (w2B1 P + w2B2 P), rename rrG234 (w2B1 P + w2B2 P)]

/-- **(★) on `V`**, reached inside `S₁₂`. -/
theorem v_cross [Infinite K] {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
    (hvars : P.vars = Finset.univ) (hMA : PolyMA P) (hGA : GenericAgree (evalP P)) (hW : MemW2 P) :
    RCross P vX (vN P) (vD P) := by
  have hne := w2_pair3_ne hirr hvars hMA hW.1
  have h0 := (s12_cross hirr hvars hMA hGA hW hne (by ring)).map (rename rrT3)
  have hξ : (rename rrT3 : MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 11) K) ∘ s12X = vX := by
    funext c; fin_cases c <;> simp [s12X, vX, rrT3, rrT12, rrTV]
  rw [hξ] at h0
  obtain ⟨t2n, t2d⟩ := rename_type3_at hMA hW.1 (rrT3 ∘ rrF134) (faceMap 2) 1 4 (by decide)
    (by decide) (by decide) (by decide)
  obtain ⟨t3n, t3d⟩ := rename_type3_at hMA hW.1 (rrT3 ∘ rrF234) rrG234 1 4 (by decide)
    (by decide) (by decide) (by decide)
  have f0n := rename_rename_fix (τ := rrT3) (f := faceMap 0) (vars_w2N3 P) (by decide)
  have f1n := rename_rename_fix (τ := rrT3) (f := faceMap 1) (vars_w2N3 P) (by decide)
  have f0d := rename_rename_fix (τ := rrT3) (f := faceMap 0) (vars_w2D3 P) (by decide)
  have f1d := rename_rename_fix (τ := rrT3) (f := faceMap 1) (vars_w2D3 P) (by decide)
  refine h0.replace 1 ![1, 1, X 1 - X 4, X 1 - X 4] ?_ ?_ ?_
  · intro ℓ; fin_cases ℓ
    · exact one_ne_zero
    · exact one_ne_zero
    · exact X_sub_X_ne_zero' (by decide)
    · exact X_sub_X_ne_zero' (by decide)
  · intro ℓ; fin_cases ℓ
    · show 1 * rename rrT3 (-rename (faceMap 0) (w2A1 P + w2A2 P)) =
        1 * -rename (faceMap 0) (w2A1 P + w2A2 P)
      rw [map_neg, f0n]
    · show 1 * rename rrT3 (-rename (faceMap 1) (w2A1 P + w2A2 P)) =
        1 * -rename (faceMap 1) (w2A1 P + w2A2 P)
      rw [map_neg, f1n]
    · show 1 * rename rrT3 (-rename rrF134 (evalVarZero 7 P)) =
        (X 1 - X 4) * -rename (faceMap 2) (w2A1 P + w2A2 P)
      rw [map_neg, rename_rename, t2n]; ring
    · show 1 * rename rrT3 (-rename rrF234 (evalVarZero 7 P)) =
        (X 1 - X 4) * -rename rrG234 (w2A1 P + w2A2 P)
      rw [map_neg, rename_rename, t3n]; ring
  · intro ℓ; fin_cases ℓ
    · show 1 * rename rrT3 (rename (faceMap 0) (w2B1 P + w2B2 P)) =
        1 * rename (faceMap 0) (w2B1 P + w2B2 P)
      rw [f0d]
    · show 1 * rename rrT3 (rename (faceMap 1) (w2B1 P + w2B2 P)) =
        1 * rename (faceMap 1) (w2B1 P + w2B2 P)
      rw [f1d]
    · show 1 * rename rrT3 (rename rrF134 (pderiv 7 P)) =
        (X 1 - X 4) * rename (faceMap 2) (w2B1 P + w2B2 P)
      rw [rename_rename, t2d]; ring
    · show 1 * rename rrT3 (rename rrF234 (pderiv 7 P)) =
        (X 1 - X 4) * rename rrG234 (w2B1 P + w2B2 P)
      rw [rename_rename, t3d]; ring

/-- The lower-pair table on `V`. -/
def vVρ : Fin 4 → Finset (Fin 11) :=
  ![({0, 1, 4, 5, 6} : Finset (Fin 8)).image (faceMap 0),
    ({0, 1, 4, 5, 6} : Finset (Fin 8)).image (faceMap 1),
    ({0, 1, 4, 5, 6} : Finset (Fin 8)).image (faceMap 2),
    ({0, 1, 4, 5, 6} : Finset (Fin 8)).image rrG234]

/-- The table of `V`. -/
def vV : Fin 4 → Fin 8 → Finset (Fin 11) := rrUV (fun c ↦ {rrTV c}) vVρ

theorem v_tab (P : MvPolynomial (Fin 8) K) (i : Fin 4) (j : Fin 8) :
    (rrUN vX (vN P) 0 i j).vars ⊆ vV i j ∧ (rrUD (vD P) 1 i j).vars ⊆ vV i j := by
  refine rr_tab (vars_sliceX rrTV) (fun ℓ ↦ ?_) (fun ℓ ↦ ?_) i j
  · fin_cases ℓ
    · exact vars_neg_rename_sub (vars_w2N3 P) subset_rfl
    · exact vars_neg_rename_sub (vars_w2N3 P) subset_rfl
    · exact vars_neg_rename_sub (vars_w2N3 P) subset_rfl
    · exact vars_neg_rename_sub (vars_w2N3 P) subset_rfl
  · fin_cases ℓ
    · exact vars_rename_sub' (vars_w2D3 P) subset_rfl
    · exact vars_rename_sub' (vars_w2D3 P) subset_rfl
    · exact vars_rename_sub' (vars_w2D3 P) subset_rfl
    · exact vars_rename_sub' (vars_w2D3 P) subset_rfl

section G3

variable [Infinite K] {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
  (hvars : P.vars = Finset.univ) (hMA : PolyMA P) (hGA : GenericAgree (evalP P)) (hW : MemW2 P)
include hirr hvars hMA hGA hW

/-- On `V`, if `r₃` depends on `X₄`, the upper vectors of cubes `1, 2` vanish. -/
theorem v_W_zero (h4 : w2Wr 4 (w2A1 P + w2A2 P) (w2B1 P + w2B2 P) ≠ 0) (i : Fin 4) (hi : i ≠ 3) :
    rrWB P vX (vN P) (vD P) i = 0 ∧ rrWA P vX (vN P) (vD P) i = 0 := by
  obtain ⟨⟨hNm, -⟩, ⟨hDm, -⟩⟩ := pmv_w2N3 hMA
  have hX := v_cross hirr hvars hMA hGA hW
  by_contra hne
  have hr := rr_root hMA hX 3 i
  have tab3 := v_tab P 3
  have tabi := v_tab P i
  obtain ⟨fB, fA⟩ := rFree_rrWB (P := P) (c := 4) tabi (by fin_cases i <;> simp at hi ⊢ <;> decide)
  have hD := rrDel_of_moving hMA (u := 0) (by decide) (c := 4) (α := 1) (β := 0) (γ := 0) (δ := 1)
    (rFree_one 4) (rFree_zero 4) (rFree_zero 4) (rFree_one 4) (by simp)
    (by simp [rrUN, vX, rrTV]) (by simp [rrUD])
    (rFree_of_table (fun j ↦ (tab3 j).1) (by decide)) (rFree_of_table (fun j ↦ (tab3 j).2) (by decide))
    fB.neg fA (fun h ↦ hne ⟨neg_eq_zero.mp h.1, h.2⟩) hr
  refine rrDel_ne_zero hirr hMA hvars (u := 0) (by decide) (V := vV 3)
    (J := insert 6 (insert 5 (insert 4 (insert 3 (insert 2 (insert 1 ∅)))))) (by decide) ?_
    (fun j _ ↦ tab3 j) hD
  exact .cons 6 8 (by decide) (rMob_root rrG234_inj (v := 4) (hNm 4) (hDm 4) h4) (by decide) <|
    .cons 5 6 (by decide) (rMob_root faceMap2_inj (v := 4) (hNm 4) (hDm 4) h4) (by decide) <|
    .cons 4 5 (by decide) (rMob_root faceMap1_inj (v := 4) (hNm 4) (hDm 4) h4) (by decide) <|
    .cons 3 10 (by decide) (rMob_X 10) (by decide) <| .cons 2 9 (by decide) (rMob_X 9) (by decide) <|
    .cons 1 7 (by decide) (rMob_X 7) (by decide) .nil

/-- **Lemma G3.** If `r₃` depends on its own slot `X₄`, then it is free of `X₅, X₆`. -/
theorem w2_G3 (h4 : w2Wr 4 (w2A1 P + w2A2 P) (w2B1 P + w2B2 P) ≠ 0) :
    w2Wr 5 (w2A1 P + w2A2 P) (w2B1 P + w2B2 P) = 0 ∧
      w2Wr 6 (w2A1 P + w2A2 P) (w2B1 P + w2B2 P) = 0 := by
  obtain ⟨⟨hNm, -⟩, ⟨hDm, -⟩⟩ := pmv_w2N3 hMA
  have hne := w2_pair3_ne hirr hvars hMA hW.1
  obtain ⟨hB0, hA0⟩ := v_W_zero hirr hvars hMA hGA hW h4 0 (by decide)
  obtain ⟨hB1, hA1⟩ := v_W_zero hirr hvars hMA hGA hW h4 1 (by decide)
  have tab0 := v_tab P 0
  have tab1 := v_tab P 1
  constructor
  · by_contra h5
    have hD := rrDel_of_zero hMA (u := 6) (by decide) (n := rrUN vX (vN P) 0 1)
      (d := rrUD (vD P) 1 1) (by rw [← rrWB_eq]; exact hB1) (by rw [← rrWA_eq]; exact hA1)
      (pair_rename_ne rrG234_inj hne)
    refine rrDel_ne_zero hirr hMA hvars (u := 6) (by decide) (V := vV 1)
      (J := insert 5 (insert 4 (insert 3 (insert 2 (insert 1 (insert 0 ∅)))))) (by decide) ?_
      (fun j _ ↦ tab1 j) hD
    exact .cons 5 7 (by decide) (rMob_root faceMap1_inj (v := 5) (hNm 5) (hDm 5) h5) (by decide) <|
      .cons 4 6 (by decide) (rMob_root faceMap0_inj (v := 5) (hNm 5) (hDm 5) h5) (by decide) <|
      .cons 3 9 (by decide) (rMob_X 9) (by decide) <| .cons 2 8 (by decide) (rMob_X 8) (by decide) <|
      .cons 1 5 (by decide) (rMob_X 5) (by decide) <| .cons 0 1 (by decide) (rMob_X 1) (by decide) .nil
  · by_contra h6
    have hD := rrDel_of_zero hMA (u := 0) (by decide) (n := rrUN vX (vN P) 0 0)
      (d := rrUD (vD P) 1 0) (by rw [← rrWB_eq]; exact hB0) (by rw [← rrWA_eq]; exact hA0)
      (fun h ↦ one_ne_zero h.2)
    refine rrDel_ne_zero hirr hMA hvars (u := 0) (by decide) (V := vV 0)
      (J := insert 6 (insert 5 (insert 4 (insert 3 (insert 2 (insert 1 ∅)))))) (by decide) ?_
      (fun j _ ↦ tab0 j) hD
    exact .cons 6 10 (by decide) (rMob_root faceMap2_inj (v := 6) (hNm 6) (hDm 6) h6) (by decide) <|
      .cons 5 9 (by decide) (rMob_root faceMap1_inj (v := 6) (hNm 6) (hDm 6) h6) (by decide) <|
      .cons 4 8 (by decide) (rMob_root faceMap0_inj (v := 6) (hNm 6) (hDm 6) h6) (by decide) <|
      .cons 3 7 (by decide) (rMob_X 7) (by decide) <| .cons 2 6 (by decide) (rMob_X 6) (by decide) <|
      .cons 1 5 (by decide) (rMob_X 5) (by decide) .nil

/-- **Rigidity of `r₃`** (G1 and G3). -/
theorem w2_r3_rigid :
    w2Wr 5 (w2A1 P + w2A2 P) (w2B1 P + w2B2 P) = 0 ∧
      w2Wr 6 (w2A1 P + w2A2 P) (w2B1 P + w2B2 P) = 0 ∧
      (w2Wr 4 (w2A1 P + w2A2 P) (w2B1 P + w2B2 P) = 0 →
        w2Wr 0 (w2A1 P + w2A2 P) (w2B1 P + w2B2 P) = 0) := by
  by_cases h4 : w2Wr 4 (w2A1 P + w2A2 P) (w2B1 P + w2B2 P) = 0
  · obtain ⟨h0, h5, h6⟩ := w2_G1 hirr hvars hMA hGA hW h4
    exact ⟨h5, h6, fun _ ↦ h0⟩
  · obtain ⟨h5, h6⟩ := w2_G3 hirr hvars hMA hGA hW h4
    exact ⟨h5, h6, fun h ↦ absurd h h4⟩

end G3

end

end IntegrableSystems.CubeType.O2DirectPhase3
