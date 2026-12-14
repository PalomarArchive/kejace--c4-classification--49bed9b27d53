module

public import IntegrableSystems.Classification.O2DirectPhase3.W2RootRigidSlice

/-!
# Phase 3 (`W2RootRigidS12`): the slice `S₁₂ = {x₁ = x₂}` and lemma G1

Lane P6 (`docs/conjectures/o2-direct-phase3.md` §5.4, lemma G1). On `S₁₂` the lower faces `123` and
`124` are degenerate of type 3; their values are the diagonal root `r₃ = -N₃/D₃` at
`(x; x₁₂, x₁₃, x₂₃; a)` and `(x; x₁₂, x₁₄, x₂₄; a)` (`a = x₁`). The pair `(N₃, D₃)` may be replaced by
any nonzero parallel pair `(n, d)` (`s12_cross`).

**G1.** If `r₃` is free of `X₄`, then it is free of `X₀, X₅, X₆` (`w2_G1`).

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

/-! ## §1. Slice data -/

/-- The coordinate substitution `x₂ ↦ x₁`. -/
def rrT12 : Fin 11 → Fin 11 := ![0, 1, 1, 3, 4, 5, 6, 7, 8, 9, 10]
/-- Lower face `134` on `S₁₂` (injective; slot `7` is a dummy). -/
def rrF134 : Fin 8 → Fin 11 := ![0, 1, 3, 4, 6, 7, 10, 2]
/-- Lower face `234` on `S₁₂` (injective; slot `7` is a dummy). -/
def rrF234 : Fin 8 → Fin 11 := ![0, 1, 3, 4, 8, 9, 10, 2]

theorem rrF134_inj : Injective rrF134 := by decide
theorem rrF234_inj : Injective rrF234 := by decide
theorem faceMap0_inj : Injective (faceMap 0) := faceMap_injective 0
theorem faceMap1_inj : Injective (faceMap 1) := faceMap_injective 1

/-- Lower face values on a slice: a generic face. -/
theorem slice_lower_generic [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (τ : Fin 11 → Fin 11) (ℓ : Fin 4) (f : Fin 8 → Fin 11)
    (hf : ∀ i ∈ ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 8)), τ (faceMap ℓ i) = f i) :
    rename τ (lowerB (evalP P) ℓ) = rename f (evalVarZero 7 P) ∧
      rename τ (lowerA (evalP P) ℓ) = rename f (pderiv 7 P) := by
  rw [lowerB_eq_rename hMA, lowerA_eq_rename hMA, rename_rename, rename_rename]
  exact ⟨rename_congr_vars fun i hi ↦ hf i (vars_face_B P hi),
    rename_congr_vars fun i hi ↦ hf i (vars_face_A hMA hi)⟩

/-- Lower face values on a slice: a degenerate face of type 3. -/
theorem slice_lower_type3 [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hodd : VanishOddDiag P) (τ : Fin 11 → Fin 11) (ℓ : Fin 4) (g : Fin 8 → Fin 11) (a b : Fin 11)
    (h21 : τ (faceMap ℓ 2) = τ (faceMap ℓ 1)) (ha : τ (faceMap ℓ 1) = a) (hb : τ (faceMap ℓ 3) = b)
    (hg : ∀ i ∈ ({0, 1, 4, 5, 6} : Finset (Fin 8)), τ (faceMap ℓ i) = g i) :
    rename τ (lowerB (evalP P) ℓ) = (X a - X b) * rename g (w2A1 P + w2A2 P) ∧
      rename τ (lowerA (evalP P) ℓ) = (X a - X b) * rename g (w2B1 P + w2B2 P) := by
  rw [lowerB_eq_rename hMA, lowerA_eq_rename hMA, rename_rename, rename_rename]
  obtain ⟨e1, e2⟩ := rename_w2_type3 hMA hodd (h := τ ∘ faceMap ℓ) h21
  simp only [comp_apply, ha, hb] at e1 e2
  rw [e1, e2, rename_congr_vars (f := τ ∘ faceMap ℓ) (g := g) fun i hi ↦ hg i (vars_w2N3 P hi),
    rename_congr_vars (f := τ ∘ faceMap ℓ) (g := g) fun i hi ↦ hg i (vars_w2D3 P hi)]
  exact ⟨rfl, rfl⟩

/-- Lower face values on a slice: a degenerate face of type 2. -/
theorem slice_lower_type2 [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hodd : VanishOddDiag P) (τ : Fin 11 → Fin 11) (ℓ : Fin 4) (g : Fin 8 → Fin 11) (a b : Fin 11)
    (h31 : τ (faceMap ℓ 3) = τ (faceMap ℓ 1)) (ha : τ (faceMap ℓ 2) = a) (hb : τ (faceMap ℓ 1) = b)
    (hg : ∀ i ∈ ({0, 1, 4, 5, 6} : Finset (Fin 8)), τ (faceMap ℓ i) = g i) :
    rename τ (lowerB (evalP P) ℓ) = (X a - X b) * rename g (w2A2 P) ∧
      rename τ (lowerA (evalP P) ℓ) = (X a - X b) * rename g (w2B2 P) := by
  rw [lowerB_eq_rename hMA, lowerA_eq_rename hMA, rename_rename, rename_rename]
  obtain ⟨e1, e2⟩ := rename_w2_type2 hMA hodd (h := τ ∘ faceMap ℓ) h31
  simp only [comp_apply, ha, hb] at e1 e2
  rw [e1, e2, rename_congr_vars (f := τ ∘ faceMap ℓ) (g := g) fun i hi ↦ hg i (vars_w2N2 P hi),
    rename_congr_vars (f := τ ∘ faceMap ℓ) (g := g) fun i hi ↦ hg i (vars_w2D2 P hi)]
  exact ⟨rfl, rfl⟩

/-- Raw coordinates on `S₁₂`. -/
def s12X : Fin 11 → MvPolynomial (Fin 11) K := fun c ↦ X (rrT12 c)

/-- Lower numerators on `S₁₂` with reduced pair `(n, d)` for `r₃`. -/
def s12N (P n : MvPolynomial (Fin 8) K) : Fin 4 → MvPolynomial (Fin 11) K :=
  ![-rename (faceMap 0) n, -rename (faceMap 1) n, -rename rrF134 (evalVarZero 7 P),
    -rename rrF234 (evalVarZero 7 P)]

/-- Lower denominators on `S₁₂`. -/
def s12D (P d : MvPolynomial (Fin 8) K) : Fin 4 → MvPolynomial (Fin 11) K :=
  ![rename (faceMap 0) d, rename (faceMap 1) d, rename rrF134 (pderiv 7 P), rename rrF234 (pderiv 7 P)]

theorem rename_ne_zero_of {f : Fin 8 → Fin 11} (hf : Injective f) {p : MvPolynomial (Fin 8) K}
    (hp : p ≠ 0) : rename f p ≠ 0 := fun h ↦ hp (rename_injective f hf (by rw [h, map_zero]))

/-- **(★) on `S₁₂`.** -/
theorem s12_cross [Infinite K] {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
    (hvars : P.vars = Finset.univ) (hMA : PolyMA P) (hGA : GenericAgree (evalP P)) (hW : MemW2 P)
    {n d : MvPolynomial (Fin 8) K} (hnd : ¬(n = 0 ∧ d = 0))
    (hpar : (w2A1 P + w2A2 P) * d = n * (w2B1 P + w2B2 P)) :
    RCross P s12X (s12N P n) (s12D P d) := by
  have h0 := (rCross_of_genericAgree hMA hGA).map (rename rrT12)
  have hξ : (rename rrT12 : MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 11) K) ∘ X = s12X :=
    funext fun c ↦ by simp [s12X]
  rw [hξ] at h0
  obtain ⟨l, m, hl, hm, e1, e2⟩ := par_scalars (w2_pair3_ne hirr hvars hMA hW.1) hnd hpar
  obtain ⟨t0n, t0d⟩ := slice_lower_type3 hMA hW.1 rrT12 0 (faceMap 0) 1 3 (by decide) (by decide)
    (by decide) (by decide)
  obtain ⟨t1n, t1d⟩ := slice_lower_type3 hMA hW.1 rrT12 1 (faceMap 1) 1 4 (by decide) (by decide)
    (by decide) (by decide)
  obtain ⟨t2n, t2d⟩ := slice_lower_generic hMA (P := P) rrT12 2 rrF134 (by decide)
  obtain ⟨t3n, t3d⟩ := slice_lower_generic hMA (P := P) rrT12 3 rrF234 (by decide)
  have r1 := congrArg (rename (faceMap 0) : MvPolynomial (Fin 8) K →ₐ[K] _) e1
  have r2 := congrArg (rename (faceMap 0) : MvPolynomial (Fin 8) K →ₐ[K] _) e2
  have r3 := congrArg (rename (faceMap 1) : MvPolynomial (Fin 8) K →ₐ[K] _) e1
  have r4 := congrArg (rename (faceMap 1) : MvPolynomial (Fin 8) K →ₐ[K] _) e2
  simp only [map_mul] at r1 r2 r3 r4
  refine h0.replace ![rename (faceMap 0) l, rename (faceMap 1) l, 1, 1]
    ![(X 1 - X 3) * rename (faceMap 0) m, (X 1 - X 4) * rename (faceMap 1) m, 1, 1] ?_ ?_ ?_
  · intro ℓ; fin_cases ℓ
    · exact mul_ne_zero (X_sub_X_ne_zero' (by decide)) (rename_ne_zero_of faceMap0_inj hm)
    · exact mul_ne_zero (X_sub_X_ne_zero' (by decide)) (rename_ne_zero_of faceMap1_inj hm)
    · exact one_ne_zero
    · exact one_ne_zero
  · intro ℓ; fin_cases ℓ
    · show rename (faceMap 0) l * rename rrT12 (-lowerB (evalP P) 0) =
        ((X 1 - X 3) * rename (faceMap 0) m) * -rename (faceMap 0) n
      rw [map_neg, t0n]; linear_combination (-(X 1 - X 3 : MvPolynomial (Fin 11) K)) * r1
    · show rename (faceMap 1) l * rename rrT12 (-lowerB (evalP P) 1) =
        ((X 1 - X 4) * rename (faceMap 1) m) * -rename (faceMap 1) n
      rw [map_neg, t1n]; linear_combination (-(X 1 - X 4 : MvPolynomial (Fin 11) K)) * r3
    · show 1 * rename rrT12 (-lowerB (evalP P) 2) = 1 * -rename rrF134 (evalVarZero 7 P)
      rw [map_neg, t2n]
    · show 1 * rename rrT12 (-lowerB (evalP P) 3) = 1 * -rename rrF234 (evalVarZero 7 P)
      rw [map_neg, t3n]
  · intro ℓ; fin_cases ℓ
    · show rename (faceMap 0) l * rename rrT12 (lowerA (evalP P) 0) =
        ((X 1 - X 3) * rename (faceMap 0) m) * rename (faceMap 0) d
      rw [t0d]; linear_combination (X 1 - X 3 : MvPolynomial (Fin 11) K) * r2
    · show rename (faceMap 1) l * rename rrT12 (lowerA (evalP P) 1) =
        ((X 1 - X 4) * rename (faceMap 1) m) * rename (faceMap 1) d
      rw [t1d]; linear_combination (X 1 - X 4 : MvPolynomial (Fin 11) K) * r4
    · show 1 * rename rrT12 (lowerA (evalP P) 2) = 1 * rename rrF134 (pderiv 7 P)
      rw [t2d]
    · show 1 * rename rrT12 (lowerA (evalP P) 3) = 1 * rename rrF234 (pderiv 7 P)
      rw [t3d]

/-! ## §2. Variable tables -/

/-- Variable table of the four upper cubes from tables of the raw coordinates and lower pairs. -/
def rrUV (VX : Fin 11 → Finset (Fin 11)) (Vρ : Fin 4 → Finset (Fin 11)) :
    Fin 4 → Fin 8 → Finset (Fin 11) :=
  ![![VX 1, VX 5, VX 6, VX 7, Vρ 0, Vρ 1, Vρ 2, ∅], ![VX 2, VX 5, VX 8, VX 9, Vρ 0, Vρ 1, Vρ 3, ∅],
    ![VX 3, VX 6, VX 8, VX 10, Vρ 0, Vρ 2, Vρ 3, ∅], ![VX 4, VX 7, VX 9, VX 10, Vρ 1, Vρ 2, Vρ 3, ∅]]

theorem rr_tab {ξ : Fin 11 → MvPolynomial (Fin 11) K} {ρn ρd : Fin 4 → MvPolynomial (Fin 11) K}
    {VX : Fin 11 → Finset (Fin 11)} {Vρ : Fin 4 → Finset (Fin 11)} (hX : ∀ c, (ξ c).vars ⊆ VX c)
    (hn : ∀ ℓ, (ρn ℓ).vars ⊆ Vρ ℓ) (hd : ∀ ℓ, (ρd ℓ).vars ⊆ Vρ ℓ) (i : Fin 4) (j : Fin 8) :
    (rrUN ξ ρn 0 i j).vars ⊆ rrUV VX Vρ i j ∧ (rrUD ρd 1 i j).vars ⊆ rrUV VX Vρ i j := by
  have z0 : ∀ V : Finset (Fin 11), (0 : MvPolynomial (Fin 11) K).vars ⊆ V := fun V ↦ by
    rw [vars_0]; exact Finset.empty_subset _
  have z1 : ∀ V : Finset (Fin 11), (1 : MvPolynomial (Fin 11) K).vars ⊆ V := fun V ↦ by
    rw [vars_one]; exact Finset.empty_subset _
  fin_cases i <;> fin_cases j
  · exact ⟨hX _, z1 _⟩
  · exact ⟨hX _, z1 _⟩
  · exact ⟨hX _, z1 _⟩
  · exact ⟨hX _, z1 _⟩
  · exact ⟨hn _, hd _⟩
  · exact ⟨hn _, hd _⟩
  · exact ⟨hn _, hd _⟩
  · exact ⟨z0 _, z1 _⟩
  · exact ⟨hX _, z1 _⟩
  · exact ⟨hX _, z1 _⟩
  · exact ⟨hX _, z1 _⟩
  · exact ⟨hX _, z1 _⟩
  · exact ⟨hn _, hd _⟩
  · exact ⟨hn _, hd _⟩
  · exact ⟨hn _, hd _⟩
  · exact ⟨z0 _, z1 _⟩
  · exact ⟨hX _, z1 _⟩
  · exact ⟨hX _, z1 _⟩
  · exact ⟨hX _, z1 _⟩
  · exact ⟨hX _, z1 _⟩
  · exact ⟨hn _, hd _⟩
  · exact ⟨hn _, hd _⟩
  · exact ⟨hn _, hd _⟩
  · exact ⟨z0 _, z1 _⟩
  · exact ⟨hX _, z1 _⟩
  · exact ⟨hX _, z1 _⟩
  · exact ⟨hX _, z1 _⟩
  · exact ⟨hX _, z1 _⟩
  · exact ⟨hn _, hd _⟩
  · exact ⟨hn _, hd _⟩
  · exact ⟨hn _, hd _⟩
  · exact ⟨z0 _, z1 _⟩

/-- Raw-coordinate table of a renaming slice. -/
theorem vars_sliceX (τ : Fin 11 → Fin 11) (c : Fin 11) :
    ((fun c ↦ (X (τ c) : MvPolynomial (Fin 11) K)) c).vars ⊆ {τ c} := by
  simp [vars_X]

/-- The lower-pair table on `S₁₂`. -/
def s12Vρ (W : Finset (Fin 8)) : Fin 4 → Finset (Fin 11) :=
  ![W.image (faceMap 0), W.image (faceMap 1), ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 8)).image rrF134,
    ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 8)).image rrF234]

/-- The table of `S₁₂`. -/
def s12V (W : Finset (Fin 8)) : Fin 4 → Fin 8 → Finset (Fin 11) :=
  rrUV (fun c ↦ {rrT12 c}) (s12Vρ W)

theorem s12_tab {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) {n d : MvPolynomial (Fin 8) K}
    {W : Finset (Fin 8)} (hn : n.vars ⊆ W) (hd : d.vars ⊆ W) (i : Fin 4) (j : Fin 8) :
    (rrUN s12X (s12N P n) 0 i j).vars ⊆ s12V W i j ∧ (rrUD (s12D P d) 1 i j).vars ⊆ s12V W i j := by
  refine rr_tab (vars_sliceX rrT12) (fun ℓ ↦ ?_) (fun ℓ ↦ ?_) i j
  · fin_cases ℓ
    · exact vars_neg_rename_sub hn subset_rfl
    · exact vars_neg_rename_sub hn subset_rfl
    · exact vars_neg_rename_sub (vars_face_B P) subset_rfl
    · exact vars_neg_rename_sub (vars_face_B P) subset_rfl
  · fin_cases ℓ
    · exact vars_rename_sub' hd subset_rfl
    · exact vars_rename_sub' hd subset_rfl
    · exact vars_rename_sub' (vars_face_A hMA) subset_rfl
    · exact vars_rename_sub' (vars_face_A hMA) subset_rfl

/-! ## §3. Generic helpers -/

theorem rFree_homog_upd {c : Fin 11} {n d : Fin 8 → MvPolynomial (Fin 11) K}
    {V : Fin 8 → Finset (Fin 11)} (htn : ∀ j, (n j).vars ⊆ V j) (htd : ∀ j, (d j).vars ⊆ V j)
    (hc : ∀ j, c ∉ V j) {a b : MvPolynomial (Fin 11) K} (ha : RFree c a) (hb : RFree c b)
    (Q : (Fin 8 → K) → K) : RFree c (homog Q (update n 7 a) (update d 7 b)) := by
  refine rFree_homog Q (fun j ↦ ?_) (fun j ↦ ?_)
  · by_cases h7 : j = 7
    · subst h7; rw [update_self]; exact ha
    · rw [update_of_ne h7]; exact rFree_of_vars (htn j) (hc j)
  · by_cases h7 : j = 7
    · subst h7; rw [update_self]; exact hb
    · rw [update_of_ne h7]; exact rFree_of_vars (htd j) (hc j)

theorem rFree_rrWB {c : Fin 11} {P : MvPolynomial (Fin 8) K} {ξ : Fin 11 → MvPolynomial (Fin 11) K}
    {ρn ρd : Fin 4 → MvPolynomial (Fin 11) K} {V : Fin 8 → Finset (Fin 11)} {i : Fin 4}
    (ht : ∀ j, (rrUN ξ ρn 0 i j).vars ⊆ V j ∧ (rrUD ρd 1 i j).vars ⊆ V j) (hc : ∀ j, c ∉ V j) :
    RFree c (rrWB P ξ ρn ρd i) ∧ RFree c (rrWA P ξ ρn ρd i) := by
  rw [rrWB_eq, rrWA_eq]
  exact ⟨rFree_homog_upd (fun j ↦ (ht j).1) (fun j ↦ (ht j).2) hc (rFree_zero c) (rFree_one c) _,
    rFree_homog_upd (fun j ↦ (ht j).1) (fun j ↦ (ht j).2) hc (rFree_one c) (rFree_zero c) _⟩

theorem rrDel_of_moving' {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) {u : Fin 8} (hu : u ≠ 7)
    {n d : Fin 8 → MvPolynomial (Fin 11) K} {c : Fin 11} {Tn Td : MvPolynomial (Fin 11) K}
    (hm : RMob c (n u) (d u))
    (hn : ∀ j, j ≠ u → j ≠ 7 → RFree c (n j)) (hd : ∀ j, j ≠ u → j ≠ 7 → RFree c (d j))
    (hTn : RFree c Tn) (hTd : RFree c Td) (hT : ¬(Tn = 0 ∧ Td = 0))
    (h : homog (evalP P) (update n 7 Tn) (update d 7 Td) = 0) : rrDel P u n d = 0 := by
  obtain ⟨α, β, γ, δ, fα, fβ, fγ, fδ, hdet, ha, hb⟩ := hm
  exact rrDel_of_moving hMA hu fα fβ fγ fδ hdet ha hb hn hd hTn hTd hT h

/-- The four coefficients of `P` in slots `u, 7` are multi-affine and free of `X_u, X₇`. -/
theorem rrCoef_facts {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (u : Fin 8) :
    ∀ G ∈ [rrAl P u, rrBe P u, rrGa P u, rrDe P u],
      PolyMA G ∧ u ∉ G.vars ∧ (7 : Fin 8) ∉ G.vars := by
  have hA : PolyMA (pderiv 7 P) := fun v ↦ (degreeOf_pderiv_le_self 7 v P).trans (hMA v)
  have hB : PolyMA (evalVarZero 7 P) := fun v ↦ by
    rw [evalVarZero_eq_evalSetZero]; exact (degreeOf_evalSetZero_le _ _ _).trans (hMA v)
  have v7A : (7 : Fin 8) ∉ (pderiv 7 P).vars := notMem_vars_pderiv_of_deg_le_one (hMA 7)
  have v7B : (7 : Fin 8) ∉ (evalVarZero 7 P).vars := notMem_vars_evalVarZero 7 P
  intro G hG
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hG
  rcases hG with rfl | rfl | rfl | rfl
  · exact ⟨fun v ↦ (degreeOf_pderiv_le_self u v _).trans (hA v),
      notMem_vars_pderiv_of_deg_le_one (hA u), fun h ↦ v7A (vars_pderiv_subset u _ h)⟩
  · exact ⟨fun v ↦ (degreeOf_pderiv_le_self u v _).trans (hB v),
      notMem_vars_pderiv_of_deg_le_one (hB u), fun h ↦ v7B (vars_pderiv_subset u _ h)⟩
  · exact ⟨fun v ↦ by
        rw [rrGa, evalVarZero_eq_evalSetZero]; exact (degreeOf_evalSetZero_le _ _ _).trans (hA v),
      notMem_vars_evalVarZero u _, fun h ↦ v7A (vars_evalVarZero_subset u _ h)⟩
  · exact ⟨fun v ↦ by
        rw [rrDe, evalVarZero_eq_evalSetZero]; exact (degreeOf_evalSetZero_le _ _ _).trans (hB v),
      notMem_vars_evalVarZero u _, fun h ↦ v7B (vars_evalVarZero_subset u _ h)⟩

/-- **Hyperplane step.** If the four slot-`(u, 7)` coefficient forms vanish on a pair vector with
equal pairs in slots `a, b` (and `b` resets to `(0, 1)` give a Möbius chain on `J`), then
`P|_{X_b = X_a} = 0`. -/
theorem rr_hyper_step {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) {u a b : Fin 8} (hu : u ≠ 7)
    (hab : a ≠ b) (hb7 : b ≠ 7) (hbu : b ≠ u) (hau : a ≠ u) (ha7 : a ≠ 7)
    {n d : Fin 8 → MvPolynomial (Fin 11) K} (hn : n b = n a) (hd : d b = d a)
    {V : Fin 8 → Finset (Fin 11)} {J : Finset (Fin 8)} (hJ : ∀ j, j ∈ J ↔ (j ≠ u ∧ j ≠ b ∧ j ≠ 7))
    (hch : RChain n d V J) (hV : ∀ j ∈ J, (n j).vars ⊆ V j ∧ (d j).vars ⊆ V j)
    (hmask : update (rrN0 u n) b 0 = rrMaskN J n) (hmask' : update (rrD0 u d) b 1 = rrMaskD J d)
    (h : ∀ G ∈ [rrAl P u, rrBe P u, rrGa P u, rrDe P u],
      homog (evalP G) (rrN0 u n) (rrD0 u d) = 0) :
    w2Sub b (X a) P = 0 := by
  have hn0 : rrN0 u n b = rrN0 u n a := by
    simp only [rrN0, update_of_ne hb7, update_of_ne hbu, update_of_ne ha7, update_of_ne hau, hn]
  have hd0 : rrD0 u d b = rrD0 u d a := by
    simp only [rrD0, update_of_ne hb7, update_of_ne hbu, update_of_ne ha7, update_of_ne hau, hd]
  have key : ∀ G ∈ [rrAl P u, rrBe P u, rrGa P u, rrDe P u],
      w2Sub b (X a) G = 0 := by
    intro G hG
    obtain ⟨hG1, hGu, hG7⟩ := rrCoef_facts hMA u G hG
    have hphi := rrPhi_hyper hab (hG1 b) hn0 hd0 (h G hG)
    rw [hmask, hmask'] at hphi
    rw [← rrF_hypL a b G (hG1 b)]
    by_contra hne
    refine rrPhi_ne_zero hch hV (rrHypL a b G) ?_ hne hphi
    intro p hp
    simp only [rrHypL, List.mem_cons, List.mem_nil_iff, or_false] at hp
    have hsub : ∀ {H : MvPolynomial (Fin 8) K}, H.vars ⊆ G.vars → b ∉ H.vars → H.vars ⊆ J :=
      fun {H} h1 h2 v hv ↦ (hJ v).mpr ⟨fun e ↦ hGu (e ▸ h1 hv), fun e ↦ h2 (e ▸ hv),
        fun e ↦ hG7 (e ▸ h1 hv)⟩
    rcases hp with rfl | rfl
    · refine ⟨fun v ↦ (degreeOf_pderiv_le_self b v G).trans (hG1 v), fun v ↦ ?_,
        hsub (vars_pderiv_subset b G) (notMem_vars_pderiv_of_deg_le_one (hG1 b)), ?_⟩
      · rw [degreeOf_X]; split_ifs <;> simp
      · rw [vars_X]; exact Finset.singleton_subset_iff.mpr ((hJ a).mpr ⟨hau, hab, ha7⟩)
    · refine ⟨fun v ↦ ?_, fun v ↦ by simp, hsub (vars_evalVarZero_subset b G)
        (notMem_vars_evalVarZero b G), by simp⟩
      rw [evalVarZero_eq_evalSetZero]; exact (degreeOf_evalSetZero_le _ _ _).trans (hG1 v)
  exact w2Sub_of_coeffs hMA hu hb7 hbu hau ha7 (key _ (by simp)) (key _ (by simp)) (key _ (by simp))
    (key _ (by simp))

/-! ## §4. Lemma G1 -/

section G1

variable [Infinite K] {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
  (hvars : P.vars = Finset.univ) (hMA : PolyMA P) (hGA : GenericAgree (evalP P)) (hW : MemW2 P)
include hirr hvars hMA hGA hW

/-- On `S₁₂`, the upper vector of cube `3` (`u₃`) is nonzero. -/
theorem s12_W3_ne {n d : MvPolynomial (Fin 8) K} (hnd : ¬(n = 0 ∧ d = 0))
    (hn : n.vars ⊆ {0, 1, 4, 5, 6}) (hd : d.vars ⊆ {0, 1, 4, 5, 6}) :
    ¬(rrWB P s12X (s12N P n) (s12D P d) 2 = 0 ∧ rrWA P s12X (s12N P n) (s12D P d) 2 = 0) := by
  rintro ⟨hB, hA⟩
  have h0 := rrDel_of_zero hMA (u := 4) (by decide) (n := rrUN s12X (s12N P n) 0 2)
    (d := rrUD (s12D P d) 1 2) (by rw [← rrWB_eq]; exact hB) (by rw [← rrWA_eq]; exact hA)
    (pair_rename_ne faceMap0_inj hnd)
  have tab := s12_tab hMA hn hd 2
  refine rrDel_ne_zero hirr hMA hvars (u := 4) (by decide) (V := s12V {0, 1, 4, 5, 6} 2)
    (J := insert 6 (insert 5 (insert 3 (insert 2 (insert 1 (insert 0 ∅)))))) (by decide) ?_
    (fun j _ ↦ tab j) h0
  exact .cons 6 9 (by decide) (rMob_face hirr hMA hvars rrF234_inj (s := 5) (by decide)) (by decide) <|
    .cons 5 7 (by decide) (rMob_face hirr hMA hvars rrF134_inj (s := 5) (by decide)) (by decide) <|
    .cons 3 10 (by decide) (rMob_X 10) (by decide) <| .cons 2 8 (by decide) (rMob_X 8) (by decide) <|
    .cons 1 6 (by decide) (rMob_X 6) (by decide) <| .cons 0 3 (by decide) (rMob_X 3) (by decide) .nil

/-- G1, `X₆`: a reduced root free of `X₄` is free of `X₆`. -/
theorem s12_wr6 {n d : MvPolynomial (Fin 8) K} (hnd : ¬(n = 0 ∧ d = 0))
    (hpar : (w2A1 P + w2A2 P) * d = n * (w2B1 P + w2B2 P)) (hn : n.vars ⊆ {0, 1, 5, 6})
    (hd : d.vars ⊆ {0, 1, 5, 6}) (hn6 : n.degreeOf 6 ≤ 1) (hd6 : d.degreeOf 6 ≤ 1) :
    w2Wr 6 n d = 0 := by
  by_contra h6
  have hX := s12_cross hirr hvars hMA hGA hW hnd hpar
  have hT := s12_W3_ne hirr hvars hMA hGA hW hnd (hn.trans (by decide)) (hd.trans (by decide))
  have hr := rr_root hMA hX 0 2
  have tab0 := s12_tab hMA hn hd 0
  have tab2 := s12_tab hMA hn hd 2
  obtain ⟨fB, fA⟩ := rFree_rrWB (P := P) (c := 5) tab2 (by decide)
  have hD := rrDel_of_moving hMA (u := 1) (by decide) (c := 5) (α := 1) (β := 0) (γ := 0) (δ := 1)
    (rFree_one 5) (rFree_zero 5) (rFree_zero 5) (rFree_one 5) (by simp)
    (by simp [rrUN, s12X, rrT12]) (by simp [rrUD])
    (rFree_of_table (fun j ↦ (tab0 j).1) (by decide)) (rFree_of_table (fun j ↦ (tab0 j).2) (by decide))
    fB.neg fA (fun h ↦ hT ⟨neg_eq_zero.mp h.1, h.2⟩) hr
  refine rrDel_ne_zero hirr hMA hvars (u := 1) (by decide) (V := s12V {0, 1, 5, 6} 0)
    (J := insert 5 (insert 4 (insert 6 (insert 3 (insert 2 (insert 0 ∅)))))) (by decide) ?_
    (fun j _ ↦ tab0 j) hD
  exact .cons 5 9 (by decide) (rMob_root faceMap1_inj (v := 6) hn6 hd6 h6) (by decide) <|
    .cons 4 8 (by decide) (rMob_root faceMap0_inj (v := 6) hn6 hd6 h6) (by decide) <|
    .cons 6 10 (by decide) (rMob_face hirr hMA hvars rrF134_inj (s := 6) (by decide)) (by decide) <|
    .cons 3 7 (by decide) (rMob_X 7) (by decide) <| .cons 2 6 (by decide) (rMob_X 6) (by decide) <|
    .cons 0 1 (by decide) (rMob_X 1) (by decide) .nil

/-- G1, `X₅`: a reduced root free of `X₄` is free of `X₅`. -/
theorem s12_wr5 {n d : MvPolynomial (Fin 8) K} (hnd : ¬(n = 0 ∧ d = 0))
    (hpar : (w2A1 P + w2A2 P) * d = n * (w2B1 P + w2B2 P)) (hn : n.vars ⊆ {0, 1, 5, 6})
    (hd : d.vars ⊆ {0, 1, 5, 6}) (hn5 : n.degreeOf 5 ≤ 1) (hd5 : d.degreeOf 5 ≤ 1) :
    w2Wr 5 n d = 0 := by
  by_contra h5
  have hX := s12_cross hirr hvars hMA hGA hW hnd hpar
  have hT := s12_W3_ne hirr hvars hMA hGA hW hnd (hn.trans (by decide)) (hd.trans (by decide))
  have hr := rr_root hMA hX 1 2
  have tab1 := s12_tab hMA hn hd 1
  have tab2 := s12_tab hMA hn hd 2
  obtain ⟨fB, fA⟩ := rFree_rrWB (P := P) (c := 5) tab2 (by decide)
  have hD := rrDel_of_moving hMA (u := 1) (by decide) (c := 5) (α := 1) (β := 0) (γ := 0) (δ := 1)
    (rFree_one 5) (rFree_zero 5) (rFree_zero 5) (rFree_one 5) (by simp)
    (by simp [rrUN, s12X, rrT12]) (by simp [rrUD])
    (rFree_of_table (fun j ↦ (tab1 j).1) (by decide)) (rFree_of_table (fun j ↦ (tab1 j).2) (by decide))
    fB.neg fA (fun h ↦ hT ⟨neg_eq_zero.mp h.1, h.2⟩) hr
  refine rrDel_ne_zero hirr hMA hvars (u := 1) (by decide) (V := s12V {0, 1, 5, 6} 1)
    (J := insert 5 (insert 4 (insert 6 (insert 3 (insert 2 (insert 0 ∅)))))) (by decide) ?_
    (fun j _ ↦ tab1 j) hD
  exact .cons 5 7 (by decide) (rMob_root faceMap1_inj (v := 5) hn5 hd5 h5) (by decide) <|
    .cons 4 6 (by decide) (rMob_root faceMap0_inj (v := 5) hn5 hd5 h5) (by decide) <|
    .cons 6 10 (by decide) (rMob_face hirr hMA hvars rrF234_inj (s := 6) (by decide)) (by decide) <|
    .cons 3 9 (by decide) (rMob_X 9) (by decide) <| .cons 2 8 (by decide) (rMob_X 8) (by decide) <|
    .cons 0 1 (by decide) (rMob_X 1) (by decide) .nil

/-- G1, `X₀`: a reduced root free of `X₄, X₅, X₆` is free of `X₀`. -/
theorem s12_wr0 {n d : MvPolynomial (Fin 8) K} (hnd : ¬(n = 0 ∧ d = 0))
    (hpar : (w2A1 P + w2A2 P) * d = n * (w2B1 P + w2B2 P)) (hn : n.vars ⊆ {0, 1})
    (hd : d.vars ⊆ {0, 1}) (hn0 : n.degreeOf 0 ≤ 1) (hd0 : d.degreeOf 0 ≤ 1) :
    w2Wr 0 n d = 0 := by
  by_contra h0
  have hX := s12_cross hirr hvars hMA hGA hW hnd hpar
  have hT := s12_W3_ne hirr hvars hMA hGA hW hnd (hn.trans (by decide)) (hd.trans (by decide))
  have hr := rr_root hMA hX 0 2
  have hr2 := rr_root hMA hX 2 2
  have tab0 := s12_tab hMA hn hd 0
  have tab2 := s12_tab hMA hn hd 2
  obtain ⟨fB, fA⟩ := rFree_rrWB (P := P) (c := 5) tab2 (by decide)
  set NN := rrUN s12X (s12N P n) 0 0 with hNN
  set DD := rrUD (s12D P d) 1 0 with hDD
  obtain ⟨E1, E0⟩ := rr_moving_coeffs hMA (u := 1) (by decide) (n := NN) (d := DD) (c := 5)
    (by simp [hNN, rrUN, s12X, rrT12]) (by simp [hDD, rrUD])
    (rFree_of_table (fun j ↦ (tab0 j).1) (by decide)) (rFree_of_table (fun j ↦ (tab0 j).2) (by decide))
    fB.neg fA hr
  have f9 : ∀ G : MvPolynomial (Fin 8) K, RFree 9 (homog (evalP G) (rrN0 1 NN) (rrD0 1 DD)) :=
    fun G ↦ rFree_homog _ (rFree_rrN0 (rFree_of_table (fun j ↦ (tab0 j).1) (by decide)))
      (rFree_rrD0 (rFree_of_table (fun j ↦ (tab0 j).2) (by decide)))
  have hT' : ¬(-rrWB P s12X (s12N P n) (s12D P d) 2 = 0 ∧ rrWA P s12X (s12N P n) (s12D P d) 2 = 0) :=
    fun h ↦ hT ⟨neg_eq_zero.mp h.1, h.2⟩
  -- a nonzero root of `u₃` free of `x₂₄` is impossible
  have key : ∀ Tn Td : MvPolynomial (Fin 11) K, RFree 9 Tn → RFree 9 Td → ¬(Tn = 0 ∧ Td = 0) →
      -rrWB P s12X (s12N P n) (s12D P d) 2 * Td = Tn * rrWA P s12X (s12N P n) (s12D P d) 2 →
      False := by
    intro Tn Td fTn fTd hTne hpT
    have h3 := homog_seven_par hMA hT' hpT hr2
    have hD := rrDel_of_moving' hMA (u := 6) (by decide) (c := 9)
      (n := rrUN s12X (s12N P n) 0 2) (d := rrUD (s12D P d) 1 2)
      (rMob_face hirr hMA hvars rrF234_inj (s := 5) (by decide))
      (rFree_of_table (fun j ↦ (tab2 j).1) (by decide)) (rFree_of_table (fun j ↦ (tab2 j).2) (by decide))
      fTn fTd hTne h3
    refine rrDel_ne_zero hirr hMA hvars (u := 6) (by decide) (V := s12V {0, 1} 2)
      (J := insert 5 (insert 4 (insert 3 (insert 2 (insert 1 (insert 0 ∅)))))) (by decide) ?_
      (fun j _ ↦ tab2 j) hD
    exact .cons 5 7 (by decide) (rMob_face hirr hMA hvars rrF134_inj (s := 5) (by decide)) (by decide) <|
      .cons 4 0 (by decide) (rMob_root faceMap0_inj (v := 0) hn0 hd0 h0) (by decide) <|
      .cons 3 10 (by decide) (rMob_X 10) (by decide) <| .cons 2 8 (by decide) (rMob_X 8) (by decide) <|
      .cons 1 6 (by decide) (rMob_X 6) (by decide) <| .cons 0 3 (by decide) (rMob_X 3) (by decide) .nil
  set al := homog (evalP (rrAl P 1)) (rrN0 1 NN) (rrD0 1 DD)
  set be := homog (evalP (rrBe P 1)) (rrN0 1 NN) (rrD0 1 DD)
  set ga := homog (evalP (rrGa P 1)) (rrN0 1 NN) (rrD0 1 DD)
  set de := homog (evalP (rrDe P 1)) (rrN0 1 NN) (rrD0 1 DD)
  by_cases c1 : al = 0 ∧ be = 0
  · by_cases c2 : ga = 0 ∧ de = 0
    · -- hyperplane `x₁₃ = x₁₄`-free: slots `4, 5` carry the same pair
      have e45 : rename (faceMap 1) n = rename (faceMap 0) n :=
        rename_congr_vars fun i hi ↦ by have := hn hi; fin_cases i <;> simp_all <;> decide
      have e45' : rename (faceMap 1) d = rename (faceMap 0) d :=
        rename_congr_vars fun i hi ↦ by have := hd hi; fin_cases i <;> simp_all <;> decide
      have hP := rr_hyper_step hMA (u := 1) (a := 4) (b := 5) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (n := NN) (d := DD)
        (by simp [hNN, rrUN, s12N, e45]) (by simp [hDD, rrUD, s12D, e45'])
        (V := s12V {0, 1} 0) (J := insert 6 (insert 4 (insert 3 (insert 2 (insert 0 ∅)))))
        (by decide)
        (.cons 6 10 (by decide) (rMob_face hirr hMA hvars rrF134_inj (s := 6) (by decide)) (by decide) <|
          .cons 4 0 (by decide) (rMob_root faceMap0_inj (v := 0) hn0 hd0 h0) (by decide) <|
          .cons 3 7 (by decide) (rMob_X 7) (by decide) <| .cons 2 6 (by decide) (rMob_X 6) (by decide) <|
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
      exact w2_hyper_contra hirr hvars hMA (u := 5) (w := 4) (by decide) (by decide) (by decide) hP
    · exact key (-de) ga (f9 _).neg (f9 _) (fun h ↦ c2 ⟨h.2, neg_eq_zero.mp h.1⟩)
        (by linear_combination E0)
  · exact key (-be) al (f9 _).neg (f9 _) (fun h ↦ c1 ⟨h.2, neg_eq_zero.mp h.1⟩)
      (by linear_combination E1)

/-- **Lemma G1.** If the diagonal root `r₃` is free of its own slot `X₄`, then it is free of
`X₀, X₅, X₆`. -/
theorem w2_G1 (h4 : w2Wr 4 (w2A1 P + w2A2 P) (w2B1 P + w2B2 P) = 0) :
    w2Wr 0 (w2A1 P + w2A2 P) (w2B1 P + w2B2 P) = 0 ∧
      w2Wr 5 (w2A1 P + w2A2 P) (w2B1 P + w2B2 P) = 0 ∧
      w2Wr 6 (w2A1 P + w2A2 P) (w2B1 P + w2B2 P) = 0 := by
  obtain ⟨⟨hNm, hNv⟩, ⟨hDm, hDv⟩⟩ := pmv_w2N3 hMA
  have hne := w2_pair3_ne hirr hvars hMA hW.1
  obtain ⟨n1, d1, hne1, hpar1, hv1, hv1', hdeg1, hdeg1'⟩ :=
    exists_parallel_spec {4} _ _ (fun v hv ↦ by
      rw [Finset.mem_singleton] at hv; subst hv; exact ⟨hNm 4, hDm 4, h4⟩) hne
  have hs1 : n1.vars ⊆ {0, 1, 5, 6} :=
    (hv1.trans (Finset.sdiff_subset_sdiff hNv le_rfl)).trans (by decide)
  have hs1' : d1.vars ⊆ {0, 1, 5, 6} :=
    (hv1'.trans (Finset.sdiff_subset_sdiff hDv le_rfl)).trans (by decide)
  have w6 := s12_wr6 hirr hvars hMA hGA hW hne1 hpar1 hs1 hs1' ((hdeg1 6).trans (hNm 6))
    ((hdeg1' 6).trans (hDm 6))
  have w5 := s12_wr5 hirr hvars hMA hGA hW hne1 hpar1 hs1 hs1' ((hdeg1 5).trans (hNm 5))
    ((hdeg1' 5).trans (hDm 5))
  have W6 := w2Wr_transfer hne1 hpar1 ((hdeg1 6).trans (hNm 6)) ((hdeg1' 6).trans (hDm 6)) w6
  have W5 := w2Wr_transfer hne1 hpar1 ((hdeg1 5).trans (hNm 5)) ((hdeg1' 5).trans (hDm 5)) w5
  obtain ⟨n2, d2, hne2, hpar2, hv2, hv2', hdeg2, hdeg2'⟩ :=
    exists_parallel_spec {4, 5, 6} _ _ (fun v hv ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨hNm 4, hDm 4, h4⟩
      · exact ⟨hNm 5, hDm 5, W5⟩
      · exact ⟨hNm 6, hDm 6, W6⟩) hne
  have hs2 : n2.vars ⊆ {0, 1} :=
    (hv2.trans (Finset.sdiff_subset_sdiff hNv le_rfl)).trans (by decide)
  have hs2' : d2.vars ⊆ {0, 1} :=
    (hv2'.trans (Finset.sdiff_subset_sdiff hDv le_rfl)).trans (by decide)
  have w0 := s12_wr0 hirr hvars hMA hGA hW hne2 hpar2 hs2 hs2' ((hdeg2 0).trans (hNm 0))
    ((hdeg2' 0).trans (hDm 0))
  exact ⟨w2Wr_transfer hne2 hpar2 ((hdeg2 0).trans (hNm 0)) ((hdeg2' 0).trans (hDm 0)) w0, W5, W6⟩

end G1

end

end IntegrableSystems.CubeType.O2DirectPhase3
