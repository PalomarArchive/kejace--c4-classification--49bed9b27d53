/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.BranchBDiagBase

/-!
# O2 Direct-Proof Phase 3 — `BranchBDiagSlice`: the 4-cube on an affine diagonal slice

Lane P12 (`docs/conjectures/o2-direct-phase3.md` §9.2). The slice `x_{cv} = l · x_{cu} + m` of the
eleven initial coordinates is the substitution `bdXi cu cv l m`. On it:

* `aeval_bdXi_face_deg`: a lower face containing both slice coordinates is the renamed slice
  `bdSl` of the cube polynomial (the degenerate face);
* `aeval_bdXi_face_gen`, `aeval_bdXi_face_one`: faces containing no slice coordinate, or only
  `x_{cv}`, are injective substitutions on polynomials free of `X₇`;
* `bd_root_choice`: a degenerate face whose split determinant vanishes on the slice has a root pair
  `(b', a')` free of `X_j` (Lemma 9.0);
* `rCross_slice`: (★) on the slice with the degenerate face replaced by its root pair;
* `transfer_core`: the transfer step of Theorem 9.1 — a nonzero upper vector `W_{i₀}` (by (Δ)(i))
  and a moving lower pair in `u_{i₁}` (by (Δ)(ii)) contradict two Möbius chains.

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

/-! ## §1. The slice substitution -/

/-- The slice `x_{cv} ↦ l x_{cu} + m` of the eleven initial coordinates. -/
def bdXi (cu cv : Fin 11) (l m : K) : Fin 11 → MvPolynomial (Fin 11) K :=
  update X cv (C l * X cu + C m)

/-- The variable map of the slice. -/
def bdTau (cu cv : Fin 11) : Fin 11 → Fin 11 := update id cv cu

theorem vars_bdXi (cu cv : Fin 11) (l m : K) (c : Fin 11) :
    (bdXi cu cv l m c).vars ⊆ {bdTau cu cv c} := by
  unfold bdXi bdTau
  by_cases hc : c = cv
  · subst hc
    rw [update_self, update_self]
    intro w hw
    rcases Finset.mem_union.mp (vars_add_subset _ _ hw) with h | h
    · rcases Finset.mem_union.mp (vars_mul _ _ h) with h' | h'
      · rw [vars_C] at h'; simp at h'
      · rw [vars_X] at h'; exact h'
    · rw [vars_C] at h; simp at h
  · rw [update_of_ne hc, update_of_ne hc, vars_X]; rfl

theorem vars_aeval_sub {σ : Type*} {τ : Fin 8 → MvPolynomial σ K} {Q : MvPolynomial (Fin 8) K}
    {V : Finset σ} (h : ∀ k ∈ Q.vars, (τ k).vars ⊆ V) : (aeval τ Q).vars ⊆ V := by
  classical
  rw [aeval_eq_bind₁]
  intro w hw
  obtain ⟨k, hk, hw'⟩ := Finset.mem_biUnion.mp (vars_bind₁ τ Q hw)
  exact h k hk hw'

/-- Variable table of a face on the slice. -/
theorem vars_aeval_bdXi_face (cu cv : Fin 11) (l m : K) (f : Fin 8 → Fin 11)
    {Q : MvPolynomial (Fin 8) K} {W : Finset (Fin 8)} (hQ : Q.vars ⊆ W) :
    (aeval (bdXi cu cv l m ∘ f) Q).vars ⊆ W.image (bdTau cu cv ∘ f) :=
  vars_aeval_sub fun k hk ↦ (vars_bdXi cu cv l m (f k)).trans
    (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ (hQ hk)))

theorem rFree_bdXi_face {cu cv : Fin 11} {l m : K} {f : Fin 8 → Fin 11} {c : Fin 11} {k : Fin 8}
    (h : bdTau cu cv (f k) ≠ c) : RFree c ((bdXi cu cv l m ∘ f) k) :=
  rFree_of_vars (vars_bdXi cu cv l m (f k)) (by simpa using h.symm)

/-- **Degenerate face.** A face with `f u = cu`, `f v = cv` is the renamed slice. -/
theorem aeval_bdXi_face_deg {cu cv : Fin 11} (l m : K) {f : Fin 8 → Fin 11} {u v : Fin 8}
    (hu : f u = cu) (hv : f v = cv) (hf : ∀ k, k ≠ v → f k ≠ cv) (Q : MvPolynomial (Fin 8) K) :
    aeval (bdXi cu cv l m ∘ f) Q = rename f (bdSl u v l m Q) := by
  rw [bdSl, ← AlgHom.comp_apply, comp_aeval]
  refine aeval_congr_vars fun k _ ↦ ?_
  simp only [comp_apply, bdXi]
  by_cases hk : k = v
  · subst hk; rw [hv, update_self, update_self]; simp [hu]
  · rw [update_of_ne (hf k hk), update_of_ne hk, rename_X]

/-- **Generic face.** A face avoiding `cv` (except possibly at the dummy slot `7`) is a renaming
on polynomials free of `X₇`. -/
theorem aeval_bdXi_face_gen {cu cv : Fin 11} (l m : K) {f : Fin 8 → Fin 11}
    (hf : ∀ k, k ≠ 7 → f k ≠ cv) {Q : MvPolynomial (Fin 8) K} (hQ : (7 : Fin 8) ∉ Q.vars) :
    aeval (bdXi cu cv l m ∘ f) Q = rename f Q := by
  rw [← aeval_X_left_apply (rename f Q), aeval_rename]
  refine aeval_congr_vars fun k hk ↦ ?_
  have hk7 : k ≠ 7 := fun e ↦ hQ (e ▸ hk)
  simp [bdXi, update_of_ne (hf k hk7)]

/-- The single-slot affine substitution `X_v ↦ l X_v + m`. -/
def bdTh (v : Fin 8) (l m : K) : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 8) K :=
  aeval (update X v (C l * X v + C m))

theorem bdTh_injective (v : Fin 8) {l : K} (hl : l ≠ 0) (m : K) :
    Injective (bdTh v l m : MvPolynomial (Fin 8) K →ₐ[K] _) := by
  refine aeval_injective_of_leftInv (ψ := update X v (C l⁻¹ * (X v - C m))) fun w ↦ ?_
  by_cases hw : w = v
  · subst hw
    simp only [update_self, map_add, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hl, C_1, one_mul]; ring
  · simp [update_of_ne hw]

/-- **One-slot face.** A face containing `cv` (at slot `v`) but not `cu` is, on polynomials free of
`X₇`, an injective renaming of the single-slot substitution. -/
theorem aeval_bdXi_face_one {cu cv : Fin 11} (l m : K) {f : Fin 8 → Fin 11} {v : Fin 8}
    (hv : f v = cv) (hv7 : v ≠ 7) (hf : ∀ k, k ≠ v → k ≠ 7 → f k ≠ cv) (e : Fin 11)
    {Q : MvPolynomial (Fin 8) K} (hQ : (7 : Fin 8) ∉ Q.vars) :
    aeval (bdXi cu cv l m ∘ f) Q = rename (update (update f 7 e) v cu) (bdTh v l m Q) := by
  rw [bdTh, ← AlgHom.comp_apply, comp_aeval]
  refine aeval_congr_vars fun k hk ↦ ?_
  have hk7 : k ≠ 7 := fun e ↦ hQ (e ▸ hk)
  simp only [comp_apply, bdXi]
  by_cases hk : k = v
  · subst hk; rw [hv, update_self, update_self]; simp
  · rw [update_of_ne (hf k hk hk7), update_of_ne hk, rename_X, update_of_ne hk, update_of_ne hk7]

/-! ## §2. Root pairs of degenerate faces (Lemma 9.0) -/

/-- **Lemma 9.0 (polynomial form).** If the slice kills `D_j`, one of the two coefficient pairs
`(B|_{X_j=0}, A|_{X_j=0})`, `(∂_jB, ∂_jA)` survives the slice and is parallel to `(B, A)` there. -/
theorem bd_root_choice {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
    (hvars : P.vars = Finset.univ) (hMA : PolyMA P) {u v j : Fin 8} (huv : u ≠ v) (hju : j ≠ u)
    (hjv : j ≠ v) (hj7 : j ≠ 7) (hv7 : v ≠ 7) (l m : K)
    (hD : bdSl u v l m (splitDet P j) = 0) :
    ∃ b a : MvPolynomial (Fin 8) K, PolyMA b ∧ PolyMA a ∧ b.vars ⊆ (Finset.univ.erase 7).erase j ∧
      a.vars ⊆ (Finset.univ.erase 7).erase j ∧ ¬(bdSl u v l m b = 0 ∧ bdSl u v l m a = 0) ∧
      bdSl u v l m (evalVarZero 7 P * a - b * pderiv 7 P) = 0 := by
  set φ := update (X : Fin 8 → MvPolynomial (Fin 8) K) v (C l * X u + C m)
  have hφj : φ j = X j := by simp [φ, update_of_ne hjv]
  have hφd : ∀ w, w ≠ j → pderiv j (φ w) = 0 := fun w hw ↦ by
    by_cases hwv : w = v
    · subst hwv; simp [φ, pderiv_X, Pi.single_eq_of_ne hju.symm]
    · simp [φ, update_of_ne hwv, pderiv_X, Pi.single_eq_of_ne hw]
  have hφe : ∀ w, w ≠ j → evalVarZero j (φ w) = φ w := fun w hw ↦ by
    by_cases hwv : w = v
    · subst hwv; simp [φ, evalVarZero, update_of_ne hju.symm]
    · simp [φ, update_of_ne hwv, evalVarZero, update_of_ne hw]
  have hS : ∀ Q, bdSl u v l m Q = aeval φ Q := fun _ ↦ rfl
  have v7B : (7 : Fin 8) ∉ (evalVarZero 7 P).vars := notMem_vars_evalVarZero 7 P
  have v7A : (7 : Fin 8) ∉ (pderiv 7 P).vars := notMem_vars_pderiv_of_deg_le_one (hMA 7)
  have hsub : ∀ {G : MvPolynomial (Fin 8) K}, (7 : Fin 8) ∉ G.vars → ∀ {H : MvPolynomial (Fin 8) K},
      H.vars ⊆ G.vars → j ∉ H.vars → H.vars ⊆ (Finset.univ.erase 7).erase j :=
    fun h7 _ hH hj w hw ↦ Finset.mem_erase.mpr ⟨fun e ↦ hj (e ▸ hw),
      Finset.mem_erase.mpr ⟨fun e ↦ h7 (e ▸ hH hw), Finset.mem_univ _⟩⟩
  have hA : (pderiv 7 P).degreeOf j ≤ 1 := (degreeOf_pderiv_le_self 7 j P).trans (hMA j)
  have hB : (evalVarZero 7 P).degreeOf j ≤ 1 := bdPolyMA_evalVarZero hMA 7 j
  have hP0 := bdSl_ne_zero hirr hvars huv l m (P := P)
  by_cases h0 : bdSl u v l m (evalVarZero j (evalVarZero 7 P)) = 0 ∧
      bdSl u v l m (evalVarZero j (pderiv 7 P)) = 0
  · refine ⟨pderiv j (evalVarZero 7 P), pderiv j (pderiv 7 P),
      bdPolyMA_pderiv (bdPolyMA_evalVarZero hMA 7) j, bdPolyMA_pderiv (bdPolyMA_pderiv hMA 7) j,
      hsub v7B (vars_pderiv_subset _ _) (notMem_vars_pderiv_of_deg_le_one hB),
      hsub v7A (vars_pderiv_subset _ _) (notMem_vars_pderiv_of_deg_le_one hA), ?_, ?_⟩
    · rintro ⟨h1, h2⟩
      apply hP0
      have eP := eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)
      rw [eP, eq_pderiv_mul_X_add_of_deg_le_one hA, eq_pderiv_mul_X_add_of_deg_le_one hB]
      simp only [map_add, map_mul, h1, h2, h0.1, h0.2]; ring
    · rw [splitDet_root_ident1, map_neg, hD, neg_zero]
  · refine ⟨evalVarZero j (evalVarZero 7 P), evalVarZero j (pderiv 7 P),
      bdPolyMA_evalVarZero (bdPolyMA_evalVarZero hMA 7) j,
      bdPolyMA_evalVarZero (bdPolyMA_pderiv hMA 7) j, hsub v7B (vars_evalVarZero_subset _ _) (notMem_vars_evalVarZero _ _),
      hsub v7A (vars_evalVarZero_subset _ _) (notMem_vars_evalVarZero _ _), h0, ?_⟩
    rw [splitDet_root_ident0 hMA, map_mul, hD, mul_zero]

/-! ## §3. (★) on the slice -/

/-- The generic lower numerators on the slice. -/
def bdRn (P : MvPolynomial (Fin 8) K) (cu cv : Fin 11) (l m : K) : Fin 4 → MvPolynomial (Fin 11) K :=
  fun ℓ ↦ -aeval (bdXi cu cv l m ∘ faceMap ℓ) (evalVarZero 7 P)

/-- The generic lower denominators on the slice. -/
def bdRd (P : MvPolynomial (Fin 8) K) (cu cv : Fin 11) (l m : K) : Fin 4 → MvPolynomial (Fin 11) K :=
  fun ℓ ↦ aeval (bdXi cu cv l m ∘ faceMap ℓ) (pderiv 7 P)

/-- **(★) on the slice**, with the lower pair of face `ℓd` replaced by a parallel nonzero pair. -/
theorem rCross_slice [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hGA : GenericAgree (evalP P)) (cu cv : Fin 11) (l m : K) (ℓd : Fin 4)
    {n d : MvPolynomial (Fin 11) K}
    (hN : ¬(bdRn P cu cv l m ℓd = 0 ∧ bdRd P cu cv l m ℓd = 0)) (hnd : ¬(n = 0 ∧ d = 0))
    (hpar : bdRn P cu cv l m ℓd * d = n * bdRd P cu cv l m ℓd) :
    RCross P (bdXi cu cv l m) (update (bdRn P cu cv l m) ℓd n) (update (bdRd P cu cv l m) ℓd d) := by
  have h0 := (rCross_of_genericAgree hMA hGA).map (aeval (bdXi cu cv l m))
  have e1 : (aeval (bdXi cu cv l m) : MvPolynomial (Fin 11) K →ₐ[K] _) ∘ X = bdXi cu cv l m :=
    funext fun c ↦ by simp
  have e2 : (aeval (bdXi cu cv l m) : MvPolynomial (Fin 11) K →ₐ[K] _) ∘
      (fun ℓ ↦ -lowerB (evalP P) ℓ) = bdRn P cu cv l m :=
    funext fun ℓ ↦ by
      simp only [comp_apply, bdRn]; rw [lowerB_eq_rename hMA, map_neg, aeval_rename]
  have e3 : (aeval (bdXi cu cv l m) : MvPolynomial (Fin 11) K →ₐ[K] _) ∘
      (fun ℓ ↦ lowerA (evalP P) ℓ) = bdRd P cu cv l m :=
    funext fun ℓ ↦ by
      simp only [comp_apply, bdRd]; rw [lowerA_eq_rename hMA, aeval_rename]
  rw [e1, e2, e3] at h0
  obtain ⟨lp, mp, hl, hm, e4, e5⟩ := par_scalars hN hnd hpar
  refine h0.replace (update (fun _ ↦ 1) ℓd lp) (update (fun _ ↦ 1) ℓd mp) ?_ ?_ ?_
  · intro ℓ; by_cases h : ℓ = ℓd
    · subst h; simpa using hm
    · simp [update_of_ne h]
  · intro ℓ; by_cases h : ℓ = ℓd
    · subst h; simpa using e4
    · simp [update_of_ne h]
  · intro ℓ; by_cases h : ℓ = ℓd
    · subst h; simpa using e5
    · simp [update_of_ne h]

/-! ## §4. The transfer step -/

/-- **Transfer step.** Under (★): if the six entries of `u_{i₀}` other than slot `k₀` form a Möbius
chain (and slot `k₀` is nonzero), `u_{i₀}` is free of a coordinate `c`, and in `u_{i₁}` only slot `s₁`
involves `c`, as a Möbius function of `c`, while the other six entries form a Möbius chain, then we
have a contradiction. -/
theorem transfer_core {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) {ξ : Fin 11 → MvPolynomial (Fin 11) K}
    {ρn ρd : Fin 4 → MvPolynomial (Fin 11) K} (hX : RCross P ξ ρn ρd) {i₀ i₁ : Fin 4}
    {k₀ s₁ : Fin 8} (hk₀ : k₀ ≠ 7) (hs₁ : s₁ ≠ 7) {c : Fin 11}
    {V₀ V₁ : Fin 8 → Finset (Fin 11)}
    (ht₀ : ∀ j, (rrUN ξ ρn 0 i₀ j).vars ⊆ V₀ j ∧ (rrUD ρd 1 i₀ j).vars ⊆ V₀ j)
    (ht₁ : ∀ j, (rrUN ξ ρn 0 i₁ j).vars ⊆ V₁ j ∧ (rrUD ρd 1 i₁ j).vars ⊆ V₁ j)
    (hc₀ : ∀ j, c ∉ V₀ j) (hc₁ : ∀ j, j ≠ s₁ → j ≠ 7 → c ∉ V₁ j)
    (hne : ¬(rrUN ξ ρn 0 i₀ k₀ = 0 ∧ rrUD ρd 1 i₀ k₀ = 0))
    {J₀ J₁ : Finset (Fin 8)} (hJ₀ : ∀ j, j ∈ J₀ ↔ (j ≠ k₀ ∧ j ≠ 7))
    (hJ₁ : ∀ j, j ∈ J₁ ↔ (j ≠ s₁ ∧ j ≠ 7))
    (hch₀ : RChain (rrUN ξ ρn 0 i₀) (rrUD ρd 1 i₀) V₀ J₀)
    (hch₁ : RChain (rrUN ξ ρn 0 i₁) (rrUD ρd 1 i₁) V₁ J₁)
    (hmov : RMob c (rrUN ξ ρn 0 i₁ s₁) (rrUD ρd 1 i₁ s₁)) : False := by
  have hT : ¬(rrWB P ξ ρn ρd i₀ = 0 ∧ rrWA P ξ ρn ρd i₀ = 0) := by
    rintro ⟨hB, hA⟩
    have h0 := rrDel_of_zero hMA hk₀ (n := rrUN ξ ρn 0 i₀) (d := rrUD ρd 1 i₀)
      (by rw [← rrWB_eq]; exact hB) (by rw [← rrWA_eq]; exact hA) hne
    exact rrDel_ne_zero hirr hMA hvars hk₀ hJ₀ hch₀ (fun j _ ↦ ht₀ j) h0
  have hr := rr_root hMA hX i₁ i₀
  obtain ⟨fB, fA⟩ := rFree_rrWB (P := P) (c := c) ht₀ hc₀
  have hD := rrDel_of_moving' hMA hs₁ hmov (rFree_of_table (fun j ↦ (ht₁ j).1) hc₁)
    (rFree_of_table (fun j ↦ (ht₁ j).2) hc₁) fB.neg fA
    (fun h ↦ hT ⟨neg_eq_zero.mp h.1, h.2⟩) hr
  exact rrDel_ne_zero hirr hMA hvars hs₁ hJ₁ hch₁ (fun j _ ↦ ht₁ j) hD

/-! ## §5. Chain members on the slice -/

/-- A face slot `s` with coordinate `c = f s` is a Möbius member when the slice keeps it and the
split determinant survives the face substitution. -/
theorem rMob_bdXi_face {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) {cu cv : Fin 11} {l m : K}
    {f : Fin 8 → Fin 11} {s : Fin 8} (hs : s ≠ 7) (hsc : f s ≠ cv)
    (hk : ∀ k, k ≠ s → bdTau cu cv (f k) ≠ f s)
    (hne : aeval (bdXi cu cv l m ∘ f) (splitDet P s) ≠ 0) :
    RMob (f s) (-aeval (bdXi cu cv l m ∘ f) (evalVarZero 7 P))
      (aeval (bdXi cu cv l m ∘ f) (pderiv 7 P)) := by
  refine rMob_aeval (s := s) (by simp [bdXi, update_of_ne hsc]) (fun k hk' ↦ rFree_bdXi_face (hk k hk'))
    (bdPolyMA_evalVarZero hMA 7 s) (bdPolyMA_pderiv hMA 7 s) ?_
  rw [w2Wr_face, map_neg, neg_ne_zero]; exact hne

/-! ## §6. Packaged slice data -/

/-- The seven cube slots `0..6`. -/
def bdS7 : Finset (Fin 8) := {0, 1, 2, 3, 4, 5, 6}

/-- The variable table of the slice with the degenerate face `ℓd` carrying a root in the slots `W`. -/
def bdV (cu cv : Fin 11) (ℓd : Fin 4) (W : Finset (Fin 8)) : Fin 4 → Fin 8 → Finset (Fin 11) :=
  rrUV (fun c ↦ {bdTau cu cv c})
    (update (fun ℓ ↦ bdS7.image (bdTau cu cv ∘ faceMap ℓ)) ℓd (W.image (bdTau cu cv ∘ faceMap ℓd)))

theorem bd_tab {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (cu cv : Fin 11) (l m : K) (ℓd : Fin 4)
    {n d : MvPolynomial (Fin 11) K} {W : Finset (Fin 8)}
    (hn : n.vars ⊆ W.image (bdTau cu cv ∘ faceMap ℓd))
    (hd : d.vars ⊆ W.image (bdTau cu cv ∘ faceMap ℓd)) (i : Fin 4) (j : Fin 8) :
    (rrUN (bdXi cu cv l m) (update (bdRn P cu cv l m) ℓd n) 0 i j).vars ⊆ bdV cu cv ℓd W i j ∧
      (rrUD (update (bdRd P cu cv l m) ℓd d) 1 i j).vars ⊆ bdV cu cv ℓd W i j := by
  refine rr_tab (vars_bdXi cu cv l m) (fun ℓ ↦ ?_) (fun ℓ ↦ ?_) i j
  · by_cases h : ℓ = ℓd
    · subst h; rw [update_self, update_self]; exact hn
    · rw [update_of_ne h, update_of_ne h, bdRn, vars_neg]
      exact vars_aeval_bdXi_face cu cv l m _ (vars_face_B P)
  · by_cases h : ℓ = ℓd
    · subst h; rw [update_self, update_self]; exact hd
    · rw [update_of_ne h, update_of_ne h, bdRd]
      exact vars_aeval_bdXi_face cu cv l m _ (vars_face_A hMA)

/-- **The slice cross with a degenerate face** (Lemma 9.0 and (★)): if the slice kills `D_j` of the
face `ℓd`, (★) holds with that face's pair replaced by a nonzero root pair free of the slot `j`. -/
theorem bd_slice_cross [Infinite K] {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
    (hvars : P.vars = Finset.univ) (hMA : PolyMA P) (hGA : GenericAgree (evalP P))
    {cu cv : Fin 11} (l m : K) {ℓd : Fin 4} {u v j : Fin 8} (hfu : faceMap ℓd u = cu)
    (hfv : faceMap ℓd v = cv) (hf : ∀ k, k ≠ v → faceMap ℓd k ≠ cv) (huv : u ≠ v) (hju : j ≠ u)
    (hjv : j ≠ v) (hj7 : j ≠ 7) (hv7 : v ≠ 7) (hD : bdSl u v l m (splitDet P j) = 0) :
    ∃ n d : MvPolynomial (Fin 11) K, ¬(n = 0 ∧ d = 0) ∧
      n.vars ⊆ ((Finset.univ.erase 7).erase j).image (bdTau cu cv ∘ faceMap ℓd) ∧
      d.vars ⊆ ((Finset.univ.erase 7).erase j).image (bdTau cu cv ∘ faceMap ℓd) ∧
      RCross P (bdXi cu cv l m) (update (bdRn P cu cv l m) ℓd n)
        (update (bdRd P cu cv l m) ℓd d) := by
  obtain ⟨b, a, -, -, hb, ha, hne, hpar⟩ :=
    bd_root_choice hirr hvars hMA huv hju hjv hj7 hv7 l m hD
  have hF := aeval_bdXi_face_deg (K := K) l m hfu hfv hf
  have hinj := faceMap_injective ℓd
  refine ⟨-aeval (bdXi cu cv l m ∘ faceMap ℓd) b, aeval (bdXi cu cv l m ∘ faceMap ℓd) a, ?_,
    by rw [vars_neg]; exact vars_aeval_bdXi_face cu cv l m _ hb,
    vars_aeval_bdXi_face cu cv l m _ ha, ?_⟩
  · rintro ⟨h1, h2⟩
    rw [neg_eq_zero, hF] at h1; rw [hF] at h2
    exact hne ⟨rename_injective _ hinj (by rw [h1, map_zero]),
      rename_injective _ hinj (by rw [h2, map_zero])⟩
  · refine rCross_slice hMA hGA cu cv l m ℓd ?_ ?_ ?_
    · rintro ⟨h1, h2⟩
      simp only [bdRn, bdRd, neg_eq_zero, hF] at h1 h2
      have e1 : bdSl u v l m (evalVarZero 7 P) = 0 := rename_injective _ hinj (by rw [h1, map_zero])
      have e2 : bdSl u v l m (pderiv 7 P) = 0 := rename_injective _ hinj (by rw [h2, map_zero])
      apply bdSl_ne_zero hirr hvars huv l m (P := P)
      rw [eq_pderiv_mul_X_add_of_deg_le_one (hMA 7), map_add, map_mul, e1, e2]; ring
    · rintro ⟨h1, h2⟩
      rw [neg_eq_zero, hF] at h1; rw [hF] at h2
      exact hne ⟨rename_injective _ hinj (by rw [h1, map_zero]),
        rename_injective _ hinj (by rw [h2, map_zero])⟩
    · have e := congrArg (rename (faceMap ℓd)) hpar
      rw [map_zero, map_sub, map_mul, map_mul, map_sub, map_mul, map_mul, ← hF, ← hF, ← hF,
        ← hF] at e
      simp only [bdRn, bdRd]
      linear_combination -e

/-- **The moving face.** A degenerate face whose `D_{j}` survives the slice has a Möbius lower pair
in the coordinate of its slot `j`. -/
theorem bd_target_mob {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) {cu cv : Fin 11} {l m : K}
    {ℓ : Fin 4} {u v j : Fin 8} (hfu : faceMap ℓ u = cu) (hfv : faceMap ℓ v = cv)
    (hf : ∀ k, k ≠ v → faceMap ℓ k ≠ cv) (hj7 : j ≠ 7) (hjc : faceMap ℓ j ≠ cv)
    (hk : ∀ k, k ≠ j → bdTau cu cv (faceMap ℓ k) ≠ faceMap ℓ j)
    (hne : bdSl u v l m (splitDet P j) ≠ 0) :
    RMob (faceMap ℓ j) (bdRn P cu cv l m ℓ) (bdRd P cu cv l m ℓ) :=
  rMob_bdXi_face hMA hj7 hjc hk (by
    rw [aeval_bdXi_face_deg l m hfu hfv hf]
    exact rename_ne_zero_of (faceMap_injective ℓ) hne)

/-- **A generic face member.** -/
theorem bd_gen_mob {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) {cu cv : Fin 11} {l m : K} {ℓ : Fin 4}
    (hf : ∀ k, k ≠ 7 → faceMap ℓ k ≠ cv) {s : Fin 8} (hs : s ≠ 7)
    (hk : ∀ k, k ≠ s → bdTau cu cv (faceMap ℓ k) ≠ faceMap ℓ s) :
    RMob (faceMap ℓ s) (bdRn P cu cv l m ℓ) (bdRd P cu cv l m ℓ) :=
  rMob_bdXi_face hMA hs (hf s hs) hk (by
    rw [aeval_bdXi_face_gen l m hf (notMem_vars_splitDet_seven hMA s)]
    exact rename_ne_zero_of (faceMap_injective ℓ) (splitDet_ne_zero_of_irrFull hirr hMA hvars hs))

/-- **A one-slot face member** (the face contains `x_{cv}` at slot `v`, but not `x_{cu}`). -/
theorem bd_one_mob {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) {cu cv : Fin 11} {l m : K} (hl : l ≠ 0) {ℓ : Fin 4} {v : Fin 8}
    (hv : faceMap ℓ v = cv) (hv7 : v ≠ 7) (hf : ∀ k, k ≠ v → k ≠ 7 → faceMap ℓ k ≠ cv) (e : Fin 11)
    (hinj : Injective (update (update (faceMap ℓ) 7 e) v cu)) {s : Fin 8} (hs : s ≠ 7)
    (hsc : faceMap ℓ s ≠ cv) (hk : ∀ k, k ≠ s → bdTau cu cv (faceMap ℓ k) ≠ faceMap ℓ s) :
    RMob (faceMap ℓ s) (bdRn P cu cv l m ℓ) (bdRd P cu cv l m ℓ) :=
  rMob_bdXi_face hMA hs hsc hk (by
    rw [aeval_bdXi_face_one l m hv hv7 hf e (notMem_vars_splitDet_seven hMA s)]
    refine rename_ne_zero_of hinj fun h ↦ splitDet_ne_zero_of_irrFull hirr hMA hvars hs ?_
    exact bdTh_injective v hl m (by rw [h, map_zero]))

/-- A raw coordinate of the slice is a chain member. -/
theorem bd_raw_mob {cu cv c : Fin 11} {l m : K} (hc : c ≠ cv) :
    RMob c (bdXi cu cv l m c) (1 : MvPolynomial (Fin 11) K) := by
  rw [bdXi, update_of_ne hc]; exact rMob_X c

/-! ## §7. Tool (Ind) over a fixed base (slices with two related slots) -/

private def bdL2 (k : Fin 8) (L : List (MvPolynomial (Fin 8) K × MvPolynomial (Fin 8) K)) :
    List (MvPolynomial (Fin 8) K × MvPolynomial (Fin 8) K) :=
  L.map fun p ↦ (pderiv k p.1, pderiv k p.2)
private def bdL1 (k : Fin 8) (L : List (MvPolynomial (Fin 8) K × MvPolynomial (Fin 8) K)) :
    List (MvPolynomial (Fin 8) K × MvPolynomial (Fin 8) K) :=
  L.map (fun p ↦ (pderiv k p.1, evalVarZero k p.2)) ++ L.map (fun p ↦ (evalVarZero k p.1, pderiv k p.2))
private def bdL0 (k : Fin 8) (L : List (MvPolynomial (Fin 8) K × MvPolynomial (Fin 8) K)) :
    List (MvPolynomial (Fin 8) K × MvPolynomial (Fin 8) K) :=
  L.map fun p ↦ (evalVarZero k p.1, evalVarZero k p.2)

private theorem bdF_split (k : Fin 8) (L : List (MvPolynomial (Fin 8) K × MvPolynomial (Fin 8) K))
    (hL : ∀ p ∈ L, p.1.degreeOf k ≤ 1 ∧ p.2.degreeOf k ≤ 1) :
    rrF L = X k ^ 2 * rrF (bdL2 k L) + X k * rrF (bdL1 k L) + rrF (bdL0 k L) := by
  induction L with
  | nil => simp [rrF, bdL2, bdL1, bdL0]
  | cons p L ih =>
    have ih' := ih fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)
    obtain ⟨h1, h2⟩ := hL p List.mem_cons_self
    have e1 := eq_pderiv_mul_X_add_of_deg_le_one h1
    have e2 := eq_pderiv_mul_X_add_of_deg_le_one h2
    simp only [rrF, bdL2, bdL1, bdL0, List.map_cons, List.sum_cons, List.map_append,
      List.sum_append] at ih' ⊢
    rw [ih']
    conv_lhs => rw [e1, e2]
    ring

private theorem bdPhi_split {k : Fin 8} (L : List (MvPolynomial (Fin 8) K × MvPolynomial (Fin 8) K))
    (hL : ∀ p ∈ L, p.1.degreeOf k ≤ 1 ∧ p.2.degreeOf k ≤ 1) (n d : Fin 8 → MvPolynomial (Fin 11) K)
    (a b : MvPolynomial (Fin 11) K) :
    rrPhi L (update n k a) (update d k b) =
      a ^ 2 * rrPhi (bdL2 k L) (update n k 0) (update d k 1) +
        a * b * rrPhi (bdL1 k L) (update n k 0) (update d k 1) +
        b ^ 2 * rrPhi (bdL0 k L) (update n k 0) (update d k 1) := by
  induction L with
  | nil => simp [rrPhi, bdL2, bdL1, bdL0]
  | cons p L ih =>
    have ih' := ih fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)
    obtain ⟨h1, h2⟩ := hL p List.mem_cons_self
    simp only [rrPhi, bdL2, bdL1, bdL0, List.map_cons, List.sum_cons, List.map_append,
      List.sum_append] at ih' ⊢
    rw [homog_slot h1, homog_slot h2]
    linear_combination ih'

private theorem rFree_bdPhi {t : Fin 11} (L : List (MvPolynomial (Fin 8) K × MvPolynomial (Fin 8) K))
    {n d : Fin 8 → MvPolynomial (Fin 11) K} (hn : ∀ j, RFree t (n j)) (hd : ∀ j, RFree t (d j)) :
    RFree t (rrPhi L n d) := by
  induction L with
  | nil => exact rFree_zero t
  | cons p L ih =>
    simp only [rrPhi, List.map_cons, List.sum_cons] at ih ⊢
    exact ((rFree_homog _ hn hd).mul (rFree_homog _ hn hd)).add ih

private theorem bdPhi_one [Infinite K] (L : List (MvPolynomial (Fin 8) K × MvPolynomial (Fin 8) K))
    (hL : ∀ p ∈ L, PolyMA p.1 ∧ PolyMA p.2) (b : Fin 8 → MvPolynomial (Fin 11) K) :
    rrPhi L b 1 = aeval b (rrF L) := by
  induction L with
  | nil => simp [rrPhi, rrF]
  | cons p L ih =>
    obtain ⟨h1, h2⟩ := hL p List.mem_cons_self
    simp only [rrPhi, rrF, List.map_cons, List.sum_cons, map_add, map_mul] at ih ⊢
    rw [ih fun q hq ↦ hL q (List.mem_cons_of_mem _ hq), homog_one_eq_aeval h1,
      homog_one_eq_aeval h2]

private theorem bdPhi_reset {k : Fin 8} (L : List (MvPolynomial (Fin 8) K × MvPolynomial (Fin 8) K))
    (hL : ∀ p ∈ L, k ∉ p.1.vars ∧ k ∉ p.2.vars) (n d : Fin 8 → MvPolynomial (Fin 11) K)
    (hd : d k = 1) : rrPhi L (update n k 0) (update d k 1) = rrPhi L n d := by
  induction L with
  | nil => simp [rrPhi]
  | cons p L ih =>
    obtain ⟨h1, h2⟩ := hL p List.mem_cons_self
    simp only [rrPhi, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih fun q hq ↦ hL q (List.mem_cons_of_mem _ hq), homog_free_slot h1 n d,
      homog_free_slot h2 n d, hd, one_mul, one_mul]

private theorem notMem_vars_rrF {k : Fin 8} (L : List (MvPolynomial (Fin 8) K × MvPolynomial (Fin 8) K))
    (hL : ∀ p ∈ L, k ∉ p.1.vars ∧ k ∉ p.2.vars) : k ∉ (rrF L).vars := by
  induction L with
  | nil => simp [rrF]
  | cons p L ih =>
    obtain ⟨h1, h2⟩ := hL p List.mem_cons_self
    simp only [rrF, List.map_cons, List.sum_cons] at ih ⊢
    intro h
    rcases Finset.mem_union.mp (vars_add_subset _ _ h) with h' | h'
    · rcases Finset.mem_union.mp (vars_mul _ _ h') with h'' | h''
      · exact h1 h''
      · exact h2 h''
    · exact ih (fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)) h'

/-- A Möbius chain whose coordinates avoid the base coordinates `B`. -/
inductive RChainB (n d : Fin 8 → MvPolynomial (Fin 11) K) (V : Fin 8 → Finset (Fin 11))
    (B : Finset (Fin 11)) : Finset (Fin 8) → Prop
  | nil : RChainB n d V B ∅
  | cons {J : Finset (Fin 8)} (k : Fin 8) (t : Fin 11) (hk : k ∉ J) (hm : RMob t (n k) (d k))
      (hJ : ∀ j ∈ J, t ∉ V j) (htB : t ∉ B) (h : RChainB n d V B J) :
      RChainB n d V B (insert k J)

/-- The base mask: chain slots keep their pairs, the other slots carry the base values `b`
(denominator `1`). -/
def bdMN (J : Finset (Fin 8)) (n b : Fin 8 → MvPolynomial (Fin 11) K) :
    Fin 8 → MvPolynomial (Fin 11) K := fun j ↦ if j ∈ J then n j else b j
def bdMD (J : Finset (Fin 8)) (d : Fin 8 → MvPolynomial (Fin 11) K) :
    Fin 8 → MvPolynomial (Fin 11) K := fun j ↦ if j ∈ J then d j else 1

/-- **Tool (Ind) over a base.** If a sum of products of multi-affine forms vanishes on a Möbius
chain over `J` whose other slots carry base values `b` (in coordinates `B` avoided by the chain),
then the polynomial `Σ A_r B_r` vanishes at `b`, with the chain slots replaced by any coordinates. -/
theorem rrPhi_base [Infinite K] {n d : Fin 8 → MvPolynomial (Fin 11) K}
    {V : Fin 8 → Finset (Fin 11)} {B : Finset (Fin 11)} {J : Finset (Fin 8)}
    (hch : RChainB n d V B J) (hV : ∀ j ∈ J, (n j).vars ⊆ V j ∧ (d j).vars ⊆ V j)
    (b : Fin 8 → MvPolynomial (Fin 11) K) (hb : ∀ j, (b j).vars ⊆ B) (e : Fin 8 → Fin 11) :
    ∀ L : List (MvPolynomial (Fin 8) K × MvPolynomial (Fin 8) K),
      (∀ p ∈ L, PolyMA p.1 ∧ PolyMA p.2) → rrPhi L (bdMN J n b) (bdMD J d) = 0 →
      aeval (fun j ↦ if j ∈ J then X (e j) else b j) (rrF L) = 0 := by
  induction hch with
  | nil =>
    intro L hL h0
    have e1 : bdMN ∅ n b = b := by funext j; simp [bdMN]
    have e2 : bdMD (∅ : Finset (Fin 8)) d = 1 := by funext j; simp [bdMD]
    rw [e1, e2, bdPhi_one L hL] at h0
    simpa using h0
  | @cons J k t hk hm hJ htB h ih =>
    intro L hL h0
    have hV' : ∀ j ∈ J, (n j).vars ⊆ V j ∧ (d j).vars ⊆ V j :=
      fun j hj ↦ hV j (Finset.mem_insert_of_mem hj)
    have eN : bdMN (insert k J) n b = update (bdMN J n b) k (n k) := by
      funext j; by_cases hj : j = k
      · subst hj; simp [bdMN]
      · simp [bdMN, hj]
    have eD : bdMD (insert k J) d = update (bdMD J d) k (d k) := by
      funext j; by_cases hj : j = k
      · subst hj; simp [bdMD]
      · simp [bdMD, hj]
    have hdeg : ∀ p ∈ L, p.1.degreeOf k ≤ 1 ∧ p.2.degreeOf k ≤ 1 :=
      fun p hp ↦ ⟨(hL p hp).1 k, (hL p hp).2 k⟩
    rw [eN, eD, bdPhi_split L hdeg] at h0
    obtain ⟨α, β, γ, δ, fα, fβ, fγ, fδ, hdet, ha, hb'⟩ := hm
    rw [ha, hb'] at h0
    have hfN : ∀ j, RFree t (update (bdMN J n b) k 0 j) := fun j ↦ by
      by_cases hj : j = k
      · subst hj; rw [update_self]; exact rFree_zero t
      · rw [update_of_ne hj]; unfold bdMN; split_ifs with hjJ
        · exact rFree_of_vars (hV' j hjJ).1 (hJ j hjJ)
        · exact rFree_of_vars (hb j) htB
    have hfD : ∀ j, RFree t (update (bdMD J d) k 1 j) := fun j ↦ by
      by_cases hj : j = k
      · subst hj; rw [update_self]; exact rFree_one t
      · rw [update_of_ne hj]; unfold bdMD; split_ifs with hjJ
        · exact rFree_of_vars (hV' j hjJ).2 (hJ j hjJ)
        · exact rFree_one t
    obtain ⟨c2, c1, c0⟩ := rr_binary (rFree_bdPhi (bdL2 k L) hfN hfD)
      (rFree_bdPhi (bdL1 k L) hfN hfD) (rFree_bdPhi (bdL0 k L) hfN hfD) fα fβ fγ fδ hdet h0
    have hdk : bdMD J d k = 1 := by simp [bdMD, hk]
    -- the sublists are multi-affine and free of `k`
    have hP2 : ∀ p ∈ bdL2 k L, (PolyMA p.1 ∧ PolyMA p.2) ∧ k ∉ p.1.vars ∧ k ∉ p.2.vars := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      obtain ⟨h1, h2⟩ := hL q hq
      exact ⟨⟨bdPolyMA_pderiv h1 k, bdPolyMA_pderiv h2 k⟩, notMem_vars_pderiv_of_deg_le_one (h1 k),
        notMem_vars_pderiv_of_deg_le_one (h2 k)⟩
    have hP0 : ∀ p ∈ bdL0 k L, (PolyMA p.1 ∧ PolyMA p.2) ∧ k ∉ p.1.vars ∧ k ∉ p.2.vars := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      obtain ⟨h1, h2⟩ := hL q hq
      exact ⟨⟨bdPolyMA_evalVarZero h1 k, bdPolyMA_evalVarZero h2 k⟩,
        notMem_vars_evalVarZero k _, notMem_vars_evalVarZero k _⟩
    have hP1 : ∀ p ∈ bdL1 k L, (PolyMA p.1 ∧ PolyMA p.2) ∧ k ∉ p.1.vars ∧ k ∉ p.2.vars := by
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        obtain ⟨h1, h2⟩ := hL q hq
        exact ⟨⟨bdPolyMA_pderiv h1 k, bdPolyMA_evalVarZero h2 k⟩,
          notMem_vars_pderiv_of_deg_le_one (h1 k), notMem_vars_evalVarZero k _⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        obtain ⟨h1, h2⟩ := hL q hq
        exact ⟨⟨bdPolyMA_evalVarZero h1 k, bdPolyMA_pderiv h2 k⟩,
          notMem_vars_evalVarZero k _, notMem_vars_pderiv_of_deg_le_one (h2 k)⟩
    have step : ∀ L' : List (MvPolynomial (Fin 8) K × MvPolynomial (Fin 8) K),
        (∀ p ∈ L', (PolyMA p.1 ∧ PolyMA p.2) ∧ k ∉ p.1.vars ∧ k ∉ p.2.vars) →
        rrPhi L' (update (bdMN J n b) k 0) (update (bdMD J d) k 1) = 0 →
        aeval (fun j ↦ if j ∈ insert k J then X (e j) else b j) (rrF L') = 0 := by
      intro L' hL' h'
      rw [bdPhi_reset L' (fun p hp ↦ (hL' p hp).2) _ _ hdk] at h'
      have := ih hV' L' (fun p hp ↦ (hL' p hp).1) h'
      rw [← this]
      refine aeval_congr_vars fun j hj ↦ ?_
      have hjk : j ≠ k := fun e' ↦ notMem_vars_rrF L' (fun p hp ↦ (hL' p hp).2) (e' ▸ hj)
      simp [Finset.mem_insert, hjk]
    rw [bdF_split k L hdeg, map_add, map_add, map_mul, map_mul, step _ hP2 c2, step _ hP1 c1,
      step _ hP0 c0]
    ring

/-! ## §8. The transfer step with a nonvanishing discriminant, and the base discriminant -/

/-- **Transfer step**, with the nonvanishing of `Δ_{k₀7}` on `u_{i₀}` as a hypothesis. -/
theorem transfer_core' {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) {ξ : Fin 11 → MvPolynomial (Fin 11) K}
    {ρn ρd : Fin 4 → MvPolynomial (Fin 11) K} (hX : RCross P ξ ρn ρd) {i₀ i₁ : Fin 4}
    {k₀ s₁ : Fin 8} (hk₀ : k₀ ≠ 7) (hs₁ : s₁ ≠ 7) {c : Fin 11}
    {V₀ V₁ : Fin 8 → Finset (Fin 11)}
    (ht₀ : ∀ j, (rrUN ξ ρn 0 i₀ j).vars ⊆ V₀ j ∧ (rrUD ρd 1 i₀ j).vars ⊆ V₀ j)
    (ht₁ : ∀ j, (rrUN ξ ρn 0 i₁ j).vars ⊆ V₁ j ∧ (rrUD ρd 1 i₁ j).vars ⊆ V₁ j)
    (hc₀ : ∀ j, c ∉ V₀ j) (hc₁ : ∀ j, j ≠ s₁ → j ≠ 7 → c ∉ V₁ j)
    (hne : ¬(rrUN ξ ρn 0 i₀ k₀ = 0 ∧ rrUD ρd 1 i₀ k₀ = 0))
    (hΔ : rrDel P k₀ (rrUN ξ ρn 0 i₀) (rrUD ρd 1 i₀) ≠ 0)
    {J₁ : Finset (Fin 8)} (hJ₁ : ∀ j, j ∈ J₁ ↔ (j ≠ s₁ ∧ j ≠ 7))
    (hch₁ : RChain (rrUN ξ ρn 0 i₁) (rrUD ρd 1 i₁) V₁ J₁)
    (hmov : RMob c (rrUN ξ ρn 0 i₁ s₁) (rrUD ρd 1 i₁ s₁)) : False := by
  have hT : ¬(rrWB P ξ ρn ρd i₀ = 0 ∧ rrWA P ξ ρn ρd i₀ = 0) := by
    rintro ⟨hB, hA⟩
    exact hΔ (rrDel_of_zero hMA hk₀ (n := rrUN ξ ρn 0 i₀) (d := rrUD ρd 1 i₀)
      (by rw [← rrWB_eq]; exact hB) (by rw [← rrWA_eq]; exact hA) hne)
  have hr := rr_root hMA hX i₁ i₀
  obtain ⟨fB, fA⟩ := rFree_rrWB (P := P) (c := c) ht₀ hc₀
  have hD := rrDel_of_moving' hMA hs₁ hmov (rFree_of_table (fun j ↦ (ht₁ j).1) hc₁)
    (rFree_of_table (fun j ↦ (ht₁ j).2) hc₁) fB.neg fA
    (fun h ↦ hT ⟨neg_eq_zero.mp h.1, h.2⟩) hr
  exact rrDel_ne_zero hirr hMA hvars hs₁ hJ₁ hch₁ (fun j _ ↦ ht₁ j) hD

/-- **The base discriminant.** On an upper cube whose slots `0, 1, 2, 3` are the coordinates
`x_{r0}, x_{cu}, l x_{cu} + m, x_{r3}` and whose slots `5, 6` form a Möbius chain avoiding them,
`Δ₄₇ ≠ 0` as soon as the slice `X₂ = l X₁ + m` does not kill `D₄`. -/
theorem bd_del_base [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) {l m : K}
    {n d : Fin 8 → MvPolynomial (Fin 11) K} {r0 cu r3 : Fin 11} {f : Fin 8 → Fin 11}
    (hf : Injective f) (hf0 : f 0 = r0) (hf1 : f 1 = cu) (hf3 : f 3 = r3)
    (hn0 : n 0 = X r0) (hn1 : n 1 = X cu) (hn2 : n 2 = C l * X cu + C m) (hn3 : n 3 = X r3)
    (hd0 : d 0 = 1) (hd1 : d 1 = 1) (hd2 : d 2 = 1) (hd3 : d 3 = 1)
    {V : Fin 8 → Finset (Fin 11)}
    (hch : RChainB n d V {r0, cu, r3} (insert 6 (insert 5 ∅)))
    (hV : ∀ j ∈ (insert 6 (insert 5 ∅) : Finset (Fin 8)), (n j).vars ⊆ V j ∧ (d j).vars ⊆ V j)
    (hne : bdSl 1 2 l m (splitDet P 4) ≠ 0) : rrDel P 4 n d ≠ 0 := by
  intro h0
  set J : Finset (Fin 8) := insert 6 (insert 5 ∅)
  set b : Fin 8 → MvPolynomial (Fin 11) K := ![X r0, X cu, C l * X cu + C m, X r3, 0, 0, 0, 0]
  have hb : ∀ j, (b j).vars ⊆ {r0, cu, r3} := by
    intro j
    fin_cases j <;> simp only [b, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val, vars_X, vars_0] <;> try simp
    intro w hw
    rcases Finset.mem_union.mp (vars_add_subset _ _ hw) with h | h
    · rcases Finset.mem_union.mp (vars_mul _ _ h) with h' | h'
      · rw [vars_C] at h'; simp at h'
      · rw [vars_X] at h'; simp_all
    · rw [vars_C] at h; simp at h
  have eN : rrN0 4 n = bdMN J n b := by
    funext j; fin_cases j <;> simp [rrN0, bdMN, J, b, hn0, hn1, hn2, hn3]
  have eD : rrD0 4 d = bdMD J d := by
    funext j; fin_cases j <;> simp [rrD0, bdMD, J, hd0, hd1, hd2, hd3]
  rw [rrDel_eq_rrPhi, eN, eD] at h0
  have hL : ∀ p ∈ [(rrAl P 4, rrDe P 4), (-rrBe P 4, rrGa P 4)], PolyMA p.1 ∧ PolyMA p.2 := by
    intro p hp
    have hc := rrCoef_facts hMA 4
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨(hc _ (by simp)).1, (hc _ (by simp)).1⟩
    · exact ⟨fun v ↦ by rw [degreeOf_neg]; exact (hc _ (by simp)).1 v, (hc _ (by simp)).1⟩
  have key := rrPhi_base hch hV b hb f _ hL h0
  rw [rrF_del hMA 4, map_neg, neg_eq_zero] at key
  apply hne
  apply rename_injective f hf
  rw [map_zero, ← key, bdSl, ← AlgHom.comp_apply, comp_aeval]
  refine aeval_congr_vars fun j hj ↦ ?_
  have h4 : j ≠ 4 := fun e ↦ notMem_vars_splitDet_self hMA 4 (e ▸ hj)
  have h7 : j ≠ 7 := fun e ↦ notMem_vars_splitDet_seven hMA 4 (e ▸ hj)
  fin_cases j <;> simp_all [J, b, update_apply, hf0, hf1, hf3]

end

end IntegrableSystems.CubeType.O2DirectPhase3
