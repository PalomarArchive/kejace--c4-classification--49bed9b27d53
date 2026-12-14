module

public import IntegrableSystems.Classification.CubeTypeMixedTwistedOrbit
public import IntegrableSystems.Classification.CubeTypeHomRedFactor
public import IntegrableSystems.Classification.CubeTypeMixedContentGuard

/-!
# The irreducible full-support sector is a declared invariant, any degree

Notes `docs/conjectures/o2-mixed-content-cover.md` §9; blueprint `thm:o2e_pairwise` (cross-sector
part).

* `irrFull_cubePull`: a slotwise invertible cube pullback of an irreducible multi-affine polynomial
  with full support is irreducible with full support.
* `irrFull_of_comOrbit`, `irrFull_tsrc`: the same for common orbits and twisted sources.
* `irrFull_of_u0DeclEquiv`, `irrFull_iff_of_u0DeclEquiv`: over an infinite field, a multi-affine
  polynomial declared equivalent to an irreducible full-support one is irreducible with full support
  (no generic-agreement hypothesis). So the sector of O2M-C (reducible or not of full support) and
  the sector of O2M-I are never joined by the declared relation, in any degree.

Not claimed: separation inside either sector, O2, BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.MixedSectorInvariant

open Function Finset MvPolynomial
open MixedTwistedOrbit HomRedFactor

noncomputable section

variable {K : Type*} [Field K]

/-- Irreducible with full support. -/
def IrrFull (P : MvPolynomial (Fin 8) K) : Prop := Irreducible P ∧ P.vars = Finset.univ

private theorem eq_C_of_vars_empty {A : MvPolynomial (Fin 8) K} (h : A.vars = ∅) :
    A = C (A.coeff 0) := by
  rw [← totalDegree_eq_zero_iff_eq_C, totalDegree_eq_zero_iff]
  intro m hm x
  have h1 := monomial_le_degreeOf x hm
  have h2 : A.degreeOf x = 0 := by
    by_contra h0
    have := mem_vars_iff_degreeOf_ne_zero.mpr h0
    rw [h] at this
    simp at this
  omega

private theorem isUnit_of_vars_empty {A : MvPolynomial (Fin 8) K} (h0 : A ≠ 0)
    (h : A.vars = ∅) : IsUnit A := by
  rw [eq_C_of_vars_empty h]
  refine (Ne.isUnit fun hc ↦ h0 ?_).map C
  rw [eq_C_of_vars_empty h, hc, C_0]

private theorem vars_empty_of_isUnit {A : MvPolynomial (Fin 8) K} (h : IsUnit A) :
    A.vars = ∅ := by
  ext v
  simp only [Finset.notMem_empty, iff_false]
  intro hv
  exact (mem_vars_iff_degreeOf_ne_zero.mp hv) (degreeOf_eq_zero_of_isUnit h v)

private theorem inv_pull {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {μ : Fin 8 → K × K × K × K} :
    cubePull (cubePull P μ) (fun k ↦ gadj (μ k)) = C (∏ k, gdet (μ k)) * P := by
  rw [cubePull_cubePull hP]
  simp only [gmul_gadj]
  exact cubePull_scalar_all hP _

/-- An irreducible polynomial with at least two variables has no free slot. -/
private theorem not_freeSlot {P : MvPolynomial (Fin 8) K} (h : IrrFull P) (k : Fin 8) :
    ¬ FreeSlot k P := by
  rintro ⟨c, d, P₀, hcd, hk, hPe⟩
  have hk' : k ∈ P.vars := by rw [h.2]; exact mem_univ k
  rcases h.1.isUnit_or_isUnit hPe with hu | hu
  · -- the linear factor is a unit: `c = 0`, so `k` is absent from `P`
    have hd := degreeOf_eq_zero_of_isUnit hu k
    have hP0 : P₀ ≠ 0 := by rintro rfl; rw [mul_zero] at hPe; exact h.1.ne_zero hPe
    have hL0 : (C c * X k + C d : MvPolynomial (Fin 8) K) ≠ 0 := hu.ne_zero
    have := mem_vars_iff_degreeOf_ne_zero.mp hk'
    rw [hPe, degreeOf_mul_eq hL0 hP0, hd, zero_add] at this
    exact this (by by_contra h'; exact hk (mem_vars_iff_degreeOf_ne_zero.mpr h'))
  · -- `P₀` is a unit: `vars P ⊆ {k}`, impossible with full support
    have hv := vars_empty_of_isUnit hu
    have hsub : P.vars ⊆ {k} := by
      rw [hPe]
      refine (vars_mul _ _).trans ?_
      rw [hv, union_empty]
      refine (vars_add_subset _ _).trans (union_subset ((vars_mul _ _).trans ?_) (by simp))
      simp [vars_X]
    have h1 : (0 : Fin 8) ∈ P.vars := by rw [h.2]; exact mem_univ _
    have h2 : (1 : Fin 8) ∈ P.vars := by rw [h.2]; exact mem_univ _
    have := (mem_singleton.mp (hsub h1)).trans (mem_singleton.mp (hsub h2)).symm
    exact absurd this (by decide)

/-- **Invertible cube pullbacks preserve the irreducible full-support sector.** -/
theorem irrFull_cubePull {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (h : IrrFull P)
    {μ : Fin 8 → K × K × K × K} (hμ : ∀ k, gdet (μ k) ≠ 0) : IrrFull (cubePull P μ) := by
  set Q := cubePull P μ with hQdef
  have hQMA : PolyMA Q := polyMA_cubePull P μ
  have hQ0 : Q ≠ 0 := cubePull_ne_zero hP h.1.ne_zero hμ
  -- full support: an absent slot of `Q` would be a free slot of `P`
  have hfull : Q.vars = Finset.univ := by
    refine eq_univ_iff_forall.mpr fun k ↦ ?_
    by_contra hk
    exact not_freeSlot h k ((freeSlot_cubePull_iff hP hμ k).mp
      ⟨0, 1, Q, Or.inr one_ne_zero, hk, by simp [hQdef]⟩)
  refine ⟨⟨fun hu ↦ ?_, fun B D hBD ↦ ?_⟩, hfull⟩
  · have := vars_empty_of_isUnit hu
    rw [hfull] at this
    exact absurd this (by decide)
  by_contra hnu
  push Not at hnu
  obtain ⟨hB, hD⟩ := hnu
  have hB0 : B ≠ 0 := by rintro rfl; rw [zero_mul] at hBD; exact hQ0 hBD
  have hD0 : D ≠ 0 := by rintro rfl; rw [mul_zero] at hBD; exact hQ0 hBD
  have hdeg : ∀ v, B.degreeOf v + D.degreeOf v ≤ 1 := fun v ↦ by
    rw [← degreeOf_mul_eq hB0 hD0, ← hBD]; exact hQMA v
  have hBMA : PolyMA B := fun v ↦ by have := hdeg v; omega
  have hDMA : PolyMA D := fun v ↦ by have := hdeg v; omega
  have hUV : Disjoint B.vars D.vars := disjoint_left.mpr fun v hvB hvD ↦ by
    have := hdeg v
    have h1 := mem_vars_iff_degreeOf_ne_zero.mp hvB
    have h2 := mem_vars_iff_degreeOf_ne_zero.mp hvD
    omega
  have hcov : B.vars ∪ D.vars = Finset.univ := by
    refine eq_univ_iff_forall.mpr fun v ↦ ?_
    have hv : v ∈ Q.vars := by rw [hfull]; exact mem_univ v
    have := mem_vars_iff_degreeOf_ne_zero.mp hv
    rw [hBD, degreeOf_mul_eq hB0 hD0] at this
    rcases Nat.eq_zero_or_pos (B.degreeOf v) with h0 | h0
    · exact mem_union_right _ (mem_vars_iff_degreeOf_ne_zero.mpr (by omega))
    · exact mem_union_left _ (mem_vars_iff_degreeOf_ne_zero.mpr (by omega))
  set ν : Fin 8 → K × K × K × K := fun k ↦ gadj (μ k)
  have e := cubePull_mul_of_disjoint hBMA hDMA (subset_refl _) (subset_refl _) hUV ν
  rw [← hBD, hcov, compl_univ, prod_empty, mul_one, inv_pull hP] at e
  have hc : (∏ k, gdet (μ k)) ≠ 0 := prod_ne_zero_iff.mpr fun k _ ↦ hμ k
  have hirr : Irreducible (C (∏ k, gdet (μ k)) * P) :=
    (irreducible_isUnit_mul ((Ne.isUnit hc).map C)).mpr h.1
  have hvP : (C (∏ k, gdet (μ k)) * P).vars = Finset.univ := by rw [vars_C_mul _ hc, h.2]
  rw [e] at hirr hvP
  rcases hirr.isUnit_or_isUnit rfl with hu | hu
  · -- the `B` side is constant: all variables come from `D`
    have hsub : (Finset.univ : Finset (Fin 8)) ⊆ D.vars := by
      rw [← hvP]
      refine (vars_mul _ _).trans ?_
      rw [vars_empty_of_isUnit hu, empty_union]
      exact vars_facePull_subset _ ν D
    apply hB
    refine isUnit_of_vars_empty hB0 (eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_)
    exact disjoint_left.mp hUV hv (hsub (mem_univ v))
  · have hsub : (Finset.univ : Finset (Fin 8)) ⊆ B.vars := by
      rw [← hvP]
      refine (vars_mul _ _).trans ?_
      rw [vars_empty_of_isUnit hu, union_empty]
      exact vars_facePull_subset _ ν B
    apply hD
    refine isUnit_of_vars_empty hD0 (eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_)
    exact disjoint_left.mp hUV (hsub (mem_univ v)) hv

theorem irrFull_C_mul {P : MvPolynomial (Fin 8) K} {κ : K} (hκ : κ ≠ 0) (h : IrrFull P) :
    IrrFull (C κ * P) :=
  ⟨(irreducible_isUnit_mul ((Ne.isUnit hκ).map C)).mpr h.1, by rw [vars_C_mul _ hκ, h.2]⟩

theorem irrFull_rename_perm (σ : Equiv.Perm (Fin 8)) {P : MvPolynomial (Fin 8) K}
    (h : IrrFull P) : IrrFull (rename σ P) := by
  refine ⟨?_, ?_⟩
  · have : rename σ P = (renameEquiv K σ).toMulEquiv P := rfl
    rw [this, MulEquiv.irreducible_iff]
    exact h.1
  · refine eq_univ_iff_forall.mpr fun v ↦ ?_
    rw [mem_vars_iff_degreeOf_ne_zero, show v = σ (σ.symm v) by simp,
      degreeOf_rename_of_injective σ.injective]
    exact mem_vars_iff_degreeOf_ne_zero.mp (by rw [h.2]; exact mem_univ _)

private theorem polyMA_rename_perm (σ : Equiv.Perm (Fin 8)) {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) : PolyMA (rename σ P) := fun v ↦ by
  rw [show v = σ (σ.symm v) by simp, degreeOf_rename_of_injective σ.injective]
  exact hP _

/-- **Common orbits preserve the sector.** -/
theorem irrFull_of_comOrbit {P R : MvPolynomial (Fin 8) K} (hP : PolyMA P) (h : IrrFull P)
    (hc : ComOrbit P R) : IrrFull R := by
  obtain ⟨κ, hκ, e, g, hg, rfl⟩ := hc
  refine irrFull_C_mul hκ ?_
  cases e with
  | false => exact irrFull_cubePull hP h fun _ ↦ hg
  | true =>
    exact irrFull_cubePull (polyMA_rename_perm _ hP) (irrFull_rename_perm _ h) fun _ ↦ hg

/-- **Twisted sources preserve the sector.** -/
theorem irrFull_tsrc {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (h : IrrFull P)
    {m : K × K × K × K} (hm : gdet m ≠ 0) : IrrFull (tsrc P m) :=
  irrFull_cubePull hP h fun k ↦ by
    have h1 : gdet ((1, 0, 0, 1) : K × K × K × K) ≠ 0 := by simp [gdet]
    fin_cases k <;> simpa [parMu] using (by first | exact h1 | exact hm)

/-- **The sector is a declared invariant** (infinite field, any degree, no agreement hypothesis):
a multi-affine `R` declared equivalent to an irreducible multi-affine `P` of full support is
irreducible of full support. -/
theorem irrFull_of_u0DeclEquiv [Infinite K] {P R : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (h : IrrFull P) (hRe : U0DeclEquiv (evalP P) (evalP R)) : IrrFull R := by
  obtain ⟨m, hm, hc⟩ := twClass_of_u0DeclEquiv hP hRe
  exact irrFull_of_comOrbit (polyMA_tsrc P m) (irrFull_tsrc hP h hm.gdet_ne_zero) hc

/-- **Two-sided form**: on multi-affine polynomials, the declared relation never joins the
irreducible full-support sector to its complement. -/
theorem irrFull_iff_of_u0DeclEquiv [Infinite K] {P R : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hR : PolyMA R) (hRe : U0DeclEquiv (evalP P) (evalP R)) : IrrFull P ↔ IrrFull R :=
  ⟨fun h ↦ irrFull_of_u0DeclEquiv hP h hRe,
    fun h ↦ irrFull_of_u0DeclEquiv hR h (Relation.EqvGen.symm _ _ hRe)⟩

/-- A guarded mixed content source is not irreducible of full support. -/
theorem not_irrFull_of_guardedNF {P : MvPolynomial (Fin 8) K}
    (h : MixedContentGuard.GuardedNF P) : ¬ IrrFull P := by
  rintro ⟨hirr, hv⟩
  obtain ⟨u, A, R, hu, rfl, -, -, hR, -, hRv, -, -⟩ := h
  rcases hirr.isUnit_or_isUnit rfl with hA | hR'
  · have hvA := vars_empty_of_isUnit hA
    have hsub : (A * R).vars ⊆ R.vars := by
      refine (vars_mul _ _).trans ?_; rw [hvA, empty_union]
    rw [hv, hRv] at hsub
    fin_cases u
    · exact hu rfl
    all_goals exact absurd hsub (by decide)
  · exact hR.not_isUnit hR'

/-- **Cross-sector separation (O2-E2, mixed degree)**: a guarded mixed content source is never
declared equivalent to a multi-affine irreducible full-support rule. -/
theorem not_u0DeclEquiv_guardedNF_irrFull [Infinite K] {P R : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hg : MixedContentGuard.GuardedNF P) (hR : PolyMA R) (hRf : IrrFull R) :
    ¬ U0DeclEquiv (evalP P) (evalP R) := fun he ↦
  not_irrFull_of_guardedNF hg ((irrFull_iff_of_u0DeclEquiv hP hR he).mpr hRf)

/-! ## Free slots modulo `ρ` are a declared invariant -/

theorem freeSlot_C_mul_iff {k : Fin 8} {P : MvPolynomial (Fin 8) K} {κ : K} (hκ : κ ≠ 0) :
    FreeSlot k (C κ * P) ↔ FreeSlot k P := by
  constructor
  · rintro ⟨c, d, P₀, hcd, hk, hP⟩
    refine ⟨c, d, C κ⁻¹ * P₀, hcd, by rwa [vars_C_mul _ (inv_ne_zero hκ)], ?_⟩
    calc P = C κ⁻¹ * (C κ * P) := by
          rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hκ, C_1, one_mul]
      _ = (C c * X k + C d) * (C κ⁻¹ * P₀) := by rw [hP]; ring
  · rintro ⟨c, d, P₀, hcd, hk, rfl⟩
    exact ⟨c, d, C κ * P₀, hcd, by rwa [vars_C_mul _ hκ], by ring⟩

theorem freeSlot_rename_iff (σ : Equiv.Perm (Fin 8)) (k : Fin 8) (P : MvPolynomial (Fin 8) K) :
    FreeSlot k (rename σ P) ↔ FreeSlot (σ.symm k) P := by
  constructor
  · intro h
    have := freeSlot_rename σ.symm h
    rwa [rename_rename, show (⇑σ.symm ∘ ⇑σ) = id from funext fun x ↦ by simp,
      rename_id_apply] at this
  · intro h
    have := freeSlot_rename σ h
    rwa [Equiv.apply_symm_apply] at this

/-- The reflection `ρ = Symmetry.gen 2` of the declared relation. -/
abbrev ρ : Equiv.Perm (Fin 8) := Symmetry.gen 2

theorem freeSlot_comOrbit {P R : MvPolynomial (Fin 8) K} (hP : PolyMA P) (hc : ComOrbit P R) :
    (∀ k, FreeSlot k R ↔ FreeSlot k P) ∨ (∀ k, FreeSlot k R ↔ FreeSlot (ρ.symm k) P) := by
  obtain ⟨κ, hκ, e, g, hg, rfl⟩ := hc
  cases e with
  | false =>
    left; intro k
    rw [freeSlot_C_mul_iff hκ]
    exact freeSlot_cubePull_iff hP (fun _ ↦ hg) k
  | true =>
    right; intro k
    rw [freeSlot_C_mul_iff hκ]
    simp only [Bool.cond_true]
    rw [freeSlot_cubePull_iff (polyMA_rename_perm _ hP) (fun _ ↦ hg) k, freeSlot_rename_iff]

theorem freeSlot_tsrc {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) {m : K × K × K × K}
    (hm : gdet m ≠ 0) (k : Fin 8) : FreeSlot k (tsrc P m) ↔ FreeSlot k P :=
  freeSlot_cubePull_iff hP (fun j ↦ by
    have h1 : gdet ((1, 0, 0, 1) : K × K × K × K) ≠ 0 := by simp [gdet]
    fin_cases j <;> simpa [parMu] using (by first | exact h1 | exact hm)) k

/-- **Free slots are a declared invariant up to `ρ`** (infinite field, multi-affine source). -/
theorem freeSlot_of_u0DeclEquiv [Infinite K] {P R : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hRe : U0DeclEquiv (evalP P) (evalP R)) :
    (∀ k, FreeSlot k R ↔ FreeSlot k P) ∨ (∀ k, FreeSlot k R ↔ FreeSlot (ρ.symm k) P) := by
  obtain ⟨m, hm, hc⟩ := twClass_of_u0DeclEquiv hP hRe
  rcases freeSlot_comOrbit (polyMA_tsrc P m) hc with h | h
  · exact Or.inl fun k ↦ (h k).trans (freeSlot_tsrc hP hm.gdet_ne_zero k)
  · exact Or.inr fun k ↦ (h k).trans (freeSlot_tsrc hP hm.gdet_ne_zero _)

/-- **Slot `7` free is a declared invariant** (`ρ` fixes `7`). -/
theorem freeSlot_seven_iff_of_u0DeclEquiv [Infinite K] {P R : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hRe : U0DeclEquiv (evalP P) (evalP R)) :
    FreeSlot 7 R ↔ FreeSlot 7 P := by
  rcases freeSlot_of_u0DeclEquiv hP hRe with h | h
  · exact h 7
  · exact (h 7).trans (by rfl)

/-- A content times a vertex kernel has slot `7` free. -/
theorem freeSlot_seven_vertex {A : MvPolynomial (Fin 8) K} (hA7 : (7 : Fin 8) ∉ A.vars)
    {l m : K} (hl : l ≠ 0) : FreeSlot 7 (A * (C l * X 7 + C m)) :=
  ⟨l, m, A, Or.inl hl, hA7, by ring⟩

/-- A content times an irreducible kernel with a second variable has slot `7` not free. -/
theorem not_freeSlot_seven_of_kernel {A R : MvPolynomial (Fin 8) K} (hA0 : A ≠ 0)
    (hR : Irreducible R)
    (hR7 : (7 : Fin 8) ∈ R.vars) {s : Fin 8} (hs : s ∈ R.vars) (hs7 : s ≠ 7) :
    ¬ FreeSlot 7 (A * R) := by
  rintro ⟨c, d, P₀, hcd, hk, hP⟩
  have hdvd : R ∣ (C c * X 7 + C d) * P₀ := ⟨A, by rw [← hP]; ring⟩
  rcases hR.prime.dvd_or_dvd hdvd with h | h
  · -- `R` divides a polynomial in `X₇` alone
    have hL0 : (C c * X 7 + C d : MvPolynomial (Fin 8) K) ≠ 0 := by
      intro h0
      have e0 := congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) h0
      have e1 := congrArg (MvPolynomial.eval (fun _ ↦ (1 : K))) h0
      simp at e0 e1
      rcases hcd with hc | hd
      · exact hc (by rw [e0, add_zero] at e1; exact e1)
      · exact hd e0
    have := degreeOf_le_of_dvd h hL0 s
    have hLs : (C c * X 7 + C d : MvPolynomial (Fin 8) K).degreeOf s = 0 := by
      refine le_antisymm ((degreeOf_add_le s _ _).trans (max_le ?_ (by simp [degreeOf_C])))
        (Nat.zero_le _)
      refine (degreeOf_C_mul_le _ s c).trans ?_
      rw [degreeOf_X]; simp [hs7]
    exact (mem_vars_iff_degreeOf_ne_zero.mp hs) (by omega)
  · have hP0 : P₀ ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hP
      exact (mul_ne_zero hA0 hR.ne_zero) hP
    have := degreeOf_le_of_dvd h hP0 7
    have h0 : P₀.degreeOf 7 = 0 := by
      by_contra h'; exact hk (mem_vars_iff_degreeOf_ne_zero.mpr h')
    exact (mem_vars_iff_degreeOf_ne_zero.mp hR7) (by omega)

/-- **Vertex sources are separated from edge and square sources** (any content, any degree):
`A * (l X₇ + m)` is never declared equivalent to `A' * R` with `R` irreducible, containing `X₇`
and a second variable. -/
theorem not_u0DeclEquiv_vertex_kernel [Infinite K] {A A' R : MvPolynomial (Fin 8) K}
    (hA7 : (7 : Fin 8) ∉ A.vars) (hA'0 : A' ≠ 0) {l m : K} (hl : l ≠ 0)
    (hPMA : PolyMA (A * (C l * X 7 + C m))) (hR : Irreducible R) (hR7 : (7 : Fin 8) ∈ R.vars)
    {s : Fin 8} (hs : s ∈ R.vars) (hs7 : s ≠ 7) :
    ¬ U0DeclEquiv (evalP (A * (C l * X 7 + C m))) (evalP (A' * R)) := fun he ↦
  not_freeSlot_seven_of_kernel hA'0 hR hR7 hs hs7
    ((freeSlot_seven_iff_of_u0DeclEquiv hPMA he).mpr (freeSlot_seven_vertex hA7 hl))

/-! ## The kernel support modulo `ρ` is a declared invariant -/

private theorem vars_sub_of_dvd {R F : MvPolynomial (Fin 8) K} (h : R ∣ F) (hF : F ≠ 0) :
    R.vars ⊆ F.vars := fun v hv ↦ by
  have := degreeOf_le_of_dvd h hF v
  exact mem_vars_iff_degreeOf_ne_zero.mpr (by
    have := mem_vars_iff_degreeOf_ne_zero.mp hv; omega)

/-- An irreducible divisor through `X₇` of an invertible pullback of `A * R` (`A` free of `X₇`,
disjoint from `R`) lives on the variables of `R`. -/
theorem vars_sub_of_dvd_cubePull {A R R' : MvPolynomial (Fin 8) K} (hAMA : PolyMA A)
    (hRMA : PolyMA R) (hdis : Disjoint A.vars R.vars) (hA7 : (7 : Fin 8) ∉ A.vars)
    (hR7 : (7 : Fin 8) ∈ R.vars) (hP0 : A * R ≠ 0) {μ : Fin 8 → K × K × K × K}
    (hμ : ∀ k, gdet (μ k) ≠ 0) (hR' : Irreducible R') (hR'7 : (7 : Fin 8) ∈ R'.vars)
    (hd : R' ∣ cubePull (A * R) μ) : R'.vars ⊆ R.vars := by
  have hPMA : PolyMA (A * R) := HomRedFactor.polyMA_mul_of_disjoint hAMA hRMA (subset_refl _)
    (subset_refl _) hdis
  have hQ0 := cubePull_ne_zero hPMA hP0 hμ
  rw [cubePull_mul_of_disjoint hAMA hRMA (subset_refl _) (subset_refl _) hdis μ] at hd hQ0
  have h3 := right_ne_zero_of_mul hQ0
  have h12 := left_ne_zero_of_mul hQ0
  have h1 := left_ne_zero_of_mul h12
  have h2 := right_ne_zero_of_mul h12
  rcases hR'.prime.dvd_or_dvd hd with hd' | hd'
  · rcases hR'.prime.dvd_or_dvd hd' with hA | hR
    · exact absurd (vars_facePull_subset _ μ A (vars_sub_of_dvd hA h1 hR'7)) hA7
    · exact (vars_sub_of_dvd hR h2).trans (vars_facePull_subset _ μ R)
  · obtain ⟨k, hk, hkd⟩ := (hR'.prime.dvd_finsetProd_iff _).mp hd'
    have hk0 : (C (μ k).2.2.1 * X k + C (μ k).2.2.2 : MvPolynomial (Fin 8) K) ≠ 0 :=
      fun h0 ↦ h3 (prod_eq_zero hk h0)
    have h7 := vars_sub_of_dvd hkd hk0 hR'7
    have hsub : (C (μ k).2.2.1 * X k + C (μ k).2.2.2 : MvPolynomial (Fin 8) K).vars ⊆ {k} :=
      (vars_add_subset _ _).trans (union_subset ((vars_mul _ _).trans (by simp [vars_X]))
        (by simp))
    have : k = 7 := (mem_singleton.mp (hsub h7)).symm
    rw [this] at hk
    exact absurd (mem_union_right _ hR7) (mem_compl.mp hk)

/-- **The kernel support is a declared invariant up to `ρ`** (one inclusion). -/
theorem vars_kernel_sub_of_u0DeclEquiv [Infinite K] {A R A' R' : MvPolynomial (Fin 8) K}
    (hAMA : PolyMA A) (hRMA : PolyMA R) (hdis : Disjoint A.vars R.vars)
    (hA7 : (7 : Fin 8) ∉ A.vars) (hR7 : (7 : Fin 8) ∈ R.vars) (hP0 : A * R ≠ 0)
    (hR' : Irreducible R') (hR'7 : (7 : Fin 8) ∈ R'.vars)
    (he : U0DeclEquiv (evalP (A * R)) (evalP (A' * R'))) :
    R'.vars ⊆ R.vars ∨ R'.vars ⊆ R.vars.map ρ.toEmbedding := by
  have hPMA : PolyMA (A * R) := HomRedFactor.polyMA_mul_of_disjoint hAMA hRMA (subset_refl _)
    (subset_refl _) hdis
  obtain ⟨m, hm, κ, hκ, e, g, hg, hc⟩ := twClass_of_u0DeclEquiv hPMA he
  have hm0 := hm.gdet_ne_zero
  have hμ : ∀ k, gdet (gmul (parMu (1, 0, 0, 1) m k) g) ≠ 0 := fun k ↦ by
    rw [gdet_gmul]
    refine mul_ne_zero ?_ hg
    have h1 : gdet ((1, 0, 0, 1) : K × K × K × K) ≠ 0 := by simp [gdet]
    fin_cases k <;> simpa [parMu] using (by first | exact h1 | exact hm0)
  have hκu : IsUnit (C κ : MvPolynomial (Fin 8) K) := (Ne.isUnit hκ).map C
  have hdR : R' ∣ cubePull (cond e (rename ρ (tsrc (A * R) m)) (tsrc (A * R) m)) (fun _ ↦ g) := by
    have h1 : R' ∣ A' * R' := dvd_mul_left _ _
    rw [hc] at h1
    exact (hκu.dvd_mul_left).mp h1
  have hcomp : cubePull (tsrc (A * R) m) (fun _ ↦ g) =
      cubePull (A * R) (fun k ↦ gmul (parMu (1, 0, 0, 1) m k) g) := by
    rw [tsrc, cubePull_cubePull hPMA]
  cases e with
  | false =>
    left
    simp only [Bool.cond_false, hcomp] at hdR
    exact vars_sub_of_dvd_cubePull hAMA hRMA hdis hA7 hR7 hP0 hμ hR' hR'7 hdR
  | true =>
    right
    simp only [Bool.cond_true] at hdR
    have hpar : parMu g g = fun _ ↦ g := funext fun k ↦ by fin_cases k <;> rfl
    rw [← hpar, cubePull_rename_gen_two (polyMA_tsrc _ _) g g, hpar, hcomp] at hdR
    set Q := cubePull (A * R) (fun k ↦ gmul (parMu (1, 0, 0, 1) m k) g)
    have hd2 : rename ρ.symm R' ∣ Q := by
      have := map_dvd (rename ρ.symm) hdR
      rwa [rename_rename, show (⇑ρ.symm ∘ ⇑ρ) = id from funext fun x ↦ by simp,
        rename_id_apply] at this
    have hirr2 : Irreducible (rename ρ.symm R') := by
      have : rename ρ.symm R' = (renameEquiv K ρ.symm).toMulEquiv R' := rfl
      rw [this, MulEquiv.irreducible_iff]; exact hR'
    have hρ7 : ρ.symm 7 = 7 := by decide
    have hv7 : ∀ v, v ∈ R'.vars → ρ.symm v ∈ (rename ρ.symm R').vars := fun v hv ↦ by
      rw [mem_vars_iff_degreeOf_ne_zero, degreeOf_rename_of_injective ρ.symm.injective]
      exact mem_vars_iff_degreeOf_ne_zero.mp hv
    have h7' : (7 : Fin 8) ∈ (rename ρ.symm R').vars := hρ7 ▸ hv7 7 hR'7
    have hsub := vars_sub_of_dvd_cubePull hAMA hRMA hdis hA7 hR7 hP0 hμ hirr2 h7' hd2
    intro v hv
    exact mem_map.mpr ⟨ρ.symm v, hsub (hv7 v hv), by simp⟩

/-- **The intrinsic kernel tag**: for two guarded-type sources `A * R`, `A' * R'` with kernels on
principal supports `U_u`, `U_{u'}` (`u, u' ≠ 0`), declared equivalence forces `u' = u` or
`u' = ρ u` (`ρ` exchanges `1 ↔ 3`, `4 ↔ 6`). So vertex, edge, middle-square and outer-square
sources are pairwise separated, any content, any degree. -/
theorem kernelTag_of_u0DeclEquiv [Infinite K] {A R A' R' : MvPolynomial (Fin 8) K} {u u' : Fin 8}
    (hu : u ≠ 0) (hu' : u' ≠ 0)
    (hAMA : PolyMA A) (hRMA : PolyMA R) (hA7 : (7 : Fin 8) ∉ A.vars)
    (hdis : ∀ s ∈ R.vars, s ∉ A.vars) (hR : Irreducible R) (hRv : R.vars = principalSupport u)
    (hA'MA : PolyMA A') (hR'MA : PolyMA R') (hA'7 : (7 : Fin 8) ∉ A'.vars)
    (hdis' : ∀ s ∈ R'.vars, s ∉ A'.vars) (hR' : Irreducible R')
    (hR'v : R'.vars = principalSupport u') (hA0 : A ≠ 0) (hA'0 : A' ≠ 0)
    (he : U0DeclEquiv (evalP (A * R)) (evalP (A' * R'))) : u' = u ∨ u' = ρ u := by
  have h7 : ∀ w : Fin 8, w ≠ 0 → (7 : Fin 8) ∈ principalSupport w := by decide
  have hd1 : Disjoint A.vars R.vars := disjoint_left.mpr fun s hsA hsR ↦ hdis s hsR hsA
  have hd2 : Disjoint A'.vars R'.vars := disjoint_left.mpr fun s hsA hsR ↦ hdis' s hsR hsA
  have i1 := vars_kernel_sub_of_u0DeclEquiv hAMA hRMA hd1 hA7 (hRv ▸ h7 u hu)
    (mul_ne_zero hA0 hR.ne_zero) hR' (hR'v ▸ h7 u' hu') he
  have i2 := vars_kernel_sub_of_u0DeclEquiv hA'MA hR'MA hd2 hA'7 (hR'v ▸ h7 u' hu')
    (mul_ne_zero hA'0 hR'.ne_zero) hR (hRv ▸ h7 u hu) (Relation.EqvGen.symm _ _ he)
  rw [hRv, hR'v] at i1 i2
  have key : ∀ a b : Fin 8, a ≠ 0 → b ≠ 0 →
      (principalSupport b ⊆ principalSupport a ∨
        principalSupport b ⊆ (principalSupport a).map ρ.toEmbedding) →
      (principalSupport a ⊆ principalSupport b ∨
        principalSupport a ⊆ (principalSupport b).map ρ.toEmbedding) → b = a ∨ b = ρ a := by
    decide
  exact key u u' hu hu' i1 i2


end

end IntegrableSystems.CubeType.MixedSectorInvariant
