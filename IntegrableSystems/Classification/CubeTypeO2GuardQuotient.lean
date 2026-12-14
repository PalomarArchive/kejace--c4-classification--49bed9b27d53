module

public import IntegrableSystems.Classification.CubeTypeMixedSectorInvariant
public import IntegrableSystems.Classification.CubeTypeMixedTwistedPole
public import IntegrableSystems.Classification.CubeTypeMixedVertexComplete
public import IntegrableSystems.Classification.CubeTypeO2MainConditionalCore
public import IntegrableSystems.Classification.CubeTypeO2IrrFullList

/-!
# O2M-Q: the declared quotient of the guarded sector

Notes `docs/conjectures/o2-mixed-content-cover.md` §17; blueprint `thm:o2m_quotient_assembly`.

A guarded source (`MixedContentGuard.GuardedNF`) is `A * R` with a kernel `R` on a principal
support `U_u`, `u ≠ 0`, in its stratum normal form, and content `A` satisfying the kernel guard.

* `GuardedAt u P`: the guarded normal form with the stratum `u` fixed.
  `kernelTag_of_guardedAt`: declared equivalent guarded sources have kernel tags `u' = u` or
  `u' = ρ u` (from `MixedSectorInvariant.kernelTag_of_u0DeclEquiv`).
* **Vertex kernels** (`u = 7`, `R = l X₇ + m`): the common translation by `−m/l` is a declared
  step (`u0DeclEquiv_u0Transl`) and turns `A * R` into `B * X₇` with
  `B = l · A(X + t)` (`vertex_reduce`). Hence (`u0DeclEquiv_iff_vertexRel`) the declared class is
  the exact vertex class `MixedVertexComplete.VertexClassRel B` of the translated content:
  common orbits with nonzero top coefficient of `B * X₇` and of the checkerboard substitution
  of its (unique) sign-homogeneous projective point. Proved, any content.
* **Non-vertex kernels**: for a pole-rich guarded source the declared class is the twisted
  class `TwClass P` (`MixedTwistedPole.u0DeclEquiv_iff_twClass`).
* `GuardRel`: the explicit relation (vertex class of the translated content for vertex
  sources, twisted class otherwise). `separationInputs_guard`:
  `SeparationInputs GuardList U0DeclEquiv GuardRel`, **conditional on** `NonVertexPoleRich`
  (every non-vertex guarded source is pole-rich).

`NonVertexPoleRich` is proved in `CubeTypeO2GuardPoleEdge` (edge kernels) and
`CubeTypeO2GuardPoleSquare` (square kernels, `O2GuardPoleSquare.nonVertexPoleRich`).

Not claimed here: an enumeration of the reached twisted data `TwReach` for the mixed kernels
(the relation is the twisted class itself); O2, BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2GuardQuotient

open Function Finset MvPolynomial
open MixedContentCover MixedContentGuard MixedSectorInvariant MixedTwistedOrbit MixedTwistedPole
  MixedVertexComplete O2MainConditional

noncomputable section

variable {K : Type*} [Field K]

/-! ## Guarded sources with a fixed stratum -/

/-- The guarded normal form with stratum `u`. -/
def GuardedAt (u : Fin 8) (P : MvPolynomial (Fin 8) K) : Prop :=
  ∃ (A R : MvPolynomial (Fin 8) K), u ≠ 0 ∧ P = A * R ∧
    (7 : Fin 8) ∉ A.vars ∧ (∀ s ∈ R.vars, s ∉ A.vars) ∧ Irreducible R ∧ PolyMA R ∧
    R.vars = principalSupport u ∧ strataForm (fun _ ↦ False) SqOneNF MidNF SqThreeNF u R ∧
    KernelGuard u A R

theorem guardedNF_iff_exists_guardedAt {P : MvPolynomial (Fin 8) K} :
    GuardedNF P ↔ ∃ u, GuardedAt u P := Iff.rfl

/-- The guarded sector as a list. -/
def GuardList (P : MvPolynomial (Fin 8) K) : Prop := PolyMA P ∧ GuardedNF P

theorem genericAgree_of_guardedNF [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hg : GuardedNF P) : GenericAgree (evalP P) :=
  (genericAgree_iff_guardedNF hP (not_irrFull_of_guardedNF hg)).mpr hg

theorem polyMA_left_of_mul {A R : MvPolynomial (Fin 8) K} (h : PolyMA (A * R)) (hR : R ≠ 0)
    (hA : A ≠ 0) : PolyMA A := fun v ↦ by
  have := h v
  rw [degreeOf_mul_eq hA hR] at this
  omega

/-! ## Vertex sources -/

/-- A vertex source: `A * (l X₇ + m)` with `l ≠ 0` and `A` free of `X₇`. -/
def VtxSrc (P : MvPolynomial (Fin 8) K) : Prop :=
  ∃ (A : MvPolynomial (Fin 8) K) (l m : K), l ≠ 0 ∧ (7 : Fin 8) ∉ A.vars ∧
    P = A * (C l * X 7 + C m)

theorem vtxSrc_of_guardedAt_seven {P : MvPolynomial (Fin 8) K} (h : GuardedAt 7 P) :
    VtxSrc P := by
  obtain ⟨A, R, -, rfl, hA7, -, -, -, -, hform, -⟩ := h
  obtain ⟨l, m, hl, rfl⟩ : VertexForm R := hform
  exact ⟨A, l, m, hl, hA7, rfl⟩

theorem polyMA_vertexKernel (l m : K) : PolyMA (C l * X 7 + C m : MvPolynomial (Fin 8) K) :=
  fun v ↦ (degreeOf_add_le v _ _).trans (max_le ((degreeOf_C_mul_le _ v l).trans
    (by rw [degreeOf_X]; split_ifs <;> omega)) (by rw [degreeOf_C]; omega))

theorem vars_vertexKernel {l : K} (hl : l ≠ 0) (m : K) :
    (C l * X 7 + C m : MvPolynomial (Fin 8) K).vars = principalSupport 7 := by
  have h1 : (C l * X 7 + C m : MvPolynomial (Fin 8) K).vars ⊆ {7} :=
    (vars_add_subset _ _).trans (union_subset (by rw [vars_C_mul _ hl, vars_X])
      (by rw [vars_C]; exact empty_subset _))
  have h2 : (7 : Fin 8) ∈ (C l * X 7 + C m : MvPolynomial (Fin 8) K).vars :=
    O2IrrFullList.mem_vars_of_eval_update_ne 0 1 0 (by simp [hl])
  rw [show principalSupport (7 : Fin 8) = {7} by decide]
  exact subset_antisymm h1 (singleton_subset_iff.mpr h2)

theorem irreducible_vertexKernel {l : K} (hl : l ≠ 0) (m : K) :
    Irreducible (C l * X 7 + C m : MvPolynomial (Fin 8) K) := by
  set R : MvPolynomial (Fin 8) K := C l * X 7 + C m
  have hd : R.totalDegree ≤ 1 := (totalDegree_add _ _).trans (max_le
    ((totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X]))
    (by rw [totalDegree_C]; omega))
  have hR0 : R.totalDegree ≠ 0 := by
    intro h0
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    have : R.vars = principalSupport 7 := vars_vertexKernel hl m
    rw [h0, vars_C] at this
    exact absurd this (by decide)
  exact O2IrrFullList.irreducible_of_totalDegree_le_one hd hR0

/-- **A non-vertex guarded source is not a vertex source** (kernel tag). -/
theorem not_vtxSrc_of_guardedAt [Infinite K] {u : Fin 8} {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hP0 : P ≠ 0) (h : GuardedAt u P) (hu7 : u ≠ 7) : ¬ VtxSrc P := by
  rintro ⟨A', l, m, hl, hA'7, hP'⟩
  obtain ⟨A, R, hu, rfl, hA7, hdis, hR, hRMA, hRv, -, -⟩ := h
  have hA0 : A ≠ 0 := left_ne_zero_of_mul hP0
  have hA'0 : A' ≠ 0 := by rintro rfl; rw [zero_mul] at hP'; exact hP0 hP'
  have hAMA := polyMA_left_of_mul hP hR.ne_zero hA0
  have hR'0 : (C l * X 7 + C m : MvPolynomial (Fin 8) K) ≠ 0 :=
    (irreducible_vertexKernel hl m).ne_zero
  have hA'MA := polyMA_left_of_mul (hP' ▸ hP) hR'0 hA'0
  have hdis' : ∀ s ∈ (C l * X 7 + C m : MvPolynomial (Fin 8) K).vars, s ∉ A'.vars := by
    intro s hs
    rw [vars_vertexKernel hl m, show principalSupport (7 : Fin 8) = {7} by decide,
      mem_singleton] at hs
    exact hs ▸ hA'7
  have he : U0DeclEquiv (evalP (A * R)) (evalP (A' * (C l * X 7 + C m))) := by
    rw [← hP']; exact Relation.EqvGen.refl _
  have key := kernelTag_of_u0DeclEquiv hu (by decide) hAMA hRMA hA7 hdis hR hRv hA'MA
    (polyMA_vertexKernel l m) hA'7 hdis' (irreducible_vertexKernel hl m) (vars_vertexKernel hl m)
    hA0 hA'0 he
  have hρ : ∀ w : Fin 8, (7 : Fin 8) = ρ w → w = 7 := by decide
  rcases key with h | h
  · exact hu7 h.symm
  · exact hu7 (hρ u h)

/-! ### The common translation is a declared step -/

theorem exists_regular_of_genericAgree [Infinite K] {Q : (Fin 8 → K) → K}
    (hG : GenericAgree Q) : ∃ v : Initial K, v.EightSlopeRegular Q := by
  obtain ⟨g, hg, hgood⟩ := hG
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr hg
  exact ⟨initialOfCoords z, (hgood z hz).1⟩

/-- **Common translations are declared** for a generically agreeing multi-affine source. -/
theorem u0DeclEquiv_u0Transl [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hG : GenericAgree (evalP P)) (t : K) :
    U0DeclEquiv (evalP P) (evalP (u0Transl t P)) := by
  rw [u0Transl_eq_cubePull hP t]
  obtain ⟨v, hv⟩ := exists_regular_of_genericAgree hG
  exact Relation.EqvGen.rel _ _ (u0DeclStep_cubePull_const hP (g := (1, t, 0, 1))
    (by simp [gdet]) ⟨v, hv, fun x _ ↦ by simp⟩)

theorem polyMA_u0Transl {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (t : K) :
    PolyMA (u0Transl t P) := fun v ↦ by rw [degreeOf_u0Transl]; exact hP v

/-- The translated content of a vertex source. -/
def vtxContent (A : MvPolynomial (Fin 8) K) (l m : K) : MvPolynomial (Fin 8) K :=
  C l * u0Transl (-m / l) A

theorem u0Transl_vertex {A : MvPolynomial (Fin 8) K} {l : K} (hl : l ≠ 0) (m : K) :
    u0Transl (-m / l) (A * (C l * X 7 + C m)) = vtxContent A l m * X 7 := by
  have hk : u0Transl (-m / l) (C l * X 7 + C m : MvPolynomial (Fin 8) K) = C l * X 7 := by
    simp only [u0Transl, map_add, map_mul, aeval_C, aeval_X, algebraMap_eq]
    have : C l * C (-m / l) + C m = (0 : MvPolynomial (Fin 8) K) := by
      rw [← C_mul, ← C_add, show l * (-m / l) + m = 0 by field_simp; ring, C_0]
    linear_combination this
  rw [vtxContent, show u0Transl (-m / l) (A * (C l * X 7 + C m)) =
    u0Transl (-m / l) A * u0Transl (-m / l) (C l * X 7 + C m) from map_mul _ _ _, hk]
  ring

/-- **Reduction of a vertex source to the vertex `X₇`.** -/
theorem vertex_reduce [Infinite K] {A : MvPolynomial (Fin 8) K} {l : K} (hl : l ≠ 0) (m : K)
    (hA7 : (7 : Fin 8) ∉ A.vars) (hP : PolyMA (A * (C l * X 7 + C m)))
    (hG : GenericAgree (evalP (A * (C l * X 7 + C m)))) :
    PolyMA (vtxContent A l m) ∧ (7 : Fin 8) ∉ (vtxContent A l m).vars ∧
      U0DeclEquiv (evalP (A * (C l * X 7 + C m))) (evalP (vtxContent A l m * X 7)) ∧
      GenericAgree (evalP (vtxContent A l m * X 7)) := by
  have hA0 : A ≠ 0 := left_ne_zero_of_mul (ne_zero_of_genericAgree_evalP hG)
  have hAMA := polyMA_left_of_mul hP (irreducible_vertexKernel hl m).ne_zero hA0
  have he := u0DeclEquiv_u0Transl hP hG (-m / l)
  rw [u0Transl_vertex hl m] at he
  refine ⟨fun v ↦ (degreeOf_C_mul_le _ v l).trans (polyMA_u0Transl hAMA _ v), ?_, he,
    (genericAgree_iff_of_u0DeclEquiv he).mp hG⟩
  rw [vtxContent, vars_C_mul _ hl, vars_u0Transl]
  exact hA7

/-- The explicit vertex relation: the vertex class of the translated content. -/
def VertexRel (P P' : MvPolynomial (Fin 8) K) : Prop :=
  ∃ (A : MvPolynomial (Fin 8) K) (l m : K), l ≠ 0 ∧ (7 : Fin 8) ∉ A.vars ∧
    P = A * (C l * X 7 + C m) ∧ VertexClassRel (vtxContent A l m) P'

theorem vtxSrc_of_vertexRel {P P' : MvPolynomial (Fin 8) K} (h : VertexRel P P') : VtxSrc P := by
  obtain ⟨A, l, m, hl, hA7, hP, -⟩ := h
  exact ⟨A, l, m, hl, hA7, hP⟩

/-- **The declared class of a vertex source** (any content, any degree, any infinite field). -/
theorem u0DeclEquiv_iff_vertexRel [Infinite K] {P P' : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hG : GenericAgree (evalP P)) (hV : VtxSrc P) :
    U0DeclEquiv (evalP P) (evalP P') ↔ VertexRel P P' := by
  have red : ∀ (A : MvPolynomial (Fin 8) K) (l m : K), l ≠ 0 → (7 : Fin 8) ∉ A.vars →
      P = A * (C l * X 7 + C m) →
      (U0DeclEquiv (evalP P) (evalP P') ↔ VertexClassRel (vtxContent A l m) P') := by
    rintro A l m hl hA7 rfl
    obtain ⟨hB, hB7, he, hGB⟩ := vertex_reduce hl m hA7 hP hG
    rw [← u0DeclEquiv_vertex_class_iff hB hB7 hGB]
    exact ⟨fun h ↦ Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ he) h,
      fun h ↦ Relation.EqvGen.trans _ _ _ he h⟩
  constructor
  · intro h
    obtain ⟨A, l, m, hl, hA7, hPe⟩ := hV
    exact ⟨A, l, m, hl, hA7, hPe, (red A l m hl hA7 hPe).mp h⟩
  · rintro ⟨A, l, m, hl, hA7, hPe, hc⟩
    exact (red A l m hl hA7 hPe).mpr hc

/-! ## The explicit relation on the guarded sector -/

/-- **The explicit relation on guarded sources**: the vertex class of the translated content for
vertex sources, the twisted class otherwise. -/
def GuardRel (P P' : MvPolynomial (Fin 8) K) : Prop :=
  VertexRel P P' ∨ (¬ VtxSrc P ∧ TwClass P P')

/-- **Named input**: every non-vertex guarded source is pole-rich. -/
def NonVertexPoleRich (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Fin 8) K, PolyMA P → GuardedNF P → ¬ VtxSrc P → PoleRich (evalP P)

/-- The declared class of a pole-rich non-vertex guarded source is its twisted class. -/
theorem u0DeclEquiv_iff_guardRel_of_poleRich [Infinite K] {P P' : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hG : GenericAgree (evalP P)) (hV : ¬ VtxSrc P) (hR : PoleRich (evalP P)) :
    U0DeclEquiv (evalP P) (evalP P') ↔ GuardRel P P' := by
  rw [u0DeclEquiv_iff_twClass hP (ne_zero_of_genericAgree_evalP hG) hR]
  exact ⟨fun h ↦ Or.inr ⟨hV, h⟩, fun h ↦ h.elim (fun h' ↦ absurd (vtxSrc_of_vertexRel h') hV)
    (fun h' ↦ h'.2)⟩

theorem u0DeclEquiv_iff_guardRel_of_vtxSrc [Infinite K] {P P' : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hG : GenericAgree (evalP P)) (hV : VtxSrc P) :
    U0DeclEquiv (evalP P) (evalP P') ↔ GuardRel P P' := by
  rw [u0DeclEquiv_iff_vertexRel hP hG hV]
  exact ⟨Or.inl, fun h ↦ h.elim id (fun h' ↦ absurd hV h'.1)⟩

/-- **O2M-Q, separation inside the guarded sector, conditional on `NonVertexPoleRich`**
(`K` algebraically closed of characteristic `0`). -/
theorem separationInputs_guard [IsAlgClosed K] [CharZero K] (hPR : NonVertexPoleRich K) :
    SeparationInputs (GuardList (K := K)) U0DeclEquiv GuardRel := by
  have : Infinite K := IsAlgClosed.instInfinite
  rintro P P' ⟨hP, hg⟩ -
  have hG := genericAgree_of_guardedNF hP hg
  by_cases hV : VtxSrc P
  · exact u0DeclEquiv_iff_guardRel_of_vtxSrc hP hG hV
  · exact u0DeclEquiv_iff_guardRel_of_poleRich hP hG hV (hPR P hP hg hV)

/-- **Kernel tags of declared equivalent guarded sources** agree up to `ρ`. -/
theorem kernelTag_of_guardedAt [IsAlgClosed K] [CharZero K] {u u' : Fin 8}
    {P P' : MvPolynomial (Fin 8) K} (hP : PolyMA P) (h : GuardedAt u P) (hP' : PolyMA P')
    (h' : GuardedAt u' P') (he : U0DeclEquiv (evalP P) (evalP P')) : u' = u ∨ u' = ρ u := by
  have : Infinite K := IsAlgClosed.instInfinite
  have hP0 := ne_zero_of_genericAgree_evalP (genericAgree_of_guardedNF hP ⟨u, h⟩)
  have hP'0 := ne_zero_of_genericAgree_evalP (genericAgree_of_guardedNF hP' ⟨u', h'⟩)
  obtain ⟨A, R, hu, rfl, hA7, hdis, hR, hRMA, hRv, -, -⟩ := h
  obtain ⟨A', R', hu', rfl, hA'7, hdis', hR', hR'MA, hR'v, -, -⟩ := h'
  have hA0 := left_ne_zero_of_mul hP0
  have hA'0 := left_ne_zero_of_mul hP'0
  exact kernelTag_of_u0DeclEquiv hu hu' (polyMA_left_of_mul hP hR.ne_zero hA0) hRMA hA7 hdis hR
    hRv (polyMA_left_of_mul hP' hR'.ne_zero hA'0) hR'MA hA'7 hdis' hR' hR'v hA0 hA'0 he

end

end IntegrableSystems.CubeType.O2GuardQuotient
