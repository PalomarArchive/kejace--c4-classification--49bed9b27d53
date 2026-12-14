module

public import IntegrableSystems.Classification.CubeTypeHomRedFactor
public import IntegrableSystems.Classification.CubeTypeO2ListLevelTwistCore

/-!
# Parity pencils: the two-pencil Rayleigh identity and parity rank at most two

Global-strategy report `docs/literature-search/o2-global-strategy-2026-11-25.md`, §5 item 3 (the
elementary Lean layer of the parity-rank-2 programme).

Slots: `0 = 000, 1 = 100, 2 = 010, 3 = 001, 4 = 110, 5 = 101, 6 = 011, 7 = 111`; the even slots
are `{0, 4, 5, 6}`, the odd slots `{1, 2, 3, 7}`.

* `pderiv_comm`: partial derivatives of `MvPolynomial` commute (project-local supplement).
* `rayleigh_two_pencil`: **the two-pencil Rayleigh identity**. If `pderiv i` kills `C, D` and
  `pderiv j` kills `A, B`, then for `P = A C − B D`,
  `Δ_ij P = P_i P_j − P P_ij = (A B_i − B A_i)(C D_j − D C_j)`.
  `rayleigh_two_pencil_vars`: the same with `A, B` on the even slots, `C, D` on the odd slots,
  `i` even and `j` odd.
* `ParityRankLE2`: `P = A C − B D` with `A, B` multi-affine on the even slots and `C, D`
  multi-affine on the odd slots. `rayleigh_factor_of_parityRankLE2`: then `Δ_ij P` is a product of
  an even-slot and an odd-slot polynomial.
* Invariance: `parityRankLE2_C_mul` (scalars), `parityRankLE2_cubePull` (**every** slotwise
  pullback `cubePull P μ`, no invertibility needed; this covers common Möbius maps, value
  twists and the checkerboard twist), `parityRankLE2_rename` (parity-preserving renamings,
  in particular the reversal `ρ = Symmetry.gen 2`), `parityRankLE2_of_u0DeclStep` and
  `parityRankLE2_of_u0DeclStep_symm` (both directions of a declared O2 step between polynomial
  representatives), and `parityRankFn_iff_of_u0DeclEquiv` (**invariance under the declared
  O2 relation `U0DeclEquiv`**, via polynomial representatives, over an infinite field).
* Schwarzian BKP: `sBKPc_zero_eq` (explicit form), `parityRankLE2_sBKPc_zero`,
  `parityRankLE2_sBKPγ` (all level twists), `sBKPγ_eq_pencils` (the explicit pencils of
  `sBKP^γ`), and `rayleigh_sBKPc_zero`:
  `Δ₀₇(sBKP) = (X₁−X₂)(X₁−X₃)(X₂−X₃)(X₄−X₅)(X₄−X₆)(X₅−X₆)`.

Not claimed: any classification of the parity-rank-2 family, the parity flattening matrix and
its rank under general maps, Conjecture S, O2, BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.ParityPencil

open Function Finset MvPolynomial
open HomRedFactor O2ListLevelTwist ConfluentSBKP

noncomputable section

/-! ## Project-local Mathlib supplement — commuting partial derivatives -/

section PDeriv

variable {R σ : Type*} [CommRing R]

/-- **Partial derivatives commute**: `∂ᵢ ∂ⱼ p = ∂ⱼ ∂ᵢ p`. Project-local Mathlib supplement (induction on the polynomial). -/
theorem pderiv_comm (i j : σ) (p : MvPolynomial σ R) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n h =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, pderiv_X, h, Pi.single_apply]
    split_ifs <;> simp only [pderiv_one, map_zero, mul_zero, add_zero, mul_one] <;> ring

/-- **The two-pencil Rayleigh identity** (any variable type): if `∂ᵢ C = ∂ᵢ D = 0` and
`∂ⱼ A = ∂ⱼ B = 0`, then for `P = A C − B D`,
`P_i P_j − P P_ij = (A B_i − B A_i)(C D_j − D C_j)`. -/
theorem rayleigh_two_pencil (A B C D : MvPolynomial σ R) (i j : σ) (hCi : pderiv i C = 0)
    (hDi : pderiv i D = 0) (hAj : pderiv j A = 0) (hBj : pderiv j B = 0) :
    pderiv i (A * C - B * D) * pderiv j (A * C - B * D) -
        (A * C - B * D) * pderiv i (pderiv j (A * C - B * D)) =
      (A * pderiv i B - B * pderiv i A) * (C * pderiv j D - D * pderiv j C) := by
  have hCij : pderiv i (pderiv j C) = 0 := by rw [pderiv_comm, hCi, map_zero]
  have hDij : pderiv i (pderiv j D) = 0 := by rw [pderiv_comm, hDi, map_zero]
  simp only [map_sub, Derivation.leibniz, smul_eq_mul, hCi, hDi, hAj, hBj, hCij, hDij,
    mul_zero, add_zero, zero_add]
  ring

end PDeriv

variable {K : Type*} [Field K]

/-! ## Parity slots -/

/-- The even slots `{000, 110, 101, 011} = {0, 4, 5, 6}`. -/
def evenSlots : Finset (Fin 8) := {0, 4, 5, 6}

/-- The odd slots `{100, 010, 001, 111} = {1, 2, 3, 7}`. -/
def oddSlots : Finset (Fin 8) := {1, 2, 3, 7}

theorem disjoint_evenSlots_oddSlots : Disjoint evenSlots oddSlots := by decide

theorem evenSlots_union_oddSlots : evenSlots ∪ oddSlots = univ := by decide

/-- The Rayleigh discriminant `Δ_ij P = P_i P_j − P P_ij`. -/
def rayleigh (i j : Fin 8) (P : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  pderiv i P * pderiv j P - P * pderiv i (pderiv j P)

/-- **The two-pencil Rayleigh identity, parity form**: `A, B` on the even slots, `C, D` on the
odd slots, `i` even, `j` odd. -/
theorem rayleigh_two_pencil_vars {A B C D : MvPolynomial (Fin 8) K} (hA : A.vars ⊆ evenSlots)
    (hB : B.vars ⊆ evenSlots) (hC : C.vars ⊆ oddSlots) (hD : D.vars ⊆ oddSlots) {i j : Fin 8}
    (hi : i ∈ evenSlots) (hj : j ∈ oddSlots) :
    rayleigh i j (A * C - B * D) =
      (A * pderiv i B - B * pderiv i A) * (C * pderiv j D - D * pderiv j C) := by
  have hio : i ∉ oddSlots := fun h ↦ disjoint_left.mp disjoint_evenSlots_oddSlots hi h
  have hje : j ∉ evenSlots := fun h ↦ disjoint_left.mp disjoint_evenSlots_oddSlots h hj
  exact rayleigh_two_pencil A B C D i j (pderiv_eq_zero_of_notMem_vars fun h ↦ hio (hC h))
    (pderiv_eq_zero_of_notMem_vars fun h ↦ hio (hD h))
    (pderiv_eq_zero_of_notMem_vars fun h ↦ hje (hA h))
    (pderiv_eq_zero_of_notMem_vars fun h ↦ hje (hB h))

/-! ## Parity rank at most two -/

/-- **Parity rank at most two**: `P = A C − B D` with `A, B` multi-affine on the even slots and
`C, D` multi-affine on the odd slots (equivalently, the `16 × 16` parity flattening of `P` has
rank at most two; the flattening itself is not formalised here). -/
def ParityRankLE2 (P : MvPolynomial (Fin 8) K) : Prop :=
  ∃ A B C D : MvPolynomial (Fin 8) K, PolyMA A ∧ PolyMA B ∧ PolyMA C ∧ PolyMA D ∧
    A.vars ⊆ evenSlots ∧ B.vars ⊆ evenSlots ∧ C.vars ⊆ oddSlots ∧ D.vars ⊆ oddSlots ∧
    P = A * C - B * D

/-- A difference of two multi-affine polynomials is multi-affine. -/
theorem polyMA_sub {P Q : MvPolynomial (Fin 8) K} (hP : PolyMA P) (hQ : PolyMA Q) :
    PolyMA (P - Q) := fun v ↦
  (degreeOf_sub_le v P Q).trans (max_le (hP v) (hQ v))

/-- A polynomial of parity rank at most two is multi-affine. -/
theorem polyMA_of_parityRankLE2 {P : MvPolynomial (Fin 8) K} (h : ParityRankLE2 P) :
    PolyMA P := by
  obtain ⟨A, B, C, D, hA, hB, hC, hD, hAv, hBv, hCv, hDv, rfl⟩ := h
  exact polyMA_sub (polyMA_mul_of_disjoint hA hC hAv hCv disjoint_evenSlots_oddSlots)
    (polyMA_mul_of_disjoint hB hD hBv hDv disjoint_evenSlots_oddSlots)

/-- Partial derivatives stay on the slots: `vars F ⊆ U → vars (∂ₖ F) ⊆ U`. -/
private theorem pp_vars_pderiv_subset {F : MvPolynomial (Fin 8) K} (k : Fin 8)
    {U : Finset (Fin 8)} (hF : F.vars ⊆ U) : (pderiv k F).vars ⊆ U := by
  classical
  have hF' : F ∈ supported K (↑U : Set (Fin 8)) := mem_supported.mpr (by exact_mod_cast hF)
  rw [supported_eq_adjoin_X] at hF'
  have key : pderiv k F ∈ supported K (↑U : Set (Fin 8)) := by
    refine Algebra.adjoin_induction (p := fun x _ ↦ pderiv k x ∈ supported K (↑U : Set (Fin 8)))
      ?_ ?_ ?_ ?_ hF'
    · rintro _ ⟨v, -, rfl⟩
      rw [pderiv_X, Pi.single_apply]
      split_ifs
      · exact Subalgebra.one_mem _
      · exact Subalgebra.zero_mem _
    · intro r
      rw [MvPolynomial.algebraMap_eq, pderiv_C]
      exact Subalgebra.zero_mem _
    · intro x y _ _ hx hy
      rw [map_add]
      exact Subalgebra.add_mem _ hx hy
    · intro x y hx' hy' hx hy
      rw [← supported_eq_adjoin_X] at hx' hy'
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ hx' hy) (Subalgebra.mul_mem _ hy' hx)
  exact_mod_cast mem_supported.mp key

/-- **The Rayleigh discriminant of a parity-rank-two polynomial factors** into an even-slot
times an odd-slot polynomial, for `i` even and `j` odd. -/
theorem rayleigh_factor_of_parityRankLE2 {P : MvPolynomial (Fin 8) K} (h : ParityRankLE2 P)
    {i j : Fin 8} (hi : i ∈ evenSlots) (hj : j ∈ oddSlots) :
    ∃ E O : MvPolynomial (Fin 8) K, E.vars ⊆ evenSlots ∧ O.vars ⊆ oddSlots ∧
      rayleigh i j P = E * O := by
  classical
  obtain ⟨A, B, C, D, -, -, -, -, hAv, hBv, hCv, hDv, rfl⟩ := h
  have hd : ∀ (F : MvPolynomial (Fin 8) K) (k : Fin 8) (U : Finset (Fin 8)), F.vars ⊆ U →
      (pderiv k F).vars ⊆ U := fun F k U hF ↦ pp_vars_pderiv_subset k hF
  refine ⟨A * pderiv i B - B * pderiv i A, C * pderiv j D - D * pderiv j C, ?_, ?_,
    rayleigh_two_pencil_vars hAv hBv hCv hDv hi hj⟩
  · exact Finset.Subset.trans (vars_sub_subset _) (union_subset
      ((vars_mul _ _).trans (union_subset hAv (hd B i _ hBv)))
      ((vars_mul _ _).trans (union_subset hBv (hd A i _ hAv))))
  · exact Finset.Subset.trans (vars_sub_subset _) (union_subset
      ((vars_mul _ _).trans (union_subset hCv (hd D j _ hDv)))
      ((vars_mul _ _).trans (union_subset hDv (hd C j _ hCv))))

/-! ## Invariance -/

/-- `vars (C κ * F) ⊆ vars F`. -/
private theorem pp_vars_C_mul (κ : K) (F : MvPolynomial (Fin 8) K) : (C κ * F).vars ⊆ F.vars := by
  classical
  exact (vars_mul _ _).trans (union_subset (by rw [vars_C]; exact empty_subset _) subset_rfl)

/-- **Scalar invariance**. -/
theorem parityRankLE2_C_mul {P : MvPolynomial (Fin 8) K} (h : ParityRankLE2 P) (κ : K) :
    ParityRankLE2 (C κ * P) := by
  obtain ⟨A, B, C', D, hA, hB, hC, hD, hAv, hBv, hCv, hDv, rfl⟩ := h
  refine ⟨C κ * A, C κ * B, C', D, fun v ↦ (degreeOf_C_mul_le A v κ).trans (hA v),
    fun v ↦ (degreeOf_C_mul_le B v κ).trans (hB v), hC, hD, (pp_vars_C_mul κ A).trans hAv,
    (pp_vars_C_mul κ B).trans hBv, hCv, hDv, by ring⟩

/-- Cube pullbacks are subtractive. -/
private theorem pp_cubePull_sub (P Q : MvPolynomial (Fin 8) K) (μ : Fin 8 → K × K × K × K) :
    cubePull (P - Q) μ = cubePull P μ - cubePull Q μ := by
  simp only [cubePull, coeff_sub, map_sub, sub_mul, sum_sub_distrib]

/-- The pullback of an even-times-odd product is the product of the face pullbacks. -/
private theorem pp_cubePull_mul {A C' : MvPolynomial (Fin 8) K} (hA : PolyMA A) (hC : PolyMA C')
    (hAv : A.vars ⊆ evenSlots) (hCv : C'.vars ⊆ oddSlots) (μ : Fin 8 → K × K × K × K) :
    cubePull (A * C') μ = facePull evenSlots μ A * facePull oddSlots μ C' := by
  rw [cubePull_mul_of_disjoint hA hC hAv hCv disjoint_evenSlots_oddSlots, evenSlots_union_oddSlots,
    compl_univ, prod_empty, mul_one]

/-- **Invariance under every slotwise pullback** `cubePull P μ` (no invertibility needed). This
covers common Möbius maps, scalars written as pullbacks, value twists and the checkerboard
twist. -/
theorem parityRankLE2_cubePull {P : MvPolynomial (Fin 8) K} (h : ParityRankLE2 P)
    (μ : Fin 8 → K × K × K × K) : ParityRankLE2 (cubePull P μ) := by
  obtain ⟨A, B, C', D, hA, hB, hC, hD, hAv, hBv, hCv, hDv, rfl⟩ := h
  refine ⟨facePull evenSlots μ A, facePull evenSlots μ B, facePull oddSlots μ C',
    facePull oddSlots μ D, polyMA_facePull _ _ _, polyMA_facePull _ _ _, polyMA_facePull _ _ _,
    polyMA_facePull _ _ _, vars_facePull_subset _ _ _, vars_facePull_subset _ _ _,
    vars_facePull_subset _ _ _, vars_facePull_subset _ _ _, ?_⟩
  rw [pp_cubePull_sub, pp_cubePull_mul hA hC hAv hCv, pp_cubePull_mul hB hD hBv hDv]

/-- Renaming by a permutation keeps multi-affinity. -/
private theorem pp_polyMA_rename {F : MvPolynomial (Fin 8) K} (hF : PolyMA F)
    (σ : Equiv.Perm (Fin 8)) : PolyMA (rename σ F) := fun v ↦ by
  have := degreeOf_rename_of_injective (p := F) σ.injective (σ.symm v)
  rw [Equiv.apply_symm_apply] at this
  rw [this]; exact hF _

/-- Renaming by a permutation that maps `U` into `U` keeps `vars ⊆ U`. -/
private theorem pp_vars_rename {F : MvPolynomial (Fin 8) K} {U : Finset (Fin 8)}
    (hF : F.vars ⊆ U) (σ : Equiv.Perm (Fin 8)) (hσ : ∀ k ∈ U, σ k ∈ U) :
    (rename σ F).vars ⊆ U := by
  classical
  refine (vars_rename _ F).trans fun v hv ↦ ?_
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hv
  exact hσ k (hF hk)

/-- **Invariance under parity-preserving renamings**. -/
theorem parityRankLE2_rename {P : MvPolynomial (Fin 8) K} (h : ParityRankLE2 P)
    (σ : Equiv.Perm (Fin 8)) (he : ∀ k ∈ evenSlots, σ k ∈ evenSlots)
    (ho : ∀ k ∈ oddSlots, σ k ∈ oddSlots) : ParityRankLE2 (rename σ P) := by
  obtain ⟨A, B, C', D, hA, hB, hC, hD, hAv, hBv, hCv, hDv, rfl⟩ := h
  refine ⟨rename σ A, rename σ B, rename σ C', rename σ D, pp_polyMA_rename hA σ,
    pp_polyMA_rename hB σ, pp_polyMA_rename hC σ, pp_polyMA_rename hD σ,
    pp_vars_rename hAv σ he, pp_vars_rename hBv σ he, pp_vars_rename hCv σ ho,
    pp_vars_rename hDv σ ho, ?_⟩
  simp only [map_sub, map_mul]

theorem gen_two_mem_evenSlots : ∀ k ∈ evenSlots, Symmetry.gen 2 k ∈ evenSlots := by decide

theorem gen_two_mem_oddSlots : ∀ k ∈ oddSlots, Symmetry.gen 2 k ∈ oddSlots := by decide

/-- **Invariance under the reversal `ρ = Symmetry.gen 2`**. -/
theorem parityRankLE2_rename_gen_two {P : MvPolynomial (Fin 8) K} (h : ParityRankLE2 P) :
    ParityRankLE2 (rename (Symmetry.gen 2) P) :=
  parityRankLE2_rename h _ gen_two_mem_evenSlots gen_two_mem_oddSlots

/-- `ρ` is an involution on polynomials. -/
private theorem pp_rename_gen_two_twice (P : MvPolynomial (Fin 8) K) :
    rename (Symmetry.gen 2) (rename (Symmetry.gen 2) P) = P := by
  rw [rename_rename]
  have : (⇑(Symmetry.gen 2) ∘ ⇑(Symmetry.gen 2)) = id := by
    funext k; fin_cases k <;> rfl
  rw [this, rename_id_apply]

/-- **A declared O2 step carries parity rank ≤ 2 forward** (polynomial representatives). -/
theorem parityRankLE2_of_u0DeclStep [Infinite K] {P P' : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hP' : PolyMA P') (h : U0DeclStep (evalP P) (evalP P')) (hr : ParityRankLE2 P) :
    ParityRankLE2 P' := by
  rcases u0DeclStep_polynomial hP hP' h with ⟨μ, -, rfl⟩ | rfl
  · exact parityRankLE2_cubePull hr μ
  · exact parityRankLE2_rename_gen_two hr

/-- **A declared O2 step carries parity rank ≤ 2 backward** (polynomial representatives): the
pullbacks have nonzero slot determinants, so they are inverted by the adjugate pullback up to a
nonzero scalar, and `ρ` is an involution. -/
theorem parityRankLE2_of_u0DeclStep_symm [Infinite K] {P P' : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hP' : PolyMA P') (h : U0DeclStep (evalP P) (evalP P'))
    (hr : ParityRankLE2 P') : ParityRankLE2 P := by
  rcases u0DeclStep_polynomial hP hP' h with ⟨μ, hμ, rfl⟩ | rfl
  · have hinv : cubePull (cubePull P μ) (fun k ↦ gadj (μ k)) = C (∏ k, gdet (μ k)) * P := by
      rw [cubePull_cubePull hP]
      simp only [gmul_gadj]
      exact cubePull_scalar_all hP _
    have hne : (∏ k, gdet (μ k)) ≠ 0 := prod_ne_zero_iff.mpr fun k _ ↦ hμ k
    have h1 := parityRankLE2_C_mul (parityRankLE2_cubePull hr fun k ↦ gadj (μ k))
      (∏ k, gdet (μ k))⁻¹
    rwa [hinv, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hne, C_1, one_mul] at h1
  · have h1 := parityRankLE2_rename_gen_two hr
    rwa [pp_rename_gen_two_twice] at h1

/-- Parity rank ≤ 2 of a multi-affine cube equation, through a polynomial representative. -/
def ParityRankFn (Q : (Fin 8 → K) → K) : Prop :=
  ∃ P : MvPolynomial (Fin 8) K, PolyMA P ∧ evalP P = Q ∧ ParityRankLE2 P

/-- Over an infinite field `ParityRankFn (evalP P) ↔ ParityRankLE2 P`. -/
theorem parityRankFn_evalP_iff [Infinite K] (P : MvPolynomial (Fin 8) K) :
    ParityRankFn (evalP P) ↔ ParityRankLE2 P := by
  constructor
  · rintro ⟨P₀, -, h, hr⟩
    rwa [show P₀ = P from MvPolynomial.funext fun x ↦ congrFun h x] at hr
  · exact fun hr ↦ ⟨P, polyMA_of_parityRankLE2 hr, rfl, hr⟩

/-- **Invariance under the declared O2 relation** `U0DeclEquiv` (nonzero scalars, witnessed
common Möbius maps, the reversal, the admitted checkerboard twist, and the equivalence they
generate), over an infinite field. -/
theorem parityRankFn_iff_of_u0DeclEquiv [Infinite K] {Q Q' : (Fin 8 → K) → K}
    (h : U0DeclEquiv Q Q') : ParityRankFn Q ↔ ParityRankFn Q' := by
  induction h with
  | rel Q Q' hs =>
    obtain ⟨P, hP, rfl⟩ := exists_polyMA_evalP_of_multiAffine hs.1
    obtain ⟨P', hP', rfl⟩ := exists_polyMA_evalP_of_multiAffine hs.2.1
    rw [parityRankFn_evalP_iff, parityRankFn_evalP_iff]
    exact ⟨parityRankLE2_of_u0DeclStep hP hP' hs, parityRankLE2_of_u0DeclStep_symm hP hP' hs⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-! ## Schwarzian BKP -/

/-- `X i − X j` is multi-affine. -/
private theorem pp_polyMA_X_sub_X (i j : Fin 8) : PolyMA (X i - X j : MvPolynomial (Fin 8) K) :=
  fun v ↦ (degreeOf_sub_le v _ _).trans (max_le (by
    rw [degreeOf_X]; split_ifs <;> omega) (by rw [degreeOf_X]; split_ifs <;> omega))

private theorem pp_vars_X_sub_X (i j : Fin 8) :
    (X i - X j : MvPolynomial (Fin 8) K).vars ⊆ {i, j} := by
  classical
  refine Finset.Subset.trans (vars_sub_subset _) (union_subset ?_ ?_) <;> rw [vars_X] <;> simp

/-- A product of two differences on disjoint slot pairs is multi-affine and lives on the four
slots. -/
private theorem pp_diff_prod (i j k l : Fin 8) (h : Disjoint ({i, j} : Finset (Fin 8)) {k, l}) :
    PolyMA ((X i - X j) * (X k - X l) : MvPolynomial (Fin 8) K) ∧
      ((X i - X j) * (X k - X l) : MvPolynomial (Fin 8) K).vars ⊆ {i, j} ∪ {k, l} := by
  classical
  exact ⟨polyMA_mul_of_disjoint (pp_polyMA_X_sub_X i j) (pp_polyMA_X_sub_X k l)
      (pp_vars_X_sub_X i j) (pp_vars_X_sub_X k l) h,
    (vars_mul _ _).trans (union_subset_union (pp_vars_X_sub_X i j) (pp_vars_X_sub_X k l))⟩

/-- **Schwarzian BKP, explicit form**:
`sBKP = (X₁−X₃)(X₂−X₇)(X₅−X₄)(X₆−X₀) − (X₀−X₅)(X₄−X₆)(X₃−X₂)(X₇−X₁)`. -/
theorem sBKPc_zero_eq [Infinite K] :
    sBKPc (0 : K) = ((X 5 - X 4) * (X 6 - X 0)) * ((X 1 - X 3) * (X 2 - X 7)) -
      ((X 0 - X 5) * (X 4 - X 6)) * ((X 3 - X 2) * (X 7 - X 1)) := by
  rw [← sBKPγ_one]
  refine MvPolynomial.funext fun x ↦ ?_
  rw [eval_sBKPγ]
  simp only [map_sub, map_mul, eval_X]
  ring

/-- **Schwarzian BKP has parity rank at most two**, with the explicit pencils
`A = (X₅−X₄)(X₆−X₀)`, `B = (X₀−X₅)(X₄−X₆)`, `C = (X₁−X₃)(X₂−X₇)`, `D = (X₃−X₂)(X₇−X₁)`. -/
theorem parityRankLE2_sBKPc_zero [Infinite K] : ParityRankLE2 (sBKPc (0 : K)) := by
  obtain ⟨hA, hAv⟩ := pp_diff_prod (K := K) 5 4 6 0 (by decide)
  obtain ⟨hB, hBv⟩ := pp_diff_prod (K := K) 0 5 4 6 (by decide)
  obtain ⟨hC, hCv⟩ := pp_diff_prod (K := K) 1 3 2 7 (by decide)
  obtain ⟨hD, hDv⟩ := pp_diff_prod (K := K) 3 2 7 1 (by decide)
  exact ⟨_, _, _, _, hA, hB, hC, hD, hAv.trans (by decide), hBv.trans (by decide),
    hCv.trans (by decide), hDv.trans (by decide), sBKPc_zero_eq⟩

/-- **Every level twist `sBKP^γ` has parity rank at most two** (it is a cube pullback of
Schwarzian BKP). -/
theorem parityRankLE2_sBKPγ [Infinite K] (γ : K × K × K × K) : ParityRankLE2 (sBKPγ γ) :=
  parityRankLE2_cubePull parityRankLE2_sBKPc_zero (ltMu γ)

/-- **The explicit pencils of `sBKP^γ`**, `γ = (a, b, c, d)`: the even pencil
`(X₅−X₄)(X₆(a−cX₀) − (dX₀−b))`, `((dX₀−b) − X₅(a−cX₀))(X₄−X₆)` and the odd pencil
`(X₁−X₃)(X₂(cX₇+d) − (aX₇+b))`, `(X₃−X₂)((aX₇+b) − X₁(cX₇+d))`. -/
theorem sBKPγ_eq_pencils [Infinite K] (a b c d : K) :
    sBKPγ (a, b, c, d) =
      ((X 5 - X 4) * (X 6 * (C a - C c * X 0) - (C d * X 0 - C b))) *
          ((X 1 - X 3) * (X 2 * (C c * X 7 + C d) - (C a * X 7 + C b))) -
        (((C d * X 0 - C b) - X 5 * (C a - C c * X 0)) * (X 4 - X 6)) *
          ((X 3 - X 2) * ((C a * X 7 + C b) - X 1 * (C c * X 7 + C d))) := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [eval_sBKPγ]
  simp only [map_sub, map_mul, map_add, eval_X, eval_C]
  ring

/-- **The Rayleigh discriminant `Δ₀₇` of Schwarzian BKP** is the product of the six differences
inside the odd and the even triples:
`Δ₀₇(sBKP) = (X₁−X₂)(X₁−X₃)(X₂−X₃)(X₄−X₅)(X₄−X₆)(X₅−X₆)`. -/
theorem rayleigh_sBKPc_zero [Infinite K] :
    rayleigh 0 7 (sBKPc (0 : K)) =
      (X 1 - X 2) * (X 1 - X 3) * (X 2 - X 3) * (X 4 - X 5) * (X 4 - X 6) * (X 5 - X 6) := by
  rw [sBKPc_zero_eq, rayleigh, rayleigh_two_pencil _ _ _ _ 0 7 (by simp) (by simp) (by simp)
    (by simp)]
  simp only [map_sub, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_apply]
  norm_num
  ring

end

end IntegrableSystems.CubeType.ParityPencil
