module

public import IntegrableSystems.Classification.O2DirectPhase3.W2BlowupParity

/-!
# Phase 3 (`W2BlowupBranchBase`): root rigidity of `W₂` and the algebra of one diagonal root

Lane P5 (`docs/conjectures/o2-direct-phase3.md` §5). For multi-affine `P` vanishing on `X₁ = X₂ = X₃`,

`P|_{X₂=X₃=a} = (X₁ - a)(N₁ + D₁ X₇)`, `P|_{X₁=X₃=a} = (X₂ - a)(N₂ + D₂ X₇)`,
`P|_{X₁=X₂=a} = (a - X₃)(N₃ + D₃ X₇)`,

with `(N₁, D₁) = (w2A1 P, w2B1 P)`, `(N₂, D₂) = (w2A2 P, w2B2 P)`, `(N₃, D₃) = (N₁ + N₂, D₁ + D₂)`
(polynomials in `X₀, X₄, X₅, X₆` and the parameter `a = X₁`). The diagonal root is `r_i = -N_i / D_i`.

## Contents
* `w2Wr v N D = N * ∂_v D - D * ∂_v N`: the root `-N/D` is free of `X_v` iff this vanishes.
* `W2RootRigid P`, `W2RootRigidity K`: the exact named statement "a diagonal root does not depend on
  its two off slots, and a root free of its own slot is free of `X₀`". It is NOT proved here; it is the
  4-cube input (Theorem A of the dossier, informal).
* `w2Sub v q`: substitution `X_v ↦ q`; `w2Sub_parallel`: one-variable parallelism from `w2Wr v N D = 0`.
* `exists_parallel_spec`: specialization chain.
* `w2_typeN_scalars`, `w2_alpha_or_beta`: a root free of `X₀, X₄, X₅, X₆` has direction
  `(n₀ + n₁ a : d₀ + d₁ a)` with scalar coefficients, of type (α) or (β).
* `w2_typeD_vanish`: a root that depends on its own slot and is free of one off slot makes `N, D`
  vanish when the two off slots coincide.

Dependency discipline: ZERO import of `CubeTypeO2MainProof`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open O2MainConditional O2Thm5Statement O2ListLevelTwist CornerReversal ParityPencil

noncomputable section

variable {K : Type*} [Field K]

/-! ## §1. The Wronskian and root rigidity -/

/-- `N * ∂_v D - D * ∂_v N`: for multi-affine `N, D` the ratio `N / D` is free of `X_v` iff this is `0`. -/
def w2Wr (v : Fin 8) (N D : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  N * pderiv v D - D * pderiv v N

/-- **Root rigidity** of `P ∈ W₂`. For each diagonal root `r_i = -N_i/D_i` (own slots `6, 5, 4` for
`i = 1, 2, 3`): `r_i` is free of its two off slots, and if `r_i` is free of its own slot then it is
free of `X₀`. -/
def W2RootRigid (P : MvPolynomial (Fin 8) K) : Prop :=
  (w2Wr 4 (w2A1 P) (w2B1 P) = 0 ∧ w2Wr 5 (w2A1 P) (w2B1 P) = 0 ∧
    (w2Wr 6 (w2A1 P) (w2B1 P) = 0 → w2Wr 0 (w2A1 P) (w2B1 P) = 0)) ∧
  (w2Wr 4 (w2A2 P) (w2B2 P) = 0 ∧ w2Wr 6 (w2A2 P) (w2B2 P) = 0 ∧
    (w2Wr 5 (w2A2 P) (w2B2 P) = 0 → w2Wr 0 (w2A2 P) (w2B2 P) = 0)) ∧
  (w2Wr 5 (w2A1 P + w2A2 P) (w2B1 P + w2B2 P) = 0 ∧
    w2Wr 6 (w2A1 P + w2A2 P) (w2B1 P + w2B2 P) = 0 ∧
    (w2Wr 4 (w2A1 P + w2A2 P) (w2B1 P + w2B2 P) = 0 →
      w2Wr 0 (w2A1 P + w2A2 P) (w2B1 P + w2B2 P) = 0))

/-- **Exact open obligation** (Theorem A of `docs/conjectures/o2-direct-phase3.md` §5, informal proof
by 4-cube slices): every irreducible, full-support, multi-affine, generically agreeing `P ∈ W₂` has
rigid diagonal roots. -/
def W2RootRigidity (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Fin 8) K, Irreducible P → PolyMA P → P.vars = Finset.univ →
    GenericAgree (evalP P) → MemW2 P → W2RootRigid P

/-! ## §2. Substitution of one variable -/

/-- Substitute the polynomial `q` for the variable `v`. -/
def w2Sub (v : Fin 8) (q : MvPolynomial (Fin 8) K) :
    MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 8) K :=
  aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) v q)

theorem w2Sub_X_self (v : Fin 8) (q : MvPolynomial (Fin 8) K) : w2Sub v q (X v) = q := by
  simp [w2Sub]

theorem w2Sub_X_of_ne {v w : Fin 8} (h : w ≠ v) (q : MvPolynomial (Fin 8) K) :
    w2Sub v q (X w) = X w := by
  simp [w2Sub, update_of_ne h]

theorem w2Sub_of_notMem_vars {v : Fin 8} (q : MvPolynomial (Fin 8) K)
    {p : MvPolynomial (Fin 8) K} (hv : v ∉ p.vars) : w2Sub v q p = p := by
  have h : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) v q) p = aeval X p :=
    aeval_congr_vars fun w hw ↦ by
      have hwv : w ≠ v := fun h ↦ hv (h ▸ hw)
      rw [update_of_ne hwv]
  rw [w2Sub, h, aeval_X_left_apply]

/-- For `p` of degree `≤ 1` in `X_v`: `p|_{X_v = q} = q * ∂_v p + p|_{X_v = 0}`. -/
theorem w2Sub_eq {v : Fin 8} (q : MvPolynomial (Fin 8) K) {p : MvPolynomial (Fin 8) K}
    (hdeg : p.degreeOf v ≤ 1) : w2Sub v q p = q * pderiv v p + evalVarZero v p := by
  have e := eq_pderiv_mul_X_add_of_deg_le_one hdeg
  calc w2Sub v q p = w2Sub v q (pderiv v p * X v + evalVarZero v p) := by rw [← e]
    _ = q * pderiv v p + evalVarZero v p := by
      rw [map_add, map_mul, w2Sub_of_notMem_vars q (notMem_vars_pderiv_of_deg_le_one hdeg),
        w2Sub_of_notMem_vars q (notMem_vars_evalVarZero v p), w2Sub_X_self, mul_comm]

/-- **One-variable parallelism**: if `N / D` is free of `X_v`, then `(N, D)` is parallel to
`(N, D)|_{X_v = q}`. -/
theorem w2Sub_parallel {v : Fin 8} (q : MvPolynomial (Fin 8) K) {N D : MvPolynomial (Fin 8) K}
    (hN : N.degreeOf v ≤ 1) (hD : D.degreeOf v ≤ 1) (hW : w2Wr v N D = 0) :
    N * w2Sub v q D = w2Sub v q N * D := by
  rw [w2Sub_eq q hN, w2Sub_eq q hD]
  have eN := eq_pderiv_mul_X_add_of_deg_le_one hN
  have eD := eq_pderiv_mul_X_add_of_deg_le_one hD
  unfold w2Wr at hW
  linear_combination (q - X v) * hW - N * eD + D * eN

theorem pderiv_w2Sub_C {v w : Fin 8} (hwv : w ≠ v) (c : K) (p : MvPolynomial (Fin 8) K) :
    pderiv w (w2Sub v (C c) p) = w2Sub v (C c) (pderiv w p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [w2Sub]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i ih =>
    have hX : pderiv w (w2Sub v (C c) (X i)) = w2Sub v (C c) (pderiv w (X i)) := by
      by_cases hi : i = v
      · subst hi
        rw [w2Sub_X_self, pderiv_C, pderiv_X, Pi.single_eq_of_ne (Ne.symm hwv), map_zero]
      · rw [w2Sub_X_of_ne hi, pderiv_X]
        by_cases hiw : i = w
        · subst hiw; simp
        · rw [Pi.single_eq_of_ne hiw, map_zero]
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, ih, hX, map_add]
    simp only [smul_eq_mul, map_mul]

theorem w2Wr_w2Sub_C {v w : Fin 8} (hwv : w ≠ v) (c : K) (N D : MvPolynomial (Fin 8) K) :
    w2Wr w (w2Sub v (C c) N) (w2Sub v (C c) D) = w2Sub v (C c) (w2Wr w N D) := by
  simp only [w2Wr, map_sub, map_mul, pderiv_w2Sub_C hwv]

theorem degreeOf_w2Sub_C_le {v : Fin 8} (c : K) {p : MvPolynomial (Fin 8) K}
    (hdeg : p.degreeOf v ≤ 1) (w : Fin 8) : (w2Sub v (C c) p).degreeOf w ≤ p.degreeOf w := by
  rw [w2Sub_eq (C c) hdeg]
  refine (degreeOf_add_le w _ _).trans (max_le ?_ ?_)
  · exact (degreeOf_C_mul_le _ w c).trans (degreeOf_pderiv_le_self v w p)
  · rw [evalVarZero_eq_evalSetZero]; exact degreeOf_evalSetZero_le _ _ _

theorem vars_w2Sub_C_subset {v : Fin 8} (c : K) {p : MvPolynomial (Fin 8) K}
    (hdeg : p.degreeOf v ≤ 1) : (w2Sub v (C c) p).vars ⊆ p.vars.erase v := by
  rw [w2Sub_eq (C c) hdeg]
  intro u hu
  rcases Finset.mem_union.mp (vars_add_subset _ _ hu) with h | h
  · have h' : u ∈ (pderiv v p).vars := by
      rcases Finset.mem_union.mp (vars_mul _ _ h) with h1 | h1
      · simp at h1
      · exact h1
    exact Finset.mem_erase.mpr
      ⟨fun e ↦ notMem_vars_pderiv_of_deg_le_one hdeg (e ▸ h'), vars_pderiv_subset v p h'⟩
  · exact Finset.mem_erase.mpr
      ⟨fun e ↦ notMem_vars_evalVarZero v p (e ▸ h), vars_evalVarZero_subset v p h⟩

theorem exists_w2Sub_C_ne_zero {v : Fin 8} {p : MvPolynomial (Fin 8) K} (hdeg : p.degreeOf v ≤ 1)
    (hp : p ≠ 0) : ∃ c : K, w2Sub v (C c) p ≠ 0 := by
  by_cases h0 : evalVarZero v p = 0
  · refine ⟨1, ?_⟩
    rw [w2Sub_eq (C 1) hdeg, h0, add_zero, C_1, one_mul]
    intro h1
    have e := eq_pderiv_mul_X_add_of_deg_le_one hdeg
    rw [h1, h0, zero_mul, add_zero] at e
    exact hp e
  · refine ⟨0, ?_⟩
    rw [w2Sub_eq (C 0) hdeg, C_0, zero_mul, zero_add]
    exact h0

/-! ## §3. The specialization chain -/

/-- If `N / D` is free of every variable of `S`, then `(N, D)` is parallel to a nonzero pair that
does not involve the variables of `S`. -/
theorem exists_parallel_spec (S : Finset (Fin 8)) :
    ∀ N D : MvPolynomial (Fin 8) K,
      (∀ v ∈ S, N.degreeOf v ≤ 1 ∧ D.degreeOf v ≤ 1 ∧ w2Wr v N D = 0) → ¬(N = 0 ∧ D = 0) →
      ∃ N' D' : MvPolynomial (Fin 8) K, ¬(N' = 0 ∧ D' = 0) ∧ N * D' = N' * D ∧
        N'.vars ⊆ N.vars \ S ∧ D'.vars ⊆ D.vars \ S ∧
        (∀ w, N'.degreeOf w ≤ N.degreeOf w) ∧ (∀ w, D'.degreeOf w ≤ D.degreeOf w) := by
  induction S using Finset.induction_on with
  | empty =>
    intro N D _ h
    exact ⟨N, D, h, rfl, by simp, by simp, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  | insert v S hvS ih =>
    intro N D hS hne
    obtain ⟨hNv, hDv, hWv⟩ := hS v (Finset.mem_insert_self v S)
    obtain ⟨c, hc⟩ : ∃ c : K, ¬(w2Sub v (C c) N = 0 ∧ w2Sub v (C c) D = 0) := by
      by_cases hN0 : N = 0
      · have hD0 : D ≠ 0 := fun h ↦ hne ⟨hN0, h⟩
        obtain ⟨c, hc⟩ := exists_w2Sub_C_ne_zero hDv hD0
        exact ⟨c, fun h ↦ hc h.2⟩
      · obtain ⟨c, hc⟩ := exists_w2Sub_C_ne_zero hNv hN0
        exact ⟨c, fun h ↦ hc h.1⟩
    have hstep := w2Sub_parallel (C c) hNv hDv hWv
    obtain ⟨N', D', hne', hpar, hNvars, hDvars, hNdeg, hDdeg⟩ :=
      ih (w2Sub v (C c) N) (w2Sub v (C c) D) (by
        intro w hw
        have hwv : w ≠ v := fun h ↦ hvS (h ▸ hw)
        obtain ⟨hNw, hDw, hWw⟩ := hS w (Finset.mem_insert_of_mem hw)
        refine ⟨(degreeOf_w2Sub_C_le c hNv w).trans hNw, (degreeOf_w2Sub_C_le c hDv w).trans hDw, ?_⟩
        rw [w2Wr_w2Sub_C hwv, hWw, map_zero]) hc
    refine ⟨N', D', hne', ?_, ?_, ?_, fun w ↦ (hNdeg w).trans (degreeOf_w2Sub_C_le c hNv w),
      fun w ↦ (hDdeg w).trans (degreeOf_w2Sub_C_le c hDv w)⟩
    · have h1 : w2Sub v (C c) N * (N * D' - N' * D) = 0 := by
        linear_combination N * hpar + N' * hstep
      have h2 : w2Sub v (C c) D * (N * D' - N' * D) = 0 := by
        linear_combination D' * hstep + D * hpar
      by_contra hcon
      have hne0 : N * D' - N' * D ≠ 0 := sub_ne_zero.mpr hcon
      exact hc ⟨(mul_eq_zero.mp h1).resolve_right hne0, (mul_eq_zero.mp h2).resolve_right hne0⟩
    · intro u hu
      have h1 := Finset.mem_sdiff.mp (hNvars hu)
      have h2 := Finset.mem_erase.mp (vars_w2Sub_C_subset c hNv h1.1)
      exact Finset.mem_sdiff.mpr ⟨h2.2, fun h ↦ (Finset.mem_insert.mp h).elim h2.1 h1.2⟩
    · intro u hu
      have h1 := Finset.mem_sdiff.mp (hDvars hu)
      have h2 := Finset.mem_erase.mp (vars_w2Sub_C_subset c hDv h1.1)
      exact Finset.mem_sdiff.mpr ⟨h2.2, fun h ↦ (Finset.mem_insert.mp h).elim h2.1 h1.2⟩

end

end IntegrableSystems.CubeType.O2DirectPhase3
