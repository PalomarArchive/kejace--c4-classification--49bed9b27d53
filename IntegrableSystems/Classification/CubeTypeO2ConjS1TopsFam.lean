module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Tops
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Sigma

/-!
# S1.8: the cross-ratio family, algebra for the exact tops (lane L25, O2F-86n, 86s)

The family of Proposition 86.11 (`docs/conjectures/o2-jet-tower.md` §86.6, §87.3):
`R = Q⁴·𝔞 + Q⁵·𝔟`, `𝔞 = (X₄ − X₆)·N(X₀, X₅)`, `𝔟 = (X₅ − X₆)·N(X₀, X₄)`, `Q⁴, Q⁵` in `X₁, X₂, X₃, X₇`.

* `CrossFam`: the family hypothesis (the conclusion of `Prop86_11`, hypothesis of `Prop87_3`).
* `aeval_pderiv_seven_fam`: `∂₇R = ∂₇Q⁴·𝔞 + ∂₇Q⁵·𝔟` evaluated in any algebra.
* `fam_indep`: `𝔞`, `𝔟` are independent over `K[X₁, X₂, X₃, X₇]`.
* `diag_rel`: with the W-form, `γ(X₁)·ρQ^s = ρ(∂₇Q^s)·N(X₁, X₇)` where `ρ` collapses `X₁, X₂, X₃` to
  `X₁` (so `ρ∂₇Q^s ≠ 0` iff `ρQ^s ≠ 0`).
* `lgrad_fam_four`, `lgrad_fam_five`: the level gradients of the family.
* `w_ne_zero_of_ga`: the W-form remainder `w` of a GA rule is not zero.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower
open Function (update update_self update_of_ne)

noncomputable section

variable {K : Type*} [Field K]

/-! ## Generalities -/

theorem aeval_congr_vars8 {A : Type*} [CommRing A] [Algebra K A] {f g : Fin 8 → A}
    {p : MvPolynomial (Fin 8) K} (h : ∀ i ∈ p.vars, f i = g i) : aeval f p = aeval g p := by
  simp only [aeval_def]
  exact eval₂Hom_congr' rfl (fun i hi _ ↦ h i hi) rfl

theorem aeval_X_of_vars {p : MvPolynomial (Fin 8) K} {f : Fin 8 → MvPolynomial (Fin 8) K}
    (h : ∀ i ∈ p.vars, f i = X i) : aeval f p = p := by
  rw [aeval_congr_vars8 h, aeval_X_left_apply]

/-- `γ(X₀)·X_s + δ(X₀) ≠ 0` when `(m₀, m₁) ≠ 0`. -/
theorem nX0_ne_zero {m : Fin 4 → K} (hm : m 0 ≠ 0 ∨ m 1 ≠ 0) (s : Fin 8) (hs : s ≠ 0) :
    nX0 m s ≠ 0 := by
  intro h
  have h1 := congrArg (pderiv s) h
  simp only [nX0, map_add, Derivation.leibniz, pderiv_X, pderiv_C, Pi.single_apply, if_pos rfl,
    smul_eq_mul, mul_one, map_mul, mul_zero, add_zero, zero_add, map_zero,
    if_neg (Ne.symm hs)] at h1
  rcases hm with h0 | h0
  · have := congrArg (eval (fun _ ↦ (0 : K))) h1
    simp at this
    exact h0 this
  · have := congrArg (eval (fun _ ↦ (1 : K))) h1
    have h2 := congrArg (eval (fun _ ↦ (0 : K))) h1
    simp at this h2
    rw [h2, zero_add] at this
    exact h0 this

/-! ## The family -/

/-- `𝔞 = (X₄ − X₆)·N(X₀, X₅)`. -/
def famA (m : Fin 4 → K) : MvPolynomial (Fin 8) K := (X 4 - X 6) * nX0 m 5

/-- `𝔟 = (X₅ − X₆)·N(X₀, X₄)`. -/
def famB (m : Fin 4 → K) : MvPolynomial (Fin 8) K := (X 5 - X 6) * nX0 m 4

/-- The cross-ratio family (conclusion of `Prop86_11`). -/
structure CrossFam (R : MvPolynomial (Fin 8) K) (m : Fin 4 → K) (Q4 Q5 : MvPolynomial (Fin 8) K) :
    Prop where
  v4 : Q4.vars ⊆ {1, 2, 3, 7}
  v5 : Q5.vars ⊆ {1, 2, 3, 7}
  eq : R = Q4 * (X 4 - X 6) * nX0 m 5 + Q5 * (X 5 - X 6) * nX0 m 4

theorem CrossFam.eq' {R Q4 Q5 : MvPolynomial (Fin 8) K} {m : Fin 4 → K} (h : CrossFam R m Q4 Q5) :
    R = Q4 * famA m + Q5 * famB m := by
  rw [h.eq, famA, famB]; ring

theorem pderiv_seven_famA (m : Fin 4 → K) : pderiv 7 (famA m) = 0 := by
  simp [famA, nX0, pderiv_X, Pi.single_apply]

theorem pderiv_seven_famB (m : Fin 4 → K) : pderiv 7 (famB m) = 0 := by
  simp [famB, nX0, pderiv_X, Pi.single_apply]

theorem pderiv_seven_fam {R Q4 Q5 : MvPolynomial (Fin 8) K} {m : Fin 4 → K}
    (h : CrossFam R m Q4 Q5) : pderiv 7 R = pderiv 7 Q4 * famA m + pderiv 7 Q5 * famB m := by
  rw [h.eq', map_add, Derivation.leibniz, Derivation.leibniz, pderiv_seven_famA,
    pderiv_seven_famB]
  simp only [smul_eq_mul, mul_zero, zero_add]
  ring

/-- **The slope of the family in any algebra.** -/
theorem aeval_pderiv_seven_fam {A : Type*} [CommRing A] [Algebra K A] {R Q4 Q5 : MvPolynomial (Fin 8) K}
    {m : Fin 4 → K} (h : CrossFam R m Q4 Q5) (F : Fin 8 → A) :
    aeval F (pderiv 7 R) =
      aeval F (pderiv 7 Q4) * ((F 4 - F 6) * ((algebraMap K A (m 0) + algebraMap K A (m 1) * F 0) * F 5 +
        (algebraMap K A (m 2) + algebraMap K A (m 3) * F 0))) +
      aeval F (pderiv 7 Q5) * ((F 5 - F 6) * ((algebraMap K A (m 0) + algebraMap K A (m 1) * F 0) * F 4 +
        (algebraMap K A (m 2) + algebraMap K A (m 3) * F 0))) := by
  rw [pderiv_seven_fam h]
  simp [famA, famB, nX0]

/-! ## Independence of `𝔞` and `𝔟` -/

/-- `X₄ ↦ X₆`. -/
def u46 : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 8) K := aeval (update X 4 (X 6))

/-- `X₅ ↦ X₆`. -/
def u56 : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 8) K := aeval (update X 5 (X 6))

theorem u46_famA (m : Fin 4 → K) : u46 (famA m) = 0 := by
  simp [u46, famA, update]

theorem u56_famB (m : Fin 4 → K) : u56 (famB m) = 0 := by
  simp [u56, famB, update]

theorem u46_famB (m : Fin 4 → K) : u46 (famB m) = (X 5 - X 6) * nX0 m 6 := by
  simp [u46, famB, nX0, update]

theorem u56_famA (m : Fin 4 → K) : u56 (famA m) = (X 4 - X 6) * nX0 m 6 := by
  simp [u56, famA, nX0, update]

theorem X_sub_X_ne_zero {i j : Fin 8} (h : i ≠ j) : (X i - X j : MvPolynomial (Fin 8) K) ≠ 0 :=
  sub_ne_zero.mpr fun e ↦ h (X_injective e)

/-- **`𝔞`, `𝔟` are independent** over polynomials fixed by `X₄ ↦ X₆` and by `X₅ ↦ X₆`. -/
theorem fam_indep {m : Fin 4 → K} (hm : m 0 ≠ 0 ∨ m 1 ≠ 0) {α β : MvPolynomial (Fin 8) K}
    (hα4 : u46 α = α) (hα5 : u56 α = α) (hβ4 : u46 β = β) (hβ5 : u56 β = β)
    (h : α * famA m + β * famB m = 0) : α = 0 ∧ β = 0 := by
  have h4 := congrArg u46 h
  have h5 := congrArg u56 h
  rw [map_add, map_mul, map_mul, u46_famA, u46_famB, hβ4, map_zero, mul_zero, zero_add] at h4
  rw [map_add, map_mul, map_mul, u56_famB, u56_famA, hα5, map_zero, mul_zero, add_zero] at h5
  have hN := nX0_ne_zero hm 6 (by decide)
  refine ⟨?_, ?_⟩
  · rcases mul_eq_zero.mp h5 with h | h
    · exact h
    · exact absurd h (mul_ne_zero (X_sub_X_ne_zero (by decide)) hN)
  · rcases mul_eq_zero.mp h4 with h | h
    · exact h
    · exact absurd h (mul_ne_zero (X_sub_X_ne_zero (by decide)) hN)

theorem u46_of_vars {p : MvPolynomial (Fin 8) K} (h : (4 : Fin 8) ∉ p.vars) : u46 p = p := by
  refine aeval_X_of_vars fun i hi ↦ ?_
  exact update_of_ne (by rintro rfl; exact h hi) _ _

theorem u56_of_vars {p : MvPolynomial (Fin 8) K} (h : (5 : Fin 8) ∉ p.vars) : u56 p = p := by
  refine aeval_X_of_vars fun i hi ↦ ?_
  exact update_of_ne (by rintro rfl; exact h hi) _ _

/-! ## The level-one collapse `ρ : X₂, X₃ ↦ X₁` -/

/-- `ρ`: `X₂, X₃ ↦ X₁`. -/
def col1 : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 8) K :=
  aeval fun i ↦ if i = 2 ∨ i = 3 then X 1 else X i

/-- Variables among `X₁, X₂, X₃, X₇`. -/
def V1237 (p : MvPolynomial (Fin 8) K) : Prop := ∀ i ∈ p.vars, i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 7

theorem V1237.pderiv {p : MvPolynomial (Fin 8) K} (h : V1237 p) (k : Fin 8) :
    V1237 (MvPolynomial.pderiv k p) := by
  intro i hi
  by_contra hc
  exact notMem_vars_pderiv k (fun h' ↦ hc (h i h')) hi

theorem V1237.of_subset {p : MvPolynomial (Fin 8) K} (h : p.vars ⊆ {1, 2, 3, 7}) : V1237 p := by
  intro i hi
  simpa using h hi

theorem u46_col1 {p : MvPolynomial (Fin 8) K} (h : V1237 p) : u46 (col1 p) = col1 p := by
  rw [col1, ← AlgHom.comp_apply, comp_aeval]
  refine aeval_congr_vars8 fun i hi ↦ ?_
  rcases h i hi with rfl | rfl | rfl | rfl <;> simp [u46, update]

theorem u56_col1 {p : MvPolynomial (Fin 8) K} (h : V1237 p) : u56 (col1 p) = col1 p := by
  rw [col1, ← AlgHom.comp_apply, comp_aeval]
  refine aeval_congr_vars8 fun i hi ↦ ?_
  rcases h i hi with rfl | rfl | rfl | rfl <;> simp [u56, update]

theorem col1_famA (m : Fin 4 → K) : col1 (famA m) = famA m := by
  simp [col1, famA, nX0]

theorem col1_famB (m : Fin 4 → K) : col1 (famB m) = famB m := by
  simp [col1, famB, nX0]

theorem mem123 {v : Fin 8} (hv : v ∈ ({1, 2, 3} : Finset (Fin 8))) : v = 1 ∨ v = 2 ∨ v = 3 := by
  simpa using hv

theorem col1_X_of_mem {v : Fin 8} (hv : v = 1 ∨ v = 2 ∨ v = 3) :
    col1 (X v : MvPolynomial (Fin 8) K) = X 1 := by
  rcases hv with rfl | rfl | rfl <;> simp [col1]

/-- **The diagonal relation**: under the W-form, `γ(X₁)·ρQ^s = ρ(∂₇Q^s)·N(X₁, X₇)`. -/
theorem diag_rel {R Q4 Q5 w : MvPolynomial (Fin 8) K} {m : Fin 4 → K} (hm : m 0 ≠ 0 ∨ m 1 ≠ 0)
    (hF : CrossFam R m Q4 Q5) {v : Fin 8} (hv : v ∈ ({1, 2, 3} : Finset (Fin 8)))
    (hW : (C (m 0) + C (m 1) * X v) * R =
      pderiv 7 R * nV m v + (X (oth v).1 - X v) * (X (oth v).2 - X v) * w) :
    (C (m 0) + C (m 1) * X 1) * col1 Q4 = col1 (pderiv 7 Q4) * nV m 1 ∧
      (C (m 0) + C (m 1) * X 1) * col1 Q5 = col1 (pderiv 7 Q5) * nV m 1 := by
  have h4 := V1237.of_subset hF.v4
  have h5 := V1237.of_subset hF.v5
  have hv' := mem123 hv
  have hp : (oth v).1 = 1 ∨ (oth v).1 = 2 ∨ (oth v).1 = 3 := by
    rcases hv' with rfl | rfl | rfl <;> simp [oth]
  have hq : (oth v).2 = 1 ∨ (oth v).2 = 2 ∨ (oth v).2 = 3 := by
    rcases hv' with rfl | rfl | rfl <;> simp [oth]
  have e := congrArg col1 hW
  rw [pderiv_seven_fam hF, hF.eq'] at e
  simp only [map_mul, map_add, map_sub, AlgHom.commutes, col1_X_of_mem hv', col1_X_of_mem hp,
    col1_X_of_mem hq, sub_self, mul_zero, zero_mul, add_zero, col1_famA, col1_famB] at e
  have hn : col1 (nV m v) = nV m 1 := by
    simp [nV, col1_X_of_mem hv', algebraMap_eq]
    simp [col1]
  rw [hn] at e
  have key : ((C (m 0) + C (m 1) * X 1) * col1 Q4 - col1 (pderiv 7 Q4) * nV m 1) * famA m +
      ((C (m 0) + C (m 1) * X 1) * col1 Q5 - col1 (pderiv 7 Q5) * nV m 1) * famB m = 0 := by
    have hc : ∀ a : K, col1 (C a : MvPolynomial (Fin 8) K) = C a := fun a ↦ by simp [col1]
    rw [hc, hc] at e
    linear_combination e
  have fix4 : ∀ p : MvPolynomial (Fin 8) K, V1237 p →
      u46 ((C (m 0) + C (m 1) * X 1) * col1 p - col1 (pderiv 7 p) * nV m 1) =
        (C (m 0) + C (m 1) * X 1) * col1 p - col1 (pderiv 7 p) * nV m 1 := fun p hp ↦ by
    simp only [map_sub, map_mul, u46_col1 hp, u46_col1 (hp.pderiv 7)]
    simp [u46, nV, update]
  have fix5 : ∀ p : MvPolynomial (Fin 8) K, V1237 p →
      u56 ((C (m 0) + C (m 1) * X 1) * col1 p - col1 (pderiv 7 p) * nV m 1) =
        (C (m 0) + C (m 1) * X 1) * col1 p - col1 (pderiv 7 p) * nV m 1 := fun p hp ↦ by
    simp only [map_sub, map_mul, u56_col1 hp, u56_col1 (hp.pderiv 7)]
    simp [u56, nV, update]
  obtain ⟨a, b⟩ := fam_indep hm (fix4 _ h4) (fix5 _ h4) (fix4 _ h5) (fix5 _ h5) key
  exact ⟨sub_eq_zero.mp a, sub_eq_zero.mp b⟩

/-! ## Level gradients of the family -/

theorem rename_levelMap_famA (m : Fin 4 → K) : rename levelMap (famA m) = 0 := by
  simp [famA, levelMap]

theorem rename_levelMap_famB (m : Fin 4 → K) : rename levelMap (famB m) = 0 := by
  simp [famB, levelMap]

/-- `N(a₀, a₂)` in the level variables. -/
def nLev (m : Fin 4 → K) : MvPolynomial (Fin 4) K :=
  (C (m 0) + C (m 1) * X 0) * X 2 + (C (m 2) + C (m 3) * X 0)

theorem nLev_ne_zero {m : Fin 4 → K} (hm : m 0 ≠ 0 ∨ m 1 ≠ 0) : nLev m ≠ 0 := by
  intro h
  have h1 := congrArg (pderiv 2) h
  simp only [nLev, map_add, Derivation.leibniz, pderiv_X, pderiv_C, Pi.single_apply,
    smul_eq_mul, mul_zero, add_zero, map_zero] at h1
  simp at h1
  rcases hm with h0 | h0
  · have := congrArg (eval (fun _ ↦ (0 : K))) h1
    simp at this
    exact h0 this
  · have := congrArg (eval (fun _ ↦ (1 : K))) h1
    have h2 := congrArg (eval (fun _ ↦ (0 : K))) h1
    simp at this h2
    rw [h2, zero_add] at this
    exact h0 this

theorem lgrad_fam_four {R Q4 Q5 : MvPolynomial (Fin 8) K} {m : Fin 4 → K} (h : CrossFam R m Q4 Q5) :
    lgrad R 4 = rename levelMap Q4 * nLev m := by
  rw [lgrad, h.eq']
  simp [Derivation.leibniz, famA, famB, nX0, nLev, levelMap, pderiv_X, Pi.single_apply]

theorem lgrad_fam_five {R Q4 Q5 : MvPolynomial (Fin 8) K} {m : Fin 4 → K} (h : CrossFam R m Q4 Q5) :
    lgrad R 5 = rename levelMap Q5 * nLev m := by
  rw [lgrad, h.eq']
  simp [Derivation.leibniz, famA, famB, nX0, nLev, levelMap, pderiv_X, Pi.single_apply]

theorem lgrad_fam_six {R Q4 Q5 : MvPolynomial (Fin 8) K} {m : Fin 4 → K} (h : CrossFam R m Q4 Q5) :
    lgrad R 6 = -(rename levelMap (Q4 + Q5) * nLev m) := by
  rw [lgrad, h.eq']
  simp [Derivation.leibniz, famA, famB, nX0, nLev, levelMap, pderiv_X, Pi.single_apply]
  ring

theorem rename_levelMap_col1 (p : MvPolynomial (Fin 8) K) :
    rename levelMap (col1 p) = rename levelMap p := by
  have e : (rename levelMap).comp (col1 (K := K)) = rename levelMap := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [col1, levelMap]
  exact AlgHom.congr_fun e p

theorem lam_eq_zero_iff {R : MvPolynomial (Fin 8) K} (E : ExitData R) (hD : E.eD ≠ 0) (s : Fin 8) :
    E.lam s = 0 ↔ lgrad R s = 0 := by
  rw [E.grad s]
  have hf := E.factor_ne_zero hD
  constructor
  · intro h; rw [h, map_zero, mul_zero]
  · intro h
    exact rename_injective _ (Fin.castSucc_injective 3) ((mul_eq_zero.mp h).resolve_left hf |>.trans (map_zero _).symm)

/-! ## Consequences for the diagonal values -/

theorem gam1_ne_zero {m : Fin 4 → K} (hm : m 0 ≠ 0 ∨ m 1 ≠ 0) (i : Fin 8) :
    (C (m 0) + C (m 1) * X i : MvPolynomial (Fin 8) K) ≠ 0 := by
  intro h
  rcases hm with h0 | h0
  · have := congrArg (eval (fun _ ↦ (0 : K))) h
    simp at this; exact h0 this
  · have h1 := congrArg (eval (fun _ ↦ (1 : K))) h
    have h2 := congrArg (eval (fun _ ↦ (0 : K))) h
    simp at h1 h2; rw [h2, zero_add] at h1; exact h0 h1

theorem col1_ne_zero_of {m : Fin 4 → K} (hm : m 0 ≠ 0 ∨ m 1 ≠ 0) {Q QA : MvPolynomial (Fin 8) K}
    (hrel : (C (m 0) + C (m 1) * X 1) * col1 Q = col1 QA * nV m 1)
    (hQ : rename levelMap Q ≠ 0) : col1 QA ≠ 0 := by
  intro h0
  rw [h0, zero_mul] at hrel
  apply hQ
  rw [← rename_levelMap_col1, (mul_eq_zero.mp hrel).resolve_left (gam1_ne_zero hm 1), map_zero]

/-- The three diagonal non-degeneracies from the level gradients. -/
theorem col1_d7_ne_zero {R Q4 Q5 w : MvPolynomial (Fin 8) K} {m : Fin 4 → K}
    (hm : m 0 ≠ 0 ∨ m 1 ≠ 0) (hF : CrossFam R m Q4 Q5) {v : Fin 8}
    (hv : v ∈ ({1, 2, 3} : Finset (Fin 8)))
    (hW : (C (m 0) + C (m 1) * X v) * R =
      pderiv 7 R * nV m v + (X (oth v).1 - X v) * (X (oth v).2 - X v) * w) :
    (rename levelMap Q4 ≠ 0 → col1 (pderiv 7 Q4) ≠ 0) ∧
    (rename levelMap Q5 ≠ 0 → col1 (pderiv 7 Q5) ≠ 0) ∧
    (rename levelMap (Q4 + Q5) ≠ 0 → col1 (pderiv 7 Q4 + pderiv 7 Q5) ≠ 0) := by
  obtain ⟨h4, h5⟩ := diag_rel hm hF hv hW
  refine ⟨col1_ne_zero_of hm h4, col1_ne_zero_of hm h5, col1_ne_zero_of hm ?_⟩
  rw [map_add, map_add, mul_add, h4, h5]; ring

/-! ## The remainder `w` of a GA rule is not zero -/

theorem gam11_ne_zero {m : Fin 4 → K} (hm : m 0 ≠ 0 ∨ m 1 ≠ 0) (i : Fin 11) :
    (C (m 0) + C (m 1) * X i : MvPolynomial (Fin 11) K) ≠ 0 := by
  intro h
  rcases hm with h0 | h0
  · have := congrArg (eval (fun _ ↦ (0 : K))) h
    simp at this; exact h0 this
  · have h1 := congrArg (eval (fun _ ↦ (1 : K))) h
    have h2 := congrArg (eval (fun _ ↦ (0 : K))) h
    simp at h1 h2; rw [h2, zero_add] at h1; exact h0 h1

theorem X11_sub_ne_zero {i j : Fin 11} (h : i ≠ j) : (X i - X j : MvPolynomial (Fin 11) K) ≠ 0 :=
  sub_ne_zero.mpr fun e ↦ h (X_injective e)

/-- Generic points of a GA rule, with two prescribed coordinates distinct and `γ` nonzero there. -/
theorem exists_regular_point [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hga : GenericAgree (evalP R)) {m : Fin 4 → K} (hm : m 0 ≠ 0 ∨ m 1 ≠ 0) {a b : Fin 11}
    (hab : a ≠ b) : ∃ z : Fin 11 → K, (initialOfCoords z).EightSlopeRegular (evalP R) ∧
      z a ≠ z b ∧ m 0 + m 1 * z a ≠ 0 ∧ m 0 + m 1 * z b ≠ 0 := by
  obtain ⟨g, hg, hgz⟩ := hga
  have hP : g * (X a - X b) * (C (m 0) + C (m 1) * X a) * (C (m 0) + C (m 1) * X b) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hg (X11_sub_ne_zero hab)) (gam11_ne_zero hm a))
      (gam11_ne_zero hm b)
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr hP
  simp only [map_mul, map_sub, map_add, eval_X, eval_C, ne_eq, mul_eq_zero, not_or] at hz
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hz
  exact ⟨z, (hgz z h1).1, fun e ↦ h2 (sub_eq_zero.mpr e), h3, h4⟩

theorem w_ne_zero_of_ga [Infinite K] {R w : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hga : GenericAgree (evalP R)) {m : Fin 4 → K} (hmd : mobDet m ≠ 0) (hm : m 0 ≠ 0 ∨ m 1 ≠ 0)
    {v : Fin 8} (hv : v ∈ ({1, 2, 3} : Finset (Fin 8)))
    (hW : (C (m 0) + C (m 1) * X v) * R =
      pderiv 7 R * nV m v + (X (oth v).1 - X v) * (X (oth v).2 - X v) * w) : w ≠ 0 := by
  intro hw0
  have hW' : (C (m 0) + C (m 1) * X v) * R = pderiv 7 R * nV m v + (X v - X v) * (X v - X v) * 0 := by
    rw [hW, hw0]; ring
  have hv7 : v ≠ 7 := by rcases mem123 hv with rfl | rfl | rfl <;> decide
  rcases mem123 hv with rfl | rfl | rfl
  · obtain ⟨z, hreg, hne, ha, hb⟩ := exists_regular_point hR hga hm (a := 6) (b := 7) (by decide)
    obtain ⟨hl, hu⟩ := (eightSlopeRegular_iff _).mp hreg
    exact false_of_two_upper hR hga hmd hW' hv7 hv7 hv7 z 2 3 hl (hu 2) (hu 3) (Or.inl rfl)
      (Or.inl rfl) ha hb hne
  · obtain ⟨z, hreg, hne, ha, hb⟩ := exists_regular_point hR hga hm (a := 6) (b := 8) (by decide)
    obtain ⟨hl, hu⟩ := (eightSlopeRegular_iff _).mp hreg
    exact false_of_two_upper hR hga hmd hW' hv7 hv7 hv7 z 0 1 hl (hu 0) (hu 1) (Or.inl rfl)
      (Or.inl rfl) ha hb hne
  · obtain ⟨z, hreg, hne, ha, hb⟩ := exists_regular_point hR hga hm (a := 7) (b := 9) (by decide)
    obtain ⟨hl, hu⟩ := (eightSlopeRegular_iff _).mp hreg
    exact false_of_two_upper hR hga hmd hW' hv7 hv7 hv7 z 0 1 hl (hu 0) (hu 1) (Or.inl rfl)
      (Or.inl rfl) ha hb hne

end

end IntegrableSystems.CubeType.O2ConjS1
