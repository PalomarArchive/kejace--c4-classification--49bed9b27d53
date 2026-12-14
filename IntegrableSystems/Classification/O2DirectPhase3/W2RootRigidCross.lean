module

public import IntegrableSystems.Classification.O2DirectPhase3.W2RootRigidBase

/-!
# Phase 3 (`W2RootRigidCross`): the reduced cross identity (★) on slices

Lane P6 (`docs/conjectures/o2-direct-phase3.md` §5.4, correction C1). The four upper cubes of the
4-cube are written with arbitrary raw coordinates `ξ` and arbitrary lower pairs `(ρn ℓ, ρd ℓ)`;
`RCross P ξ ρn ρd` says that their upper vectors `(B_i, A_i)` are pairwise parallel.

* `rCross_of_genericAgree`: generic agreement gives `RCross` with `ξ = X` and the generic lower pairs
  `(-B_ℓ, A_ℓ)` (all six cross polynomials vanish).
* `RCross.map`: `RCross` is preserved by any algebra map (a slice is a renaming of coordinates).
* `RCross.scale`: a lower pair may be divided by a nonzero factor (multi-homogeneity).
* `rename_w2_type3`, `rename_w2_type2`: a lower face with two equal odd entries factors as
  `(X_a - X_b) · (N + D y)` with `(N, D) = (N₃, D₃)` or `(N₂, D₂)`.
* `rr_root`: under `RCross`, the root `(-B_j, A_j)` of cube `j` is a root of cube `i`.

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

/-! ## §1. Upper cubes with arbitrary lower pairs -/

/-- Numerators of the upper cube `i` (slot `7` gets `c`). -/
def rrUN (ξ : Fin 11 → MvPolynomial (Fin 11) K) (ρn : Fin 4 → MvPolynomial (Fin 11) K)
    (c : MvPolynomial (Fin 11) K) : Fin 4 → Fin 8 → MvPolynomial (Fin 11) K :=
  ![![ξ 1, ξ 5, ξ 6, ξ 7, ρn 0, ρn 1, ρn 2, c],
    ![ξ 2, ξ 5, ξ 8, ξ 9, ρn 0, ρn 1, ρn 3, c],
    ![ξ 3, ξ 6, ξ 8, ξ 10, ρn 0, ρn 2, ρn 3, c],
    ![ξ 4, ξ 7, ξ 9, ξ 10, ρn 1, ρn 2, ρn 3, c]]

/-- Denominators of the upper cube `i` (slot `7` gets `c`). -/
def rrUD (ρd : Fin 4 → MvPolynomial (Fin 11) K) (c : MvPolynomial (Fin 11) K) :
    Fin 4 → Fin 8 → MvPolynomial (Fin 11) K :=
  ![![1, 1, 1, 1, ρd 0, ρd 1, ρd 2, c],
    ![1, 1, 1, 1, ρd 0, ρd 1, ρd 3, c],
    ![1, 1, 1, 1, ρd 0, ρd 2, ρd 3, c],
    ![1, 1, 1, 1, ρd 1, ρd 2, ρd 3, c]]

/-- Cleared constant term of upper cube `i`. -/
def rrWB (P : MvPolynomial (Fin 8) K) (ξ : Fin 11 → MvPolynomial (Fin 11) K)
    (ρn ρd : Fin 4 → MvPolynomial (Fin 11) K) (i : Fin 4) : MvPolynomial (Fin 11) K :=
  homog (evalP P) (rrUN ξ ρn 0 i) (rrUD ρd 1 i)

/-- Cleared slope of upper cube `i`. -/
def rrWA (P : MvPolynomial (Fin 8) K) (ξ : Fin 11 → MvPolynomial (Fin 11) K)
    (ρn ρd : Fin 4 → MvPolynomial (Fin 11) K) (i : Fin 4) : MvPolynomial (Fin 11) K :=
  homog (evalP P) (rrUN ξ ρn 1 i) (rrUD ρd 0 i)

/-- **The cross identity (★)**: the four upper vectors are pairwise parallel. -/
def RCross (P : MvPolynomial (Fin 8) K) (ξ : Fin 11 → MvPolynomial (Fin 11) K)
    (ρn ρd : Fin 4 → MvPolynomial (Fin 11) K) : Prop :=
  ∀ i j : Fin 4, rrWB P ξ ρn ρd i * rrWA P ξ ρn ρd j - rrWB P ξ ρn ρd j * rrWA P ξ ρn ρd i = 0

theorem rrUN_seven (ξ : Fin 11 → MvPolynomial (Fin 11) K) (ρn : Fin 4 → MvPolynomial (Fin 11) K)
    (c c' : MvPolynomial (Fin 11) K) (i : Fin 4) :
    rrUN ξ ρn c i = update (rrUN ξ ρn c' i) 7 c := by
  funext j; fin_cases i <;> fin_cases j <;> simp [rrUN]

theorem rrUD_seven (ρd : Fin 4 → MvPolynomial (Fin 11) K) (c c' : MvPolynomial (Fin 11) K)
    (i : Fin 4) : rrUD ρd c i = update (rrUD ρd c' i) 7 c := by
  funext j; fin_cases i <;> fin_cases j <;> simp [rrUD]

/-- Generic agreement gives (★) for the generic 4-cube. -/
theorem rCross_of_genericAgree [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hGA : GenericAgree (evalP P)) :
    RCross P X (fun ℓ ↦ -lowerB (evalP P) ℓ) (fun ℓ ↦ lowerA (evalP P) ℓ) := by
  intro i j
  have hN : ∀ c, rrUN X (fun ℓ ↦ -lowerB (evalP P) ℓ) c = upperN (evalP P) c := fun c ↦ by
    funext i j; fin_cases i <;> fin_cases j <;> rfl
  have hD : ∀ c, rrUD (fun ℓ ↦ lowerA (evalP P) ℓ) c = upperD (evalP P) c := fun c ↦ by
    funext i j; fin_cases i <;> fin_cases j <;> rfl
  have h := O2Direct.crossPoly_eq_zero_of_genericAgree hMA hGA i j
  simp only [crossPoly, upperB, upperA] at h
  simp only [rrWB, rrWA, hN, hD]
  exact h

theorem rrUN_map (φ : MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 11) K)
    (ξ : Fin 11 → MvPolynomial (Fin 11) K) (ρn : Fin 4 → MvPolynomial (Fin 11) K) (i : Fin 4)
    (c : K) : φ ∘ rrUN ξ ρn (C c) i = rrUN (φ ∘ ξ) (φ ∘ ρn) (C c) i := by
  funext j; fin_cases i <;> fin_cases j <;> simp [rrUN]

theorem rrUD_map (φ : MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 11) K)
    (ρd : Fin 4 → MvPolynomial (Fin 11) K) (i : Fin 4) (c : K) :
    φ ∘ rrUD ρd (C c) i = rrUD (φ ∘ ρd) (C c) i := by
  funext j; fin_cases i <;> fin_cases j <;> simp [rrUD]

/-- (★) is preserved by algebra maps (e.g. slice substitutions). -/
theorem RCross.map {P : MvPolynomial (Fin 8) K} {ξ : Fin 11 → MvPolynomial (Fin 11) K}
    {ρn ρd : Fin 4 → MvPolynomial (Fin 11) K} (h : RCross P ξ ρn ρd)
    (φ : MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 11) K) :
    RCross P (φ ∘ ξ) (φ ∘ ρn) (φ ∘ ρd) := by
  intro i j
  have e := congrArg φ (h i j)
  have hB : ∀ k, φ (rrWB P ξ ρn ρd k) = rrWB P (φ ∘ ξ) (φ ∘ ρn) (φ ∘ ρd) k := fun k ↦ by
    rw [rrWB, rrWB, map_homog_rr, show (0 : MvPolynomial (Fin 11) K) = C 0 from C_0.symm,
      show (1 : MvPolynomial (Fin 11) K) = C 1 from C_1.symm, rrUN_map, rrUD_map]
  have hA : ∀ k, φ (rrWA P ξ ρn ρd k) = rrWA P (φ ∘ ξ) (φ ∘ ρn) (φ ∘ ρd) k := fun k ↦ by
    rw [rrWA, rrWA, map_homog_rr, show (0 : MvPolynomial (Fin 11) K) = C 0 from C_0.symm,
      show (1 : MvPolynomial (Fin 11) K) = C 1 from C_1.symm, rrUN_map, rrUD_map]
  rw [map_sub, map_mul, map_mul, map_zero, hB, hB, hA, hA] at e
  exact e

/-! ## §2. Rescaling a lower pair -/

/-- The scaling vector of upper cube `i` induced by lower scalings `κ`. -/
def rrScal (κ : Fin 4 → MvPolynomial (Fin 11) K) : Fin 4 → Fin 8 → MvPolynomial (Fin 11) K :=
  ![![1, 1, 1, 1, κ 0, κ 1, κ 2, 1], ![1, 1, 1, 1, κ 0, κ 1, κ 3, 1],
    ![1, 1, 1, 1, κ 0, κ 2, κ 3, 1], ![1, 1, 1, 1, κ 1, κ 2, κ 3, 1]]

theorem rrUN_scale (ξ : Fin 11 → MvPolynomial (Fin 11) K) (κ ρn : Fin 4 → MvPolynomial (Fin 11) K)
    (c : MvPolynomial (Fin 11) K) (i : Fin 4) :
    rrUN ξ (fun ℓ ↦ κ ℓ * ρn ℓ) c i = fun j ↦ rrScal κ i j * rrUN ξ ρn c i j := by
  funext j; fin_cases i <;> fin_cases j <;> simp [rrUN, rrScal]

theorem rrUD_scale (κ ρd : Fin 4 → MvPolynomial (Fin 11) K) (c : MvPolynomial (Fin 11) K)
    (i : Fin 4) : rrUD (fun ℓ ↦ κ ℓ * ρd ℓ) c i = fun j ↦ rrScal κ i j * rrUD ρd c i j := by
  funext j; fin_cases i <;> fin_cases j <;> simp [rrUD, rrScal]

theorem rrScal_prod_ne_zero {κ : Fin 4 → MvPolynomial (Fin 11) K} (hκ : ∀ ℓ, κ ℓ ≠ 0) (i : Fin 4) :
    ∏ j, rrScal κ i j ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [rrScal, hκ]

/-- **Rescaling**: if `ρ_ℓ = κ_ℓ · ρ'_ℓ` with all `κ_ℓ ≠ 0`, (★) for `ρ` gives (★) for `ρ'`. -/
theorem RCross.scale {P : MvPolynomial (Fin 8) K} {ξ : Fin 11 → MvPolynomial (Fin 11) K}
    {ρn ρd ρn' ρd' κ : Fin 4 → MvPolynomial (Fin 11) K} (h : RCross P ξ ρn ρd)
    (hκ : ∀ ℓ, κ ℓ ≠ 0) (hn : ∀ ℓ, ρn ℓ = κ ℓ * ρn' ℓ) (hd : ∀ ℓ, ρd ℓ = κ ℓ * ρd' ℓ) :
    RCross P ξ ρn' ρd' := by
  intro i j
  have hρn : ρn = fun ℓ ↦ κ ℓ * ρn' ℓ := funext hn
  have hρd : ρd = fun ℓ ↦ κ ℓ * ρd' ℓ := funext hd
  have e := h i j
  have hB : ∀ k, rrWB P ξ ρn ρd k = (∏ m, rrScal κ k m) * rrWB P ξ ρn' ρd' k := fun k ↦ by
    rw [rrWB, rrWB, hρn, hρd, rrUN_scale, rrUD_scale, homog_mul]
  have hA : ∀ k, rrWA P ξ ρn ρd k = (∏ m, rrScal κ k m) * rrWA P ξ ρn' ρd' k := fun k ↦ by
    rw [rrWA, rrWA, hρn, hρd, rrUN_scale, rrUD_scale, homog_mul]
  rw [hB, hB, hA, hA] at e
  have e' : ((∏ m, rrScal κ i m) * ∏ m, rrScal κ j m) *
      (rrWB P ξ ρn' ρd' i * rrWA P ξ ρn' ρd' j - rrWB P ξ ρn' ρd' j * rrWA P ξ ρn' ρd' i) = 0 := by
    linear_combination e
  exact (mul_eq_zero.mp e').resolve_left
    (mul_ne_zero (rrScal_prod_ne_zero hκ i) (rrScal_prod_ne_zero hκ j))

/-! ## §3. Roots -/

/-- **Root transfer**: under (★), `P` vanishes on cube `i` with top value the root `(-B_j, A_j)`. -/
theorem rr_root {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) {ξ : Fin 11 → MvPolynomial (Fin 11) K}
    {ρn ρd : Fin 4 → MvPolynomial (Fin 11) K} (h : RCross P ξ ρn ρd) (i j : Fin 4) :
    homog (evalP P) (update (rrUN ξ ρn 0 i) 7 (-rrWB P ξ ρn ρd j))
      (update (rrUD ρd 1 i) 7 (rrWA P ξ ρn ρd j)) = 0 := by
  rw [homog_seven hMA, ← rrUN_seven, ← rrUD_seven, ← rrUN_seven, ← rrUD_seven]
  have e := h i j
  simp only [rrWB, rrWA] at e ⊢
  linear_combination e

/-- The upper vector at slot `7 = (0, 1)` is the base vector itself. -/
theorem rrWB_eq (P : MvPolynomial (Fin 8) K) (ξ : Fin 11 → MvPolynomial (Fin 11) K)
    (ρn ρd : Fin 4 → MvPolynomial (Fin 11) K) (i : Fin 4) :
    rrWB P ξ ρn ρd i = homog (evalP P) (update (rrUN ξ ρn 0 i) 7 0) (update (rrUD ρd 1 i) 7 1) := by
  rw [← rrUN_seven, ← rrUD_seven]; rfl

theorem rrWA_eq (P : MvPolynomial (Fin 8) K) (ξ : Fin 11 → MvPolynomial (Fin 11) K)
    (ρn ρd : Fin 4 → MvPolynomial (Fin 11) K) (i : Fin 4) :
    rrWA P ξ ρn ρd i = homog (evalP P) (update (rrUN ξ ρn 0 i) 7 1) (update (rrUD ρd 1 i) 7 0) := by
  rw [← rrUN_seven, ← rrUD_seven]; rfl

/-! ## §4. Degenerate lower faces -/

theorem w2OddCoeff_notMem_seven {P : MvPolynomial (Fin 8) K} (k : Fin 8) :
    (7 : Fin 8) ∉ (w2OddCoeff P k).vars := fun h ↦ by
  have := vars_w2OddCoeff_subset P k h
  exact absurd this (by decide)

theorem evalVarZero_w2OddCoeff {P : MvPolynomial (Fin 8) K} (k : Fin 8) :
    evalVarZero 7 (w2OddCoeff P k) = w2OddCoeff P k := by
  have e : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0) (w2OddCoeff P k) =
      aeval X (w2OddCoeff P k) :=
    aeval_congr_vars fun v hv ↦ update_of_ne (fun (e : v = 7) ↦ w2OddCoeff_notMem_seven k (e ▸ hv)) _ _
  rw [evalVarZero, e, aeval_X_left_apply]

theorem pderiv_w2OddCoeff {P : MvPolynomial (Fin 8) K} (k : Fin 8) :
    pderiv 7 (w2OddCoeff P k) = 0 :=
  pderiv_eq_zero_of_notMem_vars (w2OddCoeff_notMem_seven k)

/-- The two pieces `P|_{X₇=0}` and `∂₇ P` in the odd expansion. -/
theorem w2_evalVarZero_seven {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (hodd : VanishOddDiag P) :
    evalVarZero 7 P = (X 1 - X 3) * (w2OddCoeff P 0 + w2OddCoeff P 1 * X 2) +
      (X 2 - X 3) * (w2OddCoeff P 4 + w2OddCoeff P 5 * X 1) := by
  conv_lhs => rw [w2_odd_expansion hMA hodd]
  simp only [evalVarZero, map_add, map_mul, map_sub, aeval_X]
  have e := fun k ↦ (evalVarZero_w2OddCoeff (P := P) k)
  simp only [evalVarZero] at e
  simp only [e, update_self, update_of_ne (show (1 : Fin 8) ≠ 7 by decide),
    update_of_ne (show (2 : Fin 8) ≠ 7 by decide), update_of_ne (show (3 : Fin 8) ≠ 7 by decide)]
  ring

theorem w2_pderiv_seven {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (hodd : VanishOddDiag P) :
    pderiv 7 P = (X 1 - X 3) * (w2OddCoeff P 2 + w2OddCoeff P 3 * X 2) +
      (X 2 - X 3) * (w2OddCoeff P 6 + w2OddCoeff P 7 * X 1) := by
  conv_lhs => rw [w2_odd_expansion hMA hodd]
  simp only [map_add, map_mul, map_sub, Derivation.leibniz, smul_eq_mul, pderiv_X,
    pderiv_w2OddCoeff, Pi.single_apply]
  simp

/-- **Type 3** (`h 2 = h 1`): `P(…, a, a, b, …)|_{y=0} = (a - b) N₃` and the slope is `(a - b) D₃`. -/
theorem rename_w2_type3 {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (hodd : VanishOddDiag P)
    {h : Fin 8 → Fin 11} (h21 : h 2 = h 1) :
    rename h (evalVarZero 7 P) = (X (h 1) - X (h 3)) * rename h (w2A1 P + w2A2 P) ∧
      rename h (pderiv 7 P) = (X (h 1) - X (h 3)) * rename h (w2B1 P + w2B2 P) := by
  constructor
  · rw [w2_evalVarZero_seven hMA hodd]
    simp only [w2A1, w2A2, map_add, map_mul, map_sub, rename_X, h21]
    ring
  · rw [w2_pderiv_seven hMA hodd]
    simp only [w2B1, w2B2, map_add, map_mul, map_sub, rename_X, h21]
    ring

/-- **Type 2** (`h 3 = h 1`): `P(…, a, b, a, …)|_{y=0} = (b - a) N₂` and the slope is `(b - a) D₂`. -/
theorem rename_w2_type2 {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (hodd : VanishOddDiag P)
    {h : Fin 8 → Fin 11} (h31 : h 3 = h 1) :
    rename h (evalVarZero 7 P) = (X (h 2) - X (h 1)) * rename h (w2A2 P) ∧
      rename h (pderiv 7 P) = (X (h 2) - X (h 1)) * rename h (w2B2 P) := by
  constructor
  · rw [w2_evalVarZero_seven hMA hodd]
    simp only [w2A2, map_add, map_mul, map_sub, rename_X, h31]
    ring
  · rw [w2_pderiv_seven hMA hodd]
    simp only [w2B2, map_add, map_mul, map_sub, rename_X, h31]
    ring

/-- Renamings agreeing on the variables coincide. -/
theorem rename_congr_vars {f g : Fin 8 → Fin 11} {p : MvPolynomial (Fin 8) K}
    (h : ∀ i ∈ p.vars, f i = g i) : rename f p = rename g p := by
  rw [← aeval_X_left_apply (rename f p), ← aeval_X_left_apply (rename g p), aeval_rename,
    aeval_rename]
  exact aeval_congr_vars fun i hi ↦ by simp [h i hi]

theorem vars_w2N3 (P : MvPolynomial (Fin 8) K) : (w2A1 P + w2A2 P).vars ⊆ {0, 1, 4, 5, 6} := by
  intro v hv
  have hs : ∀ k, (w2OddCoeff P k).vars ⊆ {0, 1, 4, 5, 6} := fun k u hu ↦ by
    have := vars_w2OddCoeff_subset P k hu
    simp only [evenSlots, Finset.mem_insert, Finset.mem_singleton] at this ⊢
    omega
  have hX : (X 1 : MvPolynomial (Fin 8) K).vars ⊆ {0, 1, 4, 5, 6} := by rw [vars_X]; decide
  have hm : ∀ k, (w2OddCoeff P k * X 1).vars ⊆ {0, 1, 4, 5, 6} := fun k ↦
    (vars_mul _ _).trans (Finset.union_subset (hs k) hX)
  unfold w2A1 w2A2 at hv
  exact ((vars_add_subset _ _).trans (Finset.union_subset
    ((vars_add_subset _ _).trans (Finset.union_subset (hs 0) (hm 1)))
    ((vars_add_subset _ _).trans (Finset.union_subset (hs 4) (hm 5))))) hv

theorem vars_w2D3 (P : MvPolynomial (Fin 8) K) : (w2B1 P + w2B2 P).vars ⊆ {0, 1, 4, 5, 6} := by
  intro v hv
  have hs : ∀ k, (w2OddCoeff P k).vars ⊆ {0, 1, 4, 5, 6} := fun k u hu ↦ by
    have := vars_w2OddCoeff_subset P k hu
    simp only [evenSlots, Finset.mem_insert, Finset.mem_singleton] at this ⊢
    omega
  have hX : (X 1 : MvPolynomial (Fin 8) K).vars ⊆ {0, 1, 4, 5, 6} := by rw [vars_X]; decide
  have hm : ∀ k, (w2OddCoeff P k * X 1).vars ⊆ {0, 1, 4, 5, 6} := fun k ↦
    (vars_mul _ _).trans (Finset.union_subset (hs k) hX)
  unfold w2B1 w2B2 at hv
  exact ((vars_add_subset _ _).trans (Finset.union_subset
    ((vars_add_subset _ _).trans (Finset.union_subset (hs 2) (hm 3)))
    ((vars_add_subset _ _).trans (Finset.union_subset (hs 6) (hm 7))))) hv

theorem vars_w2N2 (P : MvPolynomial (Fin 8) K) : (w2A2 P).vars ⊆ {0, 1, 4, 5, 6} := by
  intro v hv
  have hs : ∀ k, (w2OddCoeff P k).vars ⊆ {0, 1, 4, 5, 6} := fun k u hu ↦ by
    have := vars_w2OddCoeff_subset P k hu
    simp only [evenSlots, Finset.mem_insert, Finset.mem_singleton] at this ⊢
    omega
  have hX : (X 1 : MvPolynomial (Fin 8) K).vars ⊆ {0, 1, 4, 5, 6} := by rw [vars_X]; decide
  unfold w2A2 at hv
  exact ((vars_add_subset _ _).trans (Finset.union_subset (hs 4)
    ((vars_mul _ _).trans (Finset.union_subset (hs 5) hX)))) hv

theorem vars_w2D2 (P : MvPolynomial (Fin 8) K) : (w2B2 P).vars ⊆ {0, 1, 4, 5, 6} := by
  intro v hv
  have hs : ∀ k, (w2OddCoeff P k).vars ⊆ {0, 1, 4, 5, 6} := fun k u hu ↦ by
    have := vars_w2OddCoeff_subset P k hu
    simp only [evenSlots, Finset.mem_insert, Finset.mem_singleton] at this ⊢
    omega
  have hX : (X 1 : MvPolynomial (Fin 8) K).vars ⊆ {0, 1, 4, 5, 6} := by rw [vars_X]; decide
  unfold w2B2 at hv
  exact ((vars_add_subset _ _).trans (Finset.union_subset (hs 6)
    ((vars_mul _ _).trans (Finset.union_subset (hs 7) hX)))) hv

end

end IntegrableSystems.CubeType.O2DirectPhase3
