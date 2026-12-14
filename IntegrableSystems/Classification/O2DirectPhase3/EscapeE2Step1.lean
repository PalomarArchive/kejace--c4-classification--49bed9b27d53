/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.NoE3Pull
public import IntegrableSystems.Classification.O2DirectPhase3.FaceRank2Util

/-!
# O2 Direct-Proof Phase 3 — `EscapeE2Step1`: Opposite-Face `Ψ = Φ` Identity for All 6 `EscapeE2` Cases

Defines the six `EscapeE2` predicates (asserting that an edge-ratio `D_i / D_k` of split
determinants lies in the 4-variable function field of a lower 2D face of the 3-cube):
1. `EscapeE2_12_24 P`: `D_2 / D_4 ∈ K(0, 1, 2, 4)` (Orbit 1)
2. `EscapeE2_23_26 P`: `D_2 / D_6 ∈ K(0, 2, 3, 6)` (Orbit 1 via `Symmetry.gen 2`)
3. `EscapeE2_12_14 P`: `D_1 / D_4 ∈ K(0, 1, 2, 4)` (Orbit 2)
4. `EscapeE2_23_36 P`: `D_3 / D_6 ∈ K(0, 2, 3, 6)` (Orbit 2 via `Symmetry.gen 2`)
5. `EscapeE2_13_35 P`: `D_3 / D_5 ∈ K(0, 1, 3, 5)` (Orbit 3)
6. `EscapeE2_13_15 P`: `D_1 / D_5 ∈ K(0, 1, 3, 5)` (Orbit 3 via `Symmetry.gen 2`)

Proves:
- The three `Symmetry.gen 2` orbit reductions (`23_26 → 12_24`, `23_36 → 12_14`, `13_15 → 13_35`).
- **Step 1 (`OppE2 ∧ Ψ == Φ`)** for all three orbits:
  * Orbit 1 (`EscapeE2_12_24`): `P ∣ (pderiv 6 P * rename face12HiMap dΦ - pderiv 7 P * rename face12HiMap nΦ)`.
  * Orbit 2 (`EscapeE2_12_14`): `P ∣ (pderiv 5 P * rename face12HiMap dΦ - pderiv 7 P * rename face12HiMap nΦ)`.
  * Orbit 3 (`EscapeE2_13_35`): `P ∣ (pderiv 6 P * rename face13HiMap dΦ - pderiv 7 P * rename face13HiMap nΦ)`.

Dependency discipline: ZERO import of `CubeTypeO2MainProof*`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob*`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open O2MainConditional O2Thm5Statement O2ListLevelTwist Symmetry

noncomputable section

variable {K : Type*} [Field K]

/-! ## §1. Definitions of the Six `EscapeE2` Predicates -/

/-- Side-face lower embedding `Fin 4 → Fin 8` (`{0, 2, 3, 6}`). -/
def face23LoMap : Fin 4 → Fin 8 := ![0, 2, 3, 6]

/-- Side-face upper embedding `Fin 4 → Fin 8` (`{1, 4, 5, 7}`). -/
def face23HiMap : Fin 4 → Fin 8 := ![1, 4, 5, 7]

/-- Orbit 1a: `D_2 / D_4 ∈ K(0, 1, 2, 4)`. -/
def EscapeE2_12_24 (P : MvPolynomial (Fin 8) K) : Prop :=
  ∃ nΦ dΦ : MvPolynomial (Fin 4) K, dΦ ≠ 0 ∧
    splitDet P 2 * rename face12LoMap dΦ = splitDet P 4 * rename face12LoMap nΦ

/-- Orbit 1b: `D_2 / D_6 ∈ K(0, 2, 3, 6)`. -/
def EscapeE2_23_26 (P : MvPolynomial (Fin 8) K) : Prop :=
  ∃ nΦ dΦ : MvPolynomial (Fin 4) K, dΦ ≠ 0 ∧
    splitDet P 2 * rename face23LoMap dΦ = splitDet P 6 * rename face23LoMap nΦ

/-- Orbit 2a: `D_1 / D_4 ∈ K(0, 1, 2, 4)`. -/
def EscapeE2_12_14 (P : MvPolynomial (Fin 8) K) : Prop :=
  ∃ nΦ dΦ : MvPolynomial (Fin 4) K, dΦ ≠ 0 ∧
    splitDet P 1 * rename face12LoMap dΦ = splitDet P 4 * rename face12LoMap nΦ

/-- Orbit 2b: `D_3 / D_6 ∈ K(0, 2, 3, 6)`. -/
def EscapeE2_23_36 (P : MvPolynomial (Fin 8) K) : Prop :=
  ∃ nΦ dΦ : MvPolynomial (Fin 4) K, dΦ ≠ 0 ∧
    splitDet P 3 * rename face23LoMap dΦ = splitDet P 6 * rename face23LoMap nΦ

/-- Orbit 3a: `D_3 / D_5 ∈ K(0, 1, 3, 5)`. -/
def EscapeE2_13_35 (P : MvPolynomial (Fin 8) K) : Prop :=
  ∃ nΦ dΦ : MvPolynomial (Fin 4) K, dΦ ≠ 0 ∧
    splitDet P 3 * rename face13LoMap dΦ = splitDet P 5 * rename face13LoMap nΦ

/-- Orbit 3b: `D_1 / D_5 ∈ K(0, 1, 3, 5)`. -/
def EscapeE2_13_15 (P : MvPolynomial (Fin 8) K) : Prop :=
  ∃ nΦ dΦ : MvPolynomial (Fin 4) K, dΦ ≠ 0 ∧
    splitDet P 1 * rename face13LoMap dΦ = splitDet P 5 * rename face13LoMap nΦ

/-- Union of the six `EscapeE2` edge-ratio separation conditions. -/
def EscapeE2 (P : MvPolynomial (Fin 8) K) : Prop :=
  EscapeE2_12_24 P ∨ EscapeE2_23_26 P ∨
  EscapeE2_12_14 P ∨ EscapeE2_23_36 P ∨
  EscapeE2_13_35 P ∨ EscapeE2_13_15 P

/-! ## §2. `Symmetry.gen 2` Orbit Reductions -/

private theorem pderiv_rename_perm (e : Equiv.Perm (Fin 8)) (j : Fin 8) (P : MvPolynomial (Fin 8) K) :
    pderiv (e j) (rename e P) = rename e (pderiv j P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [pderiv_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, rename_X, Derivation.leibniz, smul_eq_mul, pderiv_X, hp]
    by_cases hij : i = j
    · subst hij; simp
    · have he : e i ≠ e j := fun h ↦ hij (e.injective h)
      simp [Pi.single_eq_of_ne (Ne.symm hij), Pi.single_eq_of_ne (Ne.symm he),
        Pi.single_eq_of_ne hij, Pi.single_eq_of_ne he]

private theorem evalVarZero_rename_perm (e : Equiv.Perm (Fin 8)) (he7 : e 7 = 7)
    (P : MvPolynomial (Fin 8) K) :
    evalVarZero 7 (rename e P) = rename e (evalVarZero 7 P) := by
  unfold evalVarZero
  have h : (aeval (Function.update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0)).comp (rename e) =
      (rename e).comp (aeval (Function.update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0)) := by
    apply algHom_ext; intro k; simp only [AlgHom.comp_apply, rename_X, aeval_X]
    by_cases hk : k = 7
    · subst hk; simp [he7]
    · have hek : e k ≠ 7 := fun h ↦ hk (e.injective (h.trans he7.symm))
      simp [hk, hek]
  exact AlgHom.congr_fun h P

private theorem splitDet_rename_gen_two (P : MvPolynomial (Fin 8) K) (j : Fin 8) :
    splitDet (rename (Symmetry.gen 2) P) (Symmetry.gen 2 j) =
      rename (Symmetry.gen 2) (splitDet P j) := by
  have he7 : Symmetry.gen 2 7 = 7 := by decide
  unfold splitDet
  have h1 : pderiv 7 (rename (Symmetry.gen 2) P) = rename (Symmetry.gen 2) (pderiv 7 P) := by
    conv_lhs => rw [← he7]
    exact pderiv_rename_perm (Symmetry.gen 2) 7 P
  have h2 : evalVarZero 7 (rename (Symmetry.gen 2) P) = rename (Symmetry.gen 2) (evalVarZero 7 P) :=
    evalVarZero_rename_perm (Symmetry.gen 2) he7 P
  rw [h1, h2, pderiv_rename_perm, pderiv_rename_perm, map_sub, map_mul, map_mul]

private theorem rename_ne_zero_of_ne_zero (e : Equiv.Perm (Fin 4)) {p : MvPolynomial (Fin 4) K}
    (hp : p ≠ 0) : rename e p ≠ 0 := fun h0 ↦
  hp ((rename_injective e e.injective) (h0.trans (map_zero _).symm))

theorem escapeE2_12_24_of_23_26 {P : MvPolynomial (Fin 8) K} (h : EscapeE2_23_26 P) :
    EscapeE2_12_24 (rename (Symmetry.gen 2) P) := by
  obtain ⟨nΦ, dΦ, hd0, heq⟩ := h
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  refine ⟨rename σ nΦ, rename σ dΦ, rename_ne_zero_of_ne_zero σ hd0, ?_⟩
  have hcomp : face12LoMap ∘ σ = Symmetry.gen 2 ∘ face23LoMap := by
    funext j; fin_cases j <;> decide
  have hr : ∀ Q : MvPolynomial (Fin 4) K,
      rename face12LoMap (rename σ Q) = rename (Symmetry.gen 2) (rename face23LoMap Q) := fun Q ↦ by
    rw [rename_rename, rename_rename, hcomp]
  rw [hr dΦ, hr nΦ]
  have h2 : splitDet (rename (Symmetry.gen 2) P) 2 = rename (Symmetry.gen 2) (splitDet P 2) := by
    simpa [show Symmetry.gen 2 2 = 2 from by decide] using splitDet_rename_gen_two P 2
  have h4 : splitDet (rename (Symmetry.gen 2) P) 4 = rename (Symmetry.gen 2) (splitDet P 6) := by
    simpa [show Symmetry.gen 2 6 = 4 from by decide] using splitDet_rename_gen_two P 6
  rw [h2, h4, ← map_mul, ← map_mul, heq]

theorem escapeE2_12_14_of_23_36 {P : MvPolynomial (Fin 8) K} (h : EscapeE2_23_36 P) :
    EscapeE2_12_14 (rename (Symmetry.gen 2) P) := by
  obtain ⟨nΦ, dΦ, hd0, heq⟩ := h
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  refine ⟨rename σ nΦ, rename σ dΦ, rename_ne_zero_of_ne_zero σ hd0, ?_⟩
  have hcomp : face12LoMap ∘ σ = Symmetry.gen 2 ∘ face23LoMap := by
    funext j; fin_cases j <;> decide
  have hr : ∀ Q : MvPolynomial (Fin 4) K,
      rename face12LoMap (rename σ Q) = rename (Symmetry.gen 2) (rename face23LoMap Q) := fun Q ↦ by
    rw [rename_rename, rename_rename, hcomp]
  rw [hr dΦ, hr nΦ]
  have h1 : splitDet (rename (Symmetry.gen 2) P) 1 = rename (Symmetry.gen 2) (splitDet P 3) := by
    simpa [show Symmetry.gen 2 3 = 1 from by decide] using splitDet_rename_gen_two P 3
  have h4 : splitDet (rename (Symmetry.gen 2) P) 4 = rename (Symmetry.gen 2) (splitDet P 6) := by
    simpa [show Symmetry.gen 2 6 = 4 from by decide] using splitDet_rename_gen_two P 6
  rw [h1, h4, ← map_mul, ← map_mul, heq]

theorem escapeE2_13_35_of_13_15 {P : MvPolynomial (Fin 8) K} (h : EscapeE2_13_15 P) :
    EscapeE2_13_35 (rename (Symmetry.gen 2) P) := by
  obtain ⟨nΦ, dΦ, hd0, heq⟩ := h
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  refine ⟨rename σ nΦ, rename σ dΦ, rename_ne_zero_of_ne_zero σ hd0, ?_⟩
  have hcomp : face13LoMap ∘ σ = Symmetry.gen 2 ∘ face13LoMap := by
    funext j; fin_cases j <;> decide
  have hr : ∀ Q : MvPolynomial (Fin 4) K,
      rename face13LoMap (rename σ Q) = rename (Symmetry.gen 2) (rename face13LoMap Q) := fun Q ↦ by
    rw [rename_rename, rename_rename, hcomp]
  rw [hr dΦ, hr nΦ]
  have h3 : splitDet (rename (Symmetry.gen 2) P) 3 = rename (Symmetry.gen 2) (splitDet P 1) := by
    simpa [show Symmetry.gen 2 1 = 3 from by decide] using splitDet_rename_gen_two P 1
  have h5 : splitDet (rename (Symmetry.gen 2) P) 5 = rename (Symmetry.gen 2) (splitDet P 5) := by
    simpa [show Symmetry.gen 2 5 = 5 from by decide] using splitDet_rename_gen_two P 5
  rw [h3, h5, ← map_mul, ← map_mul, heq]

/-! ## §3. Common 4-Cube Differentiation Helpers -/

private lemma cubeRestrict_eq_solCoord_e2 (P : MvPolynomial (Fin 8) K) (c : Fin 8) (s : Fin 8) (v : Fin 16)
    (hv : cubeVertex c s = v) : cubeRestrict P c s = solCoord P v := by
  subst hv; rfl

private lemma pderivFrac_init_e2 {P : MvPolynomial (Fin 8) K} (u : Fin 11) (v : Fin 16) (hv : v.val < 11) :
    pderivFrac u (solCoord P v) = if v.val = u.val then 1 else 0 := by
  have hs : solCoord P v = toRat (X ⟨v.val, hv⟩ : MvPolynomial (Fin 11) K) := by
    fin_cases v <;> first | rfl | (dsimp only at hv; omega)
  rw [hs, pderivFrac_toRat, pderiv_X]
  by_cases h : v.val = u.val
  · have heq : (⟨v.val, hv⟩ : Fin 11) = u := Fin.ext h
    rw [heq, Pi.single_eq_same, toRat_one, if_pos h]
  · have hne : (⟨v.val, hv⟩ : Fin 11) ≠ u := fun h' ↦ h (congrArg Fin.val h')
    rw [Pi.single_eq_of_ne hne, toRat_zero, if_neg h]

private lemma gradP_ratio_of_splitDet_eq [Infinite K]
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {i k : Fin 8} (hi : i ≠ 7) (hk : k ≠ 7)
    {emb : Fin 4 → Fin 8} {nΦ dΦ : MvPolynomial (Fin 4) K}
    (heq : splitDet P i * rename emb dΦ = splitDet P k * rename emb nΦ) (c : Fin 8) :
    gradP P c i * aeval (fun j ↦ cubeRestrict P c (emb j)) dΦ =
      gradP P c k * aeval (fun j ↦ cubeRestrict P c (emb j)) nΦ := by
  have h0 := congrArg (aeval (cubeRestrict P c)) heq
  simp only [map_mul, aeval_splitDet_eq_gradP_mul hMA hGA c hi,
    aeval_splitDet_eq_gradP_mul hMA hGA c hk, aeval_rename, Function.comp_def] at h0
  have hg7 : gradP P c 7 ≠ 0 := gradP_ne_zero hirr hMA hvars hGA c 7
  exact mul_left_cancel₀ hg7 (by linear_combination h0)

private lemma pderivFrac_cube_sum_eq_zero [Infinite K]
    {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (hGA : GenericAgree (evalP P))
    (c : Fin 8) (u : Fin 11) :
    ∑ s : Fin 8, gradP P c s * pderivFrac u (cubeRestrict P c s) = 0 := by
  have h := congrArg (pderivFrac u) (aeval_cubeRestrict_eq_zero hMA hGA c)
  rw [pderivFrac_zero, pderivFrac_aeval] at h
  exact h

private lemma vfield_cube_sum_eq_zero [Infinite K]
    {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (hGA : GenericAgree (evalP P))
    (u1 u2 : Fin 11) (lam : RatF (Fin 11) K) (c : Fin 8) :
    ∑ s : Fin 8, gradP P c s *
      (pderivFrac u1 (cubeRestrict P c s) - lam * pderivFrac u2 (cubeRestrict P c s)) = 0 := by
  have h1 := pderivFrac_cube_sum_eq_zero hMA hGA c u1
  have h2 := pderivFrac_cube_sum_eq_zero hMA hGA c u2
  have hexp : ∑ s : Fin 8, gradP P c s *
      (pderivFrac u1 (cubeRestrict P c s) - lam * pderivFrac u2 (cubeRestrict P c s)) =
      (∑ s : Fin 8, gradP P c s * pderivFrac u1 (cubeRestrict P c s)) -
      lam * (∑ s : Fin 8, gradP P c s * pderivFrac u2 (cubeRestrict P c s)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; ring
  rw [hexp, h1, h2, mul_zero, sub_zero]

/-! ## §4. Step 1 (`OppE2 ∧ Ψ == Φ`) for Orbits 1, 2, 3 -/

/-- **Orbit 1 Step 1**: `EscapeE2_12_24 P` (`D_2/D_4 = nΦ/dΦ` on `face12Lo`) forces the exact same
ratio on the opposite face `face12Hi`: `P ∣ (pderiv 6 P * rename face12HiMap dΦ - pderiv 7 P * rename face12HiMap nΦ)`. -/
theorem escapeE2_12_24_opp_dvd [Infinite K]
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {nΦ dΦ : MvPolynomial (Fin 4) K} (hd0 : dΦ ≠ 0)
    (heq : splitDet P 2 * rename face12LoMap dΦ = splitDet P 4 * rename face12LoMap nΦ) :
    P ∣ (pderiv 6 P * rename face12HiMap dΦ - pderiv 7 P * rename face12HiMap nΦ) := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  have hd_lo0 : aeval (fun j ↦ cubeRestrict P 0 (face12LoMap j)) dΦ ≠ 0 :=
    aeval_cube_lo_ne_zero hirr hMA hvars hreg 0 (by decide) (by decide) hd0
  let lam : RatF (Fin 11) K :=
    aeval (fun j ↦ cubeRestrict P 0 (face12LoMap j)) nΦ /
      aeval (fun j ↦ cubeRestrict P 0 (face12LoMap j)) dΦ
  let V : RatF (Fin 11) K → RatF (Fin 11) K := fun f ↦ pderivFrac 2 f - lam * pderivFrac 5 f
  have hV_init : ∀ v : Fin 16, v.val < 11 → v.val ≠ 2 → v.val ≠ 5 → V (solCoord P v) = 0 := by
    intro v hv h2 h5; dsimp only [V]
    rw [pderivFrac_init_e2 2 v hv, pderivFrac_init_e2 5 v hv]; simp [h2, h5]
  have hV_2 : V (solCoord P 2) = 1 := by
    dsimp only [V]; rw [pderivFrac_init_e2 2 2 (by decide), pderivFrac_init_e2 5 2 (by decide)]; simp
  have hV_5 : V (solCoord P 5) = -lam := by
    dsimp only [V]; rw [pderivFrac_init_e2 2 5 (by decide), pderivFrac_init_e2 5 5 (by decide)]; simp
  -- `V` kills `solCoord P 11`, `12`, `13`!
  have hV_11 : V (solCoord P 11) = 0 := by
    have hsum := vfield_cube_sum_eq_zero hMA hGA 2 5 lam 0
    rw [Fin.sum_univ_eight] at hsum
    rw [cubeRestrict_eq_solCoord_e2 P 0 0 0 (by decide), cubeRestrict_eq_solCoord_e2 P 0 1 1 (by decide),
      cubeRestrict_eq_solCoord_e2 P 0 2 2 (by decide), cubeRestrict_eq_solCoord_e2 P 0 3 3 (by decide),
      cubeRestrict_eq_solCoord_e2 P 0 4 5 (by decide), cubeRestrict_eq_solCoord_e2 P 0 5 6 (by decide),
      cubeRestrict_eq_solCoord_e2 P 0 6 8 (by decide), cubeRestrict_eq_solCoord_e2 P 0 7 11 (by decide)] at hsum
    change _ + _ + _ + _ + _ + _ + _ + _ = 0 at hsum
    have h0' : gradP P 0 2 * 1 + gradP P 0 4 * (-lam) + gradP P 0 7 * V (solCoord P 11) = 0 := by
      have h0 := hV_init 0 (by decide) (by decide) (by decide)
      have h1 := hV_init 1 (by decide) (by decide) (by decide)
      have h3 := hV_init 3 (by decide) (by decide) (by decide)
      have h6 := hV_init 6 (by decide) (by decide) (by decide)
      have h8 := hV_init 8 (by decide) (by decide) (by decide)
      dsimp only [V] at h0 h1 h3 h6 h8 hV_2 hV_5 ⊢
      rw [h0, h1, hV_2, h3, hV_5, h6, h8] at hsum
      linear_combination hsum
    have hrat := gradP_ratio_of_splitDet_eq hirr hMA hvars hGA (by decide) (by decide) heq 0
    have hcancel : gradP P 0 2 * 1 + gradP P 0 4 * (-lam) = 0 := by
      dsimp only [lam]; field_simp [hd_lo0]; linear_combination hrat
    rw [hcancel, zero_add] at h0'
    exact (mul_eq_zero.mp h0').resolve_left (gradP_ne_zero hirr hMA hvars hGA 0 7)
  have hV_12 : V (solCoord P 12) = 0 := by
    have hsum := vfield_cube_sum_eq_zero hMA hGA 2 5 lam 1
    rw [Fin.sum_univ_eight] at hsum
    rw [cubeRestrict_eq_solCoord_e2 P 1 0 0 (by decide), cubeRestrict_eq_solCoord_e2 P 1 1 1 (by decide),
      cubeRestrict_eq_solCoord_e2 P 1 2 2 (by decide), cubeRestrict_eq_solCoord_e2 P 1 3 4 (by decide),
      cubeRestrict_eq_solCoord_e2 P 1 4 5 (by decide), cubeRestrict_eq_solCoord_e2 P 1 5 7 (by decide),
      cubeRestrict_eq_solCoord_e2 P 1 6 9 (by decide), cubeRestrict_eq_solCoord_e2 P 1 7 12 (by decide)] at hsum
    have h0' : gradP P 1 2 * 1 + gradP P 1 4 * (-lam) + gradP P 1 7 * V (solCoord P 12) = 0 := by
      have h0 := hV_init 0 (by decide) (by decide) (by decide)
      have h1 := hV_init 1 (by decide) (by decide) (by decide)
      have h4 := hV_init 4 (by decide) (by decide) (by decide)
      have h7 := hV_init 7 (by decide) (by decide) (by decide)
      have h9 := hV_init 9 (by decide) (by decide) (by decide)
      dsimp only [V] at h0 h1 h4 h7 h9 hV_2 hV_5 ⊢
      rw [h0, h1, hV_2, h4, hV_5, h7, h9] at hsum
      linear_combination hsum
    have hlo01 : (fun j ↦ cubeRestrict P 1 (face12LoMap j)) = (fun j ↦ cubeRestrict P 0 (face12LoMap j)) := by
      funext j; fin_cases j <;> exact congrArg (solCoord P) (by decide)
    have hrat := gradP_ratio_of_splitDet_eq hirr hMA hvars hGA (by decide) (by decide) heq 1
    rw [hlo01] at hrat
    have hcancel : gradP P 1 2 * 1 + gradP P 1 4 * (-lam) = 0 := by
      dsimp only [lam]; field_simp [hd_lo0]; linear_combination hrat
    rw [hcancel, zero_add] at h0'
    exact (mul_eq_zero.mp h0').resolve_left (gradP_ne_zero hirr hMA hvars hGA 1 7)
  have hV_13 : V (solCoord P 13) = 0 := by
    have h2_13 : pderivFrac 2 (solCoord P 13) = 0 :=
      pderivFrac_solCoord_lower_eq_zero hreg 2 2 (by intro s hs; revert s hs; decide)
    have h5_13 : pderivFrac 5 (solCoord P 13) = 0 :=
      pderivFrac_solCoord_lower_eq_zero hreg 5 2 (by intro s hs; revert s hs; decide)
    dsimp only [V]; rw [h2_13, h5_13]; ring
  have hV_14_ne : V (solCoord P 14) ≠ 0 := by
    have h5_14 : pderivFrac 5 (solCoord P 14) = 0 :=
      pderivFrac_solCoord_lower_eq_zero hreg 5 3 (by intro s hs; revert s hs; decide)
    dsimp only [V]; rw [h5_14, mul_zero, sub_zero]
    exact pderivFrac_solCoord_lower_ne_zero hirr hMA hvars hreg 3 (s := 1) (by decide)
  -- Applying `V` to `cube 6` and `cube 7` gives `gradP 6 6 * gradP 7 7 = gradP 7 6 * gradP 6 7`!
  have hV_c6 : gradP P 6 6 * V (solCoord P 14) + gradP P 6 7 * V (solCoord P 15) = 0 := by
    have hsum := vfield_cube_sum_eq_zero hMA hGA 2 5 lam 6
    rw [Fin.sum_univ_eight] at hsum
    rw [cubeRestrict_eq_solCoord_e2 P 6 0 3 (by decide), cubeRestrict_eq_solCoord_e2 P 6 1 6 (by decide),
      cubeRestrict_eq_solCoord_e2 P 6 2 8 (by decide), cubeRestrict_eq_solCoord_e2 P 6 3 10 (by decide),
      cubeRestrict_eq_solCoord_e2 P 6 4 11 (by decide), cubeRestrict_eq_solCoord_e2 P 6 5 13 (by decide),
      cubeRestrict_eq_solCoord_e2 P 6 6 14 (by decide), cubeRestrict_eq_solCoord_e2 P 6 7 15 (by decide)] at hsum
    have h3 := hV_init 3 (by decide) (by decide) (by decide)
    have h6 := hV_init 6 (by decide) (by decide) (by decide)
    have h8 := hV_init 8 (by decide) (by decide) (by decide)
    have h10 := hV_init 10 (by decide) (by decide) (by decide)
    dsimp only [V] at h3 h6 h8 h10 hV_11 hV_13 ⊢
    rw [h3, h6, h8, h10, hV_11, hV_13] at hsum
    linear_combination hsum
  have hV_c7 : gradP P 7 6 * V (solCoord P 14) + gradP P 7 7 * V (solCoord P 15) = 0 := by
    have hsum := vfield_cube_sum_eq_zero hMA hGA 2 5 lam 7
    rw [Fin.sum_univ_eight] at hsum
    rw [cubeRestrict_eq_solCoord_e2 P 7 0 4 (by decide), cubeRestrict_eq_solCoord_e2 P 7 1 7 (by decide),
      cubeRestrict_eq_solCoord_e2 P 7 2 9 (by decide), cubeRestrict_eq_solCoord_e2 P 7 3 10 (by decide),
      cubeRestrict_eq_solCoord_e2 P 7 4 12 (by decide), cubeRestrict_eq_solCoord_e2 P 7 5 13 (by decide),
      cubeRestrict_eq_solCoord_e2 P 7 6 14 (by decide), cubeRestrict_eq_solCoord_e2 P 7 7 15 (by decide)] at hsum
    have h4 := hV_init 4 (by decide) (by decide) (by decide)
    have h7 := hV_init 7 (by decide) (by decide) (by decide)
    have h9 := hV_init 9 (by decide) (by decide) (by decide)
    have h10 := hV_init 10 (by decide) (by decide) (by decide)
    dsimp only [V] at h4 h7 h9 h10 hV_12 hV_13 ⊢
    rw [h4, h7, h9, h10, hV_12, hV_13] at hsum
    linear_combination hsum
  have h67_eq : gradP P 6 6 * gradP P 7 7 = gradP P 7 6 * gradP P 6 7 := by
    have hfac : V (solCoord P 14) * (gradP P 6 6 * gradP P 7 7 - gradP P 7 6 * gradP P 6 7) = 0 := by
      linear_combination gradP P 7 7 * hV_c6 - gradP P 6 7 * hV_c7
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hV_14_ne)
  -- Now apply `∂_8` (`x23`) to `cube 0`, `cube 6`, `cube 7`!
  have h8_c0 : gradP P 0 6 + gradP P 0 7 * pderivFrac 8 (solCoord P 11) = 0 := by
    have hsum := pderivFrac_cube_sum_eq_zero hMA hGA 0 8
    rw [Fin.sum_univ_eight] at hsum
    rw [cubeRestrict_eq_solCoord_e2 P 0 0 0 (by decide), cubeRestrict_eq_solCoord_e2 P 0 1 1 (by decide),
      cubeRestrict_eq_solCoord_e2 P 0 2 2 (by decide), cubeRestrict_eq_solCoord_e2 P 0 3 3 (by decide),
      cubeRestrict_eq_solCoord_e2 P 0 4 5 (by decide), cubeRestrict_eq_solCoord_e2 P 0 5 6 (by decide),
      cubeRestrict_eq_solCoord_e2 P 0 6 8 (by decide), cubeRestrict_eq_solCoord_e2 P 0 7 11 (by decide)] at hsum
    rw [(pderivFrac_init_e2 8 0 (by decide)).trans (if_neg (by decide)),
      (pderivFrac_init_e2 8 1 (by decide)).trans (if_neg (by decide)),
      (pderivFrac_init_e2 8 2 (by decide)).trans (if_neg (by decide)),
      (pderivFrac_init_e2 8 3 (by decide)).trans (if_neg (by decide)),
      (pderivFrac_init_e2 8 5 (by decide)).trans (if_neg (by decide)),
      (pderivFrac_init_e2 8 6 (by decide)).trans (if_neg (by decide)),
      (pderivFrac_init_e2 8 8 (by decide)).trans (if_pos rfl)] at hsum
    linear_combination hsum
  have h8_12 : pderivFrac 8 (solCoord P 12) = 0 :=
    pderivFrac_solCoord_lower_eq_zero hreg 8 1 (by intro s hs; revert s hs; decide)
  have h8_13 : pderivFrac 8 (solCoord P 13) = 0 :=
    pderivFrac_solCoord_lower_eq_zero hreg 8 2 (by intro s hs; revert s hs; decide)
  have h8_c7 : gradP P 7 6 * pderivFrac 8 (solCoord P 14) + gradP P 7 7 * pderivFrac 8 (solCoord P 15) = 0 := by
    have hsum := pderivFrac_cube_sum_eq_zero hMA hGA 7 8
    rw [Fin.sum_univ_eight] at hsum
    rw [cubeRestrict_eq_solCoord_e2 P 7 0 4 (by decide), cubeRestrict_eq_solCoord_e2 P 7 1 7 (by decide),
      cubeRestrict_eq_solCoord_e2 P 7 2 9 (by decide), cubeRestrict_eq_solCoord_e2 P 7 3 10 (by decide),
      cubeRestrict_eq_solCoord_e2 P 7 4 12 (by decide), cubeRestrict_eq_solCoord_e2 P 7 5 13 (by decide),
      cubeRestrict_eq_solCoord_e2 P 7 6 14 (by decide), cubeRestrict_eq_solCoord_e2 P 7 7 15 (by decide)] at hsum
    rw [(pderivFrac_init_e2 8 4 (by decide)).trans (if_neg (by decide)),
      (pderivFrac_init_e2 8 7 (by decide)).trans (if_neg (by decide)),
      (pderivFrac_init_e2 8 9 (by decide)).trans (if_neg (by decide)),
      (pderivFrac_init_e2 8 10 (by decide)).trans (if_neg (by decide)), h8_12, h8_13] at hsum
    linear_combination hsum
  have h8_c6 : gradP P 6 2 + gradP P 6 4 * pderivFrac 8 (solCoord P 11) +
      gradP P 6 6 * pderivFrac 8 (solCoord P 14) + gradP P 6 7 * pderivFrac 8 (solCoord P 15) = 0 := by
    have hsum := pderivFrac_cube_sum_eq_zero hMA hGA 6 8
    rw [Fin.sum_univ_eight] at hsum
    rw [cubeRestrict_eq_solCoord_e2 P 6 0 3 (by decide), cubeRestrict_eq_solCoord_e2 P 6 1 6 (by decide),
      cubeRestrict_eq_solCoord_e2 P 6 2 8 (by decide), cubeRestrict_eq_solCoord_e2 P 6 3 10 (by decide),
      cubeRestrict_eq_solCoord_e2 P 6 4 11 (by decide), cubeRestrict_eq_solCoord_e2 P 6 5 13 (by decide),
      cubeRestrict_eq_solCoord_e2 P 6 6 14 (by decide), cubeRestrict_eq_solCoord_e2 P 6 7 15 (by decide)] at hsum
    rw [(pderivFrac_init_e2 8 3 (by decide)).trans (if_neg (by decide)),
      (pderivFrac_init_e2 8 6 (by decide)).trans (if_neg (by decide)),
      (pderivFrac_init_e2 8 8 (by decide)).trans (if_pos rfl),
      (pderivFrac_init_e2 8 10 (by decide)).trans (if_neg (by decide)), h8_13] at hsum
    linear_combination hsum
  have h62_06 : gradP P 6 2 * gradP P 0 7 = gradP P 6 4 * gradP P 0 6 := by
    have hcancel : gradP P 6 6 * pderivFrac 8 (solCoord P 14) + gradP P 6 7 * pderivFrac 8 (solCoord P 15) = 0 := by
      have hfac : gradP P 7 7 * (gradP P 6 6 * pderivFrac 8 (solCoord P 14) +
          gradP P 6 7 * pderivFrac 8 (solCoord P 15)) = 0 := by
        linear_combination gradP P 6 7 * h8_c7 + pderivFrac 8 (solCoord P 14) * h67_eq
      exact (mul_eq_zero.mp hfac).resolve_left (gradP_ne_zero hirr hMA hvars hGA 7 7)
    have h62 : gradP P 6 2 + gradP P 6 4 * pderivFrac 8 (solCoord P 11) = 0 := by
      linear_combination h8_c6 - hcancel
    linear_combination gradP P 0 7 * h62 - gradP P 6 4 * h8_c0
  have hrat6 := gradP_ratio_of_splitDet_eq hirr hMA hvars hGA (by decide) (by decide) heq 6
  have hface_eq : (fun j ↦ cubeRestrict P 6 (face12LoMap j)) = (fun j ↦ cubeRestrict P 0 (face12HiMap j)) := by
    funext j; fin_cases j <;> exact congrArg (solCoord P) (by decide)
  rw [hface_eq] at hrat6
  have hzero0 : aeval (cubeRestrict P 0) (pderiv 6 P * rename face12HiMap dΦ - pderiv 7 P * rename face12HiMap nΦ) = 0 := by
    simp only [map_sub, map_mul, aeval_rename]
    change gradP P 0 6 * aeval (fun j ↦ cubeRestrict P 0 (face12HiMap j)) dΦ -
      gradP P 0 7 * aeval (fun j ↦ cubeRestrict P 0 (face12HiMap j)) nΦ = 0
    have hfac : gradP P 6 4 * (gradP P 0 6 * aeval (fun j ↦ cubeRestrict P 0 (face12HiMap j)) dΦ -
        gradP P 0 7 * aeval (fun j ↦ cubeRestrict P 0 (face12HiMap j)) nΦ) = 0 := by
      linear_combination gradP P 0 7 * hrat6 - aeval (fun j ↦ cubeRestrict P 0 (face12HiMap j)) dΦ * h62_06
    exact (mul_eq_zero.mp hfac).resolve_left (gradP_ne_zero hirr hMA hvars hGA 6 4)
  exact dvd_of_aeval_cubeRestrict_lower_zero hirr hMA (by rw [hvars]; exact mem_univ 7) hreg 0 hzero0

/-- **Orbit 2 Step 1**: `EscapeE2_12_14 P` (`D_1/D_4 = nΦ/dΦ` on `face12Lo`) forces the exact same
ratio on the opposite face `face12Hi`: `P ∣ (pderiv 5 P * rename face12HiMap dΦ - pderiv 7 P * rename face12HiMap nΦ)`. -/
theorem escapeE2_12_14_opp_dvd [Infinite K]
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {nΦ dΦ : MvPolynomial (Fin 4) K} (hd0 : dΦ ≠ 0)
    (heq : splitDet P 1 * rename face12LoMap dΦ = splitDet P 4 * rename face12LoMap nΦ) :
    P ∣ (pderiv 5 P * rename face12HiMap dΦ - pderiv 7 P * rename face12HiMap nΦ) := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  have hd_lo0 : aeval (fun j ↦ cubeRestrict P 0 (face12LoMap j)) dΦ ≠ 0 :=
    aeval_cube_lo_ne_zero hirr hMA hvars hreg 0 (by decide) (by decide) hd0
  let lam : RatF (Fin 11) K :=
    aeval (fun j ↦ cubeRestrict P 0 (face12LoMap j)) nΦ /
      aeval (fun j ↦ cubeRestrict P 0 (face12LoMap j)) dΦ
  let V : RatF (Fin 11) K → RatF (Fin 11) K := fun f ↦ pderivFrac 1 f - lam * pderivFrac 5 f
  have hV_init : ∀ v : Fin 16, v.val < 11 → v.val ≠ 1 → v.val ≠ 5 → V (solCoord P v) = 0 := by
    intro v hv h1 h5; dsimp only [V]
    rw [pderivFrac_init_e2 1 v hv, pderivFrac_init_e2 5 v hv]; simp [h1, h5]
  have hV_1 : V (solCoord P 1) = 1 := by
    dsimp only [V]; rw [pderivFrac_init_e2 1 1 (by decide), pderivFrac_init_e2 5 1 (by decide)]; simp
  have hV_5 : V (solCoord P 5) = -lam := by
    dsimp only [V]; rw [pderivFrac_init_e2 1 5 (by decide), pderivFrac_init_e2 5 5 (by decide)]; simp
  have hV_11 : V (solCoord P 11) = 0 := by
    have hsum := vfield_cube_sum_eq_zero hMA hGA 1 5 lam 0
    rw [Fin.sum_univ_eight] at hsum
    rw [cubeRestrict_eq_solCoord_e2 P 0 0 0 (by decide), cubeRestrict_eq_solCoord_e2 P 0 1 1 (by decide),
      cubeRestrict_eq_solCoord_e2 P 0 2 2 (by decide), cubeRestrict_eq_solCoord_e2 P 0 3 3 (by decide),
      cubeRestrict_eq_solCoord_e2 P 0 4 5 (by decide), cubeRestrict_eq_solCoord_e2 P 0 5 6 (by decide),
      cubeRestrict_eq_solCoord_e2 P 0 6 8 (by decide), cubeRestrict_eq_solCoord_e2 P 0 7 11 (by decide)] at hsum
    have h0' : gradP P 0 1 * 1 + gradP P 0 4 * (-lam) + gradP P 0 7 * V (solCoord P 11) = 0 := by
      have h0 := hV_init 0 (by decide) (by decide) (by decide)
      have h2 := hV_init 2 (by decide) (by decide) (by decide)
      have h3 := hV_init 3 (by decide) (by decide) (by decide)
      have h6 := hV_init 6 (by decide) (by decide) (by decide)
      have h8 := hV_init 8 (by decide) (by decide) (by decide)
      dsimp only [V] at h0 h2 h3 h6 h8 hV_1 hV_5 ⊢
      rw [h0, hV_1, h2, h3, hV_5, h6, h8] at hsum
      linear_combination hsum
    have hrat := gradP_ratio_of_splitDet_eq hirr hMA hvars hGA (by decide) (by decide) heq 0
    have hcancel : gradP P 0 1 * 1 + gradP P 0 4 * (-lam) = 0 := by
      dsimp only [lam]; field_simp [hd_lo0]; linear_combination hrat
    rw [hcancel, zero_add] at h0'
    exact (mul_eq_zero.mp h0').resolve_left (gradP_ne_zero hirr hMA hvars hGA 0 7)
  have hV_12 : V (solCoord P 12) = 0 := by
    have hsum := vfield_cube_sum_eq_zero hMA hGA 1 5 lam 1
    rw [Fin.sum_univ_eight] at hsum
    rw [cubeRestrict_eq_solCoord_e2 P 1 0 0 (by decide), cubeRestrict_eq_solCoord_e2 P 1 1 1 (by decide),
      cubeRestrict_eq_solCoord_e2 P 1 2 2 (by decide), cubeRestrict_eq_solCoord_e2 P 1 3 4 (by decide),
      cubeRestrict_eq_solCoord_e2 P 1 4 5 (by decide), cubeRestrict_eq_solCoord_e2 P 1 5 7 (by decide),
      cubeRestrict_eq_solCoord_e2 P 1 6 9 (by decide), cubeRestrict_eq_solCoord_e2 P 1 7 12 (by decide)] at hsum
    have h0' : gradP P 1 1 * 1 + gradP P 1 4 * (-lam) + gradP P 1 7 * V (solCoord P 12) = 0 := by
      have h0 := hV_init 0 (by decide) (by decide) (by decide)
      have h2 := hV_init 2 (by decide) (by decide) (by decide)
      have h4 := hV_init 4 (by decide) (by decide) (by decide)
      have h7 := hV_init 7 (by decide) (by decide) (by decide)
      have h9 := hV_init 9 (by decide) (by decide) (by decide)
      dsimp only [V] at h0 h2 h4 h7 h9 hV_1 hV_5 ⊢
      rw [h0, hV_1, h2, h4, hV_5, h7, h9] at hsum
      linear_combination hsum
    have hlo01 : (fun j ↦ cubeRestrict P 1 (face12LoMap j)) = (fun j ↦ cubeRestrict P 0 (face12LoMap j)) := by
      funext j; fin_cases j <;> exact congrArg (solCoord P) (by decide)
    have hrat := gradP_ratio_of_splitDet_eq hirr hMA hvars hGA (by decide) (by decide) heq 1
    rw [hlo01] at hrat
    have hcancel : gradP P 1 1 * 1 + gradP P 1 4 * (-lam) = 0 := by
      dsimp only [lam]; field_simp [hd_lo0]; linear_combination hrat
    rw [hcancel, zero_add] at h0'
    exact (mul_eq_zero.mp h0').resolve_left (gradP_ne_zero hirr hMA hvars hGA 1 7)
  have hV_14 : V (solCoord P 14) = 0 := by
    have h1_14 : pderivFrac 1 (solCoord P 14) = 0 :=
      pderivFrac_solCoord_lower_eq_zero hreg 1 3 (by intro s hs; revert s hs; decide)
    have h5_14 : pderivFrac 5 (solCoord P 14) = 0 :=
      pderivFrac_solCoord_lower_eq_zero hreg 5 3 (by intro s hs; revert s hs; decide)
    dsimp only [V]; rw [h1_14, h5_14]; ring
  have hV_13_ne : V (solCoord P 13) ≠ 0 := by
    have h5_13 : pderivFrac 5 (solCoord P 13) = 0 :=
      pderivFrac_solCoord_lower_eq_zero hreg 5 2 (by intro s hs; revert s hs; decide)
    dsimp only [V]; rw [h5_13, mul_zero, sub_zero]
    exact pderivFrac_solCoord_lower_ne_zero hirr hMA hvars hreg 2 (s := 1) (by decide)
  have hV_c6 : gradP P 6 5 * V (solCoord P 13) + gradP P 6 7 * V (solCoord P 15) = 0 := by
    have hsum := vfield_cube_sum_eq_zero hMA hGA 1 5 lam 6
    rw [Fin.sum_univ_eight] at hsum
    rw [cubeRestrict_eq_solCoord_e2 P 6 0 3 (by decide), cubeRestrict_eq_solCoord_e2 P 6 1 6 (by decide),
      cubeRestrict_eq_solCoord_e2 P 6 2 8 (by decide), cubeRestrict_eq_solCoord_e2 P 6 3 10 (by decide),
      cubeRestrict_eq_solCoord_e2 P 6 4 11 (by decide), cubeRestrict_eq_solCoord_e2 P 6 5 13 (by decide),
      cubeRestrict_eq_solCoord_e2 P 6 6 14 (by decide), cubeRestrict_eq_solCoord_e2 P 6 7 15 (by decide)] at hsum
    have h3 := hV_init 3 (by decide) (by decide) (by decide)
    have h6 := hV_init 6 (by decide) (by decide) (by decide)
    have h8 := hV_init 8 (by decide) (by decide) (by decide)
    have h10 := hV_init 10 (by decide) (by decide) (by decide)
    dsimp only [V] at h3 h6 h8 h10 hV_11 hV_14 ⊢
    rw [h3, h6, h8, h10, hV_11, hV_14] at hsum
    linear_combination hsum
  have hV_c7 : gradP P 7 5 * V (solCoord P 13) + gradP P 7 7 * V (solCoord P 15) = 0 := by
    have hsum := vfield_cube_sum_eq_zero hMA hGA 1 5 lam 7
    rw [Fin.sum_univ_eight] at hsum
    rw [cubeRestrict_eq_solCoord_e2 P 7 0 4 (by decide), cubeRestrict_eq_solCoord_e2 P 7 1 7 (by decide),
      cubeRestrict_eq_solCoord_e2 P 7 2 9 (by decide), cubeRestrict_eq_solCoord_e2 P 7 3 10 (by decide),
      cubeRestrict_eq_solCoord_e2 P 7 4 12 (by decide), cubeRestrict_eq_solCoord_e2 P 7 5 13 (by decide),
      cubeRestrict_eq_solCoord_e2 P 7 6 14 (by decide), cubeRestrict_eq_solCoord_e2 P 7 7 15 (by decide)] at hsum
    have h4 := hV_init 4 (by decide) (by decide) (by decide)
    have h7 := hV_init 7 (by decide) (by decide) (by decide)
    have h9 := hV_init 9 (by decide) (by decide) (by decide)
    have h10 := hV_init 10 (by decide) (by decide) (by decide)
    dsimp only [V] at h4 h7 h9 h10 hV_12 hV_14 ⊢
    rw [h4, h7, h9, h10, hV_12, hV_14] at hsum
    linear_combination hsum
  have h67_eq : gradP P 6 5 * gradP P 7 7 = gradP P 7 5 * gradP P 6 7 := by
    have hfac : V (solCoord P 13) * (gradP P 6 5 * gradP P 7 7 - gradP P 7 5 * gradP P 6 7) = 0 := by
      linear_combination gradP P 7 7 * hV_c6 - gradP P 6 7 * hV_c7
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hV_13_ne)
  -- Apply `∂_6` (`x13`) to `cube 0`, `cube 6`, `cube 7`!
  have h6_c0 : gradP P 0 5 + gradP P 0 7 * pderivFrac 6 (solCoord P 11) = 0 := by
    have hsum := pderivFrac_cube_sum_eq_zero hMA hGA 0 6
    rw [Fin.sum_univ_eight] at hsum
    rw [cubeRestrict_eq_solCoord_e2 P 0 0 0 (by decide), cubeRestrict_eq_solCoord_e2 P 0 1 1 (by decide),
      cubeRestrict_eq_solCoord_e2 P 0 2 2 (by decide), cubeRestrict_eq_solCoord_e2 P 0 3 3 (by decide),
      cubeRestrict_eq_solCoord_e2 P 0 4 5 (by decide), cubeRestrict_eq_solCoord_e2 P 0 5 6 (by decide),
      cubeRestrict_eq_solCoord_e2 P 0 6 8 (by decide), cubeRestrict_eq_solCoord_e2 P 0 7 11 (by decide)] at hsum
    rw [(pderivFrac_init_e2 6 0 (by decide)).trans (if_neg (by decide)),
      (pderivFrac_init_e2 6 1 (by decide)).trans (if_neg (by decide)),
      (pderivFrac_init_e2 6 2 (by decide)).trans (if_neg (by decide)),
      (pderivFrac_init_e2 6 3 (by decide)).trans (if_neg (by decide)),
      (pderivFrac_init_e2 6 5 (by decide)).trans (if_neg (by decide)),
      (pderivFrac_init_e2 6 6 (by decide)).trans (if_pos rfl),
      (pderivFrac_init_e2 6 8 (by decide)).trans (if_neg (by decide))] at hsum
    linear_combination hsum
  have h6_12 : pderivFrac 6 (solCoord P 12) = 0 :=
    pderivFrac_solCoord_lower_eq_zero hreg 6 1 (by intro s hs; revert s hs; decide)
  have h6_14 : pderivFrac 6 (solCoord P 14) = 0 :=
    pderivFrac_solCoord_lower_eq_zero hreg 6 3 (by intro s hs; revert s hs; decide)
  have h6_c7 : gradP P 7 5 * pderivFrac 6 (solCoord P 13) + gradP P 7 7 * pderivFrac 6 (solCoord P 15) = 0 := by
    have hsum := pderivFrac_cube_sum_eq_zero hMA hGA 7 6
    rw [Fin.sum_univ_eight] at hsum
    rw [cubeRestrict_eq_solCoord_e2 P 7 0 4 (by decide), cubeRestrict_eq_solCoord_e2 P 7 1 7 (by decide),
      cubeRestrict_eq_solCoord_e2 P 7 2 9 (by decide), cubeRestrict_eq_solCoord_e2 P 7 3 10 (by decide),
      cubeRestrict_eq_solCoord_e2 P 7 4 12 (by decide), cubeRestrict_eq_solCoord_e2 P 7 5 13 (by decide),
      cubeRestrict_eq_solCoord_e2 P 7 6 14 (by decide), cubeRestrict_eq_solCoord_e2 P 7 7 15 (by decide)] at hsum
    rw [(pderivFrac_init_e2 6 4 (by decide)).trans (if_neg (by decide)),
      (pderivFrac_init_e2 6 7 (by decide)).trans (if_neg (by decide)),
      (pderivFrac_init_e2 6 9 (by decide)).trans (if_neg (by decide)),
      (pderivFrac_init_e2 6 10 (by decide)).trans (if_neg (by decide)), h6_12, h6_14] at hsum
    linear_combination hsum
  have h6_c6 : gradP P 6 1 + gradP P 6 4 * pderivFrac 6 (solCoord P 11) +
      gradP P 6 5 * pderivFrac 6 (solCoord P 13) + gradP P 6 7 * pderivFrac 6 (solCoord P 15) = 0 := by
    have hsum := pderivFrac_cube_sum_eq_zero hMA hGA 6 6
    rw [Fin.sum_univ_eight] at hsum
    rw [cubeRestrict_eq_solCoord_e2 P 6 0 3 (by decide), cubeRestrict_eq_solCoord_e2 P 6 1 6 (by decide),
      cubeRestrict_eq_solCoord_e2 P 6 2 8 (by decide), cubeRestrict_eq_solCoord_e2 P 6 3 10 (by decide),
      cubeRestrict_eq_solCoord_e2 P 6 4 11 (by decide), cubeRestrict_eq_solCoord_e2 P 6 5 13 (by decide),
      cubeRestrict_eq_solCoord_e2 P 6 6 14 (by decide), cubeRestrict_eq_solCoord_e2 P 6 7 15 (by decide)] at hsum
    rw [(pderivFrac_init_e2 6 3 (by decide)).trans (if_neg (by decide)),
      (pderivFrac_init_e2 6 6 (by decide)).trans (if_pos rfl),
      (pderivFrac_init_e2 6 8 (by decide)).trans (if_neg (by decide)),
      (pderivFrac_init_e2 6 10 (by decide)).trans (if_neg (by decide)), h6_14] at hsum
    linear_combination hsum
  have h61_05 : gradP P 6 1 * gradP P 0 7 = gradP P 6 4 * gradP P 0 5 := by
    have hcancel : gradP P 6 5 * pderivFrac 6 (solCoord P 13) + gradP P 6 7 * pderivFrac 6 (solCoord P 15) = 0 := by
      have hfac : gradP P 7 7 * (gradP P 6 5 * pderivFrac 6 (solCoord P 13) +
          gradP P 6 7 * pderivFrac 6 (solCoord P 15)) = 0 := by
        linear_combination gradP P 6 7 * h6_c7 + pderivFrac 6 (solCoord P 13) * h67_eq
      exact (mul_eq_zero.mp hfac).resolve_left (gradP_ne_zero hirr hMA hvars hGA 7 7)
    have h61 : gradP P 6 1 + gradP P 6 4 * pderivFrac 6 (solCoord P 11) = 0 := by
      linear_combination h6_c6 - hcancel
    linear_combination gradP P 0 7 * h61 - gradP P 6 4 * h6_c0
  have hrat6 := gradP_ratio_of_splitDet_eq hirr hMA hvars hGA (by decide) (by decide) heq 6
  have hface_eq : (fun j ↦ cubeRestrict P 6 (face12LoMap j)) = (fun j ↦ cubeRestrict P 0 (face12HiMap j)) := by
    funext j; fin_cases j <;> exact congrArg (solCoord P) (by decide)
  rw [hface_eq] at hrat6
  have hzero0 : aeval (cubeRestrict P 0) (pderiv 5 P * rename face12HiMap dΦ - pderiv 7 P * rename face12HiMap nΦ) = 0 := by
    simp only [map_sub, map_mul, aeval_rename]
    change gradP P 0 5 * aeval (fun j ↦ cubeRestrict P 0 (face12HiMap j)) dΦ -
      gradP P 0 7 * aeval (fun j ↦ cubeRestrict P 0 (face12HiMap j)) nΦ = 0
    have hfac : gradP P 6 4 * (gradP P 0 5 * aeval (fun j ↦ cubeRestrict P 0 (face12HiMap j)) dΦ -
        gradP P 0 7 * aeval (fun j ↦ cubeRestrict P 0 (face12HiMap j)) nΦ) = 0 := by
      linear_combination gradP P 0 7 * hrat6 - aeval (fun j ↦ cubeRestrict P 0 (face12HiMap j)) dΦ * h61_05
    exact (mul_eq_zero.mp hfac).resolve_left (gradP_ne_zero hirr hMA hvars hGA 6 4)
  exact dvd_of_aeval_cubeRestrict_lower_zero hirr hMA (by rw [hvars]; exact mem_univ 7) hreg 0 hzero0

/-- **Orbit 3 Step 1**: `EscapeE2_13_35 P` (`D_3/D_5 = nΦ/dΦ` on `face13Lo`) forces the exact same
ratio on the opposite face `face13Hi`: `P ∣ (pderiv 6 P * rename face13HiMap dΦ - pderiv 7 P * rename face13HiMap nΦ)`. -/
theorem escapeE2_13_35_opp_dvd [Infinite K]
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {nΦ dΦ : MvPolynomial (Fin 4) K} (hd0 : dΦ ≠ 0)
    (heq : splitDet P 3 * rename face13LoMap dΦ = splitDet P 5 * rename face13LoMap nΦ) :
    P ∣ (pderiv 6 P * rename face13HiMap dΦ - pderiv 7 P * rename face13HiMap nΦ) := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  have hd_lo1 : aeval (fun j ↦ cubeRestrict P 1 (face13LoMap j)) dΦ ≠ 0 :=
    aeval_cube_lo_ne_zero hirr hMA hvars hreg 1 (by decide) (by decide) hd0
  let lam : RatF (Fin 11) K :=
    aeval (fun j ↦ cubeRestrict P 1 (face13LoMap j)) nΦ /
      aeval (fun j ↦ cubeRestrict P 1 (face13LoMap j)) dΦ
  let V : RatF (Fin 11) K → RatF (Fin 11) K := fun f ↦ pderivFrac 4 f - lam * pderivFrac 7 f
  have hV_init : ∀ v : Fin 16, v.val < 11 → v.val ≠ 4 → v.val ≠ 7 → V (solCoord P v) = 0 := by
    intro v hv h4 h7; dsimp only [V]
    rw [pderivFrac_init_e2 4 v hv, pderivFrac_init_e2 7 v hv]; simp [h4, h7]
  have hV_4 : V (solCoord P 4) = 1 := by
    dsimp only [V]; rw [pderivFrac_init_e2 4 4 (by decide), pderivFrac_init_e2 7 4 (by decide)]; simp
  have hV_7 : V (solCoord P 7) = -lam := by
    dsimp only [V]; rw [pderivFrac_init_e2 4 7 (by decide), pderivFrac_init_e2 7 7 (by decide)]; simp
  have hV_11 : V (solCoord P 11) = 0 := by
    have h4_11 : pderivFrac 4 (solCoord P 11) = 0 :=
      pderivFrac_solCoord_lower_eq_zero hreg 4 0 (by intro s hs; revert s hs; decide)
    have h7_11 : pderivFrac 7 (solCoord P 11) = 0 :=
      pderivFrac_solCoord_lower_eq_zero hreg 7 0 (by intro s hs; revert s hs; decide)
    dsimp only [V]; rw [h4_11, h7_11]; ring
  have hV_12 : V (solCoord P 12) = 0 := by
    have hsum := vfield_cube_sum_eq_zero hMA hGA 4 7 lam 1
    rw [Fin.sum_univ_eight] at hsum
    rw [cubeRestrict_eq_solCoord_e2 P 1 0 0 (by decide), cubeRestrict_eq_solCoord_e2 P 1 1 1 (by decide),
      cubeRestrict_eq_solCoord_e2 P 1 2 2 (by decide), cubeRestrict_eq_solCoord_e2 P 1 3 4 (by decide),
      cubeRestrict_eq_solCoord_e2 P 1 4 5 (by decide), cubeRestrict_eq_solCoord_e2 P 1 5 7 (by decide),
      cubeRestrict_eq_solCoord_e2 P 1 6 9 (by decide), cubeRestrict_eq_solCoord_e2 P 1 7 12 (by decide)] at hsum
    have h0' : gradP P 1 3 * 1 + gradP P 1 5 * (-lam) + gradP P 1 7 * V (solCoord P 12) = 0 := by
      have h0 := hV_init 0 (by decide) (by decide) (by decide)
      have h1 := hV_init 1 (by decide) (by decide) (by decide)
      have h2 := hV_init 2 (by decide) (by decide) (by decide)
      have h5 := hV_init 5 (by decide) (by decide) (by decide)
      have h9 := hV_init 9 (by decide) (by decide) (by decide)
      dsimp only [V] at h0 h1 h2 h5 h9 hV_4 hV_7 ⊢
      rw [h0, h1, h2, hV_4, h5, hV_7, h9] at hsum
      linear_combination hsum
    have hrat := gradP_ratio_of_splitDet_eq hirr hMA hvars hGA (by decide) (by decide) heq 1
    have hcancel : gradP P 1 3 * 1 + gradP P 1 5 * (-lam) = 0 := by
      dsimp only [lam]; field_simp [hd_lo1]; linear_combination hrat
    rw [hcancel, zero_add] at h0'
    exact (mul_eq_zero.mp h0').resolve_left (gradP_ne_zero hirr hMA hvars hGA 1 7)
  have hV_13 : V (solCoord P 13) = 0 := by
    have hsum := vfield_cube_sum_eq_zero hMA hGA 4 7 lam 2
    rw [Fin.sum_univ_eight] at hsum
    rw [cubeRestrict_eq_solCoord_e2 P 2 0 0 (by decide), cubeRestrict_eq_solCoord_e2 P 2 1 1 (by decide),
      cubeRestrict_eq_solCoord_e2 P 2 2 3 (by decide), cubeRestrict_eq_solCoord_e2 P 2 3 4 (by decide),
      cubeRestrict_eq_solCoord_e2 P 2 4 6 (by decide), cubeRestrict_eq_solCoord_e2 P 2 5 7 (by decide),
      cubeRestrict_eq_solCoord_e2 P 2 6 10 (by decide), cubeRestrict_eq_solCoord_e2 P 2 7 13 (by decide)] at hsum
    have h0' : gradP P 2 3 * 1 + gradP P 2 5 * (-lam) + gradP P 2 7 * V (solCoord P 13) = 0 := by
      have h0 := hV_init 0 (by decide) (by decide) (by decide)
      have h1 := hV_init 1 (by decide) (by decide) (by decide)
      have h3 := hV_init 3 (by decide) (by decide) (by decide)
      have h6 := hV_init 6 (by decide) (by decide) (by decide)
      have h10 := hV_init 10 (by decide) (by decide) (by decide)
      dsimp only [V] at h0 h1 h3 h6 h10 hV_4 hV_7 ⊢
      rw [h0, h1, h3, hV_4, h6, hV_7, h10] at hsum
      linear_combination hsum
    have hlo12 : (fun j ↦ cubeRestrict P 2 (face13LoMap j)) = (fun j ↦ cubeRestrict P 1 (face13LoMap j)) := by
      funext j; fin_cases j <;> exact congrArg (solCoord P) (by decide)
    have hrat := gradP_ratio_of_splitDet_eq hirr hMA hvars hGA (by decide) (by decide) heq 2
    rw [hlo12] at hrat
    have hcancel : gradP P 2 3 * 1 + gradP P 2 5 * (-lam) = 0 := by
      dsimp only [lam]; field_simp [hd_lo1]; linear_combination hrat
    rw [hcancel, zero_add] at h0'
    exact (mul_eq_zero.mp h0').resolve_left (gradP_ne_zero hirr hMA hvars hGA 2 7)
  have hV_14_ne : V (solCoord P 14) ≠ 0 := by
    have h7_14 : pderivFrac 7 (solCoord P 14) = 0 :=
      pderivFrac_solCoord_lower_eq_zero hreg 7 3 (by intro s hs; revert s hs; decide)
    dsimp only [V]; rw [h7_14, mul_zero, sub_zero]
    exact pderivFrac_solCoord_lower_ne_zero hirr hMA hvars hreg 3 (s := 3) (by decide)
  have hV_c5 : gradP P 5 6 * V (solCoord P 14) + gradP P 5 7 * V (solCoord P 15) = 0 := by
    have hsum := vfield_cube_sum_eq_zero hMA hGA 4 7 lam 5
    rw [Fin.sum_univ_eight] at hsum
    rw [cubeRestrict_eq_solCoord_e2 P 5 0 2 (by decide), cubeRestrict_eq_solCoord_e2 P 5 1 5 (by decide),
      cubeRestrict_eq_solCoord_e2 P 5 2 8 (by decide), cubeRestrict_eq_solCoord_e2 P 5 3 9 (by decide),
      cubeRestrict_eq_solCoord_e2 P 5 4 11 (by decide), cubeRestrict_eq_solCoord_e2 P 5 5 12 (by decide),
      cubeRestrict_eq_solCoord_e2 P 5 6 14 (by decide), cubeRestrict_eq_solCoord_e2 P 5 7 15 (by decide)] at hsum
    have h2 := hV_init 2 (by decide) (by decide) (by decide)
    have h5 := hV_init 5 (by decide) (by decide) (by decide)
    have h8 := hV_init 8 (by decide) (by decide) (by decide)
    have h9 := hV_init 9 (by decide) (by decide) (by decide)
    dsimp only [V] at h2 h5 h8 h9 hV_11 hV_12 ⊢
    rw [h2, h5, h8, h9, hV_11, hV_12] at hsum
    linear_combination hsum
  have hV_c6 : gradP P 6 6 * V (solCoord P 14) + gradP P 6 7 * V (solCoord P 15) = 0 := by
    have hsum := vfield_cube_sum_eq_zero hMA hGA 4 7 lam 6
    rw [Fin.sum_univ_eight] at hsum
    rw [cubeRestrict_eq_solCoord_e2 P 6 0 3 (by decide), cubeRestrict_eq_solCoord_e2 P 6 1 6 (by decide),
      cubeRestrict_eq_solCoord_e2 P 6 2 8 (by decide), cubeRestrict_eq_solCoord_e2 P 6 3 10 (by decide),
      cubeRestrict_eq_solCoord_e2 P 6 4 11 (by decide), cubeRestrict_eq_solCoord_e2 P 6 5 13 (by decide),
      cubeRestrict_eq_solCoord_e2 P 6 6 14 (by decide), cubeRestrict_eq_solCoord_e2 P 6 7 15 (by decide)] at hsum
    have h3 := hV_init 3 (by decide) (by decide) (by decide)
    have h6 := hV_init 6 (by decide) (by decide) (by decide)
    have h8 := hV_init 8 (by decide) (by decide) (by decide)
    have h10 := hV_init 10 (by decide) (by decide) (by decide)
    dsimp only [V] at h3 h6 h8 h10 hV_11 hV_13 ⊢
    rw [h3, h6, h8, h10, hV_11, hV_13] at hsum
    linear_combination hsum
  have h56_eq : gradP P 6 6 * gradP P 5 7 = gradP P 5 6 * gradP P 6 7 := by
    have hfac : V (solCoord P 14) * (gradP P 6 6 * gradP P 5 7 - gradP P 5 6 * gradP P 6 7) = 0 := by
      linear_combination gradP P 5 7 * hV_c6 - gradP P 6 7 * hV_c5
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hV_14_ne)
  -- Apply `∂_{10}` (`x34`) to `cube 2`, `cube 5`, `cube 6`!
  have h10_c2 : gradP P 2 6 + gradP P 2 7 * pderivFrac 10 (solCoord P 13) = 0 := by
    have hsum := pderivFrac_cube_sum_eq_zero hMA hGA 2 10
    rw [Fin.sum_univ_eight] at hsum
    rw [cubeRestrict_eq_solCoord_e2 P 2 0 0 (by decide), cubeRestrict_eq_solCoord_e2 P 2 1 1 (by decide),
      cubeRestrict_eq_solCoord_e2 P 2 2 3 (by decide), cubeRestrict_eq_solCoord_e2 P 2 3 4 (by decide),
      cubeRestrict_eq_solCoord_e2 P 2 4 6 (by decide), cubeRestrict_eq_solCoord_e2 P 2 5 7 (by decide),
      cubeRestrict_eq_solCoord_e2 P 2 6 10 (by decide), cubeRestrict_eq_solCoord_e2 P 2 7 13 (by decide)] at hsum
    rw [(pderivFrac_init_e2 10 0 (by decide)).trans (if_neg (by decide)),
      (pderivFrac_init_e2 10 1 (by decide)).trans (if_neg (by decide)),
      (pderivFrac_init_e2 10 3 (by decide)).trans (if_neg (by decide)),
      (pderivFrac_init_e2 10 4 (by decide)).trans (if_neg (by decide)),
      (pderivFrac_init_e2 10 6 (by decide)).trans (if_neg (by decide)),
      (pderivFrac_init_e2 10 7 (by decide)).trans (if_neg (by decide)),
      (pderivFrac_init_e2 10 10 (by decide)).trans (if_pos rfl)] at hsum
    linear_combination hsum
  have h10_11 : pderivFrac 10 (solCoord P 11) = 0 :=
    pderivFrac_solCoord_lower_eq_zero hreg 10 0 (by intro s hs; revert s hs; decide)
  have h10_12 : pderivFrac 10 (solCoord P 12) = 0 :=
    pderivFrac_solCoord_lower_eq_zero hreg 10 1 (by intro s hs; revert s hs; decide)
  have h10_c5 : gradP P 5 6 * pderivFrac 10 (solCoord P 14) + gradP P 5 7 * pderivFrac 10 (solCoord P 15) = 0 := by
    have hsum := pderivFrac_cube_sum_eq_zero hMA hGA 5 10
    rw [Fin.sum_univ_eight] at hsum
    rw [cubeRestrict_eq_solCoord_e2 P 5 0 2 (by decide), cubeRestrict_eq_solCoord_e2 P 5 1 5 (by decide),
      cubeRestrict_eq_solCoord_e2 P 5 2 8 (by decide), cubeRestrict_eq_solCoord_e2 P 5 3 9 (by decide),
      cubeRestrict_eq_solCoord_e2 P 5 4 11 (by decide), cubeRestrict_eq_solCoord_e2 P 5 5 12 (by decide),
      cubeRestrict_eq_solCoord_e2 P 5 6 14 (by decide), cubeRestrict_eq_solCoord_e2 P 5 7 15 (by decide)] at hsum
    rw [(pderivFrac_init_e2 10 2 (by decide)).trans (if_neg (by decide)),
      (pderivFrac_init_e2 10 5 (by decide)).trans (if_neg (by decide)),
      (pderivFrac_init_e2 10 8 (by decide)).trans (if_neg (by decide)),
      (pderivFrac_init_e2 10 9 (by decide)).trans (if_neg (by decide)), h10_11, h10_12] at hsum
    linear_combination hsum
  have h10_c6 : gradP P 6 3 + gradP P 6 5 * pderivFrac 10 (solCoord P 13) +
      gradP P 6 6 * pderivFrac 10 (solCoord P 14) + gradP P 6 7 * pderivFrac 10 (solCoord P 15) = 0 := by
    have hsum := pderivFrac_cube_sum_eq_zero hMA hGA 6 10
    rw [Fin.sum_univ_eight] at hsum
    rw [cubeRestrict_eq_solCoord_e2 P 6 0 3 (by decide), cubeRestrict_eq_solCoord_e2 P 6 1 6 (by decide),
      cubeRestrict_eq_solCoord_e2 P 6 2 8 (by decide), cubeRestrict_eq_solCoord_e2 P 6 3 10 (by decide),
      cubeRestrict_eq_solCoord_e2 P 6 4 11 (by decide), cubeRestrict_eq_solCoord_e2 P 6 5 13 (by decide),
      cubeRestrict_eq_solCoord_e2 P 6 6 14 (by decide), cubeRestrict_eq_solCoord_e2 P 6 7 15 (by decide)] at hsum
    rw [(pderivFrac_init_e2 10 3 (by decide)).trans (if_neg (by decide)),
      (pderivFrac_init_e2 10 6 (by decide)).trans (if_neg (by decide)),
      (pderivFrac_init_e2 10 8 (by decide)).trans (if_neg (by decide)),
      (pderivFrac_init_e2 10 10 (by decide)).trans (if_pos rfl), h10_11] at hsum
    linear_combination hsum
  have h63_26 : gradP P 6 3 * gradP P 2 7 = gradP P 6 5 * gradP P 2 6 := by
    have hcancel : gradP P 6 6 * pderivFrac 10 (solCoord P 14) + gradP P 6 7 * pderivFrac 10 (solCoord P 15) = 0 := by
      have hfac : gradP P 5 7 * (gradP P 6 6 * pderivFrac 10 (solCoord P 14) +
          gradP P 6 7 * pderivFrac 10 (solCoord P 15)) = 0 := by
        linear_combination gradP P 6 7 * h10_c5 + pderivFrac 10 (solCoord P 14) * h56_eq
      exact (mul_eq_zero.mp hfac).resolve_left (gradP_ne_zero hirr hMA hvars hGA 5 7)
    have h63 : gradP P 6 3 + gradP P 6 5 * pderivFrac 10 (solCoord P 13) = 0 := by
      linear_combination h10_c6 - hcancel
    linear_combination gradP P 2 7 * h63 - gradP P 6 5 * h10_c2
  have hrat6 := gradP_ratio_of_splitDet_eq hirr hMA hvars hGA (by decide) (by decide) heq 6
  have hface_eq : (fun j ↦ cubeRestrict P 6 (face13LoMap j)) = (fun j ↦ cubeRestrict P 2 (face13HiMap j)) := by
    funext j; fin_cases j <;> exact congrArg (solCoord P) (by decide)
  rw [hface_eq] at hrat6
  have hzero2 : aeval (cubeRestrict P 2) (pderiv 6 P * rename face13HiMap dΦ - pderiv 7 P * rename face13HiMap nΦ) = 0 := by
    simp only [map_sub, map_mul, aeval_rename]
    change gradP P 2 6 * aeval (fun j ↦ cubeRestrict P 2 (face13HiMap j)) dΦ -
      gradP P 2 7 * aeval (fun j ↦ cubeRestrict P 2 (face13HiMap j)) nΦ = 0
    have hfac : gradP P 6 5 * (gradP P 2 6 * aeval (fun j ↦ cubeRestrict P 2 (face13HiMap j)) dΦ -
        gradP P 2 7 * aeval (fun j ↦ cubeRestrict P 2 (face13HiMap j)) nΦ) = 0 := by
      linear_combination gradP P 2 7 * hrat6 - aeval (fun j ↦ cubeRestrict P 2 (face13HiMap j)) dΦ * h63_26
    exact (mul_eq_zero.mp hfac).resolve_left (gradP_ne_zero hirr hMA hvars hGA 6 5)
  exact dvd_of_aeval_cubeRestrict_lower_zero hirr hMA (by rw [hvars]; exact mem_univ 7) hreg 2 hzero2

end

end IntegrableSystems.CubeType.O2DirectPhase3
