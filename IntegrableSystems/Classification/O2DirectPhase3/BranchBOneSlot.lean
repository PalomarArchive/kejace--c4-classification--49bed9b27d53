/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.BranchBSplit
public import IntegrableSystems.Classification.O2DirectPhase3.FaceLemmaCube

/-!
# O2 Direct-Proof Phase 3 — `BranchBOneSlot`: the one-slot regime of Branch B

Lane P14 (`docs/conjectures/o2-direct-phase3.md` §10). `BranchBOneSlotProp K` (module `BranchBSplit`)
is **proved by `OneSlotComplete.branchBOneSlot` (2026-12-01)**. Its paper proof (Theorem 10.1 of the dossier, round
`docs/research/rounds/o2-branchB-oneslot-20261129`) has two parts, and this module states them as two
exact narrower Props and proves the assembly:

* `OneSlotNormalFormProp K` (dossier §10.2–§10.7): an irreducible, full-support, multi-affine,
  generically agreeing rule without E2 escape whose split determinants `D₄, D₅, D₆` have only one-slot
  factors has a common Möbius image that is affine in the slots `4, 5, 6, 7` (`Affine4567`): the
  image is `F₁ X₇ + F₀ + γ₄ X₄ + γ₅ X₅ + γ₆ X₆` with `F₁, F₀, γ_j` free of `X₄, …, X₇`. (In the paper
  proof the multiplicative case is a binomial, which has an E2 escape; the additive case gives the
  normal form.) **Proved by `OneSlotComplete.oneSlotNormalForm` (2026-12-01).**
* `Affine4567EndProp K` (dossier §10.8): for an irreducible, full-support, multi-affine, generically
  agreeing rule without E2 escape, a common Möbius image with `Affine4567` gives a common Möbius image
  of total degree `≤ 2` (a Miwa rule `X₀X₇ − c(X₃X₄ − X₂X₅ + X₁X₆)`). **Proved in
  `OneSlotAffineEnd.affine4567End` (2026-12-01).**

Kernel-checked in this module:

* `branchBOneSlot_of_parts : OneSlotNormalFormProp K → Affine4567EndProp K → BranchBOneSlotProp K`;
* `two_path_general`: the two-path identity for any two upper cubes and any initial coordinate that
  enters each of them through one lower entry only (Lemma 10.2 of the dossier; it generalises
  `FaceLemmaAux.two_path_identity`, which compares with the upper cube `up-4` only);
* `two_path_six`: its six instances, one for each face coordinate `x₁₂, x₁₃, x₁₄, x₂₃, x₂₄, x₃₄`
  (coordinates `5, …, 10`), with the slot bookkeeping checked by `decide`. These six identities are
  the first-order input of the paper proof;
* `splitDet_of_affine4567`, `notMem_vars_pderiv_of_affine4567`: for an `Affine4567` rule,
  `D_j = ∂₇Q · ∂_jQ` (`j = 4, 5, 6`) and the coefficients `∂_jQ` are free of `X₄, …, X₇`;
  `escapeE2_of_splitDet_two_eq`: `D₂ = c · D₄` is an E2 escape (the end of case (A0) of the proof).

Neither Prop uses `NoE3Factor`, `NoE3All` or `FaceSupportedSplitDets`: the paper proof does not need
them.

Dependency discipline: ZERO import of `CubeTypeO2MainProof*`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob*`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open O2MainConditional O2Thm5Statement O2ListLevelTwist ParityPencil FirstOrderStarCycle

noncomputable section

variable {K : Type*} [Field K]

/-! ## §1. The two-path identities for all six face coordinates -/

/-- **The two-path identity** for the upper cubes `i₁, i₂`, their lower entries `k₁, k₂` (slots
`4 + k₁`, `4 + k₂`) and the initial coordinate `ξ`:

    D_{4+k₁}(u_{i₁}) · (A(u_{i₂}) A_{ℓ₂})² · W_{ℓ₁} = D_{4+k₂}(u_{i₂}) · (A(u_{i₁}) A_{ℓ₁})² · W_{ℓ₂},

with `ℓ_n = upperLow i_n k_n` the lower cube whose solved vertex is that entry and
`W_ℓ = lowerW ξ ℓ` its Wronskian in `ξ`. -/
def TwoPathAt (P : MvPolynomial (Fin 8) K) (i₁ i₂ : Fin 4) (k₁ k₂ : Fin 3) (ξ : Fin 11) : Prop :=
  aeval (cubeRestrict P ⟨4 + i₁.val, by omega⟩) (splitDet P ⟨4 + k₁.val, by omega⟩) *
      (gradP P ⟨4 + i₂.val, by omega⟩ 7 * toRat (lowerA (evalP P) (upperLow i₂ k₂))) ^ 2 *
        toRat (lowerW (evalP P) ξ (upperLow i₁ k₁)) =
    aeval (cubeRestrict P ⟨4 + i₂.val, by omega⟩) (splitDet P ⟨4 + k₂.val, by omega⟩) *
      (gradP P ⟨4 + i₁.val, by omega⟩ 7 * toRat (lowerA (evalP P) (upperLow i₁ k₁))) ^ 2 *
        toRat (lowerW (evalP P) ξ (upperLow i₂ k₂))

/-- **The two-path identity in general form** (dossier Lemma 10.2): if the initial coordinate `ξ`
enters the upper cube `i₁` only through its lower entry `k₁` and the upper cube `i₂` only through its
lower entry `k₂`, then differentiating the vanishing of `P` on both cubes in `ξ` and eliminating the
derivative of the top vertex gives `TwoPathAt P i₁ i₂ k₁ k₂ ξ`. -/
theorem two_path_general [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hGA : GenericAgree (evalP P)) (i₁ i₂ : Fin 4) (k₁ k₂ : Fin 3) (ξ : Fin 11)
    (hraw₁ : ∀ s, upperRaw i₁ s ≠ ξ)
    (hlow₁ : ∀ k, k ≠ k₁ → ∀ s : Fin 8, s ≠ 7 → faceMap (upperLow i₁ k) s ≠ ξ)
    (hraw₂ : ∀ s, upperRaw i₂ s ≠ ξ)
    (hlow₂ : ∀ k, k ≠ k₂ → ∀ s : Fin 8, s ≠ 7 → faceMap (upperLow i₂ k) s ≠ ξ) :
    TwoPathAt P i₁ i₂ k₁ k₂ ξ := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  have e1 := FaceLemmaAux.upper_deriv_eq hMA hGA i₁ ξ k₁ hraw₁ hlow₁
  have e2 := FaceLemmaAux.upper_deriv_eq hMA hGA i₂ ξ k₂ hraw₂ hlow₂
  rw [pderivFrac_solCoord_lower hreg ξ] at e1 e2
  have hk : ∀ k : Fin 3, (⟨4 + k.val, by omega⟩ : Fin 8) ≠ 7 := fun k h ↦ by
    have := congrArg Fin.val h
    simp at this
    omega
  unfold TwoPathAt
  rw [aeval_splitDet_eq_gradP_mul hMA hGA _ (hk k₁), aeval_splitDet_eq_gradP_mul hMA hGA _ (hk k₂)]
  have hA1 : toRat (lowerA (evalP P) (upperLow i₁ k₁)) ≠ 0 :=
    toRat_ne_zero_iff.mpr (lowerA_ne_zero_of_reg hreg _)
  have hA2 : toRat (lowerA (evalP P) (upperLow i₂ k₂)) ≠ 0 :=
    toRat_ne_zero_iff.mpr (lowerA_ne_zero_of_reg hreg _)
  generalize gradP P ⟨4 + i₁.val, by omega⟩ ⟨4 + k₁.val, by omega⟩ = g1k at e1 ⊢
  generalize gradP P ⟨4 + i₁.val, by omega⟩ 7 = g17 at e1 ⊢
  generalize gradP P ⟨4 + i₂.val, by omega⟩ ⟨4 + k₂.val, by omega⟩ = g2k at e2 ⊢
  generalize gradP P ⟨4 + i₂.val, by omega⟩ 7 = g27 at e2 ⊢
  generalize pderivFrac ξ (solCoord P 15) = dT at e1 e2
  generalize toRat (lowerW (evalP P) ξ (upperLow i₁ k₁)) = W1 at e1 ⊢
  generalize toRat (lowerW (evalP P) ξ (upperLow i₂ k₂)) = W2 at e2 ⊢
  generalize toRat (lowerA (evalP P) (upperLow i₁ k₁)) = A1 at e1 hA1 ⊢
  generalize toRat (lowerA (evalP P) (upperLow i₂ k₂)) = A2 at e2 hA2 ⊢
  have e1' : g1k * (-W1) + g17 * dT * A1 ^ 2 = 0 := by
    have := congrArg (· * A1 ^ 2) e1
    simp only [zero_mul, add_mul] at this
    rw [mul_assoc g1k, div_mul_cancel₀ _ (pow_ne_zero 2 hA1)] at this
    linear_combination this
  have e2' : g2k * (-W2) + g27 * dT * A2 ^ 2 = 0 := by
    have := congrArg (· * A2 ^ 2) e2
    simp only [zero_mul, add_mul] at this
    rw [mul_assoc g2k, div_mul_cancel₀ _ (pow_ne_zero 2 hA2)] at this
    linear_combination this
  linear_combination (-(g17 * g27 ^ 2 * A2 ^ 2)) * e1' + (g27 * g17 ^ 2 * A1 ^ 2) * e2'

/-- **The six two-path identities** (dossier Lemma 10.2), one for each face coordinate. With the
upper cubes `u₁, …, u₄ = 0, …, 3`, the lower cubes `123, 124, 134, 234 = 0, …, 3` and the initial
coordinates `x₁₂, x₁₃, x₁₄, x₂₃, x₂₄, x₃₄ = 5, …, 10`:

* `x₁₂`: `u₃` (slot 4, cube `123`) against `u₄` (slot 4, cube `124`);
* `x₁₃`: `u₂` (slot 4, cube `123`) against `u₄` (slot 5, cube `134`);
* `x₁₄`: `u₂` (slot 5, cube `124`) against `u₃` (slot 5, cube `134`);
* `x₂₃`: `u₁` (slot 4, cube `123`) against `u₄` (slot 6, cube `234`);
* `x₂₄`: `u₁` (slot 5, cube `124`) against `u₃` (slot 6, cube `234`);
* `x₃₄`: `u₁` (slot 6, cube `134`) against `u₂` (slot 6, cube `234`). -/
theorem two_path_six [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hGA : GenericAgree (evalP P)) :
    TwoPathAt P 2 3 0 0 5 ∧ TwoPathAt P 1 3 0 1 6 ∧ TwoPathAt P 1 2 1 1 7 ∧
      TwoPathAt P 0 3 0 2 8 ∧ TwoPathAt P 0 2 1 2 9 ∧ TwoPathAt P 0 1 2 2 10 :=
  ⟨two_path_general hMA hGA 2 3 0 0 5 (by decide) (by decide) (by decide) (by decide),
    two_path_general hMA hGA 1 3 0 1 6 (by decide) (by decide) (by decide) (by decide),
    two_path_general hMA hGA 1 2 1 1 7 (by decide) (by decide) (by decide) (by decide),
    two_path_general hMA hGA 0 3 0 2 8 (by decide) (by decide) (by decide) (by decide),
    two_path_general hMA hGA 0 2 1 2 9 (by decide) (by decide) (by decide) (by decide),
    two_path_general hMA hGA 0 1 2 2 10 (by decide) (by decide) (by decide) (by decide)⟩

/-! ## §2. The two exact Props and the assembly -/

/-- **Affine in the slots `4, 5, 6, 7`**: no monomial of `Q` contains two of `X₄, X₅, X₆, X₇`. For a
multi-affine `Q` this says `Q = F₁ X₇ + F₀ + γ₄ X₄ + γ₅ X₅ + γ₆ X₆` with `F₁, F₀, γ_j` polynomials in
`X₀, …, X₃`. -/
def Affine4567 (Q : MvPolynomial (Fin 8) K) : Prop :=
  ∀ j k : Fin 8, 4 ≤ j → 4 ≤ k → j ≠ k → pderiv j (pderiv k Q) = 0

/-- For a multi-affine rule that is affine in the slots `4, 5, 6, 7`, the split determinant is a
product: `D_j = F₁ · γ_j` (`j = 4, 5, 6`), with `F₁ = ∂₇Q` and `γ_j = ∂_jQ`. -/
theorem splitDet_of_affine4567 {Q : MvPolynomial (Fin 8) K} (hMA : PolyMA Q) (hA : Affine4567 Q)
    {j : Fin 8} (hj4 : 4 ≤ j) (hj7 : j ≠ 7) : splitDet Q j = pderiv 7 Q * pderiv j Q := by
  rw [splitDet_eq_pderiv_mul hMA hj7, hA j 7 hj4 (by decide) hj7, mul_zero, sub_zero]

/-- For a multi-affine rule that is affine in the slots `4, 5, 6, 7`, the coefficients `∂_jQ`
(`j = 4, 5, 6, 7`) are polynomials in `X₀, …, X₃`. -/
theorem notMem_vars_pderiv_of_affine4567 [CharZero K] {Q : MvPolynomial (Fin 8) K} (hMA : PolyMA Q)
    (hA : Affine4567 Q) {j k : Fin 8} (hj4 : 4 ≤ j) (hk4 : 4 ≤ k) : k ∉ (pderiv j Q).vars := by
  by_cases hkj : k = j
  · subst hkj
    exact notMem_vars_pderiv_of_deg_le_one (hMA k)
  · exact notMem_vars_of_pderiv_eq_zero (hA k j hk4 hj4 hkj)

/-- The way `¬ EscapeE2` enters the endgame (dossier §10.8, case (A0)): a rule with
`D₂ = c · D₄` has the escape `EscapeE2_12_24`. -/
theorem escapeE2_of_splitDet_two_eq {P : MvPolynomial (Fin 8) K} {c : K}
    (h : splitDet P 2 = C c * splitDet P 4) : EscapeE2 P :=
  Or.inl ⟨C c, 1, one_ne_zero, by simp [h, mul_comm]⟩

/-- **Exact obligation (one-slot regime, normal form).** A rule with the hypotheses of the one-slot
regime and no E2 escape has a common Möbius image that is affine in the slots `4, 5, 6, 7`.
Paper proof: dossier §10.2–§10.7 (the multiplicative case is a binomial and has an E2 escape; the
additive case gives the normal form after the base point is moved to `∞`). Proved by
`OneSlotComplete.oneSlotNormalForm` over an algebraically closed characteristic-zero field. -/
def OneSlotNormalFormProp (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Fin 8) K, Irreducible P → PolyMA P → P.vars = Finset.univ →
    GenericAgree (evalP P) → ¬ EscapeE2 P → OneSlotSplitDets P →
    ∃ g : K × K × K × K, gdet g ≠ 0 ∧ Affine4567 (cubePull P fun _ ↦ g)

/-- **Exact obligation (one-slot regime, endgame).** For a generically agreeing rule without E2
escape, a common Möbius image that is affine in the slots `4, 5, 6, 7` gives a common Möbius image of
total degree `≤ 2`. Paper proof: dossier §10.8 (no one-slot hypothesis is used). Proved by
`OneSlotAffineEnd.affine4567End` over an infinite characteristic-zero field. -/
def Affine4567EndProp (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Fin 8) K, Irreducible P → PolyMA P → P.vars = Finset.univ →
    GenericAgree (evalP P) → ¬ EscapeE2 P → ∀ g : K × K × K × K, gdet g ≠ 0 →
    Affine4567 (cubePull P fun _ ↦ g) →
    ∃ g' : K × K × K × K, gdet g' ≠ 0 ∧ (cubePull P fun _ ↦ g').totalDegree ≤ 2

/-- **The one-slot regime from its two parts.** The hypotheses `NoE3Factor`, `NoE3All` and
`FaceSupportedSplitDets` of `BranchBOneSlotProp` are not used. -/
theorem branchBOneSlot_of_parts (hN : OneSlotNormalFormProp K) (hE : Affine4567EndProp K) :
    BranchBOneSlotProp K := fun P hirr hMA hvars hGA hE2 _ _ _ hO ↦ by
  obtain ⟨g, hg, hA⟩ := hN P hirr hMA hvars hGA hE2 hO
  exact hE P hirr hMA hvars hGA hE2 g hg hA

end

end IntegrableSystems.CubeType.O2DirectPhase3
