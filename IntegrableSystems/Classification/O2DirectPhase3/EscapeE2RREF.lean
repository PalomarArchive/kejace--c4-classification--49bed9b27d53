/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.EscapeE2Step1

/-!
# O2 Direct-Proof Phase 3 — `EscapeE2RREF`: Universal 4-Case RREF Rank-≤ 2 Theorem

Proves the pure 2-variable linear algebra theorem (`multiaffine_fin2_linDep_of_slope_eq`) over
any field `L`: any three multiaffine polynomials `f₀, f₁, f₂ ∈ MvPolynomial (Fin 2) L` whose
pairwise Wronskians satisfy `d * W_0(f_i, f_j) = n * W_1(f_i, f_j)` (with `n ≠ 0, d ≠ 0`)
are `L`-linearly dependent.

Dependency discipline: ZERO import of `CubeTypeO2MainProof*`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob*`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2

noncomputable section

section FieldRREF

variable {L : Type*} [Field L]

/-- Wronskian `W_j(f, g) = (∂_j f) * g - f * (∂_j g)` in `MvPolynomial (Fin 2) L`. -/
def wronsk2 (j : Fin 2) (f g : MvPolynomial (Fin 2) L) : MvPolynomial (Fin 2) L :=
  pderiv j f * g - f * pderiv j g

private lemma wronsk2_add_left (j : Fin 2) (f₁ f₂ g : MvPolynomial (Fin 2) L) :
    wronsk2 j (f₁ + f₂) g = wronsk2 j f₁ g + wronsk2 j f₂ g := by
  unfold wronsk2; rw [map_add]; ring

private lemma wronsk2_add_right (j : Fin 2) (f g₁ g₂ : MvPolynomial (Fin 2) L) :
    wronsk2 j f (g₁ + g₂) = wronsk2 j f g₁ + wronsk2 j f g₂ := by
  unfold wronsk2; rw [map_add]; ring

private lemma wronsk2_C_mul_left (j : Fin 2) (a : L) (f g : MvPolynomial (Fin 2) L) :
    wronsk2 j (C a * f) g = C a * wronsk2 j f g := by
  unfold wronsk2; rw [Derivation.leibniz, pderiv_C]; simp [smul_eq_mul]; ring

private lemma wronsk2_C_mul_right (j : Fin 2) (a : L) (f g : MvPolynomial (Fin 2) L) :
    wronsk2 j f (C a * g) = C a * wronsk2 j f g := by
  unfold wronsk2; rw [Derivation.leibniz, pderiv_C]; simp [smul_eq_mul]; ring

/-- Reconstruct a multiaffine polynomial `f : MvPolynomial (Fin 2) L` from its 4 coefficients
`v = ![c₁₁, c₁₀, c₀₁, c₀₀]`. -/
def ma2OfVec (v : Fin 4 → L) : MvPolynomial (Fin 2) L :=
  C (v 0) * X 0 * X 1 + C (v 1) * X 0 + C (v 2) * X 1 + C (v 3)

/-- The 4-vector of coefficients `[c₁₁, c₁₀, c₀₁, c₀₀]` of a multiaffine `f : MvPolynomial (Fin 2) L`. -/
def vecOfMa2 (f : MvPolynomial (Fin 2) L) : Fin 4 → L :=
  ![f.coeff (Finsupp.single 0 1 + Finsupp.single 1 1),
    f.coeff (Finsupp.single 0 1),
    f.coeff (Finsupp.single 1 1),
    f.coeff 0]

private lemma coeff_ma2OfVec (v : Fin 4 → L) (m : Fin 2 →₀ ℕ) :
    (ma2OfVec v).coeff m =
      (if m = Finsupp.single 0 1 + Finsupp.single 1 1 then v 0 else 0) +
      (if m = Finsupp.single 0 1 then v 1 else 0) +
      (if m = Finsupp.single 1 1 then v 2 else 0) +
      (if m = 0 then v 3 else 0) := by
  have h0 : (C (v 0) * X 0 * X 1 : MvPolynomial (Fin 2) L) =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (v 0) := by
    simp only [X, C_mul_monomial, monomial_mul_monomial, mul_one]
  have h1 : (C (v 1) * X 0 : MvPolynomial (Fin 2) L) = monomial (Finsupp.single 0 1) (v 1) := by
    simp only [X, C_mul_monomial, mul_one]
  have h2 : (C (v 2) * X 1 : MvPolynomial (Fin 2) L) = monomial (Finsupp.single 1 1) (v 2) := by
    simp only [X, C_mul_monomial, mul_one]
  unfold ma2OfVec
  rw [h0, h1, h2]
  simp [coeff_monomial, coeff_C, eq_comm]

theorem ma2OfVec_vecOfMa2 {f : MvPolynomial (Fin 2) L}
    (h0 : f.degreeOf 0 ≤ 1) (h1 : f.degreeOf 1 ≤ 1) :
    ma2OfVec (vecOfMa2 f) = f := by
  ext m
  rw [coeff_ma2OfVec]
  have hm0_or : m 0 = 0 ∨ m 0 = 1 ∨ 2 ≤ m 0 := by omega
  have hm1_or : m 1 = 0 ∨ m 1 = 1 ∨ 2 ≤ m 1 := by omega
  have hzero_of_ge : ∀ (j : Fin 2), 2 ≤ m j → f.coeff m = 0 := fun j hj ↦ by
    by_contra hne
    have hle := MvPolynomial.le_degreeOf_of_mem_support j (MvPolynomial.mem_support_iff.mpr hne)
    match j with
    | 0 => omega
    | 1 => omega
  have hne01 : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) ≠ Finsupp.single 0 1 := fun h ↦ by
    have := congrArg (fun x : Fin 2 →₀ ℕ ↦ x 1) h; simp at this
  have hne02 : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) ≠ Finsupp.single 1 1 := fun h ↦ by
    have := congrArg (fun x : Fin 2 →₀ ℕ ↦ x 0) h; simp at this
  have hne03 : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) ≠ 0 := fun h ↦ by
    have := congrArg (fun x : Fin 2 →₀ ℕ ↦ x 0) h; simp at this
  have hne12 : (Finsupp.single (0 : Fin 2) 1) ≠ Finsupp.single 1 1 := fun h ↦ by
    have := congrArg (fun x : Fin 2 →₀ ℕ ↦ x 0) h; simp at this
  have hne13 : (Finsupp.single (0 : Fin 2) 1) ≠ 0 := fun h ↦ by
    have := congrArg (fun x : Fin 2 →₀ ℕ ↦ x 0) h; simp at this
  have hne23 : (Finsupp.single (1 : Fin 2) 1) ≠ 0 := fun h ↦ by
    have := congrArg (fun x : Fin 2 →₀ ℕ ↦ x 1) h; simp at this
  rcases hm0_or with h00 | h01 | h02
  · rcases hm1_or with h10 | h11 | h12
    · have hm : m = 0 := by ext i; match i with | 0 => exact h00 | 1 => exact h10
      subst hm; simp [vecOfMa2, hne03.symm, hne13.symm, hne23.symm]
    · have hm : m = Finsupp.single 1 1 := by ext i; match i with | 0 => simp [h00] | 1 => simp [h11]
      subst hm; simp [vecOfMa2, hne02.symm, hne12.symm, hne23]
    · rw [hzero_of_ge 1 h12]
      have ha : m ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := fun h ↦ by have := congrArg (· 1) h; simp at this; omega
      have hb : m ≠ Finsupp.single 0 1 := fun h ↦ by have := congrArg (· 1) h; simp at this; omega
      have hc : m ≠ Finsupp.single 1 1 := fun h ↦ by have := congrArg (· 1) h; simp at this; omega
      have hd : m ≠ 0 := fun h ↦ by have := congrArg (· 1) h; simp at this; omega
      simp [ha, hb, hc, hd]
  · rcases hm1_or with h10 | h11 | h12
    · have hm : m = Finsupp.single 0 1 := by ext i; match i with | 0 => simp [h01] | 1 => simp [h10]
      subst hm; simp [vecOfMa2, hne01.symm, hne12, hne13]
    · have hm : m = Finsupp.single 0 1 + Finsupp.single 1 1 := by ext i; match i with | 0 => simp [h01] | 1 => simp [h11]
      subst hm; simp [vecOfMa2, hne01, hne02, hne03]
    · rw [hzero_of_ge 1 h12]
      have ha : m ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := fun h ↦ by have := congrArg (· 1) h; simp at this; omega
      have hb : m ≠ Finsupp.single 0 1 := fun h ↦ by have := congrArg (· 1) h; simp at this; omega
      have hc : m ≠ Finsupp.single 1 1 := fun h ↦ by have := congrArg (· 1) h; simp at this; omega
      have hd : m ≠ 0 := fun h ↦ by have := congrArg (· 1) h; simp at this; omega
      simp [ha, hb, hc, hd]
  · rw [hzero_of_ge 0 h02]
    have ha : m ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := fun h ↦ by have := congrArg (· 0) h; simp at this; omega
    have hb : m ≠ Finsupp.single 0 1 := fun h ↦ by have := congrArg (· 0) h; simp at this; omega
    have hc : m ≠ Finsupp.single 1 1 := fun h ↦ by have := congrArg (· 0) h; simp at this; omega
    have hd : m ≠ 0 := fun h ↦ by have := congrArg (· 0) h; simp at this; omega
    simp [ha, hb, hc, hd]

/-- **4-Case RREF Theorem**: Any three multiaffine polynomials `f₀, f₁, f₂ ∈ MvPolynomial (Fin 2) L`
whose pairwise Wronskians satisfy `d * W_0(f_i, f_j) = n * W_1(f_i, f_j)` (with `n ≠ 0, d ≠ 0`)
are `L`-linearly dependent! -/
theorem multiaffine_fin2_linDep_of_slope_eq
    {n d : MvPolynomial (Fin 2) L} (hn0 : n ≠ 0) (hd0 : d ≠ 0)
    (f : Fin 3 → MvPolynomial (Fin 2) L)
    (hMA : ∀ i : Fin 3, (f i).degreeOf 0 ≤ 1 ∧ (f i).degreeOf 1 ≤ 1)
    (hsl : ∀ i j : Fin 3, d * wronsk2 0 (f i) (f j) = n * wronsk2 1 (f i) (f j)) :
    ∃ (c : Fin 3 → L), (∃ i, c i ≠ 0) ∧ ∑ i : Fin 3, C (c i) * f i = 0 := by
  by_contra hdep
  push Not at hdep
  let inSpan (g : MvPolynomial (Fin 2) L) : Prop := ∃ a : Fin 3 → L, g = ∑ i : Fin 3, C (a i) * f i
  have hsl_span : ∀ {g h : MvPolynomial (Fin 2) L}, inSpan g → inSpan h →
      d * wronsk2 0 g h = n * wronsk2 1 g h := by
    rintro g h ⟨a, rfl⟩ ⟨b, rfl⟩
    have hsum : ∀ (k : Fin 2),
        wronsk2 k (∑ i : Fin 3, C (a i) * f i) (∑ j : Fin 3, C (b j) * f j) =
        ∑ i : Fin 3, ∑ j : Fin 3, C (a i) * C (b j) * wronsk2 k (f i) (f j) := fun k ↦ by
      simp only [Fin.sum_univ_three, wronsk2_add_left, wronsk2_add_right, wronsk2_C_mul_left, wronsk2_C_mul_right]
      ring
    rw [hsum 0, hsum 1, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    linear_combination C (a i) * C (b j) * hsl i j
  let M : Fin 3 → Fin 4 → L := fun i k ↦ vecOfMa2 (f i) k
  let det3 (k0 k1 k2 : Fin 4) : L :=
    M 0 k0 * (M 1 k1 * M 2 k2 - M 1 k2 * M 2 k1) -
    M 0 k1 * (M 1 k0 * M 2 k2 - M 1 k2 * M 2 k0) +
    M 0 k2 * (M 1 k0 * M 2 k1 - M 1 k1 * M 2 k0)
  have hrow_kill : ∀ (a : Fin 3 → L), (∃ i, a i ≠ 0) →
      (∑ i : Fin 3, a i * M i 0 = 0 ∧ ∑ i : Fin 3, a i * M i 1 = 0 ∧
       ∑ i : Fin 3, a i * M i 2 = 0 ∧ ∑ i : Fin 3, a i * M i 3 = 0) → False := by
    rintro a ha_ne ⟨h0, h1, h2, h3⟩
    apply hdep a ha_ne
    have hre : ∑ i : Fin 3, C (a i) * f i = ma2OfVec (fun k ↦ ∑ i : Fin 3, a i * M i k) := by
      have hf : ∀ i : Fin 3, f i = ma2OfVec (M i) := fun i ↦ (ma2OfVec_vecOfMa2 (hMA i).1 (hMA i).2).symm
      conv_lhs => arg 2; ext i; rw [hf i]
      simp only [ma2OfVec, Fin.sum_univ_three, map_add, map_mul]; ring
    rw [hre, show (fun k ↦ ∑ i : Fin 3, a i * M i k) = 0 from by
      funext k; match k with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3]
    simp [ma2OfVec]
  have hex_prescribe : ∀ (k0 k1 k2 : Fin 4), det3 k0 k1 k2 ≠ 0 →
      ∀ (r0 r1 r2 : L), ∃ a : Fin 3 → L,
        ∑ i : Fin 3, a i * M i k0 = r0 ∧
        ∑ i : Fin 3, a i * M i k1 = r1 ∧
        ∑ i : Fin 3, a i * M i k2 = r2 := fun k0 k1 k2 hdet r0 r1 r2 ↦ by
    let D := det3 k0 k1 k2
    let a0 := (r0 * (M 1 k1 * M 2 k2 - M 1 k2 * M 2 k1) -
               r1 * (M 1 k0 * M 2 k2 - M 1 k2 * M 2 k0) +
               r2 * (M 1 k0 * M 2 k1 - M 1 k1 * M 2 k0)) / D
    let a1 := (-(r0 * (M 0 k1 * M 2 k2 - M 0 k2 * M 2 k1)) +
               r1 * (M 0 k0 * M 2 k2 - M 0 k2 * M 2 k0) -
               r2 * (M 0 k0 * M 2 k1 - M 0 k1 * M 2 k0)) / D
    let a2 := (r0 * (M 0 k1 * M 1 k2 - M 0 k2 * M 1 k1) -
               r1 * (M 0 k0 * M 1 k2 - M 0 k2 * M 1 k0) +
               r2 * (M 0 k0 * M 1 k1 - M 0 k1 * M 1 k0)) / D
    refine ⟨![a0, a1, a2], ?_, ?_, ?_⟩ <;>
    · rw [Fin.sum_univ_three]
      change a0 * M 0 _ + a1 * M 1 _ + a2 * M 2 _ = _
      dsimp only [a0, a1, a2]
      have hD : D ≠ 0 := hdet
      field_simp [hD]
      dsimp only [D, det3]
      ring
  have hmem_of_a : ∀ a : Fin 3 → L, inSpan (ma2OfVec (fun k ↦ ∑ i : Fin 3, a i * M i k)) := fun a ↦ by
    refine ⟨a, ?_⟩
    have hf : ∀ i : Fin 3, f i = ma2OfVec (M i) := fun i ↦ (ma2OfVec_vecOfMa2 (hMA i).1 (hMA i).2).symm
    conv_rhs => arg 2; ext i; rw [hf i]
    simp only [ma2OfVec, Fin.sum_univ_three, map_add, map_mul]; ring
  have hne01 : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) ≠ Finsupp.single 0 1 := fun h ↦ by
    have := congrArg (fun x : Fin 2 →₀ ℕ ↦ x 1) h; simp at this
  have hne02 : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) ≠ Finsupp.single 1 1 := fun h ↦ by
    have := congrArg (fun x : Fin 2 →₀ ℕ ↦ x 0) h; simp at this
  have hne03 : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) ≠ 0 := fun h ↦ by
    have := congrArg (fun x : Fin 2 →₀ ℕ ↦ x 0) h; simp at this
  have hne12 : (Finsupp.single (0 : Fin 2) 1) ≠ Finsupp.single 1 1 := fun h ↦ by
    have := congrArg (fun x : Fin 2 →₀ ℕ ↦ x 0) h; simp at this
  have hne13 : (Finsupp.single (0 : Fin 2) 1) ≠ 0 := fun h ↦ by
    have := congrArg (fun x : Fin 2 →₀ ℕ ↦ x 0) h; simp at this
  have hne23 : (Finsupp.single (1 : Fin 2) 1) ≠ 0 := fun h ↦ by
    have := congrArg (fun x : Fin 2 →₀ ℕ ↦ x 1) h; simp at this
  -- Split on the 4 `3 × 3` minors!
  by_cases h012 : det3 0 1 2 ≠ 0
  · -- Case 1: `g1 = X0*X1 + α`, `g2 = X0 + β`, `g3 = X1 + γ`
    obtain ⟨a1, h10, h11, h12⟩ := hex_prescribe 0 1 2 h012 1 0 0
    obtain ⟨a2, h20, h21, h22⟩ := hex_prescribe 0 1 2 h012 0 1 0
    obtain ⟨a3, h30, h31, h32⟩ := hex_prescribe 0 1 2 h012 0 0 1
    let α := ∑ i : Fin 3, a1 i * M i 3
    let β := ∑ i : Fin 3, a2 i * M i 3
    let γ := ∑ i : Fin 3, a3 i * M i 3
    have hg1 : inSpan (X 0 * X 1 + C α) := by
      have h := hmem_of_a a1
      rwa [show ma2OfVec (fun k ↦ ∑ i : Fin 3, a1 i * M i k) = X 0 * X 1 + C α by
        dsimp only [ma2OfVec]; rw [h10, h11, h12]; simp [α]] at h
    have hg2 : inSpan (X 0 + C β) := by
      have h := hmem_of_a a2
      rwa [show ma2OfVec (fun k ↦ ∑ i : Fin 3, a2 i * M i k) = X 0 + C β by
        dsimp only [ma2OfVec]; rw [h20, h21, h22]; simp [β]] at h
    have hg3 : inSpan (X 1 + C γ) := by
      have h := hmem_of_a a3
      rwa [show ma2OfVec (fun k ↦ ∑ i : Fin 3, a3 i * M i k) = X 1 + C γ by
        dsimp only [ma2OfVec]; rw [h30, h31, h32]; simp [γ]] at h
    have hw23 := hsl_span hg2 hg3
    have hw12 := hsl_span hg1 hg2
    have hW0_23 : wronsk2 0 (X 0 + C β) (X 1 + C γ) = X 1 + C γ := by unfold wronsk2; simp [map_add, pderiv_X]
    have hW1_23 : wronsk2 1 (X 0 + C β) (X 1 + C γ) = -(X 0 + C β) := by unfold wronsk2; simp [map_add, pderiv_X]
    have hW0_12 : wronsk2 0 (X 0 * X 1 + C α) (X 0 + C β) = C β * X 1 - C α := by
      unfold wronsk2; simp [map_add, Derivation.leibniz, pderiv_X, smul_eq_mul]; ring
    have hW1_12 : wronsk2 1 (X 0 * X 1 + C α) (X 0 + C β) = X 0 * (X 0 + C β) := by
      unfold wronsk2; simp [map_add, Derivation.leibniz, pderiv_X, smul_eq_mul]
    rw [hW0_23, hW1_23] at hw23; rw [hW0_12, hW1_12] at hw12
    have hcross : d * (X 0 + C β) * (X 0 * (X 1 + C γ) + (C β * X 1 - C α)) = 0 := by
      linear_combination (X 0 * (X 0 + C β)) * hw23 + (X 0 + C β) * hw12
    have hX0β_ne : (X 0 + C β : MvPolynomial (Fin 2) L) ≠ 0 := fun hz ↦ by
      have hre : (X 0 + C β : MvPolynomial (Fin 2) L) = ma2OfVec ![0, 1, 0, β] := by simp [ma2OfVec]
      have hc := congrArg (fun p : MvPolynomial (Fin 2) L ↦ p.coeff (Finsupp.single 0 1)) (hre.symm.trans hz)
      rw [coeff_ma2OfVec] at hc; simp [hne01.symm, hne12, hne13] at hc
    have hpoly0 : (X 0 * (X 1 + C γ) + (C β * X 1 - C α) : MvPolynomial (Fin 2) L) = 0 :=
      (mul_eq_zero.mp hcross).resolve_left (mul_ne_zero hd0 hX0β_ne)
    have hre : (X 0 * (X 1 + C γ) + (C β * X 1 - C α) : MvPolynomial (Fin 2) L) =
        ma2OfVec ![1, γ, β, -α] := by simp [ma2OfVec]; ring
    have hc := congrArg (fun p : MvPolynomial (Fin 2) L ↦ p.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) (hre.symm.trans hpoly0)
    rw [coeff_ma2OfVec] at hc; simp [hne01, hne02, hne03] at hc
  · by_cases h013 : det3 0 1 3 ≠ 0
    · -- Case 2: `g1 = X0*X1 + α*X1`, `g2 = X0 + β*X1`, `g3 = γ*X1 + 1` (works for ANY `γ`!)
      obtain ⟨a1, h10, h11, h13⟩ := hex_prescribe 0 1 3 h013 1 0 0
      obtain ⟨a2, h20, h21, h23⟩ := hex_prescribe 0 1 3 h013 0 1 0
      obtain ⟨a3, h30, h31, h33⟩ := hex_prescribe 0 1 3 h013 0 0 1
      let α := ∑ i : Fin 3, a1 i * M i 2
      let β := ∑ i : Fin 3, a2 i * M i 2
      let γ := ∑ i : Fin 3, a3 i * M i 2
      have hg1 : inSpan (X 0 * X 1 + C α * X 1) := by
        have h := hmem_of_a a1
        rwa [show ma2OfVec (fun k ↦ ∑ i : Fin 3, a1 i * M i k) = X 0 * X 1 + C α * X 1 by
          dsimp only [ma2OfVec]; rw [h10, h11, h13]; simp [α]] at h
      have hg2 : inSpan (X 0 + C β * X 1) := by
        have h := hmem_of_a a2
        rwa [show ma2OfVec (fun k ↦ ∑ i : Fin 3, a2 i * M i k) = X 0 + C β * X 1 by
          dsimp only [ma2OfVec]; rw [h20, h21, h23]; simp [β]] at h
      have hg3 : inSpan (C γ * X 1 + 1) := by
        have h := hmem_of_a a3
        rwa [show ma2OfVec (fun k ↦ ∑ i : Fin 3, a3 i * M i k) = C γ * X 1 + 1 by
          dsimp only [ma2OfVec]; rw [h30, h31, h33]; simp [γ]] at h
      have hw23 := hsl_span hg2 hg3; have hw13 := hsl_span hg1 hg3
      have hW0_23 : wronsk2 0 (X 0 + C β * X 1) (C γ * X 1 + 1) = C γ * X 1 + 1 := by
        unfold wronsk2; simp [map_add, Derivation.leibniz, pderiv_X, smul_eq_mul]
      have hW1_23 : wronsk2 1 (X 0 + C β * X 1) (C γ * X 1 + 1) = C β - C γ * X 0 := by
        unfold wronsk2; simp [map_add, Derivation.leibniz, pderiv_X, smul_eq_mul]; ring
      have hW0_13 : wronsk2 0 (X 0 * X 1 + C α * X 1) (C γ * X 1 + 1) = X 1 * (C γ * X 1 + 1) := by
        unfold wronsk2; simp [map_add, Derivation.leibniz, pderiv_X, smul_eq_mul]
      have hW1_13 : wronsk2 1 (X 0 * X 1 + C α * X 1) (C γ * X 1 + 1) = X 0 + C α := by
        unfold wronsk2; simp [map_add, Derivation.leibniz, pderiv_X, smul_eq_mul]; ring
      rw [hW0_23, hW1_23] at hw23; rw [hW0_13, hW1_13] at hw13
      have hcross : n * (C γ * X 1 + 1) * ((X 0 + C α) - X 1 * (C β - C γ * X 0)) = 0 := by
        linear_combination -((C γ * X 1 + 1) * hw13 - X 1 * (C γ * X 1 + 1) * hw23)
      have h3ne : (C γ * X 1 + 1 : MvPolynomial (Fin 2) L) ≠ 0 := fun hz ↦ by
        have hre : (C γ * X 1 + 1 : MvPolynomial (Fin 2) L) = ma2OfVec ![0, 0, γ, 1] := by simp [ma2OfVec]
        have hc := congrArg (fun p : MvPolynomial (Fin 2) L ↦ p.coeff 0) (hre.symm.trans hz)
        rw [coeff_ma2OfVec] at hc; simp [hne03.symm, hne13.symm, hne23.symm] at hc
      have hpoly0 : ((X 0 + C α) - X 1 * (C β - C γ * X 0) : MvPolynomial (Fin 2) L) = 0 :=
        (mul_eq_zero.mp hcross).resolve_left (mul_ne_zero hn0 h3ne)
      have hre : ((X 0 + C α) - X 1 * (C β - C γ * X 0) : MvPolynomial (Fin 2) L) =
          ma2OfVec ![γ, 1, -β, α] := by simp [ma2OfVec]; ring
      have hc := congrArg (fun p : MvPolynomial (Fin 2) L ↦ p.coeff (Finsupp.single 0 1)) (hre.symm.trans hpoly0)
      rw [coeff_ma2OfVec] at hc; simp [hne01.symm, hne12, hne13] at hc
    · by_cases h023 : det3 0 2 3 ≠ 0
      · -- Case 3: `det3 0 1 2 = det3 0 1 3 = 0, det3 0 2 3 ≠ 0` → `X 1, 1 ∈ span` → `n = 0`!
        obtain ⟨a2, h20, h22, h23⟩ := hex_prescribe 0 2 3 h023 0 1 0
        obtain ⟨a3, h30, h32, h33⟩ := hex_prescribe 0 2 3 h023 0 0 1
        have h12 : det3 0 1 2 = 0 := not_not.mp h012
        have h13 : det3 0 1 3 = 0 := not_not.mp h013
        have hcol_rel : ∀ i : Fin 3, det3 0 2 3 * M i 1 = det3 1 2 3 * M i 0 := fun i ↦ by
          match i with
          | 0 => dsimp only [det3] at h12 h13 ⊢; linear_combination M 0 2 * h13 - M 0 3 * h12
          | 1 => dsimp only [det3] at h12 h13 ⊢; linear_combination M 1 2 * h13 - M 1 3 * h12
          | 2 => dsimp only [det3] at h12 h13 ⊢; linear_combination M 2 2 * h13 - M 2 3 * h12
        have hcol1_zero : ∀ a : Fin 3 → L, ∑ i : Fin 3, a i * M i 0 = 0 → ∑ i : Fin 3, a i * M i 1 = 0 := fun a ha0 ↦ by
          have hmul : det3 0 2 3 * (∑ i : Fin 3, a i * M i 1) = 0 := by
            rw [Finset.mul_sum]
            have : ∑ i : Fin 3, det3 0 2 3 * (a i * M i 1) = det3 1 2 3 * (∑ i : Fin 3, a i * M i 0) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
              linear_combination a i * hcol_rel i
            rw [this, ha0, mul_zero]
          exact (mul_eq_zero.mp hmul).resolve_left h023
        have h21 := hcol1_zero a2 h20; have h31 := hcol1_zero a3 h30
        have hg2 : inSpan (X 1) := by
          have h := hmem_of_a a2
          rwa [show ma2OfVec (fun k ↦ ∑ i : Fin 3, a2 i * M i k) = X 1 by
            dsimp only [ma2OfVec]; rw [h20, h21, h22, h23]; simp] at h
        have hg3 : inSpan 1 := by
          have h := hmem_of_a a3
          rwa [show ma2OfVec (fun k ↦ ∑ i : Fin 3, a3 i * M i k) = 1 by
            dsimp only [ma2OfVec]; rw [h30, h31, h32, h33]; simp] at h
        have hw := hsl_span hg2 hg3
        have hW0 : wronsk2 0 (X 1 : MvPolynomial (Fin 2) L) 1 = 0 := by unfold wronsk2; simp [pderiv_X]
        have hW1 : wronsk2 1 (X 1 : MvPolynomial (Fin 2) L) 1 = 1 := by unfold wronsk2; simp [pderiv_X]
        rw [hW0, hW1, mul_zero, mul_one] at hw
        exact hn0 hw.symm
      · by_cases h123 : det3 1 2 3 ≠ 0
        · -- Case 4: `det3 1 2 3 ≠ 0, det3 0 1 2 = det3 0 1 3 = det3 0 2 3 = 0` → `col 0 = 0` → `X 1, 1 ∈ span`!
          obtain ⟨a2, h21, h22, h23⟩ := hex_prescribe 1 2 3 h123 0 1 0
          obtain ⟨a3, h31, h32, h33⟩ := hex_prescribe 1 2 3 h123 0 0 1
          have h12 : det3 0 1 2 = 0 := not_not.mp h012
          have h13 : det3 0 1 3 = 0 := not_not.mp h013
          have h23' : det3 0 2 3 = 0 := not_not.mp h023
          have hcol0 : ∀ i : Fin 3, M i 0 = 0 := fun i ↦ by
            have hmul : det3 1 2 3 * M i 0 = 0 := by
              match i with
              | 0 => dsimp only [det3] at h12 h13 h23' ⊢; linear_combination M 0 1 * h23' - M 0 2 * h13 + M 0 3 * h12
              | 1 => dsimp only [det3] at h12 h13 h23' ⊢; linear_combination M 1 1 * h23' - M 1 2 * h13 + M 1 3 * h12
              | 2 => dsimp only [det3] at h12 h13 h23' ⊢; linear_combination M 2 1 * h23' - M 2 2 * h13 + M 2 3 * h12
            exact (mul_eq_zero.mp hmul).resolve_left h123
          have h20 : ∑ i : Fin 3, a2 i * M i 0 = 0 := by simp [hcol0]
          have h30 : ∑ i : Fin 3, a3 i * M i 0 = 0 := by simp [hcol0]
          have hg2 : inSpan (X 1) := by
            have h := hmem_of_a a2
            rwa [show ma2OfVec (fun k ↦ ∑ i : Fin 3, a2 i * M i k) = X 1 by
              dsimp only [ma2OfVec]; rw [h20, h21, h22, h23]; simp] at h
          have hg3 : inSpan 1 := by
            have h := hmem_of_a a3
            rwa [show ma2OfVec (fun k ↦ ∑ i : Fin 3, a3 i * M i k) = 1 by
              dsimp only [ma2OfVec]; rw [h30, h31, h32, h33]; simp] at h
          have hw := hsl_span hg2 hg3
          have hW0 : wronsk2 0 (X 1 : MvPolynomial (Fin 2) L) 1 = 0 := by unfold wronsk2; simp [pderiv_X]
          have hW1 : wronsk2 1 (X 1 : MvPolynomial (Fin 2) L) 1 = 1 := by unfold wronsk2; simp [pderiv_X]
          rw [hW0, hW1, mul_zero, mul_one] at hw
          exact hn0 hw.symm
        · -- All four `3 × 3` minors vanish → rows of `M` are linearly dependent!
          have h12 : det3 0 1 2 = 0 := not_not.mp h012
          have h13 : det3 0 1 3 = 0 := not_not.mp h013
          have h23' : det3 0 2 3 = 0 := not_not.mp h023
          have h123' : det3 1 2 3 = 0 := not_not.mp h123
          by_cases h2x2 : ∃ k1 k2 : Fin 4, M 1 k1 * M 2 k2 - M 1 k2 * M 2 k1 ≠ 0
          · obtain ⟨k1, k2, hne⟩ := h2x2
            let a0 := M 1 k1 * M 2 k2 - M 1 k2 * M 2 k1
            let a1 := -(M 0 k1 * M 2 k2 - M 0 k2 * M 2 k1)
            let a2 := M 0 k1 * M 1 k2 - M 0 k2 * M 1 k1
            have hdet_all : ∀ c0 c1 c2 : Fin 4, det3 c0 c1 c2 = 0 := by
              have hswap01 : ∀ a b c, det3 a b c = -det3 b a c := fun a b c ↦ by dsimp only [det3]; ring
              have hswap12 : ∀ a b c, det3 a b c = -det3 a c b := fun a b c ↦ by dsimp only [det3]; ring
              have hdiag01 : ∀ a c, det3 a a c = 0 := fun a c ↦ by dsimp only [det3]; ring
              have hdiag02 : ∀ a b, det3 a b a = 0 := fun a b ↦ by dsimp only [det3]; ring
              have hdiag12 : ∀ a b, det3 a b b = 0 := fun a b ↦ by dsimp only [det3]; ring
              have hinc : ∀ a b c : Fin 4, a < b → b < c → det3 a b c = 0 := fun a b c hab hbc ↦ by
                have ha : a.val = 0 ∨ a.val = 1 := by omega
                rcases ha with ha0 | ha1
                · have ha' : a = 0 := Fin.ext ha0; subst ha'
                  have hb : b.val = 1 ∨ b.val = 2 := by omega
                  rcases hb with hb1 | hb2
                  · have hb' : b = 1 := Fin.ext hb1; subst hb'
                    have hc : c.val = 2 ∨ c.val = 3 := by omega
                    rcases hc with hc2 | hc3
                    · have hc' : c = 2 := Fin.ext hc2; subst hc'; exact h12
                    · have hc' : c = 3 := Fin.ext hc3; subst hc'; exact h13
                  · have hb' : b = 2 := Fin.ext hb2; subst hb'
                    have hc' : c = 3 := Fin.ext (by omega); subst hc'; exact h23'
                · have ha' : a = 1 := Fin.ext ha1; subst ha'
                  have hb' : b = 2 := Fin.ext (by omega); subst hb'
                  have hc' : c = 3 := Fin.ext (by omega); subst hc'; exact h123'
              have hstep1 : ∀ a b c : Fin 4, a < b → det3 a b c = 0 := fun a b c hab ↦ by
                rcases lt_trichotomy b c with hbc | rfl | hcb
                · exact hinc a b c hab hbc
                · exact hdiag12 a b
                · rw [hswap12]
                  rcases lt_trichotomy a c with hac | rfl | hca
                  · rw [hinc a c b hac hcb, neg_zero]
                  · rw [hdiag01 a b, neg_zero]
                  · rw [hswap01, hinc c a b hca hab, neg_zero, neg_zero]
              intro c0 c1 c2
              rcases lt_trichotomy c0 c1 with h01 | rfl | h10
              · exact hstep1 c0 c1 c2 h01
              · exact hdiag01 c0 c2
              · rw [hswap01, hstep1 c1 c0 c2 h10, neg_zero]
            have hvan : ∀ k : Fin 4, a0 * M 0 k + a1 * M 1 k + a2 * M 2 k = 0 := fun k ↦ by
              have h := hdet_all k k1 k2
              dsimp only [a0, a1, a2]; dsimp only [det3] at h; linear_combination h
            exact hrow_kill ![a0, a1, a2] ⟨0, hne⟩
              ⟨by rw [Fin.sum_univ_three]; exact hvan 0,
               by rw [Fin.sum_univ_three]; exact hvan 1,
               by rw [Fin.sum_univ_three]; exact hvan 2,
               by rw [Fin.sum_univ_three]; exact hvan 3⟩
          · push Not at h2x2
            by_cases hr1 : ∃ k0 : Fin 4, M 1 k0 ≠ 0
            · obtain ⟨k0, hk0⟩ := hr1
              have hvan : ∀ k : Fin 4, M 2 k0 * M 1 k + (-M 1 k0) * M 2 k = 0 := fun k ↦ by
                linear_combination -(h2x2 k0 k)
              exact hrow_kill ![0, M 2 k0, -M 1 k0] ⟨2, neg_ne_zero.mpr hk0⟩
                ⟨by rw [Fin.sum_univ_three]; simpa using hvan 0,
                 by rw [Fin.sum_univ_three]; simpa using hvan 1,
                 by rw [Fin.sum_univ_three]; simpa using hvan 2,
                 by rw [Fin.sum_univ_three]; simpa using hvan 3⟩
            · push Not at hr1
              exact hrow_kill ![0, 1, 0] ⟨1, one_ne_zero⟩
                ⟨by rw [Fin.sum_univ_three]; simp [hr1],
                 by rw [Fin.sum_univ_three]; simp [hr1],
                 by rw [Fin.sum_univ_three]; simp [hr1],
                 by rw [Fin.sum_univ_three]; simp [hr1]⟩

end FieldRREF

end

end IntegrableSystems.CubeType.O2DirectPhase3
