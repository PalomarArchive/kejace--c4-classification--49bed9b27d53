/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.CubeTypeO2ResidualD1ReductionTaylor

/-!
# Affine-Binary D1 Higher Taylor Reductions (`docs/conjectures/o2-rds-astra.md` §23)

This module continues the unconditional affine-binary D1 reduction from
`CubeTypeO2ResidualD1ReductionTaylor.lean` (which proved `G = ![κ, -κ, κ, 0, 0, 0]` and `C₁ = 0`
from `G 3 = G 4 = G 5 = 0`), discharging **Proposition 23.1 in full** (`A₁ = α₀ H`) and
**equation (23.1)** (exact base part of `C₂` and vanishing of pure left/right blocks and row/column
sums of `C₂|_H`).

## Main results

1. **Section 1 (Constant-gradient second-order upper identities)**:
   - `affine_binary_const_grad_C2_identities`: if `G k = algebraMap K L g` on the generic lower
     level locus, differentiating the resulting polynomial identity `P_k = 0` wrt `X 0, X 1, X 2`
     at `![p, q, y, 0]` yields:
     - `Q₀ 0 k.succ = -g * α 0`
     - `Q₀ 1 k.succ + Q₀ 2 k.succ + Q₀ 3 k.succ = -κ * α k.succ`
     - `Q₀ 4 k.succ + Q₀ 5 k.succ + Q₀ 6 k.succ = -g * (α 4 + α 5 + α 6)`.
2. **Section 2 (Alternating hyperplane `H` linear algebra & `CharZero` quadratic factorization)**:
   - `alternating_embedH`, `alternating_secH0`: explicit embedding of `H = {X₀ = (X₄ - X₅ + X₆)/κ}`
     and explicit right-inverse for `upperJetMap ![κ, -κ, κ, 0, 0, 0] 0`.
   - `alternating_H_linear_equal_eq_zero`: if `D : Fin 6 → L` has all four pullbacks `D ∘ V_k`
     equal, then `D = 0`.
   - `quad_factor_of_ker_sub`: if a symmetric bilinear form `Q` vanishes on `ker P` (`P ≠ 0`),
     then `Q(w) = P(w) * D(w)` for an explicit linear form `D`.
   - `quad_vanishes_on_H_of_cross`: in `CharZero`, if `P ≠ 0` satisfies the two zero-sum laws
     and `Q(V_u v) * P(V_k v) = Q(V_k v) * P(V_u v)` for all `u, k, v`, then `Q = 0` on `H`.
3. **Section 3 (Unconditional Proposition 23.1 & equation (23.1))**:
   - `affine_binary_alternating_A1_eq_alpha0_H`: proves `A₁ = α₀ H`, i.e.
     `α 1 = α 2 = α 3 = 0`, `α 4 = -α 0 / κ`, `α 5 = α 0 / κ`, `α 6 = -α 0 / κ`.
   - `affine_binary_alternating_C2_bilinear_H`: proves exact base coefficients of `C₂`, vanishing
     of pure left/right blocks `Q₀ 1 2 = Q₀ 1 3 = Q₀ 2 3 = Q₀ 4 5 = Q₀ 4 6 = Q₀ 5 6 = 0`, and
     vanishing of all row and column sums of the reduced bilinear form `M_H` of `C₂|_H`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace IntegrableSystems.CubeType.O2ResidualD1ReductionAligned

open MvPolynomial Function Matrix
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2Thm5Statement
open IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2Residual
open IntegrableSystems.CubeType.O2ResidualFactors
open IntegrableSystems.CubeType.O2ResidualPivot
open IntegrableSystems.CubeType.O2ResidualWeightedCube
open IntegrableSystems.CubeType.O2ConjS
open IntegrableSystems.CubeType.O2ConjS2
open IntegrableSystems.CubeType.O2ResidualD1Reduction

variable {K : Type*} [Field K]

/-! ## Section 1: Constant-gradient second-order upper identities -/

/-- If `G k = algebraMap K L g` for a constant `g : K` on the generic lower level locus of an
affine-binary D1 rule, differentiating the resulting polynomial identity `P_k = 0` wrt
`X 0`, `X 1`, and `X 2` at `![p, q, y, 0]` gives:
1. `Q₀ 0 k.succ = -g * α 0`,
2. `Q₀ 1 k.succ + Q₀ 2 k.succ + Q₀ 3 k.succ = -κ * α k.succ`,
3. `Q₀ 4 k.succ + Q₀ 5 k.succ + Q₀ 6 k.succ = -g * (α 4 + α 5 + α 6)`. -/
theorem affine_binary_const_grad_C2_identities {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {κ c g : K} (hκ : κ ≠ 0) (hL : levelPoly R ≠ 0)
    (hdvdR : (X 3 - C κ * X 1 - C c) ∣ levelPoly R)
    (hdvdL : (X 2 - C κ * X 0 - C c) ∣ levelPoly R)
    (k : Fin 6)
    (hGk :
      let L := LevelField K
      let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
      let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
      let y : L := algebraMap K L κ * p + algebraMap K L c
      aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
        y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R)) =
        -(aeval (lowerLevel7 x p q) (pivot7Free R) * algebraMap K L g)) :
    let L := LevelField K
    let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
    let p : L := emb (X 1); let q : L := emb (X 2)
    let y : L := algebraMap K L κ * p + algebraMap K L c
    let a₄ : L := algebraMap K L κ * q + algebraMap K L c
    let μ := upperLevel7 p q y
    let Q₀ : Fin 7 → Fin 7 → L := fun i j =>
      aeval μ (pderiv i (pderiv j (const7Free R))) + a₄ * aeval μ (pderiv i (pderiv j (pivot7Free R)))
    Q₀ 0 k.succ = -(algebraMap K L g * aeval μ (pderiv 0 (pivot7Free R))) ∧
    Q₀ 1 k.succ + Q₀ 2 k.succ + Q₀ 3 k.succ =
      -(algebraMap K L κ * aeval μ (pderiv k.succ (pivot7Free R))) ∧
    Q₀ 4 k.succ + Q₀ 5 k.succ + Q₀ 6 k.succ =
      -(algebraMap K L g * (aeval μ (pderiv 4 (pivot7Free R)) +
        aeval μ (pderiv 5 (pivot7Free R)) + aeval μ (pderiv 6 (pivot7Free R)))) := by
  intro L emb p q y a₄ μ Q₀
  set x : L := emb (X 0)
  obtain ⟨_, _, _, _, _, _, _, hα123, _⟩ :=
    affine_binary_generic_levelDatum hR hκ hL hdvdR hdvdL
  change aeval μ (pderiv 1 (pivot7Free R)) + aeval μ (pderiv 2 (pivot7Free R)) +
    aeval μ (pderiv 3 (pivot7Free R)) = 0 at hα123
  set P : MvPolynomial (Fin 4) K :=
    rename levelMap7 (pderiv k.succ (const7Free R)) +
      (C κ * X 1 + C c) * rename levelMap7 (pderiv k.succ (pivot7Free R)) +
      C g * rename levelMap7 (pivot7Free R)
  have hcomp_low : (![x, p, q, 0] : Fin 4 → L) ∘ levelMap7 = lowerLevel7 x p q := by
    funext i; fin_cases i <;> rfl
  have hcomp_up : (![p, q, y, 0] : Fin 4 → L) ∘ levelMap7 = μ := by
    funext i; fin_cases i <;> rfl
  have hren3 : ∀ Q : MvPolynomial (Fin 7) K, (rename levelMap7 Q).degreeOf 3 = 0 := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add f g hf hg =>
      rw [map_add]
      exact Nat.eq_zero_of_le_zero (le_trans (degreeOf_add_le _ _ _) (max_le (le_of_eq hf) (le_of_eq hg)))
    | mul_X f j hf =>
      rw [map_mul]; refine Nat.eq_zero_of_le_zero (le_trans (degreeOf_mul_le _ _ _) ?_)
      rw [hf, zero_add, rename_X, degreeOf_X]; fin_cases j <;> simp [levelMap7]
  have hP_d3 : P.degreeOf 3 = 0 := by
    refine Nat.eq_zero_of_le_zero (le_trans (degreeOf_add_le _ _ _) (max_le ?_ ?_))
    · refine le_trans (degreeOf_add_le _ _ _) (max_le (le_of_eq (hren3 _)) ?_)
      refine le_trans (degreeOf_mul_le _ _ _) ?_
      rw [hren3, add_zero]
      refine le_trans (degreeOf_add_le _ _ _) (max_le ?_ (by rw [degreeOf_C]))
      refine le_trans (degreeOf_mul_le _ _ _) ?_
      rw [degreeOf_C, zero_add, degreeOf_X]; simp
    · refine le_trans (degreeOf_mul_le _ _ _) ?_
      rw [degreeOf_C, zero_add, hren3]
  have hP_zero : P = 0 := by
    let proj : Fin 4 → MvPolynomial (Fin 3) K := ![X 0, X 1, X 2, 0]
    have hP_eq : P = rename (Fin.castSucc : Fin 3 → Fin 4) (aeval proj P) := by
      rw [rename_eq_aeval_X, aeval_comp_aeval]
      conv_lhs => rw [← aeval_update_zero_of_degreeOf_eq_zero hP_d3]
      congr 2; funext i; fin_cases i <;> simp [proj]
    have hev : aeval (![x, p, q, 0] : Fin 4 → L) P = 0 := by
      simp only [P, map_add, map_mul, aeval_C, aeval_X, aeval_rename, hcomp_low]
      rw [show (![x, p, q, 0] : Fin 4 → L) 1 = p from rfl]
      linear_combination hGk
    rw [hP_eq, aeval_rename] at hev
    have hvec : (![x, p, q, 0] : Fin 4 → L) ∘ Fin.castSucc = fun i : Fin 3 => emb (X i) := by
      funext i; fin_cases i <;> rfl
    rw [hvec, aeval_levelField_X] at hev
    have hproj0 : aeval proj P = 0 :=
      IsFractionRing.injective (MvPolynomial (Fin 3) K) L (by rwa [map_zero])
    rw [hP_eq, hproj0, map_zero]
  refine ⟨?_, ?_, ?_⟩
  · -- `pderiv 0 P = 0` at `![p, q, y, 0]`
    have h0 := congrArg (aeval (![p, q, y, 0] : Fin 4 → L)) (congrArg (pderiv (0 : Fin 4)) hP_zero)
    have hX1 : pderiv (0 : Fin 4) (X 1 : MvPolynomial (Fin 4) K) = 0 := by simp
    simp only [P, map_add, Derivation.leibniz, smul_eq_mul, map_zero, pderiv_0_rename_levelMap7,
      pderiv_C, hX1, mul_zero, add_zero] at h0
    simp only [map_add, map_mul, aeval_C, aeval_X, aeval_rename, hcomp_up] at h0
    rw [show (![p, q, y, 0] : Fin 4 → L) 1 = q from rfl] at h0
    dsimp only [Q₀, a₄]; linear_combination h0
  · -- `pderiv 1 P = 0` at `![p, q, y, 0]`
    have h1 := congrArg (aeval (![p, q, y, 0] : Fin 4 → L)) (congrArg (pderiv (1 : Fin 4)) hP_zero)
    have hX1 : pderiv (1 : Fin 4) (X 1 : MvPolynomial (Fin 4) K) = 1 := by simp
    simp only [P, map_add, Derivation.leibniz, smul_eq_mul, map_zero, pderiv_1_rename_levelMap7,
      pderiv_C, hX1, mul_one, mul_zero, add_zero] at h1
    simp only [map_add, map_mul, aeval_C, aeval_X, aeval_rename, hcomp_up] at h1
    rw [show (![p, q, y, 0] : Fin 4 → L) 1 = q from rfl] at h1
    dsimp only [Q₀, a₄]; linear_combination h1 - algebraMap K L g * hα123
  · -- `pderiv 2 P = 0` at `![p, q, y, 0]`
    have h2 := congrArg (aeval (![p, q, y, 0] : Fin 4 → L)) (congrArg (pderiv (2 : Fin 4)) hP_zero)
    have hX1 : pderiv (2 : Fin 4) (X 1 : MvPolynomial (Fin 4) K) = 0 := by simp
    simp only [P, map_add, Derivation.leibniz, smul_eq_mul, map_zero, pderiv_2_rename_levelMap7,
      pderiv_C, hX1, mul_zero, add_zero] at h2
    simp only [map_add, map_mul, aeval_C, aeval_X, aeval_rename, hcomp_up] at h2
    rw [show (![p, q, y, 0] : Fin 4 → L) 1 = q from rfl] at h2
    dsimp only [Q₀, a₄]; linear_combination h2

/-! ## Section 2: Alternating hyperplane `H` linear algebra & `CharZero` quadratic factorization -/

section HyperplaneH

variable {L : Type*} [Field L]

/-- Embedding of `Fin 6 → L` into the alternating hyperplane
`H = {z : Fin 7 → L | z 0 = (z 4 - z 5 + z 6) / κ}`. -/
def alternatingEmbedH (κ : L) (w : Fin 6 → L) : Fin 7 → L :=
  ![(w 3 - w 4 + w 5) / κ, w 0, w 1, w 2, w 3, w 4, w 5]

/-- Explicit right-inverse `secH0 κ : (Fin 6 → L) → (Fin 10 → L)` for
`upperJetMap ![κ, -κ, κ, 0, 0, 0] 0` onto `H`. -/
def alternatingSecH0 (κ : L) (w : Fin 6 → L) : Fin 10 → L :=
  ![(w 3 - w 4 + w 5) / κ, (w 3 - 2 * w 4 + w 5) / κ, (w 3 - w 4) / κ, 0,
    w 0, w 1, w 2, 0, 0, 0]

/-- Explicit right-inverse `secH κ u : (Fin 6 → L) → (Fin 10 → L)` for EVERY `u : Fin 4` onto `H`. -/
def alternatingSecH (κ : L) (u : Fin 4) (w : Fin 6 → L) : Fin 10 → L :=
  match u with
  | 0 => ![(w 3 - w 4 + w 5) / κ, (w 3 - 2 * w 4 + w 5) / κ, (w 3 - w 4) / κ, 0,
           w 0, w 1, w 2, 0, 0, 0]
  | 1 => ![(w 3 + w 5) / κ, (w 3 - w 4 + w 5) / κ, (w 3 - w 4) / κ, 0,
           w 0, 0, 0, w 1, w 2, 0]
  | 2 => ![(w 3 + w 5) / κ, (w 3 - w 4 + 2 * w 5) / κ, (w 3 - w 4 + w 5) / κ, 0,
           0, w 0, 0, w 1, 0, w 2]
  | 3 => ![0, (-w 4 + w 5) / κ, (w 3 - 2 * w 4 + w 5) / κ, (w 3 - w 4 + w 5) / κ,
           0, 0, w 0, 0, w 1, w 2]

/-- Every alternating upper map `upperJetMap ![κ, -κ, κ, 0, 0, 0] u` lands inside `H`. -/
theorem upperJetMap_alternating_eq_embedH {κ : L} (hκ : κ ≠ 0) (u : Fin 4) (v : Fin 10 → L) :
    upperJetMap ![κ, -κ, κ, 0, 0, 0] u v =
      alternatingEmbedH κ (fun k : Fin 6 => upperJetMap ![κ, -κ, κ, 0, 0, 0] u v k.succ) := by
  funext i
  fin_cases u <;> fin_cases i <;>
    simp [upperJetMap, lowerOutJet, alternatingEmbedH] <;>
    field_simp [hκ] <;> ring

/-- Every alternating upper map `upperJetMap ![κ, -κ, κ, 0, 0, 0] u` is surjective onto `H`,
with explicit right-inverse `alternatingSecH κ u`. -/
theorem upperJetMap_alternating_secH {κ : L} (hκ : κ ≠ 0) (u : Fin 4) (w : Fin 6 → L) :
    upperJetMap ![κ, -κ, κ, 0, 0, 0] u (alternatingSecH κ u w) = alternatingEmbedH κ w := by
  funext i
  fin_cases u <;> fin_cases i <;>
    simp [upperJetMap, lowerOutJet, alternatingSecH, alternatingEmbedH] <;>
    field_simp [hκ] <;> ring

/-- **Equal-pullback lemma on `H` (§23.1)**:
if `D : Fin 6 → L` has all four pullbacks `D ∘ V_u` equal (with no zero-sum hypotheses!),
then `D = 0`. -/
theorem alternating_H_linear_equal_eq_zero {κ : L} (hκ : κ ≠ 0) (D : Fin 6 → L)
    (heq : ∀ (u k : Fin 4) (v : Fin 10 → L),
      ∑ j : Fin 6, D j * upperJetMap ![κ, -κ, κ, 0, 0, 0] u v j.succ =
        ∑ j : Fin 6, D j * upperJetMap ![κ, -κ, κ, 0, 0, 0] k v j.succ) :
    D = 0 := by
  have h0 : D 0 = 0 := by
    have := heq 0 2 (Pi.single 4 1)
    simpa [upperJetMap, lowerOutJet, Fin.sum_univ_six, Pi.single_apply] using this
  have h1 : D 1 = 0 := by
    have := heq 0 1 (Pi.single 5 1)
    simpa [upperJetMap, lowerOutJet, Fin.sum_univ_six, Pi.single_apply] using this
  have h2 : D 2 = 0 := by
    have := heq 0 1 (Pi.single 6 1)
    simpa [upperJetMap, lowerOutJet, Fin.sum_univ_six, Pi.single_apply] using this
  have h5 : D 5 = 0 := by
    have := heq 0 1 (Pi.single 0 1)
    simp [upperJetMap, lowerOutJet, Fin.sum_univ_six, h0, h1, h2] at this
    exact this.resolve_right hκ
  have h4 : D 4 = 0 := by
    have := heq 1 2 (Pi.single 1 1)
    simp [upperJetMap, lowerOutJet, Fin.sum_univ_six, h0, h1, h2, h5] at this
    exact this.resolve_right hκ
  have h3 : D 3 = 0 := by
    have := heq 2 3 (Pi.single 2 1)
    simp [upperJetMap, lowerOutJet, Fin.sum_univ_six, h0, h1, h2, h4, h5] at this
    exact this.resolve_right hκ
  ext j; fin_cases j <;> assumption

/-- Pure linear algebra: if a symmetric bilinear quadratic form
`Q(w) = ∑ i, ∑ j, w i * w j * M i j` (`M i j = M j i`) vanishes whenever `∑ i, p i * w i = 0`,
and `p r ≠ 0`, then `Q(w) = (∑ i, p i * w i) * (∑ j, D j * w j)` for an explicit linear form `D`. -/
theorem quad_factor_of_ker_sub {n : ℕ} (p : Fin n → L) {r : Fin n} (hpr : p r ≠ 0)
    (M : Fin n → Fin n → L) (hMsymm : ∀ i j, M i j = M j i)
    (hker : ∀ w : Fin n → L, (∑ i : Fin n, p i * w i = 0) →
      ∑ i : Fin n, ∑ j : Fin n, w i * w j * M i j = 0) :
    ∃ D : Fin n → L, ∀ w : Fin n → L,
      ∑ i : Fin n, ∑ j : Fin n, w i * w j * M i j =
        (∑ i : Fin n, p i * w i) * (∑ j : Fin n, D j * w j) := by
  let D : Fin n → L := fun j => (2 * M r j) / p r - (M r r / p r ^ 2) * p j
  refine ⟨D, fun w => ?_⟩
  set P : L := ∑ i : Fin n, p i * w i
  set t : L := P / p r
  let w₀ : Fin n → L := fun i => w i - t * (Pi.single r (1 : L) : Fin n → L) i
  have hPw₀ : ∑ i : Fin n, p i * w₀ i = 0 := by
    have hsum : ∑ i : Fin n, p i * w₀ i =
        (∑ i : Fin n, p i * w i) - t * ∑ i : Fin n, p i * (Pi.single r (1 : L) : Fin n → L) i := by
      simp only [w₀, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]
    have hpr_sum : ∑ i : Fin n, p i * (Pi.single r (1 : L) : Fin n → L) i = p r := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hpr_sum]
    dsimp only [t, P]; rw [div_mul_cancel₀ _ hpr, sub_self]
  have hQw₀ := hker w₀ hPw₀
  -- Expand `Q(w₀) = Q(w) - 2 t ∑ j, M r j * w j + t^2 M r r = 0`
  have hexpand : ∑ i : Fin n, ∑ j : Fin n, w₀ i * w₀ j * M i j =
      (∑ i : Fin n, ∑ j : Fin n, w i * w j * M i j) -
        2 * t * (∑ j : Fin n, M r j * w j) + t ^ 2 * M r r := by
    have h1 : ∀ i j : Fin n, w₀ i * w₀ j * M i j =
        w i * w j * M i j - t * ((Pi.single r (1 : L) : Fin n → L) i * (w j * M i j)) -
          t * ((Pi.single r (1 : L) : Fin n → L) j * (w i * M i j)) +
          t ^ 2 * ((Pi.single r (1 : L) : Fin n → L) i * (Pi.single r (1 : L) : Fin n → L) j * M i j) := fun i j => by
      dsimp only [w₀]; ring
    simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have ht1 : ∑ i : Fin n, (Pi.single r (1 : L) : Fin n → L) i * ∑ j : Fin n, w j * M i j =
        ∑ j : Fin n, M r j * w j := by
      rw [Finset.sum_eq_single r]
      · simp only [Pi.single_eq_same, one_mul]; refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    have ht2 : ∑ i : Fin n, ∑ j : Fin n, (Pi.single r (1 : L) : Fin n → L) j * (w i * M i j) =
        ∑ j : Fin n, M r j * w j := by
      rw [Finset.sum_comm, Finset.sum_eq_single r]
      · simp only [Pi.single_eq_same, one_mul]
        refine Finset.sum_congr rfl fun i _ => by rw [hMsymm i r, mul_comm]
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have ht3 : ∑ i : Fin n, ∑ j : Fin n,
        (Pi.single r (1 : L) : Fin n → L) i * (Pi.single r (1 : L) : Fin n → L) j * M i j = M r r := by
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single r]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [ht1, ht2, ht3]; ring
  rw [hexpand] at hQw₀
  have hDw : ∑ j : Fin n, D j * w j =
      (2 / p r) * (∑ j : Fin n, M r j * w j) - (M r r / p r ^ 2) * P := by
    simp only [D, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => by ring
    · dsimp only [P]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hDw]
  have hQ_eq : ∑ i : Fin n, ∑ j : Fin n, w i * w j * M i j =
      2 * t * (∑ j : Fin n, M r j * w j) - t ^ 2 * M r r := by
    linear_combination hQw₀
  rw [hQ_eq]; dsimp only [t]
  field_simp [hpr]

/-- Helper: in `CharZero`, a quadratic function `a * t^2 + b * t + c` with `c ≠ 0` cannot vanish
at all three points `t = 0, 1, 2` — more generally, if `(a * t^2 + b * t + c) * (d * t + e) = 0`
for `t = 0, 1, 2, 3` and `c ≠ 0`, then `d = 0 ∧ e = 0`. -/
lemma linear_eq_zero_of_mul_quad_eq_zero [CharZero L] {a b c d e : L} (hc : c ≠ 0)
    (h : ∀ t : L, (a * t ^ 2 + b * t + c) * (d * t + e) = 0) : d = 0 ∧ e = 0 := by
  have he : e = 0 := by
    have h0 := h 0; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_add] at h0
    exact (mul_eq_zero.mp h0).resolve_left hc
  refine ⟨?_, he⟩
  by_contra hd
  have hq : ∀ t : L, t ≠ 0 → a * t ^ 2 + b * t + c = 0 := fun t ht => by
    have ht0 := h t; rw [he, add_zero] at ht0
    exact (mul_eq_zero.mp ht0).resolve_right (mul_ne_zero hd ht)
  have h1 := hq 1 one_ne_zero
  have h2 := hq 2 two_ne_zero
  have h3 := hq 3 (by norm_num)
  have hc0 : c = 0 := by linear_combination 3 * h1 - 3 * h2 + h3
  exact hc hc0

/-- **Core §23.1 quadratic-cross vanishing lemma on `H` (in `CharZero`)**:
for `G = ![κ, -κ, κ, 0, 0, 0]` (`κ ≠ 0`), let `p : Fin 6 → L` satisfy `p 0 + p 1 + p 2 = 0` and
`p 3 + p 4 + p 5 = 0`, and let `M : Fin 6 → Fin 6 → L` be symmetric (`M i j = M j i`).
If `p ≠ 0` and the quadratic form `Q(w) = ∑ i, ∑ j, w i * w j * M i j` satisfies
`Q(V_u v) * P(V_k v) = Q(V_k v) * P(V_u v)` for all `u, k : Fin 4` and `v : Fin 10 → L`,
then `Q = 0` identically on `Fin 6 → L`! -/
theorem alternating_H_quad_eq_zero_of_cross [CharZero L] {κ : L} (hκ : κ ≠ 0)
    (p : Fin 6 → L) (hp_ne : p ≠ 0)
    (hsumL : p 0 + p 1 + p 2 = 0) (hsumR : p 3 + p 4 + p 5 = 0)
    (M : Fin 6 → Fin 6 → L) (hMsymm : ∀ i j, M i j = M j i)
    (hcross : ∀ (u k : Fin 4) (v : Fin 10 → L),
      (∑ i : Fin 6, ∑ j : Fin 6,
          upperJetMap ![κ, -κ, κ, 0, 0, 0] u v i.succ *
            upperJetMap ![κ, -κ, κ, 0, 0, 0] u v j.succ * M i j) *
        (∑ i : Fin 6, p i * upperJetMap ![κ, -κ, κ, 0, 0, 0] k v i.succ) =
      (∑ i : Fin 6, ∑ j : Fin 6,
          upperJetMap ![κ, -κ, κ, 0, 0, 0] k v i.succ *
            upperJetMap ![κ, -κ, κ, 0, 0, 0] k v j.succ * M i j) *
        (∑ i : Fin 6, p i * upperJetMap ![κ, -κ, κ, 0, 0, 0] u v i.succ)) :
    ∀ w : Fin 6 → L, ∑ i : Fin 6, ∑ j : Fin 6, w i * w j * M i j = 0 := by
  let G : Fin 6 → L := ![κ, -κ, κ, 0, 0, 0]
  let P : (Fin 6 → L) → L := fun w => ∑ i : Fin 6, p i * w i
  let Q : (Fin 6 → L) → L := fun w => ∑ i : Fin 6, ∑ j : Fin 6, w i * w j * M i j
  let proj : Fin 4 → (Fin 10 → L) → (Fin 6 → L) := fun u v k => upperJetMap G u v k.succ
  have hproj_add : ∀ (u : Fin 4) (v₁ v₂ : Fin 10 → L), proj u (v₁ + v₂) = proj u v₁ + proj u v₂ := by
    intro u v₁ v₂; funext k; exact congrFun (upperJetMap_add G u v₁ v₂) k.succ
  have hproj_smul : ∀ (u : Fin 4) (t : L) (v : Fin 10 → L), proj u (t • v) = t • proj u v := by
    intro u t v; funext k; exact congrFun (upperJetMap_smul G u t v) k.succ
  have hproj_sec : ∀ (u : Fin 4) (w : Fin 6 → L), proj u (alternatingSecH κ u w) = w := by
    intro u w; funext k
    have h1 := congrFun (upperJetMap_alternating_secH hκ u w) k.succ
    fin_cases k <;> simpa [proj, G, alternatingEmbedH] using h1
  have hP_add : ∀ w₁ w₂ : Fin 6 → L, P (w₁ + w₂) = P w₁ + P w₂ := fun w₁ w₂ => by
    simp only [P, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hP_smul : ∀ (t : L) (w : Fin 6 → L), P (t • w) = t * P w := fun t w => by
    simp only [P, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hQ_line : ∀ (w₀ w₁ : Fin 6 → L) (t : L),
      Q (w₀ + t • w₁) = Q w₁ * t ^ 2 + (2 * ∑ i : Fin 6, ∑ j : Fin 6, w₀ i * w₁ j * M i j) * t + Q w₀ := by
    intro w₀ w₁ t
    have hexp : ∀ i j : Fin 6,
        (w₀ i + t * w₁ i) * (w₀ j + t * w₁ j) * M i j =
          (w₁ i * w₁ j * M i j) * t ^ 2 + (w₀ i * w₁ j * M i j + w₁ i * w₀ j * M i j) * t +
            w₀ i * w₀ j * M i j := fun i j => by ring
    simp only [Q, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hexp, Finset.sum_add_distrib,
      ← Finset.sum_mul]
    congr 1; congr 1; congr 1
    have hsym : ∑ i : Fin 6, ∑ j : Fin 6, w₁ i * w₀ j * M i j =
        ∑ i : Fin 6, ∑ j : Fin 6, w₀ i * w₁ j * M i j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hMsymm j i]; ring
    rw [hsym]; ring
  -- Pick `r : Fin 6` with `p r ≠ 0`
  have hr_ex : ∃ r : Fin 6, p r ≠ 0 := by
    by_contra hall; push Not at hall; exact hp_ne (funext hall)
  obtain ⟨r, hpr⟩ := hr_ex
  -- Step 1: `Q` vanishes on `ker P`!
  have hQ_ker : ∀ w : Fin 6 → L, P w = 0 → Q w = 0 := by
    intro w hPw
    by_contra hQw
    set v₀ := alternatingSecH κ 0 w
    have hPv₀ : P (proj 0 v₀) = 0 := by rw [hproj_sec]; exact hPw
    have hQv₀ : Q (proj 0 v₀) ≠ 0 := by rw [hproj_sec]; exact hQw
    -- Show `ker(P ∘ proj 0) ⊆ ker(P ∘ proj k)` for every `k : Fin 4`
    have hker_sub : ∀ (k : Fin 4) (v : Fin 10 → L), P (proj 0 v) = 0 → P (proj k v) = 0 := by
      intro k v hPv0
      have hline : ∀ t : L,
          (Q (proj 0 v) * t ^ 2 +
            (2 * ∑ i : Fin 6, ∑ j : Fin 6, proj 0 v₀ i * proj 0 v j * M i j) * t +
            Q (proj 0 v₀)) *
          (P (proj k v) * t + P (proj k v₀)) = 0 := fun t => by
        have hc := hcross 0 k (v₀ + t • v)
        change Q (proj 0 (v₀ + t • v)) * P (proj k (v₀ + t • v)) =
          Q (proj k (v₀ + t • v)) * P (proj 0 (v₀ + t • v)) at hc
        simp only [hproj_add, hproj_smul, hP_add, hP_smul, hPv₀, hPv0,
          mul_zero, add_zero, hQ_line] at hc
        linear_combination hc
      exact (linear_eq_zero_of_mul_quad_eq_zero hQv₀ hline).1
    -- Since `P ∘ proj 0` is nonzero (at `secH κ 0 (Pi.single r 1)`), every `P ∘ proj k` is proportional to `P ∘ proj 0`!
    set vstar := alternatingSecH κ 0 (Pi.single r 1)
    have hPvstar : P (proj 0 vstar) = p r := by
      rw [hproj_sec]; dsimp only [P]; rw [Finset.sum_eq_single r]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hprop_k : ∀ (k : Fin 4) (v : Fin 10 → L),
        P (proj k v) = (P (proj k vstar) / p r) * P (proj 0 v) := fun k v => by
      let c' := P (proj 0 v) / p r
      have hker_v : P (proj 0 (v + (-c') • vstar)) = 0 := by
        rw [hproj_add, hproj_smul, hP_add, hP_smul, hPvstar]
        dsimp only [c']; rw [neg_mul, div_mul_cancel₀ _ hpr, add_neg_cancel]
      have h0 := hker_sub k (v + (-c') • vstar) hker_v
      rw [hproj_add, hproj_smul, hP_add, hP_smul] at h0
      dsimp only [c'] at h0
      have hmul : P (proj k v) - (P (proj k vstar) / p r) * P (proj 0 v) = 0 := by
        linear_combination h0
      exact sub_eq_zero.mp hmul
    -- Contradict `alternating_H_linear_proportional_eq_zero`!
    have hprop_all : ∀ (i j : Fin 4) (z w' : Fin 10 → L),
        P (proj i z) * P (proj j w') = P (proj j z) * P (proj i w') := fun i j z w' => by
      rw [hprop_k i z, hprop_k j w', hprop_k j z, hprop_k i w']; ring
    exact hp_ne (alternating_H_linear_proportional_eq_zero hκ p hsumL hsumR hprop_all)
  -- Step 2: Factor `Q(w) = P(w) * D(w)` via `quad_factor_of_ker_sub`!
  obtain ⟨D, hQD⟩ := quad_factor_of_ker_sub p hpr M hMsymm hQ_ker
  have hQD' : ∀ w : Fin 6 → L, Q w = P w * ∑ j : Fin 6, D j * w j := hQD
  -- Step 3: Show `∀ u k v, D(proj u v) = D(proj k v)` by cancelling `P(proj u) * P(proj k)`!
  have hD_eq : ∀ (u k : Fin 4) (v : Fin 10 → L),
      ∑ j : Fin 6, D j * proj u v j = ∑ j : Fin 6, D j * proj k v j := by
    intro u k v
    -- Pick `v*` with `P(proj u v*) ≠ 0` and `P(proj k v*) ≠ 0`
    set vu := alternatingSecH κ u (Pi.single r 1)
    set vk := alternatingSecH κ k (Pi.single r 1)
    have hP_vu : P (proj u vu) = p r := by
      rw [hproj_sec]; dsimp only [P]; rw [Finset.sum_eq_single r]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hP_vk : P (proj k vk) = p r := by
      rw [hproj_sec]; dsimp only [P]; rw [Finset.sum_eq_single r]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hex_vstar : ∃ vstar : Fin 10 → L, P (proj u vstar) ≠ 0 ∧ P (proj k vstar) ≠ 0 := by
      by_cases hku : P (proj k vu) ≠ 0
      · exact ⟨vu, by rwa [hP_vu], hku⟩
      · push Not at hku
        by_cases huk : P (proj u vk) ≠ 0
        · exact ⟨vk, huk, by rwa [hP_vk]⟩
        · push Not at huk
          refine ⟨vu + vk, ?_, ?_⟩
          · rw [hproj_add, hP_add, hP_vu, huk, add_zero]; exact hpr
          · rw [hproj_add, hP_add, hku, hP_vk, zero_add]; exact hpr
    obtain ⟨vstar, hPu_s, hPk_s⟩ := hex_vstar
    have hD_add : ∀ w₁ w₂ : Fin 6 → L,
        (∑ j : Fin 6, D j * (w₁ + w₂) j) = (∑ j : Fin 6, D j * w₁ j) + ∑ j : Fin 6, D j * w₂ j := by
      intro w₁ w₂; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    have hD_smul : ∀ (t : L) (w : Fin 6 → L),
        (∑ j : Fin 6, D j * (t • w) j) = t * ∑ j : Fin 6, D j * w j := by
      intro t w; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hline : ∀ t : L,
        ((P (proj u v) * P (proj k v)) * t ^ 2 +
          (P (proj u vstar) * P (proj k v) + P (proj u v) * P (proj k vstar)) * t +
          P (proj u vstar) * P (proj k vstar)) *
        (((∑ j : Fin 6, D j * proj u v j) - ∑ j : Fin 6, D j * proj k v j) * t +
          ((∑ j : Fin 6, D j * proj u vstar j) - ∑ j : Fin 6, D j * proj k vstar j)) = 0 := fun t => by
      have hc := hcross u k (vstar + t • v)
      change Q (proj u (vstar + t • v)) * P (proj k (vstar + t • v)) =
        Q (proj k (vstar + t • v)) * P (proj u (vstar + t • v)) at hc
      rw [hQD' (proj u (vstar + t • v)), hQD' (proj k (vstar + t • v)),
        hproj_add, hproj_smul, hproj_add, hproj_smul,
        hP_add, hP_smul, hP_add, hP_smul, hD_add, hD_smul, hD_add, hD_smul] at hc
      linear_combination hc
    exact sub_eq_zero.mp (linear_eq_zero_of_mul_quad_eq_zero (mul_ne_zero hPu_s hPk_s) hline).1
  -- Step 4: `alternating_H_linear_equal_eq_zero` forces `D = 0`, hence `Q = 0`!
  have hD_zero : D = 0 := alternating_H_linear_equal_eq_zero hκ D hD_eq
  intro w
  change Q w = 0
  rw [hQD' w, hD_zero]
  simp

end HyperplaneH

/-! ## Section 3: Unconditional Proposition 23.1 (`A₁ = α₀ H`) & equation (23.1) -/

/-- **Proposition 23.1 (complete, unconditional)**:
for ANY affine-binary D1 `GoodRule R` with `G 3 = G 4 = G 5 = 0` (so `G = ![κ, -κ, κ, 0, 0, 0]`
and `C₁ = 0` by `CubeTypeO2ResidualD1ReductionTaylor`), the first upper pivot satisfies `A₁ = α₀ H`:
`α 1 = α 2 = α 3 = 0`, `α 4 = -α 0 / κ`, `α 5 = α 0 / κ`, `α 6 = -α 0 / κ`! -/
theorem affine_binary_alternating_A1_eq_alpha0_H [CharZero K]
    {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    {κ c : K} (hκ : κ ≠ 0) (hL : levelPoly R ≠ 0)
    (hdvdR : (X 3 - C κ * X 1 - C c) ∣ levelPoly R)
    (hdvdL : (X 2 - C κ * X 0 - C c) ∣ levelPoly R)
    (hL2 :
      let L := LevelField K
      let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
      let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
      let y : L := algebraMap K L κ * p + algebraMap K L c
      let a : L := aeval (lowerLevel7 x p q) (pivot7Free R)
      let G : Fin 6 → L := fun k =>
        -(aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
          y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R))) / a
      G 3 = 0 ∧ G 4 = 0 ∧ G 5 = 0) :
    let L := LevelField K
    let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
    let p : L := emb (X 1); let q : L := emb (X 2)
    let y : L := algebraMap K L κ * p + algebraMap K L c
    let μ := upperLevel7 p q y
    let κL := algebraMap K L κ
    let α : Fin 7 → L := fun i => aeval μ (pderiv i (pivot7Free R))
    α 1 = 0 ∧ α 2 = 0 ∧ α 3 = 0 ∧
    α 4 = -(α 0 / κL) ∧ α 5 = α 0 / κL ∧ α 6 = -(α 0 / κL) := by
  intro L emb p q y μ κL α
  set x : L := emb (X 0)
  set a₄ : L := κL * q + algebraMap K L c
  set a : L := aeval (lowerLevel7 x p q) (pivot7Free R)
  set G : Fin 6 → L := fun k =>
    -(aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
      y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R))) / a
  have hκL : κL ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ (RingHom.injective (algebraMap K L))
      (mem_nonZeroDivisors_of_ne_zero hκ)
  have : CharZero L := charZero_of_injective_algebraMap (RingHom.injective (algebraMap K L))
  obtain ⟨ha_ne, hsol, hgrad, hupA, hα₀, _, _, hα123, hα0456⟩ :=
    affine_binary_generic_levelDatum hGood.1 hκ hL hdvdR hdvdL
  obtain ⟨hupB, _, _, _⟩ :=
    affine_binary_upper_identities hGood.1 hκ hL hdvdR hdvdL
  have hAlt := affine_binary_eq_alternating_of_level2_zero hGood hκ hL hdvdR hdvdL hL2
  have hC1 := affine_binary_alternating_C1_eq_zero hGood hκ hL hdvdR hdvdL hL2
  change a ≠ 0 at ha_ne
  change aeval (lowerLevel7 x p q) (const7Free R) + y * a = 0 at hsol
  change ∀ k : Fin 6, aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
    y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R)) = -(a * G k) at hgrad
  change aeval (upperLevel7 p q y) (pivot7Free R) = 0 at hupA
  change α 0 ≠ 0 at hα₀
  change α 1 + α 2 + α 3 = 0 at hα123
  change α 0 + κL * (α 4 + α 5 + α 6) = 0 at hα0456
  change aeval (upperLevel7 p q y) (const7Free R) = 0 at hupB
  change G = ![κL, -κL, κL, 0, 0, 0] at hAlt
  change ∀ j : Fin 7, aeval μ (pderiv j (const7Free R)) + a₄ * aeval μ (pderiv j (pivot7Free R)) = 0 at hC1
  -- Constant-gradient second-order identities for all 6 slots
  set Q₀ : Fin 7 → Fin 7 → L := fun i j =>
    aeval μ (pderiv i (pderiv j (const7Free R))) + a₄ * aeval μ (pderiv i (pderiv j (pivot7Free R)))
  have hQ₀_symm : ∀ i j : Fin 7, Q₀ i j = Q₀ j i := fun i j => by
    simp only [Q₀, pderiv_comm_fin i j]
  have hQ₀_diag : ∀ i : Fin 7, Q₀ i i = 0 := fun i => by
    have hBii : pderiv i (pderiv i (const7Free R)) = 0 :=
      pderiv_eq_zero_of_degreeOf_eq_zero (affine_decomp_var i (degreeOf_const7Free_le_one hGood.1 i)).2.1
    have hAii : pderiv i (pderiv i (pivot7Free R)) = 0 :=
      pderiv_eq_zero_of_degreeOf_eq_zero (affine_decomp_var i (degreeOf_pivot7Free_le_one hGood.1 i)).2.1
    simp [Q₀, hBii, hAii]
  have hC2_const : ∀ (k : Fin 6) (g : K), G k = algebraMap K L g →
      Q₀ 0 k.succ = -(algebraMap K L g * α 0) ∧
      Q₀ 1 k.succ + Q₀ 2 k.succ + Q₀ 3 k.succ = -(κL * α k.succ) := fun k g hgk => by
    have hg := hgrad k
    rw [hgk] at hg
    have hres := affine_binary_const_grad_C2_identities (g := g) hGood.1 hκ hL hdvdR hdvdL k hg
    exact ⟨hres.1, hres.2.1⟩
  have hc0 := hC2_const 0 κ (by rw [hAlt]; rfl)
  have hc1 := hC2_const 1 (-κ) (by rw [hAlt]; simp [κL])
  have hc2 := hC2_const 2 κ (by rw [hAlt]; rfl)
  have hc3 := hC2_const 3 0 (by rw [hAlt]; simp)
  have hc4 := hC2_const 4 0 (by rw [hAlt]; simp)
  have hc5 := hC2_const 5 0 (by rw [hAlt]; simp)
  -- Restricted linear form `pH` and quadratic matrix `M_H` on `H`
  let pH : Fin 6 → L := ![α 1, α 2, α 3, α 4 + α 0 / κL, α 5 - α 0 / κL, α 6 + α 0 / κL]
  have hpH_sumL : pH 0 + pH 1 + pH 2 = 0 := hα123
  have hpH_sumR : pH 3 + pH 4 + pH 5 = 0 := by
    change (α 4 + α 0 / κL) + (α 5 - α 0 / κL) + (α 6 + α 0 / κL) = 0
    have halg : ∀ (a0 k a4 a5 a6 : L), k ≠ 0 → a0 + k * (a4 + a5 + a6) = 0 →
        (a4 + a0 / k) + (a5 - a0 / k) + (a6 + a0 / k) = 0 := fun a0 k a4 a5 a6 hk h => by
      have hm : k * ((a4 + a0 / k) + (a5 - a0 / k) + (a6 + a0 / k)) = a0 + k * (a4 + a5 + a6) := by
        rw [mul_add, mul_add, mul_add, mul_sub, mul_add, mul_div_cancel₀ _ hk]; ring
      exact (mul_eq_zero.mp (hm.trans h)).resolve_left hk
    exact halg (α 0) κL (α 4) (α 5) (α 6) hκL hα0456
  -- Matrix `M_H` of `C₂(embedH κL w)` = `∑ i, ∑ j, w i * w j * M_H i j`
  let cH : Fin 6 → L := ![0, 0, 0, κL⁻¹, -κL⁻¹, κL⁻¹]
  let M_H : Fin 6 → Fin 6 → L := fun i j =>
    Q₀ i.succ j.succ + cH i * Q₀ 0 j.succ + cH j * Q₀ 0 i.succ
  have hMH_symm : ∀ i j : Fin 6, M_H i j = M_H j i := fun i j => by
    dsimp only [M_H]; rw [hQ₀_symm i.succ j.succ]; ring
  have hP_embed : ∀ w : Fin 6 → L,
      ∑ i : Fin 7, alternatingEmbedH κL w i * α i = ∑ i : Fin 6, pH i * w i := fun w => by
    simp only [Fin.sum_univ_seven, Fin.sum_univ_six, alternatingEmbedH, pH]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hQ_embed : ∀ w : Fin 6 → L,
      2 * ((polyJet₃L μ (alternatingEmbedH κL w) (const7Free R)).c2 +
        a₄ * (polyJet₃L μ (alternatingEmbedH κL w) (pivot7Free R)).c2) =
      ∑ i : Fin 6, ∑ j : Fin 6, w i * w j * M_H i j := fun w => by
    have hB2 := two_mul_polyJet₃L_c2 μ (alternatingEmbedH κL w) (const7Free R)
    have hA2 := two_mul_polyJet₃L_c2 μ (alternatingEmbedH κL w) (pivot7Free R)
    have hfull : 2 * ((polyJet₃L μ (alternatingEmbedH κL w) (const7Free R)).c2 +
        a₄ * (polyJet₃L μ (alternatingEmbedH κL w) (pivot7Free R)).c2) =
        ∑ i : Fin 7, ∑ j : Fin 7, alternatingEmbedH κL w i * alternatingEmbedH κL w j * Q₀ i j := by
      calc 2 * ((polyJet₃L μ (alternatingEmbedH κL w) (const7Free R)).c2 +
              a₄ * (polyJet₃L μ (alternatingEmbedH κL w) (pivot7Free R)).c2)
          = 2 * (polyJet₃L μ (alternatingEmbedH κL w) (const7Free R)).c2 +
            a₄ * (2 * (polyJet₃L μ (alternatingEmbedH κL w) (pivot7Free R)).c2) := by ring
        _ = (∑ i : Fin 7, ∑ j : Fin 7,
              alternatingEmbedH κL w i * alternatingEmbedH κL w j * aeval μ (pderiv i (pderiv j (const7Free R)))) +
            a₄ * (∑ i : Fin 7, ∑ j : Fin 7,
              alternatingEmbedH κL w i * alternatingEmbedH κL w j * aeval μ (pderiv i (pderiv j (pivot7Free R)))) := by
          rw [hB2, hA2]
        _ = _ := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by dsimp only [Q₀]; ring
    rw [hfull]
    have h0_eq : alternatingEmbedH κL w 0 = ∑ i : Fin 6, cH i * w i := by
      simp [alternatingEmbedH, cH, Fin.sum_univ_six, div_eq_inv_mul]
      ring
    rw [Fin.sum_univ_succ]
    conv_lhs => arg 1; rw [Fin.sum_univ_succ]
    conv_lhs => arg 2; arg 2; ext i; rw [Fin.sum_univ_succ]
    simp only [hQ₀_diag 0, mul_zero, zero_add]
    have hsucc : ∀ k : Fin 6, alternatingEmbedH κL w k.succ = w k := fun k => by
      fin_cases k <;> rfl
    simp only [hsucc, h0_eq]
    have hterm1 : ∑ j : Fin 6, (∑ i : Fin 6, cH i * w i) * w j * Q₀ 0 j.succ =
        ∑ i : Fin 6, ∑ j : Fin 6, w i * w j * (cH i * Q₀ 0 j.succ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hterm2 : ∑ i : Fin 6, w i * (∑ j : Fin 6, cH j * w j) * Q₀ i.succ 0 =
        ∑ i : Fin 6, ∑ j : Fin 6, w i * w j * (cH j * Q₀ 0 i.succ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by rw [hQ₀_symm i.succ 0]; ring
    conv_lhs => arg 1; rw [hterm1]
    conv_lhs => arg 2; rw [Finset.sum_add_distrib]; arg 1; rw [hterm2]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      dsimp only [M_H]; ring
  -- Now prove `pH = 0`!
  have hpH_zero : pH = 0 := by
    by_contra hpH_ne
    have hcrossH : ∀ (u k : Fin 4) (v : Fin 10 → L),
        (∑ i : Fin 6, ∑ j : Fin 6,
            upperJetMap ![κL, -κL, κL, 0, 0, 0] u v i.succ *
              upperJetMap ![κL, -κL, κL, 0, 0, 0] u v j.succ * M_H i j) *
          (∑ i : Fin 6, pH i * upperJetMap ![κL, -κL, κL, 0, 0, 0] k v i.succ) =
        (∑ i : Fin 6, ∑ j : Fin 6,
            upperJetMap ![κL, -κL, κL, 0, 0, 0] k v i.succ *
              upperJetMap ![κL, -κL, κL, 0, 0, 0] k v j.succ * M_H i j) *
          (∑ i : Fin 6, pH i * upperJetMap ![κL, -κL, κL, 0, 0, 0] u v i.succ) := by
      intro u k v
      have hc3 := cleared_cross_order3 (a₄ := a₄) hGood ha_ne hsol hgrad hupA hupB hC1 u k v
      dsimp only at hc3
      rw [show upperLevel7 p q y = μ from rfl, hAlt] at hc3
      have hc3_2 := congrArg (fun z : L => 2 * z) hc3
      rw [← mul_assoc, ← mul_assoc] at hc3_2
      rw [upperJetMap_alternating_eq_embedH hκL u v, upperJetMap_alternating_eq_embedH hκL k v] at hc3_2
      rw [hQ_embed, hQ_embed, hP_embed, hP_embed] at hc3_2
      exact hc3_2
    have hQ_zero := alternating_H_quad_eq_zero_of_cross hκL pH hpH_ne hpH_sumL hpH_sumR M_H hMH_symm hcrossH
    -- Extract `M_H i j = 0` for all `i ≠ j` (polarization of `Q = 0`)!
    have hMH_zero : ∀ i j : Fin 6, M_H i j = 0 := by
      have hdiag : ∀ i : Fin 6, M_H i i = 0 := fun i => by
        have h1 := hQ_zero (Pi.single i 1)
        rw [Finset.sum_eq_single i] at h1
        · rw [Finset.sum_eq_single i] at h1
          · simpa using h1
          · intro j _ hj; simp [Pi.single_eq_of_ne hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      intro i j
      by_cases hij : i = j
      · subst hij; exact hdiag i
      · have h1 := hQ_zero (Pi.single i 1 + Pi.single j 1)
        set wij : Fin 6 → L := Pi.single i (1 : L) + Pi.single j 1
        have hcalc : ∑ a' : Fin 6, ∑ b' : Fin 6, wij a' * wij b' * M_H a' b' = 2 * M_H i j := by
          have hs : ∀ f : Fin 6 → L, ∑ a' : Fin 6, wij a' * f a' = f i + f j := fun f => by
            simp only [wij, Pi.add_apply, add_mul, Finset.sum_add_distrib]
            rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
            · simp
            · intro b _ hb; simp [Pi.single_eq_of_ne hb]
            · intro h; exact absurd (Finset.mem_univ _) h
            · intro a _ ha; simp [Pi.single_eq_of_ne ha]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hinner : ∀ a' : Fin 6,
              ∑ b' : Fin 6, wij a' * wij b' * M_H a' b' = wij a' * (M_H a' i + M_H a' j) := fun a' => by
            calc _ = wij a' * ∑ b' : Fin 6, wij b' * M_H a' b' := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b' _ => by ring
              _ = _ := by rw [hs]
          simp only [hinner, hs, hdiag i, hdiag j, hMH_symm j i]; ring
        rw [hcalc] at h1
        exact (mul_eq_zero.mp h1).resolve_left two_ne_zero
    -- Now `M_H i j = 0` gives `Q₀ i.succ j.succ = -(cH i * Q₀ 0 j.succ + cH j * Q₀ 0 i.succ)`!
    -- Plugging into `hc0.2 .. hc5.2` forces `pH = 0`, contradiction!
    have hQij : ∀ i j : Fin 6, Q₀ i.succ j.succ = -(cH i * Q₀ 0 j.succ + cH j * Q₀ 0 i.succ) :=
      fun i j => eq_neg_of_add_eq_zero_left (by dsimp only [M_H] at hMH_zero; linear_combination hMH_zero i j)
    have hα1 : α 1 = 0 := by
      have h := hc0.2
      change Q₀ (Fin.succ 0) (Fin.succ 0) + Q₀ (Fin.succ 1) (Fin.succ 0) + Q₀ (Fin.succ 2) (Fin.succ 0) = -(κL * α 1) at h
      rw [hQij 0 0, hQij 1 0, hQij 2 0] at h
      simp only [cH, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero, neg_zero] at h
      exact (mul_eq_zero.mp (neg_eq_zero.mp h.symm)).resolve_left hκL
    have hα2 : α 2 = 0 := by
      have h := hc1.2
      change Q₀ (Fin.succ 0) (Fin.succ 1) + Q₀ (Fin.succ 1) (Fin.succ 1) + Q₀ (Fin.succ 2) (Fin.succ 1) = -(κL * α 2) at h
      rw [hQij 0 1, hQij 1 1, hQij 2 1] at h
      simp only [cH, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero, neg_zero] at h
      exact (mul_eq_zero.mp (neg_eq_zero.mp h.symm)).resolve_left hκL
    have hα3 : α 3 = 0 := by
      have h := hc2.2
      change Q₀ (Fin.succ 0) (Fin.succ 2) + Q₀ (Fin.succ 1) (Fin.succ 2) + Q₀ (Fin.succ 2) (Fin.succ 2) = -(κL * α 3) at h
      rw [hQij 0 2, hQij 1 2, hQij 2 2] at h
      simp only [cH, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero, neg_zero] at h
      exact (mul_eq_zero.mp (neg_eq_zero.mp h.symm)).resolve_left hκL
    have hα4 : α 4 + α 0 / κL = 0 := by
      have h := hc3.2
      change Q₀ (Fin.succ 0) (Fin.succ 3) + Q₀ (Fin.succ 1) (Fin.succ 3) + Q₀ (Fin.succ 2) (Fin.succ 3) = -(κL * α 4) at h
      rw [hQij 0 3, hQij 1 3, hQij 2 3] at h
      simp only [cH, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, zero_add] at h
      rw [hc0.1, hc1.1, hc2.1] at h
      simp only [map_neg] at h
      have h1 : κL⁻¹ * (κL * α 0) = α 0 := inv_mul_cancel_left₀ hκL (α 0)
      have hmul : κL * (α 4 + α 0 / κL) = 0 := by
        rw [mul_add, mul_div_cancel₀ _ hκL]; linear_combination h - h1
      exact (mul_eq_zero.mp hmul).resolve_left hκL
    have hα5 : α 5 - α 0 / κL = 0 := by
      have h := hc4.2
      change Q₀ (Fin.succ 0) (Fin.succ 4) + Q₀ (Fin.succ 1) (Fin.succ 4) + Q₀ (Fin.succ 2) (Fin.succ 4) = -(κL * α 5) at h
      rw [hQij 0 4, hQij 1 4, hQij 2 4] at h
      simp only [cH, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, zero_add] at h
      rw [hc0.1, hc1.1, hc2.1] at h
      simp only [map_neg] at h
      have h1 : κL⁻¹ * (κL * α 0) = α 0 := inv_mul_cancel_left₀ hκL (α 0)
      have hmul : κL * (α 5 - α 0 / κL) = 0 := by
        rw [mul_sub, mul_div_cancel₀ _ hκL]; linear_combination h + h1
      exact (mul_eq_zero.mp hmul).resolve_left hκL
    have hα6 : α 6 + α 0 / κL = 0 := by
      have h := hc5.2
      change Q₀ (Fin.succ 0) (Fin.succ 5) + Q₀ (Fin.succ 1) (Fin.succ 5) + Q₀ (Fin.succ 2) (Fin.succ 5) = -(κL * α 6) at h
      rw [hQij 0 5, hQij 1 5, hQij 2 5] at h
      simp only [cH, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, zero_add] at h
      rw [hc0.1, hc1.1, hc2.1] at h
      simp only [map_neg] at h
      have h1 : κL⁻¹ * (κL * α 0) = α 0 := inv_mul_cancel_left₀ hκL (α 0)
      have hmul : κL * (α 6 + α 0 / κL) = 0 := by
        rw [mul_add, mul_div_cancel₀ _ hκL]; linear_combination h - h1
      exact (mul_eq_zero.mp hmul).resolve_left hκL
    apply hpH_ne
    ext j; fin_cases j <;> simp [pH, hα1, hα2, hα3, hα4, hα5, hα6]
  -- Extract the 6 coordinates from `pH = 0`!
  have hp0 := congrFun hpH_zero 0
  have hp1 := congrFun hpH_zero 1
  have hp2 := congrFun hpH_zero 2
  have hp3 := congrFun hpH_zero 3
  have hp4 := congrFun hpH_zero 4
  have hp5 := congrFun hpH_zero 5
  simp only [pH, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hp0 hp1 hp2 hp3 hp4 hp5
  exact ⟨hp0, hp1, hp2, eq_neg_of_add_eq_zero_left hp3, sub_eq_zero.mp hp4, eq_neg_of_add_eq_zero_left hp5⟩

/-- **Equation (23.1) (complete, unconditional)**:
in the alternating D1 residue (`G 3 = G 4 = G 5 = 0`), the quadratic upper numerator `C₂` has:
1. Exact base coefficients: `Q₀ 0 1 = -κ α₀`, `Q₀ 0 2 = κ α₀`, `Q₀ 0 3 = -κ α₀`,
   `Q₀ 0 4 = Q₀ 0 5 = Q₀ 0 6 = 0`;
2. Zero pure left and pure right blocks:
   `Q₀ 1 2 = Q₀ 1 3 = Q₀ 2 3 = 0` and `Q₀ 4 5 = Q₀ 4 6 = Q₀ 5 6 = 0`;
3. Vanishing row and column sums of the reduced `3 × 3` left-right block
   `M_LR i j := Q₀ i.succ (j + 3).succ - sgn i * sgn j * α₀` (`sgn = ![1, -1, 1]`),
   so `C₂|_H = (X₁ - X₃, X₂ - X₃) M (X₄ - X₆, X₅ - X₆)ᵀ` for a `2 × 2` matrix `M`. -/
theorem affine_binary_alternating_C2_bilinear_H [CharZero K]
    {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    {κ c : K} (hκ : κ ≠ 0) (hL : levelPoly R ≠ 0)
    (hdvdR : (X 3 - C κ * X 1 - C c) ∣ levelPoly R)
    (hdvdL : (X 2 - C κ * X 0 - C c) ∣ levelPoly R)
    (hL2 :
      let L := LevelField K
      let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
      let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
      let y : L := algebraMap K L κ * p + algebraMap K L c
      let a : L := aeval (lowerLevel7 x p q) (pivot7Free R)
      let G : Fin 6 → L := fun k =>
        -(aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
          y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R))) / a
      G 3 = 0 ∧ G 4 = 0 ∧ G 5 = 0) :
    let L := LevelField K
    let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
    let p : L := emb (X 1); let q : L := emb (X 2)
    let y : L := algebraMap K L κ * p + algebraMap K L c
    let a₄ : L := algebraMap K L κ * q + algebraMap K L c
    let μ := upperLevel7 p q y
    let κL := algebraMap K L κ
    let α₀ := aeval μ (pderiv 0 (pivot7Free R))
    let Q₀ : Fin 7 → Fin 7 → L := fun i j =>
      aeval μ (pderiv i (pderiv j (const7Free R))) + a₄ * aeval μ (pderiv i (pderiv j (pivot7Free R)))
    -- 1. Base coefficients
    (Q₀ 0 1 = -(κL * α₀) ∧ Q₀ 0 2 = κL * α₀ ∧ Q₀ 0 3 = -(κL * α₀) ∧
      Q₀ 0 4 = 0 ∧ Q₀ 0 5 = 0 ∧ Q₀ 0 6 = 0) ∧
    -- 2. Pure left and pure right blocks vanish
    (Q₀ 1 2 = 0 ∧ Q₀ 1 3 = 0 ∧ Q₀ 2 3 = 0 ∧
      Q₀ 4 5 = 0 ∧ Q₀ 4 6 = 0 ∧ Q₀ 5 6 = 0) ∧
    -- 3. Mixed block row & column sums equal `±α₀` (so reduced `M_H` has zero row & column sums)
    (Q₀ 4 1 + Q₀ 5 1 + Q₀ 6 1 = α₀ ∧ Q₀ 4 2 + Q₀ 5 2 + Q₀ 6 2 = -α₀ ∧ Q₀ 4 3 + Q₀ 5 3 + Q₀ 6 3 = α₀ ∧
      Q₀ 1 4 + Q₀ 2 4 + Q₀ 3 4 = α₀ ∧ Q₀ 1 5 + Q₀ 2 5 + Q₀ 3 5 = -α₀ ∧ Q₀ 1 6 + Q₀ 2 6 + Q₀ 3 6 = α₀) := by
  intro L emb p q y a₄ μ κL α₀ Q₀
  set x : L := emb (X 0)
  set a : L := aeval (lowerLevel7 x p q) (pivot7Free R)
  set G : Fin 6 → L := fun k =>
    -(aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
      y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R))) / a
  have hκL : κL ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ (RingHom.injective (algebraMap K L))
      (mem_nonZeroDivisors_of_ne_zero hκ)
  have : CharZero L := charZero_of_injective_algebraMap (RingHom.injective (algebraMap K L))
  obtain ⟨_, _, hgrad, _, _, _, _, _, hα0456⟩ :=
    affine_binary_generic_levelDatum hGood.1 hκ hL hdvdR hdvdL
  have hAlt := affine_binary_eq_alternating_of_level2_zero hGood hκ hL hdvdR hdvdL hL2
  obtain ⟨hα1, hα2, hα3, hα4, hα5, hα6⟩ :=
    affine_binary_alternating_A1_eq_alpha0_H hGood hκ hL hdvdR hdvdL hL2
  change aeval μ (pderiv 1 (pivot7Free R)) = 0 at hα1
  change aeval μ (pderiv 2 (pivot7Free R)) = 0 at hα2
  change aeval μ (pderiv 3 (pivot7Free R)) = 0 at hα3
  change aeval μ (pderiv 4 (pivot7Free R)) = -(α₀ / κL) at hα4
  change aeval μ (pderiv 5 (pivot7Free R)) = α₀ / κL at hα5
  change aeval μ (pderiv 6 (pivot7Free R)) = -(α₀ / κL) at hα6
  change ∀ k : Fin 6, aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
    y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R)) = -(a * G k) at hgrad
  change G = ![κL, -κL, κL, 0, 0, 0] at hAlt
  change α₀ + κL * (aeval μ (pderiv 4 (pivot7Free R)) + aeval μ (pderiv 5 (pivot7Free R)) +
    aeval μ (pderiv 6 (pivot7Free R))) = 0 at hα0456
  have hQ₀_symm : ∀ i j : Fin 7, Q₀ i j = Q₀ j i := fun i j => by
    simp only [Q₀, pderiv_comm_fin i j]
  have hQ₀_diag : ∀ i : Fin 7, Q₀ i i = 0 := fun i => by
    have hBii : pderiv i (pderiv i (const7Free R)) = 0 :=
      pderiv_eq_zero_of_degreeOf_eq_zero (affine_decomp_var i (degreeOf_const7Free_le_one hGood.1 i)).2.1
    have hAii : pderiv i (pderiv i (pivot7Free R)) = 0 :=
      pderiv_eq_zero_of_degreeOf_eq_zero (affine_decomp_var i (degreeOf_pivot7Free_le_one hGood.1 i)).2.1
    simp [Q₀, hBii, hAii]
  have hC2_const : ∀ (k : Fin 6) (g : K), G k = algebraMap K L g →
      Q₀ 0 k.succ = -(algebraMap K L g * α₀) ∧
      Q₀ 1 k.succ + Q₀ 2 k.succ + Q₀ 3 k.succ = -(κL * aeval μ (pderiv k.succ (pivot7Free R))) ∧
      Q₀ 4 k.succ + Q₀ 5 k.succ + Q₀ 6 k.succ =
        -(algebraMap K L g * (aeval μ (pderiv 4 (pivot7Free R)) +
          aeval μ (pderiv 5 (pivot7Free R)) + aeval μ (pderiv 6 (pivot7Free R)))) := fun k g hgk => by
    have hg := hgrad k; rw [hgk] at hg
    exact affine_binary_const_grad_C2_identities (g := g) hGood.1 hκ hL hdvdR hdvdL k hg
  have hc0 := hC2_const 0 κ (by rw [hAlt]; rfl)
  have hc1 := hC2_const 1 (-κ) (by rw [hAlt]; simp [κL])
  have hc2 := hC2_const 2 κ (by rw [hAlt]; rfl)
  have hc3 := hC2_const 3 0 (by rw [hAlt]; simp)
  have hc4 := hC2_const 4 0 (by rw [hAlt]; simp)
  have hc5 := hC2_const 5 0 (by rw [hAlt]; simp)
  have hbase : Q₀ 0 1 = -(κL * α₀) ∧ Q₀ 0 2 = κL * α₀ ∧ Q₀ 0 3 = -(κL * α₀) ∧
      Q₀ 0 4 = 0 ∧ Q₀ 0 5 = 0 ∧ Q₀ 0 6 = 0 := by
    refine ⟨hc0.1, ?_, hc2.1, ?_, ?_, ?_⟩
    · have := hc1.1; change Q₀ 0 2 = -(algebraMap K L (-κ) * α₀) at this
      rw [map_neg, neg_mul, neg_neg] at this; exact this
    · simpa using hc3.1
    · simpa using hc4.1
    · simpa using hc5.1
  -- Pure left block: `Q₀ 1 2 + Q₀ 1 3 = 0`, `Q₀ 1 2 + Q₀ 2 3 = 0`, `Q₀ 1 3 + Q₀ 2 3 = 0`
  have hL_1 : Q₀ 1 2 + Q₀ 1 3 = 0 := by
    have := hc0.2.1
    change Q₀ 1 1 + Q₀ 2 1 + Q₀ 3 1 = -(κL * aeval μ (pderiv 1 (pivot7Free R))) at this
    rw [hQ₀_diag 1, hQ₀_symm 2 1, hQ₀_symm 3 1, hα1, mul_zero, neg_zero, zero_add] at this
    exact this
  have hL_2 : Q₀ 1 2 + Q₀ 2 3 = 0 := by
    have := hc1.2.1
    change Q₀ 1 2 + Q₀ 2 2 + Q₀ 3 2 = -(κL * aeval μ (pderiv 2 (pivot7Free R))) at this
    rw [hQ₀_diag 2, hQ₀_symm 3 2, hα2, mul_zero, neg_zero, add_zero] at this
    exact this
  have hL_3 : Q₀ 1 3 + Q₀ 2 3 = 0 := by
    have := hc2.2.1
    change Q₀ 1 3 + Q₀ 2 3 + Q₀ 3 3 = -(κL * aeval μ (pderiv 3 (pivot7Free R))) at this
    rw [hQ₀_diag 3, hα3, mul_zero, neg_zero, add_zero] at this
    exact this
  have hQ12 : Q₀ 1 2 = 0 := (mul_eq_zero.mp (by linear_combination hL_1 + hL_2 - hL_3 : 2 * Q₀ 1 2 = 0)).resolve_left two_ne_zero
  have hQ13 : Q₀ 1 3 = 0 := by linear_combination hL_1 - hQ12
  have hQ23 : Q₀ 2 3 = 0 := by linear_combination hL_2 - hQ12
  -- Pure right block: `Q₀ 4 5 + Q₀ 4 6 = 0`, `Q₀ 4 5 + Q₀ 5 6 = 0`, `Q₀ 4 6 + Q₀ 5 6 = 0`
  have hR_4 : Q₀ 4 5 + Q₀ 4 6 = 0 := by
    have := hc3.2.2
    change Q₀ 4 4 + Q₀ 5 4 + Q₀ 6 4 = _ at this
    simp only [hQ₀_diag 4, hQ₀_symm 5 4, hQ₀_symm 6 4, map_zero, zero_mul, neg_zero, zero_add] at this
    exact this
  have hR_5 : Q₀ 4 5 + Q₀ 5 6 = 0 := by
    have := hc4.2.2
    change Q₀ 4 5 + Q₀ 5 5 + Q₀ 6 5 = _ at this
    simp only [hQ₀_diag 5, hQ₀_symm 6 5, map_zero, zero_mul, neg_zero, add_zero] at this
    exact this
  have hR_6 : Q₀ 4 6 + Q₀ 5 6 = 0 := by
    have := hc5.2.2
    change Q₀ 4 6 + Q₀ 5 6 + Q₀ 6 6 = _ at this
    simp only [hQ₀_diag 6, map_zero, zero_mul, neg_zero, add_zero] at this
    exact this
  have hQ45 : Q₀ 4 5 = 0 := (mul_eq_zero.mp (by linear_combination hR_4 + hR_5 - hR_6 : 2 * Q₀ 4 5 = 0)).resolve_left two_ne_zero
  have hQ46 : Q₀ 4 6 = 0 := by linear_combination hR_4 - hQ45
  have hQ56 : Q₀ 5 6 = 0 := by linear_combination hR_5 - hQ45
  -- Mixed block row & column sums
  have hmix : Q₀ 4 1 + Q₀ 5 1 + Q₀ 6 1 = α₀ ∧ Q₀ 4 2 + Q₀ 5 2 + Q₀ 6 2 = -α₀ ∧
      Q₀ 4 3 + Q₀ 5 3 + Q₀ 6 3 = α₀ ∧ Q₀ 1 4 + Q₀ 2 4 + Q₀ 3 4 = α₀ ∧
      Q₀ 1 5 + Q₀ 2 5 + Q₀ 3 5 = -α₀ ∧ Q₀ 1 6 + Q₀ 2 6 + Q₀ 3 6 = α₀ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := hc0.2.2
      change Q₀ 4 1 + Q₀ 5 1 + Q₀ 6 1 = -(κL * _) at this
      linear_combination this - hα0456
    · have := hc1.2.2
      change Q₀ 4 2 + Q₀ 5 2 + Q₀ 6 2 = -(algebraMap K L (-κ) * _) at this
      rw [map_neg, neg_mul, neg_neg] at this
      linear_combination this + hα0456
    · have := hc2.2.2
      change Q₀ 4 3 + Q₀ 5 3 + Q₀ 6 3 = -(κL * _) at this
      linear_combination this - hα0456
    · have := hc3.2.1; change Q₀ 1 4 + Q₀ 2 4 + Q₀ 3 4 = -(κL * aeval μ (pderiv 4 (pivot7Free R))) at this
      rw [hα4, mul_neg, neg_neg, mul_div_cancel₀ _ hκL] at this; exact this
    · have := hc4.2.1; change Q₀ 1 5 + Q₀ 2 5 + Q₀ 3 5 = -(κL * aeval μ (pderiv 5 (pivot7Free R))) at this
      rw [hα5, mul_div_cancel₀ _ hκL] at this; exact this
    · have := hc5.2.1; change Q₀ 1 6 + Q₀ 2 6 + Q₀ 3 6 = -(κL * aeval μ (pderiv 6 (pivot7Free R))) at this
      rw [hα6, mul_neg, neg_neg, mul_div_cancel₀ _ hκL] at this; exact this
  exact ⟨hbase, ⟨hQ12, hQ13, hQ23, hQ45, hQ46, hQ56⟩, hmix⟩

end IntegrableSystems.CubeType.O2ResidualD1ReductionAligned
