module

public import IntegrableSystems.Classification.CubeTypeO2ResidualD2MovingSetup
public import IntegrableSystems.Classification.CubeTypeO2ResidualWeightedCube
public import IntegrableSystems.Classification.CubeTypeReversalTransport

/-!
# Unconditional Mixed-Row Exclusion (`docs/conjectures/o2-rds-astra.md` §16, Theorem 16.3)

This module proves **Lemmas 16.1, 16.2, and Theorem 16.3** unconditionally (with zero external
hypotheses or CAS certificates):

1. **Polynomial rational-invariant rigidity (`mixed_rational_invariant_const`, Lemma 16.1)**:
   For `γ, u, v : L` all nonzero in a characteristic-zero field `L`, the three upper first-jet maps
   `mixedU γ u v 0` (`U₁`), `mixedU γ u v 1` (`U₂`), `mixedU γ u v 3` (`U₄`) are dominant
   (each admits an explicit linear right inverse) and have only constant common rational invariants:
   if `P, Q : MvPolynomial (Fin 7) L`, `Q ≠ 0`, and `P(U_i) Q(U_j) = P(U_j) Q(U_i)` for
   `(i, j) ∈ {(0, 1), (0, 3)}`, then `∃ θ : L, P = C θ * Q`.
2. **Finite Taylor obstruction & actual-rule exclusion (`false_of_mixed_lowerGrad_right`,
   Lemma 16.2 + Theorem 16.3)**:
   No multiaffine generically agreeing rule `R` has a regular lower level datum `(x, p, q, y₀)`
   with lower gradient `G = ![0, γ, -γ, u, 0, v]` (`γ u v ≠ 0`).
3. **Mirrored mixed row (`false_of_mixed_lowerGrad_left`)**:
   By the allowed direction-order reversal `Symmetry.gen 2` (`1 ↔ 3, 4 ↔ 6`), no multiaffine
   generically agreeing rule `R` has a regular lower level datum with lower gradient
   `G = ![a, -a, 0, u, 0, v]` (`a u v ≠ 0`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ResidualD2Moving

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2Thm5Statement
open IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2ConjS
open IntegrableSystems.CubeType.O2ConjS2
open IntegrableSystems.CubeType.O2ConjSInfra
open IntegrableSystems.CubeType.O2Residual
open IntegrableSystems.CubeType.O2ResidualFrame
open IntegrableSystems.CubeType.O2ResidualPivot
open IntegrableSystems.CubeType.O2ResidualWeighted
open IntegrableSystems.CubeType.O2ResidualWeightedDivisor
open IntegrableSystems.CubeType.O2ResidualD1Reduction
open IntegrableSystems.CubeType.O2ResidualD1DirectBridge
open IntegrableSystems.CubeType.O2ResidualWeightedCube
open IntegrableSystems.CubeType.ReversalTransport

noncomputable section

/-! ## Section 1: Characteristic-zero zero-derivative proportionality -/

section ZeroDerivProp

variable {L : Type*} [Field L] [CharZero L]

/-- Univariate core: in a characteristic-zero integral domain `D`, if `P, Q : Polynomial D` satisfy
`Q ≠ 0` and `P.derivative * Q = P * Q.derivative`, then `C Q.leadingCoeff * P = C P.leadingCoeff * Q`. -/
private theorem poly_prop_of_deriv_cross_eq {D : Type*} [CommRing D] [IsDomain D] [CharZero D]
    {P Q : Polynomial D} (hQ : Q ≠ 0) (h : P.derivative * Q = P * Q.derivative) :
    Polynomial.C Q.leadingCoeff * P = Polynomial.C P.leadingCoeff * Q := by
  by_cases hP : P = 0
  · subst hP; simp
  have hdeg_eq : ∀ {A B : Polynomial D}, A ≠ 0 → B ≠ 0 →
      A.derivative * B = A * B.derivative → A.natDegree = B.natDegree := by
    intro A B hA hB hAB
    by_cases h0 : A.natDegree = 0 ∧ B.natDegree = 0
    · omega
    have hpos : 1 ≤ A.natDegree + B.natDegree := by omega
    have hcoeff := congrArg (fun f : Polynomial D => f.coeff (A.natDegree + B.natDegree - 1)) hAB
    have hlhs : (A.derivative * B).coeff (A.natDegree + B.natDegree - 1) =
        (A.natDegree : D) * A.leadingCoeff * B.leadingCoeff := by
      by_cases hA0 : A.natDegree = 0
      · rw [hA0, Nat.cast_zero, zero_mul, zero_mul,
          Polynomial.eq_C_of_natDegree_eq_zero hA0, Polynomial.derivative_C, zero_mul,
          Polynomial.coeff_zero]
      · have hc : A.derivative.coeff (A.natDegree - 1) = (A.natDegree : D) * A.leadingCoeff := by
          rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (Nat.pos_of_ne_zero hA0),
            Polynomial.coeff_natDegree, mul_comm,
            show ((A.natDegree - 1 : ℕ) : D) + 1 = (A.natDegree : D) by
              exact_mod_cast Nat.sub_add_cancel (Nat.pos_of_ne_zero hA0)]
        have hne : A.derivative.coeff (A.natDegree - 1) ≠ 0 := by
          rw [hc]
          exact mul_ne_zero (Nat.cast_ne_zero.mpr hA0) (Polynomial.leadingCoeff_ne_zero.mpr hA)
        have hAd : A.derivative.natDegree = A.natDegree - 1 :=
          le_antisymm (Polynomial.natDegree_derivative_le A) (Polynomial.le_natDegree_of_ne_zero hne)
        have hAd_ne : A.derivative ≠ 0 := fun h0 => hne (by rw [h0, Polynomial.coeff_zero])
        have hsum : A.natDegree + B.natDegree - 1 = (A.derivative * B).natDegree := by
          rw [Polynomial.natDegree_mul hAd_ne hB, hAd]; omega
        rw [hsum, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul]
        have hlc : A.derivative.leadingCoeff = (A.natDegree : D) * A.leadingCoeff := by
          rw [Polynomial.leadingCoeff, hAd, hc]
        rw [hlc]
    have hrhs : (A * B.derivative).coeff (A.natDegree + B.natDegree - 1) =
        (B.natDegree : D) * A.leadingCoeff * B.leadingCoeff := by
      rw [mul_comm]
      by_cases hB0 : B.natDegree = 0
      · rw [hB0, Nat.cast_zero, zero_mul, zero_mul,
          Polynomial.eq_C_of_natDegree_eq_zero hB0, Polynomial.derivative_C, zero_mul,
          Polynomial.coeff_zero]
      · have hc : B.derivative.coeff (B.natDegree - 1) = (B.natDegree : D) * B.leadingCoeff := by
          rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (Nat.pos_of_ne_zero hB0),
            Polynomial.coeff_natDegree, mul_comm,
            show ((B.natDegree - 1 : ℕ) : D) + 1 = (B.natDegree : D) by
              exact_mod_cast Nat.sub_add_cancel (Nat.pos_of_ne_zero hB0)]
        have hne : B.derivative.coeff (B.natDegree - 1) ≠ 0 := by
          rw [hc]
          exact mul_ne_zero (Nat.cast_ne_zero.mpr hB0) (Polynomial.leadingCoeff_ne_zero.mpr hB)
        have hBd : B.derivative.natDegree = B.natDegree - 1 :=
          le_antisymm (Polynomial.natDegree_derivative_le B) (Polynomial.le_natDegree_of_ne_zero hne)
        have hBd_ne : B.derivative ≠ 0 := fun h0 => hne (by rw [h0, Polynomial.coeff_zero])
        have hsum : A.natDegree + B.natDegree - 1 = (B.derivative * A).natDegree := by
          rw [Polynomial.natDegree_mul hBd_ne hA, hBd]; omega
        rw [hsum, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul]
        have hlc : B.derivative.leadingCoeff = (B.natDegree : D) * B.leadingCoeff := by
          rw [Polynomial.leadingCoeff, hBd, hc]
        rw [hlc]; ring
    rw [hlhs, hrhs] at hcoeff
    have hmul_eq : ((A.natDegree : D) - (B.natDegree : D)) * (A.leadingCoeff * B.leadingCoeff) = 0 := by
      linear_combination hcoeff
    have hlc_ne : A.leadingCoeff * B.leadingCoeff ≠ 0 :=
      mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hA) (Polynomial.leadingCoeff_ne_zero.mpr hB)
    exact Nat.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp hmul_eq).resolve_right hlc_ne))
  have hd : P.natDegree = Q.natDegree := hdeg_eq hP hQ h
  let R := Polynomial.C Q.leadingCoeff * P - Polynomial.C P.leadingCoeff * Q
  have hR_deriv : R.derivative * Q = R * Q.derivative := by
    simp only [R, Polynomial.derivative_sub, Polynomial.derivative_C_mul]
    linear_combination Polynomial.C Q.leadingCoeff * h
  by_contra hR_ne
  have hR0 : R ≠ 0 := sub_ne_zero.mpr hR_ne
  have hRd : R.natDegree = Q.natDegree := hdeg_eq hR0 hQ hR_deriv
  have hR_coeff : R.coeff Q.natDegree = 0 := by
    simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    rw [← hd, Polynomial.coeff_natDegree, hd, Polynomial.coeff_natDegree, mul_comm, sub_self]
  exact Polynomial.leadingCoeff_ne_zero.mpr hR0 (by rw [Polynomial.leadingCoeff, hRd, hR_coeff])

/-- Multivariate zero-derivative proportionality: if `P, Q : MvPolynomial (Fin (m + 1)) L`
satisfy `Q ≠ 0` and `pderiv i P * Q = P * pderiv i Q`, then there exist `a, b` with
`b ≠ 0`, `a.degreeOf i = 0`, `b.degreeOf i = 0`, and `b * P = a * Q`. -/
theorem mv_prop_of_pderiv_cross_eq {m : ℕ} {P Q : MvPolynomial (Fin (m + 1)) L}
    (i : Fin (m + 1)) (hQ : Q ≠ 0) (h : pderiv i P * Q = P * pderiv i Q) :
    ∃ a b : MvPolynomial (Fin (m + 1)) L,
      b ≠ 0 ∧ a.degreeOf i = 0 ∧ b.degreeOf i = 0 ∧ b * P = a * Q := by
  -- Swap variable `i` to `0`, apply `finSuccEquiv`, use `poly_prop_of_deriv_cross_eq`, swap back!
  let sw : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap 0 i
  let P' := rename sw P
  let Q' := rename sw Q
  have hQ' : Q' ≠ 0 := fun hz => hQ (rename_injective sw sw.injective (hz.trans (map_zero _).symm))
  have hpd_sw : ∀ F : MvPolynomial (Fin (m + 1)) L, pderiv 0 (rename sw F) = rename sw (pderiv i F) := by
    intro F
    rw [pderiv_rename_fin, Finset.sum_eq_single i]
    · simp [sw]
    · intro j _ hj
      have hne : sw j ≠ 0 := fun h0 => hj (sw.injective (h0.trans (by simp [sw])))
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have h' : pderiv 0 P' * Q' = P' * pderiv 0 Q' := by
    dsimp only [P', Q']
    rw [hpd_sw, hpd_sw, ← map_mul, ← map_mul, h]
  let e := finSuccEquiv L m
  have hQ_e : e Q' ≠ 0 := fun hz => hQ' (e.injective (hz.trans (map_zero _).symm))
  have hderiv_e : ∀ F : MvPolynomial (Fin (m + 1)) L, e (pderiv 0 F) = (e F).derivative := by
    intro F
    induction F using MvPolynomial.induction_on with
    | C c => simp [e, finSuccEquiv_apply]
    | add f g hf hg => simp [map_add, hf, hg]
    | mul_X f j hf =>
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hf, Polynomial.derivative_mul]
      by_cases hj : j = 0
      · subst hj; simp [e, finSuccEquiv_X_zero]; ring
      · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj
        simp [e, finSuccEquiv_X_succ, pderiv_X, Ne.symm (Fin.succ_ne_zero k), Polynomial.derivative_C]
        ring
  have h_poly : (e P').derivative * e Q' = e P' * (e Q').derivative := by
    rw [← hderiv_e, ← hderiv_e, ← map_mul, ← map_mul, h']
  have hprop := poly_prop_of_deriv_cross_eq hQ_e h_poly
  let a₀ : MvPolynomial (Fin m) L := (e P').leadingCoeff
  let b₀ : MvPolynomial (Fin m) L := (e Q').leadingCoeff
  have hb₀_ne : b₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_e
  let a' : MvPolynomial (Fin (m + 1)) L := rename Fin.succ a₀
  let b' : MvPolynomial (Fin (m + 1)) L := rename Fin.succ b₀
  have he_C : ∀ f : MvPolynomial (Fin m) L, e (rename Fin.succ f) = Polynomial.C f := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C c => simp [e, finSuccEquiv_apply]
    | add f g hf hg => simp [map_add, hf, hg]
    | mul_X f j hf => simp [map_mul, hf, e, finSuccEquiv_X_succ]
  have hmul' : b' * P' = a' * Q' := by
    apply e.injective
    rw [map_mul, map_mul, he_C, he_C]
    exact hprop
  let a := rename sw a'
  let b := rename sw b'
  have hsw_id : ∀ x, sw (sw x) = x := Equiv.swap_apply_self 0 i
  have hren_sw_sw : ∀ F : MvPolynomial (Fin (m + 1)) L, rename sw (rename sw F) = F := fun F => by
    rw [rename_rename, show (sw : Fin (m + 1) → Fin (m + 1)) ∘ sw = id from funext hsw_id, rename_id, AlgHom.id_apply]
  have hb_ne : b ≠ 0 := fun hz =>
    hb₀_ne (rename_injective Fin.succ (Fin.succ_injective _)
      ((rename_injective sw sw.injective (hz.trans (map_zero _).symm)).trans (map_zero _).symm))
  have hdeg0 : ∀ f : MvPolynomial (Fin m) L, (rename sw (rename Fin.succ f)).degreeOf i = 0 := by
    intro f
    refine degreeOf_eq_zero_of_notMem fun hm => ?_
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp (vars_rename sw (rename Fin.succ f) hm)
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (vars_rename Fin.succ f hj)
    have : (k.succ : Fin (m + 1)) = 0 := sw.injective (hji.trans (by simp [sw]))
    exact Fin.succ_ne_zero k this
  refine ⟨a, b, hb_ne, hdeg0 a₀, hdeg0 b₀, ?_⟩
  have := congrArg (rename sw) hmul'
  simpa only [a, b, P', Q', map_mul, hren_sw_sw] using this

end ZeroDerivProp

/-! ## Section 2: Lemma 16.1 — Rational-invariant rigidity for `(U₁, U₂, U₄)` -/

section MixedRigidity

variable {L : Type*} [Field L]

/-- The four lower-cube linear exit deviations `P, Q, R, S` for lower gradient
`G = (0, γ, -γ; u, 0, v)` in `SrcPoly L = MvPolynomial (Fin 10) L`. -/
def mixedP (γ u v : L) : Fin 4 → SrcPoly L :=
  ![C γ * (X 1 - X 2) + C u * X 4 + C v * X 7,
    C γ * (X 1 - X 3) + C u * X 4 + C v * X 8,
    C γ * (X 2 - X 3) + C u * X 5 + C v * X 9,
    C γ * (X 2 - X 3) + C u * X 7 + C v * X 9]

/-- The four upper first-jet maps `U₁, U₂, U₃, U₄ : Fin 7 → SrcPoly L` of (16.1)
for lower gradient `(0, γ, -γ; u, 0, v)`. -/
def mixedU (γ u v : L) : Fin 4 → Fin 7 → SrcPoly L :=
  ![![X 0, X 4, X 5, X 6, mixedP γ u v 0, mixedP γ u v 1, mixedP γ u v 2],
    ![X 1, X 4, X 7, X 8, mixedP γ u v 0, mixedP γ u v 1, mixedP γ u v 3],
    ![X 2, X 5, X 7, X 9, mixedP γ u v 0, mixedP γ u v 2, mixedP γ u v 3],
    ![X 3, X 6, X 8, X 9, mixedP γ u v 1, mixedP γ u v 2, mixedP γ u v 3]]

/-- `aeval (mixedU γ u v 0)` (`U₁`) has an explicit linear right inverse when `v ≠ 0`,
hence is injective. -/
theorem mixedU0_injective {γ u v : L} (hv : v ≠ 0) :
    Function.Injective (aeval (mixedU γ u v 0) : MvPolynomial (Fin 7) L →ₐ[L] SrcPoly L) := by
  let σ : Fin 10 → MvPolynomial (Fin 7) L :=
    ![X 0, 0, 0, 0, X 1, X 2, X 3,
      C v⁻¹ * (X 4 - C u * X 1),
      C v⁻¹ * (X 5 - C u * X 1),
      C v⁻¹ * (X 6 - C u * X 2)]
  have hcomp : ∀ i : Fin 7, aeval σ (mixedU γ u v 0 i) = X i := by
    intro i; fin_cases i
    · simp [mixedU, σ]
    · simp [mixedU, σ]
    · simp [mixedU, σ]
    · simp [mixedU, σ]
    · change aeval σ (C γ * (X 1 - X 2) + C u * X 4 + C v * X 7) = X 4
      simp only [map_add, map_mul, map_sub, aeval_C, aeval_X, σ, MvPolynomial.algebraMap_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_self, mul_zero, zero_add]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hv, map_one, one_mul]; ring
    · change aeval σ (C γ * (X 1 - X 3) + C u * X 4 + C v * X 8) = X 5
      simp only [map_add, map_mul, map_sub, aeval_C, aeval_X, σ, MvPolynomial.algebraMap_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_self, mul_zero, zero_add]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hv, map_one, one_mul]; ring
    · change aeval σ (C γ * (X 2 - X 3) + C u * X 5 + C v * X 9) = X 6
      simp only [map_add, map_mul, map_sub, aeval_C, aeval_X, σ, MvPolynomial.algebraMap_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_self, mul_zero, zero_add]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hv, map_one, one_mul]; ring
  intro P Q hPQ
  have h1 := congrArg (aeval σ) hPQ
  have hcomp_eq : ∀ F : MvPolynomial (Fin 7) L, aeval σ (aeval (mixedU γ u v 0) F) = F := fun F => by
    induction F using MvPolynomial.induction_on with
    | C c => rw [aeval_C, MvPolynomial.algebraMap_eq, aeval_C, MvPolynomial.algebraMap_eq]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | mul_X a i ha => rw [map_mul, map_mul, ha, aeval_X, hcomp i]
  rwa [hcomp_eq P, hcomp_eq Q] at h1

/-- `aeval (mixedU γ u v 1)` (`U₂`) has an explicit linear right inverse when `γ ≠ 0` and `v ≠ 0`,
hence is injective. -/
theorem mixedU1_injective {γ u v : L} (hγ : γ ≠ 0) (hv : v ≠ 0) :
    Function.Injective (aeval (mixedU γ u v 1) : MvPolynomial (Fin 7) L →ₐ[L] SrcPoly L) := by
  let cVal : MvPolynomial (Fin 7) L := X 0 - C γ⁻¹ * (X 4 - C u * X 1 - C v * X 2)
  let dVal : MvPolynomial (Fin 7) L := X 0 - C γ⁻¹ * (X 5 - C u * X 1 - C v * X 3)
  let hVal : MvPolynomial (Fin 7) L := C v⁻¹ * (X 6 - C u * X 2 - C γ * (cVal - dVal))
  let σ : Fin 10 → MvPolynomial (Fin 7) L :=
    ![0, X 0, cVal, dVal, X 1, 0, 0, X 2, X 3, hVal]
  have hcomp : ∀ i : Fin 7, aeval σ (mixedU γ u v 1 i) = X i := by
    intro i; fin_cases i
    · simp [mixedU, σ]
    · simp [mixedU, σ]
    · simp [mixedU, σ]
    · simp [mixedU, σ]
    · change aeval σ (C γ * (X 1 - X 2) + C u * X 4 + C v * X 7) = X 4
      simp only [map_add, map_mul, map_sub, aeval_C, aeval_X, σ, MvPolynomial.algebraMap_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, cVal]
      have h1 : (C γ * C γ⁻¹ : MvPolynomial (Fin 7) L) = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hγ, map_one]
      linear_combination (X 4 - C u * X 1 - C v * X 2) * h1
    · change aeval σ (C γ * (X 1 - X 3) + C u * X 4 + C v * X 8) = X 5
      simp only [map_add, map_mul, map_sub, aeval_C, aeval_X, σ, MvPolynomial.algebraMap_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, dVal]
      have h1 : (C γ * C γ⁻¹ : MvPolynomial (Fin 7) L) = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hγ, map_one]
      linear_combination (X 5 - C u * X 1 - C v * X 3) * h1
    · change aeval σ (C γ * (X 2 - X 3) + C u * X 7 + C v * X 9) = X 6
      simp only [map_add, map_mul, map_sub, aeval_C, aeval_X, σ, MvPolynomial.algebraMap_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hVal]
      have h1 : (C v * C v⁻¹ : MvPolynomial (Fin 7) L) = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hv, map_one]
      linear_combination (X 6 - C u * X 2 - C γ * (cVal - dVal)) * h1
  intro P Q hPQ
  have h1 := congrArg (aeval σ) hPQ
  have hcomp_eq : ∀ F : MvPolynomial (Fin 7) L, aeval σ (aeval (mixedU γ u v 1) F) = F := fun F => by
    induction F using MvPolynomial.induction_on with
    | C c => rw [aeval_C, MvPolynomial.algebraMap_eq, aeval_C, MvPolynomial.algebraMap_eq]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | mul_X a i ha => rw [map_mul, map_mul, ha, aeval_X, hcomp i]
  rwa [hcomp_eq P, hcomp_eq Q] at h1

/-- `aeval (mixedU γ u v 3)` (`U₄`) has an explicit linear right inverse when `u ≠ 0`,
hence is injective. -/
theorem mixedU3_injective {γ u v : L} (hu : u ≠ 0) :
    Function.Injective (aeval (mixedU γ u v 3) : MvPolynomial (Fin 7) L →ₐ[L] SrcPoly L) := by
  let σ : Fin 10 → MvPolynomial (Fin 7) L :=
    ![0, 0, 0, X 0,
      C u⁻¹ * (X 4 + C γ * X 0 - C v * X 2),
      C u⁻¹ * (X 5 + C γ * X 0 - C v * X 3),
      X 1,
      C u⁻¹ * (X 6 + C γ * X 0 - C v * X 3),
      X 2, X 3]
  have hcomp : ∀ i : Fin 7, aeval σ (mixedU γ u v 3 i) = X i := by
    intro i; fin_cases i
    · simp [mixedU, σ]
    · simp [mixedU, σ]
    · simp [mixedU, σ]
    · simp [mixedU, σ]
    · change aeval σ (C γ * (X 1 - X 3) + C u * X 4 + C v * X 8) = X 4
      simp only [map_add, map_mul, map_sub, aeval_C, aeval_X, σ, MvPolynomial.algebraMap_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have h1 : (C u * C u⁻¹ : MvPolynomial (Fin 7) L) = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hu, map_one]
      linear_combination (X 4 + C γ * X 0 - C v * X 2) * h1
    · change aeval σ (C γ * (X 2 - X 3) + C u * X 5 + C v * X 9) = X 5
      simp only [map_add, map_mul, map_sub, aeval_C, aeval_X, σ, MvPolynomial.algebraMap_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have h1 : (C u * C u⁻¹ : MvPolynomial (Fin 7) L) = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hu, map_one]
      linear_combination (X 5 + C γ * X 0 - C v * X 3) * h1
    · change aeval σ (C γ * (X 2 - X 3) + C u * X 7 + C v * X 9) = X 6
      simp only [map_add, map_mul, map_sub, aeval_C, aeval_X, σ, MvPolynomial.algebraMap_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have h1 : (C u * C u⁻¹ : MvPolynomial (Fin 7) L) = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hu, map_one]
      linear_combination (X 6 + C γ * X 0 - C v * X 3) * h1
  intro P Q hPQ
  have h1 := congrArg (aeval σ) hPQ
  have hcomp_eq : ∀ F : MvPolynomial (Fin 7) L, aeval σ (aeval (mixedU γ u v 3) F) = F := fun F => by
    induction F using MvPolynomial.induction_on with
    | C c => rw [aeval_C, MvPolynomial.algebraMap_eq, aeval_C, MvPolynomial.algebraMap_eq]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | mul_X a i ha => rw [map_mul, map_mul, ha, aeval_X, hcomp i]
  rwa [hcomp_eq P, hcomp_eq Q] at h1

/-- Helper: chain rule for `pderiv j` of `aeval F P` on `MvPolynomial`. -/
private theorem pderiv_aeval_fin {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) L)
    (j : Fin n) (P : MvPolynomial (Fin m) L) :
    pderiv j (aeval F P) = ∑ i : Fin m, aeval F (pderiv i P) * pderiv j (F i) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg =>
    simp only [map_add, hf, hg, add_mul, Finset.sum_add_distrib]
  | mul_X f k hf =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, pderiv_X, hf, map_add]
    have hsum1 : ∑ i : Fin m, (aeval F f * aeval F ((Pi.single i 1 : Fin m → MvPolynomial (Fin m) L) k) +
        F k * aeval F (pderiv i f)) * pderiv j (F i) =
      aeval F f * pderiv j (F k) + F k * ∑ i : Fin m, aeval F (pderiv i f) * pderiv j (F i) := by
      rw [Finset.sum_congr rfl fun i _ => add_mul _ _ _, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single k]
        · simp [Pi.single_eq_same]
        · intro i _ hik; simp [Pi.single_eq_of_ne (Ne.symm hik)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum1]

/-- Helper: if `P(U) Q(V) = P(V) Q(U)` with `U` injective, `Q(V) ≠ 0`, and `pderiv j (V i) = 0`
for all `i`, then `(∑ i, pderiv i P * c_i) * Q = P * (∑ i, pderiv i Q * c_i)` whenever
`pderiv j (U i) = C (c_i)`. -/
private theorem cross_pderiv_of_private_var {m n : ℕ}
    (U V : Fin m → MvPolynomial (Fin n) L)
    (hU_inj : Function.Injective (aeval U : MvPolynomial (Fin m) L →ₐ[L] MvPolynomial (Fin n) L))
    (j : Fin n) (c : Fin m → L)
    (hUj : ∀ i, pderiv j (U i) = C (c i))
    (hVj : ∀ i, pderiv j (V i) = 0)
    {P Q : MvPolynomial (Fin m) L} (hQV : aeval V Q ≠ 0)
    (hcross : aeval U P * aeval V Q = aeval V P * aeval U Q) :
    (∑ i : Fin m, C (c i) * pderiv i P) * Q = P * (∑ i : Fin m, C (c i) * pderiv i Q) := by
  have hdV : ∀ F : MvPolynomial (Fin m) L, pderiv j (aeval V F) = 0 := fun F => by
    rw [pderiv_aeval_fin]; exact Finset.sum_eq_zero fun i _ => by rw [hVj i, mul_zero]
  have hdU : ∀ F : MvPolynomial (Fin m) L,
      pderiv j (aeval U F) = aeval U (∑ i : Fin m, C (c i) * pderiv i F) := fun F => by
    rw [pderiv_aeval_fin, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hUj i, map_mul, aeval_C, MvPolynomial.algebraMap_eq]; ring
  have hd := congrArg (pderiv j) hcross
  simp only [Derivation.leibniz, smul_eq_mul, hdV, hdU, mul_zero, add_zero, zero_add] at hd
  have hmul : aeval V Q * aeval U ((∑ i : Fin m, C (c i) * pderiv i P) * Q -
      P * (∑ i : Fin m, C (c i) * pderiv i Q)) = 0 := by
    rw [map_sub, map_mul, map_mul]
    linear_combination aeval U Q * hd - aeval U (∑ i : Fin m, C (c i) * pderiv i Q) * hcross
  have hzero := (mul_eq_zero.mp hmul).resolve_left hQV
  exact sub_eq_zero.mp (hU_inj (hzero.trans (map_zero _).symm))

/-- Helper: transporting a cross identity `P(U) Q(V) = P(V) Q(U)` along `b * P = a * Q`
(when `Q(U) ≠ 0` and `Q(V) ≠ 0`). -/
private theorem cross_of_prop {m n : ℕ} (U V : Fin m → MvPolynomial (Fin n) L)
    {P Q a b : MvPolynomial (Fin m) L}
    (hQU : aeval U Q ≠ 0) (hQV : aeval V Q ≠ 0)
    (hcross : aeval U P * aeval V Q = aeval V P * aeval U Q)
    (hprop : b * P = a * Q) :
    aeval U a * aeval V b = aeval V a * aeval U b := by
  have h1 := congrArg (aeval U) hprop
  have h2 := congrArg (aeval V) hprop
  simp only [map_mul] at h1 h2
  have hmul : (aeval U Q * aeval V Q) * (aeval U a * aeval V b - aeval V a * aeval U b) = 0 := by
    linear_combination aeval V b * aeval V Q * (-h1) + aeval U b * aeval U Q * h2 +
      aeval U b * aeval V b * hcross
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hQU hQV))

/-- Helper: if `p3, q3 : MvPolynomial (Fin 3) L` (`q3 ≠ 0`) satisfy
`rename ![0,1,2] p3 * rename ![1,3,4] q3 = rename ![1,3,4] p3 * rename ![0,1,2] q3`,
then `∃ θ : L, p3 = C θ * q3`. -/
private theorem threeVar_cross_const [CharZero L]
    {p3 q3 : MvPolynomial (Fin 3) L} (hq3_ne : q3 ≠ 0)
    (hcross5 : rename (![0, 1, 2] : Fin 3 → Fin 5) p3 * rename (![1, 3, 4] : Fin 3 → Fin 5) q3 =
      rename (![1, 3, 4] : Fin 3 → Fin 5) p3 * rename (![0, 1, 2] : Fin 3 → Fin 5) q3) :
    ∃ θ : L, p3 = C θ * q3 := by
  have : Infinite L := Infinite.of_injective _ (Nat.cast_injective (R := L))
  let iL : Fin 3 → Fin 5 := ![0, 1, 2]
  let iR : Fin 3 → Fin 5 := ![1, 3, 4]
  have hiL_inj : Function.Injective iL := by decide
  have hiR_inj : Function.Injective iR := by decide
  have heval_aeval_L : ∀ (v : Fin 3 → L) (f : Fin 3 → MvPolynomial (Fin 3) L) (F : MvPolynomial (Fin 3) L),
      MvPolynomial.eval v (aeval f F) = MvPolynomial.eval (fun i => MvPolynomial.eval v (f i)) F := by
    intro v f F
    induction F using MvPolynomial.induction_on with
    | C c => rw [aeval_C, MvPolynomial.algebraMap_eq, eval_C, eval_C]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | mul_X a j ha => rw [map_mul, map_mul, map_mul, ha, aeval_X, eval_X]
  change rename iL p3 * rename iR q3 = rename iR p3 * rename iL q3 at hcross5
  have hpd_p3q3 : ∀ k : Fin 3, pderiv k p3 * q3 = p3 * pderiv k q3 := by
    intro k
    fin_cases k
    · have hd := congrArg (pderiv (0 : Fin 5)) hcross5
      have h0L : ∀ f : MvPolynomial (Fin 3) L, pderiv (0 : Fin 5) (rename iL f) = rename iL (pderiv 0 f) := fun f => by
        rw [pderiv_rename_fin, Finset.sum_eq_single (0 : Fin 3)]
        · simp [iL]
        · intro j _ hj; fin_cases j <;> simp [iL] at hj ⊢
        · intro h; exact absurd (Finset.mem_univ _) h
      have h0R : ∀ f : MvPolynomial (Fin 3) L, pderiv (0 : Fin 5) (rename iR f) = 0 := fun f => by
        rw [pderiv_rename_fin]; exact Finset.sum_eq_zero fun j _ => by fin_cases j <;> simp [iR]
      simp only [Derivation.leibniz, smul_eq_mul, h0L, h0R, mul_zero, add_zero, zero_add] at hd
      have hmul : rename iR q3 * rename iL (pderiv 0 p3 * q3 - p3 * pderiv 0 q3) = 0 := by
        rw [map_sub, map_mul, map_mul]
        linear_combination rename iL q3 * hd - rename iL (pderiv 0 q3) * hcross5
      have hq3R : rename iR q3 ≠ 0 := fun hz => hq3_ne (rename_injective iR hiR_inj (hz.trans (map_zero _).symm))
      exact sub_eq_zero.mp (rename_injective iL hiL_inj (((mul_eq_zero.mp hmul).resolve_left hq3R).trans (map_zero _).symm))
    · have hd := congrArg (pderiv (3 : Fin 5)) hcross5
      have h3R : ∀ f : MvPolynomial (Fin 3) L, pderiv (3 : Fin 5) (rename iR f) = rename iR (pderiv 1 f) := fun f => by
        rw [pderiv_rename_fin, Finset.sum_eq_single (1 : Fin 3)]
        · simp [iR]
        · intro j _ hj; fin_cases j <;> simp [iR] at hj ⊢
        · intro h; exact absurd (Finset.mem_univ _) h
      have h3L : ∀ f : MvPolynomial (Fin 3) L, pderiv (3 : Fin 5) (rename iL f) = 0 := fun f => by
        rw [pderiv_rename_fin]; exact Finset.sum_eq_zero fun j _ => by fin_cases j <;> simp [iL]
      simp only [Derivation.leibniz, smul_eq_mul, h3L, h3R, mul_zero, add_zero, zero_add] at hd
      have hmul : rename iL q3 * rename iR (pderiv 1 p3 * q3 - p3 * pderiv 1 q3) = 0 := by
        rw [map_sub, map_mul, map_mul]
        linear_combination -(rename iR q3) * hd + rename iR (pderiv 1 q3) * hcross5
      have hq3L : rename iL q3 ≠ 0 := fun hz => hq3_ne (rename_injective iL hiL_inj (hz.trans (map_zero _).symm))
      exact sub_eq_zero.mp (rename_injective iR hiR_inj (((mul_eq_zero.mp hmul).resolve_left hq3L).trans (map_zero _).symm))
    · have hd := congrArg (pderiv (2 : Fin 5)) hcross5
      have h2L : ∀ f : MvPolynomial (Fin 3) L, pderiv (2 : Fin 5) (rename iL f) = rename iL (pderiv 2 f) := fun f => by
        rw [pderiv_rename_fin, Finset.sum_eq_single (2 : Fin 3)]
        · simp [iL]
        · intro j _ hj; fin_cases j <;> simp [iL] at hj ⊢
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2R : ∀ f : MvPolynomial (Fin 3) L, pderiv (2 : Fin 5) (rename iR f) = 0 := fun f => by
        rw [pderiv_rename_fin]; exact Finset.sum_eq_zero fun j _ => by fin_cases j <;> simp [iR]
      simp only [Derivation.leibniz, smul_eq_mul, h2L, h2R, mul_zero, add_zero, zero_add] at hd
      have hmul : rename iR q3 * rename iL (pderiv 2 p3 * q3 - p3 * pderiv 2 q3) = 0 := by
        rw [map_sub, map_mul, map_mul]
        linear_combination rename iL q3 * hd - rename iL (pderiv 2 q3) * hcross5
      have hq3R : rename iR q3 ≠ 0 := fun hz => hq3_ne (rename_injective iR hiR_inj (hz.trans (map_zero _).symm))
      exact sub_eq_zero.mp (rename_injective iL hiL_inj (((mul_eq_zero.mp hmul).resolve_left hq3R).trans (map_zero _).symm))
  have hex_pt3 : ∃ pt3 : Fin 3 → L, MvPolynomial.eval pt3 q3 ≠ 0 := by
    by_contra hall; push Not at hall
    exact hq3_ne (MvPolynomial.funext fun pt3 => by rw [hall pt3, map_zero])
  obtain ⟨pt3, hpt3⟩ := hex_pt3
  have hspec3 : ∀ {i : Fin 3} {A B : MvPolynomial (Fin 3) L} (c : L),
      B ≠ 0 → pderiv i A * B = A * pderiv i B →
      aeval (update (X : Fin 3 → MvPolynomial (Fin 3) L) i (C c)) B * A =
      aeval (update (X : Fin 3 → MvPolynomial (Fin 3) L) i (C c)) A * B := by
    intro i A B c hB hpd
    obtain ⟨a, b, hb_ne, ha_d, hb_d, hab⟩ := mv_prop_of_pderiv_cross_eq i hB hpd
    have hev := congrArg (aeval (update (X : Fin 3 → MvPolynomial (Fin 3) L) i (C c))) hab
    have hfix : ∀ F : MvPolynomial (Fin 3) L, F.degreeOf i = 0 →
        aeval (update (X : Fin 3 → MvPolynomial (Fin 3) L) i (C c)) F = F := fun F hF => by
      conv_rhs => rw [← aeval_X_left_apply F]
      exact aeval_eq_of_degreeOf_eq_zero hF (fun j hj => by simp [update, hj])
    simp only [map_mul, hfix a ha_d, hfix b hb_d] at hev
    have hmul : b * (aeval (update (X : Fin 3 → MvPolynomial (Fin 3) L) i (C c)) B * A -
        aeval (update (X : Fin 3 → MvPolynomial (Fin 3) L) i (C c)) A * B) = 0 := by
      linear_combination aeval (update (X : Fin 3 → MvPolynomial (Fin 3) L) i (C c)) B * hab - B * hev
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hb_ne)
  have hpd_tr3 : ∀ {i : Fin 3} {A B C D : MvPolynomial (Fin 3) L},
      B ≠ 0 → D * A = C * B → pderiv i A * B = A * pderiv i B → pderiv i C * D = C * pderiv i D := by
    intro i A B C D hB hAB hpd
    have hd := congrArg (pderiv i) hAB
    simp only [Derivation.leibniz, smul_eq_mul] at hd
    have hmul : (B * B) * (pderiv i C * D - C * pderiv i D) = 0 := by
      linear_combination -(B * D) * hd + (D * D) * hpd + (B * pderiv i D + D * pderiv i B) * hAB
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hB hB))
  let s0 := update (X : Fin 3 → MvPolynomial (Fin 3) L) 0 (C (pt3 0))
  let s1 := update (X : Fin 3 → MvPolynomial (Fin 3) L) 1 (C (pt3 1))
  let s2 := update (X : Fin 3 → MvPolynomial (Fin 3) L) 2 (C (pt3 2))
  have hs0 := hspec3 (i := 0) (pt3 0) hq3_ne (hpd_p3q3 0)
  have hq3_0_ne : aeval s0 q3 ≠ 0 := fun hz => hpt3 (by
    have h1 := congrArg (MvPolynomial.eval pt3) hz
    rw [map_zero, heval_aeval_L] at h1
    have hfun : (fun i : Fin 3 => MvPolynomial.eval pt3 (s0 i)) = pt3 := by
      funext i; fin_cases i <;> simp [s0]
    rwa [hfun] at h1)
  have hs1 := hspec3 (i := 1) (pt3 1) hq3_0_ne (hpd_tr3 hq3_ne hs0 (hpd_p3q3 1))
  have hq3_01_ne : aeval s1 (aeval s0 q3) ≠ 0 := fun hz => hpt3 (by
    have h1 := congrArg (MvPolynomial.eval pt3) hz
    rw [map_zero, heval_aeval_L] at h1
    have hfun1 : (fun i : Fin 3 => MvPolynomial.eval pt3 (s1 i)) = pt3 := by
      funext i; fin_cases i <;> simp [s1]
    rw [hfun1, heval_aeval_L] at h1
    have hfun0 : (fun i : Fin 3 => MvPolynomial.eval pt3 (s0 i)) = pt3 := by
      funext i; fin_cases i <;> simp [s0]
    rwa [hfun0] at h1)
  have hs2 := hspec3 (i := 2) (pt3 2) hq3_01_ne
    (hpd_tr3 hq3_0_ne hs1 (hpd_tr3 hq3_ne hs0 (hpd_p3q3 2)))
  have hev_const : ∀ f : MvPolynomial (Fin 3) L,
      aeval s2 (aeval s1 (aeval s0 f)) = C (MvPolynomial.eval pt3 f) := fun f => by
    induction f using MvPolynomial.induction_on with
    | C c => rw [aeval_C, MvPolynomial.algebraMap_eq, aeval_C, MvPolynomial.algebraMap_eq, aeval_C, MvPolynomial.algebraMap_eq, eval_C]
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, map_add, ha, hb]
    | mul_X a j ha =>
      rw [map_mul, map_mul, map_mul, map_mul, map_mul, ha, aeval_X, eval_X]
      congr 1; fin_cases j <;> simp [s0, s1, s2]
  rw [hev_const p3, hev_const q3] at hs2
  have hconst3 : C (MvPolynomial.eval pt3 q3) * p3 = C (MvPolynomial.eval pt3 p3) * q3 := by
    have h1 : aeval s0 q3 * (aeval s1 (aeval s0 q3) * p3 - aeval s1 (aeval s0 p3) * q3) = 0 := by
      linear_combination aeval s1 (aeval s0 q3) * hs0 + q3 * hs1
    have h01 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hq3_0_ne)
    have h2 : aeval s1 (aeval s0 q3) * (C (MvPolynomial.eval pt3 q3) * p3 - C (MvPolynomial.eval pt3 p3) * q3) = 0 := by
      linear_combination C (MvPolynomial.eval pt3 q3) * h01 + q3 * hs2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hq3_01_ne)
  refine ⟨MvPolynomial.eval pt3 p3 / MvPolynomial.eval pt3 q3, ?_⟩
  have hinv : (C (MvPolynomial.eval pt3 q3)⁻¹ * C (MvPolynomial.eval pt3 q3) : MvPolynomial (Fin 3) L) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hpt3, map_one]
  have hθ : (C (MvPolynomial.eval pt3 p3 / MvPolynomial.eval pt3 q3) : MvPolynomial (Fin 3) L) =
      C (MvPolynomial.eval pt3 q3)⁻¹ * C (MvPolynomial.eval pt3 p3) := by
    simp [div_eq_inv_mul, map_mul]
  rw [hθ]
  linear_combination C (MvPolynomial.eval pt3 q3)⁻¹ * hconst3 - p3 * hinv

/-- Shifted mixed map `V k i = aeval (mixedU γ u v k) (Tinv i)`. -/
private def mixedV (γ u v : L) (k : Fin 4) (i : Fin 7) : SrcPoly L :=
  aeval (mixedU γ u v k) ((![X 0, X 1, X 2, X 3, X 4, X 5, X 6 - C u * X 2] : Fin 7 → MvPolynomial (Fin 7) L) i)

/-- 5-variable section `τ : Fin 10 → MvPolynomial (Fin 5) L` for `mixedV 0` and `mixedV 3`. -/
private def mixedTau (γ u v : L) : Fin 10 → MvPolynomial (Fin 5) L :=
  let δ5 : MvPolynomial (Fin 5) L := C u⁻¹ * (X 4 - X 2)
  let c5 : MvPolynomial (Fin 5) L := C (-γ⁻¹) * (X 0 - X 1 - C v * δ5)
  ![0, C γ⁻¹ * X 1, c5, 0, 0, C u⁻¹ * (X 3 - X 2), 0, δ5, 0, C v⁻¹ * (X 2 - C γ * c5)]

private theorem mixedTau_V {γ u v : L} (hγ : γ ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    aeval (mixedTau γ u v) (mixedV γ u v 0 4) = X 0 ∧
    aeval (mixedTau γ u v) (mixedV γ u v 0 5) = X 1 ∧
    aeval (mixedTau γ u v) (mixedV γ u v 0 6) = X 2 ∧
    aeval (mixedTau γ u v) (mixedV γ u v 3 4) = X 1 ∧
    aeval (mixedTau γ u v) (mixedV γ u v 3 5) = X 3 ∧
    aeval (mixedTau γ u v) (mixedV γ u v 3 6) = X 4 := by
  have hγi : (C γ * C γ⁻¹ : MvPolynomial (Fin 5) L) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hγ, map_one]
  have hui : (C u * C u⁻¹ : MvPolynomial (Fin 5) L) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hu, map_one]
  have hvi : (C v * C v⁻¹ : MvPolynomial (Fin 5) L) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hv, map_one]
  let δ5 : MvPolynomial (Fin 5) L := C u⁻¹ * (X 4 - X 2)
  let c5 : MvPolynomial (Fin 5) L := C (-γ⁻¹) * (X 0 - X 1 - C v * δ5)
  have hV04 : mixedV γ u v 0 4 = C γ * (X 1 - X 2) + C u * X 4 + C v * X 7 := by
    simp [mixedV, mixedU, mixedP]
  have hV05 : mixedV γ u v 0 5 = C γ * (X 1 - X 3) + C u * X 4 + C v * X 8 := by
    simp [mixedV, mixedU, mixedP]
  have hV06 : mixedV γ u v 0 6 = C γ * (X 2 - X 3) + C v * X 9 := by
    simp [mixedV, mixedU, mixedP]; ring
  have hV34 : mixedV γ u v 3 4 = C γ * (X 1 - X 3) + C u * X 4 + C v * X 8 := by
    simp [mixedV, mixedU, mixedP]
  have hV35 : mixedV γ u v 3 5 = C γ * (X 2 - X 3) + C u * X 5 + C v * X 9 := by
    simp [mixedV, mixedU, mixedP]
  have hV36 : mixedV γ u v 3 6 = C γ * (X 2 - X 3) + C u * X 7 + C v * X 9 - C u * X 8 := by
    simp [mixedV, mixedU, mixedP]
  have ht1 : aeval (mixedTau γ u v) (X 1 : SrcPoly L) = C γ⁻¹ * X 1 := by simp [mixedTau]
  have ht2 : aeval (mixedTau γ u v) (X 2 : SrcPoly L) = c5 := by simp [mixedTau, c5, δ5]
  have ht3 : aeval (mixedTau γ u v) (X 3 : SrcPoly L) = 0 := by simp [mixedTau]
  have ht4 : aeval (mixedTau γ u v) (X 4 : SrcPoly L) = 0 := by simp [mixedTau]
  have ht5 : aeval (mixedTau γ u v) (X 5 : SrcPoly L) = C u⁻¹ * (X 3 - X 2) := by simp [mixedTau]
  have ht7 : aeval (mixedTau γ u v) (X 7 : SrcPoly L) = δ5 := by simp [mixedTau, δ5]
  have ht8 : aeval (mixedTau γ u v) (X 8 : SrcPoly L) = 0 := by simp [mixedTau]
  have ht9 : aeval (mixedTau γ u v) (X 9 : SrcPoly L) = C v⁻¹ * (X 2 - C γ * c5) := by simp [mixedTau, c5, δ5]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hV04]; simp only [map_add, map_mul, map_sub, aeval_C, MvPolynomial.algebraMap_eq, ht1, ht2, ht4, ht7, mul_zero, add_zero]
    dsimp only [c5]; rw [map_neg]; linear_combination (X 0 - X 1 - C v * δ5) * hγi + X 1 * hγi
  · rw [hV05]; simp only [map_add, map_mul, map_sub, aeval_C, MvPolynomial.algebraMap_eq, ht1, ht3, ht4, ht8, mul_zero, add_zero, sub_zero]
    linear_combination X 1 * hγi
  · rw [hV06]; simp only [map_add, map_mul, map_sub, aeval_C, MvPolynomial.algebraMap_eq, ht2, ht3, ht9, sub_zero]
    linear_combination (X 2 - C γ * c5) * hvi
  · rw [hV34]; simp only [map_add, map_mul, map_sub, aeval_C, MvPolynomial.algebraMap_eq, ht1, ht3, ht4, ht8, mul_zero, add_zero, sub_zero]
    linear_combination X 1 * hγi
  · rw [hV35]; simp only [map_add, map_mul, map_sub, aeval_C, MvPolynomial.algebraMap_eq, ht2, ht3, ht5, ht9, sub_zero]
    linear_combination (X 2 - C γ * c5) * hvi + (X 3 - X 2) * hui
  · rw [hV36]; simp only [map_add, map_mul, map_sub, aeval_C, MvPolynomial.algebraMap_eq, ht2, ht3, ht7, ht8, ht9, mul_zero, sub_zero]
    dsimp only [δ5]; linear_combination (X 2 - C γ * c5) * hvi + (X 4 - X 2) * hui

/-- Helper: if `P5, Q5 : MvPolynomial (Fin 7) L` (`Q5 ≠ 0`) depend only on slots `4, 5, 6` and
satisfy the `(mixedV γ u v 0, mixedV γ u v 3)` cross-identity, then `∃ θ : L, P5 = C θ * Q5`. -/
private theorem mixed_threeVar_const_of_free [CharZero L] {γ u v : L}
    (hγ : γ ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    {P5 Q5 : MvPolynomial (Fin 7) L} (hQ5_ne : Q5 ≠ 0)
    (hP5_free : ∀ k : Fin 7, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 → P5.degreeOf k = 0)
    (hQ5_free : ∀ k : Fin 7, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 → Q5.degreeOf k = 0)
    (h14_5 : aeval (mixedV γ u v 0) P5 * aeval (mixedV γ u v 3) Q5 =
      aeval (mixedV γ u v 3) P5 * aeval (mixedV γ u v 0) Q5) :
    ∃ θ : L, P5 = C θ * Q5 := by
  have hτ_V := mixedTau_V hγ hu hv
  let emb3 : Fin 7 → MvPolynomial (Fin 3) L := ![0, 0, 0, 0, X 0, X 1, X 2]
  let lift3 : Fin 3 → Fin 7 := ![4, 5, 6]
  have hlift3 : ∀ F : MvPolynomial (Fin 7) L,
      (∀ k : Fin 7, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 → F.degreeOf k = 0) →
      rename lift3 (aeval emb3 F) = F := fun F hF => by
    have hcomp : ∀ G : MvPolynomial (Fin 7) L,
        rename lift3 (aeval emb3 G) = aeval (fun i => rename lift3 (emb3 i)) G := fun G => by
      induction G using MvPolynomial.induction_on with
      | C c => rw [aeval_C, MvPolynomial.algebraMap_eq, rename_C, aeval_C, MvPolynomial.algebraMap_eq]
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | mul_X a i ha => rw [map_mul, map_mul, map_mul, ha, aeval_X, aeval_X]
    rw [hcomp F]
    have h0 := aeval_eq_of_degreeOf_eq_zero (f := fun i => rename lift3 (emb3 i))
      (g := (![X 0, 0, 0, 0, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) L)) (hF 0 (Or.inl rfl)) (fun j hj => by
        match j with
        | 0 => exact absurd rfl hj
        | 1 => simp [emb3, lift3] | 2 => simp [emb3, lift3] | 3 => simp [emb3, lift3]
        | 4 => simp [emb3, lift3] | 5 => simp [emb3, lift3] | 6 => simp [emb3, lift3])
    have h1 := aeval_eq_of_degreeOf_eq_zero (f := (![X 0, 0, 0, 0, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) L))
      (g := (![X 0, X 1, 0, 0, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) L)) (hF 1 (Or.inr (Or.inl rfl))) (fun j hj => by
        match j with | 1 => exact absurd rfl hj | 0 | 2 | 3 | 4 | 5 | 6 => rfl)
    have h2 := aeval_eq_of_degreeOf_eq_zero (f := (![X 0, X 1, 0, 0, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) L))
      (g := (![X 0, X 1, X 2, 0, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) L)) (hF 2 (Or.inr (Or.inr (Or.inl rfl)))) (fun j hj => by
        match j with | 2 => exact absurd rfl hj | 0 | 1 | 3 | 4 | 5 | 6 => rfl)
    have h3 := aeval_eq_of_degreeOf_eq_zero (f := (![X 0, X 1, X 2, 0, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) L))
      (g := X) (hF 3 (Or.inr (Or.inr (Or.inr rfl)))) (fun j hj => by
        match j with | 3 => exact absurd rfl hj | 0 | 1 | 2 | 4 | 5 | 6 => rfl)
    rw [h0, h1, h2, h3, aeval_X_left_apply]
  let p3 := aeval emb3 P5
  let q3 := aeval emb3 Q5
  have hp3_eq : rename lift3 p3 = P5 := hlift3 P5 hP5_free
  have hq3_eq : rename lift3 q3 = Q5 := hlift3 Q5 hQ5_free
  have hq3_ne : q3 ≠ 0 := fun hz => hQ5_ne (by rw [← hq3_eq, hz, map_zero])
  have hcross5 : rename (![0, 1, 2] : Fin 3 → Fin 5) p3 * rename (![1, 3, 4] : Fin 3 → Fin 5) q3 =
      rename (![1, 3, 4] : Fin 3 → Fin 5) p3 * rename (![0, 1, 2] : Fin 3 → Fin 5) q3 := by
    have h1 := congrArg (aeval (mixedTau γ u v)) h14_5
    rw [map_mul, map_mul] at h1
    have hL : ∀ f : MvPolynomial (Fin 3) L, aeval (mixedTau γ u v) (aeval (mixedV γ u v 0) (rename lift3 f)) = rename (![0, 1, 2] : Fin 3 → Fin 5) f := fun f => by
      induction f using MvPolynomial.induction_on with
      | C c => rw [rename_C, aeval_C, MvPolynomial.algebraMap_eq, aeval_C, MvPolynomial.algebraMap_eq, rename_C]
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
      | mul_X a i ha =>
        rw [map_mul, map_mul, map_mul, map_mul, ha, rename_X, aeval_X, rename_X]
        apply congrArg (rename (![0, 1, 2] : Fin 3 → Fin 5) a * ·)
        match i with
        | 0 => exact hτ_V.1
        | 1 => exact hτ_V.2.1
        | 2 => exact hτ_V.2.2.1
    have hR : ∀ f : MvPolynomial (Fin 3) L, aeval (mixedTau γ u v) (aeval (mixedV γ u v 3) (rename lift3 f)) = rename (![1, 3, 4] : Fin 3 → Fin 5) f := fun f => by
      induction f using MvPolynomial.induction_on with
      | C c => rw [rename_C, aeval_C, MvPolynomial.algebraMap_eq, aeval_C, MvPolynomial.algebraMap_eq, rename_C]
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
      | mul_X a i ha =>
        rw [map_mul, map_mul, map_mul, map_mul, ha, rename_X, aeval_X, rename_X]
        apply congrArg (rename (![1, 3, 4] : Fin 3 → Fin 5) a * ·)
        match i with
        | 0 => exact hτ_V.2.2.2.1
        | 1 => exact hτ_V.2.2.2.2.1
        | 2 => exact hτ_V.2.2.2.2.2
    rwa [← hp3_eq, ← hq3_eq, hL, hL, hR, hR] at h1
  obtain ⟨θ, hθ3⟩ := threeVar_cross_const hq3_ne hcross5
  refine ⟨θ, ?_⟩
  have hren := congrArg (rename lift3) hθ3
  rwa [map_mul, rename_C, hp3_eq, hq3_eq] at hren

set_option maxHeartbeats 800000 in
/-- **Lemma 16.1** (`docs/conjectures/o2-rds-astra.md` §16.1):
over a characteristic-zero field `L`, if `γ, u, v : L` are nonzero and `P, Q : MvPolynomial (Fin 7) L`
satisfy `Q ≠ 0`, `P(U₁) Q(U₂) = P(U₂) Q(U₁)`, and `P(U₁) Q(U₄) = P(U₄) Q(U₁)`, then `∃ θ : L, P = C θ * Q`. -/
theorem mixed_rational_invariant_const [CharZero L] {γ u v : L}
    (hγ : γ ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    {P Q : MvPolynomial (Fin 7) L} (hQ : Q ≠ 0)
    (h12 : aeval (mixedU γ u v 0) P * aeval (mixedU γ u v 1) Q =
           aeval (mixedU γ u v 1) P * aeval (mixedU γ u v 0) Q)
    (h14 : aeval (mixedU γ u v 0) P * aeval (mixedU γ u v 3) Q =
           aeval (mixedU γ u v 3) P * aeval (mixedU γ u v 0) Q) :
    ∃ θ : L, P = C θ * Q := by
  have hU0_inj := mixedU0_injective (γ := γ) (u := u) hv
  have hU1_inj := mixedU1_injective (u := u) hγ hv
  have hU3_inj := mixedU3_injective (γ := γ) (v := v) hu
  have hneU : ∀ (F : MvPolynomial (Fin 7) L), F ≠ 0 →
      aeval (mixedU γ u v 0) F ≠ 0 ∧ aeval (mixedU γ u v 1) F ≠ 0 ∧ aeval (mixedU γ u v 3) F ≠ 0 := by
    intro F hF
    exact ⟨fun h => hF (hU0_inj (h.trans (map_zero _).symm)),
           fun h => hF (hU1_inj (h.trans (map_zero _).symm)),
           fun h => hF (hU3_inj (h.trans (map_zero _).symm))⟩
  -- Step 1: apply the invertible linear shear `T : X 6 ↦ X 6 + u * X 2` so `(∂₂ + u ∂₆)` becomes `∂₂`
  let T : Fin 7 → MvPolynomial (Fin 7) L := ![X 0, X 1, X 2, X 3, X 4, X 5, X 6 + C u * X 2]
  let Tinv : Fin 7 → MvPolynomial (Fin 7) L := ![X 0, X 1, X 2, X 3, X 4, X 5, X 6 - C u * X 2]
  have hTTinv : ∀ F : MvPolynomial (Fin 7) L, aeval Tinv (aeval T F) = F := fun F => by
    induction F using MvPolynomial.induction_on with
    | C c => rw [aeval_C, MvPolynomial.algebraMap_eq, aeval_C, MvPolynomial.algebraMap_eq]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | mul_X a i ha => rw [map_mul, map_mul, ha, aeval_X]; fin_cases i <;> simp [T, Tinv]
  have hTinvT : ∀ F : MvPolynomial (Fin 7) L, aeval T (aeval Tinv F) = F := fun F => by
    induction F using MvPolynomial.induction_on with
    | C c => rw [aeval_C, MvPolynomial.algebraMap_eq, aeval_C, MvPolynomial.algebraMap_eq]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | mul_X a i ha => rw [map_mul, map_mul, ha, aeval_X]; fin_cases i <;> simp [T, Tinv]
  -- Define sheared maps `V_k = aeval (mixedU k) ∘ Tinv` so `aeval (V_k) (aeval T F) = aeval (mixedU k) F`
  let V : Fin 4 → Fin 7 → SrcPoly L := fun k i => aeval (mixedU γ u v k) (Tinv i)
  have haeval_V : ∀ (k : Fin 4) (F : MvPolynomial (Fin 7) L),
      aeval (V k) (aeval T F) = aeval (mixedU γ u v k) F := fun k F => by
    induction F using MvPolynomial.induction_on with
    | C c => rw [aeval_C, MvPolynomial.algebraMap_eq, aeval_C, aeval_C]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | mul_X a i ha =>
      rw [map_mul, map_mul, map_mul, ha, aeval_X, aeval_X]
      congr 1
      fin_cases i <;> simp [V, T, Tinv]
  have hV0_inj : Function.Injective (aeval (V 0) : MvPolynomial (Fin 7) L →ₐ[L] SrcPoly L) := by
    intro f g hfg
    have h1 : aeval (mixedU γ u v 0) (aeval Tinv f) = aeval (mixedU γ u v 0) (aeval Tinv g) := by
      rw [← haeval_V 0 (aeval Tinv f), ← haeval_V 0 (aeval Tinv g), hTinvT, hTinvT]; exact hfg
    have h2 := congrArg (aeval T) (hU0_inj h1)
    rwa [hTinvT, hTinvT] at h2
  have hV1_inj : Function.Injective (aeval (V 1) : MvPolynomial (Fin 7) L →ₐ[L] SrcPoly L) := by
    intro f g hfg
    have h1 : aeval (mixedU γ u v 1) (aeval Tinv f) = aeval (mixedU γ u v 1) (aeval Tinv g) := by
      rw [← haeval_V 1 (aeval Tinv f), ← haeval_V 1 (aeval Tinv g), hTinvT, hTinvT]; exact hfg
    have h2 := congrArg (aeval T) (hU1_inj h1)
    rwa [hTinvT, hTinvT] at h2
  have hV3_inj : Function.Injective (aeval (V 3) : MvPolynomial (Fin 7) L →ₐ[L] SrcPoly L) := by
    intro f g hfg
    have h1 : aeval (mixedU γ u v 3) (aeval Tinv f) = aeval (mixedU γ u v 3) (aeval Tinv g) := by
      rw [← haeval_V 3 (aeval Tinv f), ← haeval_V 3 (aeval Tinv g), hTinvT, hTinvT]; exact hfg
    have h2 := congrArg (aeval T) (hU3_inj h1)
    rwa [hTinvT, hTinvT] at h2
  have hneV : ∀ (F : MvPolynomial (Fin 7) L), F ≠ 0 →
      aeval (V 0) F ≠ 0 ∧ aeval (V 1) F ≠ 0 ∧ aeval (V 3) F ≠ 0 := fun F hF =>
    ⟨fun h => hF (hV0_inj (h.trans (map_zero _).symm)),
     fun h => hF (hV1_inj (h.trans (map_zero _).symm)),
     fun h => hF (hV3_inj (h.trans (map_zero _).symm))⟩
  set P0 := aeval T P
  set Q0 := aeval T Q
  have hQ0_ne : Q0 ≠ 0 := fun h => hQ (by rw [← hTTinv Q]; change aeval Tinv Q0 = 0; rw [h, map_zero])
  have h12_0 : aeval (V 0) P0 * aeval (V 1) Q0 = aeval (V 1) P0 * aeval (V 0) Q0 := by
    simp only [P0, Q0, haeval_V]; exact h12
  have h14_0 : aeval (V 0) P0 * aeval (V 3) Q0 = aeval (V 3) P0 * aeval (V 0) Q0 := by
    simp only [P0, Q0, haeval_V]; exact h14
  -- Step 2: `X 0` (`a`), `X 3` (`r`), `X 2` (`q`) are private to `V 0` relative to `V 1`!
  -- Notice `V 0 6 = R - u q = γ(c - d) + v h` (independent of `q = X 5`)!
  have hpV0 : ∀ i : Fin 7,
      pderiv (0 : Fin 10) (V 0 i) = C ((Pi.single (0 : Fin 7) (1 : L) : Fin 7 → L) i) ∧
      pderiv (6 : Fin 10) (V 0 i) = C ((Pi.single (3 : Fin 7) (1 : L) : Fin 7 → L) i) ∧
      pderiv (5 : Fin 10) (V 0 i) = C ((Pi.single (2 : Fin 7) (1 : L) : Fin 7 → L) i) := by
    intro i; fin_cases i <;>
      simp [V, Tinv, mixedU, mixedP, pderiv_X, Pi.single_apply]
  have hpV1 : ∀ i : Fin 7,
      pderiv (0 : Fin 10) (V 1 i) = 0 ∧
      pderiv (6 : Fin 10) (V 1 i) = 0 ∧
      pderiv (5 : Fin 10) (V 1 i) = 0 := by
    intro i; fin_cases i <;>
      simp [V, Tinv, mixedU, mixedP, pderiv_X]
  -- Drop `X 0`:
  have hpd0 : pderiv (0 : Fin 7) P0 * Q0 = P0 * pderiv (0 : Fin 7) Q0 := by
    have hc := cross_pderiv_of_private_var (V 0) (V 1) hV0_inj 0 (Pi.single 0 1)
      (fun i => (hpV0 i).1) (fun i => (hpV1 i).1) (hneV Q0 hQ0_ne).2.1 h12_0
    simpa [Finset.sum_eq_single (0 : Fin 7), Pi.single_apply] using hc
  obtain ⟨P1, Q1, hQ1_ne, hP1_d0, hQ1_d0, hprop1⟩ := mv_prop_of_pderiv_cross_eq 0 hQ0_ne hpd0
  have h12_1 := cross_of_prop (V 0) (V 1) (hneV Q0 hQ0_ne).1 (hneV Q0 hQ0_ne).2.1 h12_0 hprop1
  have h14_1 := cross_of_prop (V 0) (V 3) (hneV Q0 hQ0_ne).1 (hneV Q0 hQ0_ne).2.2 h14_0 hprop1
  -- Drop `X 3`:
  have hpd3 : pderiv (3 : Fin 7) P1 * Q1 = P1 * pderiv (3 : Fin 7) Q1 := by
    have hc := cross_pderiv_of_private_var (V 0) (V 1) hV0_inj 6 (Pi.single 3 1)
      (fun i => (hpV0 i).2.1) (fun i => (hpV1 i).2.1) (hneV Q1 hQ1_ne).2.1 h12_1
    simpa [Finset.sum_eq_single (3 : Fin 7), Pi.single_apply] using hc
  obtain ⟨P2, Q2, hQ2_ne, hP2_d3, hQ2_d3, hprop2⟩ := mv_prop_of_pderiv_cross_eq 3 hQ1_ne hpd3
  -- Preserve `degreeOf 0 = 0` via `pderiv 0`? Wait: `P2, Q2` are leadingCoeffs of `P1, Q1` in `X 3`,
  -- so even simpler: just re-extract `degreeOf 0 = 0` or specialize `X 0 ↦ 0`!
  -- Actually, even better: `P2, Q2` satisfy `h12_2` and `h14_2`, so we can just specialize
  -- `X 0 ↦ 0, X 2 ↦ 0, X 3 ↦ 0` AFTER proving `pderiv 0, pderiv 2, pderiv 3` on `(P0, Q0)`!
  -- Wait: `hprop2` ALREADY gives `Q2 * P1 = P2 * Q1`, hence `Q2 * P0 = P2 * Q0`!
  have h12_2 := cross_of_prop (V 0) (V 1) (hneV Q1 hQ1_ne).1 (hneV Q1 hQ1_ne).2.1 h12_1 hprop2
  have h14_2 := cross_of_prop (V 0) (V 3) (hneV Q1 hQ1_ne).1 (hneV Q1 hQ1_ne).2.2 h14_1 hprop2
  -- Drop `X 2`:
  have hpd2 : pderiv (2 : Fin 7) P2 * Q2 = P2 * pderiv (2 : Fin 7) Q2 := by
    have hc := cross_pderiv_of_private_var (V 0) (V 1) hV0_inj 5 (Pi.single 2 1)
      (fun i => (hpV0 i).2.2) (fun i => (hpV1 i).2.2) (hneV Q2 hQ2_ne).2.1 h12_2
    simpa [Finset.sum_eq_single (2 : Fin 7), Pi.single_apply] using hc
  obtain ⟨P3, Q3, hQ3_ne, hP3_d2, hQ3_d2, hprop3⟩ := mv_prop_of_pderiv_cross_eq 2 hQ2_ne hpd2
  have h14_3 := cross_of_prop (V 0) (V 3) (hneV Q2 hQ2_ne).1 (hneV Q2 hQ2_ne).2.2 h14_2 hprop3
  -- Notice `P3, Q3` satisfy `Q3 * P0 = P3 * Q0` (by chaining `hprop1, hprop2, hprop3`):
  have hprop03 : Q3 * P0 = P3 * Q0 := by
    have h12' : Q2 * P0 = P2 * Q0 := by
      have : Q1 * (Q2 * P0 - P2 * Q0) = 0 := by
        linear_combination Q2 * hprop1 + Q0 * hprop2
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hQ1_ne)
    have : Q2 * (Q3 * P0 - P3 * Q0) = 0 := by
      linear_combination Q3 * h12' + Q0 * hprop3
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hQ2_ne)
  -- Moreover, since `hpd0` and `hpd3` hold for `(P0, Q0)`, we also know `pderiv 0` and `pderiv 3`
  -- vanish on `(P3, Q3)`? We don't even need `P3.degreeOf 0 = 0` yet — we can project to the 4 vars
  -- `(X 1, X 4, X 5, X 6)` directly by finding `(a, b)` free of `X 0, X 2, X 3`!
  -- Wait: `pderiv 0 P3 * Q3 = P3 * pderiv 0 Q3` and `pderiv 3 P3 * Q3 = P3 * pderiv 3 Q3`!
  -- Even better: `P3, Q3` ALREADY have `degreeOf 2 = 0`! Let's show `mv_prop_of_pderiv_cross_eq`
  -- preserves `degreeOf j = 0` for `j ≠ i`!
  -- Actually, in 3 lines: if `F.degreeOf j = 0`, then `e (rename sw F)` has all coeffs with `degreeOf ... = 0`,
  -- OR even simpler: evaluate `Q3 * P0 = P3 * Q0`? No, just use `pderiv 0` and `pderiv 3` on `(P3, Q3)`?
  -- Wait: if we specialize `X 0 ↦ c0, X 2 ↦ c2, X 3 ↦ c3` where `Q3` doesn't vanish, we get
  -- `Q3(c0, X1, c2, c3, X4, X5, X6) ≠ 0`! Because `L` is infinite (`CharZero L`)!
  -- YES!! Let's use `eval_proj`!
  -- First prove `pderiv 0 P3 * Q3 = P3 * pderiv 0 Q3` and `pderiv 3 P3 * Q3 = P3 * pderiv 3 Q3`:
  have hpd_transfer : ∀ {i : Fin 7} {A B C D : MvPolynomial (Fin 7) L},
      B ≠ 0 → D * A = C * B → pderiv i A * B = A * pderiv i B → pderiv i C * D = C * pderiv i D := by
    intro i A B C D hB hAB hpd
    have hd := congrArg (pderiv i) hAB
    simp only [Derivation.leibniz, smul_eq_mul] at hd
    have hmul : (B * B) * (pderiv i C * D - C * pderiv i D) = 0 := by
      linear_combination -(B * D) * hd + (D * D) * hpd + (B * pderiv i D + D * pderiv i B) * hAB
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hB hB))
  have hpd3_0 : pderiv (0 : Fin 7) P3 * Q3 = P3 * pderiv (0 : Fin 7) Q3 :=
    hpd_transfer hQ0_ne hprop03 hpd0
  have hpd3_3 : pderiv (3 : Fin 7) P3 * Q3 = P3 * pderiv (3 : Fin 7) Q3 :=
    hpd_transfer hQ1_ne (by
      have : Q2 * (Q3 * P1 - P3 * Q1) = 0 := by linear_combination Q3 * hprop2 + Q1 * hprop3
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hQ2_ne)) hpd3
  -- Wait: even simpler! `P3, Q3` depend on `Fin 7`, and we have `pderiv i P3 * Q3 = P3 * pderiv i Q3`
  -- for `i = 0, 2, 3`! And since `pderiv i (P/Q) = 0` for `i = 0, 2, 3`, for ANY `c0, c2, c3 : L`
  -- with `Q3(c0, X1, c2, c3, X4, X5, X6) ≠ 0`, setting `P4 := P3(c0, X1, c2, c3, X4, X5, X6)` and
  -- `Q4 := Q3(c0, X1, c2, c3, X4, X5, X6)` satisfies `Q4 * P3 = P4 * Q3`!
  -- Proof of that 5-line lemma: `mv_prop_of_pderiv_cross_eq` at `i = 0` gives `b * P3 = a * Q3`
  -- with `a, b` free of `X 0`; evaluating at `X 0 ↦ c0` gives `b * P3(c0) = a * Q3(c0)`, so
  -- `b * (Q3(c0) * P3 - P3(c0) * Q3) = 0` ⇒ `Q3(c0) * P3 = P3(c0) * Q3`!!
  have hspec_var : ∀ {i : Fin 7} {A B : MvPolynomial (Fin 7) L} (c : L),
      B ≠ 0 → pderiv i A * B = A * pderiv i B →
      aeval (update (X : Fin 7 → MvPolynomial (Fin 7) L) i (C c)) B * A =
      aeval (update (X : Fin 7 → MvPolynomial (Fin 7) L) i (C c)) A * B := by
    intro i A B c hB hpd
    obtain ⟨a, b, hb_ne, ha_d, hb_d, hab⟩ := mv_prop_of_pderiv_cross_eq i hB hpd
    have hev := congrArg (aeval (update (X : Fin 7 → MvPolynomial (Fin 7) L) i (C c))) hab
    have hfix : ∀ F : MvPolynomial (Fin 7) L, F.degreeOf i = 0 →
        aeval (update (X : Fin 7 → MvPolynomial (Fin 7) L) i (C c)) F = F := fun F hF => by
      conv_rhs => rw [← aeval_X_left_apply F]
      exact aeval_eq_of_degreeOf_eq_zero hF (fun j hj => by simp [update, hj])
    simp only [map_mul, hfix a ha_d, hfix b hb_d] at hev
    have hmul : b * (aeval (update (X : Fin 7 → MvPolynomial (Fin 7) L) i (C c)) B * A -
        aeval (update (X : Fin 7 → MvPolynomial (Fin 7) L) i (C c)) A * B) = 0 := by
      linear_combination aeval (update (X : Fin 7 → MvPolynomial (Fin 7) L) i (C c)) B * hab -
        B * hev
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hb_ne)
  -- Pick `c0, c2, c3 : L` where `Q3` doesn't vanish on the slice `X 0 ↦ c0, X 2 ↦ c2, X 3 ↦ c3`!
  have : Infinite L := Infinite.of_injective _ (Nat.cast_injective (R := L))
  have hex_pt : ∃ pt : Fin 7 → L, MvPolynomial.eval pt Q3 ≠ 0 := by
    by_contra hall; push Not at hall
    exact hQ3_ne (MvPolynomial.funext fun pt => by rw [hall pt, map_zero])
  obtain ⟨pt, hpt⟩ := hex_pt
  let proj023 : Fin 7 → MvPolynomial (Fin 7) L :=
    ![C (pt 0), X 1, C (pt 2), C (pt 3), X 4, X 5, X 6]
  let P4 := aeval proj023 P3
  let Q4 := aeval proj023 Q3
  have heval_aeval_L : ∀ {n : ℕ} (v : Fin n → L) (f : Fin n → MvPolynomial (Fin n) L)
      (F : MvPolynomial (Fin n) L),
      MvPolynomial.eval v (aeval f F) = MvPolynomial.eval (fun i => MvPolynomial.eval v (f i)) F := by
    intro n v f F
    induction F using MvPolynomial.induction_on with
    | C c => rw [aeval_C, MvPolynomial.algebraMap_eq, eval_C, eval_C]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | mul_X a i ha => rw [map_mul, map_mul, map_mul, ha, aeval_X, eval_X]
  have hdeg_aeval_zero : ∀ {n : ℕ} (f : Fin n → MvPolynomial (Fin n) L) (k : Fin n)
      (F : MvPolynomial (Fin n) L), (∀ i, (f i).degreeOf k = 0) → (aeval f F).degreeOf k = 0 := by
    intro n f k F hf
    induction F using MvPolynomial.induction_on with
    | C c => rw [aeval_C, MvPolynomial.algebraMap_eq, degreeOf_C]
    | add a b ha hb =>
      rw [map_add]; exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le ha.le hb.le))
    | mul_X a i ha =>
      rw [map_mul, aeval_X]
      exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by rw [ha, hf i]))
  have hQ4_ne : Q4 ≠ 0 := fun hz => hpt (by
    have h1 := congrArg (MvPolynomial.eval pt) hz
    rw [map_zero, heval_aeval_L] at h1
    have hfun : (fun i : Fin 7 => MvPolynomial.eval pt (proj023 i)) = pt := by
      funext i; fin_cases i <;> simp [proj023]
    rwa [hfun] at h1)
  have hP4_free : P4.degreeOf 0 = 0 ∧ P4.degreeOf 2 = 0 ∧ P4.degreeOf 3 = 0 := by
    have hfree : ∀ (k : Fin 7), k = 0 ∨ k = 2 ∨ k = 3 → (aeval proj023 P3).degreeOf k = 0 := fun k hk =>
      hdeg_aeval_zero proj023 k P3 fun j => by
        rcases hk with rfl | rfl | rfl <;> fin_cases j <;> simp [proj023, degreeOf_C, degreeOf_X]
    exact ⟨hfree 0 (Or.inl rfl), hfree 2 (Or.inr (Or.inl rfl)), hfree 3 (Or.inr (Or.inr rfl))⟩
  have hQ4_free : Q4.degreeOf 0 = 0 ∧ Q4.degreeOf 2 = 0 ∧ Q4.degreeOf 3 = 0 := by
    have hfree : ∀ (k : Fin 7), k = 0 ∨ k = 2 ∨ k = 3 → (aeval proj023 Q3).degreeOf k = 0 := fun k hk =>
      hdeg_aeval_zero proj023 k Q3 fun j => by
        rcases hk with rfl | rfl | rfl <;> fin_cases j <;> simp [proj023, degreeOf_C, degreeOf_X]
    exact ⟨hfree 0 (Or.inl rfl), hfree 2 (Or.inr (Or.inl rfl)), hfree 3 (Or.inr (Or.inr rfl))⟩
  have hprop34 : Q4 * P3 = P4 * Q3 := by
    -- Apply `hspec_var` sequentially at `i = 0`, then `i = 3` (since `P3, Q3` already have `degreeOf 2 = 0`!)
    let u0 := update (X : Fin 7 → MvPolynomial (Fin 7) L) 0 (C (pt 0))
    let u3 := update (X : Fin 7 → MvPolynomial (Fin 7) L) 3 (C (pt 3))
    have hs0 := hspec_var (i := 0) (pt 0) hQ3_ne hpd3_0
    have hQ3_u0_ne : aeval u0 Q3 ≠ 0 := fun hz => hpt (by
      have h1 := congrArg (MvPolynomial.eval pt) hz
      rw [map_zero, heval_aeval_L] at h1
      have hfun : (fun i : Fin 7 => MvPolynomial.eval pt (u0 i)) = pt := by
        funext i; fin_cases i <;> simp [u0, update]
      rwa [hfun] at h1)
    have hpd_u0_3 : pderiv 3 (aeval u0 P3) * aeval u0 Q3 = aeval u0 P3 * pderiv 3 (aeval u0 Q3) :=
      hpd_transfer hQ3_ne hs0 hpd3_3
    have hs3 := hspec_var (i := 3) (pt 3) hQ3_u0_ne hpd_u0_3
    have heq_comp : ∀ F : MvPolynomial (Fin 7) L, F.degreeOf 2 = 0 →
        aeval u3 (aeval u0 F) = aeval proj023 F := fun F hF2 => by
      have hcomp : ∀ G : MvPolynomial (Fin 7) L,
          aeval u3 (aeval u0 G) = aeval (fun i => aeval u3 (u0 i)) G := fun G => by
        induction G using MvPolynomial.induction_on with
        | C c => rw [aeval_C, MvPolynomial.algebraMap_eq, aeval_C, MvPolynomial.algebraMap_eq, aeval_C, MvPolynomial.algebraMap_eq]
        | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
        | mul_X a i ha => rw [map_mul, map_mul, map_mul, ha, aeval_X, aeval_X]
      rw [hcomp F]
      refine aeval_eq_of_degreeOf_eq_zero hF2 (fun j hj => ?_)
      fin_cases j <;> simp [u0, u3, update, proj023] at hj ⊢
    rw [heq_comp P3 hP3_d2, heq_comp Q3 hQ3_d2] at hs3
    have hmul : aeval u0 Q3 * (Q4 * P3 - P4 * Q3) = 0 := by
      linear_combination Q4 * hs0 + Q3 * hs3
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hQ3_u0_ne)
  -- Transport `h14_3` to `(P4, Q4)`:
  have h14_4 : aeval (V 0) P4 * aeval (V 3) Q4 = aeval (V 3) P4 * aeval (V 0) Q4 :=
    cross_of_prop (V 0) (V 3) (hneV Q3 hQ3_ne).1 (hneV Q3 hQ3_ne).2.2 h14_3 hprop34
  -- Step 3: In `h14_4`, `P4, Q4` depend ONLY on `(X 1, X 4, X 5, X 6)`!
  -- Look at `V 0` vs `V 3` on `{1, 4, 5, 6}`:
  -- `V 0` on `{1, 4, 5, 6}` is `(p, P, Q, W)` where `W = γ(c-d) + v h` (NO `r = X 6`!).
  -- `V 3` on `{1, 4, 5, 6}` is `(r, Q, R, W + u(s-t))` where `r = X 6` ONLY appears in slot `1`!
  -- Differentiate `h14_4` w.r.t. `r = X 6` to drop `X 1`!
  have hpd_V0_6 : ∀ F : MvPolynomial (Fin 7) L,
      F.degreeOf 0 = 0 → F.degreeOf 2 = 0 → F.degreeOf 3 = 0 →
      pderiv (6 : Fin 10) (aeval (V 0) F) = 0 := fun F h0 h2 h3 => by
    rw [pderiv_aeval_fin]
    refine Finset.sum_eq_zero fun i _ => ?_
    fin_cases i
    · rw [pderiv_eq_zero_of_notMem_vars (fun hm => by
        obtain ⟨m, hms, h0m⟩ := (mem_vars_iff_mem_support 0).mp hm
        have := le_trans (le_degreeOf_of_mem_support 0 hms) (le_of_eq h0)
        have := Finsupp.mem_support_iff.mp h0m; omega), map_zero, zero_mul]
    · simp [V, Tinv, mixedU, mixedP, pderiv_X]
    · rw [pderiv_eq_zero_of_notMem_vars (fun hm => by
        obtain ⟨m, hms, h2m⟩ := (mem_vars_iff_mem_support 2).mp hm
        have := le_trans (le_degreeOf_of_mem_support 2 hms) (le_of_eq h2)
        have := Finsupp.mem_support_iff.mp h2m; omega), map_zero, zero_mul]
    · rw [pderiv_eq_zero_of_notMem_vars (fun hm => by
        obtain ⟨m, hms, h3m⟩ := (mem_vars_iff_mem_support 3).mp hm
        have := le_trans (le_degreeOf_of_mem_support 3 hms) (le_of_eq h3)
        have := Finsupp.mem_support_iff.mp h3m; omega), map_zero, zero_mul]
    · simp [V, Tinv, mixedU, mixedP, pderiv_X]
    · simp [V, Tinv, mixedU, mixedP, pderiv_X]
    · simp [V, Tinv, mixedU, mixedP, pderiv_X]
  have hpd_V3_6 : ∀ F : MvPolynomial (Fin 7) L,
      pderiv (6 : Fin 10) (aeval (V 3) F) = aeval (V 3) (pderiv 1 F) := fun F => by
    rw [pderiv_aeval_fin, Finset.sum_eq_single (1 : Fin 7)]
    · simp [V, Tinv, mixedU, mixedP, pderiv_X]
    · intro i _ hi; fin_cases i <;> simp [V, Tinv, mixedU, mixedP, pderiv_X] at hi ⊢
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpd4_1 : pderiv (1 : Fin 7) P4 * Q4 = P4 * pderiv (1 : Fin 7) Q4 := by
    have hd := congrArg (pderiv (6 : Fin 10)) h14_4
    simp only [Derivation.leibniz, smul_eq_mul, hpd_V0_6 P4 hP4_free.1 hP4_free.2.1 hP4_free.2.2,
      hpd_V0_6 Q4 hQ4_free.1 hQ4_free.2.1 hQ4_free.2.2, hpd_V3_6, mul_zero, zero_add, add_zero] at hd
    have hmul : aeval (V 0) Q4 * aeval (V 3) (pderiv 1 P4 * Q4 - P4 * pderiv 1 Q4) = 0 := by
      rw [map_sub, map_mul, map_mul]
      linear_combination -(aeval (V 3) Q4) * hd + aeval (V 3) (pderiv 1 Q4) * h14_4
    have hzero := (mul_eq_zero.mp hmul).resolve_left (hneV Q4 hQ4_ne).1
    exact sub_eq_zero.mp (hV3_inj (hzero.trans (map_zero _).symm))
  -- Specialize `X 1 ↦ pt 1` to get `(P5, Q5)` depending ONLY on `(X 4, X 5, X 6)`!
  let u1 := update (X : Fin 7 → MvPolynomial (Fin 7) L) 1 (C (pt 1))
  let P5 := aeval u1 P4
  let Q5 := aeval u1 Q4
  have hQ5_ne : Q5 ≠ 0 := fun hz => hpt (by
    have h1 := congrArg (MvPolynomial.eval pt) hz
    rw [map_zero, heval_aeval_L] at h1
    have hfun : (fun i : Fin 7 => MvPolynomial.eval pt (u1 i)) = pt := by
      funext i; fin_cases i <;> simp [u1, update]
    rw [hfun, heval_aeval_L] at h1
    have hfun2 : (fun i : Fin 7 => MvPolynomial.eval pt (proj023 i)) = pt := by
      funext i; fin_cases i <;> simp [proj023]
    rwa [hfun2] at h1)
  have hprop45 : Q5 * P4 = P5 * Q4 := hspec_var (i := 1) (pt 1) hQ4_ne hpd4_1
  have h14_5 : aeval (V 0) P5 * aeval (V 3) Q5 = aeval (V 3) P5 * aeval (V 0) Q5 :=
    cross_of_prop (V 0) (V 3) (hneV Q4 hQ4_ne).1 (hneV Q4 hQ4_ne).2.2 h14_4 hprop45
  have hdeg_P5Q5 : ∀ (F : MvPolynomial (Fin 7) L),
      F.degreeOf 0 = 0 → F.degreeOf 2 = 0 → F.degreeOf 3 = 0 →
      ∀ k : Fin 7, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 → (aeval u1 F).degreeOf k = 0 := by
    intro F h0 h2 h3 k hk
    rcases hk with rfl | rfl | rfl | rfl
    · have hu1_fix : ∀ (G : MvPolynomial (Fin 7) L), G.degreeOf 0 = 0 → (aeval u1 G).degreeOf 0 = 0 := by
        intro G hG0
        refine Nat.eq_zero_of_le_zero ?_
        rw [degreeOf_eq_sup]; refine Finset.sup_le fun m hm => Nat.le_zero.mpr ?_
        by_contra hpos
        apply (mem_support_iff.mp hm)
        rw [G.as_sum, map_sum, coeff_sum]
        refine Finset.sum_eq_zero fun n hn => ?_
        have hn0 : n 0 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 0 hn).trans hG0.le)
        rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        have hd0 : ((C (G.coeff n) : MvPolynomial (Fin 7) L) * ∏ i : Fin 7, u1 i ^ n i).degreeOf 0 = 0 := by
          refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans ?_); rw [degreeOf_C, zero_add]
          refine (degreeOf_prod_le _ _ _).trans ?_
          rw [Finset.sum_eq_zero]; intro j _
          refine Nat.eq_zero_of_le_zero ((degreeOf_pow_le _ _ _).trans ?_)
          fin_cases j
          · simp [hn0]
          · simp [u1, update, degreeOf_C]
          · simp [u1, update, degreeOf_X]
          · simp [u1, update, degreeOf_X]
          · simp [u1, update, degreeOf_X]
          · simp [u1, update, degreeOf_X]
          · simp [u1, update, degreeOf_X]
        by_contra hne
        have := le_trans (le_degreeOf_of_mem_support 0 (mem_support_iff.mpr hne)) hd0.le; omega
      exact hu1_fix F h0
    · exact hdeg_aeval_zero u1 1 F fun j => by fin_cases j <;> simp [u1, degreeOf_C, degreeOf_X]
    · have hu1_fix : ∀ (G : MvPolynomial (Fin 7) L), G.degreeOf 2 = 0 → (aeval u1 G).degreeOf 2 = 0 := by
        intro G hG2
        refine Nat.eq_zero_of_le_zero ?_
        rw [degreeOf_eq_sup]; refine Finset.sup_le fun m hm => Nat.le_zero.mpr ?_
        by_contra hpos
        apply (mem_support_iff.mp hm)
        rw [G.as_sum, map_sum, coeff_sum]
        refine Finset.sum_eq_zero fun n hn => ?_
        have hn2 : n 2 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 2 hn).trans hG2.le)
        rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        have hd2 : ((C (G.coeff n) : MvPolynomial (Fin 7) L) * ∏ i : Fin 7, u1 i ^ n i).degreeOf 2 = 0 := by
          refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans ?_); rw [degreeOf_C, zero_add]
          refine (degreeOf_prod_le _ _ _).trans ?_
          rw [Finset.sum_eq_zero]; intro j _
          refine Nat.eq_zero_of_le_zero ((degreeOf_pow_le _ _ _).trans ?_)
          fin_cases j
          · simp [u1, update, degreeOf_X]
          · simp [u1, update, degreeOf_C]
          · simp [hn2]
          · simp [u1, update, degreeOf_X]
          · simp [u1, update, degreeOf_X]
          · simp [u1, update, degreeOf_X]
          · simp [u1, update, degreeOf_X]
        by_contra hne
        have := le_trans (le_degreeOf_of_mem_support 2 (mem_support_iff.mpr hne)) hd2.le; omega
      exact hu1_fix F h2
    · have hu1_fix : ∀ (G : MvPolynomial (Fin 7) L), G.degreeOf 3 = 0 → (aeval u1 G).degreeOf 3 = 0 := by
        intro G hG3
        refine Nat.eq_zero_of_le_zero ?_
        rw [degreeOf_eq_sup]; refine Finset.sup_le fun m hm => Nat.le_zero.mpr ?_
        by_contra hpos
        apply (mem_support_iff.mp hm)
        rw [G.as_sum, map_sum, coeff_sum]
        refine Finset.sum_eq_zero fun n hn => ?_
        have hn3 : n 3 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 3 hn).trans hG3.le)
        rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        have hd3 : ((C (G.coeff n) : MvPolynomial (Fin 7) L) * ∏ i : Fin 7, u1 i ^ n i).degreeOf 3 = 0 := by
          refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans ?_); rw [degreeOf_C, zero_add]
          refine (degreeOf_prod_le _ _ _).trans ?_
          rw [Finset.sum_eq_zero]; intro j _
          refine Nat.eq_zero_of_le_zero ((degreeOf_pow_le _ _ _).trans ?_)
          fin_cases j
          · simp [u1, update, degreeOf_X]
          · simp [u1, update, degreeOf_C]
          · simp [u1, update, degreeOf_X]
          · simp [hn3]
          · simp [u1, update, degreeOf_X]
          · simp [u1, update, degreeOf_X]
          · simp [u1, update, degreeOf_X]
        by_contra hne
        have := le_trans (le_degreeOf_of_mem_support 3 (mem_support_iff.mpr hne)) hd3.le; omega
      exact hu1_fix F h3
  -- Step 4: Apply `mixed_threeVar_const_of_free` to `(P5, Q5)`!
  obtain ⟨θ, hP5_eq⟩ := mixed_threeVar_const_of_free hγ hu hv hQ5_ne
    (hdeg_P5Q5 P4 hP4_free.1 hP4_free.2.1 hP4_free.2.2)
    (hdeg_P5Q5 Q4 hQ4_free.1 hQ4_free.2.1 hQ4_free.2.2) h14_5
  have hP0_eq : P0 = C θ * Q0 := by
    have hP4_eq : P4 = C θ * Q4 := by
      have : Q5 * (P4 - C θ * Q4) = 0 := by linear_combination hprop45 + Q4 * hP5_eq
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hQ5_ne)
    have hP3_eq : P3 = C θ * Q3 := by
      have : Q4 * (P3 - C θ * Q3) = 0 := by linear_combination hprop34 + Q3 * hP4_eq
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hQ4_ne)
    have : Q3 * (P0 - C θ * Q0) = 0 := by linear_combination hprop03 + Q0 * hP3_eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hQ3_ne)
  refine ⟨θ, ?_⟩
  have := congrArg (aeval Tinv) hP0_eq
  simpa only [P0, Q0, map_mul, aeval_C, MvPolynomial.algebraMap_eq, hTTinv] using this

end MixedRigidity

/-! ## Section 3: Lemma 16.2 & Theorem 16.3 — Actual-rule mixed-row exclusion -/

section MixedActualRule

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L]

/-- Helper: `coeff 0` and `coeff 1` of `aeval (initSeries x p q)` of a `rename (lowerFaceMap ℓ) P`. -/
private theorem coeff0_and_coeff1_lowSeries
    {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {x p q y₀ : L}
    (ha₀ : eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) ≠ 0)
    (hsol : eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (const7Free R)) +
            y₀ * eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) = 0)
    {γ u v : L}
    (hgrad : ∀ k : Fin 6,
      eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (const7Free R))) +
        y₀ * eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (pivot7Free R))) =
      -(eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) *
        (![0, γ, -γ, u, 0, v] : Fin 6 → L) k))
    (ℓ : Fin 4) :
    haveI : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
    PowerSeries.constantCoeff (lowSolveSeries hR ha₀ ℓ - PowerSeries.C (C y₀)) = 0 ∧
    PowerSeries.coeff 1 (lowSolveSeries hR ha₀ ℓ - PowerSeries.C (C y₀)) = mixedP γ u v ℓ := by
  haveI : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  set a₀ : L := eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R))
  set y : PowerSeries (SrcPoly L) := lowSolveSeries hR ha₀ ℓ - PowerSeries.C (C y₀)
  have hmul : lowASeries R x p q ℓ * y = -(lowBSeries R x p q ℓ + PowerSeries.C (C y₀) * lowASeries R x p q ℓ) := by
    dsimp only [y]
    rw [mul_sub, lowASeries_mul_lowSolveSeries hR ha₀ ℓ]
    ring
  -- Helper: `constantCoeff` and `coeff 1` of `aeval (initSeries x p q) (rename (lowerFaceMap ℓ) F)`
  -- for any `F : MvPolynomial (Fin 7) K`!
  have hcoeff1_mul : ∀ f g : PowerSeries (SrcPoly L),
      PowerSeries.coeff 1 (f * g) =
        PowerSeries.constantCoeff f * PowerSeries.coeff 1 g +
        PowerSeries.coeff 1 f * PowerSeries.constantCoeff g := fun f g => by
    rw [PowerSeries.coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} from rfl]
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  have hlin : ∀ F : MvPolynomial (Fin 7) K,
      PowerSeries.constantCoeff (aeval (initSeries x p q) (rename (lowerFaceMap ℓ) F)) =
        C (eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) F)) ∧
      PowerSeries.coeff 1 (aeval (initSeries x p q) (rename (lowerFaceMap ℓ) F)) =
        ∑ k : Fin 6, C (eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ F))) *
          X (lowerFace6 ℓ k) := by
    intro F
    let δvec : Fin 7 → SrcPoly L := Fin.cases (motive := fun _ => SrcPoly L) 0 (fun k : Fin 6 => X (lowerFace6 ℓ k))
    have hcomp : aeval (initSeries x p q) (rename (lowerFaceMap ℓ) F) =
        aeval (fun i : Fin 7 => PowerSeries.C (C (lowerLevel7 x p q i)) +
          PowerSeries.X * PowerSeries.C (δvec i))
          (MvPolynomial.map (algebraMap K L) F) := by
      rw [aeval_rename, aeval_map_algebraMap]
      congr 2; funext i
      fin_cases ℓ <;> fin_cases i <;>
        simp [initSeries, lowerFaceMap, lowerLevel7, lowerFace6, δvec, map_zero, mul_zero, add_zero] <;>
        rfl
    rw [hcomp]
    have hmap_pd : ∀ k : Fin 6, MvPolynomial.map (algebraMap K L) (pderiv k.succ F) =
        pderiv k.succ (MvPolynomial.map (algebraMap K L) F) := fun k => (MvPolynomial.pderiv_map).symm
    simp_rw [hmap_pd]
    induction (MvPolynomial.map (algebraMap K L) F) using MvPolynomial.induction_on with
    | C c =>
      constructor
      · simp [IsScalarTower.algebraMap_apply L (SrcPoly L) (PowerSeries (SrcPoly L)),
          MvPolynomial.algebraMap_eq]
      · simp [IsScalarTower.algebraMap_apply L (SrcPoly L) (PowerSeries (SrcPoly L)),
          MvPolynomial.algebraMap_eq, PowerSeries.coeff_C]
    | add f g hf hg =>
      constructor
      · simp only [map_add, hf.1, hg.1]
      · simp only [map_add, hf.2, hg.2, eval_add, add_mul, Finset.sum_add_distrib]
    | mul_X f j hf =>
      constructor
      · simp only [map_mul, aeval_X, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
          zero_mul, add_zero, eval_X, hf.1]
      · rw [map_mul, hcoeff1_mul, hf.1, hf.2, aeval_X]
        have hc1_C : PowerSeries.coeff 1 (PowerSeries.C (C (lowerLevel7 x p q j)) : PowerSeries (SrcPoly L)) = 0 := by
          simp [PowerSeries.coeff_C]
        have hc1_XC : PowerSeries.coeff 1 (PowerSeries.X * PowerSeries.C (δvec j)) = δvec j := by
          rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C]
        simp only [map_add, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, zero_mul, add_zero,
          hc1_C, hc1_XC, zero_add]
        simp only [Derivation.leibniz, smul_eq_mul, eval_X, pderiv_X, map_add, map_mul]
        by_cases hj : j = 0
        · subst hj
          simp only [δvec, Fin.cases_zero, mul_zero, zero_add]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hne : (0 : Fin 7) ≠ k.succ := (Fin.succ_ne_zero k).symm
          have hsing : ((Pi.single k.succ (1 : MvPolynomial (Fin 7) L) : Fin 7 → MvPolynomial (Fin 7) L) 0) = 0 :=
            Pi.single_eq_of_ne hne 1
          rw [hsing, map_zero, map_zero, mul_zero, zero_add]; ring
        · obtain ⟨k₀, rfl⟩ := Fin.exists_succ_eq.mpr hj
          simp only [δvec, Fin.cases_succ]
          have hsum_s : ∑ k : Fin 6, (C (MvPolynomial.eval (lowerLevel7 x p q) f) *
                C (MvPolynomial.eval (lowerLevel7 x p q) ((Pi.single k.succ (1 : MvPolynomial (Fin 7) L) : Fin 7 → MvPolynomial (Fin 7) L) k₀.succ)) +
              C (lowerLevel7 x p q k₀.succ) * C (MvPolynomial.eval (lowerLevel7 x p q) (pderiv k.succ f))) * X (lowerFace6 ℓ k) =
            C (MvPolynomial.eval (lowerLevel7 x p q) f) * X (lowerFace6 ℓ k₀) +
            C (lowerLevel7 x p q k₀.succ) * ∑ k : Fin 6, C (MvPolynomial.eval (lowerLevel7 x p q) (pderiv k.succ f)) * X (lowerFace6 ℓ k) := by
            rw [Finset.sum_congr rfl fun k _ => add_mul _ _ _, Finset.sum_add_distrib]
            congr 1
            · rw [Finset.sum_eq_single k₀]
              · simp [Pi.single_eq_same]
              · intro k _ hk; simp [Pi.single_eq_of_ne (fun h => hk (Fin.succ_injective _ h.symm))]
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_; ring
          rw [hsum_s]; ring
  have hA_eq : lowASeries R x p q ℓ = aeval (initSeries x p q) (rename (lowerFaceMap ℓ) (pivot7Free R)) := by
    rw [lowASeries, lowerA_eq_rename hR ℓ]
  have hB_eq : lowBSeries R x p q ℓ = aeval (initSeries x p q) (rename (lowerFaceMap ℓ) (const7Free R)) := by
    rw [lowBSeries, lowerB_eq_rename hR ℓ]
  have hA0 := (hlin (pivot7Free R)).1
  have hA1 := (hlin (pivot7Free R)).2
  have hB0 := (hlin (const7Free R)).1
  have hB1 := (hlin (const7Free R)).2
  rw [← hA_eq] at hA0 hA1
  rw [← hB_eq] at hB0 hB1
  have hy0 : PowerSeries.constantCoeff y = 0 := by
    have hc0 := congrArg PowerSeries.constantCoeff hmul
    simp only [map_mul, map_neg, map_add, PowerSeries.constantCoeff_C, hA0, hB0] at hc0
    have hrhs : -(C (eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (const7Free R))) +
        C y₀ * C a₀) = (0 : SrcPoly L) := by
      rw [← map_mul, ← map_add, ← map_neg, hsol, neg_zero, map_zero]
    rw [hrhs] at hc0
    exact (mul_eq_zero.mp hc0).resolve_left (C_ne_zero.mpr ha₀)
  refine ⟨hy0, ?_⟩
  have hc1 := congrArg (PowerSeries.coeff 1) hmul
  rw [hcoeff1_mul, hy0, mul_zero, add_zero, hA0] at hc1
  simp only [map_neg, map_add, PowerSeries.coeff_C_mul, hB1, hA1] at hc1
  have hsum_rhs : -(∑ k : Fin 6, C (MvPolynomial.eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (const7Free R)))) * X (lowerFace6 ℓ k) +
      C y₀ * ∑ k : Fin 6, C (MvPolynomial.eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (pivot7Free R)))) * X (lowerFace6 ℓ k)) =
      C a₀ * mixedP γ u v ℓ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    have hterm : ∀ k : Fin 6,
        -(C (MvPolynomial.eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (const7Free R)))) * X (lowerFace6 ℓ k) +
          C y₀ * (C (MvPolynomial.eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (pivot7Free R)))) * X (lowerFace6 ℓ k))) =
        C a₀ * (C ((![0, γ, -γ, u, 0, v] : Fin 6 → L) k) * X (lowerFace6 ℓ k)) := by
      intro k
      have hk := hgrad k
      have hC : (C (MvPolynomial.eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (const7Free R))) +
          y₀ * MvPolynomial.eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (pivot7Free R)))) : SrcPoly L) =
          C (-(a₀ * (![0, γ, -γ, u, 0, v] : Fin 6 → L) k)) := congrArg C hk
      simp only [map_add, map_mul, map_neg] at hC
      linear_combination -hC * X (lowerFace6 ℓ k)
    rw [Finset.sum_congr rfl fun k _ => hterm k, ← Finset.mul_sum]
    congr 1
    rw [Fin.sum_univ_six]
    fin_cases ℓ <;> simp [lowerFace6, mixedP, map_neg] <;> ring
  rw [hsum_rhs] at hc1
  exact mul_left_cancel₀ (C_ne_zero.mpr ha₀) hc1

/-- Helper: if a power-series vector `U : Fin 7 → PowerSeries (SrcPoly L)` has `constantCoeff = 0`
and `coeff 1 = u`, then for any polynomial `F : MvPolynomial (Fin 7) L` whose homogeneous
components below `r` vanish, `aeval U F` has `coeff m = 0` for `m < r` and
`coeff r = aeval u (homogeneousComponent r F)`. -/
private theorem coeff_aeval_ps_of_lowest_homog
    {U : Fin 7 → PowerSeries (SrcPoly L)} {u : Fin 7 → SrcPoly L}
    (h0 : ∀ i, PowerSeries.constantCoeff (U i) = 0)
    (h1 : ∀ i, PowerSeries.coeff 1 (U i) = u i)
    {F : MvPolynomial (Fin 7) L} {r : ℕ}
    (hlow : ∀ d < r, homogeneousComponent d F = 0) :
    (∀ m < r, PowerSeries.coeff m (aeval U F) = 0) ∧
    PowerSeries.coeff r (aeval U F) = aeval u (homogeneousComponent r F) := by
  -- Write `U i = PowerSeries.X * V i` with `constantCoeff (V i) = u i`
  have hUV : ∀ i, ∃ V : PowerSeries (SrcPoly L), U i = PowerSeries.X * V ∧ PowerSeries.constantCoeff V = u i := by
    intro i
    obtain ⟨V, hV⟩ := PowerSeries.X_dvd_iff.mpr (h0 i)
    refine ⟨V, hV, ?_⟩
    have hc1 := congrArg (PowerSeries.coeff 1) hV
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff, h1 i] at hc1
    exact hc1.symm
  choose V hU_eq hV0 using hUV
  -- For any monomial `m` of degree `d = m.sum (fun _ k => k)`:
  -- `aeval U (monomial m c) = PowerSeries.X ^ d * (PowerSeries.C (C c) * ∏ i, V i ^ m i)`
  have hmon : ∀ (m : Fin 7 →₀ ℕ) (c : L),
      let d := m.sum (fun _ k => k)
      (∀ k < d, PowerSeries.coeff k (aeval U (monomial m c)) = 0) ∧
      PowerSeries.coeff d (aeval U (monomial m c)) = aeval u (monomial m c) := by
    intro m c d
    have hprod : aeval U (monomial m c) =
        PowerSeries.X ^ d * (PowerSeries.C (C c) * ∏ i : Fin 7, V i ^ m i) := by
      rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      have hpow : ∏ i : Fin 7, U i ^ m i = PowerSeries.X ^ d * ∏ i : Fin 7, V i ^ m i := by
        simp_rw [hU_eq, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        congr 2
        dsimp only [d]
        exact (Finsupp.sum_fintype m (fun _ k => k) (fun _ => rfl)).symm
      rw [hpow, IsScalarTower.algebraMap_apply L (SrcPoly L) (PowerSeries (SrcPoly L)),
        MvPolynomial.algebraMap_eq]
      change PowerSeries.C (C c) * (PowerSeries.X ^ d * ∏ i : Fin 7, V i ^ m i) = _
      ring
    rw [hprod]
    constructor
    · intro k hk
      rw [PowerSeries.coeff_X_pow_mul']
      simp [not_le.mpr hk]
    · rw [PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff,
        map_mul, map_prod, PowerSeries.constantCoeff_C, aeval_monomial,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      simp only [map_pow, hV0, MvPolynomial.algebraMap_eq]
  -- Decompose `F = ∑ d ∈ range (F.totalDegree + 1), homogeneousComponent d F`
  have hsum_F : F = ∑ d ∈ Finset.range (F.totalDegree + 1), homogeneousComponent d F :=
    (sum_homogeneousComponent F).symm
  -- For any `d`-homogeneous `H`: `coeff k (aeval U H) = 0` for `k < d`, `coeff d = aeval u H`
  have hhom : ∀ (d : ℕ) (H : MvPolynomial (Fin 7) L), H.IsHomogeneous d →
      (∀ k < d, PowerSeries.coeff k (aeval U H) = 0) ∧
      PowerSeries.coeff d (aeval U H) = aeval u H := by
    intro d H hH
    have hH_sum : H = ∑ m ∈ H.support, monomial m (H.coeff m) := H.as_sum
    constructor
    · intro k hk
      conv_lhs => rw [hH_sum]
      rw [map_sum, map_sum]
      refine Finset.sum_eq_zero fun m hm => ?_
      have hmd : m.sum (fun _ e => e) = d := by
        simpa [Finsupp.weight_apply, smul_eq_mul, mul_one] using hH (mem_support_iff.mp hm)
      exact (hmon m (H.coeff m)).1 k (hmd ▸ hk)
    · conv_lhs => rw [hH_sum]
      conv_rhs => rw [hH_sum]
      rw [map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmd : m.sum (fun _ e => e) = d := by
        simpa [Finsupp.weight_apply, smul_eq_mul, mul_one] using hH (mem_support_iff.mp hm)
      exact hmd ▸ (hmon m (H.coeff m)).2
  constructor
  · intro k hk
    conv_lhs => rw [hsum_F]
    rw [map_sum, map_sum]
    refine Finset.sum_eq_zero fun d _ => ?_
    by_cases hdr : d < r
    · rw [hlow d hdr, map_zero, map_zero]
    · exact (hhom d _ (homogeneousComponent_isHomogeneous d F)).1 k (by omega)
  · conv_lhs => rw [hsum_F]
    rw [map_sum, map_sum]
    by_cases hr : r ∈ Finset.range (F.totalDegree + 1)
    · rw [Finset.sum_eq_single r]
      · exact (hhom r _ (homogeneousComponent_isHomogeneous r F)).2
      · intro d _ hdr
        by_cases hlt : d < r
        · rw [hlow d hlt, map_zero, map_zero]
        · exact (hhom d _ (homogeneousComponent_isHomogeneous d F)).1 r (by omega)
      · intro h; exact absurd hr h
    · have hr_gt : F.totalDegree < r := by simpa [Finset.mem_range] using hr
      have hcomp_zero : homogeneousComponent r F = 0 :=
        homogeneousComponent_eq_zero r F hr_gt
      rw [hcomp_zero, map_zero]
      refine Finset.sum_eq_zero fun d hd => ?_
      have hdr : d < r := lt_of_lt_of_le (Finset.mem_range.mp hd) (by omega)
      rw [hlow d hdr, map_zero, map_zero]

/-- Helper: every nonzero polynomial has a smallest degree `r` with `homogeneousComponent r F ≠ 0`. -/
private theorem exists_lowest_homog {n : ℕ} {F : MvPolynomial (Fin n) L} (hF : F ≠ 0) :
    ∃ r : ℕ, homogeneousComponent r F ≠ 0 ∧ ∀ d < r, homogeneousComponent d F = 0 := by
  classical
  have hex : ∃ r : ℕ, homogeneousComponent r F ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hF
    rw [← sum_homogeneousComponent F]
    exact Finset.sum_eq_zero fun d _ => hall d
  exact ⟨Nat.find hex, Nat.find_spec hex, fun d hd => not_not.mp (Nat.find_min hex hd)⟩

private theorem upperInputSeries_mixed_jet
    {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {x p q y₀ γ u v : L}
    (ha₀ : eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) ≠ 0)
    (hsol : eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (const7Free R)) +
            y₀ * eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) = 0)
    (hgrad : ∀ k : Fin 6,
      eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (const7Free R))) +
        y₀ * eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (pivot7Free R))) =
      -(eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) *
        (![0, γ, -γ, u, 0, v] : Fin 6 → L) k))
    (k : Fin 4) :
    (∀ i : Fin 7, PowerSeries.constantCoeff (upperInputSeries hR ha₀ y₀ k i) = 0) ∧
    (∀ i : Fin 7, PowerSeries.coeff 1 (upperInputSeries hR ha₀ y₀ k i) = mixedU γ u v k i) := by
  have hc0 := coeff0_and_coeff1_lowSeries hR ha₀ hsol hgrad 0
  have hc1 := coeff0_and_coeff1_lowSeries hR ha₀ hsol hgrad 1
  have hc2 := coeff0_and_coeff1_lowSeries hR ha₀ hsol hgrad 2
  have hc3 := coeff0_and_coeff1_lowSeries hR ha₀ hsol hgrad 3
  have hX0 : ∀ a : Fin 10, PowerSeries.constantCoeff (PowerSeries.X * PowerSeries.C (X a : SrcPoly L)) = 0 := fun a => by
    rw [map_mul, PowerSeries.constantCoeff_X, zero_mul]
  have hX1 : ∀ a : Fin 10, PowerSeries.coeff 1 (PowerSeries.X * PowerSeries.C (X a : SrcPoly L)) = X a := fun a => by
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C]
  constructor
  · intro i
    match k, i with
    | 0, 0 => exact hX0 0 | 0, 1 => exact hX0 4 | 0, 2 => exact hX0 5 | 0, 3 => exact hX0 6
    | 0, 4 => exact hc0.1 | 0, 5 => exact hc1.1 | 0, 6 => exact hc2.1
    | 1, 0 => exact hX0 1 | 1, 1 => exact hX0 4 | 1, 2 => exact hX0 7 | 1, 3 => exact hX0 8
    | 1, 4 => exact hc0.1 | 1, 5 => exact hc1.1 | 1, 6 => exact hc3.1
    | 2, 0 => exact hX0 2 | 2, 1 => exact hX0 5 | 2, 2 => exact hX0 7 | 2, 3 => exact hX0 9
    | 2, 4 => exact hc0.1 | 2, 5 => exact hc2.1 | 2, 6 => exact hc3.1
    | 3, 0 => exact hX0 3 | 3, 1 => exact hX0 6 | 3, 2 => exact hX0 8 | 3, 3 => exact hX0 9
    | 3, 4 => exact hc1.1 | 3, 5 => exact hc2.1 | 3, 6 => exact hc3.1
  · intro i
    match k, i with
    | 0, 0 => exact hX1 0 | 0, 1 => exact hX1 4 | 0, 2 => exact hX1 5 | 0, 3 => exact hX1 6
    | 0, 4 => exact hc0.2 | 0, 5 => exact hc1.2 | 0, 6 => exact hc2.2
    | 1, 0 => exact hX1 1 | 1, 1 => exact hX1 4 | 1, 2 => exact hX1 7 | 1, 3 => exact hX1 8
    | 1, 4 => exact hc0.2 | 1, 5 => exact hc1.2 | 1, 6 => exact hc3.2
    | 2, 0 => exact hX1 2 | 2, 1 => exact hX1 5 | 2, 2 => exact hX1 7 | 2, 3 => exact hX1 9
    | 2, 4 => exact hc0.2 | 2, 5 => exact hc2.2 | 2, 6 => exact hc3.2
    | 3, 0 => exact hX1 3 | 3, 1 => exact hX1 6 | 3, 2 => exact hX1 8 | 3, 3 => exact hX1 9
    | 3, 4 => exact hc1.2 | 3, 5 => exact hc2.2 | 3, 6 => exact hc3.2

set_option maxHeartbeats 1600000 in
/-- **Lemma 16.2 + Theorem 16.3 (right mixed row)**:
No multiaffine generically agreeing rule `R` over a characteristic-zero field `K` has a regular
lower level datum `(x, p, q, y₀)` in a characteristic-zero extension `L/K` with lower gradient
`G = ![0, γ, -γ, u, 0, v]` where `γ ≠ 0, u ≠ 0, v ≠ 0`. -/
theorem false_of_mixed_lowerGrad_right
    {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (hGA : GenericAgree (evalP R))
    {x p q y₀ γ u v : L} (hγ : γ ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (ha₀ : eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) ≠ 0)
    (hsol : eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (const7Free R)) +
            y₀ * eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) = 0)
    (hgrad : ∀ k : Fin 6,
      eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (const7Free R))) +
        y₀ * eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (pivot7Free R))) =
      -(eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) *
        (![0, γ, -γ, u, 0, v] : Fin 6 → L) k)) : False := by
  haveI : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  set μ : Fin 7 → L := upperLevel7 p q y₀
  set Ashift : MvPolynomial (Fin 7) L := coefficientShift μ (pivot7Free R)
  set Bshift : MvPolynomial (Fin 7) L := coefficientShift μ (const7Free R)
  have hAshift_ne : Ashift ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (fun i => lowerLevel7 x p q i - μ i)) h0
    rw [map_zero] at hev
    have hsh : MvPolynomial.eval (fun i => lowerLevel7 x p q i - μ i) Ashift =
        eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) := by
      simp only [Ashift, coefficientShift, shiftHom]
      have hcomp : ∀ P : MvPolynomial (Fin 7) L,
          MvPolynomial.eval (fun i => lowerLevel7 x p q i - μ i) (aeval (fun i => X i + C (μ i)) P) =
          MvPolynomial.eval (lowerLevel7 x p q) P := fun P => by
        induction P using MvPolynomial.induction_on with
        | C c => rw [aeval_C, MvPolynomial.algebraMap_eq, eval_C, eval_C]
        | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
        | mul_X a i ha => rw [map_mul, map_mul, map_mul, ha, aeval_X, eval_add, eval_X, eval_C, sub_add_cancel, eval_X]
      exact hcomp _
    exact ha₀ (hsh.symm.trans hev)
  -- First-order jets of `upperInputSeries k` match `mixedU γ u v k`
  have hU_jet : ∀ k : Fin 4,
      (∀ i : Fin 7, PowerSeries.constantCoeff (upperInputSeries hR ha₀ y₀ k i) = 0) ∧
      (∀ i : Fin 7, PowerSeries.coeff 1 (upperInputSeries hR ha₀ y₀ k i) = mixedU γ u v k i) :=
    upperInputSeries_mixed_jet hR ha₀ hsol hgrad
  -- Extract lowest homogeneous component `Ashift_r ≠ 0` of `Ashift`
  obtain ⟨r, hAr_ne, hAr_low⟩ := exists_lowest_homog hAshift_ne
  -- Key proportionality claim (Lemma 16.2): for ANY `D : MvPolynomial (Fin 7) L` satisfying the
  -- same cross-identity with `Ashift` for `(0, 1)` and `(0, 3)`, if `D ≠ 0` then its lowest degree `s`
  -- has `D_s = C θ * Ashift_r` and hence `s = r`!
  have hlead_prop : ∀ D : MvPolynomial (Fin 7) L,
      (∀ l m : Fin 4,
        aeval (upperInputSeries hR ha₀ y₀ l) Ashift * aeval (upperInputSeries hR ha₀ y₀ m) D =
        aeval (upperInputSeries hR ha₀ y₀ m) Ashift * aeval (upperInputSeries hR ha₀ y₀ l) D) →
      ∀ s : ℕ, homogeneousComponent s D ≠ 0 → (∀ d < s, homogeneousComponent d D = 0) →
      s = r ∧ ∃ θ : L, homogeneousComponent s D = C θ * homogeneousComponent r Ashift := by
    intro D hD s hDs_ne hDs_low
    have hcr : ∀ l m : Fin 4,
        aeval (mixedU γ u v l) (homogeneousComponent r Ashift) *
          aeval (mixedU γ u v m) (homogeneousComponent s D) =
        aeval (mixedU γ u v m) (homogeneousComponent r Ashift) *
          aeval (mixedU γ u v l) (homogeneousComponent s D) := by
      intro l m
      have hA_l := coeff_aeval_ps_of_lowest_homog (hU_jet l).1 (hU_jet l).2 hAr_low
      have hA_m := coeff_aeval_ps_of_lowest_homog (hU_jet m).1 (hU_jet m).2 hAr_low
      have hD_l := coeff_aeval_ps_of_lowest_homog (hU_jet l).1 (hU_jet l).2 hDs_low
      have hD_m := coeff_aeval_ps_of_lowest_homog (hU_jet m).1 (hU_jet m).2 hDs_low
      have hc := congrArg (PowerSeries.coeff (r + s)) (hD l m)
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at hc
      have hsum_eq : ∀ (f g : PowerSeries (SrcPoly L)),
          (∀ k < r, PowerSeries.coeff k f = 0) → (∀ k < s, PowerSeries.coeff k g = 0) →
          ∑ p ∈ Finset.antidiagonal (r + s), PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g =
            PowerSeries.coeff r f * PowerSeries.coeff s g := by
        intro f g hf hg
        rw [Finset.sum_eq_single (r, s)]
        · intro p hp hne
          have hps : p.1 + p.2 = r + s := Finset.mem_antidiagonal.mp hp
          by_cases hlt : p.1 < r
          · rw [hf p.1 hlt, zero_mul]
          · have h2 : p.2 < s := by
              by_contra hge
              exact hne (Prod.ext (by omega) (by omega))
            rw [hg p.2 h2, mul_zero]
        · intro h; exact absurd (by simp [Finset.mem_antidiagonal]) h
      rw [hsum_eq _ _ hA_l.1 hD_m.1, hsum_eq _ _ hA_m.1 hD_l.1, hA_l.2, hD_m.2, hA_m.2, hD_l.2] at hc
      exact hc
    obtain ⟨θ, hθ⟩ := mixed_rational_invariant_const
      (P := homogeneousComponent s D) (Q := homogeneousComponent r Ashift) hγ hu hv hAr_ne
      (by linear_combination -(hcr 0 1)) (by linear_combination -(hcr 0 3))
    -- Homogeneity forces `s = r` (since `D_s ≠ 0` and `Ashift_r ≠ 0`)!
    have hsr : s = r := by
      have hne_supp : (homogeneousComponent s D).support.Nonempty :=
        MvPolynomial.support_nonempty.mpr hDs_ne
      obtain ⟨m, hm⟩ := hne_supp
      have h1 : m.sum (fun _ k => k) = s := by
        simpa [Finsupp.weight_apply, smul_eq_mul, mul_one] using homogeneousComponent_isHomogeneous s D (mem_support_iff.mp hm)
      have hmA : m ∈ (homogeneousComponent r Ashift).support := by
        rw [mem_support_iff]; intro h0
        have := congrArg (fun P => P.coeff m) hθ
        rw [coeff_C_mul, h0, mul_zero] at this
        exact (mem_support_iff.mp hm) this
      have h2 : m.sum (fun _ k => k) = r := by
        simpa [Finsupp.weight_apply, smul_eq_mul, mul_one] using homogeneousComponent_isHomogeneous r Ashift (mem_support_iff.mp hmA)
      omega
    exact ⟨hsr, θ, hθ⟩
  -- Deduce `∃ θ : L, Bshift = C θ * Ashift`!
  have hBshift_prop : ∃ θ : L, Bshift = C θ * Ashift := by
    by_cases hB0 : Bshift = 0
    · exact ⟨0, by rw [hB0, map_zero, zero_mul]⟩
    · obtain ⟨s, hBs_ne, hBs_low⟩ := exists_lowest_homog hB0
      have hcr_AB : ∀ l m : Fin 4,
          aeval (upperInputSeries hR ha₀ y₀ l) Ashift * aeval (upperInputSeries hR ha₀ y₀ m) Bshift =
          aeval (upperInputSeries hR ha₀ y₀ m) Ashift * aeval (upperInputSeries hR ha₀ y₀ l) Bshift :=
        cross_upperInputSeries hR hGA ha₀ y₀
      obtain ⟨hsr, θ, hθ⟩ := hlead_prop Bshift hcr_AB s hBs_ne hBs_low
      subst hsr
      refine ⟨θ, ?_⟩
      by_contra hne
      set D := Bshift - C θ * Ashift
      have hD_ne : D ≠ 0 := sub_ne_zero.mpr hne
      have hD_cr : ∀ l m : Fin 4,
          aeval (upperInputSeries hR ha₀ y₀ l) Ashift * aeval (upperInputSeries hR ha₀ y₀ m) D =
          aeval (upperInputSeries hR ha₀ y₀ m) Ashift * aeval (upperInputSeries hR ha₀ y₀ l) D := by
        intro l m
        simp only [D, map_sub, map_mul, aeval_C]
        linear_combination hcr_AB l m
      obtain ⟨q_deg, hDq_ne, hDq_low⟩ := exists_lowest_homog hD_ne
      obtain ⟨hqr, _, _⟩ := hlead_prop D hD_cr q_deg hDq_ne hDq_low
      rw [hqr] at hDq_ne
      apply hDq_ne
      simp only [D, map_sub, homogeneousComponent_C_mul, hθ, sub_self]
  -- Unshift `Bshift = C θ * Ashift` to `B = C θ * A` over `L`, contradicting `γ ≠ 0`!
  obtain ⟨θ, hθ⟩ := hBshift_prop
  have hBA : MvPolynomial.map (algebraMap K L) (const7Free R) =
      C θ * MvPolynomial.map (algebraMap K L) (pivot7Free R) := by
    have h1 := congrArg (aeval (fun i : Fin 7 => X i - C (μ i))) hθ
    have hunsh : ∀ P : MvPolynomial (Fin 7) K,
        aeval (fun i : Fin 7 => X i - C (μ i)) (coefficientShift μ P) =
          MvPolynomial.map (algebraMap K L) P := fun P => by
      have h : ∀ Q : MvPolynomial (Fin 7) L,
          aeval (fun i : Fin 7 => X i - C (μ i)) (aeval (fun i : Fin 7 => X i + C (μ i)) Q) = Q := fun Q => by
        induction Q using MvPolynomial.induction_on with
        | C c => rw [aeval_C, MvPolynomial.algebraMap_eq, aeval_C, MvPolynomial.algebraMap_eq]
        | add a b ha hb => rw [map_add, map_add, ha, hb]
        | mul_X a i ha => rw [map_mul, map_mul, ha, aeval_X, map_add, aeval_X, aeval_C,
            MvPolynomial.algebraMap_eq, sub_add_cancel]
      exact h (MvPolynomial.map (algebraMap K L) P)
    simpa only [Bshift, Ashift, map_mul, aeval_C, MvPolynomial.algebraMap_eq, hunsh] using h1
  have hθ_eq : θ + y₀ = 0 := by
    have hev := congrArg (MvPolynomial.eval (lowerLevel7 x p q)) hBA
    simp only [map_mul, eval_C] at hev
    rw [hev] at hsol
    have hmul : (θ + y₀) * eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) = 0 := by
      linear_combination hsol
    exact (mul_eq_zero.mp hmul).resolve_right ha₀
  have hpd2 := congrArg (pderiv (2 : Fin 7)) hBA
  rw [Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hpd2
  have hev2 := congrArg (MvPolynomial.eval (lowerLevel7 x p q)) hpd2
  rw [map_mul, eval_C, MvPolynomial.pderiv_map, MvPolynomial.pderiv_map] at hev2
  have hg1 := hgrad 1
  change eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv 2 (const7Free R))) +
      y₀ * eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv 2 (pivot7Free R))) =
    -(eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) * γ) at hg1
  rw [hev2] at hg1
  have hzero : eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) * γ = 0 := by
    linear_combination hg1 - eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv 2 (pivot7Free R))) * hθ_eq
  exact hγ ((mul_eq_zero.mp hzero).resolve_left ha₀)

/-- **Theorem 16.3 (left/mirrored mixed row)**:
No multiaffine generically agreeing rule `R` over a characteristic-zero field `K` has a regular
lower level datum `(x, p, q, y₀)` with lower gradient `G = ![a, -a, 0, u, 0, v]` where
`a ≠ 0, u ≠ 0, v ≠ 0`. Proved by direction-order reversal `Symmetry.gen 2` (`1 ↔ 3, 4 ↔ 6`). -/
theorem false_of_mixed_lowerGrad_left
    {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (hIrr : Irreducible R)
    (hvars : R.vars = Finset.univ) (hGA : GenericAgree (evalP R))
    {x p q y₀ a u v : L} (ha_g : a ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (ha₀ : eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) ≠ 0)
    (hsol : eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (const7Free R)) +
            y₀ * eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) = 0)
    (hgrad : ∀ k : Fin 6,
      eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (const7Free R))) +
        y₀ * eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (pivot7Free R))) =
      -(eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) *
        (![a, -a, 0, u, 0, v] : Fin 6 → L) k)) : False := by
  let R' := rename (Symmetry.gen 2) R
  have hR' : PolyMA R' := fun i => by
    have h := degreeOf_rename_of_injective (Symmetry.gen 2).injective (p := R) ((Symmetry.gen 2).symm i)
    simpa [R'] using h.trans_le (hR ((Symmetry.gen 2).symm i))
  have hGA' : GenericAgree (evalP R') :=
    (ReversalTransport.genericAgree_rename_iff R).mpr hGA
  -- `Symmetry.gen 2` on `Fin 8` fixes `0, 2, 5, 7` and swaps `1 ↔ 3, 4 ↔ 6`.
  -- Hence on `Fin 7` (`castSucc`), let `σ7 : Fin 7 ≃ Fin 7` be `![0, 3, 2, 1, 6, 5, 4]`.
  let σ7 : Fin 7 → Fin 7 := ![0, 3, 2, 1, 6, 5, 4]
  have hσ7_comm : ∀ i : Fin 7, Symmetry.gen 2 i.castSucc = (σ7 i).castSucc := by
    intro i; fin_cases i <;> rfl
  have hpiv' : pivot7Free R' = rename σ7 (pivot7Free R) := by
    apply rename_injective Fin.castSucc (Fin.castSucc_injective _)
    have hpd7_eq : ∀ P : MvPolynomial (Fin 8) K, PolyMA P → pderiv (7 : Fin 8) P = rename Fin.castSucc (pivot7Free P) := by
      intro P hP
      have h1 := congrArg (pderiv (7 : Fin 8)) (eq_X7_mul_pivot7Free_add_const7Free hP)
      have hpd_ren : ∀ F : MvPolynomial (Fin 7) K, pderiv (7 : Fin 8) (rename Fin.castSucc F) = 0 := fun F =>
        pderiv_eq_zero_of_notMem_vars fun hm => by
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename Fin.castSucc F hm)
          exact Fin.castSucc_ne_last i hi
      simpa [Derivation.leibniz, smul_eq_mul, pderiv_X, hpd_ren] using h1
    rw [← hpd7_eq R' hR']
    have hpd7 : pderiv (7 : Fin 8) R' = rename (Symmetry.gen 2) (pderiv (7 : Fin 8) R) := by
      dsimp only [R']
      rw [pderiv_rename_fin, Finset.sum_eq_single (7 : Fin 8)]
      · simp [Symmetry.gen, Symmetry.genFun]
      · intro j _ hj; fin_cases j <;> simp [Symmetry.gen, Symmetry.genFun] at hj ⊢
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hpd7, hpd7_eq R hR, rename_rename, rename_rename]
    congr 2; funext i; exact hσ7_comm i
  have hconst' : const7Free R' = rename σ7 (const7Free R) := by
    apply rename_injective Fin.castSucc (Fin.castSucc_injective _)
    have h1 := eq_X7_mul_pivot7Free_add_const7Free hR'
    have h2 := congrArg (rename (Symmetry.gen 2)) (eq_X7_mul_pivot7Free_add_const7Free hR)
    simp only [map_add, map_mul, rename_X, show Symmetry.gen 2 7 = 7 from rfl, rename_rename] at h2
    have hcomm : (Symmetry.gen 2 : Fin 8 → Fin 8) ∘ Fin.castSucc = Fin.castSucc ∘ σ7 :=
      funext hσ7_comm
    rw [hcomm, ← rename_rename, ← rename_rename, ← hpiv'] at h2
    change R' = _ at h2
    linear_combination h2 - h1
  have hlow_σ : lowerLevel7 x p q ∘ σ7 = lowerLevel7 x p q := by
    funext i; fin_cases i <;> rfl
  have hev_ren : ∀ F : MvPolynomial (Fin 7) K,
      eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (rename σ7 F)) =
      eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) F) := fun F => by
    rw [map_rename, eval_rename, hlow_σ]
  have ha₀' : eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R')) ≠ 0 := by
    rw [hpiv', hev_ren]; exact ha₀
  have hsol' : eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (const7Free R')) +
      y₀ * eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R')) = 0 := by
    rw [hpiv', hconst', hev_ren, hev_ren]; exact hsol
  have hpd_σ : ∀ (j : Fin 7) (F : MvPolynomial (Fin 7) K),
      pderiv j (rename σ7 F) = rename σ7 (pderiv (σ7 j) F) := fun j F => by
    rw [pderiv_rename_fin, Finset.sum_eq_single (σ7 j)]
    · fin_cases j <;> simp [σ7]
    · intro i _ hi; fin_cases j <;> fin_cases i <;> simp [σ7] at hi ⊢
    · intro h; exact absurd (Finset.mem_univ _) h
  have hgrad' : ∀ k : Fin 6,
      eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (const7Free R'))) +
        y₀ * eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (pivot7Free R'))) =
      -(eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R')) *
        (![0, -a, -(-a), v, 0, u] : Fin 6 → L) k) := by
    intro k
    rw [hpiv', hconst', hpd_σ, hpd_σ, hev_ren, hev_ren, hev_ren]
    fin_cases k
    · simpa [σ7] using hgrad 2
    · simpa [σ7] using hgrad 1
    · simpa [σ7] using hgrad 0
    · simpa [σ7] using hgrad 5
    · simpa [σ7] using hgrad 4
    · simpa [σ7] using hgrad 3
  exact false_of_mixed_lowerGrad_right hR' hGA' (neg_ne_zero.mpr ha_g) hv hu ha₀' hsol' hgrad'

end MixedActualRule

end

end IntegrableSystems.CubeType.O2ResidualD2Moving
