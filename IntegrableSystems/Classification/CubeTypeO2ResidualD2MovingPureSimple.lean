module

public import IntegrableSystems.Classification.CubeTypeO2ResidualD2MovingSetup
public import IntegrableSystems.Classification.CubeTypeO2ResidualWeightedCube

/-!
# Pure-Level-2 Simple-Factor Exclusion (`docs/conjectures/o2-rds-astra.md` §13)

This module proves **Lemma 13.1**, **Lemma 13.2** (both the nondivisible case §13.2 and the
divisible case §13.4, including zero middle pullbacks when `w = 0`), and **Theorem 13.3**
unconditionally over any characteristic-zero field `L`:

* `pure_linear_invariant` (Lemma 13.1(i)): if `α : Fin 6 → L` has equal pullbacks under
  `V₁, V₂, V₃, V₄` for `u + w + v = 1`, `u v ≠ 0`, then `∃ t, α = t • pureL u w v`.
* `pure_linear_prop_of_all_prop` (Lemma 13.1(ii)): if `α ≠ 0` and every `pullLin u w v j α` is
  a scalar multiple of `pullLin u w v 0 α` (possibly zero when `w = 0`), then all four pullbacks
  are equal and nonzero, and `∃ t ≠ 0, α = t • pureL u w v`.
* `pure_quad_obstruction` (Lemma 13.2): no nonzero linear form `A` and squarefree quadratic form
  `Q` satisfy the four conditions of (13.3), in either the nondivisible (§13.2) or divisible (§13.4)
  case.
* `pure_C1_eq_zero_of_order2_GA`: if `C₁(V_i) A₁(V_j) = C₁(V_j) A₁(V_i)`, `A₁ ≠ 0`, `C₁(v) = 0`,
  and `A₁(v) ≠ 0` for some vector `v`, then `C₁ = 0` (used in both §13.3 and Proposition 14.2).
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
open IntegrableSystems.CubeType.O2ResidualWeightedCube
open IntegrableSystems.CubeType.O2ResidualWeightedDivisor
open IntegrableSystems.CubeType.O2ResidualD1Reduction
open IntegrableSystems.CubeType.O2ResidualD1DirectBridge

noncomputable section

/-! ## Section 1: The four linear upper maps `V₁..V₄` and Lemma 13.1 -/

section Lemma131

variable {L : Type*} [Field L]

/-- The unique linear invariant `L = (-u w, -u v, -v w; u, w, v)` of Lemma 13.1. -/
def pureL (u w v : L) : Fin 6 → L :=
  ![-(u * w), -(u * v), -(v * w), u, w, v]

/-- The four linear upper maps `V₁, V₂, V₃, V₄ : Fin 6 → MvPolynomial (Fin 6) L` of §13.1
in the pair-deviation variables `z = (a, b, c, d, e, h) = (X 0, X 1, X 2, X 3, X 4, X 5)`. -/
def pureV (u w v : L) : Fin 4 → Fin 6 → MvPolynomial (Fin 6) L :=
  let p : MvPolynomial (Fin 6) L := C u * X 0 + C w * X 1 + C v * X 3
  let q : MvPolynomial (Fin 6) L := C u * X 0 + C w * X 2 + C v * X 4
  let r : MvPolynomial (Fin 6) L := C u * X 1 + C w * X 2 + C v * X 5
  let s : MvPolynomial (Fin 6) L := C u * X 3 + C w * X 4 + C v * X 5
  ![![X 0, X 1, X 2, p, q, r],
    ![X 0, X 3, X 4, p, q, s],
    ![X 1, X 3, X 5, p, r, s],
    ![X 2, X 4, X 5, q, r, s]]

private lemma pureV_val_0 (u w v : L) :
    pureV u w v 0 = ![X 0, X 1, X 2, C u * X 0 + C w * X 1 + C v * X 3,
      C u * X 0 + C w * X 2 + C v * X 4, C u * X 1 + C w * X 2 + C v * X 5] := rfl

private lemma pureV_val_1 (u w v : L) :
    pureV u w v 1 = ![X 0, X 3, X 4, C u * X 0 + C w * X 1 + C v * X 3,
      C u * X 0 + C w * X 2 + C v * X 4, C u * X 3 + C w * X 4 + C v * X 5] := rfl

private lemma pureV_val_2 (u w v : L) :
    pureV u w v 2 = ![X 1, X 3, X 5, C u * X 0 + C w * X 1 + C v * X 3,
      C u * X 1 + C w * X 2 + C v * X 5, C u * X 3 + C w * X 4 + C v * X 5] := rfl

private lemma pureV_val_3 (u w v : L) :
    pureV u w v 3 = ![X 2, X 4, X 5, C u * X 0 + C w * X 2 + C v * X 4,
      C u * X 1 + C w * X 2 + C v * X 5, C u * X 3 + C w * X 4 + C v * X 5] := rfl

private def pureVEval (u w v : L) : Fin 4 → (Fin 6 → L) → (Fin 6 → L) :=
  ![fun z => ![z 0, z 1, z 2, u * z 0 + w * z 1 + v * z 3, u * z 0 + w * z 2 + v * z 4, u * z 1 + w * z 2 + v * z 5],
    fun z => ![z 0, z 3, z 4, u * z 0 + w * z 1 + v * z 3, u * z 0 + w * z 2 + v * z 4, u * z 3 + w * z 4 + v * z 5],
    fun z => ![z 1, z 3, z 5, u * z 0 + w * z 1 + v * z 3, u * z 1 + w * z 2 + v * z 5, u * z 3 + w * z 4 + v * z 5],
    fun z => ![z 2, z 4, z 5, u * z 0 + w * z 2 + v * z 4, u * z 1 + w * z 2 + v * z 5, u * z 3 + w * z 4 + v * z 5]]

private lemma eval_pureV_eq_pureVEval (u w v : L) (i : Fin 4) (z : Fin 6 → L) :
    (fun k => MvPolynomial.eval z (pureV u w v i k)) = pureVEval u w v i z := by
  funext k
  match i with
  | 0 => rw [pureV_val_0]; match k with | 0 | 1 | 2 | 3 | 4 | 5 => simp [pureVEval]
  | 1 => rw [pureV_val_1]; match k with | 0 | 1 | 2 | 3 | 4 | 5 => simp [pureVEval]
  | 2 => rw [pureV_val_2]; match k with | 0 | 1 | 2 | 3 | 4 | 5 => simp [pureVEval]
  | 3 => rw [pureV_val_3]; match k with | 0 | 1 | 2 | 3 | 4 | 5 => simp [pureVEval]

/-- The linear form `∑ i : Fin 6, C (α i) * X i`. -/
def linForm6 (α : Fin 6 → L) : MvPolynomial (Fin 6) L :=
  ∑ i : Fin 6, C (α i) * X i

/-- The explicit coefficient vector of `aeval (pureV u w v j) (linForm6 α)`. -/
def pullLin6 (u w v : L) : Fin 4 → (Fin 6 → L) → (Fin 6 → L) :=
  ![fun α => ![α 0 + u * (α 3 + α 4), α 1 + w * α 3 + u * α 5, α 2 + w * (α 4 + α 5),
               v * α 3, v * α 4, v * α 5],
    fun α => ![α 0 + u * (α 3 + α 4), w * α 3, w * α 4,
               α 1 + v * α 3 + u * α 5, α 2 + v * α 4 + w * α 5, v * α 5],
    fun α => ![u * α 3, α 0 + w * α 3 + u * α 4, w * α 4,
               α 1 + v * α 3 + u * α 5, w * α 5, α 2 + v * (α 4 + α 5)],
    fun α => ![u * α 3, u * α 4, α 0 + w * (α 3 + α 4),
               u * α 5, α 1 + v * α 3 + w * α 5, α 2 + v * (α 4 + α 5)]]

theorem aeval_pureV_linForm6 (u w v : L) (j : Fin 4) (α : Fin 6 → L) :
    aeval (pureV u w v j) (linForm6 α) = linForm6 (pullLin6 u w v j α) := by
  simp only [linForm6, Fin.sum_univ_six, map_add, map_mul, aeval_C, aeval_X,
    MvPolynomial.algebraMap_eq]
  fin_cases j <;> simp [pureV, pullLin6, map_add, map_mul] <;> ring

theorem linForm6_injective : Function.Injective (linForm6 (L := L)) := by
  intro α β h
  funext i
  have hc := congrArg (fun P : MvPolynomial (Fin 6) L => P.coeff (Finsupp.single i 1)) h
  have hval : ∀ γ : Fin 6 → L, (linForm6 γ).coeff (Finsupp.single i 1) = γ i := fun γ => by
    simp only [linForm6, coeff_sum, coeff_C_mul, coeff_X]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : Finsupp.single j 1 ≠ Finsupp.single i 1 := fun heq =>
        hji ((Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)).mp heq)
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rwa [hval, hval] at hc

theorem linForm6_eq_zero_iff {α : Fin 6 → L} : linForm6 α = 0 ↔ α = 0 := by
  constructor
  · intro h; exact linForm6_injective (by rw [h]; simp [linForm6])
  · intro h; subst h; simp [linForm6]

/-- `pureV u w v 0` (`V₁`) has an explicit linear right inverse when `v ≠ 0`, hence `aeval (pureV u w v 0)`
is an algebra automorphism (injective and surjective). -/
theorem pureV0_rightInv {u w v : L} (hv : v ≠ 0) :
    ∃ σ : Fin 6 → MvPolynomial (Fin 6) L, ∀ i : Fin 6, aeval σ (pureV u w v 0 i) = X i := by
  let σ : Fin 6 → MvPolynomial (Fin 6) L :=
    ![X 0, X 1, X 2,
      C v⁻¹ * (X 3 - C u * X 0 - C w * X 1),
      C v⁻¹ * (X 4 - C u * X 0 - C w * X 2),
      C v⁻¹ * (X 5 - C u * X 1 - C w * X 2)]
  refine ⟨σ, fun i => ?_⟩
  have hvi : (C v * C v⁻¹ : MvPolynomial (Fin 6) L) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hv, map_one]
  fin_cases i
  · simp [pureV, σ]
  · simp [pureV, σ]
  · simp [pureV, σ]
  · change aeval σ (C u * X 0 + C w * X 1 + C v * X 3) = X 3
    simp only [map_add, map_mul, aeval_C, aeval_X, σ, MvPolynomial.algebraMap_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (X 3 - C u * X 0 - C w * X 1) * hvi
  · change aeval σ (C u * X 0 + C w * X 2 + C v * X 4) = X 4
    simp only [map_add, map_mul, aeval_C, aeval_X, σ, MvPolynomial.algebraMap_eq,
      Matrix.cons_val_zero, Matrix.cons_val]
    linear_combination (X 4 - C u * X 0 - C w * X 2) * hvi
  · change aeval σ (C u * X 1 + C w * X 2 + C v * X 5) = X 5
    simp only [map_add, map_mul, aeval_C, aeval_X, σ, MvPolynomial.algebraMap_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (X 5 - C u * X 1 - C w * X 2) * hvi

theorem aeval_aeval_eq {R : Type*} [CommSemiring R] {α β γ : Type*}
    (g : β → MvPolynomial γ R) (f : α → MvPolynomial β R) (P : MvPolynomial α R) :
    aeval g (aeval f P) = aeval (fun i => aeval g (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C, MvPolynomial.algebraMap_eq, aeval_C, MvPolynomial.algebraMap_eq, aeval_C, MvPolynomial.algebraMap_eq]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | mul_X a i ha => rw [map_mul, map_mul, map_mul, ha, aeval_X, aeval_X]

theorem aeval_pureV0_injective {u w v : L} (hv : v ≠ 0) :
    Function.Injective (aeval (pureV u w v 0) : MvPolynomial (Fin 6) L →ₐ[L] MvPolynomial (Fin 6) L) := by
  obtain ⟨σ, hσ⟩ := pureV0_rightInv (u := u) (w := w) hv
  intro P Q hPQ
  have h1 := congrArg (aeval σ) hPQ
  rw [aeval_aeval_eq, aeval_aeval_eq] at h1
  have hfun : (fun i : Fin 6 => aeval σ (pureV u w v 0 i)) = X := funext hσ
  rw [hfun, aeval_X_left_apply, aeval_X_left_apply] at h1
  exact h1

/-- `pullLin6 u w v 0` is injective when `v ≠ 0`. -/
theorem pullLin6_zero_ne_zero {u w v : L} (hv : v ≠ 0) {α : Fin 6 → L} (hα : α ≠ 0) :
    pullLin6 u w v 0 α ≠ 0 := by
  intro hz
  apply hα
  apply linForm6_injective
  apply aeval_pureV0_injective (u := u) (w := w) hv
  rw [aeval_pureV_linForm6, hz]
  simp [linForm6]

/-- `pullLin6 u w v 3` (`V₄`) is injective when `u ≠ 0`. -/
theorem pullLin6_three_ne_zero {u w v : L} (hu : u ≠ 0) {α : Fin 6 → L} (hα : α ≠ 0) :
    pullLin6 u w v 3 α ≠ 0 := by
  intro hz
  have h0 : u * α 3 = 0 := congrFun hz 0
  have h1 : u * α 4 = 0 := congrFun hz 1
  have h2 : α 0 + w * (α 3 + α 4) = 0 := congrFun hz 2
  have h3 : u * α 5 = 0 := congrFun hz 3
  have h4 : α 1 + v * α 3 + w * α 5 = 0 := congrFun hz 4
  have h5 : α 2 + v * (α 4 + α 5) = 0 := congrFun hz 5
  have hd3 : α 3 = 0 := (mul_eq_zero.mp h0).resolve_left hu
  have hd4 : α 4 = 0 := (mul_eq_zero.mp h1).resolve_left hu
  have hd5 : α 5 = 0 := (mul_eq_zero.mp h3).resolve_left hu
  have hd0 : α 0 = 0 := by rw [hd3, hd4] at h2; linear_combination h2
  have hd1 : α 1 = 0 := by rw [hd3, hd5] at h4; linear_combination h4
  have hd2 : α 2 = 0 := by rw [hd4, hd5] at h5; linear_combination h5
  exact hα (funext fun i => by fin_cases i <;> assumption)

/-- `pureL u w v` has equal pullbacks under all four `V₁..V₄`. -/
theorem pullLin6_pureL (u w v : L) (j : Fin 4) :
    pullLin6 u w v j (pureL u w v) = ![u ^ 2, u * w, w ^ 2, u * v, v * w, v ^ 2] := by
  fin_cases j <;> funext i <;> fin_cases i <;>
    simp [pullLin6, pureL] <;> ring

theorem pullLin6_smul (u w v : L) (k : Fin 4) (t : L) (α : Fin 6 → L) :
    pullLin6 u w v k (t • α) = t • pullLin6 u w v k α := by
  fin_cases k <;> funext i <;> fin_cases i <;> simp [pullLin6] <;> ring

/-- **Lemma 13.1(i)**: if `α : Fin 6 → L` satisfies `pullLin6 u w v 0 α = pullLin6 u w v 1 α =
pullLin6 u w v 2 α = pullLin6 u w v 3 α` with `u v ≠ 0`, then `∃ t, α = t • pureL u w v`. -/
theorem pure_linear_invariant {u w v : L} (hu : u ≠ 0) (hv : v ≠ 0) {α : Fin 6 → L}
    (h01 : pullLin6 u w v 0 α = pullLin6 u w v 1 α)
    (h02 : pullLin6 u w v 0 α = pullLin6 u w v 2 α)
    (h03 : pullLin6 u w v 0 α = pullLin6 u w v 3 α) :
    ∃ t : L, α = t • pureL u w v := by
  -- From `V₁ = V₂` at coords `1, 2`: `α 1 + u α 5 = 0`, `α 2 + w α 5 = 0`
  have e01_1 : α 1 + w * α 3 + u * α 5 = w * α 3 := congrFun h01 1
  have e01_2 : α 2 + w * (α 4 + α 5) = w * α 4 := congrFun h01 2
  have ha1 : α 1 = -(u * α 5) := by linear_combination e01_1
  have ha2 : α 2 = -(w * α 5) := by linear_combination e01_2
  -- From `V₃ = V₄` (`h02.symm.trans h03`) at coords `1, 3`: `α 0 + w α 3 = 0`, `α 1 + v α 3 = 0`
  have h23 : pullLin6 u w v 2 α = pullLin6 u w v 3 α := h02.symm.trans h03
  have e23_1 : α 0 + w * α 3 + u * α 4 = u * α 4 := congrFun h23 1
  have e23_3 : α 1 + v * α 3 + u * α 5 = u * α 5 := congrFun h23 3
  have ha0 : α 0 = -(w * α 3) := by linear_combination e23_1
  have ha1' : α 1 = -(v * α 3) := by linear_combination e23_3
  -- From `V₁ = V₃` (`h02`) at coord `0`: `α 0 + u (α 3 + α 4) = u α 3` ⇒ `u α 4 = w α 3`
  have e02_0 : α 0 + u * (α 3 + α 4) = u * α 3 := congrFun h02 0
  let t : L := α 3 / u
  have hd3 : α 3 = t * u := by dsimp only [t]; rw [div_mul_cancel₀ _ hu]
  have hd5 : α 5 = t * v := by
    have hmul : u * (α 5 - t * v) = 0 := by linear_combination ha1 - ha1' + v * hd3
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hu)
  have hd4 : α 4 = t * w := by
    have hmul : u * (α 4 - t * w) = 0 := by linear_combination e02_0 - ha0 + w * hd3
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hu)
  refine ⟨t, funext fun i => ?_⟩
  fin_cases i
  · change α 0 = t * -(u * w); rw [ha0, hd3]; ring
  · change α 1 = t * -(u * v); rw [ha1, hd5]; ring
  · change α 2 = t * -(v * w); rw [ha2, hd5]; ring
  · change α 3 = t * u; exact hd3
  · change α 4 = t * w; exact hd4
  · change α 5 = t * v; exact hd5

/-- **Lemma 13.1(ii)**: if `u + w + v = 1`, `u ≠ 0`, `v ≠ 0`, `α ≠ 0`, and every pullback
`pullLin6 u w v j α` is a scalar multiple of `pullLin6 u w v 0 α` (possibly `0` when `w = 0`),
then `∃ t ≠ 0, α = t • pureL u w v` (and hence all four pullbacks are equal and nonzero). -/
theorem pure_linear_prop_of_all_prop {u w v : L} (hsum : u + w + v = 1) (hu : u ≠ 0) (hv : v ≠ 0)
    {α : Fin 6 → L} (hα : α ≠ 0)
    (hprop : ∀ j : Fin 4, ∃ k : L, pullLin6 u w v j α = k • pullLin6 u w v 0 α) :
    ∃ t : L, t ≠ 0 ∧ α = t • pureL u w v := by
  obtain ⟨k1, hk1⟩ := hprop 1
  obtain ⟨k2, hk2⟩ := hprop 2
  obtain ⟨k3, hk3⟩ := hprop 3
  have hk3_ne : k3 ≠ 0 := fun h0 =>
    pullLin6_three_ne_zero hu hα (by rw [hk3, h0, zero_smul])
  -- Helper: from `V₂ = k1 • V₁` with `k1 ≠ 1`
  have h12_nonunit : k1 ≠ 1 →
      α 5 = 0 ∧ α 0 = -(u * (α 3 + α 4)) ∧ k1 * v = -w ∧
      α 1 = -((w + v) * α 3) ∧ α 2 = -((w + v) * α 4) := by
    intro hne1
    have c0 : α 0 + u * (α 3 + α 4) = k1 * (α 0 + u * (α 3 + α 4)) := congrFun hk1 0
    have c1 : w * α 3 = k1 * (α 1 + w * α 3 + u * α 5) := congrFun hk1 1
    have c2 : w * α 4 = k1 * (α 2 + w * (α 4 + α 5)) := congrFun hk1 2
    have c3 : α 1 + v * α 3 + u * α 5 = k1 * (v * α 3) := congrFun hk1 3
    have c4 : α 2 + v * α 4 + w * α 5 = k1 * (v * α 4) := congrFun hk1 4
    have c5 : v * α 5 = k1 * (v * α 5) := congrFun hk1 5
    have h1mk : 1 - k1 ≠ 0 := sub_ne_zero.mpr hne1.symm
    have hd5 : α 5 = 0 := by
      have : (1 - k1) * v * α 5 = 0 := by linear_combination c5
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h1mk hv)
    have ha0 : α 0 = -(u * (α 3 + α 4)) := by
      have : (1 - k1) * (α 0 + u * (α 3 + α 4)) = 0 := by linear_combination c0
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_left h1mk)
    simp only [hd5, mul_zero, add_zero] at c1 c2 c3 c4
    have h34_ne : α 3 ≠ 0 ∨ α 4 ≠ 0 := by
      by_contra hboth; push Not at hboth; rcases hboth with ⟨hd3, hd4⟩
      have hα0 : α 0 = 0 := by rw [ha0, hd3, hd4]; ring
      have hα1 : α 1 = 0 := by rw [hd3] at c3; linear_combination c3
      have hα2 : α 2 = 0 := by rw [hd4] at c4; linear_combination c4
      exact hα (funext fun i => by fin_cases i <;> assumption)
    have hkv : k1 * v = -w := by
      -- Eliminate `α 1` from `c1, c3` and `α 2` from `c2, c4`:
      have e3 : (1 - k1) * (k1 * v + w) * α 3 = 0 := by linear_combination c1 + k1 * c3
      have e4 : (1 - k1) * (k1 * v + w) * α 4 = 0 := by linear_combination c2 + k1 * c4
      rcases h34_ne with h3 | h4
      · exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp ((mul_eq_zero.mp e3).resolve_right h3)).resolve_left h1mk)
      · exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp ((mul_eq_zero.mp e4).resolve_right h4)).resolve_left h1mk)
    have ha1 : α 1 = -((w + v) * α 3) := by linear_combination c3 + α 3 * hkv
    have ha2 : α 2 = -((w + v) * α 4) := by linear_combination c4 + α 4 * hkv
    exact ⟨hd5, ha0, hkv, ha1, ha2⟩
  -- Helper: from `V₃ = m • V₄` (`m = k2 / k3`) with `m ≠ 1`
  let m : L := k2 / k3
  have hm_eq : pullLin6 u w v 2 α = m • pullLin6 u w v 3 α := by
    rw [hk2, hk3, smul_smul]; congr 1; dsimp only [m]; rw [div_mul_cancel₀ _ hk3_ne]
  have h34_nonunit : m ≠ 1 →
      α 3 = 0 ∧ α 2 = -(v * (α 4 + α 5)) ∧ m * u = -w ∧
      α 0 = -((u + w) * α 4) ∧ α 1 = -((u + w) * α 5) := by
    intro hne1
    have c0 : u * α 3 = m * (u * α 3) := congrFun hm_eq 0
    have c1 : α 0 + w * α 3 + u * α 4 = m * (u * α 4) := congrFun hm_eq 1
    have c2 : w * α 4 = m * (α 0 + w * (α 3 + α 4)) := congrFun hm_eq 2
    have c3 : α 1 + v * α 3 + u * α 5 = m * (u * α 5) := congrFun hm_eq 3
    have c4 : w * α 5 = m * (α 1 + v * α 3 + w * α 5) := congrFun hm_eq 4
    have c5 : α 2 + v * (α 4 + α 5) = m * (α 2 + v * (α 4 + α 5)) := congrFun hm_eq 5
    have h1mm : 1 - m ≠ 0 := sub_ne_zero.mpr hne1.symm
    have hd3 : α 3 = 0 := by
      have : (1 - m) * u * α 3 = 0 := by linear_combination c0
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h1mm hu)
    have ha2 : α 2 = -(v * (α 4 + α 5)) := by
      have : (1 - m) * (α 2 + v * (α 4 + α 5)) = 0 := by linear_combination c5
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_left h1mm)
    simp only [hd3, mul_zero, add_zero, zero_add] at c1 c2 c3 c4
    have h45_ne : α 4 ≠ 0 ∨ α 5 ≠ 0 := by
      by_contra hboth; push Not at hboth; rcases hboth with ⟨hd4, hd5⟩
      have hα2 : α 2 = 0 := by rw [ha2, hd4, hd5]; ring
      have hα0 : α 0 = 0 := by rw [hd4] at c1; linear_combination c1
      have hα1 : α 1 = 0 := by rw [hd5] at c3; linear_combination c3
      exact hα (funext fun i => by fin_cases i <;> assumption)
    have hmu : m * u = -w := by
      have e4 : (1 - m) * (m * u + w) * α 4 = 0 := by linear_combination c2 + m * c1
      have e5 : (1 - m) * (m * u + w) * α 5 = 0 := by linear_combination c4 + m * c3
      rcases h45_ne with h4 | h5
      · exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp ((mul_eq_zero.mp e4).resolve_right h4)).resolve_left h1mm)
      · exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp ((mul_eq_zero.mp e5).resolve_right h5)).resolve_left h1mm)
    have ha0 : α 0 = -((u + w) * α 4) := by linear_combination c1 + α 4 * hmu
    have ha1 : α 1 = -((u + w) * α 5) := by linear_combination c3 + α 5 * hmu
    exact ⟨hd3, ha2, hmu, ha0, ha1⟩
  -- Case split on `k1 = 1` and `m = 1`:
  by_cases hk1_1 : k1 = 1
  · by_cases hm_1 : m = 1
    · -- Both factors are `1` (`V₁ = V₂` and `V₃ = V₄`)
      have h01 : pullLin6 u w v 0 α = pullLin6 u w v 1 α := by rw [hk1, hk1_1, one_smul]
      have h23 : pullLin6 u w v 2 α = pullLin6 u w v 3 α := by rw [hm_eq, hm_1, one_smul]
      have ha1 : α 1 = -(u * α 5) := by
        have : α 1 + w * α 3 + u * α 5 = w * α 3 := congrFun h01 1; linear_combination this
      have ha2 : α 2 = -(w * α 5) := by
        have : α 2 + w * (α 4 + α 5) = w * α 4 := congrFun h01 2; linear_combination this
      have ha0 : α 0 = -(w * α 3) := by
        have : α 0 + w * α 3 + u * α 4 = u * α 4 := congrFun h23 1; linear_combination this
      have ha1' : α 1 = -(v * α 3) := by
        have : α 1 + v * α 3 + u * α 5 = u * α 5 := congrFun h23 3; linear_combination this
      -- If `α 3 = 0`: then `α 0 = α 1 = α 2 = α 5 = 0`, so `α = α 4 • e₄` (`Y₅`),
      -- whose `V₁, V₄` pullbacks at coords `0, 1` are `(u α 4, 0)` and `(0, u α 4)` — not proportional!
      by_cases hd3 : α 3 = 0
      · exfalso
        have hd5 : α 5 = 0 := by
          have : u * α 5 = 0 := by rw [hd3] at ha1'; linear_combination ha1 - ha1'
          exact (mul_eq_zero.mp this).resolve_left hu
        have hα0 : α 0 = 0 := by rw [ha0, hd3, mul_zero, neg_zero]
        have hα1 : α 1 = 0 := by rw [ha1, hd5, mul_zero, neg_zero]
        have hα2 : α 2 = 0 := by rw [ha2, hd5, mul_zero, neg_zero]
        have hd4 : α 4 ≠ 0 := fun h4 => hα (funext fun i => by fin_cases i <;> assumption)
        have c0 : u * α 3 = k3 * (α 0 + u * (α 3 + α 4)) := congrFun hk3 0
        rw [hd3, hα0, mul_zero, zero_add, zero_add] at c0
        exact mul_ne_zero hk3_ne (mul_ne_zero hu hd4) (by linear_combination -c0)
      · -- `α 3 ≠ 0`: compare coord `3` of `V₃ = k3 • V₁` (`k2 = k3` since `m = 1`):
        -- `pullLin6 2 α 3 = α 1 + v α 3 + u α 5 = u α 5 = v α 3`,
        -- `pullLin6 0 α 3 = v α 3` ⇒ `k3 = 1`!
        have hk2_eq : k2 = k3 := by
          have : k2 / k3 = 1 := hm_1
          rwa [div_eq_one_iff_eq hk3_ne] at this
        have c3 : α 1 + v * α 3 + u * α 5 = k2 * (v * α 3) := congrFun hk2 3
        have hk2_1 : k2 = 1 := by
          have hmul : (1 - k2) * (v * α 3) = 0 := by linear_combination c3 - ha1
          have h1m : 1 - k2 = 0 := (mul_eq_zero.mp hmul).resolve_right (mul_ne_zero hv hd3)
          linear_combination -h1m
        have h02 : pullLin6 u w v 0 α = pullLin6 u w v 2 α := by rw [hk2, hk2_1, one_smul]
        have h03 : pullLin6 u w v 0 α = pullLin6 u w v 3 α := by rw [hk3, ← hk2_eq, hk2_1, one_smul]
        obtain ⟨t, ht⟩ := pure_linear_invariant hu hv h01 h02 h03
        refine ⟨t, fun ht0 => hα (by rw [ht, ht0, zero_smul]), ht⟩
    · -- `k1 = 1`, `m ≠ 1` (contradiction!)
      exfalso
      have h01 : pullLin6 u w v 0 α = pullLin6 u w v 1 α := by rw [hk1, hk1_1, one_smul]
      have ha1 : α 1 = -(u * α 5) := by
        have : α 1 + w * α 3 + u * α 5 = w * α 3 := congrFun h01 1; linear_combination this
      have ha2 : α 2 = -(w * α 5) := by
        have : α 2 + w * (α 4 + α 5) = w * α 4 := congrFun h01 2; linear_combination this
      obtain ⟨hd3, ha2', hmu, ha0', ha1'⟩ := h34_nonunit hm_1
      have hw5 : w * α 5 = 0 := by linear_combination ha1' - ha1
      by_cases hw0 : w = 0
      · -- `w = 0`, `m = 0`: `α 2 = 0`, `α 4 = -α 5`, compare coord 5 of `V₄ = k3 • V₁`:
        -- `pullLin6 3 α 5 = α 2 + v (α 4 + α 5) = 0 = k3 * (v α 5)` ⇒ `α 5 = 0`!
        have c5 : α 2 + v * (α 4 + α 5) = k3 * (v * α 5) := congrFun hk3 5
        have hsum0 : α 2 + v * (α 4 + α 5) = 0 := by linear_combination ha2'
        rw [hsum0] at c5
        have hd5 : α 5 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp c5.symm).resolve_left hk3_ne)).resolve_left hv
        have hα2 : α 2 = 0 := by rw [ha2, hd5, mul_zero, neg_zero]
        have hv4 : v * α 4 = 0 := by rw [hα2, hd5, add_zero] at ha2'; linear_combination ha2'
        have hd4 : α 4 = 0 := (mul_eq_zero.mp hv4).resolve_left hv
        have hα0 : α 0 = 0 := by rw [ha0', hd4, mul_zero, neg_zero]
        have hα1 : α 1 = 0 := by rw [ha1, hd5, mul_zero, neg_zero]
        exact hα (funext fun i => by fin_cases i <;> assumption)
      · have hd5 : α 5 = 0 := (mul_eq_zero.mp hw5).resolve_left hw0
        have hv4 : v * α 4 = 0 := by rw [hd5] at ha2 ha2'; linear_combination ha2' - ha2
        have hd4 : α 4 = 0 := (mul_eq_zero.mp hv4).resolve_left hv
        have hα0 : α 0 = 0 := by rw [ha0', hd4, mul_zero, neg_zero]
        have hα1 : α 1 = 0 := by rw [ha1, hd5, mul_zero, neg_zero]
        have hα2 : α 2 = 0 := by rw [ha2, hd5, mul_zero, neg_zero]
        exact hα (funext fun i => by fin_cases i <;> assumption)
  · by_cases hm_1 : m = 1
    · -- `k1 ≠ 1`, `m = 1` (symmetric contradiction!)
      exfalso
      have h23 : pullLin6 u w v 2 α = pullLin6 u w v 3 α := by rw [hm_eq, hm_1, one_smul]
      have ha0 : α 0 = -(w * α 3) := by
        have : α 0 + w * α 3 + u * α 4 = u * α 4 := congrFun h23 1; linear_combination this
      have ha1 : α 1 = -(v * α 3) := by
        have : α 1 + v * α 3 + u * α 5 = u * α 5 := congrFun h23 3; linear_combination this
      obtain ⟨hd5, ha0', hkv, ha1', ha2'⟩ := h12_nonunit hk1_1
      have hw3 : w * α 3 = 0 := by linear_combination ha1' - ha1
      -- `ha0` says `α 0 = -w α 3`, `ha0'` says `α 0 = -u (α 3 + α 4)`:
      -- if `w = 0`, `α 0 = 0` ⇒ `α 4 = -α 3` ⇒ `α = α 3 • (0, -v, v; 1, -1, 0)`!
      -- Check `V₁` vs `V₄` on `α = α 3 • (0, -v, v; 1, -1, 0)` when `w = 0`:
      -- `pullLin6 0 α 3 = v α 3`, `pullLin6 3 α 3 = 0` ⇒ `k3 * (v α 3) = 0` ⇒ `α 3 = 0`!
      by_cases hw0 : w = 0
      · have hd34 : α 4 = -α 3 := by
          have : u * (α 3 + α 4) = 0 := by rw [hw0, zero_mul, neg_zero] at ha0; linear_combination ha0' - ha0
          exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp this).resolve_left hu)
        have c3 : u * α 5 = k3 * (v * α 3) := congrFun hk3 3
        rw [hd5, mul_zero] at c3
        have hd3 : α 3 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp c3.symm).resolve_left hk3_ne)).resolve_left hv
        have hd4 : α 4 = 0 := by rw [hd34, hd3, neg_zero]
        have hα0 : α 0 = 0 := by rw [ha0, hd3, mul_zero, neg_zero]
        have hα1 : α 1 = 0 := by rw [ha1, hd3, mul_zero, neg_zero]
        have hα2 : α 2 = 0 := by rw [ha2', hd4, mul_zero, neg_zero]
        exact hα (funext fun i => by fin_cases i <;> assumption)
      · have hd3 : α 3 = 0 := (mul_eq_zero.mp hw3).resolve_left hw0
        have hd4 : α 4 = 0 := by
          have : u * α 4 = 0 := by rw [hd3] at ha0 ha0'; linear_combination ha0' - ha0
          exact (mul_eq_zero.mp this).resolve_left hu
        have hα0 : α 0 = 0 := by rw [ha0, hd3, mul_zero, neg_zero]
        have hα1 : α 1 = 0 := by rw [ha1, hd3, mul_zero, neg_zero]
        have hα2 : α 2 = 0 := by rw [ha2', hd4, mul_zero, neg_zero]
        exact hα (funext fun i => by fin_cases i <;> assumption)
    · -- Both `k1 ≠ 1` and `m ≠ 1`!
      exfalso
      obtain ⟨hd5, ha0_1, hkv, ha1_1, ha2_1⟩ := h12_nonunit hk1_1
      obtain ⟨hd3, ha2_2, hmu, ha0_2, ha1_2⟩ := h34_nonunit hm_1
      have hw4 : w * α 4 = 0 := by linear_combination ha0_2 - ha0_1 + u * hd3
      by_cases hw0 : w = 0
      · -- `w = 0`, `α 3 = α 5 = 0`, `α = α 4 • (-u, 0, -v; 0, 1, 0)`:
        -- `pullLin6 0 α 4 = v α 4`, `pullLin6 3 α 4 = 0` ⇒ `k3 * (v α 4) = 0` ⇒ `α 4 = 0`!
        have c4 : α 1 + v * α 3 + w * α 5 = k3 * (v * α 4) := congrFun hk3 4
        have hα1 : α 1 = 0 := by rw [ha1_1, hd3, mul_zero, neg_zero]
        rw [hα1, hd3, hd5, mul_zero, mul_zero, add_zero, add_zero] at c4
        have hd4 : α 4 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp c4.symm).resolve_left hk3_ne)).resolve_left hv
        have hα0 : α 0 = 0 := by rw [ha0_1, hd3, hd4]; ring
        have hα2 : α 2 = 0 := by rw [ha2_1, hd4, mul_zero, neg_zero]
        exact hα (funext fun i => by fin_cases i <;> assumption)
      · have hd4 : α 4 = 0 := (mul_eq_zero.mp hw4).resolve_left hw0
        have hα0 : α 0 = 0 := by rw [ha0_1, hd3, hd4]; ring
        have hα1 : α 1 = 0 := by rw [ha1_1, hd3, mul_zero, neg_zero]
        have hα2 : α 2 = 0 := by rw [ha2_1, hd4, mul_zero, neg_zero]
        exact hα (funext fun i => by fin_cases i <;> assumption)

/-- **§13.3 / Prop 14.2 helper**: if `C₁(V_i) A₁(V_j) = C₁(V_j) A₁(V_i)` for all `i, j : Fin 4`
with `u + w + v = 1`, `u v ≠ 0`, `A₁ ≠ 0`, then `∃ k : L, C₁ = k • A₁`. -/
theorem pure_lin_proportional_of_cross {u w v : L} (hsum : u + w + v = 1) (hu : u ≠ 0) (hv : v ≠ 0)
    {α γ : Fin 6 → L} (hα : α ≠ 0)
    (hcr : ∀ i j : Fin 4,
      aeval (pureV u w v i) (linForm6 γ) * aeval (pureV u w v j) (linForm6 α) =
      aeval (pureV u w v j) (linForm6 γ) * aeval (pureV u w v i) (linForm6 α)) :
    ∃ k : L, γ = k • α := by
  by_cases hprop : ∃ k : L, γ = k • α
  · exact hprop
  · exfalso
    -- Since `linForm6 α` and `linForm6 γ` are not proportional, `linForm6 α` does not divide `linForm6 γ`!
    -- Pull back by the automorphism `V₁`: `linForm6 (pullLin6 0 α)` is irreducible (degree 1) and does not divide `linForm6 (pullLin6 0 γ)`.
    have hA0_ne : linForm6 (pullLin6 u w v 0 α) ≠ 0 :=
      linForm6_eq_zero_iff.not.mpr (pullLin6_zero_ne_zero hv hα)
    have hA0_deg : (linForm6 (pullLin6 u w v 0 α)).totalDegree = 1 := by
      have hne := pullLin6_zero_ne_zero (u := u) (w := w) hv hα
      have hex : ∃ i : Fin 6, pullLin6 u w v 0 α i ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      apply le_antisymm
      · refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun i _ => ?_)
        refine le_trans (totalDegree_mul _ _) ?_
        rw [totalDegree_C, zero_add, totalDegree_X]
      · have hmem : Finsupp.single i₀ 1 ∈ (linForm6 (pullLin6 u w v 0 α)).support := by
          rw [mem_support_iff]
          have hval : (linForm6 (pullLin6 u w v 0 α)).coeff (Finsupp.single i₀ 1) = pullLin6 u w v 0 α i₀ := by
            simp only [linForm6, coeff_sum, coeff_C_mul, coeff_X]
            rw [Finset.sum_eq_single i₀]
            · simp
            · intro j _ hji
              have hne' : Finsupp.single j 1 ≠ Finsupp.single i₀ 1 := fun heq =>
                hji ((Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)).mp heq)
              simp [hne']
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          rwa [hval]
        have hle := le_totalDegree hmem
        simpa [Finsupp.sum_single_index] using hle
    have hA0_irr : Irreducible (linForm6 (pullLin6 u w v 0 α)) := by
      refine ⟨fun hu_a => ?_, fun p q hpq => ?_⟩
      · obtain ⟨w', hw'⟩ := hu_a.exists_right_inv
        have hw'_ne : w' ≠ 0 := fun h => by rw [h, mul_zero] at hw'; exact zero_ne_one hw'
        have hd := totalDegree_mul_of_isDomain hA0_ne hw'_ne
        rw [hw', totalDegree_one, hA0_deg] at hd; omega
      · have hp_ne : p ≠ 0 := left_ne_zero_of_mul (hpq ▸ hA0_ne)
        have hq_ne : q ≠ 0 := right_ne_zero_of_mul (hpq ▸ hA0_ne)
        have hd := totalDegree_mul_of_isDomain hp_ne hq_ne
        rw [← hpq, hA0_deg] at hd
        have hconst_unit : ∀ f : MvPolynomial (Fin 6) L, f ≠ 0 → f.totalDegree = 0 → IsUnit f := by
          intro f hf0 hfd
          have hfC : f = C (f.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hfd
          have hc0 : f.coeff 0 ≠ 0 := fun h => hf0 (by rw [hfC, h, map_zero])
          rw [hfC]; exact (isUnit_iff_ne_zero.mpr hc0).map C
        rcases (by omega : p.totalDegree = 0 ∨ q.totalDegree = 0) with hp0 | hq0
        · exact Or.inl (hconst_unit p hp_ne hp0)
        · exact Or.inr (hconst_unit q hq_ne hq0)
    have hA0_prime : Prime (linForm6 (pullLin6 u w v 0 α)) :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp hA0_irr
    have hndvd : ¬ linForm6 (pullLin6 u w v 0 α) ∣ linForm6 (pullLin6 u w v 0 γ) := by
      rintro ⟨q, hq⟩
      by_cases hq0 : q = 0
      · rw [hq0, mul_zero] at hq
        have hγ0 : γ = 0 := by
          apply linForm6_injective; apply aeval_pureV0_injective (u := u) (w := w) hv
          rw [aeval_pureV_linForm6, hq]; simp [linForm6]
        exact hprop ⟨0, by rw [hγ0, zero_smul]⟩
      · have hdeg_le : (linForm6 (pullLin6 u w v 0 γ)).totalDegree ≤ 1 := by
          refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun i _ => ?_)
          refine le_trans (totalDegree_mul _ _) ?_
          rw [totalDegree_C, zero_add, totalDegree_X]
        have hd := totalDegree_mul_of_isDomain hA0_ne hq0
        rw [← hq, hA0_deg] at hd
        have hqd0 : q.totalDegree = 0 := by omega
        have hqC : q = C (q.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hqd0
        rw [hqC, ← aeval_pureV_linForm6, ← aeval_pureV_linForm6] at hq
        have hγ_eq : linForm6 γ = linForm6 (q.coeff 0 • α) := by
          apply aeval_pureV0_injective (u := u) (w := w) hv
          have : linForm6 (q.coeff 0 • α) = C (q.coeff 0) * linForm6 α := by
            simp only [linForm6, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [this, map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          linear_combination hq
        exact hprop ⟨q.coeff 0, linForm6_injective hγ_eq⟩
    -- Hence `linForm6 (pullLin6 0 α) ∣ linForm6 (pullLin6 j α)` for every `j`, so `pullLin6 j α = k_j • pullLin6 0 α`!
    have hall_prop : ∀ j : Fin 4, ∃ k : L, pullLin6 u w v j α = k • pullLin6 u w v 0 α := by
      intro j
      have hc := hcr 0 j
      rw [aeval_pureV_linForm6, aeval_pureV_linForm6, aeval_pureV_linForm6, aeval_pureV_linForm6] at hc
      have hdvd_prod : linForm6 (pullLin6 u w v 0 α) ∣
          linForm6 (pullLin6 u w v 0 γ) * linForm6 (pullLin6 u w v j α) :=
        ⟨linForm6 (pullLin6 u w v j γ), by linear_combination hc⟩
      have hdvd_j : linForm6 (pullLin6 u w v 0 α) ∣ linForm6 (pullLin6 u w v j α) :=
        (hA0_prime.dvd_or_dvd hdvd_prod).resolve_left hndvd
      obtain ⟨q, hq⟩ := hdvd_j
      by_cases hq0 : q = 0
      · rw [hq0, mul_zero] at hq
        exact ⟨0, by rw [zero_smul]; exact linForm6_eq_zero_iff.mp hq⟩
      · have hdeg_le : (linForm6 (pullLin6 u w v j α)).totalDegree ≤ 1 := by
          refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun i _ => ?_)
          refine le_trans (totalDegree_mul _ _) ?_
          rw [totalDegree_C, zero_add, totalDegree_X]
        have hd := totalDegree_mul_of_isDomain hA0_ne hq0
        rw [← hq, hA0_deg] at hd
        set c := q.coeff 0
        have hqC : q = C c := totalDegree_eq_zero_iff_eq_C.mp (by omega)
        refine ⟨c, linForm6_injective ?_⟩
        rw [hq, hqC]
        simp only [linForm6, Pi.smul_apply, smul_eq_mul, map_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
    obtain ⟨t, ht_ne, ht⟩ := pure_linear_prop_of_all_prop hsum hu hv hα hall_prop
    -- Then all four pullbacks of `α` are equal and nonzero, so all four pullbacks of `γ` are equal!
    have hγ_eq : ∀ j : Fin 4, pullLin6 u w v 0 γ = pullLin6 u w v j γ := by
      intro j
      have hc := hcr 0 j
      rw [aeval_pureV_linForm6, aeval_pureV_linForm6, aeval_pureV_linForm6, aeval_pureV_linForm6] at hc
      have hAj : pullLin6 u w v j α = pullLin6 u w v 0 α := by
        have hpull_smul : ∀ (k : Fin 4) (c : L) (β : Fin 6 → L),
            pullLin6 u w v k (c • β) = c • pullLin6 u w v k β := fun k c β => by
          fin_cases k <;> funext i <;> fin_cases i <;> simp [pullLin6] <;> ring
        rw [ht, hpull_smul, hpull_smul, pullLin6_pureL, pullLin6_pureL]
      rw [hAj] at hc
      have hmul : (linForm6 (pullLin6 u w v 0 γ) - linForm6 (pullLin6 u w v j γ)) *
          linForm6 (pullLin6 u w v 0 α) = 0 := by linear_combination hc
      exact linForm6_injective (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hA0_ne))
    obtain ⟨s, hs⟩ := pure_linear_invariant hu hv (hγ_eq 1) (hγ_eq 2) (hγ_eq 3)
    exact hprop ⟨s / t, by rw [hs, ht, smul_smul, div_mul_cancel₀ _ ht_ne]⟩

end Lemma131

/-! ## Section 2: Lemma 13.2 — Nondivisible (§13.2) and Divisible (§13.4) quadratic obstruction -/

section Lemma132

variable {L : Type*} [Field L] [CharZero L]

/-- Explicit 15-parameter squarefree quadratic form on `Fin 6`:
`c12 Y0 Y1 + c13 Y0 Y2 + c23 Y1 Y2`
`+ m14 Y0 Y3 + m15 Y0 Y4 + m16 Y0 Y5 + m24 Y1 Y3 + m25 Y1 Y4 + m26 Y1 Y5 + m34 Y2 Y3 + m35 Y2 Y4 + m36 Y2 Y5`
`+ p45 Y3 Y4 + p46 Y3 Y5 + p56 Y4 Y5`. -/
def quadForm15 (c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56 : L) :
    MvPolynomial (Fin 6) L :=
  C c12 * X 0 * X 1 + C c13 * X 0 * X 2 + C c23 * X 1 * X 2 +
  C m14 * X 0 * X 3 + C m15 * X 0 * X 4 + C m16 * X 0 * X 5 +
  C m24 * X 1 * X 3 + C m25 * X 1 * X 4 + C m26 * X 1 * X 5 +
  C m34 * X 2 * X 3 + C m35 * X 2 * X 4 + C m36 * X 2 * X 5 +
  C p45 * X 3 * X 4 + C p46 * X 3 * X 5 + C p56 * X 4 * X 5

private lemma eval_quadForm15_zero_c (m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56 : L)
    (y : Fin 6 → L) :
    eval y (quadForm15 0 0 0 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56) =
      m14 * y 0 * y 3 + m15 * y 0 * y 4 + m16 * y 0 * y 5 +
      m24 * y 1 * y 3 + m25 * y 1 * y 4 + m26 * y 1 * y 5 +
      m34 * y 2 * y 3 + m35 * y 2 * y 4 + m36 * y 2 * y 5 +
      p45 * y 3 * y 4 + p46 * y 3 * y 5 + p56 * y 4 * y 5 := by
  simp only [quadForm15, map_add, map_mul, eval_C, eval_X]; ring

/-- Evaluation of `linForm6 α` at `v : Fin 6 → L`. -/
private theorem eval_linForm6 (α v : Fin 6 → L) :
    eval v (linForm6 α) = ∑ i : Fin 6, α i * v i := by
  simp [linForm6, map_sum, map_mul, eval_C, eval_X]

/-- Evaluation of `quadForm15` at any basis vector `Pi.single i 1` is `0` (squarefree). -/
private theorem eval_single_quadForm15
    (c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56 : L) (i : Fin 6) :
    eval (Pi.single i (1 : L)) (quadForm15 c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56) = 0 := by
  fin_cases i <;> simp [quadForm15]

/-- Evaluation of `quadForm15` at `Pi.single i 1 + Pi.single j 1` for `i < j` extracts the `(i, j)` coefficient. -/
private theorem eval_quadForm15_mul_eq (c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56 : L)
    {α β : Fin 6 → L}
    (hq : quadForm15 c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56 = linForm6 α * linForm6 β) :
    (∀ i : Fin 6, α i * β i = 0) ∧
    c12 = α 0 * β 1 + α 1 * β 0 ∧ c13 = α 0 * β 2 + α 2 * β 0 ∧ c23 = α 1 * β 2 + α 2 * β 1 := by
  have hsq : ∀ i : Fin 6, α i * β i = 0 := fun i => by
    have h := congrArg (MvPolynomial.eval (Pi.single i (1 : L))) hq
    rw [eval_single_quadForm15, map_mul, eval_linForm6, eval_linForm6] at h
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero])
      (fun hm => absurd (Finset.mem_univ _) hm),
      Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero])
      (fun hm => absurd (Finset.mem_univ _) hm), Pi.single_eq_same, mul_one, mul_one] at h
    exact h.symm
  refine ⟨hsq, ?_, ?_, ?_⟩
  · have h := congrArg (MvPolynomial.eval (![1, 1, 0, 0, 0, 0] : Fin 6 → L)) hq
    simp only [quadForm15, linForm6, Fin.sum_univ_six, map_add, map_mul, eval_C, eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h + hsq 0 + hsq 1
  · have h := congrArg (MvPolynomial.eval (![1, 0, 1, 0, 0, 0] : Fin 6 → L)) hq
    simp only [quadForm15, linForm6, Fin.sum_univ_six, map_add, map_mul, eval_C, eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h + hsq 0 + hsq 2
  · have h := congrArg (MvPolynomial.eval (![0, 1, 1, 0, 0, 0] : Fin 6 → L)) hq
    simp only [quadForm15, linForm6, Fin.sum_univ_six, map_add, map_mul, eval_C, eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h + hsq 1 + hsq 2

/-- Nondivisible case (§13.2) of Lemma 13.2 (`¬ linForm6 α ∣ Q`). -/
private theorem pure_quad_obstruction_nondiv {u w v : L} (hsum : u + w + v = 1) (hu : u ≠ 0) (hv : v ≠ 0)
    {α : Fin 6 → L} (hα : α ≠ 0)
    {c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56 : L}
    (h2 : (2 : L) ≠ 0) (hc12 : c12 = 0) (hc13 : c13 = 0) (hc23 : c23 = 0)
    (hAtau : α 0 + α 1 + α 2 + α 3 + α 4 + α 5 = 0)
    (hm1_sum : m14 + m15 + m16 = -α 0)
    (hm2_sum : m24 + m25 + m26 = -α 1)
    (hm3_sum : m34 + m35 + m36 = -α 2)
    (hpol3 : m14 + m24 + m34 + p45 + p46 = -α 3)
    (hpol4 : m15 + m25 + m35 + p45 + p56 = -α 4)
    (hpol5 : m16 + m26 + m36 + p46 + p56 = -α 5)
    (hcr : ∀ i j : Fin 4,
      aeval (pureV u w v i) (quadForm15 c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56) *
        aeval (pureV u w v j) (linForm6 α) =
      aeval (pureV u w v j) (quadForm15 c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56) *
        aeval (pureV u w v i) (linForm6 α))
    (hdvd : ¬ linForm6 α ∣ quadForm15 c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56) :
    False := by
  set Q := quadForm15 c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56
  have hA0_ne : linForm6 (pullLin6 u w v 0 α) ≠ 0 :=
    linForm6_eq_zero_iff.not.mpr (pullLin6_zero_ne_zero hv hα)
  have hA0_deg : (linForm6 (pullLin6 u w v 0 α)).totalDegree = 1 := by
    have hne := pullLin6_zero_ne_zero (u := u) (w := w) hv hα
    have hex : ∃ i : Fin 6, pullLin6 u w v 0 α i ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    apply le_antisymm
    · refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun i _ => ?_)
      refine le_trans (totalDegree_mul _ _) ?_
      rw [totalDegree_C, zero_add, totalDegree_X]
    · have hmem : Finsupp.single i₀ 1 ∈ (linForm6 (pullLin6 u w v 0 α)).support := by
        rw [mem_support_iff]
        have hval : (linForm6 (pullLin6 u w v 0 α)).coeff (Finsupp.single i₀ 1) = pullLin6 u w v 0 α i₀ := by
          simp only [linForm6, coeff_sum, coeff_C_mul, coeff_X]
          rw [Finset.sum_eq_single i₀]
          · simp
          · intro j _ hji
            have hne' : Finsupp.single j 1 ≠ Finsupp.single i₀ 1 := fun heq =>
              hji ((Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)).mp heq)
            simp [hne']
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rwa [hval]
      simpa [Finsupp.sum_single_index] using le_totalDegree hmem
  have hA0_prime : Prime (linForm6 (pullLin6 u w v 0 α)) := by
    apply UniqueFactorizationMonoid.irreducible_iff_prime.mp
    refine ⟨fun hu_a => ?_, fun p q hpq => ?_⟩
    · obtain ⟨w', hw'⟩ := hu_a.exists_right_inv
      have hw'_ne : w' ≠ 0 := fun h => by rw [h, mul_zero] at hw'; exact zero_ne_one hw'
      have hd := totalDegree_mul_of_isDomain hA0_ne hw'_ne
      rw [hw', totalDegree_one, hA0_deg] at hd; omega
    · have hp_ne : p ≠ 0 := left_ne_zero_of_mul (hpq ▸ hA0_ne)
      have hq_ne : q ≠ 0 := right_ne_zero_of_mul (hpq ▸ hA0_ne)
      have hd := totalDegree_mul_of_isDomain hp_ne hq_ne
      rw [← hpq, hA0_deg] at hd
      have hconst_unit : ∀ f : MvPolynomial (Fin 6) L, f ≠ 0 → f.totalDegree = 0 → IsUnit f := by
        intro f hf0 hfd
        have hfC : f = C (f.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hfd
        have hc0 : f.coeff 0 ≠ 0 := fun h => hf0 (by rw [hfC, h, map_zero])
        rw [hfC]; exact (isUnit_iff_ne_zero.mpr hc0).map C
      rcases (by omega : p.totalDegree = 0 ∨ q.totalDegree = 0) with hp0 | hq0
      · exact Or.inl (hconst_unit p hp_ne hp0)
      · exact Or.inr (hconst_unit q hq_ne hq0)
  have hndvd0 : ¬ linForm6 (pullLin6 u w v 0 α) ∣ aeval (pureV u w v 0) Q := by
    rintro ⟨q, hq⟩
    obtain ⟨σ, hσ⟩ := pureV0_rightInv (u := u) (w := w) hv
    have h1 := congrArg (aeval σ) hq
    rw [← aeval_pureV_linForm6, map_mul, aeval_aeval_eq, aeval_aeval_eq] at h1
    have hfun : (fun i : Fin 6 => aeval σ (pureV u w v 0 i)) = X := funext hσ
    rw [hfun, aeval_X_left_apply, aeval_X_left_apply] at h1
    exact hdvd ⟨aeval σ q, h1⟩
  have hall_prop : ∀ j : Fin 4, ∃ k : L, pullLin6 u w v j α = k • pullLin6 u w v 0 α := by
    intro j
    have hc := hcr 0 j
    rw [aeval_pureV_linForm6, aeval_pureV_linForm6] at hc
    have hdvd_prod : linForm6 (pullLin6 u w v 0 α) ∣
        aeval (pureV u w v 0) Q * linForm6 (pullLin6 u w v j α) :=
      ⟨aeval (pureV u w v j) Q, by linear_combination hc⟩
    have hdvd_j : linForm6 (pullLin6 u w v 0 α) ∣ linForm6 (pullLin6 u w v j α) :=
      (hA0_prime.dvd_or_dvd hdvd_prod).resolve_left hndvd0
    obtain ⟨q, hq⟩ := hdvd_j
    by_cases hq0 : q = 0
    · rw [hq0, mul_zero] at hq
      exact ⟨0, by rw [zero_smul]; exact linForm6_eq_zero_iff.mp hq⟩
    · have hdeg_le : (linForm6 (pullLin6 u w v j α)).totalDegree ≤ 1 := by
        refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun i _ => ?_)
        refine le_trans (totalDegree_mul _ _) ?_
        rw [totalDegree_C, zero_add, totalDegree_X]
      have hd := totalDegree_mul_of_isDomain hA0_ne hq0
      rw [← hq, hA0_deg] at hd
      set c := q.coeff 0
      have hqC : q = C c := totalDegree_eq_zero_iff_eq_C.mp (by omega)
      refine ⟨c, linForm6_injective ?_⟩
      rw [hq, hqC]
      simp only [linForm6, Pi.smul_apply, smul_eq_mul, map_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨t, ht_ne, ht⟩ := pure_linear_prop_of_all_prop hsum hu hv hα hall_prop
  have hQ_eq : ∀ i j : Fin 4, aeval (pureV u w v i) Q = aeval (pureV u w v j) Q := by
    intro i j
    have hc := hcr i j
    have hpull_smul : ∀ (k : Fin 4),
        pullLin6 u w v k α = t • ![u ^ 2, u * w, w ^ 2, u * v, v * w, v ^ 2] := by
      intro k
      rw [ht, pullLin6_smul, pullLin6_pureL]
    rw [aeval_pureV_linForm6, aeval_pureV_linForm6, hpull_smul i, hpull_smul j] at hc
    have hne_L : linForm6 (t • ![u ^ 2, u * w, w ^ 2, u * v, v * w, v ^ 2]) ≠ 0 := by
      rw [← hpull_smul 0]; exact hA0_ne
    have hmul : (aeval (pureV u w v i) Q - aeval (pureV u w v j) Q) *
        linForm6 (t • ![u ^ 2, u * w, w ^ 2, u * v, v * w, v ^ 2]) = 0 := by linear_combination hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hne_L)
  have hα_val : α 0 = -(t * u * w) ∧ α 1 = -(t * u * v) ∧ α 2 = -(t * v * w) ∧
      α 3 = t * u ∧ α 4 = t * w ∧ α 5 = t * v := by
    have h0 := congrFun ht 0; have h1 := congrFun ht 1; have h2 := congrFun ht 2
    have h3 := congrFun ht 3; have h4 := congrFun ht 4; have h5 := congrFun ht 5
    simp only [Pi.smul_apply, smul_eq_mul, pureL, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h0 h1 h2 h3 h4 h5
    exact ⟨by linear_combination h0, by linear_combination h1, by linear_combination h2,
      by linear_combination h3, by linear_combination h4, by linear_combination h5⟩
  have h134 : u * w + u * v + w * v = 1 := by
    have : t * (u + w + v - (u * w + u * v + w * v)) = 0 := by
      linear_combination hAtau - hα_val.1 - hα_val.2.1 - hα_val.2.2.1 - hα_val.2.2.2.1 - hα_val.2.2.2.2.1 - hα_val.2.2.2.2.2
    have hdiff := (mul_eq_zero.mp this).resolve_left ht_ne
    linear_combination hsum - hdiff
  have heval_aeval : ∀ (f : Fin 6 → MvPolynomial (Fin 6) L) (z : Fin 6 → L) (P : MvPolynomial (Fin 6) L),
      eval z (aeval f P) = eval (fun k => eval z (f k)) P := by
    intro f z P
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | mul_X a k ha => rw [map_mul, map_mul, map_mul, ha, aeval_X, eval_X]
  have heval_Q : ∀ y : Fin 6 → L, eval y Q =
      m14 * y 0 * y 3 + m15 * y 0 * y 4 + m16 * y 0 * y 5 +
      m24 * y 1 * y 3 + m25 * y 1 * y 4 + m26 * y 1 * y 5 +
      m34 * y 2 * y 3 + m35 * y 2 * y 4 + m36 * y 2 * y 5 +
      p45 * y 3 * y 4 + p46 * y 3 * y 5 + p56 * y 4 * y 5 := fun y => by
    simp only [Q, hc12, hc13, hc23]; exact eval_quadForm15_zero_c _ _ _ _ _ _ _ _ _ _ _ _ y
  have hevQ : ∀ (i j : Fin 4) (z : Fin 6 → L),
      eval (pureVEval u w v i z) Q = eval (pureVEval u w v j z) Q := fun i j z => by
    rw [← eval_pureV_eq_pureVEval, ← eval_pureV_eq_pureVEval, ← heval_aeval, ← heval_aeval]
    exact congrArg (MvPolynomial.eval z) (hQ_eq i j)
  have hm14 : m14 = 0 := by
    have h0 := hevQ 2 3 ![1, 0, 0, 0, 0, 0]
    have h1 := hevQ 2 3 ![0, 1, 0, 0, 0, 0]
    have h01 := hevQ 2 3 ![1, 1, 0, 0, 0, 0]
    simp only [heval_Q, pureVEval, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h01
    have : u * m14 = 0 := by linear_combination h01 - h1
    exact (mul_eq_zero.mp this).resolve_left hu
  have hm24 : m24 = 0 := by
    have h0 := hevQ 2 3 ![1, 0, 0, 0, 0, 0]
    have h3 := hevQ 2 3 ![0, 0, 0, 1, 0, 0]
    have h03 := hevQ 2 3 ![1, 0, 0, 1, 0, 0]
    simp only [heval_Q, pureVEval, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h3 h03
    have : u * m24 = 0 := by linear_combination h03 - h3
    exact (mul_eq_zero.mp this).resolve_left hu
  have hm26 : m26 = 0 := by
    have h1 := hevQ 0 1 ![0, 1, 0, 0, 0, 0]
    have h5 := hevQ 0 1 ![0, 0, 0, 0, 0, 1]
    have h15 := hevQ 0 1 ![0, 1, 0, 0, 0, 1]
    simp only [heval_Q, pureVEval, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h5 h15
    have : v * m26 = 0 := by linear_combination h15 - h1
    exact (mul_eq_zero.mp this).resolve_left hv
  have hm36 : m36 = 0 := by
    have h2 := hevQ 0 1 ![0, 0, 1, 0, 0, 0]
    have h5 := hevQ 0 1 ![0, 0, 0, 0, 0, 1]
    have h25 := hevQ 0 1 ![0, 0, 1, 0, 0, 1]
    simp only [heval_Q, pureVEval, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h2 h5 h25
    have : v * m36 = 0 := by linear_combination h25 - h2
    exact (mul_eq_zero.mp this).resolve_left hv
  have hp46 : p46 = 0 := by
    have h3 := hevQ 0 1 ![0, 0, 0, 1, 0, 0]
    simp only [heval_Q, hm14, hm24, hm26, hm36, pureVEval, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h3
    have : u * v * p46 = 0 := by linear_combination -h3
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hu hv)
  have hm15 : m15 = -(u * p45) := by
    have h0 := hevQ 0 2 ![1, 0, 0, 0, 0, 0]
    simp only [heval_Q, hm14, hm24, hm26, hm36, hp46, pureVEval, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h0
    have : u * (m15 + u * p45) = 0 := by linear_combination h0
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_left hu)
  have hm35 : m35 = -(v * p56) := by
    have h5 := hevQ 1 3 ![0, 0, 0, 0, 0, 1]
    simp only [heval_Q, hm14, hm24, hm26, hm36, hp46, pureVEval, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h5
    have : v * (m35 + v * p56) = 0 := by linear_combination -h5
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_left hv)
  have hp45_wu : p45 * (w - u) = 0 := by
    have h1 := hevQ 0 2 ![0, 1, 0, 0, 0, 0]
    simp only [heval_Q, hm14, hm24, hm26, hm36, hp46, hm15, pureVEval, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h1
    have : u * (p45 * (w - u)) = 0 := by linear_combination -h1
    exact (mul_eq_zero.mp this).resolve_left hu
  have hp56_wv : p56 * (w - v) = 0 := by
    have h4 := hevQ 1 3 ![0, 0, 0, 0, 1, 0]
    simp only [heval_Q, hm14, hm24, hm26, hm36, hp46, hm35, pureVEval, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h4
    have : v * (p56 * (w - v)) = 0 := by linear_combination h4
    exact (mul_eq_zero.mp this).resolve_left hv
  have hp_sum : p45 + p56 = -t := by
    have h2sum : 2 * (p45 + p56) = -(2 * t) := by
      linear_combination hpol3 + hpol4 + hpol5 - hm1_sum - hm2_sum - hm3_sum +
        hα_val.1 + hα_val.2.1 + hα_val.2.2.1 - hα_val.2.2.2.1 - hα_val.2.2.2.2.1 - hα_val.2.2.2.2.2 -
        2 * hp46 - t * (hsum + h134)
    have : 2 * (p45 + p56 + t) = 0 := by linear_combination h2sum
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_left h2)
  by_cases hwu : w = u
  · by_cases hwv : w = v
    · subst hwu; subst hwv
      have : (2 : L) = 0 := by linear_combination (3 * w + 1) * hsum - 3 * h134
      exact h2 this
    · subst hwu
      have hp56 : p56 = 0 := (mul_eq_zero.mp hp56_wv).resolve_right (sub_ne_zero.mpr hwv)
      have hp45 : p45 = -t := by linear_combination hp_sum - hp56
      rw [hp56, mul_zero, neg_zero] at hm35
      have hm34_val : m34 = t * v * w := by
        rw [hm35, hm36, hα_val.2.2.1] at hm3_sum; linear_combination hm3_sum
      have hm25_val : m25 = t * w * v := by
        rw [hm24, hm26, hα_val.2.1] at hm2_sum; linear_combination hm2_sum
      have hm15_val : m15 = t * w := by rw [hp45] at hm15; linear_combination hm15
      have htw : t * w = 0 := by
        rw [hm15_val, hm25_val, hm35, hp45, hp56, hα_val.2.2.2.2.1] at hpol4
        rw [hm14, hm24, hm34_val, hp45, hp46, hα_val.2.2.2.1] at hpol3
        linear_combination hpol4 - hpol3
      exact mul_ne_zero ht_ne hu htw
  · by_cases hwv : w = v
    · subst hwv
      have hp45 : p45 = 0 := (mul_eq_zero.mp hp45_wu).resolve_right (sub_ne_zero.mpr hwu)
      have hp56 : p56 = -t := by linear_combination hp_sum - hp45
      rw [hp45, mul_zero, neg_zero] at hm15
      have hm16_val : m16 = t * u * w := by
        rw [hm14, hm15, hα_val.1] at hm1_sum; linear_combination hm1_sum
      have hm25_val : m25 = t * u * w := by
        rw [hm24, hm26, hα_val.2.1] at hm2_sum; linear_combination hm2_sum
      have hm35_val : m35 = t * w := by rw [hp56] at hm35; linear_combination hm35
      have htw : t * w = 0 := by
        rw [hm15, hm25_val, hm35_val, hp45, hp56, hα_val.2.2.2.2.1] at hpol4
        rw [hm16_val, hm26, hm36, hp46, hp56, hα_val.2.2.2.2.2] at hpol5
        linear_combination hpol4 - hpol5
      exact mul_ne_zero ht_ne hv htw
    · have hp45 : p45 = 0 := (mul_eq_zero.mp hp45_wu).resolve_right (sub_ne_zero.mpr hwu)
      have hp56 : p56 = 0 := (mul_eq_zero.mp hp56_wv).resolve_right (sub_ne_zero.mpr hwv)
      rw [hp45, hp56, add_zero] at hp_sum
      exact ht_ne (by linear_combination hp_sum)

/-- **Lemma 13.2** (`docs/conjectures/o2-rds-astra.md` §§13.2 & 13.4):
Over any characteristic-zero field `L`, with `u + w + v = 1`, `u ≠ 0`, `v ≠ 0`, there exist no
nonzero linear form `A = linForm6 α` and squarefree quadratic form `Q = quadForm15 ...` satisfying:
1. `A(τ) = 0` (`∑ i, α i = 0`),
2. Polar equations `B_Q(τ, e_k) = -α k` for `k = 0..5`,
3. Flat-level equations `c12 + c13 = c12 + c23 = c13 + c23 = 0` and
   `m14 + m15 + m16 = -α 0`, `m24 + m25 + m26 = -α 1`, `m34 + m35 + m36 = -α 2`,
4. Cleared GA `Q(V_i) A(V_j) = Q(V_j) A(V_i)` for all `i, j : Fin 4`. -/
theorem pure_quad_obstruction {u w v : L} (hsum : u + w + v = 1) (hu : u ≠ 0) (hv : v ≠ 0)
    {α : Fin 6 → L} (hα : α ≠ 0)
    {c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56 : L}
    (hAtau : α 0 + α 1 + α 2 + α 3 + α 4 + α 5 = 0)
    (hc12_s1 : c12 + c13 = 0) (hc13_s1 : c12 + c23 = 0) (hc23_s1 : c13 + c23 = 0)
    (hm1_sum : m14 + m15 + m16 = -α 0)
    (hm2_sum : m24 + m25 + m26 = -α 1)
    (hm3_sum : m34 + m35 + m36 = -α 2)
    (hpol3 : m14 + m24 + m34 + p45 + p46 = -α 3)
    (hpol4 : m15 + m25 + m35 + p45 + p56 = -α 4)
    (hpol5 : m16 + m26 + m36 + p46 + p56 = -α 5)
    (hcr : ∀ i j : Fin 4,
      aeval (pureV u w v i) (quadForm15 c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56) *
        aeval (pureV u w v j) (linForm6 α) =
      aeval (pureV u w v j) (quadForm15 c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56) *
        aeval (pureV u w v i) (linForm6 α)) : False := by
  set Q := quadForm15 c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56
  -- First note `c12 = c13 = c23 = 0` from `hc12_s1, hc13_s1, hc23_s1` (using `CharZero L`, `2 ≠ 0`)!
  have h2 : (2 : L) ≠ 0 := by norm_num
  have hc12 : c12 = 0 := by
    have : 2 * c12 = 0 := by linear_combination hc12_s1 + hc13_s1 - hc23_s1
    exact (mul_eq_zero.mp this).resolve_left h2
  have hc13 : c13 = 0 := by linear_combination hc12_s1 - hc12
  have hc23 : c23 = 0 := by linear_combination hc13_s1 - hc12
  -- Also `Q ≠ 0` (if `Q = 0` then all coeffs are `0`, so `α = 0`, contradicting `hα`!)
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    -- All 15 coefficients vanish ⇒ `α = 0`
    have hcoeff0 : c12 = 0 ∧ c13 = 0 ∧ c23 = 0 ∧ m14 = 0 ∧ m15 = 0 ∧ m16 = 0 ∧
        m24 = 0 ∧ m25 = 0 ∧ m26 = 0 ∧ m34 = 0 ∧ m35 = 0 ∧ m36 = 0 ∧ p45 = 0 ∧ p46 = 0 ∧ p56 = 0 := by
      have hev : ∀ v : Fin 6 → L, eval v Q = 0 := fun v => by rw [hQ0, map_zero]
      have h03 := hev ![1, 0, 0, 1, 0, 0]
      have h04 := hev ![1, 0, 0, 0, 1, 0]
      have h05 := hev ![1, 0, 0, 0, 0, 1]
      have h13 := hev ![0, 1, 0, 1, 0, 0]
      have h14 := hev ![0, 1, 0, 0, 1, 0]
      have h15 := hev ![0, 1, 0, 0, 0, 1]
      have h23 := hev ![0, 0, 1, 1, 0, 0]
      have h24 := hev ![0, 0, 1, 0, 1, 0]
      have h25 := hev ![0, 0, 1, 0, 0, 1]
      have h34 := hev ![0, 0, 0, 1, 1, 0]
      have h35 := hev ![0, 0, 0, 1, 0, 1]
      have h45 := hev ![0, 0, 0, 0, 1, 1]
      simp only [Q, quadForm15, map_add, map_mul, eval_C, eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h03 h04 h05 h13 h14 h15 h23 h24 h25 h34 h35 h45
      refine ⟨hc12, hc13, hc23, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | linear_combination h03 | linear_combination h04 | linear_combination h05 |
                linear_combination h13 | linear_combination h14 | linear_combination h15 |
                linear_combination h23 | linear_combination h24 | linear_combination h25 |
                linear_combination h34 | linear_combination h35 | linear_combination h45
    rcases hcoeff0 with ⟨_, _, _, hm14, hm15, hm16, hm24, hm25, hm26, hm34, hm35, hm36, hp45, hp46, hp56⟩
    apply hα; funext i; fin_cases i
    · change α 0 = 0; linear_combination hm1_sum - hm14 - hm15 - hm16
    · change α 1 = 0; linear_combination hm2_sum - hm24 - hm25 - hm26
    · change α 2 = 0; linear_combination hm3_sum - hm34 - hm35 - hm36
    · change α 3 = 0; linear_combination hpol3 - hm14 - hm24 - hm34 - hp45 - hp46
    · change α 4 = 0; linear_combination hpol4 - hm15 - hm25 - hm35 - hp45 - hp56
    · change α 5 = 0; linear_combination hpol5 - hm16 - hm26 - hm36 - hp46 - hp56
  -- Split into divisible (`linForm6 α ∣ Q`, §13.4) vs nondivisible (`¬ linForm6 α ∣ Q`, §13.2)!
  by_cases hdvd : linForm6 α ∣ Q
  · -- **Divisible case (§13.4)**: `Q = linForm6 α * D`, where `D = linForm6 β` (`β ≠ 0`)!
    obtain ⟨D, hD⟩ := hdvd
    have hD_ne : D ≠ 0 := right_ne_zero_of_mul (hD ▸ hQ_ne)
    have hA_hom : (linForm6 α).IsHomogeneous 1 := by
      refine IsHomogeneous.sum _ _ _ fun i _ => ?_
      simpa using (isHomogeneous_C (Fin 6) (α i)).mul (isHomogeneous_X L i)
    have hQ_hom : Q.IsHomogeneous 2 := by
      have hterm : ∀ (c : L) (i j : Fin 6), (C c * X i * X j : MvPolynomial (Fin 6) L).IsHomogeneous 2 := by
        intro c i j
        simpa [mul_assoc] using (isHomogeneous_C (Fin 6) c).mul ((isHomogeneous_X L i).mul (isHomogeneous_X L j))
      simp only [Q, quadForm15]
      repeat first | apply IsHomogeneous.add | apply hterm
    -- Since `Q` is 2-homogeneous and `linForm6 α ≠ 0` is 1-homogeneous, `D` is 1-homogeneous, i.e., `D = linForm6 β`!
    have hD_hom : D.IsHomogeneous 1 := by
      have hdeg_wt : ∀ m : Fin 6 →₀ ℕ, Finsupp.degree m = Finsupp.weight 1 m := fun m => by
        simp [Finsupp.degree, Finsupp.weight_apply]; rfl
      have hhc_self : ∀ {n : ℕ} {F : MvPolynomial (Fin 6) L}, F.IsHomogeneous n →
          homogeneousComponent n F = F := by
        intro n F hF
        ext m; rw [coeff_homogeneousComponent, hdeg_wt]
        split_ifs with hm
        · rfl
        · by_contra hne; exact hm (hF (Ne.symm hne))
      have hhc_zero : ∀ {n k : ℕ} {F : MvPolynomial (Fin 6) L}, F.IsHomogeneous n → n ≠ k →
          homogeneousComponent k F = 0 := by
        intro n k F hF hnk
        ext m; rw [coeff_homogeneousComponent, hdeg_wt]
        change (if Finsupp.weight 1 m = k then F.coeff m else 0) = (0 : MvPolynomial (Fin 6) L).coeff m
        rw [show (0 : MvPolynomial (Fin 6) L).coeff m = 0 from rfl]
        split_ifs with hm
        · by_contra hne; have := hF hne; omega
        · rfl
      have hcomp0 : ∀ d : ℕ, d ≠ 1 → homogeneousComponent d D = 0 := by
        intro d hd1
        by_cases hmem : d ∈ Finset.range (D.totalDegree + 1)
        · have hmul_comp : linForm6 α * homogeneousComponent d D = homogeneousComponent (d + 1) Q := by
            have hQ_sum : Q = ∑ k ∈ Finset.range (D.totalDegree + 1), linForm6 α * homogeneousComponent k D := by
              rw [← Finset.mul_sum, sum_homogeneousComponent, hD]
            rw [hQ_sum, map_sum, Finset.sum_eq_single d]
            · have hhom : (linForm6 α * homogeneousComponent d D).IsHomogeneous (d + 1) := by
                rw [add_comm]; exact hA_hom.mul (homogeneousComponent_isHomogeneous d D)
              exact (hhc_self hhom).symm
            · intro k _ hkd
              have hhom : (linForm6 α * homogeneousComponent k D).IsHomogeneous (k + 1) := by
                rw [add_comm]; exact hA_hom.mul (homogeneousComponent_isHomogeneous k D)
              exact hhc_zero hhom (by omega)
            · intro hm; exact absurd hmem hm
          have hQ_comp : homogeneousComponent (d + 1) Q = 0 := hhc_zero hQ_hom (by omega)
          rw [hQ_comp] at hmul_comp
          exact (mul_eq_zero.mp hmul_comp).resolve_left (linForm6_eq_zero_iff.not.mpr hα)
        · exact homogeneousComponent_eq_zero d D (by simp [Finset.mem_range] at hmem; omega)
      have hD_eq : D = homogeneousComponent 1 D := by
        conv_lhs => rw [← sum_homogeneousComponent D]
        by_cases h1 : 1 ∈ Finset.range (D.totalDegree + 1)
        · rw [Finset.sum_eq_single 1]
          · intro d _ hd1; exact hcomp0 d hd1
          · intro hm; exact absurd h1 hm
        · have hdeg0 : D.totalDegree = 0 := by simp [Finset.mem_range] at h1; omega
          have h10 : homogeneousComponent 1 D = 0 := homogeneousComponent_eq_zero 1 D (by omega)
          rw [h10]
          refine Finset.sum_eq_zero fun d hd => ?_
          have : d = 0 := by simp [Finset.mem_range] at hd; omega
          exact hcomp0 d (by omega)
      rw [hD_eq]; exact homogeneousComponent_isHomogeneous 1 D
    let β : Fin 6 → L := fun i => D.coeff (Finsupp.single i 1)
    have hD_lin : D = linForm6 β := by
      ext m
      by_cases hm : m.sum (fun _ k => k) = 1
      · -- `m = Finsupp.single i 1` for some `i`
        have hex : ∃ i : Fin 6, m = Finsupp.single i 1 := by
          have hne : m ≠ 0 := fun h0 => by rw [h0, Finsupp.sum_zero_index] at hm; omega
          obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
          have hmi : 1 ≤ m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
          have hsum_eq : ∑ j : Fin 6, m j = 1 := by rwa [← Finsupp.sum_fintype m (fun _ k => k) (fun _ => rfl)]
          refine ⟨i, ?_⟩; ext j
          by_cases hji : j = i
          · subst hji
            have hle : m j ≤ ∑ k : Fin 6, m k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            simp; omega
          · have h2 : m i + m j ≤ ∑ k : Fin 6, m k := by
              have hsub : ({i, j} : Finset (Fin 6)) ⊆ Finset.univ := Finset.subset_univ _
              have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => m k) hsub (fun _ _ _ => Nat.zero_le _)
              rwa [Finset.sum_pair (Ne.symm hji)] at this
            simp [hji]; omega
        obtain ⟨i, rfl⟩ := hex
        simp only [linForm6, coeff_sum, coeff_C_mul, coeff_X]
        rw [Finset.sum_eq_single i]
        · simp [β]
        · intro j _ hji
          have hne' : Finsupp.single j 1 ≠ Finsupp.single i 1 := fun heq =>
            hji ((Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)).mp heq)
          simp [hne']
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · have hD0 : D.coeff m = 0 := by
          by_contra hne
          exact hm (by simpa [Finsupp.weight_apply, smul_eq_mul, mul_one] using hD_hom hne)
        have hL0 : (linForm6 β).coeff m = 0 := by
          simp only [linForm6, coeff_sum, coeff_C_mul, coeff_X]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hne' : Finsupp.single i 1 ≠ m := fun heq =>
            hm (by rw [← heq, Finsupp.sum_single_index rfl])
          simp [hne']
        rw [hD0, hL0]
    rw [hD_lin] at hD hD_ne
    have hβ_ne : β ≠ 0 := linForm6_eq_zero_iff.not.mp hD_ne
    -- From `hcr`, for any `i, j` with `pullLin6 i α ≠ 0` and `pullLin6 j α ≠ 0`, `pullLin6 i β = pullLin6 j β`!
    have hβ_eq_of_ne : ∀ i j : Fin 4, pullLin6 u w v i α ≠ 0 → pullLin6 u w v j α ≠ 0 →
        pullLin6 u w v i β = pullLin6 u w v j β := by
      intro i j hi hj
      have hc := hcr i j
      rw [hD, map_mul, map_mul, aeval_pureV_linForm6, aeval_pureV_linForm6,
          aeval_pureV_linForm6, aeval_pureV_linForm6] at hc
      have hmul : (linForm6 (pullLin6 u w v i β) - linForm6 (pullLin6 u w v j β)) *
          (linForm6 (pullLin6 u w v i α) * linForm6 (pullLin6 u w v j α)) = 0 := by
        linear_combination hc
      have hne_prod : linForm6 (pullLin6 u w v i α) * linForm6 (pullLin6 u w v j α) ≠ 0 :=
        mul_ne_zero (linForm6_eq_zero_iff.not.mpr hi) (linForm6_eq_zero_iff.not.mpr hj)
      exact linForm6_injective (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hne_prod))
    -- Show `∃ t ≠ 0, β = t • pureL u w v` in all cases (whether `pullLin6 1 α, pullLin6 2 α` vanish or not)!
    have hA0_ne : pullLin6 u w v 0 α ≠ 0 := pullLin6_zero_ne_zero hv hα
    have hA3_ne : pullLin6 u w v 3 α ≠ 0 := pullLin6_three_ne_zero hu hα
    have hβ_L : ∃ t : L, t ≠ 0 ∧ β = t • pureL u w v := by
      by_cases hA1 : pullLin6 u w v 1 α = 0
      · -- `V₂(A) = 0` ⇒ `w = 0`!
        have hw0 : w = 0 := by
          by_contra hw
          have c0 : α 0 + u * (α 3 + α 4) = 0 := congrFun hA1 0
          have c1 : w * α 3 = 0 := congrFun hA1 1
          have c2 : w * α 4 = 0 := congrFun hA1 2
          have c3 : α 1 + v * α 3 + u * α 5 = 0 := congrFun hA1 3
          have c4 : α 2 + v * α 4 + w * α 5 = 0 := congrFun hA1 4
          have c5 : v * α 5 = 0 := congrFun hA1 5
          have hd3 : α 3 = 0 := (mul_eq_zero.mp c1).resolve_left hw
          have hd4 : α 4 = 0 := (mul_eq_zero.mp c2).resolve_left hw
          have hd5 : α 5 = 0 := (mul_eq_zero.mp c5).resolve_left hv
          have hd0 : α 0 = 0 := by rw [hd3, hd4] at c0; linear_combination c0
          have hd1 : α 1 = 0 := by rw [hd3, hd5] at c3; linear_combination c3
          have hd2 : α 2 = 0 := by rw [hd4, hd5] at c4; linear_combination c4
          exact hα (funext fun i => by fin_cases i <;> assumption)
        by_cases hA2 : pullLin6 u w v 2 α = 0
        · -- Both `V₂(A) = 0` and `V₃(A) = 0` with `w = 0`: `α 4 ≠ 0` ⇒ `β 4 = 0` (by squarefreeness)!
          have hsq := (eval_quadForm15_mul_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hD).1
          have hd3 : α 3 = 0 := (mul_eq_zero.mp (congrFun hA2 0)).resolve_left hu
          have hd5 : α 5 = 0 := (mul_eq_zero.mp (congrFun hA1 5)).resolve_left hv
          have ha0 : α 0 = -(u * α 4) := by
            have : α 0 + u * (α 3 + α 4) = 0 := congrFun hA1 0; rw [hd3, zero_add] at this; linear_combination this
          have ha1 : α 1 = 0 := by
            have : α 1 + v * α 3 + u * α 5 = 0 := congrFun hA1 3; rw [hd3, hd5] at this; linear_combination this
          have ha2 : α 2 = -(v * α 4) := by
            have : α 2 + v * α 4 + w * α 5 = 0 := congrFun hA1 4; rw [hd5, hw0] at this; linear_combination this
          have hd4 : α 4 ≠ 0 := fun h4 => hα (funext fun i => by
            fin_cases i
            · change α 0 = 0; rw [ha0, h4, mul_zero, neg_zero]
            · exact ha1
            · change α 2 = 0; rw [ha2, h4, mul_zero, neg_zero]
            · exact hd3
            · exact h4
            · exact hd5)
          have hβ4 : β 4 = 0 := (mul_eq_zero.mp (hsq 4)).resolve_left hd4
          have h03 := hβ_eq_of_ne 0 3 hA0_ne hA3_ne
          have e0 : β 0 + u * (β 3 + β 4) = u * β 3 := congrFun h03 0
          have e1 : β 1 + w * β 3 + u * β 5 = u * β 4 := congrFun h03 1
          have e2 : β 2 + w * (β 4 + β 5) = β 0 + w * (β 3 + β 4) := congrFun h03 2
          have e3 : v * β 3 = u * β 5 := congrFun h03 3
          rw [hβ4] at e0
          rw [hw0, hβ4] at e1 e2
          have hb0 : β 0 = 0 := by linear_combination e0
          have hb2 : β 2 = 0 := by linear_combination e2 + hb0
          have hb1 : β 1 = -(u * β 5) := by linear_combination e1
          let t := β 3 / u
          have ht_ne : t ≠ 0 := by
            intro ht0
            have hb3 : β 3 = 0 := by
              have : β 3 / u = 0 := ht0
              exact (div_eq_zero_iff.mp this).resolve_right hu
            have hb5 : β 5 = 0 := (mul_eq_zero.mp (by rw [hb3, mul_zero] at e3; exact e3.symm)).resolve_left hu
            have hb1' : β 1 = 0 := by rw [hb1, hb5, mul_zero, neg_zero]
            exact hβ_ne (funext fun i => by fin_cases i <;> assumption)
          refine ⟨t, ht_ne, funext fun i => ?_⟩
          have hb3 : β 3 = t * u := by dsimp only [t]; rw [div_mul_cancel₀ _ hu]
          have hb5 : β 5 = t * v := by
            have : u * (β 5 - t * v) = 0 := by linear_combination -e3 + v * hb3
            exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hu)
          fin_cases i
          · change β 0 = t * -(u * w); rw [hb0, hw0]; ring
          · change β 1 = t * -(u * v); rw [hb1, hb5]; ring
          · change β 2 = t * -(v * w); rw [hb2, hw0]; ring
          · change β 3 = t * u; exact hb3
          · change β 4 = t * w; rw [hβ4, hw0, mul_zero]
          · change β 5 = t * v; exact hb5
        · -- `V₂(A) = 0`, `V₃(A) ≠ 0`, `w = 0`: `β(V₁) = β(V₃) = β(V₄)`!
          have h02 := hβ_eq_of_ne 0 2 hA0_ne hA2
          have h23 := hβ_eq_of_ne 2 3 hA2 hA3_ne
          have e23_1 : β 0 + w * β 3 + u * β 4 = u * β 4 := congrFun h23 1
          have e23_3 : β 1 + v * β 3 + u * β 5 = u * β 5 := congrFun h23 3
          have e02_0 : β 0 + u * (β 3 + β 4) = u * β 3 := congrFun h02 0
          have e02_1 : β 1 + w * β 3 + u * β 5 = β 0 + w * β 3 + u * β 4 := congrFun h02 1
          have e02_2 : β 2 + w * (β 4 + β 5) = w * β 4 := congrFun h02 2
          rw [hw0] at e23_1 e02_1 e02_2
          have hb0 : β 0 = 0 := by linear_combination e23_1
          have hb4 : β 4 = 0 := (mul_eq_zero.mp (by linear_combination e02_0 - hb0)).resolve_left hu
          have hb2 : β 2 = 0 := by linear_combination e02_2
          have hb1 : β 1 = -(v * β 3) := by linear_combination e23_3
          have he3 : v * β 3 = u * β 5 := by linear_combination -e02_1 - hb0 - u * hb4 + hb1
          let t := β 3 / u
          have hb3 : β 3 = t * u := by dsimp only [t]; rw [div_mul_cancel₀ _ hu]
          have hb5 : β 5 = t * v := by
            have : u * (β 5 - t * v) = 0 := by linear_combination -he3 + v * hb3
            exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hu)
          have ht_ne : t ≠ 0 := by
            intro ht0
            rw [ht0, zero_mul] at hb3 hb5
            have hb1' : β 1 = 0 := by rw [hb1, hb3, mul_zero, neg_zero]
            exact hβ_ne (funext fun i => by fin_cases i <;> assumption)
          refine ⟨t, ht_ne, funext fun i => ?_⟩
          fin_cases i
          · change β 0 = t * -(u * w); rw [hb0, hw0]; ring
          · change β 1 = t * -(u * v); rw [hb1, hb3]; ring
          · change β 2 = t * -(v * w); rw [hb2, hw0]; ring
          · change β 3 = t * u; exact hb3
          · change β 4 = t * w; rw [hb4, hw0, mul_zero]
          · change β 5 = t * v; exact hb5
      · by_cases hA2 : pullLin6 u w v 2 α = 0
        · -- `V₂(A) ≠ 0`, `V₃(A) = 0` ⇒ `w = 0`, `β(V₁) = β(V₂) = β(V₄)`!
          have hw0 : w = 0 := by
            by_contra hw
            have c0 : u * α 3 = 0 := congrFun hA2 0
            have c1 : α 0 + w * α 3 + u * α 4 = 0 := congrFun hA2 1
            have c2 : w * α 4 = 0 := congrFun hA2 2
            have c3 : α 1 + v * α 3 + u * α 5 = 0 := congrFun hA2 3
            have c4 : w * α 5 = 0 := congrFun hA2 4
            have c5 : α 2 + v * (α 4 + α 5) = 0 := congrFun hA2 5
            have hd3 : α 3 = 0 := (mul_eq_zero.mp c0).resolve_left hu
            have hd4 : α 4 = 0 := (mul_eq_zero.mp c2).resolve_left hw
            have hd5 : α 5 = 0 := (mul_eq_zero.mp c4).resolve_left hw
            have hd0 : α 0 = 0 := by rw [hd3, hd4] at c1; linear_combination c1
            have hd1 : α 1 = 0 := by rw [hd3, hd5] at c3; linear_combination c3
            have hd2 : α 2 = 0 := by rw [hd4, hd5] at c5; linear_combination c5
            exact hα (funext fun i => by fin_cases i <;> assumption)
          have h01 := hβ_eq_of_ne 0 1 hA0_ne hA1
          have h03 := hβ_eq_of_ne 0 3 hA0_ne hA3_ne
          have e01_1 : β 1 + w * β 3 + u * β 5 = w * β 3 := congrFun h01 1
          have e01_2 : β 2 + w * (β 4 + β 5) = w * β 4 := congrFun h01 2
          have e01_4 : v * β 4 = β 2 + v * β 4 + w * β 5 := congrFun h01 4
          have e03_0 : β 0 + u * (β 3 + β 4) = u * β 3 := congrFun h03 0
          have e03_1 : β 1 + w * β 3 + u * β 5 = u * β 4 := congrFun h03 1
          have e03_3 : v * β 3 = u * β 5 := congrFun h03 3
          rw [hw0] at e01_1 e01_2 e01_4 e03_1
          have hb1 : β 1 = -(u * β 5) := by linear_combination e01_1
          have hb2 : β 2 = 0 := by linear_combination e01_2
          have hb4 : β 4 = 0 := (mul_eq_zero.mp (by linear_combination -e03_1 + e01_1)).resolve_left hu
          have hb0 : β 0 = 0 := by linear_combination e03_0 - u * hb4
          let t := β 3 / u
          have hb3 : β 3 = t * u := by dsimp only [t]; rw [div_mul_cancel₀ _ hu]
          have hb5 : β 5 = t * v := by
            have : u * (β 5 - t * v) = 0 := by linear_combination -e03_3 + v * hb3
            exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hu)
          have ht_ne : t ≠ 0 := by
            intro ht0
            rw [ht0, zero_mul] at hb3 hb5
            have hb1' : β 1 = 0 := by rw [hb1, hb5, mul_zero, neg_zero]
            exact hβ_ne (funext fun i => by fin_cases i <;> assumption)
          refine ⟨t, ht_ne, funext fun i => ?_⟩
          fin_cases i
          · change β 0 = t * -(u * w); rw [hb0, hw0]; ring
          · change β 1 = t * -(u * v); rw [hb1, hb5]; ring
          · change β 2 = t * -(v * w); rw [hb2, hw0]; ring
          · change β 3 = t * u; exact hb3
          · change β 4 = t * w; rw [hb4, hw0, mul_zero]
          · change β 5 = t * v; exact hb5
        · -- All four pullbacks of `A` are nonzero: Lemma 13.1(i)!
          obtain ⟨t, ht⟩ := pure_linear_invariant hu hv
            (hβ_eq_of_ne 0 1 hA0_ne hA1) (hβ_eq_of_ne 0 2 hA0_ne hA2) (hβ_eq_of_ne 0 3 hA0_ne hA3_ne)
          exact ⟨t, fun ht0 => hβ_ne (by rw [ht, ht0, zero_smul]), ht⟩
    -- Now `β = t • pureL u w v` (`t ≠ 0`). Squarefreeness `α i * β i = 0` + `c12 = c23 = 0` + `A(τ) = 0` ⇒ `α = 0`!
    obtain ⟨t, ht_ne, hβ_eq⟩ := hβ_L
    obtain ⟨hsq, hc12_eq, _, hc23_eq⟩ := eval_quadForm15_mul_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hD
    have hβ_val : β 0 = -(t * u * w) ∧ β 1 = -(t * u * v) ∧ β 2 = -(t * v * w) ∧
        β 3 = t * u ∧ β 4 = t * w ∧ β 5 = t * v := by
      have h0 := congrFun hβ_eq 0; have h1 := congrFun hβ_eq 1; have h2 := congrFun hβ_eq 2
      have h3 := congrFun hβ_eq 3; have h4 := congrFun hβ_eq 4; have h5 := congrFun hβ_eq 5
      simp only [Pi.smul_apply, smul_eq_mul, pureL, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at h0 h1 h2 h3 h4 h5
      exact ⟨by linear_combination h0, by linear_combination h1, by linear_combination h2,
        by linear_combination h3, by linear_combination h4, by linear_combination h5⟩
    have hα1 : α 1 = 0 := (mul_eq_zero.mp (by have h := hsq 1; rwa [hβ_val.2.1] at h)).resolve_right
      (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ht_ne hu) hv))
    have hα3 : α 3 = 0 := (mul_eq_zero.mp (by have h := hsq 3; rwa [hβ_val.2.2.2.1] at h)).resolve_right
      (mul_ne_zero ht_ne hu)
    have hα5 : α 5 = 0 := (mul_eq_zero.mp (by have h := hsq 5; rwa [hβ_val.2.2.2.2.2] at h)).resolve_right
      (mul_ne_zero ht_ne hv)
    -- `c12 = α 0 * β 1 + α 1 * β 0 = 0` ⇒ `α 0 * (-(t u v)) = 0` ⇒ `α 0 = 0`!
    have hα0 : α 0 = 0 := by
      rw [hc12, hα1, zero_mul, add_zero, hβ_val.2.1] at hc12_eq
      exact (mul_eq_zero.mp hc12_eq.symm).resolve_right (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ht_ne hu) hv))
    -- `c23 = α 1 * β 2 + α 2 * β 1 = 0` ⇒ `α 2 * (-(t u v)) = 0` ⇒ `α 2 = 0`!
    have hα2 : α 2 = 0 := by
      rw [hc23, hα1, zero_mul, zero_add, hβ_val.2.1] at hc23_eq
      exact (mul_eq_zero.mp hc23_eq.symm).resolve_right (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ht_ne hu) hv))
    have hα4 : α 4 = 0 := by linear_combination hAtau - hα0 - hα1 - hα2 - hα3 - hα5
    exact hα (funext fun i => by fin_cases i <;> assumption)
  · exact pure_quad_obstruction_nondiv hsum hu hv hα h2 hc12 hc13 hc23 hAtau
      hm1_sum hm2_sum hm3_sum hpol3 hpol4 hpol5 hcr hdvd

end Lemma132

/-! ## Section 3: Theorem 13.3 — Actual-rule bridge for pure-level-2 simple / `C₁ = 0, A₁ ≠ 0` -/

section Theorem133

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L]

/-- Drop the base coordinate `0` of a `Fin 7` polynomial to get a `Fin 6` polynomial. -/
def drop0 : MvPolynomial (Fin 7) L →ₐ[L] MvPolynomial (Fin 6) L :=
  aeval (Fin.cases (0 : MvPolynomial (Fin 6) L) X)

/-- Right-coordinate scaling `(Y₁, Y₂, Y₃, κ₂ Y₄, κ₂ Y₅, κ₂ Y₆)` from §13.3. -/
def scaleRight6 (κ₂ : L) : Fin 6 → MvPolynomial (Fin 6) L :=
  ![X 0, X 1, X 2, C κ₂ * X 3, C κ₂ * X 4, C κ₂ * X 5]

private lemma vec6_entries {α : Type*} (a0 a1 a2 a3 a4 a5 : α) :
    (![a0, a1, a2, a3, a4, a5] : Fin 6 → α) 0 = a0 ∧
    (![a0, a1, a2, a3, a4, a5] : Fin 6 → α) 1 = a1 ∧
    (![a0, a1, a2, a3, a4, a5] : Fin 6 → α) 2 = a2 ∧
    (![a0, a1, a2, a3, a4, a5] : Fin 6 → α) 3 = a3 ∧
    (![a0, a1, a2, a3, a4, a5] : Fin 6 → α) 4 = a4 ∧
    (![a0, a1, a2, a3, a4, a5] : Fin 6 → α) 5 = a5 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma scaleRight6_entries (κ₂ : L) :
    scaleRight6 κ₂ 0 = X 0 ∧ scaleRight6 κ₂ 1 = X 1 ∧ scaleRight6 κ₂ 2 = X 2 ∧
    scaleRight6 κ₂ 3 = C κ₂ * X 3 ∧ scaleRight6 κ₂ 4 = C κ₂ * X 4 ∧ scaleRight6 κ₂ 5 = C κ₂ * X 5 :=
  vec6_entries _ _ _ _ _ _

theorem aeval_pureV_scaleRight6 {g4 g5 g6 κ₂ : L} (hκ₂ : κ₂ ≠ 0) (j : Fin 4)
    (F : MvPolynomial (Fin 6) L) :
    aeval (pureV (g4 / κ₂) (g5 / κ₂) (g6 / κ₂) j) (aeval (scaleRight6 κ₂) F) =
      aeval (pureV g4 g5 g6 j) F := by
  rw [aeval_aeval_eq]
  have hdiv : ∀ c : L, C κ₂ * C (c / κ₂) = (C c : MvPolynomial (Fin 6) L) := fun c => by
    rw [← map_mul, mul_div_cancel₀ c hκ₂]
  have hlin : ∀ (a b c : Fin 6),
      C κ₂ * (C (g4 / κ₂) * X a + C (g5 / κ₂) * X b + C (g6 / κ₂) * X c) =
      C g4 * X a + C g5 * X b + C g6 * X c := fun a b c => by
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, hdiv, hdiv, hdiv]
  have hse := scaleRight6_entries (L := L) κ₂
  have hsc : ∀ (f : Fin 6 → MvPolynomial (Fin 6) L),
      aeval f (scaleRight6 κ₂ 0) = f 0 ∧ aeval f (scaleRight6 κ₂ 1) = f 1 ∧
      aeval f (scaleRight6 κ₂ 2) = f 2 ∧ aeval f (scaleRight6 κ₂ 3) = C κ₂ * f 3 ∧
      aeval f (scaleRight6 κ₂ 4) = C κ₂ * f 4 ∧ aeval f (scaleRight6 κ₂ 5) = C κ₂ * f 5 := fun f =>
    ⟨by rw [hse.1, aeval_X], by rw [hse.2.1, aeval_X], by rw [hse.2.2.1, aeval_X],
      by rw [hse.2.2.2.1, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq],
      by rw [hse.2.2.2.2.1, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq],
      by rw [hse.2.2.2.2.2, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq]⟩
  have hfin4 : ∀ P : Fin 4 → Prop, P 0 → P 1 → P 2 → P 3 → ∀ k, P k := fun P h0 h1 h2 h3 k => by
    fin_cases k <;> assumption
  have hfin6 : ∀ P : Fin 6 → Prop, P 0 → P 1 → P 2 → P 3 → P 4 → P 5 → ∀ i, P i :=
    fun P h0 h1 h2 h3 h4 h5 i => by fin_cases i <;> assumption
  have hentry : ∀ (k : Fin 4) (i : Fin 6),
      aeval (pureV (g4 / κ₂) (g5 / κ₂) (g6 / κ₂) k) (scaleRight6 κ₂ i) = pureV g4 g5 g6 k i := by
    apply hfin4
    · have hs := hsc (pureV (g4 / κ₂) (g5 / κ₂) (g6 / κ₂) 0)
      have he1 := vec6_entries (X 0 : MvPolynomial (Fin 6) L) (X 1) (X 2)
        (C (g4 / κ₂) * X 0 + C (g5 / κ₂) * X 1 + C (g6 / κ₂) * X 3)
        (C (g4 / κ₂) * X 0 + C (g5 / κ₂) * X 2 + C (g6 / κ₂) * X 4)
        (C (g4 / κ₂) * X 1 + C (g5 / κ₂) * X 2 + C (g6 / κ₂) * X 5)
      have he2 := vec6_entries (X 0 : MvPolynomial (Fin 6) L) (X 1) (X 2)
        (C g4 * X 0 + C g5 * X 1 + C g6 * X 3)
        (C g4 * X 0 + C g5 * X 2 + C g6 * X 4)
        (C g4 * X 1 + C g5 * X 2 + C g6 * X 5)
      exact hfin6 _
        (by rw [hs.1, pureV_val_0, pureV_val_0, he1.1, he2.1])
        (by rw [hs.2.1, pureV_val_0, pureV_val_0, he1.2.1, he2.2.1])
        (by rw [hs.2.2.1, pureV_val_0, pureV_val_0, he1.2.2.1, he2.2.2.1])
        (by rw [hs.2.2.2.1, pureV_val_0, pureV_val_0, he1.2.2.2.1, he2.2.2.2.1]; exact hlin 0 1 3)
        (by rw [hs.2.2.2.2.1, pureV_val_0, pureV_val_0, he1.2.2.2.2.1, he2.2.2.2.2.1]; exact hlin 0 2 4)
        (by rw [hs.2.2.2.2.2, pureV_val_0, pureV_val_0, he1.2.2.2.2.2, he2.2.2.2.2.2]; exact hlin 1 2 5)
    · have hs := hsc (pureV (g4 / κ₂) (g5 / κ₂) (g6 / κ₂) 1)
      have he1 := vec6_entries (X 0 : MvPolynomial (Fin 6) L) (X 3) (X 4)
        (C (g4 / κ₂) * X 0 + C (g5 / κ₂) * X 1 + C (g6 / κ₂) * X 3)
        (C (g4 / κ₂) * X 0 + C (g5 / κ₂) * X 2 + C (g6 / κ₂) * X 4)
        (C (g4 / κ₂) * X 3 + C (g5 / κ₂) * X 4 + C (g6 / κ₂) * X 5)
      have he2 := vec6_entries (X 0 : MvPolynomial (Fin 6) L) (X 3) (X 4)
        (C g4 * X 0 + C g5 * X 1 + C g6 * X 3)
        (C g4 * X 0 + C g5 * X 2 + C g6 * X 4)
        (C g4 * X 3 + C g5 * X 4 + C g6 * X 5)
      exact hfin6 _
        (by rw [hs.1, pureV_val_1, pureV_val_1, he1.1, he2.1])
        (by rw [hs.2.1, pureV_val_1, pureV_val_1, he1.2.1, he2.2.1])
        (by rw [hs.2.2.1, pureV_val_1, pureV_val_1, he1.2.2.1, he2.2.2.1])
        (by rw [hs.2.2.2.1, pureV_val_1, pureV_val_1, he1.2.2.2.1, he2.2.2.2.1]; exact hlin 0 1 3)
        (by rw [hs.2.2.2.2.1, pureV_val_1, pureV_val_1, he1.2.2.2.2.1, he2.2.2.2.2.1]; exact hlin 0 2 4)
        (by rw [hs.2.2.2.2.2, pureV_val_1, pureV_val_1, he1.2.2.2.2.2, he2.2.2.2.2.2]; exact hlin 3 4 5)
    · have hs := hsc (pureV (g4 / κ₂) (g5 / κ₂) (g6 / κ₂) 2)
      have he1 := vec6_entries (X 1 : MvPolynomial (Fin 6) L) (X 3) (X 5)
        (C (g4 / κ₂) * X 0 + C (g5 / κ₂) * X 1 + C (g6 / κ₂) * X 3)
        (C (g4 / κ₂) * X 1 + C (g5 / κ₂) * X 2 + C (g6 / κ₂) * X 5)
        (C (g4 / κ₂) * X 3 + C (g5 / κ₂) * X 4 + C (g6 / κ₂) * X 5)
      have he2 := vec6_entries (X 1 : MvPolynomial (Fin 6) L) (X 3) (X 5)
        (C g4 * X 0 + C g5 * X 1 + C g6 * X 3)
        (C g4 * X 1 + C g5 * X 2 + C g6 * X 5)
        (C g4 * X 3 + C g5 * X 4 + C g6 * X 5)
      exact hfin6 _
        (by rw [hs.1, pureV_val_2, pureV_val_2, he1.1, he2.1])
        (by rw [hs.2.1, pureV_val_2, pureV_val_2, he1.2.1, he2.2.1])
        (by rw [hs.2.2.1, pureV_val_2, pureV_val_2, he1.2.2.1, he2.2.2.1])
        (by rw [hs.2.2.2.1, pureV_val_2, pureV_val_2, he1.2.2.2.1, he2.2.2.2.1]; exact hlin 0 1 3)
        (by rw [hs.2.2.2.2.1, pureV_val_2, pureV_val_2, he1.2.2.2.2.1, he2.2.2.2.2.1]; exact hlin 1 2 5)
        (by rw [hs.2.2.2.2.2, pureV_val_2, pureV_val_2, he1.2.2.2.2.2, he2.2.2.2.2.2]; exact hlin 3 4 5)
    · have hs := hsc (pureV (g4 / κ₂) (g5 / κ₂) (g6 / κ₂) 3)
      have he1 := vec6_entries (X 2 : MvPolynomial (Fin 6) L) (X 4) (X 5)
        (C (g4 / κ₂) * X 0 + C (g5 / κ₂) * X 2 + C (g6 / κ₂) * X 4)
        (C (g4 / κ₂) * X 1 + C (g5 / κ₂) * X 2 + C (g6 / κ₂) * X 5)
        (C (g4 / κ₂) * X 3 + C (g5 / κ₂) * X 4 + C (g6 / κ₂) * X 5)
      have he2 := vec6_entries (X 2 : MvPolynomial (Fin 6) L) (X 4) (X 5)
        (C g4 * X 0 + C g5 * X 2 + C g6 * X 4)
        (C g4 * X 1 + C g5 * X 2 + C g6 * X 5)
        (C g4 * X 3 + C g5 * X 4 + C g6 * X 5)
      exact hfin6 _
        (by rw [hs.1, pureV_val_3, pureV_val_3, he1.1, he2.1])
        (by rw [hs.2.1, pureV_val_3, pureV_val_3, he1.2.1, he2.2.1])
        (by rw [hs.2.2.1, pureV_val_3, pureV_val_3, he1.2.2.1, he2.2.2.1])
        (by rw [hs.2.2.2.1, pureV_val_3, pureV_val_3, he1.2.2.2.1, he2.2.2.2.1]; exact hlin 0 2 4)
        (by rw [hs.2.2.2.2.1, pureV_val_3, pureV_val_3, he1.2.2.2.2.1, he2.2.2.2.2.1]; exact hlin 1 2 5)
        (by rw [hs.2.2.2.2.2, pureV_val_3, pureV_val_3, he1.2.2.2.2.2, he2.2.2.2.2.2]; exact hlin 3 4 5)
  have hfn : (fun i => aeval (pureV (g4 / κ₂) (g5 / κ₂) (g6 / κ₂) j) (scaleRight6 κ₂ i)) =
      pureV g4 g5 g6 j := funext (hentry j)
  rw [hfn]

/-- `drop0` of a polynomial with `degreeOf 0 = 0` recovers the polynomial under `rename Fin.succ`. -/
theorem rename_succ_drop0 {P : MvPolynomial (Fin 7) L} (h0 : P.degreeOf 0 = 0) :
    rename Fin.succ (drop0 P) = P := by
  have hcomp : ∀ Q : MvPolynomial (Fin 7) L,
      rename Fin.succ (drop0 Q) = aeval (fun i : Fin 7 => if i = 0 then (0 : MvPolynomial (Fin 7) L) else X i) Q := fun Q => by
    induction Q using MvPolynomial.induction_on with
    | C c => simp [drop0]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | mul_X a i ha =>
      rw [map_mul, map_mul, map_mul, ha, drop0, aeval_X, aeval_X]
      congr 1
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
      · simp
      · simp
  rw [hcomp P]
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have hd0 : d 0 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 0 hd).trans h0.le)
  have hprod : (∏ i : Fin 7, (if i = 0 then (0 : MvPolynomial (Fin 7) L) else X i) ^ d i) =
      ∏ i : Fin 7, (X i : MvPolynomial (Fin 7) L) ^ d i := by
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i = 0
    · subst hi; rw [hd0, pow_zero, pow_zero]
    · simp [hi]
  rw [hprod, ← Finsupp.prod_fintype _ _ (fun _ => pow_zero _), ← monomial_eq]

/-- Any homogeneous degree-1 polynomial in `Fin 6` equals `linForm6` of its single-variable coefficients. -/
theorem homog1_eq_linForm6 {F : MvPolynomial (Fin 6) L} (hF : F.IsHomogeneous 1) :
    F = linForm6 (fun i => F.coeff (Finsupp.single i 1)) := by
  ext m
  by_cases hm : m ∈ F.support
  · have hsum : m.sum (fun _ k => k) = 1 := by
      simpa [Finsupp.weight_apply, smul_eq_mul, mul_one] using hF (mem_support_iff.mp hm)
    have hsum_fin : ∑ i : Fin 6, m i = 1 := by
      rw [← Finsupp.sum_fintype m (fun _ k => k) (fun _ => rfl)]; exact hsum
    have hex : ∃ i : Fin 6, m = Finsupp.single i 1 := by
      have hpos : ∃ i : Fin 6, 0 < m i := by
        by_contra h; push Not at h
        have h0 : ∀ i : Fin 6, m i = 0 := fun i => Nat.eq_zero_of_le_zero (h i)
        simp [h0] at hsum_fin
      obtain ⟨i, hi⟩ := hpos
      refine ⟨i, ?_⟩
      ext j
      by_cases hj : j = i
      · subst hj
        have hle : m j ≤ ∑ k : Fin 6, m k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        simp [Finsupp.single_eq_same]; omega
      · have hle : m i + m j ≤ ∑ k : Fin 6, m k := by
          have := Finset.add_le_sum (s := Finset.univ) (f := fun k => m k) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ i) (Finset.mem_univ j) (Ne.symm hj)
          exact this
        simp [Finsupp.single_apply, hj]; omega
    obtain ⟨i, rfl⟩ := hex
    simp only [linForm6, coeff_sum, coeff_C_mul, coeff_X]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : Finsupp.single j 1 ≠ Finsupp.single i 1 := fun heq =>
        hji ((Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)).mp heq)
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · have hm0 : F.coeff m = 0 := notMem_support_iff.mp hm
    rw [hm0]
    symm
    simp only [linForm6, coeff_sum, coeff_C_mul, coeff_X]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hmi : Finsupp.single i 1 = m
    · rw [hmi, hm0, zero_mul]
    · simp [hmi]

/-- Any squarefree homogeneous degree-2 polynomial in `Fin 6` equals `quadForm15` of its pair coefficients. -/
theorem homog2_sqfree_eq_quadForm15 {F : MvPolynomial (Fin 6) L}
    (hF : F.IsHomogeneous 2) (hsq : ∀ i : Fin 6, F.degreeOf i ≤ 1) :
    let c (i j : Fin 6) : L := F.coeff (Finsupp.single i 1 + Finsupp.single j 1)
    F = quadForm15 (c 0 1) (c 0 2) (c 1 2)
      (c 0 3) (c 0 4) (c 0 5) (c 1 3) (c 1 4) (c 1 5) (c 2 3) (c 2 4) (c 2 5)
      (c 3 4) (c 3 5) (c 4 5) := by
  intro c
  have hcoeff_add : ∀ (p q : MvPolynomial (Fin 6) L) (m : Fin 6 →₀ ℕ),
      (p + q).coeff m = p.coeff m + q.coeff m := fun p q m => by
    simpa using DFunLike.congr_fun (AddMonoidAlgebra.coeff_add p q) m
  have hcoeff_pair : ∀ (a b i j : Fin 6), a < b → i < j →
      ((C (c a b) * X a * X b : MvPolynomial (Fin 6) L)).coeff (Finsupp.single i 1 + Finsupp.single j 1) =
        if a = i ∧ b = j then c a b else 0 := by
    intro a b i j hab hij
    rw [mul_assoc, coeff_C_mul]
    have : (X a * X b : MvPolynomial (Fin 6) L) = monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 := by
      rw [X, X, monomial_mul_monomial, one_mul]
    rw [this, coeff_monomial]
    by_cases heq : Finsupp.single a 1 + Finsupp.single b 1 = Finsupp.single i 1 + Finsupp.single j 1
    · have hpair : a = i ∧ b = j := by
        have ha : (Finsupp.single a 1 + Finsupp.single b 1 : Fin 6 →₀ ℕ) a = 1 := by
          simp [ne_of_lt hab]
        rw [heq] at ha
        have hai_or_aj : a = i ∨ a = j := by
          by_contra h; push Not at h
          simp [h.1, h.2] at ha
        have hb : (Finsupp.single a 1 + Finsupp.single b 1 : Fin 6 →₀ ℕ) b = 1 := by
          simp [ne_of_gt hab]
        rw [heq] at hb
        have hbi_or_bj : b = i ∨ b = j := by
          by_contra h; push Not at h
          simp [h.1, h.2] at hb
        rcases hai_or_aj with rfl | rfl <;> rcases hbi_or_bj with rfl | rfl
        · exact absurd rfl (ne_of_lt hab)
        · exact ⟨rfl, rfl⟩
        · exact absurd (lt_trans hab hij) (lt_irrefl _)
        · exact absurd rfl (ne_of_lt hab)
      simp [heq, hpair]
    · have hnot : ¬ (a = i ∧ b = j) := fun ⟨h1, h2⟩ => heq (by rw [h1, h2])
      simp [heq, hnot]
  ext m
  by_cases hpair : ∃ i j : Fin 6, i < j ∧ m = Finsupp.single i 1 + Finsupp.single j 1
  · obtain ⟨i, j, hij, rfl⟩ := hpair
    simp only [quadForm15, hcoeff_add]
    rw [hcoeff_pair 0 1 i j (by decide) hij, hcoeff_pair 0 2 i j (by decide) hij,
      hcoeff_pair 1 2 i j (by decide) hij, hcoeff_pair 0 3 i j (by decide) hij,
      hcoeff_pair 0 4 i j (by decide) hij, hcoeff_pair 0 5 i j (by decide) hij,
      hcoeff_pair 1 3 i j (by decide) hij, hcoeff_pair 1 4 i j (by decide) hij,
      hcoeff_pair 1 5 i j (by decide) hij, hcoeff_pair 2 3 i j (by decide) hij,
      hcoeff_pair 2 4 i j (by decide) hij, hcoeff_pair 2 5 i j (by decide) hij,
      hcoeff_pair 3 4 i j (by decide) hij, hcoeff_pair 3 5 i j (by decide) hij,
      hcoeff_pair 4 5 i j (by decide) hij]
    fin_cases i <;> fin_cases j <;> simp_all [c]
  · have hmF : F.coeff m = 0 := by
      by_contra hne
      have hms : m ∈ F.support := mem_support_iff.mpr hne
      have hsum : ∑ i : Fin 6, m i = 2 := by
        rw [← Finsupp.sum_fintype m (fun _ k => k) (fun _ => rfl)]
        simpa [Finsupp.weight_apply, smul_eq_mul, mul_one] using hF hne
      have hle1 : ∀ i : Fin 6, m i ≤ 1 := fun i => (le_degreeOf_of_mem_support i hms).trans (hsq i)
      -- Count how many `i` have `m i = 1`: must be exactly 2, giving `i < j` with `m = single i 1 + single j 1`!
      have hpos1 : ∃ i : Fin 6, m i = 1 := by
        by_contra h; push Not at h
        have h0 : ∀ i : Fin 6, m i = 0 := fun i => by have := hle1 i; have := h i; omega
        simp [h0] at hsum
      obtain ⟨i, hi⟩ := hpos1
      have hpos2 : ∃ j : Fin 6, j ≠ i ∧ m j = 1 := by
        by_contra h; push Not at h
        have h0 : ∀ j : Fin 6, j ≠ i → m j = 0 := fun j hj => by have := hle1 j; have := h j hj; omega
        have h1 : ∑ k : Fin 6, m k = m i := Finset.sum_eq_single i (fun k _ hk => h0 k hk) (fun hm => absurd (Finset.mem_univ _) hm)
        omega
      obtain ⟨j, hji, hj⟩ := hpos2
      have hother : ∀ k : Fin 6, k ≠ i → k ≠ j → m k = 0 := by
        intro k hki hkj
        by_contra hk0
        have hk1 : m k = 1 := by have := hle1 k; omega
        have h3 : m i + m j + m k ≤ ∑ r : Fin 6, m r := by
          have hs : ({i, j, k} : Finset (Fin 6)) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset (f := fun r => m r) hs
          have hsum3 : ∑ r ∈ ({i, j, k} : Finset (Fin 6)), m r = m i + m j + m k := by
            rw [Finset.sum_insert (by simp [hji.symm, hki.symm]),
                Finset.sum_insert (by simp [hkj.symm]), Finset.sum_singleton]; ring
          linarith
        omega
      have hm_eq : m = Finsupp.single i 1 + Finsupp.single j 1 := by
        ext k
        by_cases hki : k = i
        · subst hki; simp [hji, hi]
        · by_cases hkj : k = j
          · subst hkj; simp [hji.symm, hj]
          · simp [Ne.symm hki, Ne.symm hkj, hother k hki hkj]
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · exact hpair ⟨j, i, hlt, by rw [hm_eq, add_comm]⟩
      · exact hpair ⟨i, j, hgt, hm_eq⟩
    rw [hmF]
    symm
    have hcoeff_zero : ∀ (a b : Fin 6), a < b →
        ((C (c a b) * X a * X b : MvPolynomial (Fin 6) L)).coeff m = 0 := by
      intro a b hab
      rw [mul_assoc, coeff_C_mul]
      have : (X a * X b : MvPolynomial (Fin 6) L) = monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 := by
        rw [X, X, monomial_mul_monomial, one_mul]
      rw [this, coeff_monomial]
      have hne : Finsupp.single a 1 + Finsupp.single b 1 ≠ m := fun heq =>
        hpair ⟨a, b, hab, heq.symm⟩
      simp [hne]
    simp only [quadForm15, hcoeff_add]
    rw [hcoeff_zero 0 1 (by decide), hcoeff_zero 0 2 (by decide), hcoeff_zero 1 2 (by decide),
      hcoeff_zero 0 3 (by decide), hcoeff_zero 0 4 (by decide), hcoeff_zero 0 5 (by decide),
      hcoeff_zero 1 3 (by decide), hcoeff_zero 1 4 (by decide), hcoeff_zero 1 5 (by decide),
      hcoeff_zero 2 3 (by decide), hcoeff_zero 2 4 (by decide), hcoeff_zero 2 5 (by decide),
      hcoeff_zero 3 4 (by decide), hcoeff_zero 3 5 (by decide), hcoeff_zero 4 5 (by decide)]
    simp

private lemma scaleRight6_homog2_sqfree (s κ₂ : L) {F : MvPolynomial (Fin 6) L}
    (hF : F.IsHomogeneous 2) (hsq : ∀ i : Fin 6, F.degreeOf i ≤ 1) :
    (C s * aeval (scaleRight6 κ₂) F).IsHomogeneous 2 ∧
    (∀ i : Fin 6, (C s * aeval (scaleRight6 κ₂) F).degreeOf i ≤ 1) := by
  have hsc : ∀ i : Fin 6, ∃ r : L, scaleRight6 κ₂ i = C r * X i := fun i => by
    match i with
    | 0 | 1 | 2 => exact ⟨1, by simp [scaleRight6]⟩
    | 3 | 4 | 5 => exact ⟨κ₂, by simp [scaleRight6]⟩
  have hterm_eq : ∀ (a b : Fin 6) (c : L), ∃ d : L,
      C s * aeval (scaleRight6 κ₂) (C c * X a * X b) = C d * (X a * X b) := fun a b c => by
    obtain ⟨sa, hsa⟩ := hsc a; obtain ⟨sb, hsb⟩ := hsc b
    refine ⟨s * c * sa * sb, ?_⟩
    simp only [map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq, hsa, hsb]; ring
  have h2 := homog2_sqfree_eq_quadForm15 hF hsq
  constructor
  · have hterm : ∀ (a b : Fin 6) (c : L),
        (C s * aeval (scaleRight6 κ₂) (C c * X a * X b)).IsHomogeneous 2 := fun a b c => by
      obtain ⟨d, hd⟩ := hterm_eq a b c
      rw [hd, show (2 : ℕ) = 0 + (1 + 1) from rfl]
      exact (isHomogeneous_C (Fin 6) d).mul ((isHomogeneous_X L a).mul (isHomogeneous_X L b))
    rw [h2]; simp only [quadForm15, map_add, mul_add]
    repeat' apply IsHomogeneous.add
    all_goals exact hterm _ _ _
  · intro i
    have hterm : ∀ (a b : Fin 6) (c : L), a < b →
        (C s * aeval (scaleRight6 κ₂) (C c * X a * X b)).degreeOf i ≤ 1 := fun a b c hab => by
      obtain ⟨d, hd⟩ := hterm_eq a b c
      rw [hd]
      refine le_trans (degreeOf_mul_le _ _ _) ?_
      rw [degreeOf_C, zero_add]
      refine le_trans (degreeOf_mul_le _ _ _) ?_
      rw [degreeOf_X, degreeOf_X]
      by_cases ha : a = i <;> by_cases hb : b = i
      · subst ha; exact absurd hb (ne_of_gt hab)
      · simp [ha, Ne.symm hb]
      · simp [Ne.symm ha, hb]
      · simp [Ne.symm ha, Ne.symm hb]
    have hadd : ∀ P Q : MvPolynomial (Fin 6) L, P.degreeOf i ≤ 1 → Q.degreeOf i ≤ 1 →
        (P + Q).degreeOf i ≤ 1 := fun P Q hP hQ => le_trans (degreeOf_add_le i P Q) (max_le hP hQ)
    rw [h2]; simp only [quadForm15, map_add, mul_add]
    exact hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _
      (hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _
        (hterm 0 1 _ (by decide)) (hterm 0 2 _ (by decide)))
        (hterm 1 2 _ (by decide))) (hterm 0 3 _ (by decide)))
        (hterm 0 4 _ (by decide))) (hterm 0 5 _ (by decide)))
        (hterm 1 3 _ (by decide))) (hterm 1 4 _ (by decide)))
        (hterm 1 5 _ (by decide))) (hterm 2 3 _ (by decide)))
        (hterm 2 4 _ (by decide))) (hterm 2 5 _ (by decide)))
        (hterm 3 4 _ (by decide))) (hterm 3 5 _ (by decide)))
        (hterm 4 5 _ (by decide))

/-- Order-0 and order-1 coefficients of `lowSolveSeries - C y₀` when the lower gradient is
pure level-2 `(0, 0, 0; g4, g5, g6)`. -/
theorem coeff0_and_coeff1_lowSeries_pure {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) {x p q y₀ : L}
    (ha₀ : eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) ≠ 0)
    {g4 g5 g6 : L}
    (hsol : eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (const7Free R)) +
        y₀ * eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) = 0)
    (hgrad : ∀ k : Fin 6,
      eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (const7Free R))) +
      y₀ * eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (pivot7Free R))) =
      -(eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) *
        (![0, 0, 0, g4, g5, g6] : Fin 6 → L) k))
    (ℓ : Fin 4) :
    PowerSeries.constantCoeff (lowSolveSeries hR ha₀ ℓ - PowerSeries.C (C y₀)) = 0 ∧
    PowerSeries.coeff 1 (lowSolveSeries hR ha₀ ℓ - PowerSeries.C (C y₀)) =
      C g4 * X (lowerFace6 ℓ 3) + C g5 * X (lowerFace6 ℓ 4) + C g6 * X (lowerFace6 ℓ 5) := by
  let a₀ := eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R))
  let y := lowSolveSeries hR ha₀ ℓ - PowerSeries.C (C y₀)
  have hmul : lowASeries R x p q ℓ * y =
      -(lowBSeries R x p q ℓ + PowerSeries.C (C y₀) * lowASeries R x p q ℓ) := by
    have h := lowASeries_mul_lowSolveSeries hR ha₀ ℓ
    linear_combination h
  have hcoeff1_mul : ∀ f g : PowerSeries (SrcPoly L),
      PowerSeries.coeff 1 (f * g) =
        PowerSeries.constantCoeff f * PowerSeries.coeff 1 g +
        PowerSeries.coeff 1 f * PowerSeries.constantCoeff g := by
    intro f g
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp [PowerSeries.coeff_zero_eq_constantCoeff, add_comm]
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
      · simp [IsScalarTower.algebraMap_apply L (SrcPoly L) (PowerSeries (SrcPoly L)), MvPolynomial.algebraMap_eq]
      · simp [IsScalarTower.algebraMap_apply L (SrcPoly L) (PowerSeries (SrcPoly L)), MvPolynomial.algebraMap_eq]
    | add f g hf hg =>
      constructor
      · simp only [map_add, hf.1, hg.1]
      · simp only [map_add, hf.2, hg.2, add_mul, Finset.sum_add_distrib]
    | mul_X f j hf =>
      constructor
      · simp only [map_mul, aeval_X, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
          zero_mul, add_zero, eval_X, hf.1]
      · rw [map_mul, hcoeff1_mul, hf.1, hf.2, aeval_X]
        have hc1_C : PowerSeries.coeff 1 (PowerSeries.C (C (lowerLevel7 x p q j)) : PowerSeries (SrcPoly L)) = 0 := by
          simp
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
  rw [← hA_eq] at hA0 hA1; rw [← hB_eq] at hB0 hB1
  have hy0 : PowerSeries.constantCoeff y = 0 := by
    have h0 := congrArg PowerSeries.constantCoeff hmul
    simp only [map_mul, map_neg, map_add, PowerSeries.constantCoeff_C, hA0, hB0] at h0
    have hzero : (-(C (eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (const7Free R))) +
        C y₀ * C a₀) : SrcPoly L) = 0 := by
      rw [← map_mul, ← map_add, hsol, map_zero, neg_zero]
    rw [hzero] at h0
    exact (mul_eq_zero.mp h0).resolve_left (C_ne_zero.mpr ha₀)
  refine ⟨hy0, ?_⟩
  have h1 := congrArg (PowerSeries.coeff 1) hmul
  rw [hcoeff1_mul, hy0, mul_zero, add_zero, hA0, map_neg, map_add, hcoeff1_mul] at h1
  have hc1C : PowerSeries.coeff 1 (PowerSeries.C (C y₀) : PowerSeries (SrcPoly L)) = 0 := by simp
  rw [hc1C, zero_mul, add_zero, PowerSeries.constantCoeff_C, hA1, hB1] at h1
  have hsum : ∑ k : Fin 6, C (MvPolynomial.eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (const7Free R)))) *
        X (lowerFace6 ℓ k) +
      C y₀ * ∑ k : Fin 6, C (MvPolynomial.eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (pivot7Free R)))) *
        X (lowerFace6 ℓ k) =
      -(C a₀ * (C g4 * X (lowerFace6 ℓ 3) + C g5 * X (lowerFace6 ℓ 4) + C g6 * X (lowerFace6 ℓ 5))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hterm : ∀ k : Fin 6,
        C (MvPolynomial.eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (const7Free R)))) * X (lowerFace6 ℓ k) +
        C y₀ * (C (MvPolynomial.eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (pivot7Free R)))) * X (lowerFace6 ℓ k)) =
        -(C a₀ * C ((![0, 0, 0, g4, g5, g6] : Fin 6 → L) k) * X (lowerFace6 ℓ k)) := fun k => by
      have hk := hgrad k
      calc _ = C (MvPolynomial.eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (const7Free R))) +
              y₀ * MvPolynomial.eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (pivot7Free R)))) *
              X (lowerFace6 ℓ k) := by rw [map_add, map_mul]; ring
        _ = C (-(a₀ * (![0, 0, 0, g4, g5, g6] : Fin 6 → L) k)) * X (lowerFace6 ℓ k) := by rw [hk]
        _ = _ := by rw [map_neg, map_mul]; ring
    simp_rw [hterm, Fin.sum_univ_six]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_zero, mul_zero,
      zero_mul, neg_zero, zero_add]
    ring
  rw [hsum, neg_neg] at h1
  have hdiff : C a₀ * (PowerSeries.coeff 1 y -
      (C g4 * X (lowerFace6 ℓ 3) + C g5 * X (lowerFace6 ℓ 4) + C g6 * X (lowerFace6 ℓ 5))) = 0 := by
    linear_combination h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (C_ne_zero.mpr ha₀))

/-- Leading coefficient of `aeval U P` for a power-series vector `U` with `constantCoeff = 0`. -/
theorem coeff_aeval_ps_of_lowest_homog_pure
    {U : Fin 7 → PowerSeries (SrcPoly L)}
    (hU0 : ∀ i : Fin 7, PowerSeries.constantCoeff (U i) = 0)
    {u1 : Fin 7 → SrcPoly L} (hU1 : ∀ i : Fin 7, PowerSeries.coeff 1 (U i) = u1 i)
    {P : MvPolynomial (Fin 7) L} {r : ℕ}
    (hlow : ∀ d < r, homogeneousComponent d P = 0) :
    (∀ k < r, PowerSeries.coeff k (aeval U P) = 0) ∧
    PowerSeries.coeff r (aeval U P) = aeval u1 (homogeneousComponent r P) := by
  have hmon : ∀ (m : Fin 7 →₀ ℕ),
      let deg := m.sum (fun _ e => e)
      (∀ k < deg, PowerSeries.coeff k (∏ i : Fin 7, (U i) ^ (m i)) = 0) ∧
      PowerSeries.coeff deg (∏ i : Fin 7, (U i) ^ (m i)) = ∏ i : Fin 7, (u1 i) ^ (m i) := by
    intro m
    have hpow : ∀ (i : Fin 7) (e : ℕ),
        (∀ k < e, PowerSeries.coeff k ((U i) ^ e) = 0) ∧
        PowerSeries.coeff e ((U i) ^ e) = (u1 i) ^ e := by
      intro i e
      induction e with
      | zero => simp
      | succ e ih =>
        rw [pow_succ, pow_succ]
        have hmul_lead : ∀ k ≤ e + 1,
            PowerSeries.coeff k ((U i) ^ e * U i) =
              if k = e + 1 then (u1 i) ^ e * u1 i else 0 := by
          intro k hk
          rw [PowerSeries.coeff_mul]
          by_cases hke : k = e + 1
          · subst hke
            simp only [↓reduceIte]
            rw [Finset.sum_eq_single (e, 1)]
            · rw [ih.2, hU1 i]
            · intro p hp hne
              have hps : p.1 + p.2 = e + 1 := Finset.mem_antidiagonal.mp hp
              by_cases hp1 : p.1 < e
              · rw [ih.1 p.1 hp1, zero_mul]
              · have hp2 : p.2 = 0 := by
                  have : p.1 ≥ e := Nat.le_of_not_lt hp1
                  by_contra h0
                  exact hne (Prod.ext (by omega) (by omega))
                rw [hp2, PowerSeries.coeff_zero_eq_constantCoeff, hU0 i, mul_zero]
            · intro h; exact absurd (by simp [Finset.mem_antidiagonal]) h
          · simp only [hke, ↓reduceIte]
            refine Finset.sum_eq_zero fun p hp => ?_
            have hps : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
            by_cases hp1 : p.1 < e
            · rw [ih.1 p.1 hp1, zero_mul]
            · have hp2 : p.2 = 0 := by omega
              rw [hp2, PowerSeries.coeff_zero_eq_constantCoeff, hU0 i, mul_zero]
        exact ⟨fun k hk => by rw [hmul_lead k (le_of_lt hk), if_neg (ne_of_lt hk)],
               by rw [hmul_lead (e + 1) le_rfl, if_pos rfl]⟩
    have hprod : ∀ (s : Finset (Fin 7)),
        (∀ k < ∑ i ∈ s, m i, PowerSeries.coeff k (∏ i ∈ s, (U i) ^ (m i)) = 0) ∧
        PowerSeries.coeff (∑ i ∈ s, m i) (∏ i ∈ s, (U i) ^ (m i)) = ∏ i ∈ s, (u1 i) ^ (m i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
        have hA := hpow a (m a)
        constructor
        · intro k hk
          rw [PowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun p hp => ?_
          have hps : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
          by_cases h1 : p.1 < m a
          · rw [hA.1 p.1 h1, zero_mul]
          · rw [ih.1 p.2 (by omega), mul_zero]
        · rw [PowerSeries.coeff_mul, Finset.sum_eq_single (m a, ∑ i ∈ s, m i)]
          · rw [hA.2, ih.2]
          · intro p hp hne
            have hps : p.1 + p.2 = m a + ∑ i ∈ s, m i := Finset.mem_antidiagonal.mp hp
            by_cases h1 : p.1 < m a
            · rw [hA.1 p.1 h1, zero_mul]
            · have h2 : p.2 < ∑ i ∈ s, m i := by
                by_contra hge
                exact hne (Prod.ext (by omega) (by omega))
              rw [ih.1 p.2 h2, mul_zero]
          · intro h; exact absurd (by simp [Finset.mem_antidiagonal]) h
    have hsum_eq : m.sum (fun _ e => e) = ∑ i : Fin 7, m i := Finsupp.sum_fintype _ _ (fun _ => rfl)
    simpa only [hsum_eq] using hprod Finset.univ
  have hP_supp : ∀ m ∈ P.support, r ≤ m.sum (fun _ e => e) := by
    intro m hm
    by_contra hlt
    have h0 := hlow (m.sum fun _ e => e) (Nat.lt_of_not_ge hlt)
    have hc := congrArg (fun F : MvPolynomial (Fin 7) L => F.coeff m) h0
    rw [coeff_homogeneousComponent] at hc
    have hdeg : Finsupp.degree m = m.sum (fun _ e => e) := rfl
    rw [hdeg, if_pos rfl] at hc
    exact (mem_support_iff.mp hm) hc
  have hP_eval : aeval U P = ∑ m ∈ P.support, PowerSeries.C (C (P.coeff m)) * ∏ i : Fin 7, (U i) ^ (m i) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      IsScalarTower.algebraMap_apply L (SrcPoly L) (PowerSeries (SrcPoly L)), MvPolynomial.algebraMap_eq]
    rfl
  constructor
  · intro k hk
    rw [hP_eval, map_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [PowerSeries.coeff_C_mul, (hmon m).1 k (lt_of_lt_of_le hk (hP_supp m hm)), mul_zero]
  · rw [hP_eval, map_sum]
    have hhom_eq : homogeneousComponent r P =
        ∑ m ∈ P.support.filter (fun m => m.sum (fun _ e => e) = r), monomial m (P.coeff m) := by
      ext d
      rw [coeff_homogeneousComponent, coeff_sum]
      simp only [coeff_monomial]
      have hdeg : Finsupp.degree d = d.sum (fun _ e => e) := rfl
      rw [hdeg]
      by_cases hd : d.sum (fun _ e => e) = r
      · rw [if_pos hd]
        by_cases hmem : d ∈ P.support
        · rw [Finset.sum_eq_single d]
          · simp
          · intro m _ hmd; simp [hmd]
          · intro h; exact absurd (Finset.mem_filter.mpr ⟨hmem, hd⟩) h
        · rw [notMem_support_iff.mp hmem]
          exact (Finset.sum_eq_zero fun m hm => by
            have hne : m ≠ d := fun h => hmem (h ▸ (Finset.mem_filter.mp hm).1)
            simp [hne]).symm
      · rw [if_neg hd]
        exact (Finset.sum_eq_zero fun m hm => by
          have hne : m ≠ d := fun h => hd (h ▸ (Finset.mem_filter.mp hm).2)
          simp [hne]).symm
    rw [hhom_eq, map_sum]
    rw [← Finset.sum_filter_add_sum_filter_not P.support (fun m => m.sum (fun _ e => e) = r)]
    have hrest : ∑ m ∈ P.support.filter (fun m => ¬ m.sum (fun _ e => e) = r),
        PowerSeries.coeff r (PowerSeries.C (C (P.coeff m)) * ∏ i : Fin 7, (U i) ^ (m i)) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [Finset.mem_filter] at hm
      have hgt : r < m.sum (fun _ e => e) := lt_of_le_of_ne (hP_supp m hm.1) (Ne.symm hm.2)
      rw [PowerSeries.coeff_C_mul, (hmon m).1 r hgt, mul_zero]
    rw [hrest, add_zero]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_filter] at hm
    have hdeg : m.sum (fun _ e => e) = r := hm.2
    rw [PowerSeries.coeff_C_mul, ← hdeg, (hmon m).2, aeval_monomial,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), MvPolynomial.algebraMap_eq]

/-- In the pure-level-2 setting, `rename ![4,5,6,7,8,9]` embeds `MvPolynomial (Fin 6) L` injectively
into `SrcPoly L`. -/
theorem rename_pair6_injective :
    Function.Injective (rename (![4, 5, 6, 7, 8, 9] : Fin 6 → Fin 10) :
      MvPolynomial (Fin 6) L →ₐ[L] SrcPoly L) :=
  rename_injective _ (by decide)

/-- The first-order jet of `upperInputSeries` for a pure-level-2 lower gradient `(0,0,0; g4, g5, g6)`
equals `rename ![4,5,6,7,8,9] ∘ pureV g4 g5 g6` on slots `1..6`. -/
theorem upperInputSeries_pure_jet {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) {x p q y₀ g4 g5 g6 : L}
    (ha₀ : eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) ≠ 0)
    (hsol : eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (const7Free R)) +
        y₀ * eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) = 0)
    (hgrad : ∀ k : Fin 6,
      eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (const7Free R))) +
      y₀ * eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (pivot7Free R))) =
      -(eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) *
        (![0, 0, 0, g4, g5, g6] : Fin 6 → L) k))
    (j : Fin 4) :
    (∀ i : Fin 7, PowerSeries.constantCoeff (upperInputSeries hR ha₀ y₀ j i) = 0) ∧
    (∀ i : Fin 6, PowerSeries.coeff 1 (upperInputSeries hR ha₀ y₀ j i.succ) =
      rename (![4, 5, 6, 7, 8, 9] : Fin 6 → Fin 10) (pureV g4 g5 g6 j i)) := by
  have hc0 := coeff0_and_coeff1_lowSeries_pure hR ha₀ hsol hgrad 0
  have hc1 := coeff0_and_coeff1_lowSeries_pure hR ha₀ hsol hgrad 1
  have hc2 := coeff0_and_coeff1_lowSeries_pure hR ha₀ hsol hgrad 2
  have hc3 := coeff0_and_coeff1_lowSeries_pure hR ha₀ hsol hgrad 3
  have hX0 : ∀ a : Fin 10, PowerSeries.constantCoeff (PowerSeries.X * PowerSeries.C (X a : SrcPoly L)) = 0 := fun a => by
    rw [map_mul, PowerSeries.constantCoeff_X, zero_mul]
  have hX1 : ∀ a : Fin 10, PowerSeries.coeff 1 (PowerSeries.X * PowerSeries.C (X a : SrcPoly L)) = X a := fun a => by
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C]
  constructor
  · intro i
    match j, i with
    | 0, 0 => exact hX0 0 | 0, 1 => exact hX0 4 | 0, 2 => exact hX0 5 | 0, 3 => exact hX0 6
    | 0, 4 => exact hc0.1 | 0, 5 => exact hc1.1 | 0, 6 => exact hc2.1
    | 1, 0 => exact hX0 1 | 1, 1 => exact hX0 4 | 1, 2 => exact hX0 7 | 1, 3 => exact hX0 8
    | 1, 4 => exact hc0.1 | 1, 5 => exact hc1.1 | 1, 6 => exact hc3.1
    | 2, 0 => exact hX0 2 | 2, 1 => exact hX0 5 | 2, 2 => exact hX0 7 | 2, 3 => exact hX0 9
    | 2, 4 => exact hc0.1 | 2, 5 => exact hc2.1 | 2, 6 => exact hc3.1
    | 3, 0 => exact hX0 3 | 3, 1 => exact hX0 6 | 3, 2 => exact hX0 8 | 3, 3 => exact hX0 9
    | 3, 4 => exact hc1.1 | 3, 5 => exact hc2.1 | 3, 6 => exact hc3.1
  · intro i
    match j, i with
    | 0, 0 => change PowerSeries.coeff 1 (PowerSeries.X * PowerSeries.C (X 4)) = _; rw [hX1 4]; simp [pureV]
    | 0, 1 => change PowerSeries.coeff 1 (PowerSeries.X * PowerSeries.C (X 5)) = _; rw [hX1 5]; simp [pureV]
    | 0, 2 => change PowerSeries.coeff 1 (PowerSeries.X * PowerSeries.C (X 6)) = _; rw [hX1 6]; simp [pureV]
    | 0, 3 => change PowerSeries.coeff 1 (lowSolveSeries hR ha₀ 0 - PowerSeries.C (C y₀)) = _; rw [hc0.2]; simp [pureV, lowerFace6]
    | 0, 4 => change PowerSeries.coeff 1 (lowSolveSeries hR ha₀ 1 - PowerSeries.C (C y₀)) = _; rw [hc1.2]; simp [pureV, lowerFace6]
    | 0, 5 => change PowerSeries.coeff 1 (lowSolveSeries hR ha₀ 2 - PowerSeries.C (C y₀)) = _; rw [hc2.2]; simp [pureV, lowerFace6]
    | 1, 0 => change PowerSeries.coeff 1 (PowerSeries.X * PowerSeries.C (X 4)) = _; rw [hX1 4]; simp [pureV]
    | 1, 1 => change PowerSeries.coeff 1 (PowerSeries.X * PowerSeries.C (X 7)) = _; rw [hX1 7]; simp [pureV]
    | 1, 2 => change PowerSeries.coeff 1 (PowerSeries.X * PowerSeries.C (X 8)) = _; rw [hX1 8]; simp [pureV]
    | 1, 3 => change PowerSeries.coeff 1 (lowSolveSeries hR ha₀ 0 - PowerSeries.C (C y₀)) = _; rw [hc0.2]; simp [pureV, lowerFace6]
    | 1, 4 => change PowerSeries.coeff 1 (lowSolveSeries hR ha₀ 1 - PowerSeries.C (C y₀)) = _; rw [hc1.2]; simp [pureV, lowerFace6]
    | 1, 5 => change PowerSeries.coeff 1 (lowSolveSeries hR ha₀ 3 - PowerSeries.C (C y₀)) = _; rw [hc3.2]; simp [pureV, lowerFace6]
    | 2, 0 => change PowerSeries.coeff 1 (PowerSeries.X * PowerSeries.C (X 5)) = _; rw [hX1 5]; simp [pureV]
    | 2, 1 => change PowerSeries.coeff 1 (PowerSeries.X * PowerSeries.C (X 7)) = _; rw [hX1 7]; simp [pureV]
    | 2, 2 => change PowerSeries.coeff 1 (PowerSeries.X * PowerSeries.C (X 9)) = _; rw [hX1 9]; simp [pureV]
    | 2, 3 => change PowerSeries.coeff 1 (lowSolveSeries hR ha₀ 0 - PowerSeries.C (C y₀)) = _; rw [hc0.2]; simp [pureV, lowerFace6]
    | 2, 4 => change PowerSeries.coeff 1 (lowSolveSeries hR ha₀ 2 - PowerSeries.C (C y₀)) = _; rw [hc2.2]; simp [pureV, lowerFace6]
    | 2, 5 => change PowerSeries.coeff 1 (lowSolveSeries hR ha₀ 3 - PowerSeries.C (C y₀)) = _; rw [hc3.2]; simp [pureV, lowerFace6]
    | 3, 0 => change PowerSeries.coeff 1 (PowerSeries.X * PowerSeries.C (X 6)) = _; rw [hX1 6]; simp [pureV]
    | 3, 1 => change PowerSeries.coeff 1 (PowerSeries.X * PowerSeries.C (X 8)) = _; rw [hX1 8]; simp [pureV]
    | 3, 2 => change PowerSeries.coeff 1 (PowerSeries.X * PowerSeries.C (X 9)) = _; rw [hX1 9]; simp [pureV]
    | 3, 3 => change PowerSeries.coeff 1 (lowSolveSeries hR ha₀ 1 - PowerSeries.C (C y₀)) = _; rw [hc1.2]; simp [pureV, lowerFace6]
    | 3, 4 => change PowerSeries.coeff 1 (lowSolveSeries hR ha₀ 2 - PowerSeries.C (C y₀)) = _; rw [hc2.2]; simp [pureV, lowerFace6]
    | 3, 5 => change PowerSeries.coeff 1 (lowSolveSeries hR ha₀ 3 - PowerSeries.C (C y₀)) = _; rw [hc3.2]; simp [pureV, lowerFace6]

/-- Extract the leading cross-identity in `MvPolynomial (Fin 6) L` from `cross_upperInputSeries`
for two shifted polynomials `P, Q` whose lowest homogeneous components have degrees `r, s` and are
independent of slot `0`. -/
theorem pure_leading_cross_of_upperInputSeries {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) {x p q y₀ g4 g5 g6 κ₂ : L} (hκ₂ : κ₂ ≠ 0)
    (ha₀ : eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) ≠ 0)
    (hsol : eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (const7Free R)) +
        y₀ * eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) = 0)
    (hgrad : ∀ k : Fin 6,
      eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (const7Free R))) +
      y₀ * eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (pivot7Free R))) =
      -(eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) *
        (![0, 0, 0, g4, g5, g6] : Fin 6 → L) k))
    {P Q : MvPolynomial (Fin 7) L} {r s : ℕ}
    (hP_low : ∀ d < r, homogeneousComponent d P = 0)
    (hQ_low : ∀ d < s, homogeneousComponent d Q = 0)
    (hP_d0 : (homogeneousComponent r P).degreeOf 0 = 0)
    (hQ_d0 : (homogeneousComponent s Q).degreeOf 0 = 0)
    (hcross : ∀ l m : Fin 4,
      aeval (upperInputSeries hR ha₀ y₀ l) P * aeval (upperInputSeries hR ha₀ y₀ m) Q =
      aeval (upperInputSeries hR ha₀ y₀ m) P * aeval (upperInputSeries hR ha₀ y₀ l) Q) :
    ∀ l m : Fin 4,
      aeval (pureV (g4 / κ₂) (g5 / κ₂) (g6 / κ₂) l) (aeval (scaleRight6 κ₂) (drop0 (homogeneousComponent r P))) *
        aeval (pureV (g4 / κ₂) (g5 / κ₂) (g6 / κ₂) m) (aeval (scaleRight6 κ₂) (drop0 (homogeneousComponent s Q))) =
      aeval (pureV (g4 / κ₂) (g5 / κ₂) (g6 / κ₂) m) (aeval (scaleRight6 κ₂) (drop0 (homogeneousComponent r P))) *
        aeval (pureV (g4 / κ₂) (g5 / κ₂) (g6 / κ₂) l) (aeval (scaleRight6 κ₂) (drop0 (homogeneousComponent s Q))) := by
  intro l m
  rw [aeval_pureV_scaleRight6 hκ₂, aeval_pureV_scaleRight6 hκ₂,
      aeval_pureV_scaleRight6 hκ₂, aeval_pureV_scaleRight6 hκ₂]
  apply rename_pair6_injective (L := L)
  rw [map_mul, map_mul]
  have hjet := fun j => upperInputSeries_pure_jet hR ha₀ hsol hgrad j
  have heval_drop : ∀ (j : Fin 4) (F : MvPolynomial (Fin 7) L), F.degreeOf 0 = 0 →
      aeval (fun i => PowerSeries.coeff 1 (upperInputSeries hR ha₀ y₀ j i)) F =
      rename (![4, 5, 6, 7, 8, 9] : Fin 6 → Fin 10) (aeval (pureV g4 g5 g6 j) (drop0 F)) := by
    intro j F hF0
    conv_lhs => rw [← rename_succ_drop0 hF0]
    rw [aeval_rename]
    have hcomp : ∀ G : MvPolynomial (Fin 6) L,
        rename (![4, 5, 6, 7, 8, 9] : Fin 6 → Fin 10) (aeval (pureV g4 g5 g6 j) G) =
        aeval (fun i => rename (![4, 5, 6, 7, 8, 9] : Fin 6 → Fin 10) (pureV g4 g5 g6 j i)) G := fun G => by
      induction G using MvPolynomial.induction_on with
      | C c => rw [aeval_C, MvPolynomial.algebraMap_eq, rename_C, aeval_C, MvPolynomial.algebraMap_eq]
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | mul_X a i ha => rw [map_mul, map_mul, map_mul, ha, aeval_X, aeval_X]
    rw [hcomp]
    have hfn : ((fun i => PowerSeries.coeff 1 (upperInputSeries hR ha₀ y₀ j i)) ∘ Fin.succ) =
        fun i => rename (![4, 5, 6, 7, 8, 9] : Fin 6 → Fin 10) (pureV g4 g5 g6 j i) :=
      funext (hjet j).2
    rw [hfn]
  have hPl := coeff_aeval_ps_of_lowest_homog_pure (hjet l).1 (fun _ => rfl) hP_low
  have hPm := coeff_aeval_ps_of_lowest_homog_pure (hjet m).1 (fun _ => rfl) hP_low
  have hQl := coeff_aeval_ps_of_lowest_homog_pure (hjet l).1 (fun _ => rfl) hQ_low
  have hQm := coeff_aeval_ps_of_lowest_homog_pure (hjet m).1 (fun _ => rfl) hQ_low
  have hc := congrArg (PowerSeries.coeff (r + s)) (hcross l m)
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
      · have h2 : p.2 < s := by by_contra hge; exact hne (Prod.ext (by omega) (by omega))
        rw [hg p.2 h2, mul_zero]
    · intro h; exact absurd (by simp [Finset.mem_antidiagonal]) h
  rw [hsum_eq _ _ hPl.1 hQm.1, hsum_eq _ _ hPm.1 hQl.1,
      hPl.2, hQm.2, hPm.2, hQl.2,
      heval_drop l _ hP_d0, heval_drop m _ hQ_d0, heval_drop m _ hP_d0, heval_drop l _ hQ_d0] at hc
  exact hc

/-- **Theorem 13.3** (`docs/conjectures/o2-rds-astra.md` §13.3):
In the pure-level-2 setting `G = (0, 0, 0; g4, g5, g6)` with `g4 ≠ 0`, `g6 ≠ 0`, `κ₂ = g4 + g5 + g6 ≠ 0`,
no multiaffine generically agreeing rule `R` can have `A₁ ≠ 0` and `C₁ = 0` at the generic upper
level point `μ = upperLevel7 p q y₀` satisfying the level-surface polar relations (13.3). -/
theorem false_of_pureLevel2_C1_zero_A1_ne_zero {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (hGA : GenericAgree (evalP R))
    {x p q y₀ a₄ g4 g5 g6 κ₃ : L}
    (hg4 : g4 ≠ 0) (hg6 : g6 ≠ 0) (hκ₂ : g4 + g5 + g6 ≠ 0) (hκ₃ : κ₃ ≠ 0)
    (ha₀ : eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) ≠ 0)
    (hsol : eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (const7Free R)) +
        y₀ * eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) = 0)
    (hgrad : ∀ k : Fin 6,
      eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (const7Free R))) +
      y₀ * eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (pivot7Free R))) =
      -(eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) *
        (![0, 0, 0, g4, g5, g6] : Fin 6 → L) k))
    (hA0 : homogeneousComponent 0 (coefficientShift (upperLevel7 p q y₀) (pivot7Free R)) = 0)
    (hC0 : homogeneousComponent 0 (coefficientShift (upperLevel7 p q y₀) (const7Free R) +
        C a₄ * coefficientShift (upperLevel7 p q y₀) (pivot7Free R)) = 0)
    (hA1_ne : homogeneousComponent 1 (coefficientShift (upperLevel7 p q y₀) (pivot7Free R)) ≠ 0)
    (hA1_d0 : (homogeneousComponent 1 (coefficientShift (upperLevel7 p q y₀) (pivot7Free R))).degreeOf 0 = 0)
    (hC1_0 : homogeneousComponent 1 (coefficientShift (upperLevel7 p q y₀) (const7Free R) +
        C a₄ * coefficientShift (upperLevel7 p q y₀) (pivot7Free R)) = 0)
    (hC2_d0 : (homogeneousComponent 2 (coefficientShift (upperLevel7 p q y₀) (const7Free R) +
        C a₄ * coefficientShift (upperLevel7 p q y₀) (pivot7Free R))).degreeOf 0 = 0)
    (hC2_sqfree : ∀ i : Fin 6,
      (drop0 (homogeneousComponent 2 (coefficientShift (upperLevel7 p q y₀) (const7Free R) +
        C a₄ * coefficientShift (upperLevel7 p q y₀) (pivot7Free R)))).degreeOf i ≤ 1)
    (hA1_tau : eval (![0, 1, 1, 1, g4 + g5 + g6, g4 + g5 + g6, g4 + g5 + g6])
      (homogeneousComponent 1 (coefficientShift (upperLevel7 p q y₀) (pivot7Free R))) = 0)
    (hpolar_tau : ∀ v : Fin 6 → L,
      let C2 := drop0 (homogeneousComponent 2 (coefficientShift (upperLevel7 p q y₀) (const7Free R) +
        C a₄ * coefficientShift (upperLevel7 p q y₀) (pivot7Free R)))
      let A1 := drop0 (homogeneousComponent 1 (coefficientShift (upperLevel7 p q y₀) (pivot7Free R)))
      let τold : Fin 6 → L := ![1, 1, 1, g4 + g5 + g6, g4 + g5 + g6, g4 + g5 + g6]
      eval (fun i => v i + τold i) C2 - eval v C2 - eval τold C2 =
        -((g4 + g5 + g6) * κ₃) * eval v A1)
    (hpolar_flat : ∀ (i : Fin 3) (s1 s2 : L),
      let C2 := drop0 (homogeneousComponent 2 (coefficientShift (upperLevel7 p q y₀) (const7Free R) +
        C a₄ * coefficientShift (upperLevel7 p q y₀) (pivot7Free R)))
      let A1 := drop0 (homogeneousComponent 1 (coefficientShift (upperLevel7 p q y₀) (pivot7Free R)))
      let dir : Fin 6 → L := ![s1, s1, s1, (g4 + g5 + g6) * s2, (g4 + g5 + g6) * s2, (g4 + g5 + g6) * s2]
      MvPolynomial.eval (fun k => ((Pi.single (Fin.castAdd 3 i) (1 : L) : Fin 6 → L) k) + dir k) C2 -
        MvPolynomial.eval (Pi.single (Fin.castAdd 3 i) (1 : L)) C2 - MvPolynomial.eval dir C2 =
        -((g4 + g5 + g6) * κ₃) * s2 * MvPolynomial.eval (Pi.single (Fin.castAdd 3 i) (1 : L)) A1) :
    False := by
  set κ₂ := g4 + g5 + g6
  set u := g4 / κ₂
  set w := g5 / κ₂
  set v := g6 / κ₂
  have hsum : u + w + v = 1 := by
    simp only [u, w, v]; rw [← add_div, ← add_div, div_self hκ₂]
  have hu : u ≠ 0 := div_ne_zero hg4 hκ₂
  have hv : v ≠ 0 := div_ne_zero hg6 hκ₂
  set Ashift := coefficientShift (upperLevel7 p q y₀) (pivot7Free R)
  set Cshift := coefficientShift (upperLevel7 p q y₀) (const7Free R) + C a₄ * Ashift
  -- Cleared GA cross-identity for `(Ashift, Cshift)` from `cross_upperInputSeries`!
  have hcr_AC : ∀ l m : Fin 4,
      aeval (upperInputSeries hR ha₀ y₀ l) Ashift * aeval (upperInputSeries hR ha₀ y₀ m) Cshift =
      aeval (upperInputSeries hR ha₀ y₀ m) Ashift * aeval (upperInputSeries hR ha₀ y₀ l) Cshift := by
    intro l m
    have h := cross_upperInputSeries hR hGA ha₀ y₀ l m
    simp only [Cshift, Ashift, map_add, map_mul, aeval_C]
    linear_combination h
  have hA_low : ∀ d < 1, homogeneousComponent d Ashift = 0 := fun d hd => by
    have : d = 0 := by omega
    subst this; exact hA0
  have hC_low : ∀ d < 2, homogeneousComponent d Cshift = 0 := fun d hd => by
    rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
    · exact hC0
    · exact hC1_0
  -- Leading cross-identity in `MvPolynomial (Fin 6) L` after `scaleRight6 κ₂`!
  have hlead := pure_leading_cross_of_upperInputSeries hR hκ₂ ha₀ hsol hgrad hA_low hC_low hA1_d0 hC2_d0 hcr_AC
  -- Normalize `A' = aeval (scaleRight6 κ₂) (drop0 A₁)` and `Q' = C (κ₂ * κ₃)⁻¹ * aeval (scaleRight6 κ₂) (drop0 C₂)`!
  set A1_6 := drop0 (homogeneousComponent 1 Ashift)
  set C2_6 := drop0 (homogeneousComponent 2 Cshift)
  set A' := aeval (scaleRight6 κ₂) A1_6
  set Q' := C (κ₂ * κ₃)⁻¹ * aeval (scaleRight6 κ₂) C2_6
  -- `A'` is homogeneous of degree 1 ⇒ `A' = linForm6 α`
  have hA1_6_hom : A1_6.IsHomogeneous 1 := by
    intro d hd
    have h7 := homogeneousComponent_isHomogeneous 1 Ashift
    have := congrArg (fun F => F.coeff (Finsupp.mapDomain Fin.succ d)) (rename_succ_drop0 hA1_d0)
    rw [coeff_rename_mapDomain Fin.succ (Fin.succ_injective _)] at this
    have h7d := h7 (by rw [← this]; exact hd)
    rw [Finsupp.weight_apply] at h7d ⊢
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at h7d ⊢
    rwa [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)] at h7d
  have hA'_hom : A'.IsHomogeneous 1 := by
    have h1 := homog1_eq_linForm6 hA1_6_hom
    rw [show A' = aeval (scaleRight6 κ₂) A1_6 from rfl, h1]
    simp only [linForm6, map_sum, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq]
    refine IsHomogeneous.sum _ _ _ fun i _ => ?_
    have hsc : ∃ s : L, scaleRight6 κ₂ i = C s * X i := by
      match i with
      | 0 | 1 | 2 => exact ⟨1, by simp [scaleRight6]⟩
      | 3 | 4 | 5 => exact ⟨κ₂, by simp [scaleRight6]⟩
    obtain ⟨s, hs⟩ := hsc
    rw [hs, ← mul_assoc, ← map_mul, ← zero_add 1]
    exact (isHomogeneous_C (Fin 6) _).mul (isHomogeneous_X L i)
  let α : Fin 6 → L := fun i => A'.coeff (Finsupp.single i 1)
  have hA'_eq : A' = linForm6 α := homog1_eq_linForm6 hA'_hom
  have hα_ne : α ≠ 0 := by
    intro h0
    have hA'0 : A' = 0 := by rw [hA'_eq, h0]; simp [linForm6]
    -- `scaleRight6 κ₂` is invertible (`κ₂ ≠ 0`), so `A1_6 = 0` ⇒ `homogeneousComponent 1 Ashift = 0`!
    have hA1_6_0 : A1_6 = 0 := by
      let invS : Fin 6 → MvPolynomial (Fin 6) L := ![X 0, X 1, X 2, C κ₂⁻¹ * X 3, C κ₂⁻¹ * X 4, C κ₂⁻¹ * X 5]
      have h1 := congrArg (aeval invS) hA'0
      rw [map_zero, aeval_aeval_eq] at h1
      have hκi : (C κ₂ * C κ₂⁻¹ : MvPolynomial (Fin 6) L) = 1 := by rw [← map_mul, mul_inv_cancel₀ hκ₂, map_one]
      have hfun : (fun i : Fin 6 => aeval invS (scaleRight6 κ₂ i)) = X := by
        funext i
        match i with
        | 0 => rw [show scaleRight6 κ₂ 0 = X 0 from rfl, aeval_X]; rfl
        | 1 => rw [show scaleRight6 κ₂ 1 = X 1 from rfl, aeval_X]; rfl
        | 2 => rw [show scaleRight6 κ₂ 2 = X 2 from rfl, aeval_X]; rfl
        | 3 => rw [show scaleRight6 κ₂ 3 = C κ₂ * X 3 from rfl, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq]; change C κ₂ * (C κ₂⁻¹ * X 3) = X 3; linear_combination X 3 * hκi
        | 4 => rw [show scaleRight6 κ₂ 4 = C κ₂ * X 4 from rfl, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq]; change C κ₂ * (C κ₂⁻¹ * X 4) = X 4; linear_combination X 4 * hκi
        | 5 => rw [show scaleRight6 κ₂ 5 = C κ₂ * X 5 from rfl, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq]; change C κ₂ * (C κ₂⁻¹ * X 5) = X 5; linear_combination X 5 * hκi
      rwa [hfun, aeval_X_left_apply] at h1
    exact hA1_ne (by rw [← rename_succ_drop0 hA1_d0, show drop0 (homogeneousComponent 1 Ashift) = A1_6 from rfl, hA1_6_0, map_zero])
  -- `C2_6` is homogeneous of degree 2 and squarefree ⇒ `Q' = quadForm15 ...`!
  have hC2_6_hom : C2_6.IsHomogeneous 2 := by
    intro d hd
    have h7 := homogeneousComponent_isHomogeneous 2 Cshift
    have := congrArg (fun F => F.coeff (Finsupp.mapDomain Fin.succ d)) (rename_succ_drop0 hC2_d0)
    rw [coeff_rename_mapDomain Fin.succ (Fin.succ_injective _)] at this
    have h7d := h7 (by rw [← this]; exact hd)
    rw [Finsupp.weight_apply] at h7d ⊢
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at h7d ⊢
    rwa [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)] at h7d
  have hQ'_props := scaleRight6_homog2_sqfree (κ₂ * κ₃)⁻¹ κ₂ hC2_6_hom hC2_sqfree
  have hQ'_hom : Q'.IsHomogeneous 2 := hQ'_props.1
  have hQ'_sqfree : ∀ i : Fin 6, Q'.degreeOf i ≤ 1 := hQ'_props.2
  have hQ'_eq := homog2_sqfree_eq_quadForm15 hQ'_hom hQ'_sqfree
  -- Now verify the 4 hypotheses of `pure_quad_obstruction` (Lemma 13.2) for `α` and `Q'`!
  have heval_scale : ∀ (v : Fin 6 → L) (F : MvPolynomial (Fin 6) L),
      eval v (aeval (scaleRight6 κ₂) F) =
      eval (fun i : Fin 6 => if i.val < 3 then v i else κ₂ * v i) F := by
    intro v F
    induction F using MvPolynomial.induction_on with
    | C c => simp
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | mul_X a i ha =>
      rw [map_mul, map_mul, map_mul, ha, aeval_X, eval_X]
      congr 1
      fin_cases i <;> simp [scaleRight6]
  have hα_sum : ∑ i : Fin 6, α i = 0 := by
    have h1 : eval (fun _ : Fin 6 => (1 : L)) A' = ∑ i : Fin 6, α i := by
      rw [hA'_eq]; simp [linForm6]
    rw [← h1, heval_scale]
    have hdrop : eval (fun i : Fin 6 => if i.val < 3 then (1 : L) else κ₂ * 1) A1_6 =
        eval (![0, 1, 1, 1, κ₂, κ₂, κ₂]) (homogeneousComponent 1 Ashift) := by
      have h := congrArg (MvPolynomial.eval (![0, 1, 1, 1, κ₂, κ₂, κ₂])) (rename_succ_drop0 hA1_d0)
      rw [eval_rename] at h
      have hfn : (fun i : Fin 6 => if i.val < 3 then (1 : L) else κ₂ * 1) =
          (![0, 1, 1, 1, κ₂, κ₂, κ₂] : Fin 7 → L) ∘ Fin.succ := by
        funext i; fin_cases i <;> simp
      rw [← h, hfn]
    rw [hdrop]; exact hA1_tau
  -- Polar evaluation identity for `Q'` and `A'`:
  have hQ'_pol : ∀ (v : Fin 6 → L),
      MvPolynomial.eval (fun i => v i + 1) Q' - MvPolynomial.eval v Q' - MvPolynomial.eval (fun _ => 1) Q' =
        -(MvPolynomial.eval v A') := by
    intro v
    have hpt := hpolar_tau (fun i : Fin 6 => if i.val < 3 then v i else κ₂ * v i)
    simp only [Q', A', map_mul, eval_C, heval_scale]
    have hadd : (fun i : Fin 6 => if i.val < 3 then v i + 1 else κ₂ * (v i + 1)) =
        (fun i : Fin 6 => (if i.val < 3 then v i else κ₂ * v i) +
          (![1, 1, 1, κ₂, κ₂, κ₂] : Fin 6 → L) i) := by
      funext i; fin_cases i <;> simp [mul_add]
    have h1 : (fun i : Fin 6 => if i.val < 3 then (1 : L) else κ₂ * 1) =
        (![1, 1, 1, κ₂, κ₂, κ₂] : Fin 6 → L) := by
      funext i; fin_cases i <;> simp
    rw [hadd, h1]
    have hinv : (κ₂ * κ₃)⁻¹ * (κ₂ * κ₃) = 1 := inv_mul_cancel₀ (mul_ne_zero hκ₂ hκ₃)
    linear_combination (κ₂ * κ₃)⁻¹ * hpt - MvPolynomial.eval (fun i => if i.val < 3 then v i else κ₂ * v i) A1_6 * hinv
  -- Flat-level polar identity for `Q'` and `A'`:
  have hQ'_flat : ∀ (i : Fin 3) (s1 s2 : L),
      let dir : Fin 6 → L := ![s1, s1, s1, s2, s2, s2]
      MvPolynomial.eval (fun k => ((Pi.single (Fin.castAdd 3 i) (1 : L) : Fin 6 → L) k) + dir k) Q' -
        MvPolynomial.eval (Pi.single (Fin.castAdd 3 i) (1 : L)) Q' - MvPolynomial.eval dir Q' =
      -(s2 * α (Fin.castAdd 3 i)) := by
    intro i s1 s2
    have hpf := hpolar_flat i s1 s2
    have hA_ei : MvPolynomial.eval (Pi.single (Fin.castAdd 3 i) (1 : L)) A' = α (Fin.castAdd 3 i) := by
      rw [hA'_eq]; simp only [linForm6, map_sum, map_mul, eval_C, eval_X]
      rw [Finset.sum_eq_single (Fin.castAdd 3 i)]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [← hA_ei]
    simp only [Q', A', map_mul, eval_C, heval_scale]
    have hei : (fun k : Fin 6 => if k.val < 3 then (Pi.single (Fin.castAdd 3 i) (1 : L) : Fin 6 → L) k
        else κ₂ * (Pi.single (Fin.castAdd 3 i) (1 : L) : Fin 6 → L) k) = Pi.single (Fin.castAdd 3 i) (1 : L) := by
      funext k; fin_cases i <;> fin_cases k <;> simp [Pi.single_apply]
    have hdir : (fun k : Fin 6 => if k.val < 3 then (![s1, s1, s1, s2, s2, s2] : Fin 6 → L) k
        else κ₂ * (![s1, s1, s1, s2, s2, s2] : Fin 6 → L) k) =
        ![s1, s1, s1, κ₂ * s2, κ₂ * s2, κ₂ * s2] := by
      funext k; fin_cases k <;> simp
    have hsum_dir : (fun k : Fin 6 => if k.val < 3 then (Pi.single (Fin.castAdd 3 i) (1 : L) : Fin 6 → L) k +
          (![s1, s1, s1, s2, s2, s2] : Fin 6 → L) k
        else κ₂ * ((Pi.single (Fin.castAdd 3 i) (1 : L) : Fin 6 → L) k + (![s1, s1, s1, s2, s2, s2] : Fin 6 → L) k)) =
        (fun k : Fin 6 => (Pi.single (Fin.castAdd 3 i) (1 : L) : Fin 6 → L) k +
          (![s1, s1, s1, κ₂ * s2, κ₂ * s2, κ₂ * s2] : Fin 6 → L) k) := by
      funext k; fin_cases i <;> fin_cases k <;> simp [Pi.single_apply]
    rw [hei, hdir, hsum_dir]
    have hinv : (κ₂ * κ₃)⁻¹ * (κ₂ * κ₃) = 1 := inv_mul_cancel₀ (mul_ne_zero hκ₂ hκ₃)
    linear_combination (κ₂ * κ₃)⁻¹ * hpf - s2 * MvPolynomial.eval (Pi.single (Fin.castAdd 3 i) (1 : L)) A1_6 * hinv
  -- Read off the scalar equations for `pure_quad_obstruction` by evaluating `hQ'_pol` and `hQ'_flat`!
  let c (a b : Fin 6) : L := Q'.coeff (Finsupp.single a 1 + Finsupp.single b 1)
  have hQ'_eval : ∀ v : Fin 6 → L,
      MvPolynomial.eval v Q' =
        c 0 1 * v 0 * v 1 + c 0 2 * v 0 * v 2 + c 1 2 * v 1 * v 2 +
        c 0 3 * v 0 * v 3 + c 0 4 * v 0 * v 4 + c 0 5 * v 0 * v 5 +
        c 1 3 * v 1 * v 3 + c 1 4 * v 1 * v 4 + c 1 5 * v 1 * v 5 +
        c 2 3 * v 2 * v 3 + c 2 4 * v 2 * v 4 + c 2 5 * v 2 * v 5 +
        c 3 4 * v 3 * v 4 + c 3 5 * v 3 * v 5 + c 4 5 * v 4 * v 5 := fun v => by
    conv_lhs => rw [hQ'_eq]
    simp [quadForm15, c]
  have hA'_eval : ∀ v : Fin 6 → L, MvPolynomial.eval v A' = ∑ i : Fin 6, α i * v i := fun v => by
    rw [hA'_eq]; simp [linForm6]
  have hAtau : α 0 + α 1 + α 2 + α 3 + α 4 + α 5 = 0 := by
    simpa [Fin.sum_univ_six, add_assoc] using hα_sum
  -- Apply `pure_quad_obstruction`!
  refine pure_quad_obstruction hsum hu hv hα_ne
    (c12 := c 0 1) (c13 := c 0 2) (c23 := c 1 2)
    (m14 := c 0 3) (m15 := c 0 4) (m16 := c 0 5)
    (m24 := c 1 3) (m25 := c 1 4) (m26 := c 1 5)
    (m34 := c 2 3) (m35 := c 2 4) (m36 := c 2 5)
    (p45 := c 3 4) (p46 := c 3 5) (p56 := c 4 5)
    hAtau ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have h := hQ'_flat 0 1 0; dsimp only at h; rw [hQ'_eval, hQ'_eval, hQ'_eval] at h
    simp [Pi.single_apply] at h; linear_combination h
  · have h := hQ'_flat 1 1 0; dsimp only at h; rw [hQ'_eval, hQ'_eval, hQ'_eval] at h
    simp [Pi.single_apply] at h; linear_combination h
  · have h := hQ'_flat 2 1 0; dsimp only at h; rw [hQ'_eval, hQ'_eval, hQ'_eval] at h
    simp [Pi.single_apply] at h; linear_combination h
  · have h := hQ'_flat 0 0 1; dsimp only at h; rw [hQ'_eval, hQ'_eval, hQ'_eval] at h
    simp [Pi.single_apply] at h; linear_combination h
  · have h := hQ'_flat 1 0 1; dsimp only at h; rw [hQ'_eval, hQ'_eval, hQ'_eval] at h
    simp [Pi.single_apply] at h; linear_combination h
  · have h := hQ'_flat 2 0 1; dsimp only at h; rw [hQ'_eval, hQ'_eval, hQ'_eval] at h
    simp [Pi.single_apply] at h; linear_combination h
  · have h := hQ'_pol (Pi.single 3 1); rw [hQ'_eval, hQ'_eval, hQ'_eval, hA'_eval] at h
    simp [Pi.single_apply] at h; linear_combination h
  · have h := hQ'_pol (Pi.single 4 1); rw [hQ'_eval, hQ'_eval, hQ'_eval, hA'_eval] at h
    simp [Pi.single_apply] at h; linear_combination h
  · have h := hQ'_pol (Pi.single 5 1); rw [hQ'_eval, hQ'_eval, hQ'_eval, hA'_eval] at h
    simp [Pi.single_apply] at h; linear_combination h
  · intro l m
    have hlm := hlead l m
    rw [← hQ'_eq, ← hA'_eq]
    simp only [Q', A', map_mul, aeval_C, MvPolynomial.algebraMap_eq]
    linear_combination -C (κ₂ * κ₃)⁻¹ * hlm

/-- Simple-factor order-2 step (§13.3): if `A₁(e₄+e₅+e₆) ≠ 0` and `C₁(e₄+e₅+e₆) = 0`, then
the order-2 cleared GA identity forces `C₁ = 0`. -/
theorem pure_C1_eq_zero_of_simple {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (hGA : GenericAgree (evalP R))
    {x p q y₀ a₄ g4 g5 g6 : L}
    (hg4 : g4 ≠ 0) (hg6 : g6 ≠ 0) (hκ₂ : g4 + g5 + g6 ≠ 0)
    (ha₀ : eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) ≠ 0)
    (hsol : eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (const7Free R)) +
        y₀ * eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) = 0)
    (hgrad : ∀ k : Fin 6,
      eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (const7Free R))) +
      y₀ * eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (pivot7Free R))) =
      -(eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) *
        (![0, 0, 0, g4, g5, g6] : Fin 6 → L) k))
    (hA0 : homogeneousComponent 0 (coefficientShift (upperLevel7 p q y₀) (pivot7Free R)) = 0)
    (hC0 : homogeneousComponent 0 (coefficientShift (upperLevel7 p q y₀) (const7Free R) +
        C a₄ * coefficientShift (upperLevel7 p q y₀) (pivot7Free R)) = 0)
    (hA1_d0 : (homogeneousComponent 1 (coefficientShift (upperLevel7 p q y₀) (pivot7Free R))).degreeOf 0 = 0)
    (hC1_d0 : (homogeneousComponent 1 (coefficientShift (upperLevel7 p q y₀) (const7Free R) +
        C a₄ * coefficientShift (upperLevel7 p q y₀) (pivot7Free R))).degreeOf 0 = 0)
    (hA1_right_ne : eval (![0, 0, 0, 0, 1, 1, 1])
      (homogeneousComponent 1 (coefficientShift (upperLevel7 p q y₀) (pivot7Free R))) ≠ 0)
    (hC1_right_zero : eval (![0, 0, 0, 0, 1, 1, 1])
      (homogeneousComponent 1 (coefficientShift (upperLevel7 p q y₀) (const7Free R) +
        C a₄ * coefficientShift (upperLevel7 p q y₀) (pivot7Free R))) = 0) :
    homogeneousComponent 1 (coefficientShift (upperLevel7 p q y₀) (const7Free R) +
      C a₄ * coefficientShift (upperLevel7 p q y₀) (pivot7Free R)) = 0 := by
  set κ₂ := g4 + g5 + g6
  set u := g4 / κ₂
  set w := g5 / κ₂
  set v := g6 / κ₂
  have hsum : u + w + v = 1 := by simp only [u, w, v]; rw [← add_div, ← add_div, div_self hκ₂]
  have hu : u ≠ 0 := div_ne_zero hg4 hκ₂
  have hv : v ≠ 0 := div_ne_zero hg6 hκ₂
  set Ashift := coefficientShift (upperLevel7 p q y₀) (pivot7Free R)
  set Cshift := coefficientShift (upperLevel7 p q y₀) (const7Free R) + C a₄ * Ashift
  have hcr_AC : ∀ l m : Fin 4,
      aeval (upperInputSeries hR ha₀ y₀ l) Ashift * aeval (upperInputSeries hR ha₀ y₀ m) Cshift =
      aeval (upperInputSeries hR ha₀ y₀ m) Ashift * aeval (upperInputSeries hR ha₀ y₀ l) Cshift := by
    intro l m
    have h := cross_upperInputSeries hR hGA ha₀ y₀ l m
    simp only [Cshift, Ashift, map_add, map_mul, aeval_C]; linear_combination h
  have hA_low : ∀ d < 1, homogeneousComponent d Ashift = 0 := fun d hd => by
    have : d = 0 := by omega
    subst this; exact hA0
  have hC_low : ∀ d < 1, homogeneousComponent d Cshift = 0 := fun d hd => by
    have : d = 0 := by omega
    subst this; exact hC0
  have hlead := pure_leading_cross_of_upperInputSeries hR hκ₂ ha₀ hsol hgrad hA_low hC_low hA1_d0 hC1_d0 hcr_AC
  set A' := aeval (scaleRight6 κ₂) (drop0 (homogeneousComponent 1 Ashift))
  set C' := aeval (scaleRight6 κ₂) (drop0 (homogeneousComponent 1 Cshift))
  have hhom1_scale : ∀ F : MvPolynomial (Fin 7) L, F.IsHomogeneous 1 → F.degreeOf 0 = 0 →
      (aeval (scaleRight6 κ₂) (drop0 F)).IsHomogeneous 1 := by
    intro F hF hF0
    have h6 : (drop0 F).IsHomogeneous 1 := by
      intro d hd
      have := congrArg (fun P => P.coeff (Finsupp.mapDomain Fin.succ d)) (rename_succ_drop0 hF0)
      rw [coeff_rename_mapDomain Fin.succ (Fin.succ_injective _)] at this
      have h7d := hF (by rw [← this]; exact hd)
      rw [Finsupp.weight_apply] at h7d ⊢
      simp only [Pi.one_apply, smul_eq_mul, mul_one] at h7d ⊢
      rwa [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)] at h7d
    rw [homog1_eq_linForm6 h6]
    simp only [linForm6, map_sum, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq]
    refine IsHomogeneous.sum _ _ _ fun i _ => ?_
    have hsc : ∃ s : L, scaleRight6 κ₂ i = C s * X i := by
      match i with
      | 0 | 1 | 2 => exact ⟨1, by simp [scaleRight6]⟩
      | 3 | 4 | 5 => exact ⟨κ₂, by simp [scaleRight6]⟩
    obtain ⟨s, hs⟩ := hsc
    rw [hs, ← mul_assoc, ← map_mul, ← zero_add 1]
    exact (isHomogeneous_C (Fin 6) _).mul (isHomogeneous_X L i)
  let α : Fin 6 → L := fun i => A'.coeff (Finsupp.single i 1)
  let β : Fin 6 → L := fun i => C'.coeff (Finsupp.single i 1)
  have hA'_eq : A' = linForm6 α := homog1_eq_linForm6 (hhom1_scale _ (homogeneousComponent_isHomogeneous 1 Ashift) hA1_d0)
  have hC'_eq : C' = linForm6 β := homog1_eq_linForm6 (hhom1_scale _ (homogeneousComponent_isHomogeneous 1 Cshift) hC1_d0)
  have heval_right : ∀ F : MvPolynomial (Fin 7) L, F.degreeOf 0 = 0 →
      eval (![0, 0, 0, κ₂⁻¹, κ₂⁻¹, κ₂⁻¹]) (aeval (scaleRight6 κ₂) (drop0 F)) =
      eval (![0, 0, 0, 0, 1, 1, 1]) F := by
    intro F hF0
    have hev_sc : ∀ G : MvPolynomial (Fin 6) L,
        eval (![0, 0, 0, κ₂⁻¹, κ₂⁻¹, κ₂⁻¹]) (aeval (scaleRight6 κ₂) G) =
        eval (![0, 0, 0, 1, 1, 1]) G := fun G => by
      induction G using MvPolynomial.induction_on with
      | C c => simp
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | mul_X a i ha =>
        rw [map_mul, map_mul, map_mul, ha, aeval_X, eval_X]
        congr 1; fin_cases i <;> simp [scaleRight6, mul_inv_cancel₀ hκ₂]
    rw [hev_sc]
    have h := congrArg (MvPolynomial.eval (![0, 0, 0, 0, 1, 1, 1])) (rename_succ_drop0 hF0)
    rw [eval_rename] at h
    have hfn : (![0, 0, 0, 1, 1, 1] : Fin 6 → L) = (![0, 0, 0, 0, 1, 1, 1] : Fin 7 → L) ∘ Fin.succ := by
      funext i; fin_cases i <;> simp
    conv_lhs => rw [hfn]
    exact h
  have hα_ne : α ≠ 0 := by
    intro h0
    have hA'0 : A' = 0 := by rw [hA'_eq, h0]; simp [linForm6]
    have h1 := heval_right (homogeneousComponent 1 Ashift) hA1_d0
    rw [show aeval (scaleRight6 κ₂) (drop0 (homogeneousComponent 1 Ashift)) = A' from rfl, hA'0, map_zero] at h1
    exact hA1_right_ne h1.symm
  have hcr_lin : ∀ l m : Fin 4,
      aeval (pureV u w v l) (linForm6 β) * aeval (pureV u w v m) (linForm6 α) =
      aeval (pureV u w v m) (linForm6 β) * aeval (pureV u w v l) (linForm6 α) := by
    intro l m
    have hlm := hlead l m
    rw [← hA'_eq, ← hC'_eq]
    linear_combination -hlm
  obtain ⟨k, hk⟩ := pure_lin_proportional_of_cross hsum hu hv hα_ne hcr_lin
  have hC'_kA' : C' = C k * A' := by
    rw [hC'_eq, hA'_eq, hk]
    simp only [linForm6, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hk0 : k = 0 := by
    have h1 := congrArg (MvPolynomial.eval (![0, 0, 0, κ₂⁻¹, κ₂⁻¹, κ₂⁻¹])) hC'_kA'
    rw [map_mul, eval_C, heval_right _ hC1_d0, heval_right _ hA1_d0, hC1_right_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_right hA1_right_ne
  have hC'0 : C' = 0 := by rw [hC'_kA', hk0, map_zero, zero_mul]
  let invS : Fin 6 → MvPolynomial (Fin 6) L := ![X 0, X 1, X 2, C κ₂⁻¹ * X 3, C κ₂⁻¹ * X 4, C κ₂⁻¹ * X 5]
  have hC1_6_0 : drop0 (homogeneousComponent 1 Cshift) = 0 := by
    have h1 := congrArg (aeval invS) hC'0
    rw [map_zero, aeval_aeval_eq] at h1
    have hκi : (C κ₂ * C κ₂⁻¹ : MvPolynomial (Fin 6) L) = 1 := by rw [← map_mul, mul_inv_cancel₀ hκ₂, map_one]
    have hfun : (fun i : Fin 6 => aeval invS (scaleRight6 κ₂ i)) = X := by
      funext i
      match i with
      | 0 => rw [show scaleRight6 κ₂ 0 = X 0 from rfl, aeval_X]; rfl
      | 1 => rw [show scaleRight6 κ₂ 1 = X 1 from rfl, aeval_X]; rfl
      | 2 => rw [show scaleRight6 κ₂ 2 = X 2 from rfl, aeval_X]; rfl
      | 3 => rw [show scaleRight6 κ₂ 3 = C κ₂ * X 3 from rfl, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq]; change C κ₂ * (C κ₂⁻¹ * X 3) = X 3; linear_combination X 3 * hκi
      | 4 => rw [show scaleRight6 κ₂ 4 = C κ₂ * X 4 from rfl, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq]; change C κ₂ * (C κ₂⁻¹ * X 4) = X 4; linear_combination X 4 * hκi
      | 5 => rw [show scaleRight6 κ₂ 5 = C κ₂ * X 5 from rfl, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq]; change C κ₂ * (C κ₂⁻¹ * X 5) = X 5; linear_combination X 5 * hκi
    rwa [hfun, aeval_X_left_apply] at h1
  rw [← rename_succ_drop0 hC1_d0, hC1_6_0, map_zero]

end Theorem133

end

end IntegrableSystems.CubeType.O2ResidualD2Moving
