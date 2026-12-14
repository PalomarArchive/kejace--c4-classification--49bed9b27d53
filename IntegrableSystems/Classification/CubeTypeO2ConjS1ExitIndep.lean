module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import IntegrableSystems.Classification.CubeTypeCertificates

/-!
# S1 sub-case (A): the four exits are independent (ticket O2F-68)

Gap note `docs/conjectures/o2-conjS-gaps.md` §1 (Lemma 1.1, Proposition 1.2); jet tower
`docs/conjectures/o2-jet-tower.md` §24, Lemma 39.1 and the argument after it.

At a fixed level point the lower cube `c = (ijk)` has the exit form
`f_c(ξ; y) = G₁(y)ξᵢ + G₂(y)ξⱼ + G₃(y)ξₖ + H₄(y)ξᵢⱼ + H₅(y)ξᵢₖ + H₆(y)ξⱼₖ`, `G₃ = −G₁ − G₂`,
`H₆ = −H₄ − H₅`, all affine in `y` (8 coefficients, `ExitParams`). In the data coordinates of
`CubeTypeO2ConjS1DataLine` (`ξ₀; ξ₁…ξ₄; ξ₁₂ … ξ₃₄`) the form at `y = t` is the vector
`ExitParams.row p t c` and its `y`-coefficient is `ExitParams.lam p c`.

* `exists_fibre_of_notInSpan` (Lemma 1.1, the direction used): if no `λ_c` lies in the span of the
  four forms `f_c(·; t_c)`, some `ξ` has `f_c(ξ; t_c) = 0` and `λ_c(ξ) ≠ 0` for all `c`, i.e. the exits
  of `ξ` are exactly `t`.
* `notInSpan_of_det_ne_zero`: a nonzero `5 × 5` minor of `[f_c(·; t_c); λ_{c₀}]` excludes `λ_{c₀}`
  from the span.
* `exitsIndep`: in sub-case (A) there is a nonzero polynomial `D(t)` off whose zero set every `t`
  is the exit vector of some `ξ`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial Finset

noncomputable section

/-- The slot coefficients `(0, g₁, g₂, −g₁−g₂, h₄, h₅, −h₄−h₅)`. -/
def exitCoef {R : Type*} [CommRing R] (g1 g2 h4 h5 : R) : Fin 7 → R := ![0, g1, g2, -g1 - g2, h4, h5, -h4 - h5]

/-- The form `Σ_v c_v ξ^ℓ_v` of lower face `ℓ`, as a vector on the 11 data coordinates
(same slot convention as `lowFaceξ`). -/
def exFaceVec {R : Type*} [CommRing R] (c : Fin 7 → R) (ℓ : Fin 4) : Fin 11 → R :=
  ![![c 0, c 1, c 2, c 3, 0, c 4, c 5, 0, c 6, 0, 0],
    ![c 0, c 1, c 2, 0, c 3, c 4, 0, c 5, 0, c 6, 0],
    ![c 0, c 1, 0, c 2, c 3, 0, c 4, c 5, 0, 0, c 6],
    ![c 0, 0, c 1, c 2, c 3, 0, 0, 0, c 4, c 5, c 6]] ℓ

variable {F : Type*} [Field F]

/-- The eight coefficients of `G = (G₁, G₂)`, `H = (H₄, H₅)`, `X(y) = x0 + y·x1`. -/
structure ExitParams (F : Type*) where
  g10 : F
  g11 : F
  g20 : F
  g21 : F
  h40 : F
  h41 : F
  h50 : F
  h51 : F

namespace ExitParams

variable (p : ExitParams F)

/-- `f_c(·; y)`. -/
def row (y : F) (c : Fin 4) : Fin 11 → F :=
  exFaceVec (exitCoef (p.g10 + y * p.g11) (p.g20 + y * p.g21) (p.h40 + y * p.h41)
    (p.h50 + y * p.h51)) c

/-- `λ_c = ∂_y f_c`. -/
def lam (c : Fin 4) : Fin 11 → F := exFaceVec (exitCoef p.g11 p.g21 p.h41 p.h51) c

/-- Sub-case (A) at the level point: `H ≢ 0` and `rank [G⁰ H⁰; G¹ H¹] = 2`. -/
def SubA : Prop :=
  ¬ (p.h40 = 0 ∧ p.h41 = 0 ∧ p.h50 = 0 ∧ p.h51 = 0) ∧
    ∃ i j : Fin 4, ![p.g10, p.g20, p.h40, p.h50] i * ![p.g11, p.g21, p.h41, p.h51] j -
      ![p.g10, p.g20, p.h40, p.h50] j * ![p.g11, p.g21, p.h41, p.h51] i ≠ 0

/-- `λ_{c₀}` is not in the span of the four forms at `t`. -/
def NotInSpan (t : Fin 4 → F) (c₀ : Fin 4) : Prop :=
  ¬ ∃ μ : Fin 4 → F, p.lam c₀ = ∑ c, μ c • p.row (t c) c

end ExitParams

/-- The pairing of a coefficient vector with a deviation vector. -/
def dotv (v ξ : Fin 11 → F) : F := ∑ k, v k * ξ k

/-! ## Lemma 1.1: from "not in the span" to a point of the fibre -/

private theorem exists_kernel_point {w : Fin 4 → Fin 11 → F} {x : Fin 11 → F}
    (hx : x ∉ Submodule.span F (Set.range w)) :
    ∃ ξ : Fin 11 → F, (∀ c, dotv (w c) ξ = 0) ∧ dotv x ξ ≠ 0 := by
  obtain ⟨f, hfx, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  have hf' : ∀ v : Fin 11 → F,
      f v = dotv v (fun k ↦ f (fun j ↦ if k = j then 1 else 0)) := fun v ↦ by
    conv_lhs => rw [pi_eq_sum_univ v]
    simp [dotv, map_sum, smul_eq_mul]
  refine ⟨fun k ↦ f (fun j ↦ if k = j then 1 else 0), fun c ↦ ?_, ?_⟩
  · rw [← hf']
    have : f (w c) ∈ (Submodule.span F (Set.range w)).map f :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨c, rfl⟩)
    rw [hf] at this
    exact (Submodule.mem_bot F).mp this
  · rwa [← hf']

private theorem dotv_sum (v : Fin 11 → F) (s : Fin 4 → F) (ξ : Fin 4 → Fin 11 → F) :
    dotv v (∑ c, s c • ξ c) = ∑ c, s c * dotv v (ξ c) := by
  simp only [dotv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Lemma 1.1** (the direction used): if no `λ_{c₀}` is in the span of the four forms at `t`,
then some `ξ` lies on all four forms with all `λ_c(ξ) ≠ 0`. -/
theorem exists_fibre_of_notInSpan [Infinite F] (p : ExitParams F) (t : Fin 4 → F)
    (h : ∀ c₀, p.NotInSpan t c₀) :
    ∃ ξ : Fin 11 → F, (∀ c, dotv (p.row (t c) c) ξ = 0) ∧ ∀ c, dotv (p.lam c) ξ ≠ 0 := by
  classical
  have hpt : ∀ c₀, ∃ ξ : Fin 11 → F, (∀ c, dotv (p.row (t c) c) ξ = 0) ∧
      dotv (p.lam c₀) ξ ≠ 0 := fun c₀ ↦ by
    refine exists_kernel_point (w := fun c ↦ p.row (t c) c) fun hm ↦ h c₀ ?_
    obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hm
    exact ⟨μ, hμ.symm⟩
  choose ξ hξ0 hξ1 using hpt
  -- a generic combination of the four points
  set Q : MvPolynomial (Fin 4) F :=
    ∏ c, ∑ c', C (dotv (p.lam c) (ξ c')) * X c' with hQ
  have hQ0 : Q ≠ 0 := by
    rw [hQ, Finset.prod_ne_zero_iff]
    intro c _ h0
    have := congrArg (MvPolynomial.eval (Pi.single c 1)) h0
    simp only [map_sum, map_mul, eval_C, eval_X, map_zero] at this
    rw [Finset.sum_eq_single c (fun b _ hb ↦ by simp [hb])
      (by simp)] at this
    simp at this
    exact hξ1 c this
  obtain ⟨s, hs⟩ := exists_eval_ne_zero_iff.mpr hQ0
  refine ⟨∑ c', s c' • ξ c', fun c ↦ ?_, fun c ↦ ?_⟩
  · rw [dotv_sum]; simp [hξ0]
  · rw [dotv_sum]
    intro h0
    apply hs
    rw [hQ, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
    simp only [map_sum, map_mul, eval_C, eval_X]
    rw [← h0]; exact Finset.sum_congr rfl fun c' _ ↦ mul_comm _ _

/-! ## Minors -/

/-- The `5 × 5` minor on the columns `S` of `[f_c(·; t_c); λ_{c₀}]`. -/
def ExitParams.minorMat (p : ExitParams F) (t : Fin 4 → F) (c₀ : Fin 4) (S : Fin 5 → Fin 11) :
    Matrix (Fin 5) (Fin 5) F :=
  Matrix.of fun r s ↦ Fin.lastCases (p.lam c₀ (S s)) (fun c ↦ p.row (t c) c (S s)) r

theorem minorMat_eq (p : ExitParams F) (t : Fin 4 → F) (c₀ : Fin 4) (S : Fin 5 → Fin 11) :
    p.minorMat t c₀ S = Matrix.of fun r s ↦
      ![p.row (t 0) 0 (S s), p.row (t 1) 1 (S s), p.row (t 2) 2 (S s), p.row (t 3) 3 (S s),
        p.lam c₀ (S s)] r := by
  ext r s; fin_cases r <;> rfl

theorem notInSpan_of_det_ne_zero (p : ExitParams F) (t : Fin 4 → F) (c₀ : Fin 4)
    (S : Fin 5 → Fin 11) (h : (p.minorMat t c₀ S).det ≠ 0) : p.NotInSpan t c₀ := by
  rintro ⟨μ, hμ⟩
  apply h
  set M := p.minorMat t c₀ S
  have hrow : M (Fin.last 4) = ∑ k, (Fin.lastCases 0 μ k : F) • M k := by
    funext s
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_castSucc,
      Fin.lastCases_last, zero_mul, add_zero, Fin.lastCases_castSucc]
    simp only [M, ExitParams.minorMat, Matrix.of_apply, Fin.lastCases_last,
      Fin.lastCases_castSucc]
    rw [hμ]
    simp [Finset.sum_apply, Fin.sum_univ_four]
  have := Matrix.det_updateRow_sum M (Fin.last 4) (fun k ↦ (Fin.lastCases 0 μ k : F))
  rw [← hrow, Matrix.updateRow_eq_self, Fin.lastCases_last, zero_smul] at this
  exact this

/-- The minor as a matrix of polynomials in `t`. -/
def ExitParams.minorMatP (p : ExitParams F) (c₀ : Fin 4) (S : Fin 5 → Fin 11) :
    Matrix (Fin 5) (Fin 5) (MvPolynomial (Fin 4) F) :=
  Matrix.of fun r s ↦ Fin.lastCases (C (p.lam c₀ (S s)))
    (fun c ↦ exFaceVec (exitCoef (C p.g10 + X c * C p.g11) (C p.g20 + X c * C p.g21)
      (C p.h40 + X c * C p.h41) (C p.h50 + X c * C p.h51)) c (S s)) r

theorem eval_det_minorMatP (p : ExitParams F) (c₀ : Fin 4) (S : Fin 5 → Fin 11) (t : Fin 4 → F) :
    eval t (p.minorMatP c₀ S).det = (p.minorMat t c₀ S).det := by
  rw [RingHom.map_det]
  congr 1
  ext r s
  refine Fin.lastCases ?_ (fun c ↦ ?_) r
  · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, ExitParams.minorMatP,
      ExitParams.minorMat, Matrix.of_apply, Fin.lastCases_last, eval_C]
  · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, ExitParams.minorMatP,
      ExitParams.minorMat, Matrix.of_apply, Fin.lastCases_castSucc, ExitParams.row]
    fin_cases c <;> generalize S s = k <;> fin_cases k <;> simp [exFaceVec, exitCoef]

/-- **Exit independence from one nonzero minor per cube** (O2F-68, the assembly): if for every
`c₀` some `5 × 5` minor of `[f_c(·; t_c); λ_{c₀}]` is nonzero at some `t`, then there is a nonzero
polynomial `D` off whose zero set every `t` is the exit vector of some `ξ`. -/
theorem exitsIndep_of_minors [Infinite F] (p : ExitParams F)
    (h : ∀ c₀, ∃ (S : Fin 5 → Fin 11) (t : Fin 4 → F), (p.minorMat t c₀ S).det ≠ 0) :
    ∃ D : MvPolynomial (Fin 4) F, D ≠ 0 ∧ ∀ t, eval t D ≠ 0 →
      ∃ ξ : Fin 11 → F, (∀ c, dotv (p.row (t c) c) ξ = 0) ∧ ∀ c, dotv (p.lam c) ξ ≠ 0 := by
  choose S t₀ ht₀ using h
  refine ⟨∏ c₀, (p.minorMatP c₀ (S c₀)).det, ?_, fun t ht ↦ ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    intro c₀ _ h0
    apply ht₀ c₀
    rw [← eval_det_minorMatP, h0, map_zero]
  · refine exists_fibre_of_notInSpan p t fun c₀ ↦ notInSpan_of_det_ne_zero p t c₀ (S c₀) ?_
    rw [map_prod, Finset.prod_ne_zero_iff] at ht
    rw [← eval_det_minorMatP]
    exact ht c₀ (Finset.mem_univ _)

end

end IntegrableSystems.CubeType.O2ConjS1
