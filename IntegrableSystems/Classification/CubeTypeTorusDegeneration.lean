module

public import IntegrableSystems.Classification.CubeTypeTorusTwist
public import IntegrableSystems.Classification.CubeTypeGauge
public import IntegrableSystems.Classification.CubeTypeN2T0
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Torus degeneration: the extreme torus slices of a GA rule satisfy the cross identities

Write the torus weight of a squarefree monomial `∏_{v ∈ S} x_v` as
`torusWeight S = ∑_{v ∈ S} |v|` (vertex weights `0, 1, 1, 1, 2, 2, 2, 3` in the local order
`000, 100, 010, 001, 110, 101, 011, 111`). The lattice torus `x_v ↦ μ^{|v|} x_v` multiplies the
coefficient of `S` by `μ^{torusWeight S}` (`twist_residual`).

**Torus degeneration.** Over an infinite field, let `Q = residual c` be a multiaffine rule that
is homogeneous of some degree `d` (`c_S ≠ 0 → |S| = d`) and generically agreeing. If `w` is
at most (resp. at least) every torus weight of a nonzero coefficient, the torus slice
`torusSlice c w` (the monomials of weight exactly `w`) satisfies **all** cross identities
`crossPoly · i j = 0` (`crossVanish_torusSlice_low`, `crossVanish_torusSlice_high`).

Proof: `μ^{-w} τ_μ Q` has coefficients `c_S μ^{wt S - w}`, polynomial in `μ`. By torus
invariance of GA (`genericAgree_torusTwist_iff`) and the all-pairs cross vanishing
(`crossPoly_eq_zero_of_genericAgree`), each cross value of this family, a polynomial in `μ`
(`crossG` over `K[X]`), vanishes at every `μ ≠ 0`, hence identically, hence at `μ = 0`, where
the family is the slice (`crossG_homogC_zeroPart`).

Polynomial form: `crossVanish_weightedHomogeneousComponent_low/_high` for
`weightedHomogeneousComponent torusVertexWeight w P` of a multiaffine homogeneous `P` with
`GenericAgree (evalP P)`.

Regularity (`regPoly ≠ 0`) does **not** pass to the slice: the conclusion is cross vanishing
(`CrossVanish`), not `GenericAgree`. Scope: a necessary condition for GA; no classification,
no O2 or BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function Finset MvPolynomial Multiaffine

variable {K : Type*} [Field K]

/-! ## Torus weights and slices -/

/-- The vertex weight `|v|` in the local order `000, 100, 010, 001, 110, 101, 011, 111`. -/
def torusVertexWeight : Fin 8 → ℕ := ![0, 1, 1, 1, 2, 2, 2, 3]

/-- The torus weight of a squarefree monomial: the sum of its vertex weights. -/
def torusWeight (S : Finset (Fin 8)) : ℕ := ∑ v ∈ S, torusVertexWeight v

/-- The torus slice of weight `w`: the coefficients of the monomials of torus weight `w`. -/
def torusSlice (c : Coefficients (Fin 8) K) (w : ℕ) : Coefficients (Fin 8) K :=
  fun S ↦ if torusWeight S = w then c S else 0

/-- **Cross vanishing**: every cleared cross polynomial `C_ij` vanishes (no regularity). -/
def CrossVanish (Q : (Fin 8 → K) → K) : Prop := ∀ i j : Fin 4, crossPoly Q i j = 0

theorem crossVanish_of_genericAgree [Infinite K] {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q)
    (h : GenericAgree Q) : CrossVanish Q :=
  fun i j ↦ crossPoly_eq_zero_of_genericAgree hQ h i j

theorem weightChar_eq_pow (μ : K) (v : Fin 8) : weightChar μ v = μ ^ torusVertexWeight v := by
  fin_cases v <;> simp [weightChar, torusVertexWeight]

/-- The torus twist of a residual multiplies the coefficient of `S` by `μ^{torusWeight S}`. -/
theorem twist_residual (μ : K) (c : Coefficients (Fin 8) K) :
    twist (weightChar μ) (residual c) = residual fun S ↦ c S * μ ^ torusWeight S := by
  funext f
  simp only [twist, residual, Multiaffine.monomial, torusWeight, weightChar_eq_pow,
    prod_mul_distrib, prod_pow_eq_pow_sum]
  exact sum_congr rfl fun S _ ↦ by ring

/-- A coefficient vector supported in degree `d` gives a homogeneous residual. -/
theorem residual_smul_of_card {c : Coefficients (Fin 8) K} {d : ℕ}
    (hc : ∀ S, c S ≠ 0 → S.card = d) (a : K) (f : Fin 8 → K) :
    residual c (fun j ↦ a * f j) = a ^ d * residual c f := by
  simp only [residual, Multiaffine.monomial, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  by_cases h : c S = 0
  · simp [h]
  · rw [prod_mul_distrib, prod_const, hc S h]
    ring

/-- GA of a homogeneous residual gives cross vanishing of each of its torus twists. -/
theorem crossVanish_residual_torus [Infinite K] {c : Coefficients (Fin 8) K} {d : ℕ}
    (hc : ∀ S, c S ≠ 0 → S.card = d) (hg : GenericAgree (residual c)) {μ : K} (hμ : μ ≠ 0) :
    CrossVanish (residual fun S ↦ c S * μ ^ torusWeight S) := by
  rw [← twist_residual]
  exact crossVanish_of_genericAgree (multiAffine_twist _ (residual_multiAffine c))
    ((genericAgree_torusTwist_iff hμ (residual_multiAffine c) (residual_smul_of_card hc)).mpr hg)

/-! ## The polynomial-in-`μ` argument -/

theorem homog_residual_eq (c : Coefficients (Fin 8) K) :
    homog (A := K) (residual c) = homogC c := by
  funext n d
  rw [homog_residual]
  rfl

theorem eval_crossPoly_residual (c : Coefficients (Fin 8) K) (z : Fin 11 → K) (i j : Fin 4) :
    eval z (crossPoly (residual c) i j) = crossG (homogC c) z 1 i j := by
  rw [eval_crossPoly_eq_crossG, homog_residual_eq]

theorem crossG_eq_zero_of_crossVanish {c : Coefficients (Fin 8) K}
    (h : CrossVanish (residual c)) (z : Fin 11 → K) (i j : Fin 4) :
    crossG (homogC c) z 1 i j = 0 := by
  rw [← eval_crossPoly_residual, h i j, map_zero]

open Polynomial in
/-- **Degeneration of a polynomial family.** Over an infinite field, if the cross value of the
coefficient family `c_S t^{p S}` vanishes at every `t ≠ 0`, it vanishes at `t = 0`, where the
family keeps exactly the coefficients with `p S = 0`. -/
theorem crossG_homogC_zeroPart [Infinite K] (c : Finset (Fin 8) → K) (p : Finset (Fin 8) → ℕ)
    (z : Fin 11 → K) (i j : Fin 4)
    (h : ∀ t : K, t ≠ 0 → crossG (homogC fun S ↦ c S * t ^ p S) z 1 i j = 0) :
    crossG (homogC fun S ↦ if p S = 0 then c S else 0) z 1 i j = 0 := by
  set F : K[X] := crossG (homogC fun S ↦ Polynomial.C (c S) * Polynomial.X ^ p S)
    (fun k ↦ Polynomial.C (z k)) 1 i j with hF
  have hev : ∀ t : K, F.eval t = crossG (homogC fun S ↦ c S * t ^ p S) z 1 i j := by
    intro t
    rw [hF, ← Polynomial.coe_evalRingHom, crossG_map _ _ _ (fun n e ↦ homogC_map _ _ n e)]
    simp only [coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Pi.one_apply, Polynomial.eval_one]
    rfl
  have hF0 : F = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (fun t ht ↦ ?_) (Set.finite_singleton (0 : K)).infinite_compl
    have ht0 : t ≠ 0 := ht
    show F.IsRoot t
    rw [Polynomial.IsRoot, hev, h t ht0]
  have h0 := hev 0
  rw [hF0, Polynomial.eval_zero] at h0
  refine Eq.trans ?_ h0.symm
  congr 2
  funext S
  split_ifs with hS
  · rw [hS, pow_zero, mul_one]
  · rw [zero_pow hS, mul_zero]

/-! ## The extreme slices -/

/-- **Torus degeneration, lowest slice.** Over an infinite field, for a homogeneous GA residual
`residual c` and `w` at most every torus weight of a nonzero coefficient, the weight-`w` slice
satisfies every cross identity. -/
theorem crossVanish_torusSlice_low [Infinite K] {c : Coefficients (Fin 8) K} {d w : ℕ}
    (hc : ∀ S, c S ≠ 0 → S.card = d) (hlow : ∀ S, c S ≠ 0 → w ≤ torusWeight S)
    (hg : GenericAgree (residual c)) : CrossVanish (residual (torusSlice c w)) := by
  intro i j
  apply MvPolynomial.funext
  intro z
  rw [map_zero, eval_crossPoly_residual]
  have hs : torusSlice c w = fun S ↦ if torusWeight S - w = 0 then c S else 0 := by
    funext S
    by_cases h0 : c S = 0
    · simp [torusSlice, h0]
    · have := hlow S h0
      simp only [torusSlice]
      split_ifs <;> first | rfl | omega
  rw [hs]
  refine crossG_homogC_zeroPart c (fun S ↦ torusWeight S - w) z i j fun t ht ↦ ?_
  have hfun : (homogC fun S ↦ c S * t ^ (torusWeight S - w)) =
      fun n e ↦ (t⁻¹) ^ w * homogC (fun S ↦ c S * t ^ torusWeight S) n e := by
    funext n e
    simp only [homogC, mul_sum]
    refine sum_congr rfl fun S _ ↦ ?_
    by_cases h0 : c S = 0
    · simp [h0]
    · rw [pow_sub₀ t ht (hlow S h0), inv_pow]
      ring
  rw [hfun, crossG_coeff_smul _ _ (pairHomog_homogC _),
    crossG_eq_zero_of_crossVanish (crossVanish_residual_torus hc hg ht), mul_zero]

/-- **Torus degeneration, highest slice.** Over an infinite field, for a homogeneous GA
residual `residual c` and `w` at least every torus weight of a nonzero coefficient, the
weight-`w` slice satisfies every cross identity. -/
theorem crossVanish_torusSlice_high [Infinite K] {c : Coefficients (Fin 8) K} {d w : ℕ}
    (hc : ∀ S, c S ≠ 0 → S.card = d) (hhigh : ∀ S, c S ≠ 0 → torusWeight S ≤ w)
    (hg : GenericAgree (residual c)) : CrossVanish (residual (torusSlice c w)) := by
  intro i j
  apply MvPolynomial.funext
  intro z
  rw [map_zero, eval_crossPoly_residual]
  have hs : torusSlice c w = fun S ↦ if w - torusWeight S = 0 then c S else 0 := by
    funext S
    by_cases h0 : c S = 0
    · simp [torusSlice, h0]
    · have := hhigh S h0
      simp only [torusSlice]
      split_ifs <;> first | rfl | omega
  rw [hs]
  refine crossG_homogC_zeroPart c (fun S ↦ w - torusWeight S) z i j fun t ht ↦ ?_
  have hfun : (homogC fun S ↦ c S * t ^ (w - torusWeight S)) =
      fun n e ↦ t ^ w * homogC (fun S ↦ c S * t⁻¹ ^ torusWeight S) n e := by
    funext n e
    simp only [homogC, mul_sum]
    refine sum_congr rfl fun S _ ↦ ?_
    by_cases h0 : c S = 0
    · simp [h0]
    · rw [pow_sub₀ t ht (hhigh S h0), inv_pow]
      ring
  rw [hfun, crossG_coeff_smul _ _ (pairHomog_homogC _),
    crossG_eq_zero_of_crossVanish (crossVanish_residual_torus hc hg (inv_ne_zero ht)), mul_zero]

/-! ## Polynomial form -/

theorem weight_squarefreeExponent (S : Finset (Fin 8)) :
    Finsupp.weight torusVertexWeight (squarefreeExponent S) = torusWeight S := by
  rw [Finsupp.weight_apply, Finsupp.sum, squarefreeExponent_support, torusWeight]
  refine sum_congr rfl fun v hv ↦ ?_
  simp [squarefreeExponent_apply, hv]

theorem degree_squarefreeExponent (S : Finset (Fin 8)) :
    (squarefreeExponent S).degree = S.card := by
  simp [Finsupp.degree_apply, squarefreeExponent_support, squarefreeExponent_apply]

/-- A multiaffine polynomial evaluates to the residual of its recovered coefficients. -/
theorem evalP_eq_residual {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) :
    evalP P = residual (recover P) := by
  funext f
  rw [evalP, ← Multiaffine.eval_polynomial, Multiaffine.polynomial_recover P hP]

theorem polyMA_weightedHomogeneousComponent {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (w : ℕ) : PolyMA (weightedHomogeneousComponent torusVertexWeight w P) := by
  intro v
  refine degreeOf_le_iff.mpr fun m hm ↦ ?_
  have hm' : m ∈ P.support := by
    rw [mem_support_iff, coeff_weightedHomogeneousComponent] at hm
    split_ifs at hm
    · exact mem_support_iff.mpr hm
    · exact absurd rfl hm
  exact (le_degreeOf_of_mem_support v hm').trans (hP v)

theorem recover_weightedHomogeneousComponent (P : MvPolynomial (Fin 8) K) (w : ℕ) :
    recover (weightedHomogeneousComponent torusVertexWeight w P) = torusSlice (recover P) w := by
  funext S
  simp only [recover, coeff_weightedHomogeneousComponent, weight_squarefreeExponent, torusSlice]

private theorem card_of_recover {P : MvPolynomial (Fin 8) K} {d : ℕ} (hh : P.IsHomogeneous d)
    (S : Finset (Fin 8)) (hS : recover P S ≠ 0) : S.card = d := by
  by_contra hc
  exact hS (hh.coeff_eq_zero (by rw [degree_squarefreeExponent]; exact hc))

/-- **Torus degeneration, polynomial form, lowest slice.** Over an infinite field, let `P` be
multiaffine and homogeneous with `GenericAgree (evalP P)`, and let `w` be at most the torus
weight of every monomial of `P`. Then the torus-weight-`w` component of `P` satisfies every
cross identity. -/
theorem crossVanish_weightedHomogeneousComponent_low [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) {d : ℕ} (hh : P.IsHomogeneous d) (hg : GenericAgree (evalP P)) {w : ℕ}
    (hlow : ∀ m ∈ P.support, w ≤ Finsupp.weight torusVertexWeight m) :
    CrossVanish (evalP (weightedHomogeneousComponent torusVertexWeight w P)) := by
  rw [evalP_eq_residual (polyMA_weightedHomogeneousComponent hP w),
    recover_weightedHomogeneousComponent]
  rw [evalP_eq_residual hP] at hg
  refine crossVanish_torusSlice_low (card_of_recover hh) (fun S hS ↦ ?_) hg
  rw [← weight_squarefreeExponent]
  exact hlow _ (mem_support_iff.mpr hS)

/-- **Torus degeneration, polynomial form, highest slice.** Over an infinite field, let `P` be
multiaffine and homogeneous with `GenericAgree (evalP P)`, and let `w` be at least the torus
weight of every monomial of `P`. Then the torus-weight-`w` component of `P` satisfies every
cross identity. -/
theorem crossVanish_weightedHomogeneousComponent_high [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) {d : ℕ} (hh : P.IsHomogeneous d) (hg : GenericAgree (evalP P)) {w : ℕ}
    (hhigh : ∀ m ∈ P.support, Finsupp.weight torusVertexWeight m ≤ w) :
    CrossVanish (evalP (weightedHomogeneousComponent torusVertexWeight w P)) := by
  rw [evalP_eq_residual (polyMA_weightedHomogeneousComponent hP w),
    recover_weightedHomogeneousComponent]
  rw [evalP_eq_residual hP] at hg
  refine crossVanish_torusSlice_high (card_of_recover hh) (fun S hS ↦ ?_) hg
  rw [← weight_squarefreeExponent]
  exact hhigh _ (mem_support_iff.mpr hS)

end IntegrableSystems.CubeType
