module

public import IntegrableSystems.Classification.CubeTypeO2Thm5Statement

/-!
# Theorem 5, layer 1: the first jet at a regular diagonal root lies in the Segre cone

Notes `docs/conjectures/o2-thm5-lean.md` (layer 1); jet tower `docs/conjectures/o2-jet-tower.md`
§4 (Theorem 3).

Let `R` be multi-affine and GA, with a diagonal root `t` (`R(t, …, t) = 0`) at which
`∂₇R ≠ 0`. Then the gradient `c_v = ∂_vR(t, …, t)` is rank one (`RankOne c`, the Segre
relations `c₁c₇ = c₄c₅`, `c₂c₇ = c₄c₆`, `c₃c₇ = c₅c₆`, `c₀c₇ = c₁c₆`): the first jet is GA.

*Proof (degeneration).* For `ε ≠ 0` the rule `R_ε(x) = ε⁻¹ R(t + εx)` is a declared image of `R`
(constant affine pullback and a scalar), so it is GA and its cross polynomials vanish. The cross
polynomials depend on a multi-affine rule only through its `256` values at the `0/1` vertices,
polynomially and functorially in the coefficient ring (`crossPolyV`, `map_crossPolyV`). The
vertex values of `R_ε` are polynomials in `ε` (`vTab`), whose value at `ε = 0` is the linear
form `x ↦ ∑ c_v x_v` (`coeff_one_aeval_line`). A polynomial in `ε` vanishing at every `ε ≠ 0`
vanishes at `0`, so the cross polynomials of the linear rule vanish; its slope is the constant
`c₇ ≠ 0`, so it is GA, hence rank one (`genericAgree_affineLinear_iff`).

* **`crossPolyV_vTab_eq_zero`**: the whole dilation jet tower of a GA rule at a diagonal root
  vanishes over `K[ε]` (all jets `Jₙ`, `n ≥ 0`).
* **`rankOne_grad_of_genericAgree`**: the statement above.
* **`regJet_firstJet`**: under `RegJet`, the gradient at the root is rank one with all eight
  entries nonzero (the torus stratum `pqr ≠ 0` of the Segre cone).

Not claimed: the higher layers of Theorem 5 (see the notes), O2, BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm5Segre

open Function Finset MvPolynomial

noncomputable section

/-! ## Cross polynomials from a table of vertex values, over any commutative ring -/

section Table

variable {A : Type*} [CommRing A]

/-- Boolean homogenization from a table of vertex values. -/
def homogV (V : Finset (Fin 8) → A) (n d : Fin 8 → MvPolynomial (Fin 11) A) :
    MvPolynomial (Fin 11) A :=
  ∑ S : Finset (Fin 8), C (V S) * ((∏ j ∈ S, n j) * ∏ j ∈ Sᶜ, (d j - n j))

/-- The seven variables of lower face `ℓ` followed by a last entry `c`. -/
def lowerVecV (c : MvPolynomial (Fin 11) A) : Fin 4 → Fin 8 → MvPolynomial (Fin 11) A :=
  ![![X 0, X 1, X 2, X 3, X 5, X 6, X 8, c],
    ![X 0, X 1, X 2, X 4, X 5, X 7, X 9, c],
    ![X 0, X 1, X 3, X 4, X 6, X 7, X 10, c],
    ![X 0, X 2, X 3, X 4, X 8, X 9, X 10, c]]

variable (V : Finset (Fin 8) → A)

def lowerBV (ℓ : Fin 4) : MvPolynomial (Fin 11) A := homogV V (lowerVecV 0 ℓ) 1

def lowerAV (ℓ : Fin 4) : MvPolynomial (Fin 11) A := homogV V (lowerVecV 1 ℓ) 1 - lowerBV V ℓ

def upperNV (c : MvPolynomial (Fin 11) A) : Fin 4 → Fin 8 → MvPolynomial (Fin 11) A :=
  ![![X 1, X 5, X 6, X 7, -lowerBV V 0, -lowerBV V 1, -lowerBV V 2, c],
    ![X 2, X 5, X 8, X 9, -lowerBV V 0, -lowerBV V 1, -lowerBV V 3, c],
    ![X 3, X 6, X 8, X 10, -lowerBV V 0, -lowerBV V 2, -lowerBV V 3, c],
    ![X 4, X 7, X 9, X 10, -lowerBV V 1, -lowerBV V 2, -lowerBV V 3, c]]

def upperDV (c : MvPolynomial (Fin 11) A) : Fin 4 → Fin 8 → MvPolynomial (Fin 11) A :=
  ![![1, 1, 1, 1, lowerAV V 0, lowerAV V 1, lowerAV V 2, c],
    ![1, 1, 1, 1, lowerAV V 0, lowerAV V 1, lowerAV V 3, c],
    ![1, 1, 1, 1, lowerAV V 0, lowerAV V 2, lowerAV V 3, c],
    ![1, 1, 1, 1, lowerAV V 1, lowerAV V 2, lowerAV V 3, c]]

def upperBV (i : Fin 4) : MvPolynomial (Fin 11) A := homogV V (upperNV V 0 i) (upperDV V 1 i)

def upperAV (i : Fin 4) : MvPolynomial (Fin 11) A := homogV V (upperNV V 1 i) (upperDV V 0 i)

/-- The cross polynomial from a table. -/
def crossPolyV (i j : Fin 4) : MvPolynomial (Fin 11) A :=
  upperBV V i * upperAV V j - upperBV V j * upperAV V i

variable {B : Type*} [CommRing B] (φ : A →+* B)

theorem map_homogV (n d : Fin 8 → MvPolynomial (Fin 11) A) :
    map φ (homogV V n d) = homogV (φ ∘ V) (fun j ↦ map φ (n j)) (fun j ↦ map φ (d j)) := by
  simp [homogV, map_sum, map_prod, map_mul, map_sub]

theorem map_lowerVecV (c : MvPolynomial (Fin 11) A) (ℓ : Fin 4) :
    (fun j ↦ map φ (lowerVecV c ℓ j)) = lowerVecV (map φ c) ℓ := by
  funext j; fin_cases ℓ <;> fin_cases j <;> simp [lowerVecV]

theorem map_lowerBV (ℓ : Fin 4) : map φ (lowerBV V ℓ) = lowerBV (φ ∘ V) ℓ := by
  rw [lowerBV, map_homogV, map_lowerVecV, map_zero, lowerBV]
  congr 1; funext j; simp

theorem map_lowerAV (ℓ : Fin 4) : map φ (lowerAV V ℓ) = lowerAV (φ ∘ V) ℓ := by
  rw [lowerAV, map_sub, map_homogV, map_lowerVecV, map_one, map_lowerBV, lowerAV]
  congr 2; funext j; simp

theorem map_upperNV (c : MvPolynomial (Fin 11) A) (i : Fin 4) :
    (fun j ↦ map φ (upperNV V c i j)) = upperNV (φ ∘ V) (map φ c) i := by
  funext j; fin_cases i <;> fin_cases j <;> simp [upperNV, map_lowerBV]

theorem map_upperDV (c : MvPolynomial (Fin 11) A) (i : Fin 4) :
    (fun j ↦ map φ (upperDV V c i j)) = upperDV (φ ∘ V) (map φ c) i := by
  funext j; fin_cases i <;> fin_cases j <;> simp [upperDV, map_lowerAV]

theorem map_upperBV (i : Fin 4) : map φ (upperBV V i) = upperBV (φ ∘ V) i := by
  rw [upperBV, map_homogV, map_upperNV, map_upperDV, map_zero, map_one, upperBV]

theorem map_upperAV (i : Fin 4) : map φ (upperAV V i) = upperAV (φ ∘ V) i := by
  rw [upperAV, map_homogV, map_upperNV, map_upperDV, map_zero, map_one, upperAV]

/-- **Functoriality**: the cross polynomial of a table commutes with ring maps. -/
theorem map_crossPolyV (i j : Fin 4) : map φ (crossPolyV V i j) = crossPolyV (φ ∘ V) i j := by
  simp only [crossPolyV, map_sub, map_mul, map_upperBV, map_upperAV]

end Table

variable {K : Type*} [Field K]

/-- The cross polynomial of `Q` is the table cross polynomial of its vertex values. -/
theorem crossPoly_eq_crossPolyV (Q : (Fin 8 → K) → K) (i j : Fin 4) :
    crossPoly Q i j = crossPolyV (fun S ↦ Q (boolVec S)) i j := rfl

/-! ## Polynomials in `ε` vanishing off `0` -/

theorem eq_zero_of_forall_ne_map_eval [Infinite K] {P : MvPolynomial (Fin 11) (Polynomial K)}
    (h : ∀ ε : K, ε ≠ 0 → map (Polynomial.evalRingHom ε) P = 0) : P = 0 := by
  refine MvPolynomial.ext _ _ fun m ↦ ?_
  show P.coeff m = 0
  refine Polynomial.eq_zero_of_infinite_isRoot (P.coeff m) ?_
  refine (Set.infinite_univ.sdiff (Set.finite_singleton (0 : K))).mono fun ε hε ↦ ?_
  have hε' : ε ≠ 0 := fun e ↦ hε.2 e
  have := congrArg (fun Q : MvPolynomial (Fin 11) K ↦ Q.coeff m) (h ε hε')
  rw [coeff_map] at this
  exact this

theorem map_eval_zero_eq_zero_of_forall_ne [Infinite K]
    {P : MvPolynomial (Fin 11) (Polynomial K)}
    (h : ∀ ε : K, ε ≠ 0 → map (Polynomial.evalRingHom ε) P = 0) :
    map (Polynomial.evalRingHom 0) P = 0 := by
  rw [eq_zero_of_forall_ne_map_eval h, map_zero]

/-! ## The line through the diagonal point -/

/-- The polynomial `ε ↦ R(t + ε b)`. -/
def linePoly (R : MvPolynomial (Fin 8) K) (t : K) (b : Fin 8 → K) : Polynomial K :=
  aeval (fun v ↦ Polynomial.C t + Polynomial.C (b v) * Polynomial.X) R

theorem eval_linePoly (R : MvPolynomial (Fin 8) K) (t : K) (b : Fin 8 → K) (ε : K) :
    (linePoly R t b).eval ε = eval (fun v ↦ t + b v * ε) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp [linePoly]
  | add p q hp hq => simp only [linePoly, map_add, Polynomial.eval_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [linePoly, map_mul, Polynomial.eval_mul, aeval_X, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, eval_X] at hp ⊢
    rw [hp]

/-- The first-order coefficient of the line polynomial is the derivative along `b`. -/
theorem coeff_one_linePoly (R : MvPolynomial (Fin 8) K) (t : K) (b : Fin 8 → K) :
    (linePoly R t b).coeff 1 = ∑ v, b v * eval (fun _ ↦ t) (pderiv v R) := by
  induction R using MvPolynomial.induction_on with
  | C a =>
    simp [linePoly]
  | add p q hp hq =>
    simp only [linePoly, map_add, Polynomial.coeff_add] at hp hq ⊢
    rw [hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [mul_add]
  | mul_X p n hp =>
    have h0 : (linePoly p t b).coeff 0 = MvPolynomial.eval (fun _ ↦ t) p := by
      rw [Polynomial.coeff_zero_eq_eval_zero, eval_linePoly]; simp
    have hd : ∀ v, MvPolynomial.eval (fun _ ↦ t) (pderiv v (p * X n)) =
        MvPolynomial.eval (fun _ ↦ t) (pderiv v p) * t +
          if n = v then MvPolynomial.eval (fun _ ↦ t) p else 0 := fun v ↦ by
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
        eval_X]
      by_cases h : n = v
      · subst h; simp; ring
      · simp [h]; ring
    simp only [linePoly, map_mul, aeval_X] at hp h0 ⊢
    rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C, ← mul_assoc,
      Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, hp, h0]
    simp only [hd, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun v _ ↦ by ring
    · ring

/-- The table of vertex values of `ε⁻¹ R(t + ε x)`, as polynomials in `ε`. -/
def vTab (R : MvPolynomial (Fin 8) K) (t : K) (S : Finset (Fin 8)) : Polynomial K :=
  (linePoly R t (boolVec S)).divX

theorem eval_vTab {R : MvPolynomial (Fin 8) K} {t : K} (h0 : eval (fun _ ↦ t) R = 0)
    (S : Finset (Fin 8)) {ε : K} (hε : ε ≠ 0) :
    (vTab R t S).eval ε = ε⁻¹ * eval (fun v ↦ t + boolVec S v * ε) R := by
  have hc : (linePoly R t (boolVec S)).coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_linePoly]; simpa using h0
  have e := congrArg (Polynomial.eval ε) (Polynomial.divX_mul_X_add (linePoly R t (boolVec S)))
  rw [hc, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    add_zero, eval_linePoly] at e
  rw [vTab, ← e]
  field_simp

theorem eval_zero_vTab (R : MvPolynomial (Fin 8) K) (t : K) (S : Finset (Fin 8)) :
    (vTab R t S).eval 0 = ∑ v, boolVec S v * MvPolynomial.eval (fun _ ↦ t) (pderiv v R) := by
  rw [vTab, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_divX, zero_add,
    coeff_one_linePoly]

/-! ## The degeneration -/

/-- The gradient at the diagonal point. -/
def grad (R : MvPolynomial (Fin 8) K) (t : K) : Fin 8 → K :=
  fun v ↦ eval (fun _ ↦ t) (pderiv v R)

theorem linear_eq_sum (b f : Fin 8 → K) : linear b f = ∑ v, f v * b v := by
  simp [linear, Fin.sum_univ_eight, mul_comm]

/-- The scaled translate `ε⁻¹ R(t + ε x)` as a polynomial. -/
def scaledTr (R : MvPolynomial (Fin 8) K) (t ε : K) : MvPolynomial (Fin 8) K :=
  C ε⁻¹ * cubePull R (fun _ ↦ (ε, t, 0, 1))

theorem eval_scaledTr {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (t ε : K) (x : Fin 8 → K) :
    eval x (scaledTr R t ε) = ε⁻¹ * eval (fun v ↦ t + x v * ε) R := by
  have e : cubePull R (fun _ ↦ (ε, t, 0, 1)) =
      aeval (fun k ↦ C ε * X k + C t) R := by
    conv_rhs => rw [← Multiaffine.polynomial_recover R hR]
    simp [cubePull, Multiaffine.polynomial, Multiaffine.recover, map_sum, map_prod]
  rw [scaledTr, map_mul, eval_C, e, O2GuardPoleSquare.eval_aeval_gen]
  have : (fun s ↦ MvPolynomial.eval x (C ε * X s + C t)) = fun v ↦ t + x v * ε := by
    funext v; simp; ring
  rw [this]

theorem polyMA_scaledTr {R : MvPolynomial (Fin 8) K} (t ε : K) : PolyMA (scaledTr R t ε) :=
  fun v ↦ (degreeOf_C_mul_le _ v _).trans (polyMA_cubePull R _ v)

theorem genericAgree_scaledTr [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hG : GenericAgree (evalP R)) (t : K) {ε : K} (hε : ε ≠ 0) :
    GenericAgree (evalP (scaledTr R t ε)) := by
  obtain ⟨v, hv⟩ := O2GuardQuotient.exists_regular_of_genericAgree hG
  have h1 : U0DeclEquiv (evalP R) (evalP (cubePull R (fun _ ↦ (ε, t, 0, 1)))) :=
    Relation.EqvGen.rel _ _ (u0DeclStep_cubePull_const hR (g := (ε, t, 0, 1))
      (by simp [gdet, hε]) ⟨v, hv, fun x _ ↦ by simpa using hε⟩)
  have h2 := O2SepLevelTwist.u0DeclEquiv_C_mul (polyMA_cubePull R (fun _ ↦ (ε, t, 0, 1)))
    (inv_ne_zero hε)
  exact (genericAgree_iff_of_u0DeclEquiv (Relation.EqvGen.trans _ _ _ h1 h2)).mp hG

/-- **The dilation jet tower vanishes** (Theorem 1(2) of the jet tower, in dilation form): for a
GA multi-affine `R` with a diagonal root `t`, the cross polynomials of the table
`ε ↦ ε⁻¹ R(t + ε x)` vanish as polynomials over `K[ε]`. The coefficient of `εⁿ` is the jet
`Jₙ` at the root; every one of them is zero. -/
theorem crossPolyV_vTab_eq_zero [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hG : GenericAgree (evalP R)) {t : K} (h0 : eval (fun _ ↦ t) R = 0) (j : Fin 4) :
    crossPolyV (vTab R t) 0 j = 0 := by
  refine eq_zero_of_forall_ne_map_eval fun ε hε ↦ ?_
  rw [map_crossPolyV]
  have hGε := genericAgree_scaledTr hR hG t hε
  have hc := (genericAgree_iff (multiAffine_evalP (polyMA_scaledTr (R := R) t ε))).mp hGε
  have htabε : (Polynomial.evalRingHom ε) ∘ vTab R t =
      fun S ↦ evalP (scaledTr R t ε) (boolVec S) := by
    funext S
    simp only [comp_apply, Polynomial.coe_evalRingHom, evalP, eval_scaledTr hR,
      eval_vTab h0 S hε]
  rw [htabε, ← crossPoly_eq_crossPolyV]
  fin_cases j
  · simp [crossPoly]
  · exact hc.2.1
  · exact hc.2.2.1
  · exact hc.2.2.2

/-- **Layer 1 (Theorem 3 at a regular diagonal root)**: for a GA multi-affine `R` with a
diagonal root `t` and `∂₇R(t, …, t) ≠ 0`, the gradient there is rank one (the Segre
relations). -/
theorem rankOne_grad_of_genericAgree [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hG : GenericAgree (evalP R)) {t : K} (h0 : eval (fun _ ↦ t) R = 0)
    (h7 : grad R t 7 ≠ 0) : RankOne (grad R t) := by
  set c := grad R t
  set Q₀ : (Fin 8 → K) → K := fun f ↦ 0 + linear c f
  have hQ₀ : MultiAffine Q₀ := affineLinear_multiAffine 0 c
  have htab : (fun S ↦ Q₀ (boolVec S)) = (Polynomial.evalRingHom 0) ∘ vTab R t := by
    funext S
    simp only [Q₀, comp_apply, Polynomial.coe_evalRingHom, zero_add, linear_eq_sum]
    rw [eval_zero_vTab]
    rfl
  have hcross : ∀ j, crossPoly Q₀ 0 j = 0 := fun j ↦ by
    rw [crossPoly_eq_crossPolyV, htab, ← map_crossPolyV, crossPolyV_vTab_eq_zero hR hG h0,
      map_zero]
  have hGA : GenericAgree Q₀ := by
    rw [genericAgree_iff hQ₀]
    refine ⟨fun h ↦ ?_, hcross 1, hcross 2, hcross 3⟩
    have hz := (eval_regPoly_ne_zero_iff hQ₀ 0).mpr
      (eightSlopeRegular_of_slope_eq h7 (slope_affineLinear 0 c) _)
    rw [h, map_zero] at hz
    exact hz rfl
  exact ((genericAgree_affineLinear_iff 0 c).mp hGA).2

/-- **Layer 1 under `RegJet`**: a GA multi-affine `R` with a regular diagonal root `t` whose
eight partial derivatives are nonzero has a rank-one gradient there with all entries nonzero:
the first jet lies in the torus stratum of the Segre cone. -/
theorem regJet_firstJet [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hG : GenericAgree (evalP R)) (hJ : O2MainConditional.RegJet R) :
    ∃ t : K, eval (fun _ ↦ t) R = 0 ∧ (∀ v, grad R t v ≠ 0) ∧ RankOne (grad R t) := by
  obtain ⟨t, h0, hv⟩ := hJ
  exact ⟨t, h0, hv, rankOne_grad_of_genericAgree hR hG h0 (hv 7)⟩

end

end IntegrableSystems.CubeType.O2Thm5Segre
