module

public import IntegrableSystems.Classification.CubeTypeConjEBlowupMulti

/-!
# Conjecture E, Theorem T(i): the star test at a first-order singular root

Theorem T(i) of `docs/conjectures/o2-conjecture-E.md` (Round 2, §R5.1). Let `P = B + A·X₇` be
multiaffine and cross-vanishing with `A(0) = B(0) = 0` (the root `t = 0` is singular). Write
`L` for the linear part of `B` and `A₁` for the linear part of `A` (at a first-order singular
root `L` is the linear end `in₀(P)`, which has no `X₇`). If the star map
`ζ ↦ (−L(ζ_ℓ)/A₁(ζ_ℓ))_{ℓ = 0..3}` has rank 4, then `L|_{X₄,X₅,X₆}` and `A₁|_{X₄,X₅,X₆}` are
linearly dependent: `m₄₅ = m₄₆ = m₅₆ = 0`, `m_{jv} = l_j a_v − l_v a_j`.

* `endL R v`, `endA R v`: the coefficients of `X_v` in `B = constPoly R` and `A = slopePoly R`,
  i.e. the columns `c_v = (l_v, a_v)` of the note; `endL_seven`, `endA_seven`: both vanish at
  `v = 7`.
* `cubeForm c ℓ ζ = ∑_{j<7} c_j ζ_{ℓ,j}`: a linear form evaluated at the seven coordinates of
  lower cube `ℓ` of `ζ ∈ K¹¹`; `L(ζ_ℓ) = cubeForm (endL R) ℓ ζ`.
* `foB_zero`, `foA_zero`: at `z = 0` the differentials `dB_ℓ`, `dA_ℓ` of the lower cubes are
  `L(ζ_ℓ)`, `A₁(ζ_ℓ)`.
* `StarRank R`: the star map has rank 4 at some point, in the chart-free form of
  `FirstOrderRank` (a nonzero `4 × 4` determinant of `det(p_ℓ(ζ₀), p_ℓ(ξ_m))`,
  `p_ℓ = (−L(·_ℓ), A₁(·_ℓ))`); where `A₁(ζ₀_ℓ) ≠ 0` the entry is `−A₁(ζ₀_ℓ)²` times the
  derivative of `−L(ζ_ℓ)/A₁(ζ_ℓ)` at `ζ₀` in direction `ξ_m`.
* `theoremT_i` (**Theorem T(i)**).

Proof: Lemma C_S with `S` all four cubes at `z = 0` and its corollary
(`crossRep_eq_zero_of_firstOrderRank`) give the four upper forms
`R(X₄, X₅, X₆; X₇) = P(0,0,0,0,X₄,X₅,X₆,X₇)` with four free values; choosing two of the free
values nonzero, each in exactly one of two upper cubes, and extracting the bilinear coefficient
gives `m₄₆` (upper cubes 1, 4), `m₅₆` (1, 3) and `m₄₅` (2, 4). The note routes this through
Lemma D_S; the direct coefficient extraction gives the same conclusion.

Relation to the note: the note assumes `L, A₁` independent; this is not needed (without it the
conclusion is weaker than a contradiction but still true). Characteristic zero is used through
the corollary of Lemma C_S. No irreducibility. Scope: Theorem T(i) only; not T(ii), not
Conjecture E, not O2 or BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.ConjE

open Function MvPolynomial

variable {K : Type*} [Field K]

/-! ## Lines in a general polynomial ring -/

section GenLine

variable {σ : Type*} [Fintype σ]

/-- The line `t ↦ z + t v` with coordinates in `K[t]`. -/
noncomputable def lineG (z v : σ → K) : σ → Polynomial K :=
  fun k ↦ Polynomial.C (z k) + Polynomial.C (v k) * Polynomial.X

omit [Fintype σ] in
theorem eval_aeval_lineG (z v : σ → K) (p : MvPolynomial σ K) (t : K) :
    (aeval (lineG z v) p).eval t = eval (fun k ↦ z k + v k * t) p := by
  have := comp_aeval_apply (f := lineG z v) (Polynomial.aeval t) p
  rw [Polynomial.coe_aeval_eq_eval] at this
  rw [this]
  have hz : (fun k ↦ Polynomial.eval t (lineG z v k)) = fun k ↦ z k + v k * t := by
    funext k; simp [lineG]
  rw [hz]
  rfl

theorem coeff_one_aeval_lineG (z v : σ → K) (p : MvPolynomial σ K) :
    (aeval (lineG z v) p).coeff 1 = ∑ k, v k * eval z (pderiv k p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add, hp, hq, ← Finset.sum_add_distrib, mul_add]
  | mul_X p n hp =>
    have h0 : (aeval (lineG z v) p).coeff 0 = eval z p := by
      rw [Polynomial.coeff_zero_eq_eval_zero, eval_aeval_lineG]; simp
    have h1 : (aeval (lineG z v) p * lineG z v n).coeff 1 =
        (aeval (lineG z v) p).coeff 1 * z n + (aeval (lineG z v) p).coeff 0 * v n := by
      simp only [lineG, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
        ← mul_assoc, Polynomial.coeff_mul_X]
    have hd : ∀ k, eval z (pderiv k (p * X n)) =
        eval z (pderiv k p) * z n + eval z p * (if k = n then 1 else 0) := by
      intro k
      by_cases hk : k = n
      · subst hk; simp [Derivation.leibniz]; ring
      · simp [Derivation.leibniz, pderiv_X_of_ne (Ne.symm hk), hk, mul_comm]
    rw [map_mul, aeval_X, h1, hp, h0]
    simp only [hd, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by ring
    · simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring

/-- At the origin the first Taylor coefficient is the linear coefficient. -/
theorem coeff_one_aeval_lineG_zero (v : σ → K) (p : MvPolynomial σ K) :
    (aeval (lineG 0 v) p).coeff 1 = ∑ k, v k * p.coeff (Finsupp.single k 1) := by
  rw [coeff_one_aeval_lineG]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MvPolynomial.eval_zero, constantCoeff_eq, coeff_pderiv]
  simp

end GenLine

/-! ## The linear parts `L` and `A₁` -/

section Linear

variable (R : MvPolynomial (Fin 8) K)

/-- Coefficient `l_v` of `X_v` in the linear part `L` of `B = R(X₇ = 0)`. -/
noncomputable def endL (v : Fin 8) : K := (constPoly R).coeff (Finsupp.single v 1)

/-- Coefficient `a_v` of `X_v` in the linear part `A₁` of `A = R(X₇ = 1) − R(X₇ = 0)`. -/
noncomputable def endA (v : Fin 8) : K := (slopePoly R).coeff (Finsupp.single v 1)

/-- The linear form with coefficients `c₀, …, c₆` at the seven coordinates of lower cube `ℓ`. -/
def cubeForm (c : Fin 8 → K) (ℓ : Fin 4) (ζ : Fin 11 → K) : K :=
  ∑ j : Fin 7, c j.castSucc * ζ (lowerCoord ℓ j.castSucc)

variable {R}

omit [Field K] in
private theorem update_seven_congr {x y : Fin 8 → K} (h : ∀ j, j ≠ 7 → x j = y j) (c : K) :
    update x 7 c = update y 7 c := by
  funext j
  by_cases hj : j = 7
  · subst hj; simp
  · simp [update_of_ne hj, h j hj]

theorem eval_constPoly_congr {x y : Fin 8 → K} (h : ∀ j, j ≠ 7 → x j = y j) :
    eval x (constPoly R) = eval y (constPoly R) := by
  rw [eval_constPoly, eval_constPoly, update_seven_congr h]

theorem eval_slopePoly_congr' {x y : Fin 8 → K} (h : ∀ j, j ≠ 7 → x j = y j) :
    eval x (slopePoly R) = eval y (slopePoly R) := by
  rw [eval_slopePoly, eval_slopePoly, slope, slope, update_seven_congr h, update_seven_congr h]

/-- A polynomial whose values do not depend on slot `7` has no linear `X₇` coefficient. -/
private theorem coeff_seven_eq_zero [Infinite K] {g : MvPolynomial (Fin 8) K}
    (hg : ∀ x y : Fin 8 → K, (∀ j, j ≠ 7 → x j = y j) → eval x g = eval y g) :
    g.coeff (Finsupp.single 7 1) = 0 := by
  have hpoly : aeval (lineG 0 (Pi.single 7 1)) g = Polynomial.C (eval 0 g) := by
    refine Polynomial.funext fun t ↦ ?_
    rw [eval_aeval_lineG, Polynomial.eval_C]
    refine hg _ _ fun j hj ↦ ?_
    simp [hj]
  have := coeff_one_aeval_lineG_zero (Pi.single 7 1) g
  rw [hpoly, Polynomial.coeff_C] at this
  simpa [Pi.single_apply] using this.symm

theorem endL_seven [Infinite K] : endL R 7 = 0 :=
  coeff_seven_eq_zero fun _ _ h ↦ eval_constPoly_congr h

theorem endA_seven [Infinite K] : endA R 7 = 0 :=
  coeff_seven_eq_zero fun _ _ h ↦ eval_slopePoly_congr' h

private theorem sum_eight_eq_cubeForm [Infinite K] {c : Fin 8 → K} (hc : c 7 = 0)
    (ℓ : Fin 4) (ζ : Fin 11 → K) :
    ∑ j : Fin 8, ζ (lowerCoord ℓ j) * c j = cubeForm c ℓ ζ := by
  rw [Fin.sum_univ_castSucc, cubeForm]
  have : c (Fin.last 7) = 0 := hc
  rw [this, mul_zero, add_zero]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- At `z = 0` the differential of `B_ℓ` is `L(ζ_ℓ)`. -/
theorem foB_zero [Infinite K] (hR : PolyMA R) (ζ : Fin 11 → K) (ℓ : Fin 4) :
    foB (evalP R) 0 ζ ℓ = cubeForm (endL R) ℓ ζ := by
  have hQ := multiAffine_evalP hR
  have hpoly : aeval (linePt 0 ζ) (lowerB (evalP R) ℓ) =
      aeval (lineG 0 fun j ↦ ζ (lowerCoord ℓ j)) (constPoly R) := by
    refine Polynomial.funext fun t ↦ ?_
    rw [eval_aeval_lineG, show linePt (0 : Fin 11 → K) ζ = lineG 0 ζ from rfl,
      eval_aeval_lineG, eval_lowerB hQ, ← eval_constPoly]
    refine eval_constPoly_congr fun j hj ↦ ?_
    rw [lowerFace_apply _ _ hj]
    simp
  rw [foB, lineCoeff, hpoly, coeff_one_aeval_lineG_zero]
  exact sum_eight_eq_cubeForm endL_seven ℓ ζ

/-- At `z = 0` the differential of `A_ℓ` is `A₁(ζ_ℓ)`. -/
theorem foA_zero [Infinite K] (hR : PolyMA R) (ζ : Fin 11 → K) (ℓ : Fin 4) :
    foA (evalP R) 0 ζ ℓ = cubeForm (endA R) ℓ ζ := by
  have hQ := multiAffine_evalP hR
  have hpoly : aeval (linePt 0 ζ) (lowerA (evalP R) ℓ) =
      aeval (lineG 0 fun j ↦ ζ (lowerCoord ℓ j)) (slopePoly R) := by
    refine Polynomial.funext fun t ↦ ?_
    rw [eval_aeval_lineG, show linePt (0 : Fin 11 → K) ζ = lineG 0 ζ from rfl,
      eval_aeval_lineG, eval_lowerA hQ, ← eval_slopePoly]
    refine eval_slopePoly_congr' fun j hj ↦ ?_
    rw [lowerFace_apply _ _ hj]
    simp
  rw [foA, lineCoeff, hpoly, coeff_one_aeval_lineG_zero]
  exact sum_eight_eq_cubeForm endA_seven ℓ ζ

end Linear

/-! ## The upper forms at `z = 0` -/

section Upper

variable {R : MvPolynomial (Fin 8) K}

/-- The upper face `i` at `z = 0` with the four lower values `n` (pairs `(n ℓ, 1)`). -/
def topPt (n : Fin 4 → K) (i : Fin 4) : Fin 8 → K :=
  ![0, 0, 0, 0, n (upperLow i 0), n (upperLow i 1), n (upperLow i 2), 0]

theorem crossRep_zero_ones (hR : PolyMA R) (n : Fin 4 → K) (i j : Fin 4) :
    crossRep (evalP R) 0 n (fun _ ↦ 1) i j =
      eval (topPt n i) (constPoly R) * eval (topPt n j) (slopePoly R) -
        eval (topPt n j) (constPoly R) * eval (topPt n i) (slopePoly R) := by
  have hQ := multiAffine_evalP hR
  have hB : ∀ i, upB (evalP R) 0 n (fun _ ↦ 1) i = eval (topPt n i) (constPoly R) := by
    intro i
    have h1 : upD (fun _ ↦ (1 : K)) 1 i = (1 : Fin 8 → K) := by ext k; fin_cases k <;> simp [upD]
    have hN : upN (0 : Fin 11 → K) n 0 i = topPt n i := by
      ext k; fin_cases k <;> simp [upN, topPt]
    rw [upB, h1, homog_one hQ, hN, eval_constPoly]
    congr 1
    funext k; by_cases hk : k = 7
    · subst hk; simp [topPt]
    · simp [update_of_ne hk]
  have hA : ∀ i, upA (evalP R) 0 n (fun _ ↦ 1) i = eval (topPt n i) (slopePoly R) := by
    intro i
    have hN : ∀ c : K, upN (0 : Fin 11 → K) n c i = update (topPt n i) 7 c := by
      intro c; ext k; fin_cases k <;> simp [upN, topPt]
    have hD : ∀ c : K, upD (fun _ ↦ (1 : K)) c i = update (1 : Fin 8 → K) 7 c := by
      intro c; ext k; fin_cases k <;> simp [upD]
    have h11 : update (1 : Fin 8 → K) 7 1 = 1 := by
      funext k; by_cases hk : k = 7
      · subst hk; simp
      · simp [update_of_ne hk]
    rw [upA, hN, hD, homog_update_seven, h11, homog_one hQ, homog_one hQ, eval_slopePoly, slope]
    ring
  simp only [crossRep, hB, hA]

end Upper

/-! ## Theorem T(i) -/

section TheoremT

variable {R : MvPolynomial (Fin 8) K}

/-- **Rank 4 of the star map** `ζ ↦ (−L(ζ_ℓ)/A₁(ζ_ℓ))_{ℓ = 0..3}`, chart-free: there are `ζ₀`
and four directions `ξ_m` with `det (det(p_ℓ(ζ₀), p_ℓ(ξ_m)))_{m,ℓ} ≠ 0`,
`p_ℓ(v) = (−L(v_ℓ), A₁(v_ℓ))`. -/
def StarRank (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ (ζ₀ : Fin 11 → K) (ξ : Fin 4 → Fin 11 → K),
    (Matrix.of fun m ℓ : Fin 4 ↦ -cubeForm (endL R) ℓ ζ₀ * cubeForm (endA R) ℓ (ξ m) -
      cubeForm (endA R) ℓ ζ₀ * -cubeForm (endL R) ℓ (ξ m)).det ≠ 0

/-- Bilinear coefficient extraction: if `B(t e_s) A(u e_{s'}) − B(u e_{s'}) A(t e_s) = 0` for all
`t, u`, then `l_s a_{s'} − l_{s'} a_s = 0`. -/
private theorem minor_eq_zero [Infinite K] {s s' : Fin 8}
    (h : ∀ t u : K, eval (Pi.single s t) (constPoly R) * eval (Pi.single s' u) (slopePoly R) -
      eval (Pi.single s' u) (constPoly R) * eval (Pi.single s t) (slopePoly R) = 0) :
    endL R s * endA R s' - endL R s' * endA R s = 0 := by
  have hpt : ∀ (v : Fin 8) (t : K),
      (fun k ↦ (0 : Fin 8 → K) k + (Pi.single v (1 : K) : Fin 8 → K) k * t) =
      Pi.single v t := by
    intro v t; funext k; by_cases hk : k = v
    · subst hk; simp
    · simp [hk]
  set bL : Fin 8 → Polynomial K := fun v ↦ aeval (lineG 0 (Pi.single v 1)) (constPoly R)
  set bA : Fin 8 → Polynomial K := fun v ↦ aeval (lineG 0 (Pi.single v 1)) (slopePoly R)
  have evL : ∀ v t, (bL v).eval t = eval (Pi.single v t) (constPoly R) := fun v t ↦ by
    simp only [bL, eval_aeval_lineG, hpt]
  have evA : ∀ v t, (bA v).eval t = eval (Pi.single v t) (slopePoly R) := fun v t ↦ by
    simp only [bA, eval_aeval_lineG, hpt]
  have cL : ∀ v, (bL v).coeff 1 = endL R v := fun v ↦ by
    simp only [bL, coeff_one_aeval_lineG_zero, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, endL]
  have cA : ∀ v, (bA v).coeff 1 = endA R v := fun v ↦ by
    simp only [bA, coeff_one_aeval_lineG_zero, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, endA]
  -- First variable.
  have h1 : ∀ u : K, endL R s * eval (Pi.single s' u) (slopePoly R) -
      eval (Pi.single s' u) (constPoly R) * endA R s = 0 := by
    intro u
    have hp : bL s * Polynomial.C (eval (Pi.single s' u) (slopePoly R)) -
        Polynomial.C (eval (Pi.single s' u) (constPoly R)) * bA s = 0 := by
      refine Polynomial.funext fun t ↦ ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, evL, evA,
        Polynomial.eval_zero]
      exact h t u
    have := congrArg (fun p : Polynomial K ↦ p.coeff 1) hp
    simp only [Polynomial.coeff_sub, Polynomial.coeff_mul_C, Polynomial.coeff_C_mul, cL, cA,
      Polynomial.coeff_zero] at this
    exact this
  -- Second variable.
  have hp : Polynomial.C (endL R s) * bA s' - bL s' * Polynomial.C (endA R s) = 0 := by
    refine Polynomial.funext fun u ↦ ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, evL, evA,
      Polynomial.eval_zero]
    exact h1 u
  have := congrArg (fun p : Polynomial K ↦ p.coeff 1) hp
  simp only [Polynomial.coeff_sub, Polynomial.coeff_mul_C, Polynomial.coeff_C_mul, cL, cA,
    Polynomial.coeff_zero] at this
  linear_combination this

/-- **Theorem T(i)** (`o2-conjecture-E.md` R5.1): over a field of characteristic zero, let `R` be
multiaffine with all crosses vanishing and `A(0) = B(0) = 0`. If the star map
`ζ ↦ (−L(ζ_ℓ)/A₁(ζ_ℓ))_{ℓ}` has rank 4, then `L|_{X₄,X₅,X₆}` and `A₁|_{X₄,X₅,X₆}` are linearly
dependent: `m₄₅ = m₄₆ = m₅₆ = 0`. -/
theorem theoremT_i [CharZero K] (hR : PolyMA R) (hCV : CrossVanish (evalP R))
    (hB0 : eval 0 (constPoly R) = 0) (hA0 : eval 0 (slopePoly R) = 0) (hrank : StarRank R) :
    endL R 4 * endA R 5 - endL R 5 * endA R 4 = 0 ∧
      endL R 4 * endA R 6 - endL R 6 * endA R 4 = 0 ∧
      endL R 5 * endA R 6 - endL R 6 * endA R 5 = 0 := by
  have hQ := multiAffine_evalP hR
  -- All four lower cubes are singular at `z = 0`.
  have hface : ∀ ℓ : Fin 4, ∀ j, j ≠ 7 →
      (initialOfCoords (0 : Fin 11 → K)).lowerFace ℓ j = (0 : Fin 8 → K) j := fun ℓ j hj ↦ by
    rw [lowerFace_apply _ _ hj]; rfl
  have hsing : ∀ ℓ ∈ (Finset.univ : Finset (Fin 4)),
      eval 0 (lowerB (evalP R) ℓ) = 0 ∧ eval 0 (lowerA (evalP R) ℓ) = 0 := by
    intro ℓ _
    refine ⟨?_, ?_⟩
    · rw [eval_lowerB hQ, ← eval_constPoly, eval_constPoly_congr (hface ℓ), hB0]
    · rw [eval_lowerA hQ, ← eval_slopePoly, eval_slopePoly_congr' (hface ℓ), hA0]
  -- The rank hypothesis is `FirstOrderRank` for all four cubes.
  have hrank' : FirstOrderRank (evalP R) Finset.univ 0 := by
    obtain ⟨ζ₀, ξ, hdet⟩ := hrank
    refine ⟨ζ₀, ξ, ?_⟩
    set e : (Finset.univ : Finset (Fin 4)) ≃ Fin 4 := Equiv.subtypeUnivEquiv Finset.mem_univ
    convert hdet using 1
    rw [← Matrix.det_submatrix_equiv_self e]
    congr 1
    ext m ℓ
    simp [e, foB_zero hR, foA_zero hR]
  have hcross : ∀ n : Fin 4 → K, ∀ i j, crossRep (evalP R) 0 n (fun _ ↦ 1) i j = 0 := by
    intro n i j
    have := crossRep_eq_zero_of_firstOrderRank hCV hsing hrank' n (fun _ ↦ 1) i j
    have e1 : selNb (evalP R) Finset.univ 0 n = n := by funext ℓ; simp [selNb]
    have e2 : selDb (evalP R) Finset.univ 0 (fun _ ↦ 1) = fun _ ↦ 1 := by funext ℓ; simp [selDb]
    rwa [e1, e2] at this
  -- Coefficient extraction for the three pairs of upper cubes.
  have pick : ∀ (a b : Fin 4) (i j : Fin 4) (s s' : Fin 8),
      (∀ t u : K, topPt (Pi.single a t + Pi.single b u) i = Pi.single s t) →
      (∀ t u : K, topPt (Pi.single a t + Pi.single b u) j = Pi.single s' u) →
      endL R s * endA R s' - endL R s' * endA R s = 0 := by
    intro a b i j s s' hi hj
    refine minor_eq_zero fun t u ↦ ?_
    have := hcross (Pi.single a t + Pi.single b u) i j
    rw [crossRep_zero_ones hR, hi, hj] at this
    exact this
  refine ⟨?_, ?_, ?_⟩
  · exact pick 0 2 1 3 4 5
      (fun t u ↦ by funext k; fin_cases k <;> simp [topPt, upperLow])
      (fun t u ↦ by funext k; fin_cases k <;> simp [topPt, upperLow])
  · exact pick 0 3 0 3 4 6
      (fun t u ↦ by funext k; fin_cases k <;> simp [topPt, upperLow])
      (fun t u ↦ by funext k; fin_cases k <;> simp [topPt, upperLow])
  · exact pick 1 3 0 2 5 6
      (fun t u ↦ by funext k; fin_cases k <;> simp [topPt, upperLow])
      (fun t u ↦ by funext k; fin_cases k <;> simp [topPt, upperLow])

end TheoremT

end IntegrableSystems.CubeType.ConjE
