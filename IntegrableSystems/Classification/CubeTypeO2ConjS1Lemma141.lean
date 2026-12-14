module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1PivotNormal
public import IntegrableSystems.Classification.CubeTypeO2ConjS1DataLine
public import IntegrableSystems.Classification.CubeTypeO2ConjSFamily

/-!
# S1 sub-case (A): Lemma 14.1, the rigid exit on `Π₁` (ticket O2F-67)

Jet tower `docs/conjectures/o2-jet-tower.md` §14.3 (Lemma 14.1), §24, Lemma 39.1 (2); gap note
`docs/conjectures/o2-conjS-gaps.md` §§1, 4.2.

Route (L12's plan, carried out). Fix a level point `a ∈ K³` at which the exit parameters
`exitPar R a` are in sub-case (A) (a nonempty Zariski-open set of `a`).
1. GA gives `crossPoly = 0`, so its `ε⁶` coefficient along the data line `level + εξ`,
   `crossAtExit R a ξ i j` (O2F-66), vanishes for every `ξ`.
2. The `ε¹` coefficients of the lower terms are the exit forms `κ_c(ξ)`, `λ_c(ξ)` of
   `exitPar R a` (gradient formula and the type-(α) relations ∂₀ = 0, ∂₃ = −∂₁−∂₂, ∂₆ = −∂₄−∂₅).
3. On a fibre point `ξ` of `exitsIndep` (O2F-68) the exit pairs are `λ_c·(t_c, 1)`, so by the
   multihomogeneity of `homog` the cross polynomial is `∏λ · (B(Yⁱ)A(Yʲ) − B(Yʲ)A(Yⁱ))`, with
   `B, A` the `X₇`-free part and the pivot of `R` at `(a₁; a₂, a₂, a₂; Y)`.
4. Density in `t` gives the identity for all `t`; the pairs of upper cubes `(0,1)`, `(1,2)`,
   `(2,3)` differ in exactly one of the slots 6, 5, 4.
5. Chaining the three one-slot exchanges through a point `y*` with `A(y*) ≠ 0` and density in
   `(a, x)` give `γ'·B = δ'·A` with `γ' = A(·, y*)`, `δ' = B(·, y*)` in `K[X₀, X₁]`; removing the
   gcd of `(γ', δ')` gives `(γX₇ + δ) ∣ R|_{Π₁}`.

Main result: `lemma14_1 [CharZero K] : Lemma14_1 (K := K)`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open Function MvPolynomial O2MainConditional O2LevelIdeal O2ConjS

noncomputable section

variable {K : Type*} [Field K]

/-! ## Step 2: the lower `ε¹` coefficients are the exit forms -/

/-- The exit parameters at the level point `a`. -/
def exitPar (R : MvPolynomial (Fin 8) K) (a : Fin 3 → K) : ExitParams K :=
  ⟨eval (zlev a 0) (lg0 R 1), eval (zlev a 0) (lg1 R 1), eval (zlev a 0) (lg0 R 2),
    eval (zlev a 0) (lg1 R 2), eval (zlev a 0) (lg0 R 4), eval (zlev a 0) (lg1 R 4),
    eval (zlev a 0) (lg0 R 5), eval (zlev a 0) (lg1 R 5)⟩

theorem sum_lowFace_eq_dotv (c : Fin 8 → K) (h0 : c 0 = 0) (h3 : c 3 = -c 1 - c 2)
    (h6 : c 6 = -c 4 - c 5) (ξ : Fin 11 → K) (ℓ : Fin 4) :
    ∑ v, c v * lowFaceξ ξ ℓ v = dotv (exFaceVec (exitCoef (c 1) (c 2) (c 4) (c 5)) ℓ) ξ := by
  fin_cases ℓ <;>
    simp [lowFaceξ, dotv, exFaceVec, exitCoef, Fin.sum_univ_succ, h0, h3, h6]

theorem dotv_exFace_affine (x0 x1 y0 y1 z0 z1 w0 w1 s : K) (ξ : Fin 11 → K) (ℓ : Fin 4) :
    dotv (exFaceVec (exitCoef (x0 + s * x1) (y0 + s * y1) (z0 + s * z1) (w0 + s * w1)) ℓ) ξ =
      dotv (exFaceVec (exitCoef x0 y0 z0 w0) ℓ) ξ +
        s * dotv (exFaceVec (exitCoef x1 y1 z1 w1) ℓ) ξ := by
  fin_cases ℓ <;> simp [dotv, exFaceVec, exitCoef, Fin.sum_univ_succ] <;> ring

theorem zlev_comp_levelMap (a : Fin 3 → K) (y : K) :
    zlev a y ∘ levelMap = ![a 0, a 1, a 1, a 1, a 2, a 2, a 2, y] := by
  funext v; fin_cases v <;> rfl

variable [Infinite K] {R : MvPolynomial (Fin 8) K}

/-- The `ε¹` coefficient of the lower homogenisation with top value `1`. -/
theorem coeff_one_lowerOne (hR : PolyMA R) (a : Fin 3 → K) (ξ : Fin 11 → K) (ℓ : Fin 4) :
    (aeval (dataLine a ξ) (homog (evalP R) (lowerVec (1 : MvPolynomial (Fin 11) K) ℓ)
      (1 : Fin 8 → MvPolynomial (Fin 11) K))).coeff 1 =
      ∑ v, aeval ![a 0, a 1, a 1, a 1, a 2, a 2, a 2, 1] (pderiv v R) * lowFaceξ ξ ℓ v := by
  rw [map_homog_alg]
  simp only [Pi.one_apply, map_one]
  rw [show (fun _ : Fin 8 ↦ (1 : Polynomial K)) = 1 from rfl, ← aeval_eq_homog hR]
  rw [show (fun j ↦ aeval (dataLine a ξ) (lowerVec (1 : MvPolynomial (Fin 11) K) ℓ j)) =
      line8 ![a 0, a 1, a 1, a 1, a 2, a 2, a 2, 1] (lowFaceξ ξ ℓ) by
    funext j; fin_cases ℓ <;> fin_cases j <;> simp [lowerVec, dataLine, line8, lowFaceξ, lvl11]]
  exact coeff_one_aeval_line8 _ _ R

theorem eval_pderiv_lvl (a : Fin 3 → K) (y : K) (v : Fin 8) :
    aeval ![a 0, a 1, a 1, a 1, a 2, a 2, a 2, y] (pderiv v R) = eval (zlev a y) (lgrad R v) := by
  show eval _ (pderiv v R) = _
  rw [lgrad, eval_rename, zlev_comp_levelMap]

/-- The gradient on `Λ̃` as a coefficient vector at `y`. -/
theorem sum_lgrad_lowFace (hα : TypeAlpha R) (a : Fin 3 → K) (y : K) (ξ : Fin 11 → K)
    (ℓ : Fin 4) :
    ∑ v, eval (zlev a y) (lgrad R v) * lowFaceξ ξ ℓ v =
      dotv (exFaceVec (exitCoef (eval (zlev a y) (lgrad R 1)) (eval (zlev a y) (lgrad R 2))
        (eval (zlev a y) (lgrad R 4)) (eval (zlev a y) (lgrad R 5))) ℓ) ξ :=
  sum_lowFace_eq_dotv (fun v ↦ eval (zlev a y) (lgrad R v)) (by simp [lgrad_zero hα])
    (by simp [lgrad_three hα]) (by simp [lgrad_six hα]) ξ ℓ

/-- **The lower constant terms are the exit forms `κ_c`.** -/
theorem coeff_one_lowerB_eq (hR : PolyMA R) (hα : TypeAlpha R) (a : Fin 3 → K)
    (ξ : Fin 11 → K) (ℓ : Fin 4) :
    (aeval (dataLine a ξ) (lowerB (evalP R) ℓ)).coeff 1 =
      dotv (exFaceVec (exitCoef (exitPar R a).g10 (exitPar R a).g20 (exitPar R a).h40
        (exitPar R a).h50) ℓ) ξ := by
  rw [coeff_one_lowerB hR]
  simp only [eval_pderiv_lvl]
  rw [sum_lgrad_lowFace hα]
  simp only [exitPar, eval_lgrad_zlev hR _ a 0, zero_mul, add_zero]

/-- **The lower slopes are the exit forms `λ_c`.** -/
theorem coeff_one_lowerA_eq (hR : PolyMA R) (hα : TypeAlpha R) (a : Fin 3 → K)
    (ξ : Fin 11 → K) (ℓ : Fin 4) :
    (aeval (dataLine a ξ) (lowerA (evalP R) ℓ)).coeff 1 = dotv ((exitPar R a).lam ℓ) ξ := by
  rw [lowerA, map_sub, Polynomial.coeff_sub, coeff_one_lowerOne hR, coeff_one_lowerB hR]
  simp only [eval_pderiv_lvl]
  rw [sum_lgrad_lowFace hα, sum_lgrad_lowFace hα]
  simp only [eval_lgrad_zlev hR _ a 0, eval_lgrad_zlev hR _ a 1, zero_mul, add_zero, one_mul]
  fin_cases ℓ <;> simp [ExitParams.lam, exitPar, dotv, exFaceVec, exitCoef, Fin.sum_univ_succ] <;>
    ring

/-! ## Step 3: the cross polynomial on a fibre -/

/-- The point `(a₁; a₂, a₂, a₂; Y; y)` of `Π₁`. -/
def piPt (a1 a2 : K) (Y : Fin 3 → K) (y : K) : Fin 8 → K := ![a1, a2, a2, a2, Y 0, Y 1, Y 2, y]

/-- The three lower cubes of upper cube `i`. -/
def triIdx : Fin 4 → Fin 3 → Fin 4 := ![![0, 1, 2], ![0, 1, 3], ![0, 2, 3], ![1, 2, 3]]

/-- On a fibre (`κ_c = −t_c λ_c`) the upper homogenisation is `∏ λ` times the value at the
exits `t`. -/
theorem homog_exit_fibre {a : Fin 3 → K} {ξ : Fin 11 → K} {t α : Fin 4 → K}
    (hb : ∀ ℓ, (aeval (dataLine a ξ) (lowerB (evalP R) ℓ)).coeff 1 = -(t ℓ * α ℓ))
    (hα : ∀ ℓ, (aeval (dataLine a ξ) (lowerA (evalP R) ℓ)).coeff 1 = α ℓ) (i : Fin 4)
    (c d : K) :
    homog (evalP R) (exN R a ξ c i) (exD R a ξ d i) =
      (∏ k, α (triIdx i k)) *
        homog (evalP R) (piPt (a 1) (a 2) (t ∘ triIdx i) c) (update 1 7 d) := by
  set w : Fin 8 → K := ![1, 1, 1, 1, α (triIdx i 0), α (triIdx i 1), α (triIdx i 2), 1]
  have e1 : exN R a ξ c i = fun j ↦ w j * piPt (a 1) (a 2) (t ∘ triIdx i) c j := by
    funext j; fin_cases i <;> fin_cases j <;> simp [w, exN, piPt, triIdx, hb] <;> ring
  have e2 : exD R a ξ d i = fun j ↦ w j * update (1 : Fin 8 → K) 7 d j := by
    funext j; fin_cases i <;> fin_cases j <;> simp [w, exD, triIdx, hα, update]
  rw [e1, e2, homog_mul]
  congr 1
  simp [w, Fin.prod_univ_eight, Fin.prod_univ_three]

theorem piPt_update (a1 a2 : K) (Y : Fin 3 → K) (y : K) :
    piPt a1 a2 Y y = update (piPt a1 a2 Y 0) 7 y := by
  funext j; fin_cases j <;> simp [piPt, update]

theorem homog_top01 (hR : PolyMA R) (a1 a2 : K) (Y : Fin 3 → K) :
    homog (evalP R) (piPt a1 a2 Y 0) (update 1 7 1) = eval (piPt a1 a2 Y 0) R := by
  rw [show update (1 : Fin 8 → K) 7 1 = 1 by simp, homog_one (multiAffine_evalP hR)]
  rfl

theorem homog_top10 (hR : PolyMA R) (a1 a2 : K) (Y : Fin 3 → K) :
    homog (evalP R) (piPt a1 a2 Y 1) (update 1 7 0) = eval (piPt a1 a2 Y 0) (pderiv 7 R) := by
  rw [piPt_update, homog_update_seven, ← piPt_update, ← piPt_update,
    show update (1 : Fin 8 → K) 7 1 = 1 by simp, homog_one (multiAffine_evalP hR),
    homog_one (multiAffine_evalP hR)]
  simp only [evalP]
  rw [piPt_update a1 a2 Y 1, O2ConjSInfra.eval_update_seven hR, piPt_update a1 a2 Y 0,
    O2ConjSInfra.eval_update_seven hR, ← piPt_update a1 a2 Y 0]
  ring

/-- **The cross polynomial on a fibre.** -/
theorem crossAtExit_fibre (hR : PolyMA R) {a : Fin 3 → K} {ξ : Fin 11 → K} {t α : Fin 4 → K}
    (hb : ∀ ℓ, (aeval (dataLine a ξ) (lowerB (evalP R) ℓ)).coeff 1 = -(t ℓ * α ℓ))
    (hα : ∀ ℓ, (aeval (dataLine a ξ) (lowerA (evalP R) ℓ)).coeff 1 = α ℓ) (i j : Fin 4) :
    crossAtExit R a ξ i j = ((∏ k, α (triIdx i k)) * ∏ k, α (triIdx j k)) *
      (eval (piPt (a 1) (a 2) (t ∘ triIdx i) 0) R *
          eval (piPt (a 1) (a 2) (t ∘ triIdx j) 0) (pderiv 7 R) -
        eval (piPt (a 1) (a 2) (t ∘ triIdx j) 0) R *
          eval (piPt (a 1) (a 2) (t ∘ triIdx i) 0) (pderiv 7 R)) := by
  unfold crossAtExit
  simp only [homog_exit_fibre hb hα, homog_top01 hR, homog_top10 hR]
  ring

/-! ## Step 4: density in the exits -/

/-- The point `piPt` with the exits as variables. -/
def piPtP (a1 a2 : K) (σ : Fin 3 → Fin 4) : Fin 8 → MvPolynomial (Fin 4) K :=
  ![C a1, C a2, C a2, C a2, X (σ 0), X (σ 1), X (σ 2), 0]

omit [Infinite K] in
theorem eval_piPtP (a1 a2 : K) (σ : Fin 3 → Fin 4) (t : Fin 4 → K) :
    (fun k ↦ eval t (piPtP a1 a2 σ k)) = piPt a1 a2 (t ∘ σ) 0 := by
  funext k; fin_cases k <;> simp [piPtP, piPt]

/-- **The cross identity of the upper cubes at the exits**, for every exit vector `t`, at a level
point in sub-case (A). -/
theorem piCross_core (hR : PolyMA R) (hα : TypeAlpha R) (hG : GenericAgree (evalP R))
    {a : Fin 3 → K} (hA : (exitPar R a).SubA) (i j : Fin 4) (t : Fin 4 → K) :
    eval (piPt (a 1) (a 2) (t ∘ triIdx i) 0) R *
        eval (piPt (a 1) (a 2) (t ∘ triIdx j) 0) (pderiv 7 R) =
      eval (piPt (a 1) (a 2) (t ∘ triIdx j) 0) R *
        eval (piPt (a 1) (a 2) (t ∘ triIdx i) 0) (pderiv 7 R) := by
  obtain ⟨D, hD, hfib⟩ := exitsIndep (exitPar R a) hA
  set Φ : MvPolynomial (Fin 4) K :=
    aeval (piPtP (a 1) (a 2) (triIdx i)) R * aeval (piPtP (a 1) (a 2) (triIdx j)) (pderiv 7 R) -
      aeval (piPtP (a 1) (a 2) (triIdx j)) R * aeval (piPtP (a 1) (a 2) (triIdx i)) (pderiv 7 R)
    with hΦdef
  have hΦ : Φ = 0 := by
    refine eq_zero_of_eval_eq_zero_on_nonzero_locus hD fun s hs ↦ ?_
    obtain ⟨ξ, h0, h1⟩ := hfib s hs
    set α : Fin 4 → K := fun c ↦ dotv ((exitPar R a).lam c) ξ with hαdef
    have hαc : ∀ ℓ, (aeval (dataLine a ξ) (lowerA (evalP R) ℓ)).coeff 1 = α ℓ :=
      coeff_one_lowerA_eq hR hα a ξ
    have hb : ∀ ℓ, (aeval (dataLine a ξ) (lowerB (evalP R) ℓ)).coeff 1 = -(s ℓ * α ℓ) := by
      intro ℓ
      rw [coeff_one_lowerB_eq hR hα]
      have := h0 ℓ
      rw [ExitParams.row, dotv_exFace_affine] at this
      simp only [α, ExitParams.lam]
      linear_combination this
    have hc := crossAtExit_fibre hR hb hαc i j
    rw [← coeff_six_aeval_dataLine_crossPoly hR hα,
      O2ConjSInfra.crossPoly_eq_zero_of_genericAgree hR hG,
      map_zero, Polynomial.coeff_zero] at hc
    have hne : (∏ k, α (triIdx i k)) * ∏ k, α (triIdx j k) ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ h1 _)
        (Finset.prod_ne_zero_iff.mpr fun k _ ↦ h1 _)
    rw [hΦdef]
    simp only [map_sub, map_mul, O2ConjSInfra.eval_aeval_subst, eval_piPtP]
    exact (mul_eq_zero.mp hc.symm).resolve_left hne
  have := congrArg (MvPolynomial.eval t) hΦ
  rw [hΦdef] at this
  simp only [map_sub, map_mul, O2ConjSInfra.eval_aeval_subst, eval_piPtP, map_zero] at this
  exact sub_eq_zero.mp this

/-! ## Step 4′: the one-slot exchanges -/

theorem piSwap6 (hR : PolyMA R) (hα : TypeAlpha R) (hG : GenericAgree (evalP R))
    {a : Fin 3 → K} (hA : (exitPar R a).SubA) (u v w w' : K) :
    eval (piPt (a 1) (a 2) ![u, v, w] 0) R * eval (piPt (a 1) (a 2) ![u, v, w'] 0) (pderiv 7 R) =
      eval (piPt (a 1) (a 2) ![u, v, w'] 0) R *
        eval (piPt (a 1) (a 2) ![u, v, w] 0) (pderiv 7 R) := by
  have h := piCross_core hR hα hG hA 0 1 ![u, v, w, w']
  have e0 : (![u, v, w, w'] ∘ triIdx 0 : Fin 3 → K) = ![u, v, w] := by
    funext k; fin_cases k <;> rfl
  have e1 : (![u, v, w, w'] ∘ triIdx 1 : Fin 3 → K) = ![u, v, w'] := by
    funext k; fin_cases k <;> rfl
  rwa [e0, e1] at h

theorem piSwap5 (hR : PolyMA R) (hα : TypeAlpha R) (hG : GenericAgree (evalP R))
    {a : Fin 3 → K} (hA : (exitPar R a).SubA) (u v v' w : K) :
    eval (piPt (a 1) (a 2) ![u, v, w] 0) R * eval (piPt (a 1) (a 2) ![u, v', w] 0) (pderiv 7 R) =
      eval (piPt (a 1) (a 2) ![u, v', w] 0) R *
        eval (piPt (a 1) (a 2) ![u, v, w] 0) (pderiv 7 R) := by
  have h := piCross_core hR hα hG hA 1 2 ![u, v, v', w]
  have e0 : (![u, v, v', w] ∘ triIdx 1 : Fin 3 → K) = ![u, v, w] := by
    funext k; fin_cases k <;> rfl
  have e1 : (![u, v, v', w] ∘ triIdx 2 : Fin 3 → K) = ![u, v', w] := by
    funext k; fin_cases k <;> rfl
  rwa [e0, e1] at h

theorem piSwap4 (hR : PolyMA R) (hα : TypeAlpha R) (hG : GenericAgree (evalP R))
    {a : Fin 3 → K} (hA : (exitPar R a).SubA) (u u' v w : K) :
    eval (piPt (a 1) (a 2) ![u, v, w] 0) R * eval (piPt (a 1) (a 2) ![u', v, w] 0) (pderiv 7 R) =
      eval (piPt (a 1) (a 2) ![u', v, w] 0) R *
        eval (piPt (a 1) (a 2) ![u, v, w] 0) (pderiv 7 R) := by
  have h := piCross_core hR hα hG hA 2 3 ![u, u', v, w]
  have e0 : (![u, u', v, w] ∘ triIdx 2 : Fin 3 → K) = ![u, v, w] := by
    funext k; fin_cases k <;> rfl
  have e1 : (![u, u', v, w] ∘ triIdx 3 : Fin 3 → K) = ![u', v, w] := by
    funext k; fin_cases k <;> rfl
  rwa [e0, e1] at h

/-- **The chain**: with `B, A` the `X₇`-free part and pivot at `(a₁; a₂,a₂,a₂; Y)`,
`A(Y¹)A(Y²)(B(Y)A(Y*) − B(Y*)A(Y)) = 0` with `Y¹ = (p, v, w)`, `Y² = (p, q, w)`. -/
theorem piChain (hR : PolyMA R) (hα : TypeAlpha R) (hG : GenericAgree (evalP R))
    {a : Fin 3 → K} (hA : (exitPar R a).SubA) (u v w p q r : K) :
    eval (piPt (a 1) (a 2) ![p, v, w] 0) (pderiv 7 R) *
      eval (piPt (a 1) (a 2) ![p, q, w] 0) (pderiv 7 R) *
      (eval (piPt (a 1) (a 2) ![u, v, w] 0) R * eval (piPt (a 1) (a 2) ![p, q, r] 0) (pderiv 7 R) -
        eval (piPt (a 1) (a 2) ![p, q, r] 0) R *
          eval (piPt (a 1) (a 2) ![u, v, w] 0) (pderiv 7 R)) = 0 := by
  have h1 := piSwap4 hR hα hG hA u p v w
  have h2 := piSwap5 hR hα hG hA p v q w
  have h3 := piSwap6 hR hα hG hA p q w r
  linear_combination
    eval (piPt (a 1) (a 2) ![p, q, w] 0) (pderiv 7 R) *
        eval (piPt (a 1) (a 2) ![p, q, r] 0) (pderiv 7 R) * h1 +
      eval (piPt (a 1) (a 2) ![u, v, w] 0) (pderiv 7 R) *
        eval (piPt (a 1) (a 2) ![p, q, r] 0) (pderiv 7 R) * h2 +
      eval (piPt (a 1) (a 2) ![u, v, w] 0) (pderiv 7 R) *
        eval (piPt (a 1) (a 2) ![p, v, w] 0) (pderiv 7 R) * h3

/-! ## Genericity of sub-case (A) in the level point -/

omit [Infinite K] in
theorem lgrad_eq_lg (hR : PolyMA R) (v : Fin 8) : lgrad R v = lg0 R v + X 3 * lg1 R v := by
  obtain ⟨L0, L1, h⟩ := exists_split hR v
  rw [lg0_eq h, lg1_eq h, h]

omit [Infinite K] in
/-- **Sub-case (A) holds at a generic level point**: a nonzero `g` off whose zero set the exit
parameters at `z ∘ castSucc` are in sub-case (A). -/
theorem exists_generic_subA (hR : PolyMA R) (hA : SubA R) :
    ∃ g : MvPolynomial (Fin 4) K, g ≠ 0 ∧ ∀ z : Fin 4 → K, eval z g ≠ 0 →
      (exitPar R (z ∘ Fin.castSucc)).SubA := by
  obtain ⟨hF, hC⟩ := hA
  simp only [FixedExit, not_forall] at hF
  obtain ⟨v, hv, w, hw, hvw⟩ := hF
  have hH : ∃ h ∈ [lg0 R 4, lg1 R 4, lg0 R 5, lg1 R 5],
      h ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hC
    have c1 := hc (lg0 R 4) (by simp)
    have c2 := hc (lg1 R 4) (by simp)
    have c3 := hc (lg0 R 5) (by simp)
    have c4 := hc (lg1 R 5) (by simp)
    refine ⟨?_, ?_⟩ <;> rw [lgrad_eq_lg hR] <;> simp [c1, c2, c3, c4]
  obtain ⟨h, hmem, hh⟩ := hH
  refine ⟨(lg0 R v * lg1 R w - lg1 R v * lg0 R w) * h, mul_ne_zero (sub_ne_zero.mpr hvw) hh,
    fun z hz ↦ ?_⟩
  rw [map_mul] at hz
  have hz1 := left_ne_zero_of_mul hz
  have hz2 := right_ne_zero_of_mul hz
  have e0 : ∀ x, eval (zlev (z ∘ Fin.castSucc) 0) (lg0 R x) = eval z (lg0 R x) :=
    fun x ↦ (eval_lg0_eq hR x z).symm
  have e1 : ∀ x, eval (zlev (z ∘ Fin.castSucc) 0) (lg1 R x) = eval z (lg1 R x) :=
    fun x ↦ (eval_lg1_eq hR x z).symm
  refine ⟨?_, ?_⟩
  · rintro ⟨a1, a2, a3, a4⟩
    simp only [exitPar, e0, e1] at a1 a2 a3 a4
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> simp_all
  · have idx : ∀ x ∈ ({1, 2, 4, 5} : Finset (Fin 8)), ∃ i : Fin 4,
        ![(exitPar R (z ∘ Fin.castSucc)).g10, (exitPar R (z ∘ Fin.castSucc)).g20,
          (exitPar R (z ∘ Fin.castSucc)).h40, (exitPar R (z ∘ Fin.castSucc)).h50] i =
            eval z (lg0 R x) ∧
        ![(exitPar R (z ∘ Fin.castSucc)).g11, (exitPar R (z ∘ Fin.castSucc)).g21,
          (exitPar R (z ∘ Fin.castSucc)).h41, (exitPar R (z ∘ Fin.castSucc)).h51] i =
            eval z (lg1 R x) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨0, by simp [exitPar, e0], by simp [exitPar, e1]⟩
      · exact ⟨1, by simp [exitPar, e0], by simp [exitPar, e1]⟩
      · exact ⟨2, by simp [exitPar, e0], by simp [exitPar, e1]⟩
      · exact ⟨3, by simp [exitPar, e0], by simp [exitPar, e1]⟩
    obtain ⟨i, hi0, hi1⟩ := idx v hv
    obtain ⟨j, hj0, hj1⟩ := idx w hw
    refine ⟨i, j, ?_⟩
    rw [hi0, hi1, hj0, hj1]
    intro h0
    apply hz1
    simp only [map_sub, map_mul]
    linear_combination h0

/-! ## Step 5: the factorisation -/

omit [Infinite K] in
private theorem eval_ne_of_ne {σ : Type*} [Infinite K] {Q : MvPolynomial σ K} (h : Q ≠ 0) :
    ∃ x, eval x Q ≠ 0 := by
  by_contra hc
  push Not at hc
  exact h (MvPolynomial.funext fun x ↦ by simp [hc x])

omit [Infinite K] in
private theorem vars_sub_of_dvd {a b : MvPolynomial (Fin 8) K} (hab : a ∣ b) (hb : b ≠ 0)
    {v : Fin 8} (hv : v ∈ a.vars) : v ∈ b.vars := by
  obtain ⟨c, rfl⟩ := hab
  have ha : a ≠ 0 := left_ne_zero_of_mul hb
  have hc : c ≠ 0 := right_ne_zero_of_mul hb
  rw [mem_vars_iff_degreeOf_ne_zero] at hv ⊢
  rw [degreeOf_mul_eq ha hc]
  omega

omit [Infinite K] in
/-- A substitution by `X₀`, `X₁` and constants has variables in `{0, 1}`. -/
private theorem vars_aeval01 (f : Fin 8 → MvPolynomial (Fin 8) K)
    (hf : ∀ l, ∀ k ∈ (f l).vars, k = 0 ∨ k = 1) (Q : MvPolynomial (Fin 8) K) :
    ∀ k ∈ (aeval f Q).vars, k = 0 ∨ k = 1 := by
  intro k hk
  by_contra hc
  exact O2LevelIdeal.notMem_vars_aeval (fun l _ hl ↦ hc (hf l k hl)) hk

omit [Infinite K] in
private theorem eval_piOne_eq (x : Fin 8 → K) :
    x ∘ piOne = update (piPt (x 0) (x 1) ![x 4, x 5, x 6] 0) 7 (x 7) := by
  funext k; fin_cases k <;> simp [piPt, piOne, update]

omit [Infinite K] in
private theorem eval_Ap (hR : PolyMA R) (x : Fin 8 → K) :
    eval x (rename piOne (pderiv 7 R)) =
      eval (piPt (x 0) (x 1) ![x 4, x 5, x 6] 0) (pderiv 7 R) := by
  obtain ⟨-, h7⟩ := (aff_of_degreeOf_le (hR 7)).eq
  rw [eval_rename, eval_piOne_eq, O2ConjSInfra.eval_update_of_notMem_vars h7]

private theorem eval_Bp (hR : PolyMA R) (x : Fin 8 → K) :
    eval x (rename piOne (zs 7 R)) = eval (piPt (x 0) (x 1) ![x 4, x 5, x 6] 0) R := by
  rw [eval_rename, eval_piOne_eq,
    O2ConjSInfra.eval_update_of_notMem_vars (O2LevelIdeal.notMem_vars_zs_self 7 R),
    piPt_update _ _ _ 0, O2ConjSInfra.eval_update_seven hR, ← piPt_update]
  ring

/-- The substitution `(X₀, X₁, X₁, X₁, f₄, f₅, f₆, 0)`. -/
private def sub01 (f4 f5 f6 : MvPolynomial (Fin 8) K) : Fin 8 → MvPolynomial (Fin 8) K :=
  ![X 0, X 1, X 1, X 1, f4, f5, f6, 0]

omit [Infinite K] in
private theorem eval_sub01 (f4 f5 f6 : MvPolynomial (Fin 8) K) (x : Fin 8 → K) :
    (fun k ↦ eval x (sub01 f4 f5 f6 k)) =
      piPt (x 0) (x 1) ![eval x f4, eval x f5, eval x f6] 0 := by
  funext k; fin_cases k <;> simp [sub01, piPt]

/-- The level-point map `(a₀, a₁, a₂, y) ↦ (X₂, X₀, X₁, X₃)`. -/
private def gmap : Fin 4 → Fin 8 := ![2, 0, 1, 3]

private theorem gmap_injective : Function.Injective gmap := by decide

omit [Infinite K] in
private theorem sub01C_vars (a b c : K) :
    ∀ l, ∀ k ∈ (sub01 (C a) (C b) (C c) l).vars, k = 0 ∨ k = 1 := by
  intro l k hk
  fin_cases l <;> simp [sub01, vars_X] at hk <;> simp [hk]

/-- **Lemma 14.1, strong form** over any infinite field: the factor has `γ ≠ 0`. Irreducibility
and full support are not used. -/
theorem lemma14_1_strong {R : MvPolynomial (Fin 8) K} (hP : PolyMA R)
    (hG : GenericAgree (evalP R)) (hO : OrderOne R) (hA : SubA R)
    (hpiv : rename piOne (pderiv 7 R) ≠ 0) :
    ∃ γ δ : MvPolynomial (Fin 8) K, (∀ v ∈ γ.vars, v = 0 ∨ v = 1) ∧
      (∀ v ∈ δ.vars, v = 0 ∨ v = 1) ∧ γ ≠ 0 ∧ (γ * X 7 + δ) ∣ rename piOne R := by
  have hα := hO.1
  obtain ⟨g, hg, hgen⟩ := exists_generic_subA hP hA
  set Ap := rename piOne (pderiv 7 R)
  set Bp := rename piOne (zs 7 R)
  obtain ⟨xs, hxs⟩ := eval_ne_of_ne hpiv
  set p := xs 4
  set q := xs 5
  set r := xs 6
  set γ' := aeval (sub01 (C p) (C q) (C r)) (pderiv 7 R)
  set δ' := aeval (sub01 (C p) (C q) (C r)) R
  set H1 := aeval (sub01 (C p) (X 5) (X 6)) (pderiv 7 R)
  set H2 := aeval (sub01 (C p) (C q) (X 6)) (pderiv 7 R)
  have evγ : ∀ x, eval x γ' = eval (piPt (x 0) (x 1) ![p, q, r] 0) (pderiv 7 R) := fun x ↦ by
    rw [O2ConjSInfra.eval_aeval_subst, eval_sub01]; simp
  have evδ : ∀ x, eval x δ' = eval (piPt (x 0) (x 1) ![p, q, r] 0) R := fun x ↦ by
    rw [O2ConjSInfra.eval_aeval_subst, eval_sub01]; simp
  have evH1 : ∀ x, eval x H1 = eval (piPt (x 0) (x 1) ![p, x 5, x 6] 0) (pderiv 7 R) :=
    fun x ↦ by rw [O2ConjSInfra.eval_aeval_subst, eval_sub01]; simp
  have evH2 : ∀ x, eval x H2 = eval (piPt (x 0) (x 1) ![p, q, x 6] 0) (pderiv 7 R) :=
    fun x ↦ by rw [O2ConjSInfra.eval_aeval_subst, eval_sub01]; simp
  have hstar : eval (piPt (xs 0) (xs 1) ![p, q, r] 0) (pderiv 7 R) ≠ 0 := by
    rw [← eval_Ap hP]; exact hxs
  have hγ0 : γ' ≠ 0 := fun h ↦ hstar (by rw [← evγ xs, h, map_zero])
  have hH1 : H1 ≠ 0 := fun h ↦ hstar (by rw [← evH1 xs, h, map_zero])
  have hH2 : H2 ≠ 0 := fun h ↦ hstar (by rw [← evH2 xs, h, map_zero])
  have hG0 : rename gmap g ≠ 0 := fun h ↦ hg (rename_injective _ gmap_injective (by simpa using h))
  -- the identity `γ'·B = δ'·A`
  have hT : γ' * Bp - δ' * Ap = 0 := by
    refine eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero (mul_ne_zero hG0 hH1) hH2)
      fun x hx ↦ ?_
    rw [map_mul, map_mul] at hx
    have hz : eval (x ∘ gmap) g ≠ 0 := by
      have := left_ne_zero_of_mul (left_ne_zero_of_mul hx)
      rwa [eval_rename] at this
    have e : (x ∘ gmap) ∘ Fin.castSucc = ![x 2, x 0, x 1] := by funext i; fin_cases i <;> rfl
    have hAx : (exitPar R ![x 2, x 0, x 1]).SubA := by have := hgen _ hz; rwa [e] at this
    have hc : eval (piPt (x 0) (x 1) ![p, x 5, x 6] 0) (pderiv 7 R) *
        eval (piPt (x 0) (x 1) ![p, q, x 6] 0) (pderiv 7 R) *
        (eval (piPt (x 0) (x 1) ![x 4, x 5, x 6] 0) R *
            eval (piPt (x 0) (x 1) ![p, q, r] 0) (pderiv 7 R) -
          eval (piPt (x 0) (x 1) ![p, q, r] 0) R *
            eval (piPt (x 0) (x 1) ![x 4, x 5, x 6] 0) (pderiv 7 R)) = 0 :=
      piChain hP hα hG hAx (x 4) (x 5) (x 6) p q r
    have hne : eval x H1 * eval x H2 ≠ 0 :=
      mul_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul hx)) (right_ne_zero_of_mul hx)
    rw [evH1, evH2] at hne
    rw [map_sub, map_mul, map_mul, evγ, evδ, eval_Ap hP, eval_Bp hP]
    have := (mul_eq_zero.mp hc).resolve_left hne
    linear_combination this
  have hRp : rename piOne R = Bp + X 7 * Ap := by
    obtain ⟨he, -⟩ := (aff_of_degreeOf_le (hP 7)).eq
    conv_lhs => rw [he]
    rw [map_add, map_mul, rename_X, add_comm]
    rfl
  have hmain : γ' * rename piOne R = Ap * (γ' * X 7 + δ') := by
    rw [hRp]; linear_combination hT
  -- remove the gcd of `(γ', δ')`
  let _ := UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial (Fin 8) K)
  obtain ⟨γ, δ, hγ, hδ, hu⟩ := extract_gcd γ' δ'
  have hrel : IsRelPrime γ δ := gcd_isUnit_iff_isRelPrime.mp hu
  generalize gcd γ' δ' = d at hγ hδ
  have hd0 : d ≠ 0 := fun h ↦ hγ0 (by rw [hγ, h, zero_mul])
  have hγne : γ ≠ 0 := fun h ↦ hγ0 (by rw [hγ, h, mul_zero])
  have hmain' : γ * rename piOne R = Ap * (γ * X 7 + δ) := by
    apply mul_left_cancel₀ hd0
    rw [hγ, hδ] at hmain
    linear_combination hmain
  have hq : IsRelPrime (γ * X 7 + δ) γ := by
    intro d hdq hdγ
    refine hrel hdγ ?_
    have : δ = (γ * X 7 + δ) - X 7 * γ := by ring
    rw [this]
    exact dvd_sub hdq (dvd_mul_of_dvd_right hdγ _)
  have hdvd : (γ * X 7 + δ) ∣ rename piOne R * γ := by
    rw [show rename piOne R * γ = γ * rename piOne R from mul_comm _ _, hmain']
    exact dvd_mul_left _ _
  refine ⟨γ, δ, fun v hv ↦ ?_, fun v hv ↦ ?_, hγne, hq.dvd_of_dvd_mul_right hdvd⟩
  · have hv' := vars_sub_of_dvd (Dvd.intro_left d hγ.symm) hγ0 hv
    exact vars_aeval01 _ (sub01C_vars p q r) _ v hv'
  · by_cases hδ0 : δ' = 0
    · have : δ = 0 := by
        rw [hδ0] at hδ
        exact (mul_eq_zero.mp hδ.symm).resolve_left hd0
      simp [this] at hv
    · have hv' := vars_sub_of_dvd (Dvd.intro_left d hδ.symm) hδ0 hv
      exact vars_aeval01 _ (sub01C_vars p q r) _ v hv'

/-- **Lemma 14.1** over any infinite field. -/
theorem lemma14_1_of_infinite : Lemma14_1 (K := K) := by
  intro R hP _hI _hV hG hO hA hpiv
  obtain ⟨γ, δ, h1, h2, h3, h4⟩ := lemma14_1_strong hP hG hO hA hpiv
  exact ⟨γ, δ, h1, h2, Or.inl h3, h4⟩

end

/-- **Lemma 14.1** (rigid exit on `Π₁`, O2F-67), characteristic zero. -/
theorem lemma14_1 {K : Type*} [Field K] [CharZero K] : Lemma14_1 (K := K) := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  exact lemma14_1_of_infinite

end IntegrableSystems.CubeType.O2ConjS1
