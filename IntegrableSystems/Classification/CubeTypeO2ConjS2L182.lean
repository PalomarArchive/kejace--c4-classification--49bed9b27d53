module

public import IntegrableSystems.Classification.CubeTypeO2ConjSLead
public import IntegrableSystems.Classification.CubeTypeO2ConjS2Defs

/-!
# Lemma 18.2 (O2F-38): the cubic blow-up of a Case J rule at a level point

Jet tower `docs/conjectures/o2-jet-tower.md` §18; plan `docs/formalization/o2-conjS-tickets.md` §5.

For a good rule `w2Poly (jF f)` and a level frame `(a₀, …, a₄)` with `f(a₀,…,a₃) = f(a₁,…,a₄) = 0`,
the two translates `trAt (loPt a₀ a₁ a₂ a₃)` and `trAt (loPt a₁ a₂ a₃ a₄)` form a pair with a
vanishing tower (`pairTower_of_frame`); their lowest components are the cubic parts, and these are
`w2Poly (jF (dLin f a))` with `dLin f a` the differential of `f` at `a`. `pairTower_leading` (m = n = 3)
then gives the vanishing cross polynomials of the pair of cubic blow-ups.

Not claimed: Lemma 18.3, Theorem 15.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS2

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.O2MainConditional IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2ConjS IntegrableSystems.CubeType.O2PairTable
open IntegrableSystems.CubeType.O2PairTower IntegrableSystems.CubeType.O2Thm5Segre

noncomputable section

variable {K : Type*} [Field K]

/-- The differential of `f` at `a`, as a linear form. -/
def dLin (f : MvPolynomial (Fin 4) K) (a : Fin 4 → K) : MvPolynomial (Fin 4) K :=
  ∑ k, C (eval a (pderiv k f)) * X k

/-! ### Homogeneous components of a product with a homogeneous polynomial -/

theorem homogeneousComponent_mul_homogeneous {σ : Type*} {d : ℕ} {h : MvPolynomial σ K}
    (hh : h.IsHomogeneous d) (n : ℕ) (p : MvPolynomial σ K) :
    homogeneousComponent n (h * p) = if d ≤ n then h * homogeneousComponent (n - d) p else 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial e c =>
    have hm : (h * monomial e c).IsHomogeneous (d + e.degree) :=
      hh.mul (isHomogeneous_monomial c rfl)
    rw [homogeneousComponent_of_mem hm,
      homogeneousComponent_of_mem (isHomogeneous_monomial c (rfl : e.degree = e.degree))]
    by_cases h1 : n = d + e.degree
    · have h2 : d ≤ n := by omega
      have h3 : n - d = e.degree := by omega
      simp [h1, h3]
    · by_cases h2 : d ≤ n
      · have : n - d ≠ e.degree := by omega
        simp [h1, h2, this]
      · simp [h1, h2]
  | add p q hp hq =>
    rw [mul_add, map_add, hp, hq, map_add, mul_add]
    split_ifs <;> simp

/-! ### The translate of a polynomial: components of order `0` and `1` -/

/-- `f(X + a)`. -/
private def shiftP (a : Fin 4 → K) (f : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 4) K :=
  aeval (fun k ↦ X k + C (a k)) f

private theorem shiftP_components (a : Fin 4 → K) (f : MvPolynomial (Fin 4) K) :
    homogeneousComponent 0 (shiftP a f) = C (eval a f) ∧
      homogeneousComponent 1 (shiftP a f) = dLin f a := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨?_, ?_⟩
    · simp [shiftP]
    · have h : (shiftP a (C c)).IsHomogeneous 0 := by simpa [shiftP] using isHomogeneous_C _ c
      rw [homogeneousComponent_of_mem h]; simp [dLin]
  | add p q hp hq =>
    refine ⟨?_, ?_⟩
    · rw [show shiftP a (p + q) = shiftP a p + shiftP a q from map_add _ _ _, map_add, hp.1, hq.1,
        map_add, ← C_add]
    · rw [show shiftP a (p + q) = shiftP a p + shiftP a q from map_add _ _ _, map_add, hp.2, hq.2]
      simp only [dLin, map_add, C_add, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    have e : shiftP a (p * X n) = X n * shiftP a p + C (a n) * shiftP a p := by
      simp only [shiftP, map_mul, aeval_X]; ring
    have hX : (X n : MvPolynomial (Fin 4) K).IsHomogeneous 1 := isHomogeneous_X K n
    refine ⟨?_, ?_⟩
    · rw [e, map_add, homogeneousComponent_mul_homogeneous hX, homogeneousComponent_C_mul, hp.1]
      simp [mul_comm]
    · rw [e, map_add, homogeneousComponent_mul_homogeneous hX, homogeneousComponent_C_mul, hp.2]
      simp only [le_refl, ite_true, Nat.sub_self, hp.1]
      have hd : ∀ k, eval a (pderiv k (p * X n)) =
          eval a (pderiv k p) * a n + (if n = k then eval a p else 0) := fun k ↦ by
        rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
          eval_X]
        by_cases h : n = k
        · subst h; simp; ring
        · simp [h, Pi.single_apply, Ne.symm h]; ring
      simp only [dLin, hd, add_mul, Finset.sum_add_distrib, C_add, C_mul]
      have h2 : ∑ x, C (if n = x then MvPolynomial.eval a p else 0) * X x = X n * C (MvPolynomial.eval a p) := by
        rw [Finset.sum_eq_single n]
        · simp [mul_comm]
        · intro b _ hb; simp [Ne.symm hb]
        · simp
      rw [h2, Finset.mul_sum, add_comm]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by ring

/-! ### Translating and decomposing `w2Poly` -/

theorem trAt_eq_aeval {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (x₀ : Fin 8 → K) :
    trAt x₀ R = aeval (fun v ↦ X v + C (x₀ v)) R := by
  conv_rhs => rw [← Multiaffine.polynomial_recover R hR]
  simp [trAt, cubePull, Multiaffine.polynomial, Multiaffine.recover, map_sum, map_prod]

private theorem aeval_dl (a₀ a₁ a₂ a₃ : K) (p : Fin 2) :
    aeval (fun v ↦ X v + C (loPt a₀ a₁ a₂ a₃ v)) (dl p : MvPolynomial (Fin 8) K) = dl p := by
  fin_cases p <;> simp [dl, loPt] <;> ring

private theorem aeval_dl' (a₀ a₁ a₂ a₃ : K) (p : Fin 2) :
    aeval (fun v ↦ X v + C (loPt a₀ a₁ a₂ a₃ v)) (dl' p : MvPolynomial (Fin 8) K) = dl' p := by
  fin_cases p <;> simp [dl', loPt] <;> ring

private theorem aeval_w2Poly (a₀ a₁ a₂ a₃ : K) (F : Fin 2 → Fin 2 → MvPolynomial (Fin 4) K) :
    aeval (fun v ↦ X v + C (loPt a₀ a₁ a₂ a₃ v)) (w2Poly F) =
      w2Poly (fun p q ↦ shiftP ![a₀, a₁, a₂, a₃] (F p q)) := by
  unfold w2Poly
  simp only [map_sum, map_mul, aeval_dl, aeval_dl']
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  congr 1
  rw [aeval_rename]
  have h := AlgHom.congr_fun (MvPolynomial.comp_aeval (R := K)
    (φ := rename (levelArgs p q)) (fun k : Fin 4 ↦ (X k + C (![a₀, a₁, a₂, a₃] k) :
      MvPolynomial (Fin 4) K))) (F p q)
  simp only [AlgHom.comp_apply] at h
  rw [shiftP, h]
  congr 2
  funext k
  fin_cases p <;> fin_cases q <;> fin_cases k <;> simp [levelArgs, barSlot, barSlot', loPt]

private theorem eval_loPt_w2Poly (a₀ a₁ a₂ a₃ : K) (F : Fin 2 → Fin 2 → MvPolynomial (Fin 4) K) :
    eval (loPt a₀ a₁ a₂ a₃) (w2Poly F) = 0 := by
  unfold w2Poly
  simp only [map_sum, map_mul]
  refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
  fin_cases p <;> simp [dl, loPt]

private theorem homogeneousComponent_w2Poly (G : Fin 2 → Fin 2 → MvPolynomial (Fin 4) K) (n : ℕ) :
    homogeneousComponent n (w2Poly G) =
      if 2 ≤ n then w2Poly (fun p q ↦ homogeneousComponent (n - 2) (G p q)) else 0 := by
  have hd : ∀ p q, (dl p * dl' q : MvPolynomial (Fin 8) K).IsHomogeneous 2 := fun p q ↦ by
    have h1 : (dl p : MvPolynomial (Fin 8) K).IsHomogeneous 1 := by
      fin_cases p <;> simp only [dl] <;>
        exact (isHomogeneous_X K _).sub (isHomogeneous_X K _)
    have h2 : (dl' q : MvPolynomial (Fin 8) K).IsHomogeneous 1 := by
      fin_cases q <;> simp only [dl'] <;>
        exact (isHomogeneous_X K _).sub (isHomogeneous_X K _)
    simpa using h1.mul h2
  unfold w2Poly
  simp only [map_sum, homogeneousComponent_mul_homogeneous (hd _ _),
    ← rename_homogeneousComponent]
  by_cases h : 2 ≤ n <;> simp [h]

/-! ### The components of the translate of a Case J rule -/

private theorem trAt_jF_components {f : MvPolynomial (Fin 4) K} (hR : PolyMA (w2Poly (jF f)))
    (a₀ a₁ a₂ a₃ : K) (h0 : eval ![a₀, a₁, a₂, a₃] f = 0) :
    (∀ k < 3, homogeneousComponent k (trAt (loPt a₀ a₁ a₂ a₃) (w2Poly (jF f))) = 0) ∧
      homogeneousComponent 3 (trAt (loPt a₀ a₁ a₂ a₃) (w2Poly (jF f))) =
        w2Poly (jF (dLin f ![a₀, a₁, a₂, a₃])) := by
  have e : trAt (loPt a₀ a₁ a₂ a₃) (w2Poly (jF f)) =
      w2Poly (fun p q ↦ C (jT p q) * shiftP ![a₀, a₁, a₂, a₃] f) := by
    rw [trAt_eq_aeval hR, aeval_w2Poly]
    simp [jF, shiftP]
  have hc := shiftP_components ![a₀, a₁, a₂, a₃] f
  rw [h0] at hc
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [e, homogeneousComponent_w2Poly]
    interval_cases k
    · simp
    · simp
    · simp [hc.1, w2Poly]
  · rw [e, homogeneousComponent_w2Poly]
    simp [hc.2]
    rfl

/-- **Lemma 18.2** (blow-up of a Case J rule at a level point). For `f` with `w2Poly (jF f)` a good
rule and a level frame `a₀, …, a₄` with `f(a₀,…,a₃) = f(a₁,…,a₄) = 0`, the pair of cubic blow-ups
`w2Poly (jF (dLin f ·))` at the lower and the upper level point has vanishing cross polynomials. -/
theorem lemma182 [Infinite K] {f : MvPolynomial (Fin 4) K} (hG : GoodRule (w2Poly (jF f)))
    {a₀ a₁ a₂ a₃ a₄ : K} (h0 : eval ![a₀, a₁, a₂, a₃] f = 0) (h1 : eval ![a₁, a₂, a₃, a₄] f = 0)
    (j : Fin 4) :
    crossPolyV2 (tbl (w2Poly (jF (dLin f ![a₀, a₁, a₂, a₃]))))
      (tbl (w2Poly (jF (dLin f ![a₁, a₂, a₃, a₄])))) 0 j = 0 := by
  have hR := hG.1
  have hGA := hG.2.2.2
  have e0 : eval (fun v ↦ (![a₀, a₁, a₂, a₃, a₄] : Fin 5 → K) (O2Thm12Pair.lvLo v)) (w2Poly (jF f)) = 0 := by
    rw [← loPt_eq]; exact eval_loPt_w2Poly _ _ _ _ _
  have e1 : eval (fun v ↦ (![a₀, a₁, a₂, a₃, a₄] : Fin 5 → K) (O2Thm12Pair.lvUp v)) (w2Poly (jF f)) = 0 := by
    rw [← loPt_eq_up (a₀ := a₀)]; exact eval_loPt_w2Poly _ _ _ _ _
  have hT := pairTower_of_frame hR hGA _ e0 e1
  rw [← loPt_eq, ← loPt_eq_up] at hT
  obtain ⟨c0, d0⟩ := trAt_jF_components hR a₀ a₁ a₂ a₃ h0
  obtain ⟨c1, d1⟩ := trAt_jF_components hR a₁ a₂ a₃ a₄ h1
  have := O2ConjSInfra.pairTower_leading (m := 3) (n := 3) (polyMA_trAt _ _) (polyMA_trAt _ _)
    (by norm_num) (by norm_num) c0 c1 hT j
  rw [d0, d1] at this
  exact this

end

end IntegrableSystems.CubeType.O2ConjS2
