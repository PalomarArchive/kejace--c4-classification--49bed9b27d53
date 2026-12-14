module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Thm631TowerCore
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S16Pair

/-!
# The tower step of Theorem 63.1 (`WSlotTower`, O2F-80)

Jet tower `docs/conjectures/o2-jet-tower.md` §§56, 63 (Theorems 56.6, 63.1).

**Route** (not the paper's `ε²/ε³` expansion on generic data, but an exact restriction): on the
data family `G` (all level-one values equal to `a₁`, the six level-two values `a₂ + εξ_ij`), every
lower cube has `w = 0` (its level-one slots are on the diagonal), so its value is exactly
`φ(x_{s(c)})`, and the slot-`s` value of all four upper cubes is the same. The cleared top
equalities become `Π_i w_i A_j = Π_j w_j A_i`, and their `ε⁴` coefficients
`P_i Ω_i D_j = P_j Ω_j D_i` (`t631_core`) force the gradient `Ω` of `w` at the upper diagonal point
to vanish (`t631_final`), in the regular and the singular case of Lemma 56.2 alike. Then `w`
vanishes with its gradient on the diagonal, and `w = 0` (`t631_diag`).

* `t631_diag`: a polynomial of degree `≤ 1` in `X₁, X₂, X₃` that vanishes with `∂₂, ∂₃` on
  `X₂ = X₃ = X₁` is zero.
* `t631_affine_rep`, `t631_pderiv2_quad`, `t631_exitGrad`, `t631_lam_s`, `t631_grad`: the inputs of `t631_core` from the setting of `WSlotTower`.

Not claimed: `WSlotTower` itself (the final assembly of these pieces is not written yet).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.O2ConjSInfra O2MainConditional O2LevelIdeal O2ConjS O2PairTower

noncomputable section

variable {K : Type*} [Field K]

section Diag

private theorem aeval_update_X_of_notMem {k : Fin 8} {q : MvPolynomial (Fin 8) K} (h : k ∉ q.vars)
    (t : MvPolynomial (Fin 8) K) : aeval (update X k t) q = q := by
  rw [aeval_update_of_notMem h X t (X k), update_eq_self, aeval_X_left_apply]

private theorem taylor_one {k : Fin 8} {p : MvPolynomial (Fin 8) K} (h : p.degreeOf k ≤ 1)
    (t : MvPolynomial (Fin 8) K) :
    p = (X k - t) * pderiv k p + aeval (update X k t) p := by
  obtain ⟨he, hk⟩ := (aff_of_degreeOf_le h).eq
  have hz : k ∉ (p - X k * pderiv k p).vars := by
    rw [show p - X k * pderiv k p = zs k p by linear_combination he]
    exact notMem_vars_zs_self k p
  have e : aeval (update X k t) p = t * pderiv k p + (p - X k * pderiv k p) := by
    conv_lhs => rw [show p = X k * pderiv k p + (p - X k * pderiv k p) by ring]
    rw [map_add, map_mul, aeval_X, update_self, aeval_update_X_of_notMem hk,
      aeval_update_X_of_notMem hz]
  rw [e]; ring

private theorem one_mem_vars_sub (k : Fin 8) (hk : k ≠ 1) :
    (1 : Fin 8) ∈ (X k - X 1 : MvPolynomial (Fin 8) K).vars := by
  by_contra h
  have := pderiv_eq_zero_of_notMem_vars h
  rw [map_sub, pderiv_X, pderiv_X_self, Pi.single_apply, if_neg hk] at this
  simp at this

/-- The diagonal substitution `X₂, X₃ ↦ X₁`. -/
def t631ρ : Fin 8 → MvPolynomial (Fin 8) K := update (update X 3 (X 1)) 2 (X 1)

/-- **A polynomial affine in `X₁, X₂, X₃` that vanishes with `∂₂, ∂₃` on `X₂ = X₃ = X₁` is zero.** -/
theorem t631_diag [CharZero K] {f : MvPolynomial (Fin 8) K} (h1 : f.degreeOf 1 ≤ 1) (h2 : f.degreeOf 2 ≤ 1)
    (h3 : f.degreeOf 3 ≤ 1)
    (H0 : aeval (t631ρ (K := K)) f = 0)
    (H2 : aeval (t631ρ (K := K)) (pderiv 2 f) = 0)
    (H3 : aeval (t631ρ (K := K)) (pderiv 3 f) = 0) : f = 0 := by
  set σ3 := aeval (R := K) (update (X : Fin 8 → MvPolynomial (Fin 8) K) 3 (X 1)) with hσ3
  set σ2 := aeval (R := K) (update (X : Fin 8 → MvPolynomial (Fin 8) K) 2 (X 1)) with hσ2
  have hcomp : ∀ q, σ2 (σ3 q) = aeval (t631ρ (K := K)) q := by
    intro q
    rw [hσ2, hσ3, ← AlgHom.comp_apply, comp_aeval]
    rw [t631ρ]
    congr 2
    funext k
    by_cases k2 : k = 2
    · subst k2; simp
    · by_cases k3 : k = 3
      · subst k3; simp
      · simp [update_of_ne k2, update_of_ne k3]
  -- `f = (X₃ − X₁)∂₃f + σ₃f`
  have e3 := taylor_one h3 (X 1)
  have d23 : (pderiv 3 f).degreeOf 2 ≤ 1 := (degreeOf_pderiv_le' (2 : Fin 8) (3 : Fin 8) f).trans h2
  have d32 : (pderiv 2 f).degreeOf 3 ≤ 1 := (degreeOf_pderiv_le' (3 : Fin 8) (2 : Fin 8) f).trans h3
  have hf3 : (3 : Fin 8) ∉ (pderiv 3 f).vars := (aff_of_degreeOf_le h3).eq.2
  have hf2 : (2 : Fin 8) ∉ (pderiv 2 f).vars := (aff_of_degreeOf_le h2).eq.2
  -- `∂₃f = (X₂ − X₁)∂₂∂₃f + σ₂∂₃f`, and `σ₂∂₃f = σ(∂₃f) = 0`
  have e32 := taylor_one d23 (X 1)
  have hs3 : σ2 (pderiv 3 f) = 0 := by
    rw [← H3, ← hcomp, hσ3, aeval_update_X_of_notMem hf3]
  -- `σ₃∂₂f = 0`
  have e2' := taylor_one d32 (X 1)
  have hσ3d2 : σ3 (pderiv 2 f) = 0 := by
    have h2' : (2 : Fin 8) ∉ (σ3 (pderiv 2 f)).vars := by
      rw [show σ3 (pderiv 2 f) = pderiv 2 f - (X 3 - X 1) * pderiv 3 (pderiv 2 f) by
        rw [hσ3]; linear_combination -e2']
      intro hm
      rcases Finset.mem_union.mp (vars_sub_subset _ hm) with hm | hm
      · exact hf2 hm
      · rcases Finset.mem_union.mp (vars_mul _ _ hm) with hm | hm
        · rcases Finset.mem_union.mp (vars_sub_subset _ hm) with hm | hm <;>
            simp [vars_X] at hm
        · exact (notMem_vars_pderiv 3 hf2) hm
    rw [← aeval_update_X_of_notMem h2' (X 1), ← hσ2, hcomp, H2]
  -- `σ₃f = (X₂ − X₁)∂₂σ₃f + σf` with `∂₂σ₃f = σ₃∂₂f = 0`
  have hd2σ : pderiv 2 (σ3 f) = 0 := by
    have : σ3 f = f - (X 3 - X 1) * pderiv 3 f := by rw [hσ3]; linear_combination -e3
    rw [this, ← hσ3d2]
    rw [show σ3 (pderiv 2 f) = pderiv 2 f - (X 3 - X 1) * pderiv 3 (pderiv 2 f) by
      rw [hσ3]; linear_combination -e2']
    simp only [map_sub, Derivation.leibniz, pderiv_X, smul_eq_mul, Pi.single_apply]
    rw [ParityPencil.pderiv_comm 2 3]
    simp
  have dσ2 : (σ3 f).degreeOf 2 ≤ 1 := by
    rw [show σ3 f = f - (X 3 - X 1) * pderiv 3 f by rw [hσ3]; linear_combination -e3]
    refine (degreeOf_sub_le 2 _ _).trans (max_le h2 ?_)
    refine (degreeOf_mul_le 2 _ _).trans ?_
    have : (X 3 - X 1 : MvPolynomial (Fin 8) K).degreeOf 2 = 0 :=
      degreeOf_eq_zero_of_notMem (fun hm ↦ by
        rcases Finset.mem_union.mp (vars_sub_subset _ hm) with hm | hm <;> simp [vars_X] at hm)
    rw [this, zero_add]; exact d23
  have e2 := taylor_one dσ2 (X 1)
  rw [hd2σ, mul_zero, zero_add, ← hσ2, hcomp, H0] at e2
  -- assemble: `f = (X₃ − X₁)(X₂ − X₁)·∂₂∂₃f`
  rw [hs3, add_zero] at e32
  have hf : f = (X 3 - X 1) * (X 2 - X 1) * pderiv 2 (pderiv 3 f) := by
    have h := e3
    rw [show (aeval (update X 3 (X 1))) f = σ3 f from rfl, e2] at h
    linear_combination h + (X 3 - X 1) * e32
  by_contra hne
  have hc : pderiv 2 (pderiv 3 f) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hf; exact hne hf
  have hX3 : (X 3 - X 1 : MvPolynomial (Fin 8) K) ≠ 0 := fun h0 ↦ by
    have := one_mem_vars_sub (K := K) 3 (by decide); rw [h0] at this; simp at this
  have hX2 : (X 2 - X 1 : MvPolynomial (Fin 8) K) ≠ 0 := fun h0 ↦ by
    have := one_mem_vars_sub (K := K) 2 (by decide); rw [h0] at this; simp at this
  have hdeg := degreeOf_mul_eq (n := (1 : Fin 8)) (mul_ne_zero hX3 hX2) hc
  rw [degreeOf_mul_eq hX3 hX2, ← hf] at hdeg
  have a3 := degreeOf_pos_of_mem_vars (one_mem_vars_sub (K := K) 3 (by decide))
  have a2 := degreeOf_pos_of_mem_vars (one_mem_vars_sub (K := K) 2 (by decide))
  omega

end Diag

section Tower

variable [CharZero K]

/-- A polynomial in `a₂` only, of degree `≤ 1`, is `c₀ + c₁a₂`. -/
theorem t631_affine_rep {q : MvPolynomial (Fin 3) K} (h0 : pderiv 0 q = 0) (h1 : pderiv 1 q = 0)
    (h2 : q.degreeOf 2 ≤ 1) : ∃ c0 c1 : K, q = C c0 + C c1 * X 2 := by
  set q1 := pderiv 2 q with hq1
  have hq1v : q1.vars = ∅ := by
    ext v
    simp only [Finset.notMem_empty, iff_false]
    fin_cases v
    · exact notMem_vars_pderiv 2 (notMem_vars_of_pderiv_eq_zero h0)
    · exact notMem_vars_pderiv 2 (notMem_vars_of_pderiv_eq_zero h1)
    · exact (aff_of_degreeOf_le h2).eq.2
  have e1 := vars_eq_empty_iff_eq_C.mp hq1v
  set q0 := q - X 2 * q1 with hq0
  have hd : ∀ v : Fin 3, pderiv v q0 = 0 := by
    intro v
    rw [hq0, map_sub, Derivation.leibniz, pderiv_X, e1, pderiv_C]
    fin_cases v
    · simp [h0]
    · simp [h1]
    · simp [hq1]; rw [← e1]; ring
  have hq0v : q0.vars = ∅ := by
    ext v; simp only [Finset.notMem_empty, iff_false]
    exact notMem_vars_of_pderiv_eq_zero (hd v)
  refine ⟨q0.coeff 0, q1.coeff 0, ?_⟩
  rw [← vars_eq_empty_iff_eq_C.mp hq0v, ← e1, hq0]; ring

/-- `∂_r∂_t (Π_s·w) = w` for `w` free of the slots `4, 5, 6`. -/
theorem t631_pderiv2_quad {s : Fin 8} (hs : s ∈ ({4, 5, 6} : Finset (Fin 8)))
    {w : MvPolynomial (Fin 8) K} (hw : ∀ v : Fin 8, 3 < v → v ∉ w.vars) :
    ∃ k l : Fin 8, pderiv l (pderiv k (slotQuad s * w)) = w := by
  have h4 : pderiv 4 w = 0 := pderiv_eq_zero_of_notMem_vars (hw 4 (by decide))
  have h5 : pderiv 5 w = 0 := pderiv_eq_zero_of_notMem_vars (hw 5 (by decide))
  have h6 : pderiv 6 w = 0 := pderiv_eq_zero_of_notMem_vars (hw 6 (by decide))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  · exact ⟨6, 5, by simp [slotQuad, Derivation.leibniz, pderiv_X, h5, h6, Pi.single_apply]⟩
  · exact ⟨6, 4, by simp [slotQuad, Derivation.leibniz, pderiv_X, h4, h6, Pi.single_apply]⟩
  · exact ⟨5, 4, by simp [slotQuad, Derivation.leibniz, pderiv_X, h4, h5, Pi.single_apply]⟩

/-- The slope `φ′(a₂)` of the exit is `κ/γ(a₂)²` with `κ = n₀d₁ − n₁d₀`. -/
theorem t631_exitGrad {R : MvPolynomial (Fin 8) K} (E : ExitData R) {cd0 cd1 cn0 cn1 : K}
    (hDrep : E.eD = C cd0 + C cd1 * X 2) (hNrep : E.eN = C cn0 + C cn1 * X 2) (a : Fin 3 → K)
    (ha : cd0 + cd1 * a 2 ≠ 0) :
    E.exitGrad a 2 = (cn0 * cd1 - cn1 * cd0) / (cd0 + cd1 * a 2) ^ 2 := by
  simp only [ExitData.exitGrad, ExitData.exitAt, hDrep, hNrep]
  simp [Derivation.leibniz, pderiv_X]
  generalize hγ : cd0 + cd1 * a 2 = γ at *
  field_simp
  linear_combination cn1 * hγ

/-- **`λ_s ≡ 0`**: the Hessian `(X₇ − φ′X_s)·λ` is multiaffine and `φ′ ≢ 0`. -/
theorem t631_lam_s {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (E : ExitData R)
    (hD : E.eD ≠ 0) {s : Fin 8} (hs : s ∈ ({4, 5, 6} : Finset (Fin 8))) {cd0 cd1 cn0 cn1 : K}
    (hDrep : E.eD = C cd0 + C cd1 * X 2) (hNrep : E.eN = C cn0 + C cn1 * X 2)
    (hκ : cn0 * cd1 - cn1 * cd0 ≠ 0) (hl6 : E.lam 6 = -E.lam 4 - E.lam 5)
    (hgen3 : Generic3 (fun a : Fin 3 → K ↦
      homogeneousComponent 2 (trAt (loPt (a 0) (a 1) (a 2) (E.exitAt a)) R) =
        (X 7 - C (E.exitGrad a 2) * X s) * lamLin (fun i ↦ E.lamPt a (![1, 2, 4, 5] i)))) :
    E.lam s = 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  obtain ⟨g, hg, hgen⟩ := hgen3
  refine eq_zero_of_generic (mul_ne_zero hg hD) fun a ha ↦ ?_
  rw [map_mul] at ha
  have hDa : eval a E.eD ≠ 0 := right_ne_zero_of_mul ha
  have hDa' : cd0 + cd1 * a 2 ≠ 0 := by simpa [hDrep] using hDa
  have hc := t631_exitGrad E hDrep hNrep a hDa'
  have hc0 : E.exitGrad a 2 ≠ 0 := by
    rw [hc]; exact div_ne_zero hκ (pow_ne_zero 2 hDa')
  have hH := hgen a (left_ne_zero_of_mul ha)
  have hMA := O2Thm5Tower.polyMA_homogeneousComponent
    (polyMA_trAt (loPt (a 0) (a 1) (a 2) (E.exitAt a)) R) 2
  have h0 := pderiv_eq_zero_of_notMem_vars (aff_of_degreeOf_le (hMA s)).eq.2
  rw [hH] at h0
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  · simp [lamLin, Derivation.leibniz, pderiv_X, Pi.single_apply, ExitData.lamPt] at h0
    have h1 := congrArg (MvPolynomial.eval (0 : Fin 8 → K)) h0
    simp only [map_add, map_neg, map_mul, map_sub, eval_C, map_zero] at h1
    exact (mul_eq_zero.mp (show (2 * eval a E.eD * E.exitGrad a 2) * eval a (E.lam 4) = 0 by
      linear_combination -h1)).resolve_left (by simp [h2, hDa, hc0])
  · simp [lamLin, Derivation.leibniz, pderiv_X, Pi.single_apply, ExitData.lamPt] at h0
    have h1 := congrArg (MvPolynomial.eval (0 : Fin 8 → K)) h0
    simp only [map_add, map_neg, map_mul, map_sub, eval_C, map_zero] at h1
    exact (mul_eq_zero.mp (show (2 * eval a E.eD * E.exitGrad a 2) * eval a (E.lam 5) = 0 by
      linear_combination -h1)).resolve_left (by simp [h2, hDa, hc0])
  · simp [lamLin, Derivation.leibniz, pderiv_X, Pi.single_apply, ExitData.lamPt] at h0
    have h1 := congrArg (MvPolynomial.eval (0 : Fin 8 → K)) h0
    simp only [map_add, map_neg, map_mul, map_sub, eval_C, map_zero] at h1
    rw [hl6]; simp only [map_sub, map_neg]
    exact (mul_eq_zero.mp (show (2 * eval a E.eD * E.exitGrad a 2) *
      (-eval a (E.lam 4) - eval a (E.lam 5)) = 0 by
      linear_combination -h1)).resolve_left (by simp [h2, hDa, hc0])

theorem t631_eval_aeval {n : ℕ} (a : Fin n → K) (f : Fin 8 → MvPolynomial (Fin n) K)
    (w : MvPolynomial (Fin 8) K) : eval a (aeval f w) = eval (fun j ↦ eval a (f j)) w := by
  induction w using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]

/-- The first-order data of `R` at a level point: `∂₇R = 0` and `∂_k∂₇R = eD·λ_k`. -/
theorem t631_grad {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (E : ExitData R)
    (hl7 : E.lam 7 = 0) (b : Fin 3 → K) :
    (∀ y, eval (loPt (b 0) (b 1) (b 2) y) (pderiv 7 R) = 0) ∧
    ∀ k, eval (loPt (b 0) (b 1) (b 2) 0) (pderiv k (pderiv 7 R)) = eval b E.eD * eval b (E.lam k) := by
  refine ⟨fun y ↦ by rw [eval_pderiv_loPt E b y 7, hl7, map_zero, mul_zero], fun k ↦ ?_⟩
  rw [ParityPencil.pderiv_comm k 7]
  have hP : PolyMA (pderiv k R) := fun v ↦ (degreeOf_pderiv_le' v k R).trans (hR v)
  have h := t631_slope (B := K) hP (loPt (b 0) (b 1) (b 2) 0)
  have u1 : update (loPt (b 0) (b 1) (b 2) 0) 7 1 = loPt (b 0) (b 1) (b 2) 1 := by
    funext v; fin_cases v <;> rfl
  have u0 : update (loPt (b 0) (b 1) (b 2) 0) 7 0 = loPt (b 0) (b 1) (b 2) 0 := by
    funext v; fin_cases v <;> rfl
  rw [u1, u0] at h
  simp only [show ∀ (v : Fin 8 → K) (q : MvPolynomial (Fin 8) K), aeval v q = eval v q from
    fun _ _ ↦ rfl] at h
  rw [← h, eval_pderiv_loPt, eval_pderiv_loPt]
  ring

end Tower


end

end IntegrableSystems.CubeType.O2ConjS1
