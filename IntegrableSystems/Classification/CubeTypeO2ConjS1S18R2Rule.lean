module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18R2Pair
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18Rule
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18RMob
public import IntegrableSystems.Classification.CubeTypeO2ConjS1ZupNFLow
public import IntegrableSystems.Classification.CubeTypeO2ConjS1ZupNFLam
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Sigma

/-!
# S1.8: case (L) with `g′ ≡ 0` gives `K′ = 0` (lane L32; Propositions 86.5, 86.8, 87.2 Step 1)

`docs/conjectures/o2-jet-tower.md` §§86.1, 86.3, 87.2; tickets `docs/formalization/o2-conjS-S18-tickets.md`
§4 (86f, 86m, 86o), §6.1.

The shared step "case (L) ⇒ `K′ = 0`" of Propositions 86.5 (constant exit), 86.8 (Möbius exit, `∅`/`{5}`)
and 87.2 Step 1 (Möbius exit, `{1,2,3,4}`), proved at the rule from `UpNF` (O2F-83e, open):

1. **Rank form of `K′`.** In case (L) with `g′ ≡ 0` the lower rule is `λ_a(Δ′)·(X₇ − pX₃ − c_a·Δ)`, so the rows
   of `K_a` are proportional to `λ_a = eD·N(a₀, a₂)·w(a)` (Lemma 65.1 (2), `lemma65_1b`): `K_a(·; e₀)w₅ = K_a(·; e₁)w₄`.
   This is a closed condition in `a` (`closure_psi`: a function `q₁(b)f₁(b; ψ(b₁)) + q₂(b)f₂(b; ψ(b₁))` with `fᵢ`
   affine in the top vanishes wherever `γ(b₁) ≠ 0` if it vanishes generically), so it holds at the upper point
   `a′ = (a₁, a₂, ψ(a₁))`, where `K_{a′} = K′` and `μ_{a′} = eD(a′)γ(a₁)·w(a′)`: the rows of `K′` are
   proportional to `μ_{a′}`.
2. **The first pair on two slices** (`kp_or_c_zero`, all pairs of upper faces from `firstPairBridgeAll`): `K′ = 0`
   or `c_a = 0`.
3. If `c_a = 0` for generic `a`, then `K ≡ 0` at the generic lower point, and by `closure_psi` again `K′ = 0`.

* **`kpZero_of_isTypeL`**: `UpNF → (g′ ≡ 0, case (L), and μ₆ ≢ 0 or a constant exit) → KpZero`.
* **`prop86_5Kp_of`**, **`prop86_8Kp_of`**, **`prop87_2S1_of`**: `UpNF → Prop86_5Kp`, `Prop86_8Kp`, `Prop87_2S1`.

Only open input: `UpNF` (O2F-83e; only its second half, the `X₇`-slope `aForm` of the upper 3-jet, is used beyond
`LowNF`).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower O2Thm5Segre

noncomputable section

variable {K : Type*} [Field K]

/-! ## Small tools -/

/-- `PolarConsAll` sees only the `X₇`-slope of its third argument. -/
theorem polarConsAll_slope {Plo U0 U1 : MvPolynomial (Fin 8) K} (hU : U1.degreeOf 7 ≤ 1)
    (h : PolarConsAll Plo U0 U1) : PolarConsAll Plo U0 (X 7 * pderiv 7 U1) := by
  have h7 : (7 : Fin 8) ∉ (pderiv 7 U1).vars := (aff_of_degreeOf_le hU).eq.2
  have hq : (X 7 * pderiv 7 U1 : MvPolynomial (Fin 8) K).degreeOf 7 ≤ 1 :=
    (aff_X_mul_self h7).degreeOf_le
  have hsl : ∀ S : Finset (Fin 8), 7 ∉ S →
      tab U1 (insert 7 S) - tab U1 S =
        tab (X 7 * pderiv 7 U1) (insert 7 S) - tab (X 7 * pderiv 7 U1) S := by
    intro S hS
    rw [tab_slope hU S hS, tab_slope hq S hS, pderiv_mul, pderiv_X_self,
      pderiv_eq_zero_of_notMem_vars h7]
    ring
  intro i j
  have := h i j
  rwa [upperAV2_congr_slope (tab Plo) hsl j, upperAV2_congr_slope (tab Plo) hsl i] at this

/-- Second derivatives `∂_{4+s}∂_{1+r}` of `bil` at the origin. -/
theorem bil_dd (κ : Fin 2 → Fin 2 → K) (r s : Fin 2) :
    eval (0 : Fin 8 → K) (pderiv (![4, 5] s) (pderiv (![1, 2] r) (bil κ))) = κ r s := by
  fin_cases r <;> fin_cases s <;> simp [bil, linD, pderiv_X]

/-- Second derivatives of `bRule l (0, p, 0) κ` at the origin. -/
theorem bRule_dd (l : Fin 4 → K) (p : K) (κ : Fin 2 → Fin 2 → K) (r s : Fin 2) :
    eval (0 : Fin 8 → K) (pderiv (![4, 5] s) (pderiv (![1, 2] r) (bRule l ![0, p, 0] κ))) =
      κ r s := by
  fin_cases r <;> fin_cases s <;> simp [bRule, pderiv_X]

/-- Second derivatives of a rule of type (L) at the origin. -/
theorem lamF_shape_dd (l : Fin 4 → K) (p : K) (c : Fin 2 → K) (r s : Fin 2) :
    eval (0 : Fin 8 → K) (pderiv (![4, 5] s) (pderiv (![1, 2] r)
      (lamF l * (X 7 - C p * X 3 - linD c)))) = -(c r * l (![2, 3] s)) := by
  fin_cases r <;> fin_cases s <;> simp [lamF, linD, pderiv_X]

/-- The second derivative `F_{rs} = ∂_{4+s}∂_{1+r}R` (the entry `κ_{rs}` of the 2-jet). -/
def fRS (R : MvPolynomial (Fin 8) K) (r s : Fin 2) : MvPolynomial (Fin 8) K :=
  pderiv (![4, 5] s) (pderiv (![1, 2] r) R)

theorem fRS_deg {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (r s : Fin 2) :
    (fRS R r s).degreeOf 7 ≤ 1 :=
  (aff_pderiv _ (aff_pderiv _ (aff_of_degreeOf_le (hR 7)))).degreeOf_le

theorem eval_fRS {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (b : Fin 3 → K) (t : K) (r s : Fin 2) :
    eval (loPt (b 0) (b 1) (b 2) t) (fRS R r s) =
      eval (0 : Fin 8 → K) (pderiv (![4, 5] s) (pderiv (![1, 2] r) (jet R b t 2))) := by
  rw [fRS, eval_dd_eq_jet2 hR]; rfl

/-! ## Closure along `t = ψ(b₁)` -/

private theorem loPt_update (b₀ b₁ b₂ t : K) :
    loPt b₀ b₁ b₂ t = Function.update (loPt b₀ b₁ b₂ 0) 7 t := by
  funext v; fin_cases v <;> simp [loPt]

/-- The cleared value `γ(b₁)·f(b; ψ(b₁))` of a polynomial `f` affine in the top. -/
private def clr (m : Fin 4 → K) (f : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 3) K :=
  (C (m 0) + C (m 1) * X 1) * lyR 0 (f - X 7 * pderiv 7 f) -
    (C (m 2) + C (m 3) * X 1) * lyR 0 (pderiv 7 f)

private theorem eval_clr {m : Fin 4 → K} {f : MvPolynomial (Fin 8) K} (hf : f.degreeOf 7 ≤ 1)
    (b : Fin 3 → K) (hb : m 0 + m 1 * b 1 ≠ 0) :
    eval b (clr m f) = (m 0 + m 1 * b 1) * eval (loPt (b 0) (b 1) (b 2) (psiV m (b 1))) f := by
  rw [loPt_update, eval_update_aff hf, clr]
  simp only [map_sub, map_mul, map_add, eval_C, eval_X, eval_lyR]
  unfold psiV
  field_simp
  ring

/-- **Closure along the exit**: a combination `q₁(b)f₁(b; ψ(b₁)) + q₂(b)f₂(b; ψ(b₁))` with `fᵢ` affine in the
top that vanishes at the generic `b` vanishes at every `b` with `γ(b₁) ≠ 0`. -/
theorem closure_psi [Infinite K] {m : Fin 4 → K} (hm : m 0 ≠ 0 ∨ m 1 ≠ 0)
    (q₁ q₂ : MvPolynomial (Fin 3) K) {f₁ f₂ : MvPolynomial (Fin 8) K} (h₁ : f₁.degreeOf 7 ≤ 1)
    (h₂ : f₂.degreeOf 7 ≤ 1)
    (hg : Generic3 (fun b ↦ eval b q₁ * eval (loPt (b 0) (b 1) (b 2) (psiV m (b 1))) f₁ +
      eval b q₂ * eval (loPt (b 0) (b 1) (b 2) (psiV m (b 1))) f₂ = 0))
    (b : Fin 3 → K) (hb : m 0 + m 1 * b 1 ≠ 0) :
    eval b q₁ * eval (loPt (b 0) (b 1) (b 2) (psiV m (b 1))) f₁ +
      eval b q₂ * eval (loPt (b 0) (b 1) (b 2) (psiV m (b 1))) f₂ = 0 := by
  obtain ⟨g, hg0, hgb⟩ := hg
  set N : MvPolynomial (Fin 3) K := q₁ * clr m f₁ + q₂ * clr m f₂
  have evN : ∀ b : Fin 3 → K, m 0 + m 1 * b 1 ≠ 0 → eval b N = (m 0 + m 1 * b 1) *
      (eval b q₁ * eval (loPt (b 0) (b 1) (b 2) (psiV m (b 1))) f₁ +
        eval b q₂ * eval (loPt (b 0) (b 1) (b 2) (psiV m (b 1))) f₂) := fun b hb ↦ by
    simp only [N, map_add, map_mul, eval_clr h₁ b hb, eval_clr h₂ b hb]; ring
  have hN : N = 0 := by
    refine eq_zero_of_generic3 (mul_ne_zero hg0 (lin_ne_zero_of hm 1)) fun a ha ↦ ?_
    simp only [map_mul, map_add, eval_C, eval_X, ne_eq, mul_eq_zero, not_or] at ha
    rw [evN a ha.2, hgb a ha.1, mul_zero]
  have := evN b hb
  rw [hN, map_zero] at this
  exact ((mul_eq_zero.mp this.symm).resolve_left hb)

/-! ## Polynomials of `a` free of `a₂`, at the upper point -/

private theorem eval_free2 {f : MvPolynomial (Fin 3) K} (hf : (2 : Fin 3) ∉ f.vars)
    (x y : Fin 3 → K) (h0 : x 0 = y 0) (h1 : x 1 = y 1) : eval x f = eval y f := by
  show eval₂ (RingHom.id K) x f = eval₂ (RingHom.id K) y f
  refine eval₂_congr (f := RingHom.id K) (p := f) x y ?_
  intro i c hi hc
  fin_cases i
  · exact h0
  · exact h1
  · exact absurd ((mem_vars_iff_mem_support _).mpr ⟨c, mem_support_iff.mpr hc, hi⟩) hf

private theorem eval_aevalR2 {σ τ : Type*} (x : τ → K) (s : σ → MvPolynomial τ K)
    (p : MvPolynomial σ K) : eval x (aeval s p) = eval (fun i ↦ eval x (s i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n ih => simp only [map_mul, aeval_X, eval_X, ih]

/-- A nonzero polynomial free of `a₂` is generically nonzero at the upper point `(a₁, a₂, ·)`. -/
theorem generic3_up_ne [Infinite K] {f : MvPolynomial (Fin 3) K} (hf : (2 : Fin 3) ∉ f.vars)
    (h0 : f ≠ 0) (m : Fin 4 → K) : Generic3 (fun a ↦ eval (upPt3 m a) f ≠ 0) := by
  set f' : MvPolynomial (Fin 3) K := aeval ![X 1, X 2, (0 : MvPolynomial (Fin 3) K)] f
  have ev : ∀ a : Fin 3 → K, eval a f' = eval ![a 1, a 2, 0] f := fun a ↦ by
    simp only [f', eval_aevalR2]
    congr 2; funext i; fin_cases i <;> simp
  have hf' : f' ≠ 0 := by
    intro h
    apply h0
    refine MvPolynomial.funext fun x ↦ ?_
    have := ev ![0, x 0, x 1]
    rw [h, map_zero] at this
    rw [map_zero, eval_free2 hf x ![x 0, x 1, 0] rfl rfl]
    simpa using this.symm
  refine ⟨f', hf', fun a ha ↦ ?_⟩
  rw [ev] at ha
  rwa [eval_free2 hf (upPt3 m a) ![a 1, a 2, 0] rfl rfl]

/-! ## The rule-level step -/

/-- The first pair at the generic point, for every pair of upper faces (from `UpNF`). -/
theorem firstPairAll_prep {R : MvPolynomial (Fin 8) K} {E : ExitData R} {m : Fin 4 → K}
    (hlow : LowNF (K := K)) (hup : UpNF (K := K)) (hS : S18Setting R E m) (a : Fin 3 → K)
    (h1 : m 0 + m 1 * a 1 ≠ 0) (h2 : m 0 + m 1 * a 2 ≠ 0)
    (hpol : PolarConsAll (jet R a (psiV m (a 1)) 2) (jet R (upPt3 m a) (psiV m (a 2)) 2)
      (jet R (upPt3 m a) (psiV m (a 2)) 3)) :
    ∃ κ κ' J : Fin 2 → Fin 2 → K,
      jet R a (psiV m (a 1)) 2 = bRule (E.lamAt a) ![0, dpsi m (a 1), 0] κ ∧
      jet R (upPt3 m a) (psiV m (a 2)) 2 = bil κ' ∧
      PolarConsAll (bRule (E.lamAt a) ![0, dpsi m (a 1), 0] κ) (bil κ')
        (X 7 * aForm (E.muAt (upPt3 m a)) (dpsi m (a 1)) J) := by
  obtain ⟨κ, hκ⟩ := hlow R E m hS a h1
  obtain ⟨κ', J, hu2, hu3⟩ := hup R E m hS (upPt3 m a) (by simpa [upPt3] using h1)
    (by simpa [upPt3] using h2) (by simp [upPt3])
  have hu2' : jet R (upPt3 m a) (psiV m (a 2)) 2 = bil κ' := by simpa [upPt3] using hu2
  have hu3' : pderiv 7 (jet R (upPt3 m a) (psiV m (a 2)) 3) =
      aForm (E.muAt (upPt3 m a)) (dpsi m (a 1)) J := by simpa [upPt3] using hu3
  have hU : (jet R (upPt3 m a) (psiV m (a 2)) 3).degreeOf 7 ≤ 1 :=
    polyMA_homogeneousComponent_s18 (polyMA_trAt _ R) 3 7
  have := polarConsAll_slope hU hpol
  rw [hκ, hu2', hu3'] at this
  exact ⟨κ, κ', J, hκ, hu2', this⟩

/-- `μ_{a′} = eD(a′)·γ(a₁)·w(a′)` on the level-two slots (Lemma 65.1 (2): `λ_v = N(a₀, a₂)·w_v`, `w_v` free of
`a₂`, and `N` vanishes at `a′`). -/
theorem muAt_up {R : MvPolynomial (Fin 8) K} {E : ExitData R} {m : Fin 4 → K} {v : Fin 8} {i : Fin 4}
    (hi : (![1, 2, 4, 5] : Fin 4 → Fin 8) i = v) {w : MvPolynomial (Fin 3) K}
    (hw : E.lam v = nPoly m * w) (hw2 : (2 : Fin 3) ∉ w.vars) (a : Fin 3 → K) :
    E.muAt (upPt3 m a) i = eval (upPt3 m a) E.eD * ((m 0 + m 1 * a 1) * eval (upPt3 m a) w) := by
  simp only [ExitData.muAt, hi, hw, Derivation.leibniz, pderiv_eq_zero_of_notMem_vars hw2,
    smul_zero, smul_eq_mul]
  have hd : eval (upPt3 m a) (pderiv 2 (nPoly m)) = m 0 + m 1 * a 1 := by
    simp [nPoly, upPt3, pderiv_X]
  rw [mul_zero, zero_add, map_mul, hd]
  ring

/-- `eD(a′) ≠ 0` when `γ(a₂) ≠ 0`. -/
theorem eD_up_ne {R : MvPolynomial (Fin 8) K} {E : ExitData R} {m : Fin 4 → K} (hψ : E.IsPsi m)
    (a : Fin 3 → K) (h2 : m 0 + m 1 * a 2 ≠ 0) : eval (upPt3 m a) E.eD ≠ 0 := by
  obtain ⟨-, c, hc, hD, -⟩ := hψ
  rw [hD]
  simpa [upPt3] using mul_ne_zero hc h2

/-- The level-two part of `lamAt a` is generically nonzero (`¬ SubC`). -/
theorem generic_lamAt_two {R : MvPolynomial (Fin 8) K} {E : ExitData R} {m : Fin 4 → K}
    (S : S18Setting R E m) : Generic3 (fun a ↦ E.lamAt a 2 ≠ 0 ∨ E.lamAt a 3 ≠ 0) := by
  classical
  have hH : E.lam 4 ≠ 0 ∨ E.lam 5 ≠ 0 := lam45_ne_of_notSubC S.notC
  by_cases h4 : E.lam 4 ≠ 0
  · refine ⟨E.eD * E.lam 4, mul_ne_zero S.eD h4, fun a ha ↦ Or.inl ?_⟩
    simpa [ExitData.lamAt] using ha
  · refine ⟨E.eD * E.lam 5, mul_ne_zero S.eD (hH.resolve_left h4), fun a ha ↦ Or.inr ?_⟩
    simpa [ExitData.lamAt] using ha

/-- **Case (L) gives `K′ = 0`** (Propositions 86.5, 86.8 and 87.2 Step 1, the first pair). From `UpNF`:
if the lower rule is of type (L) at the generic point and `λ₄ + λ₅ ≢ 0` or the exit is constant, then the
upper 2-jet vanishes at the generic upper point. (`g′ ≡ 0` is not needed.) -/
theorem kpZero_of_isTypeL [CharZero K] (hup : UpNF (K := K)) (R : MvPolynomial (Fin 8) K)
    (E : ExitData R) (m : Fin 4 → K) (S : S18Setting R E m) (hL : IsTypeL R E m)
    (h6 : mobDet m = 0 ∨ E.lam 4 + E.lam 5 ≠ 0) : KpZero R m := by
  have : Infinite K := infinite_of_charZero'
  have hm := S.psi.1
  obtain ⟨w, hw, hwM, hwC⟩ := lemma65_1b R E m S
  have hw4 : E.lam 4 = nPoly m * w 4 := hw 4 (by decide)
  have hw5 : E.lam 5 = nPoly m * w 5 := hw 5 (by decide)
  have hv : ∀ v ∈ ({4, 5} : Finset (Fin 8)), (2 : Fin 3) ∉ (w v).vars := by
    intro v hv h
    by_cases hd : mobDet m = 0
    · have := hwC hd v (by simp at hv ⊢; omega) h
      simp at this
    · have := (hwM hd).2 v (by simp at hv ⊢; omega) |>.1 h
      simp at this
  have hv4 := hv 4 (by decide)
  have hv5 := hv 5 (by decide)
  have hN : nPoly m ≠ 0 := fun h ↦ by
    rcases lam45_ne_of_notSubC (E := E) S.notC with h' | h'
    · exact h' (by rw [hw4, h, zero_mul])
    · exact h' (by rw [hw5, h, zero_mul])
  -- the rows of `K` are proportional to `w` at the generic lower point
  have hshapeG := typeL_shape_generic lowNF S hL
  have rankLo : ∀ r : Fin 2, Generic3 (fun b : Fin 3 → K ↦
      eval b (w 5) * eval (loPt (b 0) (b 1) (b 2) (psiV m (b 1))) (fRS R r 0) +
        eval b (-w 4) * eval (loPt (b 0) (b 1) (b 2) (psiV m (b 1))) (fRS R r 1) = 0) := by
    intro r
    refine generic3_imp (fun b hb ↦ ?_) hshapeG
    obtain ⟨c, hc⟩ := hb
    rw [eval_fRS S.ma, eval_fRS S.ma, hc, lamF_shape_dd, lamF_shape_dd]
    simp only [ExitData.lamAt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, hw4, hw5, map_mul, map_neg]
    ring
  -- hence at the upper point
  have rankUp : ∀ (r : Fin 2) (a : Fin 3 → K), m 0 + m 1 * a 2 ≠ 0 →
      eval (upPt3 m a) (w 5) * eval (loPt (upPt3 m a 0) (upPt3 m a 1) (upPt3 m a 2)
          (psiV m (a 2))) (fRS R r 0) -
        eval (upPt3 m a) (w 4) * eval (loPt (upPt3 m a 0) (upPt3 m a 1) (upPt3 m a 2)
          (psiV m (a 2))) (fRS R r 1) = 0 := by
    intro r a ha
    have := closure_psi hm (w 5) (-w 4) (fRS_deg S.ma r 0) (fRS_deg S.ma r 1) (rankLo r)
      (upPt3 m a) (by simpa [upPt3] using ha)
    have e : psiV m (upPt3 m a 1) = psiV m (a 2) := by simp [upPt3]
    rw [e, map_neg] at this
    linear_combination this
  -- the generic set
  have gw : Generic3 (fun a ↦ eval (upPt3 m a) (w 4) ≠ 0 ∨ eval (upPt3 m a) (w 5) ≠ 0) := by
    rcases lam45_ne_of_notSubC (E := E) S.notC with h' | h'
    · have hw0 : w 4 ≠ 0 := fun h ↦ h' (by rw [hw4, h, mul_zero])
      exact generic3_imp (fun a h ↦ Or.inl h) (generic3_up_ne hv4 hw0 m)
    · have hw0 : w 5 ≠ 0 := fun h ↦ h' (by rw [hw5, h, mul_zero])
      exact generic3_imp (fun a h ↦ Or.inr h) (generic3_up_ne hv5 hw0 m)
  have g6 : Generic3 (fun a ↦ mobDet m = 0 ∨ eval (upPt3 m a) (w 4 + w 5) ≠ 0) := by
    rcases h6 with hd | h45
    · exact ⟨1, one_ne_zero, fun _ _ ↦ Or.inl hd⟩
    · have hw0 : w 4 + w 5 ≠ 0 := fun h ↦ h45 (by rw [hw4, hw5, ← mul_add, h, mul_zero])
      have hv45 : (2 : Fin 3) ∉ (w 4 + w 5).vars := fun h ↦ by
        rcases Finset.mem_union.mp (vars_add_subset _ _ h) with h' | h'
        · exact hv4 h'
        · exact hv5 h'
      exact generic3_imp (fun a h ↦ Or.inr h) (generic3_up_ne hv45 hw0 m)
  have hG := generic3_and (generic3_and (generic3_lin_ne m hm 1) (generic3_lin_ne m hm 2))
    (generic3_and (generic3_and (firstPairBridgeAll R E m S) hshapeG)
      (generic3_and (generic_lamAt_two S) (generic3_and gw g6)))
  have hAB : Generic3 (fun a : Fin 3 → K ↦ jet R (upPt3 m a) (psiV m (a 2)) 2 = 0 ∨
      ∀ r s, eval (loPt (a 0) (a 1) (a 2) (psiV m (a 1))) (fRS R r s) = 0) := by
    refine generic3_imp (fun a ⟨⟨h1, h2⟩, ⟨hbr, hsh⟩, hl2, hw', h6'⟩ ↦ ?_) hG
    obtain ⟨κ, κ', J, hκ, hu2, hpol⟩ := firstPairAll_prep lowNF hup S a h1 h2 hbr
    obtain ⟨c, hc⟩ := hsh
    have hshape := hκ.symm.trans hc
    have hrel := relE_eq_zero hl2 hshape hpol
    set μ := E.muAt (upPt3 m a)
    have hED := eD_up_ne S.psi a h2
    have mu2 : μ 2 = eval (upPt3 m a) E.eD * ((m 0 + m 1 * a 1) * eval (upPt3 m a) (w 4)) :=
      muAt_up (i := 2) rfl hw4 hv4 a
    have mu3 : μ 3 = eval (upPt3 m a) E.eD * ((m 0 + m 1 * a 1) * eval (upPt3 m a) (w 5)) :=
      muAt_up (i := 3) rfl hw5 hv5 a
    have kap : ∀ r s, eval (loPt (upPt3 m a 0) (upPt3 m a 1) (upPt3 m a 2) (psiV m (a 2)))
        (fRS R r s) = κ' r s := fun r s ↦ by
      rw [eval_fRS S.ma, hu2, bil_dd]
    have hrank : ∀ r, κ' r 0 * μ 3 = κ' r 1 * μ 2 := fun r ↦ by
      have := rankUp r a h2
      rw [kap, kap] at this
      rw [mu2, mu3]
      linear_combination (eval (upPt3 m a) E.eD * (m 0 + m 1 * a 1)) * this
    have hμ : μ 2 ≠ 0 ∨ μ 3 ≠ 0 := by
      rw [mu2, mu3]
      rcases hw' with h | h
      · exact Or.inl (mul_ne_zero hED (mul_ne_zero h1 h))
      · exact Or.inr (mul_ne_zero hED (mul_ne_zero h1 h))
    have hμp : μ 2 + μ 3 ≠ 0 ∨ dpsi m (a 1) = 0 := by
      rcases h6' with hd | h
      · exact Or.inr (dpsi_eq_zero_of_mobDet hd _)
      · left
        rw [mu2, mu3, show ∀ x y z u : K, x * (y * z) + x * (y * u) = x * (y * (z + u)) by
          intros; ring, ← map_add]
        exact mul_ne_zero hED (mul_ne_zero h1 h)
    rcases kp_or_c_zero hrel hrank hμ hμp with hk | hc0
    · left; rw [hu2, hk, bil_zero]
    · right
      intro r s
      rw [eval_fRS S.ma, hc, lamF_shape_dd, hc0]
      simp
  rcases generic3_or_left (closedGen_kpZero R m hm) hAB with h | hB
  · exact h
  · have hz : ∀ (r s : Fin 2) (a : Fin 3 → K), m 0 + m 1 * a 2 ≠ 0 →
        eval (loPt (upPt3 m a 0) (upPt3 m a 1) (upPt3 m a 2) (psiV m (a 2))) (fRS R r s) = 0 := by
      intro r s a ha
      have := closure_psi hm 1 0 (fRS_deg S.ma r s) (fRS_deg S.ma r s)
        (generic3_imp (fun b hb ↦ by rw [hb r s]; simp) hB) (upPt3 m a) (by simpa [upPt3] using ha)
      have e : psiV m (upPt3 m a 1) = psiV m (a 2) := by simp [upPt3]
      rw [e] at this
      simpa using this
    refine generic3_imp (fun a ⟨h1, h2⟩ ↦ ?_)
      (generic3_and (generic3_lin_ne m hm 1) (generic3_lin_ne m hm 2))
    obtain ⟨κ', J, hu2, -⟩ := hup R E m S (upPt3 m a) (by simpa [upPt3] using h1)
      (by simpa [upPt3] using h2) (by simp [upPt3])
    have hu2' : jet R (upPt3 m a) (psiV m (a 2)) 2 = bil κ' := by simpa [upPt3] using hu2
    have hk : κ' = 0 := by
      ext r s
      have := hz r s a h2
      rw [eval_fRS S.ma, hu2', bil_dd] at this
      simpa using this
    rw [hu2', hk, bil_zero]

/-! ## The three named steps -/

/-- **Proposition 86.5, first pair** (constant exit, case (L)): `K′ = 0`, from `UpNF`. -/
theorem prop86_5Kp_of [CharZero K] (hup : UpNF (K := K)) : Prop86_5Kp (K := K) :=
  fun R E m S hd _ hL ↦ kpZero_of_isTypeL hup R E m S hL (Or.inl hd)

/-- **Proposition 86.8, `K′ = 0`** (Möbius exit, `∅`/`{5}`, case (L)), from `UpNF`. -/
theorem prop86_8Kp_of [CharZero K] (hup : UpNF (K := K)) : Prop86_8Kp (K := K) := by
  intro R E m S _ _ _ h6 hL
  refine kpZero_of_isTypeL hup R E m S hL (Or.inr fun h ↦ h6 ?_)
  have := E.lam_sum_two S.eD S.ord.1
  linear_combination this - h

/-- **Proposition 87.2, Step 1** (Möbius exit, `{1,2,3,4}`, case (L)): `K′ = 0`, from `UpNF`. -/
theorem prop87_2S1_of [CharZero K] (hup : UpNF (K := K)) : Prop87_2S1 (K := K) := by
  intro R E m S _ _ h4 hL
  refine kpZero_of_isTypeL hup R E m S hL (Or.inr fun h ↦ ?_)
  rw [h4, zero_add] at h
  exact lam45_ne_of_notSubC (E := E) S.notC |>.elim (fun h' ↦ h' h4) (fun h' ↦ h' h)

end

end IntegrableSystems.CubeType.O2ConjS1
