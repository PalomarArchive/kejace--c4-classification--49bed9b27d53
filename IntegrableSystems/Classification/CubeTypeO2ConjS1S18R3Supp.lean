module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18R2Mob
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18R3Pair

/-!
# S1.8, Möbius exit, `Z_lo = {1,2,3,4}`, case (L): the supports `{2}`, `{3}` (lane L49; Proposition 87.2 Step 2)

`docs/conjectures/o2-jet-tower.md` Lemma 87.1, Proposition 87.2; tickets `docs/formalization/o2-conjS-S18-tickets.md`
§4 (86o, 86p′).

**Lemma 87.1 in the form used here (`d0_lo_eq_zero`, `kd_eq_d0`).** The lower and the upper point of a pair are both
level points `(x₀; x₁³; x₂³; ψ(x₁))`: the lower one is `(a₀, a₁, a₂)`, the upper one `a′ = (a₁, a₂, ψ(a₁))`. The entry
`κ_{rs}` of the lower 2-jet is `F_{rs} = ∂_{4+s}∂_{1+r}R` at the level point; the entry `K̇_{rs}` of the upper 3-jet
(`u3Form`) is `−ψ′(a₁)⁻¹·∂₀F_{rs}` at `a′`. `F_{rs}` is affine in `X₀`, so if `F_{rs}` vanishes at the generic level
point, then (closure along `t = ψ(x₁)`, `closure_psi`) it vanishes at every level point with `γ(x₁) ≠ 0` and every
`x₀`, hence so does `∂₀F_{rs}`, in particular at `a′`. This is the part of Lemma 87.1 (3) that the proof of
Proposition 87.2 needs: `c₁ ≡ 0` (Lean `c 0`) at the lower point gives `K̇_{01} = 0` (Lean `Kd 0 1`) at the upper one.

**Proposition 87.2 Step 2 (`prop87_2S2`).** At the generic point, the second pair holds at every point
(`relM_eq_zero`, lane L32). With `μ = (0, 0, 0, μ₅)` it forces `c 0 = 0` (`c0_eq_zero_of_relM`, pair level), so
`F₀₁ ≡ 0` and `Kd 0 1 = 0`; then the second pair forces `c 1 ∈ {0, p₁}` (`c1_of_relM`, pair level). Both
alternatives are closed conditions, so one of them holds at the generic point (`generic3_or_left`):
`SingleSupp 3` or `SingleSupp 2`.

* **`prop87_2S2`**, **`prop87_2`** (Proposition 87.2, characteristic zero).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower O2Thm5Segre

noncomputable section

variable {K : Type*} [Field K]

/-! ## Lemma 87.1: the upper entry `K̇` is the `X₀`-derivative of the lower entry `κ` -/

omit [Field K] in
private theorem loPt_update0 (b₀ b₁ b₂ t s : K) :
    Function.update (loPt b₀ b₁ b₂ t) 0 s = loPt s b₁ b₂ t := by
  funext v; fin_cases v <;> simp [loPt]

/-- **Lemma 87.1, closure in `x₀`**: if `f` (affine in `X₀` and in `X₇`) vanishes at the generic level point
`(x₀; x₁³; x₂³; ψ(x₁))`, then so does `∂₀f` at every level point with `γ(x₁) ≠ 0`. -/
theorem d0_lo_eq_zero [Infinite K] {m : Fin 4 → K} (hm : m 0 ≠ 0 ∨ m 1 ≠ 0)
    {f : MvPolynomial (Fin 8) K} (h7 : f.degreeOf 7 ≤ 1) (h0 : f.degreeOf 0 ≤ 1)
    (hg : Generic3 (fun b ↦ eval (loPt (b 0) (b 1) (b 2) (psiV m (b 1))) f = 0))
    (b : Fin 3 → K) (hb : m 0 + m 1 * b 1 ≠ 0) :
    eval (loPt (b 0) (b 1) (b 2) (psiV m (b 1))) (pderiv 0 f) = 0 := by
  have hall : ∀ s : K, eval (loPt s (b 1) (b 2) (psiV m (b 1))) f = 0 := fun s ↦ by
    have := closure_psi hm 1 0 h7 h7 (generic3_imp (fun x hx ↦ by rw [hx]; simp) hg) ![s, b 1, b 2]
      (by simpa using hb)
    simpa using this
  set x := loPt (b 0) (b 1) (b 2) (psiV m (b 1))
  have e : ∀ s : K, eval (loPt s (b 1) (b 2) (psiV m (b 1))) f =
      s * eval x (pderiv 0 f) + eval x (f - X 0 * pderiv 0 f) := fun s ↦ by
    rw [← loPt_update0 (b 0) (b 1) (b 2) (psiV m (b 1)) s, eval_update_aff h0]
  have e1 := e 1
  have e0 := e 0
  rw [hall] at e1 e0
  linear_combination e0 - e1

/-- `F_{rs}` is affine in `X₀`. -/
theorem fRS_deg0 {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (r s : Fin 2) :
    (fRS R r s).degreeOf 0 ≤ 1 :=
  (aff_pderiv _ (aff_pderiv _ (aff_of_degreeOf_le (hR 0)))).degreeOf_le

/-- `∂₀F_{rs}` at a level point is read off the 3-jet there. -/
theorem eval_d0fRS {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (b : Fin 3 → K) (t : K) (r s : Fin 2) :
    eval (loPt (b 0) (b 1) (b 2) t) (pderiv 0 (fRS R r s)) =
      eval (0 : Fin 8 → K) (pderiv 0 (pderiv (![4, 5] s) (pderiv (![1, 2] r) (jet R b t 3)))) := by
  rw [fRS, eval_ddd_eq_jet3 hR]; rfl

/-- The third derivative `∂₀∂_{4+s}∂_{1+r}` of the Möbius upper 3-jet (`UpNF2m`) is `−p₁·K̇_{rs}`. -/
theorem u3_ddd (μ : Fin 4 → K) (p₁ p₂ : K) (J Kd : Fin 2 → Fin 2 → K) (r s : Fin 2) :
    eval (0 : Fin 8 → K) (pderiv 0 (pderiv (![4, 5] s) (pderiv (![1, 2] r)
      ((X 7 - C p₂ * X 3) * aForm μ p₁ J + u3Form p₁ p₂ μ J Kd)))) = -(p₁ * Kd r s) := by
  fin_cases r <;> fin_cases s <;> simp [aForm, u3Form, lamF, bil, linD, pderiv_X] <;> ring

/-- **Lemma 87.1 (3), the entry used in Proposition 87.2**: if `κ_{rs}` vanishes at the generic lower point, then
`K̇_{rs} = 0` at every upper point (Möbius exit, `K′ = 0`). -/
theorem kd_eq_zero_of_lo [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) {m : Fin 4 → K}
    (hm : m 0 ≠ 0 ∨ m 1 ≠ 0) {r s : Fin 2}
    (hg : Generic3 (fun b ↦ eval (loPt (b 0) (b 1) (b 2) (psiV m (b 1))) (fRS R r s) = 0))
    {a : Fin 3 → K} (h1 : m 0 + m 1 * a 1 ≠ 0) (h2 : m 0 + m 1 * a 2 ≠ 0) {μ : Fin 4 → K}
    {J Kd : Fin 2 → Fin 2 → K}
    (h3 : jet R (upPt3 m a) (psiV m (a 2)) 3 =
      (X 7 - C (dpsi m (a 2)) * X 3) * aForm μ (dpsi m (a 1)) J +
        u3Form (dpsi m (a 1)) (dpsi m (a 2)) μ J Kd) (hmob : mobDet m ≠ 0) : Kd r s = 0 := by
  have h := d0_lo_eq_zero hm (fRS_deg hR r s) (fRS_deg0 hR r s) hg (upPt3 m a)
    (by simpa [upPt3] using h2)
  have e : psiV m (upPt3 m a 1) = psiV m (a 2) := by simp [upPt3]
  rw [e, eval_d0fRS hR, h3, u3_ddd] at h
  have hp := dpsi_ne_zero_of_mobDet hmob h1
  exact (mul_eq_zero.mp (neg_eq_zero.mp h)).resolve_left hp

/-! ## Closed conditions at the lower point -/

/-- The cleared value `γ(b₁)·f(b; ψ(b₁))` of a polynomial `f` affine in the top. -/
private def clrL (m : Fin 4 → K) (f : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 3) K :=
  (C (m 0) + C (m 1) * X 1) * lyR 0 (f - X 7 * pderiv 7 f) -
    (C (m 2) + C (m 3) * X 1) * lyR 0 (pderiv 7 f)

private theorem eval_clrL {m : Fin 4 → K} {f : MvPolynomial (Fin 8) K} (hf : f.degreeOf 7 ≤ 1)
    (b : Fin 3 → K) (hb : m 0 + m 1 * b 1 ≠ 0) :
    eval b (clrL m f) = (m 0 + m 1 * b 1) * eval (loPt (b 0) (b 1) (b 2) (psiV m (b 1))) f := by
  have hu : loPt (b 0) (b 1) (b 2) (psiV m (b 1)) =
      Function.update (loPt (b 0) (b 1) (b 2) 0) 7 (psiV m (b 1)) := by
    funext v; fin_cases v <;> simp [loPt]
  rw [hu, eval_update_aff hf, clrL]
  simp only [map_sub, map_mul, map_add, eval_C, eval_X, eval_lyR]
  unfold psiV
  field_simp
  ring

/-- "`f` vanishes at the lower point" is a closed condition. -/
theorem closedGen_lo (m : Fin 4 → K) (hm : m 0 ≠ 0 ∨ m 1 ≠ 0) {f : MvPolynomial (Fin 8) K}
    (hf : f.degreeOf 7 ≤ 1) :
    ClosedGen (fun a : Fin 3 → K ↦ eval (loPt (a 0) (a 1) (a 2) (psiV m (a 1))) f = 0) := by
  refine ⟨C (m 0) + C (m 1) * X 1, lin_ne_zero_of hm 1, {clrL m f}, fun a ha ↦ ?_⟩
  have ha' : m 0 + m 1 * a 1 ≠ 0 := by simpa using ha
  simp only [Set.mem_singleton_iff, forall_eq, eval_clrL hf a ha']
  exact ⟨fun h ↦ by rw [h, mul_zero], fun h ↦ (mul_eq_zero.mp h).resolve_left ha'⟩

/-! ## Proposition 87.2, Step 2 -/

/-- The data of the second pair at a generic point (`Z_lo = {1,2,3,4}`, case (L), `K′ = 0`). -/
private theorem step87 [CharZero K] {R : MvPolynomial (Fin 8) K} {E : ExitData R} {m : Fin 4 → K}
    (S : S18Setting R E m) (hmob : mobDet m ≠ 0) (hG : E.GZero) (h4 : E.lam 4 = 0)
    (hL : IsTypeL R E m) (hKp : KpZero R m) :
    Generic3 (fun a ↦ m 0 + m 1 * a 1 ≠ 0 ∧ m 0 + m 1 * a 2 ≠ 0 ∧ E.lamAt a 3 ≠ 0 ∧
      ∃ (c : Fin 2 → K) (J Kd : Fin 2 → Fin 2 → K),
        jet R a (psiV m (a 1)) 2 = lamF (E.lamAt a) * (X 7 - C (dpsi m (a 1)) * X 3 - linD c) ∧
        jet R (upPt3 m a) (psiV m (a 2)) 3 =
          (X 7 - C (dpsi m (a 2)) * X 3) * aForm (E.muAt (upPt3 m a)) (dpsi m (a 1)) J +
            u3Form (dpsi m (a 1)) (dpsi m (a 2)) (E.muAt (upPt3 m a)) J Kd ∧
        (∀ z i j, relM (E.muAt (upPt3 m a)) (dpsi m (a 1)) (dpsi m (a 2)) J Kd c z i j = 0) ∧
        E.muAt (upPt3 m a) 0 = 0 ∧ E.muAt (upPt3 m a) 1 = 0 ∧ E.muAt (upPt3 m a) 2 = 0 ∧
        E.muAt (upPt3 m a) 3 ≠ 0) := by
  have : Infinite K := infinite_of_charZero'
  have hm := S.psi.1
  obtain ⟨w, hw, hwM, -⟩ := lemma65_1b R E m S
  have hw5 : E.lam 5 = nPoly m * w 5 := hw 5 (by decide)
  have hv5 : (2 : Fin 3) ∉ (w 5).vars := fun h ↦ by
    have := ((hwM hmob).2 5 (by decide)).1 h; simp at this
  have hl5 : E.lam 5 ≠ 0 := (lam45_ne_of_notSubC (E := E) S.notC).resolve_left (not_not.mpr h4)
  have hw50 : w 5 ≠ 0 := fun h ↦ hl5 (by rw [hw5, h, mul_zero])
  have hshapeG := typeL_shape_generic lowNF S hL
  obtain ⟨gK, hgK, hgKa⟩ := hKp
  have hl3 : Generic3 (fun a ↦ E.lamAt a 3 ≠ 0) :=
    ⟨E.eD * E.lam 5, mul_ne_zero S.eD hl5, fun a ha ↦ by simpa [ExitData.lamAt] using ha⟩
  have hG' := generic3_and (generic3_and (generic3_lin_ne m hm 1) (generic3_lin_ne m hm 2))
    (generic3_and (generic3_and (secondPairBridgeAll R E m S ⟨gK, hgK, hgKa⟩) hshapeG)
      (generic3_and hl3 (generic3_and (generic3_up_ne hv5 hw50 m) ⟨gK, hgK, hgKa⟩)))
  refine generic3_imp (fun a ⟨⟨h1, h2⟩, ⟨hbr, hsh⟩, hl3a, hw5a, hk0⟩ ↦ ?_) hG'
  obtain ⟨J, Kd, h3⟩ := upNF2m R E m S hmob ⟨gK, hgK, hgKa⟩ (upPt3 m a)
    (by simpa [upPt3] using h1) (by simpa [upPt3] using h2) (by simp [upPt3])
    (by simpa [upPt3] using hk0)
  have h3' : jet R (upPt3 m a) (psiV m (a 2)) 3 =
      (X 7 - C (dpsi m (a 2)) * X 3) * aForm (E.muAt (upPt3 m a)) (dpsi m (a 1)) J +
        u3Form (dpsi m (a 1)) (dpsi m (a 2)) (E.muAt (upPt3 m a)) J Kd := by
    simpa [upPt3] using h3
  obtain ⟨κ, hκ⟩ := lowNF R E m S a h1
  obtain ⟨c, hc⟩ := hsh
  have hshape := hκ.symm.trans hc
  have hpc : PairConsAll (bRule (E.lamAt a) ![0, dpsi m (a 1), 0] κ)
      ((X 7 - C (dpsi m (a 2)) * X 3) * aForm (E.muAt (upPt3 m a)) (dpsi m (a 1)) J +
        u3Form (dpsi m (a 1)) (dpsi m (a 2)) (E.muAt (upPt3 m a)) J Kd) := by
    rw [← hκ, ← h3']; exact hbr
  have hrel := relM_eq_zero (Or.inr hl3a) hshape hpc
  have hED := eD_up_ne S.psi a h2
  have mu3 : E.muAt (upPt3 m a) 3 =
      eval (upPt3 m a) E.eD * ((m 0 + m 1 * a 1) * eval (upPt3 m a) (w 5)) :=
    muAt_up (i := 3) rfl hw5 hv5 a
  refine ⟨h1, h2, hl3a, c, J, Kd, hc, h3', hrel, ?_, ?_, ?_, ?_⟩
  · simp [ExitData.muAt, hG.1]
  · simp [ExitData.muAt, hG.2]
  · simp [ExitData.muAt, h4]
  · rw [mu3]; exact mul_ne_zero hED (mul_ne_zero h1 hw5a)

/-- **Proposition 87.2, Step 2** (characteristic zero): on `Z_lo = {1,2,3,4}` with a Möbius exit, `g′ ≡ 0`,
case (L) and `K′ = 0`, the lower rule is `X₇ − ψ′(a₁)X_v` with `v ∈ {2, 3}`. -/
theorem prop87_2S2 [CharZero K] : Prop87_2S2 (K := K) := by
  intro R E m S hmob hG h4 hL hKp
  have : Infinite K := infinite_of_charZero'
  have hm := S.psi.1
  have hst := step87 S hmob hG h4 hL hKp
  -- pass 1: `c 0 = 0` at the generic point, so `κ₀₁ ≡ 0`
  have hc0 : Generic3 (fun a ↦ eval (loPt (a 0) (a 1) (a 2) (psiV m (a 1))) (fRS R 0 1) = 0) := by
    refine generic3_imp (fun a ⟨h1, h2, hl3, c, J, Kd, hc, _, hrel, m0, m1, m2, m3⟩ ↦ ?_) hst
    have := c0_eq_zero_of_relM hrel m0 m1 m2 m3 (dpsi_ne_zero_of_mobDet hmob h1)
      (dpsi_ne_zero_of_mobDet hmob h2)
    rw [eval_fRS S.ma, hc, lamF_shape_dd, this]
    simp
  -- pass 2: `c 1 ∈ {0, p₁}` at the generic point
  have hAB : Generic3 (fun a ↦ eval (loPt (a 0) (a 1) (a 2) (psiV m (a 1))) (fRS R 1 1) = 0 ∨
      jet R a (psiV m (a 1)) 2 = lamF (E.lamAt a) * (X 7 - C (dpsi m (a 1)) * X 2)) := by
    refine generic3_imp (fun a ⟨h1, h2, hl3, c, J, Kd, hc, h3, hrel, m0, m1, m2, m3⟩ ↦ ?_) hst
    have hp1 := dpsi_ne_zero_of_mobDet hmob h1
    have hp2 := dpsi_ne_zero_of_mobDet hmob h2
    have e0 := c0_eq_zero_of_relM hrel m0 m1 m2 m3 hp1 hp2
    have hK := kd_eq_zero_of_lo S.ma hm hc0 h1 h2 h3 hmob
    rcases c1_of_relM hrel m0 m1 m2 m3 hp1 hp2 e0 hK with e1 | e1
    · left
      rw [eval_fRS S.ma, hc, lamF_shape_dd, e1]
      simp
    · right
      rw [hc, (singleSupp_shape (dpsi m (a 1)) (E.lamAt a)).2.1]
      congr 2
      simp only [linD, e0, e1]
      simp
  rcases generic3_or_left (closedGen_lo m hm (fRS_deg S.ma 1 1)) hAB with hA | hB
  · right
    refine generic3_imp (fun a ⟨⟨h1, h2, hl3, c, J, Kd, hc, _, hrel, m0, m1, m2, m3⟩, hz⟩ ↦ ?_)
      (generic3_and hst hA)
    have e0 := c0_eq_zero_of_relM hrel m0 m1 m2 m3 (dpsi_ne_zero_of_mobDet hmob h1)
      (dpsi_ne_zero_of_mobDet hmob h2)
    rw [eval_fRS S.ma, hc, lamF_shape_dd] at hz
    have e1 : c 1 = 0 := by
      simp only [Matrix.cons_val_one, neg_eq_zero, mul_eq_zero] at hz
      exact hz.resolve_right hl3
    rw [hc, (singleSupp_shape (dpsi m (a 1)) (E.lamAt a)).2.2]
    congr 2
    simp only [linD, e0, e1]
    simp
  · exact Or.inl hB

/-- **O2F-86o. Proposition 87.2** (characteristic zero). -/
theorem prop87_2 [CharZero K] : Prop87_2 (K := K) := prop87_2_of prop87_2S1 prop87_2S2

end

end IntegrableSystems.CubeType.O2ConjS1
