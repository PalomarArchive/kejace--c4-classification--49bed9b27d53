module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1TopsProps

/-!
# S1.8: configuration N2 of the cross-ratio family (`v = 2`, `ρ∂₇Q⁴ ≠ 0`; lane L25, O2F-86n)

Configuration (script `scripts/cas/o2-conjS1/s18/tops_config.py 2 Q4,Q4+Q5`): `x₃ = x₁`, `x₄ = x₂`,
`x₁₃ = x₁₂`, `x₂₄ = x₁₄`; upper cubes 1 and 4 (faces `0`, `3`) have exact tops `ψ(x₁₃)`, `ψ(x₂₄)`.
Their slopes are `ρ∂₇(Q⁴ + Q⁵)·γ(x₁)·(y₁₂₃ − ψ(x₁))(ψ(x₂) − ψ(x₁))` and
`ρ∂₇Q⁴·γ(x₂)·(ψ(x₂) − y₂₃₄)(ψ(x₁) − ψ(x₂))`.

* **`famCfgV2N`**: `FamCfgV2N`.
* **`prop86_9_of'`**: `Prop86_9` modulo `FamCfgV1`, `FamCfgV3` (characteristic zero).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower
open Function (update update_self update_of_ne)

noncomputable section

variable {K : Type*} [Field K]

/-- `x = y₀, x₁ = x₃ = y₁, x₂ = x₄ = y₂, x₁₂ = x₁₃ = y₅, x₁₄ = x₂₄ = y₉, x₂₃ = y₈, x₃₄ = y₁₀`. -/
def n2κ : Fin 11 → Fin 11 := ![0, 1, 2, 1, 2, 5, 5, 9, 8, 9, 10]

/-- The four lower faces of N2. -/
def n2F : Fin 4 → Fin 8 → MvPolynomial (Fin 11) K :=
  ![![X 0, X 1, X 2, X 1, X 5, X 5, X 8, X 7],
    ![X 0, X 1, X 2, X 2, X 5, X 9, X 9, X 7],
    ![X 0, X 1, X 1, X 2, X 5, X 9, X 10, X 7],
    ![X 0, X 2, X 1, X 2, X 8, X 9, X 10, X 7]]

theorem n2_lowerFace (y : Fin 11 → K) (ℓ : Fin 4) :
    update ((initialOfCoords (fun k ↦ y (n2κ k))).lowerFace ℓ) 7 (y 7) =
      fun i ↦ eval y (n2F ℓ i) := by
  funext i
  fin_cases ℓ <;> fin_cases i <;>
    simp [Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, face, initialOfCoords, n2κ, n2F, update]

theorem n2_point [Infinite K] {R Q4 Q5 w : MvPolynomial (Fin 8) K} {m : Fin 4 → K}
    (hF : CrossFam R m Q4 Q5) (hmd : mobDet m ≠ 0) (hm : m 0 ≠ 0 ∨ m 1 ≠ 0)
    (d4 : col1 (pderiv 7 Q4) ≠ 0) (d45 : col1 (pderiv 7 Q4 + pderiv 7 Q5) ≠ 0) :
    ∃ y : Fin 11 → K, (∀ ℓ, eval y (aeval (n2F ℓ) (pderiv 7 R)) ≠ 0) ∧
      eval y (C (mobDet m) * aeval (n2F 0) (pderiv 7 R) -
        g11 m 1 * (X 1 - X 2) * aeval (n2F 0) w) ≠ 0 ∧
      eval y (C (mobDet m) * aeval (n2F 3) (pderiv 7 R) -
        g11 m 2 * (X 2 - X 1) * aeval (n2F 3) w) ≠ 0 ∧
      eval y (aeval ![X 0, X 5, X 5, X 9, X 0, X 0, X 0, X 7] (pderiv 7 Q4 + pderiv 7 Q5)) ≠ 0 ∧
      eval y (aeval ![X 0, X 9, X 9, X 10, X 0, X 0, X 0, X 7] (pderiv 7 Q4)) ≠ 0 ∧
      m 0 + m 1 * y 1 ≠ 0 ∧ m 0 + m 1 * y 2 ≠ 0 ∧ m 0 + m 1 * y 5 ≠ 0 ∧ m 0 + m 1 * y 9 ≠ 0 ∧
      y 5 ≠ y 9 ∧ y 1 ≠ y 2 := by
  have h4 := V1237.of_subset hF.v4
  have h5 := V1237.of_subset hF.v5
  set φA : MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 11) K :=
    aeval ![X 0, X 1, X 1, X 3, X 4, X 5, X 6, X 7, X 8, X 9, X 10] with hφA
  set φB : MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 11) K :=
    aeval ![X 0, X 1, X 1, X 3, X 4, X 5, X 6, X 7, X 8, X 9, X 9] with hφB
  have eA0 : φA (aeval (n2F 0) (pderiv 7 R)) =
      aeval (![X 0, X 1, X 1, X 1, X 5, X 5, X 8, X 7] : Fin 8 → MvPolynomial (Fin 11) K) (pderiv 7 R) :=
    aeval_spec φA (fun i ↦ by fin_cases i <;> simp [hφA, n2F]) _
  have eA1 : φA (aeval (n2F 1) (pderiv 7 R)) =
      aeval (![X 0, X 1, X 1, X 1, X 5, X 9, X 9, X 7] : Fin 8 → MvPolynomial (Fin 11) K) (pderiv 7 R) :=
    aeval_spec φA (fun i ↦ by fin_cases i <;> simp [hφA, n2F]) _
  have eA2 : φB (aeval (n2F 2) (pderiv 7 R)) =
      aeval (![X 0, X 1, X 1, X 1, X 5, X 9, X 9, X 7] : Fin 8 → MvPolynomial (Fin 11) K) (pderiv 7 R) :=
    aeval_spec φB (fun i ↦ by fin_cases i <;> simp [hφB, n2F]) _
  have eA3 : φB (aeval (n2F 3) (pderiv 7 R)) =
      aeval (![X 0, X 1, X 1, X 1, X 8, X 9, X 9, X 7] : Fin 8 → MvPolynomial (Fin 11) K) (pderiv 7 R) :=
    aeval_spec φB (fun i ↦ by fin_cases i <;> simp [hφB, n2F]) _
  have nA0 : φA (aeval (n2F 0) (pderiv 7 R)) ≠ 0 := by
    rw [eA0]; exact famS45_ne_zero hF hm d45 (by decide) (by decide)
  have nA3 : φB (aeval (n2F 3) (pderiv 7 R)) ≠ 0 := by
    rw [eA3]; exact famS4_ne_zero hF hm d4 (by decide) (by decide)
  have A0 := ne_zero_of_algHom φA nA0
  have A1 : aeval (n2F 1) (pderiv 7 R) ≠ 0 :=
    ne_zero_of_algHom φA (by rw [eA1]; exact famS4_ne_zero hF hm d4 (by decide) (by decide))
  have A2 : aeval (n2F 2) (pderiv 7 R) ≠ 0 :=
    ne_zero_of_algHom φB (by rw [eA2]; exact famS4_ne_zero hF hm d4 (by decide) (by decide))
  have A3 := ne_zero_of_algHom φB nA3
  have P4 : C (mobDet m) * aeval (n2F 0) (pderiv 7 R) - g11 m 1 * (X 1 - X 2) * aeval (n2F 0) w ≠ 0 := by
    refine ne_zero_of_algHom φA ?_
    have e1 : φA (X 1 - X 2) = 0 := by simp [hφA]
    have e2 : φA (C (mobDet m)) = C (mobDet m) := by simp [hφA]
    rw [map_sub, map_mul, map_mul, map_mul, e1, e2, mul_zero, zero_mul, sub_zero]
    exact mul_ne_zero (by rwa [Ne, C_eq_zero]) nA0
  have P6 : C (mobDet m) * aeval (n2F 3) (pderiv 7 R) - g11 m 2 * (X 2 - X 1) * aeval (n2F 3) w ≠ 0 := by
    refine ne_zero_of_algHom φB ?_
    have e1 : φB (X 2 - X 1) = 0 := by simp [hφB]
    have e2 : φB (C (mobDet m)) = C (mobDet m) := by simp [hφB]
    rw [map_sub, map_mul, map_mul, map_mul, e1, e2, mul_zero, zero_mul, sub_zero]
    exact mul_ne_zero (by rwa [Ne, C_eq_zero]) nA3
  have S1 : aeval (![X 0, X 5, X 5, X 9, X 0, X 0, X 0, X 7] : Fin 8 → MvPolynomial (Fin 11) K)
      (pderiv 7 Q4 + pderiv 7 Q5) ≠ 0 := by
    refine ne_zero_of_algHom (aeval (![X 0, X 1, X 2, X 3, X 4, X 1, X 6, X 7, X 8, X 1, X 10] :
      Fin 11 → MvPolynomial (Fin 11) K)) ?_
    rw [aeval_spec _ (V := ![X 0, X 1, X 1, X 1, X 0, X 0, X 0, X 7]) (fun i ↦ by fin_cases i <;> simp)]
    exact dg_ne_zero (V1237_add (h4.pderiv 7) (h5.pderiv 7)) d45 rfl rfl rfl rfl
  have S2 : aeval (![X 0, X 9, X 9, X 10, X 0, X 0, X 0, X 7] : Fin 8 → MvPolynomial (Fin 11) K)
      (pderiv 7 Q4) ≠ 0 := by
    refine ne_zero_of_algHom (aeval (![X 0, X 1, X 2, X 3, X 4, X 5, X 6, X 7, X 8, X 1, X 1] :
      Fin 11 → MvPolynomial (Fin 11) K)) ?_
    rw [aeval_spec _ (V := ![X 0, X 1, X 1, X 1, X 0, X 0, X 0, X 7]) (fun i ↦ by fin_cases i <;> simp)]
    exact dg_ne_zero (h4.pderiv 7) d4 rfl rfl rfl rfl
  have hP1 := mul_ne_zero (mul_ne_zero (mul_ne_zero A0 A1) A2) A3
  have hP2 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hP1 P4) P6) S1) S2
  have hP3 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hP2 (gam11_ne_zero hm 1))
    (gam11_ne_zero hm 2)) (gam11_ne_zero hm 5)) (gam11_ne_zero hm 9)
  have hP := mul_ne_zero hP3 (mul_ne_zero (X11_ne (K := K) (a := 5) (b := 9) (by decide))
    (X11_ne (K := K) (a := 1) (b := 2) (by decide)))
  obtain ⟨y, hy⟩ := exists_eval_ne_zero_iff.mpr hP
  simp only [map_mul, mul_ne_zero_iff] at hy
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨y0, y1⟩, y2⟩, y3⟩, y4⟩, y6⟩, yS1⟩, yS2⟩, g1⟩, g2⟩, g5⟩, g9⟩, d59, d12⟩ := hy
  simp only [map_add, map_sub, map_mul, eval_C, eval_X, ne_eq, sub_eq_zero] at g1 g2 g5 g9 d59 d12
  refine ⟨y, fun ℓ ↦ ?_, y4, y6, yS1, yS2, g1, g2, g5, g9, d59, d12⟩
  fin_cases ℓ
  · exact y0
  · exact y1
  · exact y2
  · exact y3

/-- **Configuration N2** (`v = 2`, `ρ∂₇Q⁴ ≠ 0`, `ρ∂₇(Q⁴ + Q⁵) ≠ 0`). -/
theorem false_cfgN2 [Infinite K] {R Q4 Q5 w : MvPolynomial (Fin 8) K} {m : Fin 4 → K}
    (hR : PolyMA R) (hga : GenericAgree (evalP R)) (hF : CrossFam R m Q4 Q5) (hmd : mobDet m ≠ 0)
    (hm : m 0 ≠ 0 ∨ m 1 ≠ 0)
    (hW : (C (m 0) + C (m 1) * X 2) * R = pderiv 7 R * nV m 2 + (X 1 - X 2) * (X 3 - X 2) * w)
    (hw : InD2X0 w) (d4 : col1 (pderiv 7 Q4) ≠ 0) (d45 : col1 (pderiv 7 Q4 + pderiv 7 Q5) ≠ 0) :
    False := by
  obtain ⟨y, hA, hP4, hP6, hS1, hS2, g1, g2, g5, g9, d59, d12⟩ := n2_point (w := w) hF hmd hm d4 d45
  set z : Fin 11 → K := fun k ↦ y (n2κ k) with hz
  set I := initialOfCoords z with hI
  have hsl : ∀ ℓ, slope (evalP R) (I.lowerFace ℓ) = eval y (aeval (n2F ℓ) (pderiv 7 R)) := by
    intro ℓ
    rw [slope_evalP_eq' hR _ (y 7), hI, hz, n2_lowerFace, eval_aeval11]
  have hl : ∀ ℓ, slope (evalP R) (I.lowerFace ℓ) ≠ 0 := fun ℓ ↦ by rw [hsl]; exact hA ℓ
  have hw7 : (7 : Fin 8) ∉ w.vars := fun h ↦ by
    have := hw.1 h; simp at this
  have hwv : ∀ ℓ, eval (update (I.lowerFace ℓ) 7 0) w = eval y (aeval (n2F ℓ) w) := by
    intro ℓ
    rw [eval_aeval11, ← n2_lowerFace]
    exact eval_congr_vars8 fun i hi ↦ by
      have : i ≠ 7 := fun e ↦ hw7 (e ▸ hi)
      rw [update_of_ne this, update_of_ne this]
  have t1 : solve (evalP R) (I.lowerFace 1) = psiV m (y 2) :=
    solve_eq_psiV_of_wform hR hW (by decide) (by decide) (by decide) _ (Or.inr rfl) (hl 1) g2
  have t2 : solve (evalP R) (I.lowerFace 2) = psiV m (y 1) :=
    solve_eq_psiV_of_wform hR hW (by decide) (by decide) (by decide) _ (Or.inl rfl) (hl 2) g1
  have r0 := wform_solve_rel hR hW (by decide) (by decide) (by decide) _ (hl 0)
  have r3 := wform_solve_rel hR hW (by decide) (by decide) (by decide) _ (hl 3)
  rw [hwv] at r0 r3
  set a0 := slope (evalP R) (I.lowerFace 0) with ha0
  set a3 := slope (evalP R) (I.lowerFace 3) with ha3
  set η0 := solve (evalP R) (I.lowerFace 0) with hη0
  set η3 := solve (evalP R) (I.lowerFace 3) with hη3
  have f0 : (I.lowerFace 0) 1 = y 1 ∧ (I.lowerFace 0) 2 = y 2 ∧ (I.lowerFace 0) 3 = y 1 :=
    ⟨rfl, rfl, rfl⟩
  have f3 : (I.lowerFace 3) 1 = y 2 ∧ (I.lowerFace 3) 2 = y 1 ∧ (I.lowerFace 3) 3 = y 2 :=
    ⟨rfl, rfl, rfl⟩
  rw [f0.1, f0.2.1, f0.2.2] at r0
  rw [f3.1, f3.2.1, f3.2.2] at r3
  have e01 := top_sub_psiV g2 g1 r0
  have e32 := top_sub_psiV g1 g2 r3
  have hP4' : mobDet m * a0 - (m 0 + m 1 * y 1) * (y 1 - y 2) * eval y (aeval (n2F 0) w) ≠ 0 := by
    have := hP4; simp only [map_sub, map_mul, eval_C, eval_X, g11, map_add] at this
    rwa [ha0, hsl]
  have hP6' : mobDet m * a3 - (m 0 + m 1 * y 2) * (y 2 - y 1) * eval y (aeval (n2F 3) w) ≠ 0 := by
    have := hP6; simp only [map_sub, map_mul, eval_C, eval_X, g11, map_add] at this
    rwa [ha3, hsl]
  have s12 : y 1 - y 2 ≠ 0 := sub_ne_zero.mpr d12
  have n01 : η0 - psiV m (y 1) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at e01
    apply hP4'
    have : (y 1 - y 2) * (mobDet m * a0 - (m 0 + m 1 * y 1) * (y 1 - y 2) *
        eval y (aeval (n2F 0) w)) = 0 := by linear_combination -e01
    exact (mul_eq_zero.mp this).resolve_left s12
  have n32 : η3 - psiV m (y 2) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at e32
    apply hP6'
    have : (y 2 - y 1) * (mobDet m * a3 - (m 0 + m 1 * y 2) * (y 2 - y 1) *
        eval y (aeval (n2F 3) w)) = 0 := by linear_combination -e32
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm d12))
  have hψ : psiV m (y 2) - psiV m (y 1) ≠ 0 := fun h ↦
    d12 (psiV_injective hmd g1 g2 (sub_eq_zero.mp h).symm)
  have hQv : ∀ (G : MvPolynomial (Fin 8) K), V1237 G → ∀ (F : Fin 8 → K)
      (D : Fin 8 → MvPolynomial (Fin 11) K), F 1 = eval y (D 1) → F 2 = eval y (D 2) →
      F 3 = eval y (D 3) → F 7 = eval y (D 7) → eval F G = eval y (aeval D G) := by
    intro G hG F D e1 e2 e3 e7
    rw [eval_aeval11]
    exact eval_congr_vars8 fun i hi ↦ by rcases hG i hi with rfl | rfl | rfl | rfl <;> assumption
  have h4 := V1237.of_subset hF.v4
  have h5 := V1237.of_subset hF.v5
  have hU0 : slope (evalP R) (I.upperFace (evalP R) 0) ≠ 0 := by
    rw [slope_evalP_eq' hR _ (y 7), eval_pderiv_seven_fam hF]
    have q4 := hQv _ (h4.pderiv 7) (update (I.upperFace (evalP R) 0) 7 (y 7))
      ![X 0, X 5, X 5, X 9, X 0, X 0, X 0, X 7]
      (by simp [hz, hI, n2κ, Initial.upperFace, Initial.faceUpper₁, face, initialOfCoords, update])
      (by simp [hz, hI, n2κ, Initial.upperFace, Initial.faceUpper₁, face, initialOfCoords, update])
      (by simp [hz, hI, n2κ, Initial.upperFace, Initial.faceUpper₁, face, initialOfCoords, update])
      (by simp)
    have q5 := hQv _ (h5.pderiv 7) (update (I.upperFace (evalP R) 0) 7 (y 7))
      ![X 0, X 5, X 5, X 9, X 0, X 0, X 0, X 7]
      (by simp [hz, hI, n2κ, Initial.upperFace, Initial.faceUpper₁, face, initialOfCoords, update])
      (by simp [hz, hI, n2κ, Initial.upperFace, Initial.faceUpper₁, face, initialOfCoords, update])
      (by simp [hz, hI, n2κ, Initial.upperFace, Initial.faceUpper₁, face, initialOfCoords, update])
      (by simp)
    have hS : eval y (aeval (![X 0, X 5, X 5, X 9, X 0, X 0, X 0, X 7] : Fin 8 → MvPolynomial (Fin 11) K)
        (pderiv 7 Q4)) + eval y (aeval (![X 0, X 5, X 5, X 9, X 0, X 0, X 0, X 7] :
        Fin 8 → MvPolynomial (Fin 11) K) (pderiv 7 Q5)) ≠ 0 := by
      simpa [map_add] using hS1
    rw [q4, q5]
    have u4 : update (I.upperFace (evalP R) 0) 7 (y 7) 4 = η0 := rfl
    have u5 : update (I.upperFace (evalP R) 0) 7 (y 7) 5 = psiV m (y 2) := t1
    have u6 : update (I.upperFace (evalP R) 0) 7 (y 7) 6 = psiV m (y 1) := t2
    have u0 : update (I.upperFace (evalP R) 0) 7 (y 7) 0 = y 1 := rfl
    rw [u4, u5, u6, u0, n_eq_gam_mul g1, n_eq_gam_mul g1]
    have : (eval y (aeval (![X 0, X 5, X 5, X 9, X 0, X 0, X 0, X 7] : Fin 8 → MvPolynomial (Fin 11) K)
        (pderiv 7 Q4)) + eval y (aeval (![X 0, X 5, X 5, X 9, X 0, X 0, X 0, X 7] :
        Fin 8 → MvPolynomial (Fin 11) K) (pderiv 7 Q5))) * (m 0 + m 1 * y 1) *
        (η0 - psiV m (y 1)) * (psiV m (y 2) - psiV m (y 1)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hS g1) n01) hψ
    convert this using 1; ring
  have hU3 : slope (evalP R) (I.upperFace (evalP R) 3) ≠ 0 := by
    rw [slope_evalP_eq' hR _ (y 7), eval_pderiv_seven_fam hF]
    have q4 := hQv _ (h4.pderiv 7) (update (I.upperFace (evalP R) 3) 7 (y 7))
      ![X 0, X 9, X 9, X 10, X 0, X 0, X 0, X 7]
      (by simp [hz, hI, n2κ, Initial.upperFace, Initial.faceUpper₄, face, initialOfCoords, update])
      (by simp [hz, hI, n2κ, Initial.upperFace, Initial.faceUpper₄, face, initialOfCoords, update])
      (by simp [hz, hI, n2κ, Initial.upperFace, Initial.faceUpper₄, face, initialOfCoords, update])
      (by simp)
    rw [q4]
    have u4 : update (I.upperFace (evalP R) 3) 7 (y 7) 4 = psiV m (y 2) := t1
    have u5 : update (I.upperFace (evalP R) 3) 7 (y 7) 5 = psiV m (y 1) := t2
    have u6 : update (I.upperFace (evalP R) 3) 7 (y 7) 6 = η3 := rfl
    have u0 : update (I.upperFace (evalP R) 3) 7 (y 7) 0 = y 2 := rfl
    rw [u4, u5, u6, u0, n_eq_gam_mul g2, n_eq_gam_mul g2, sub_self, mul_zero, mul_zero, mul_zero,
      add_zero]
    have : eval y (aeval (![X 0, X 9, X 9, X 10, X 0, X 0, X 0, X 7] : Fin 8 → MvPolynomial (Fin 11) K)
        (pderiv 7 Q4)) * ((psiV m (y 2) - η3) * ((m 0 + m 1 * y 2) *
        (psiV m (y 1) - psiV m (y 2)))) ≠ 0 :=
      mul_ne_zero hS2 (mul_ne_zero (fun h ↦ n32 (by linear_combination -h))
        (mul_ne_zero g2 (fun h ↦ hψ (by linear_combination -h))))
    exact this
  exact false_of_two_upper hR hga hmd hW (by decide) (by decide) (by decide) z 0 3 hl hU0 hU3
    (Or.inl rfl) (Or.inl rfl) g5 g9 d59

theorem famCfgV2N : FamCfgV2N (K := K) := by
  intro _ R Q4 Q5 w m ⟨hR, hga, hF, hmd, hm, hw, hW⟩ d4 d45
  rw [oth_two] at hW
  exact false_cfgN2 hR hga hF hmd hm hW hw d4 d45

/-- **O2F-86n. Proposition 86.9 modulo the configurations `v = 1`, `v = 3`** (characteristic zero). -/
theorem prop86_9_of' [CharZero K] (h1 : FamCfgV1 (K := K)) (h3 : FamCfgV3 (K := K)) :
    Prop86_9 (K := K) :=
  prop86_9_of h1 famCfgV2N h3

end

end IntegrableSystems.CubeType.O2ConjS1
