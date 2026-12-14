module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1TopsCfgN2

/-!
# S1.8: configuration V3a of the cross-ratio family (`v = 3`, `ρ∂₇Q⁴, ρ∂₇Q⁵ ≠ 0`; lane L25, O2F-86n)

Configuration (`scripts/cas/o2-conjS1/s18/tops_config.py 3 Q4,Q5`): `x₁ = x₂ = x₃`, `x₂₄ = x₁₂`,
`x₃₄ = x₁₃`; upper cubes 2 and 3 (faces `1`, `2`) have exact tops `ψ(x₁₂)`, `ψ(x₁₃)`. Their slopes are
`ρ∂₇Q⁴·(ψ(x₁) − y₂₃₄)·γ(x₁)·(y₁₂₄ − ψ(x₁))` and `ρ∂₇Q⁴·(ψ(x₁) − y₂₃₄)·γ(x₁)·(y₁₃₄ − ψ(x₁))`.

* **`false_cfgV3a`**.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower
open Function (update update_self update_of_ne)

noncomputable section

variable {K : Type*} [Field K]

/-- `x = y₀, x₁ = x₂ = x₃ = y₁, x₄ = y₂, x₁₂ = x₂₄ = y₅, x₁₃ = x₃₄ = y₆, x₁₄ = y₃, x₂₃ = y₈`. -/
def v3aκ : Fin 11 → Fin 11 := ![0, 1, 1, 1, 2, 5, 6, 3, 8, 5, 6]

/-- The four lower faces of V3a. -/
def v3aF : Fin 4 → Fin 8 → MvPolynomial (Fin 11) K :=
  ![![X 0, X 1, X 1, X 1, X 5, X 6, X 8, X 7],
    ![X 0, X 1, X 1, X 2, X 5, X 3, X 5, X 7],
    ![X 0, X 1, X 1, X 2, X 6, X 3, X 6, X 7],
    ![X 0, X 1, X 1, X 2, X 8, X 5, X 6, X 7]]

theorem v3a_lowerFace (y : Fin 11 → K) (ℓ : Fin 4) :
    update ((initialOfCoords (fun k ↦ y (v3aκ k))).lowerFace ℓ) 7 (y 7) =
      fun i ↦ eval y (v3aF ℓ i) := by
  funext i
  fin_cases ℓ <;> fin_cases i <;>
    simp [Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, face, initialOfCoords, v3aκ, v3aF, update]

/-- The polynomial `det·A_ℓ − γ(X₁)(X₁ − X₂)·w_ℓ` (distance of the lower top of face `ℓ` from `ψ(x₁)`). -/
def v3aP (R w : MvPolynomial (Fin 8) K) (m : Fin 4 → K) (ℓ : Fin 4) : MvPolynomial (Fin 11) K :=
  C (mobDet m) * aeval (v3aF ℓ) (pderiv 7 R) - g11 m 1 * (X 1 - X 2) * aeval (v3aF ℓ) w

theorem v3a_point [Infinite K] {R Q4 Q5 w : MvPolynomial (Fin 8) K} {m : Fin 4 → K}
    (hF : CrossFam R m Q4 Q5) (hmd : mobDet m ≠ 0) (hm : m 0 ≠ 0 ∨ m 1 ≠ 0)
    (d4 : col1 (pderiv 7 Q4) ≠ 0) (d5 : col1 (pderiv 7 Q5) ≠ 0) :
    ∃ y : Fin 11 → K, (∀ ℓ, eval y (aeval (v3aF ℓ) (pderiv 7 R)) ≠ 0) ∧
      eval y (v3aP R w m 1) ≠ 0 ∧ eval y (v3aP R w m 2) ≠ 0 ∧ eval y (v3aP R w m 3) ≠ 0 ∧
      eval y (aeval ![X 0, X 5, X 8, X 5, X 0, X 0, X 0, X 7] (pderiv 7 Q4)) ≠ 0 ∧
      eval y (aeval ![X 0, X 6, X 8, X 6, X 0, X 0, X 0, X 7] (pderiv 7 Q4)) ≠ 0 ∧
      m 0 + m 1 * y 1 ≠ 0 ∧ m 0 + m 1 * y 2 ≠ 0 ∧ m 0 + m 1 * y 5 ≠ 0 ∧ m 0 + m 1 * y 6 ≠ 0 ∧
      y 5 ≠ y 6 ∧ y 1 ≠ y 2 := by
  have h4 := V1237.of_subset hF.v4
  set φA : MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 11) K :=
    aeval ![X 0, X 1, X 1, X 3, X 4, X 5, X 6, X 7, X 8, X 9, X 10] with hφA
  set φB : MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 11) K :=
    aeval ![X 0, X 1, X 1, X 3, X 4, X 5, X 5, X 7, X 8, X 9, X 10] with hφB
  set φC : MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 11) K :=
    aeval ![X 0, X 1, X 2, X 3, X 4, X 5, X 8, X 7, X 8, X 9, X 10] with hφC
  have eA0 : φC (aeval (v3aF 0) (pderiv 7 R)) =
      aeval (![X 0, X 1, X 1, X 1, X 5, X 8, X 8, X 7] : Fin 8 → MvPolynomial (Fin 11) K) (pderiv 7 R) :=
    aeval_spec φC (fun i ↦ by fin_cases i <;> simp [hφC, v3aF]) _
  have eA1 : φA (aeval (v3aF 1) (pderiv 7 R)) =
      aeval (![X 0, X 1, X 1, X 1, X 5, X 3, X 5, X 7] : Fin 8 → MvPolynomial (Fin 11) K) (pderiv 7 R) :=
    aeval_spec φA (fun i ↦ by fin_cases i <;> simp [hφA, v3aF]) _
  have eA2 : φA (aeval (v3aF 2) (pderiv 7 R)) =
      aeval (![X 0, X 1, X 1, X 1, X 6, X 3, X 6, X 7] : Fin 8 → MvPolynomial (Fin 11) K) (pderiv 7 R) :=
    aeval_spec φA (fun i ↦ by fin_cases i <;> simp [hφA, v3aF]) _
  have eA3 : φB (aeval (v3aF 3) (pderiv 7 R)) =
      aeval (![X 0, X 1, X 1, X 1, X 8, X 5, X 5, X 7] : Fin 8 → MvPolynomial (Fin 11) K) (pderiv 7 R) :=
    aeval_spec φB (fun i ↦ by fin_cases i <;> simp [hφB, v3aF]) _
  have nA1 : φA (aeval (v3aF 1) (pderiv 7 R)) ≠ 0 := by
    rw [eA1]; exact famS5_ne_zero hF hm d5 (by decide) (by decide)
  have nA2 : φA (aeval (v3aF 2) (pderiv 7 R)) ≠ 0 := by
    rw [eA2]; exact famS5_ne_zero hF hm d5 (by decide) (by decide)
  have nA3 : φB (aeval (v3aF 3) (pderiv 7 R)) ≠ 0 := by
    rw [eA3]; exact famS4_ne_zero hF hm d4 (by decide) (by decide)
  have A0 : aeval (v3aF 0) (pderiv 7 R) ≠ 0 :=
    ne_zero_of_algHom φC (by rw [eA0]; exact famS4_ne_zero hF hm d4 (by decide) (by decide))
  have A1 := ne_zero_of_algHom φA nA1
  have A2 := ne_zero_of_algHom φA nA2
  have A3 := ne_zero_of_algHom φB nA3
  have hP : ∀ (φ : MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 11) K) (ℓ : Fin 4),
      φ (X 1 - X 2) = 0 → φ (C (mobDet m)) = C (mobDet m) →
      φ (aeval (v3aF ℓ) (pderiv 7 R)) ≠ 0 → v3aP R w m ℓ ≠ 0 := by
    intro φ ℓ e1 e2 hn
    refine ne_zero_of_algHom φ ?_
    rw [v3aP, map_sub, map_mul, map_mul, map_mul, e1, e2, mul_zero, zero_mul, sub_zero]
    exact mul_ne_zero (by rwa [Ne, C_eq_zero]) hn
  have P1 := hP φA 1 (by simp [hφA]) (by simp [hφA]) nA1
  have P2 := hP φA 2 (by simp [hφA]) (by simp [hφA]) nA2
  have P3 := hP φB 3 (by simp [hφB]) (by simp [hφB]) nA3
  have S2 : aeval (![X 0, X 5, X 8, X 5, X 0, X 0, X 0, X 7] : Fin 8 → MvPolynomial (Fin 11) K)
      (pderiv 7 Q4) ≠ 0 := by
    refine ne_zero_of_algHom (aeval (![X 0, X 1, X 2, X 3, X 4, X 1, X 6, X 7, X 1, X 9, X 10] :
      Fin 11 → MvPolynomial (Fin 11) K)) ?_
    rw [aeval_spec _ (V := ![X 0, X 1, X 1, X 1, X 0, X 0, X 0, X 7]) (fun i ↦ by fin_cases i <;> simp)]
    exact dg_ne_zero (h4.pderiv 7) d4 rfl rfl rfl rfl
  have S3 : aeval (![X 0, X 6, X 8, X 6, X 0, X 0, X 0, X 7] : Fin 8 → MvPolynomial (Fin 11) K)
      (pderiv 7 Q4) ≠ 0 := by
    refine ne_zero_of_algHom (aeval (![X 0, X 1, X 2, X 3, X 4, X 5, X 1, X 7, X 1, X 9, X 10] :
      Fin 11 → MvPolynomial (Fin 11) K)) ?_
    rw [aeval_spec _ (V := ![X 0, X 1, X 1, X 1, X 0, X 0, X 0, X 7]) (fun i ↦ by fin_cases i <;> simp)]
    exact dg_ne_zero (h4.pderiv 7) d4 rfl rfl rfl rfl
  have hP1 := mul_ne_zero (mul_ne_zero (mul_ne_zero A0 A1) A2) A3
  have hP2 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hP1 P1) P2) P3) S2) S3
  have hP3 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hP2 (gam11_ne_zero hm 1))
    (gam11_ne_zero hm 2)) (gam11_ne_zero hm 5)) (gam11_ne_zero hm 6)
  have hPP := mul_ne_zero hP3 (mul_ne_zero (X11_ne (K := K) (a := 5) (b := 6) (by decide))
    (X11_ne (K := K) (a := 1) (b := 2) (by decide)))
  obtain ⟨y, hy⟩ := exists_eval_ne_zero_iff.mpr hPP
  simp only [map_mul, mul_ne_zero_iff] at hy
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨y0, y1⟩, y2⟩, y3⟩, p1⟩, p2⟩, p3⟩, yS2⟩, yS3⟩, g1⟩, g2⟩, g5⟩, g6⟩, d56, d12⟩ := hy
  simp only [map_add, map_sub, map_mul, eval_C, eval_X, ne_eq, sub_eq_zero] at g1 g2 g5 g6 d56 d12
  refine ⟨y, fun ℓ ↦ ?_, p1, p2, p3, yS2, yS3, g1, g2, g5, g6, d56, d12⟩
  fin_cases ℓ
  · exact y0
  · exact y1
  · exact y2
  · exact y3

/-- **Configuration V3a** (`v = 3`, `ρ∂₇Q⁴ ≠ 0`, `ρ∂₇Q⁵ ≠ 0`). -/
theorem false_cfgV3a [Infinite K] {R Q4 Q5 w : MvPolynomial (Fin 8) K} {m : Fin 4 → K}
    (hR : PolyMA R) (hga : GenericAgree (evalP R)) (hF : CrossFam R m Q4 Q5) (hmd : mobDet m ≠ 0)
    (hm : m 0 ≠ 0 ∨ m 1 ≠ 0)
    (hW : (C (m 0) + C (m 1) * X 3) * R = pderiv 7 R * nV m 3 + (X 1 - X 3) * (X 2 - X 3) * w)
    (hw : InD2X0 w) (d4 : col1 (pderiv 7 Q4) ≠ 0) (d5 : col1 (pderiv 7 Q5) ≠ 0) : False := by
  obtain ⟨y, hA, hP1, hP2, hP3, hS2, hS3, g1, g2, g5, g6, d56, d12⟩ :=
    v3a_point (w := w) hF hmd hm d4 d5
  set z : Fin 11 → K := fun k ↦ y (v3aκ k) with hz
  set I := initialOfCoords z with hI
  have hsl : ∀ ℓ, slope (evalP R) (I.lowerFace ℓ) = eval y (aeval (v3aF ℓ) (pderiv 7 R)) := by
    intro ℓ
    rw [slope_evalP_eq' hR _ (y 7), hI, hz, v3a_lowerFace, eval_aeval11]
  have hl : ∀ ℓ, slope (evalP R) (I.lowerFace ℓ) ≠ 0 := fun ℓ ↦ by rw [hsl]; exact hA ℓ
  have hw7 : (7 : Fin 8) ∉ w.vars := fun h ↦ by
    have := hw.1 h; simp at this
  have hwv : ∀ ℓ, eval (update (I.lowerFace ℓ) 7 0) w = eval y (aeval (v3aF ℓ) w) := by
    intro ℓ
    rw [eval_aeval11, ← v3a_lowerFace]
    exact eval_congr_vars8 fun i hi ↦ by
      have : i ≠ 7 := fun e ↦ hw7 (e ▸ hi)
      rw [update_of_ne this, update_of_ne this]
  have t0 : solve (evalP R) (I.lowerFace 0) = psiV m (y 1) :=
    solve_eq_psiV_of_wform hR hW (by decide) (by decide) (by decide) _ (Or.inl rfl) (hl 0) g1
  -- the three generic lower tops: distance from `ψ(x₁)`
  have key : ∀ ℓ : Fin 4, ℓ ≠ 0 → (I.lowerFace ℓ) 1 = y 1 → (I.lowerFace ℓ) 2 = y 1 →
      (I.lowerFace ℓ) 3 = y 2 → eval y (v3aP R w m ℓ) ≠ 0 →
      solve (evalP R) (I.lowerFace ℓ) - psiV m (y 1) ≠ 0 := by
    intro ℓ _ f1 f2 f3 hPl h0
    have r := wform_solve_rel hR hW (by decide) (by decide) (by decide) _ (hl ℓ)
    rw [hwv, f1, f2, f3] at r
    have e := top_sub_psiV g2 g1 r
    rw [h0, mul_zero] at e
    apply hPl
    simp only [v3aP, map_sub, map_mul, eval_C, eval_X, g11, map_add]
    rw [← hsl]
    have : (y 1 - y 2) * (mobDet m * slope (evalP R) (I.lowerFace ℓ) - (m 0 + m 1 * y 1) *
        (y 1 - y 2) * eval y (aeval (v3aF ℓ) w)) = 0 := by linear_combination -e
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr d12)
  have n1 := key 1 (by decide) rfl rfl rfl hP1
  have n2 := key 2 (by decide) rfl rfl rfl hP2
  have n3 := key 3 (by decide) rfl rfl rfl hP3
  have hQv : ∀ (G : MvPolynomial (Fin 8) K), V1237 G → ∀ (F : Fin 8 → K)
      (D : Fin 8 → MvPolynomial (Fin 11) K), F 1 = eval y (D 1) → F 2 = eval y (D 2) →
      F 3 = eval y (D 3) → F 7 = eval y (D 7) → eval F G = eval y (aeval D G) := by
    intro G hG F D e1 e2 e3 e7
    rw [eval_aeval11]
    exact eval_congr_vars8 fun i hi ↦ by rcases hG i hi with rfl | rfl | rfl | rfl <;> assumption
  have h4 := V1237.of_subset hF.v4
  have hU1 : slope (evalP R) (I.upperFace (evalP R) 1) ≠ 0 := by
    rw [slope_evalP_eq' hR _ (y 7), eval_pderiv_seven_fam hF]
    have q4 := hQv _ (h4.pderiv 7) (update (I.upperFace (evalP R) 1) 7 (y 7))
      ![X 0, X 5, X 8, X 5, X 0, X 0, X 0, X 7]
      (by simp [hz, hI, v3aκ, Initial.upperFace, Initial.faceUpper₂, face, initialOfCoords, update])
      (by simp [hz, hI, v3aκ, Initial.upperFace, Initial.faceUpper₂, face, initialOfCoords, update])
      (by simp [hz, hI, v3aκ, Initial.upperFace, Initial.faceUpper₂, face, initialOfCoords, update])
      (by simp)
    rw [q4]
    have u4 : update (I.upperFace (evalP R) 1) 7 (y 7) 4 = psiV m (y 1) := t0
    have u0 : update (I.upperFace (evalP R) 1) 7 (y 7) 0 = y 1 := rfl
    have u6 : update (I.upperFace (evalP R) 1) 7 (y 7) 6 = solve (evalP R) (I.lowerFace 3) := rfl
    rw [u4, u0, u6, n_eq_gam_mul g1, n_eq_gam_mul g1, sub_self, mul_zero, mul_zero, mul_zero, add_zero]
    exact mul_ne_zero hS2 (mul_ne_zero (fun h ↦ n3 (by linear_combination -h)) (mul_ne_zero g1 n1))
  have hU2 : slope (evalP R) (I.upperFace (evalP R) 2) ≠ 0 := by
    rw [slope_evalP_eq' hR _ (y 7), eval_pderiv_seven_fam hF]
    have q4 := hQv _ (h4.pderiv 7) (update (I.upperFace (evalP R) 2) 7 (y 7))
      ![X 0, X 6, X 8, X 6, X 0, X 0, X 0, X 7]
      (by simp [hz, hI, v3aκ, Initial.upperFace, Initial.faceUpper₃, face, initialOfCoords, update])
      (by simp [hz, hI, v3aκ, Initial.upperFace, Initial.faceUpper₃, face, initialOfCoords, update])
      (by simp [hz, hI, v3aκ, Initial.upperFace, Initial.faceUpper₃, face, initialOfCoords, update])
      (by simp)
    rw [q4]
    have u4 : update (I.upperFace (evalP R) 2) 7 (y 7) 4 = psiV m (y 1) := t0
    have u0 : update (I.upperFace (evalP R) 2) 7 (y 7) 0 = y 1 := rfl
    have u6 : update (I.upperFace (evalP R) 2) 7 (y 7) 6 = solve (evalP R) (I.lowerFace 3) := rfl
    rw [u4, u0, u6, n_eq_gam_mul g1, n_eq_gam_mul g1, sub_self, mul_zero, mul_zero, mul_zero, add_zero]
    exact mul_ne_zero hS3 (mul_ne_zero (fun h ↦ n3 (by linear_combination -h)) (mul_ne_zero g1 n2))
  exact false_of_two_upper hR hga hmd hW (by decide) (by decide) (by decide) z 1 2 hl hU1 hU2
    (Or.inl rfl) (Or.inl rfl) g5 g6 d56

end

end IntegrableSystems.CubeType.O2ConjS1
