module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1TopsCfgV3b

/-!
# S1.8: configurations V1a, V1b of the cross-ratio family (`v = 1`; lane L25, O2F-86n)

* V1a (`tops_config.py 1 Q4+Q5,Q4`): `x₂ = x₃ = x₄`, `x₂₃ = x₁₃`, `x₂₄ = x₁₄`; upper cubes 3, 4 have exact
  tops `ψ(x₁₃)`, `ψ(x₁₄)`; slopes `ρ∂₇(Q⁴ + Q⁵)·γ(x₂)·(y_c − ψ(x₂))(y₁₃₄ − ψ(x₂))`, `c = 123, 124`.
* V1b (`tops_config.py 1 Q4+Q5,Q5`): `x₄ = x₁`, `x₃ = x₂`, `x₂₃ = x₁₂`, `x₃₄ = x₁₃`; upper cubes 2, 3 have
  exact tops `ψ(x₁₂)`, `ψ(x₁₃)`; slopes `ρ∂₇(Q⁴ + Q⁵)·γ(x₂)·(y₁₂₃ − ψ(x₂))(ψ(x₁) − ψ(x₂))`.
* **`famCfgV1`**, and **`prop86_9`**: Proposition 86.9 (characteristic zero), unconditional.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower
open Function (update update_self update_of_ne)

noncomputable section

variable {K : Type*} [Field K]

/-- `det·A_ℓ − γ(X₂)(X₂ − X₁)·w_ℓ` for face vectors `F`. -/
def v1P (R w : MvPolynomial (Fin 8) K) (m : Fin 4 → K) (F : Fin 4 → Fin 8 → MvPolynomial (Fin 11) K)
    (ℓ : Fin 4) : MvPolynomial (Fin 11) K :=
  C (mobDet m) * aeval (F ℓ) (pderiv 7 R) - g11 m 2 * (X 2 - X 1) * aeval (F ℓ) w

theorem v1P_ne_zero {R w : MvPolynomial (Fin 8) K} {m : Fin 4 → K} (hmd : mobDet m ≠ 0)
    (F : Fin 4 → Fin 8 → MvPolynomial (Fin 11) K) (ℓ : Fin 4)
    (φ : MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 11) K) (e1 : φ (X 2 - X 1) = 0)
    (e2 : φ (C (mobDet m)) = C (mobDet m)) (hn : φ (aeval (F ℓ) (pderiv 7 R)) ≠ 0) :
    v1P R w m F ℓ ≠ 0 := by
  refine ne_zero_of_algHom φ ?_
  rw [v1P, map_sub, map_mul, map_mul, map_mul, e1, e2, mul_zero, zero_mul, sub_zero]
  exact mul_ne_zero (by rwa [Ne, C_eq_zero]) hn

theorem dg45_ne_zero {Q4 Q5 : MvPolynomial (Fin 8) K} (h45 : V1237 (pderiv 7 Q4 + pderiv 7 Q5))
    (d45 : col1 (pderiv 7 Q4 + pderiv 7 Q5) ≠ 0) (D : Fin 8 → MvPolynomial (Fin 11) K)
    (φ : MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 11) K)
    (hD : ∀ i, φ (D i) = (![X 0, X 1, X 1, X 1, X 0, X 0, X 0, X 7] : Fin 8 → MvPolynomial (Fin 11) K) i) :
    aeval D (pderiv 7 Q4 + pderiv 7 Q5) ≠ 0 :=
  ne_zero_of_algHom φ (by rw [aeval_spec φ hD]; exact dg_ne_zero h45 d45 rfl rfl rfl rfl)

/-! ## V1a -/

/-- `x = y₀, x₁ = y₁, x₂ = x₃ = x₄ = y₂, x₁₂ = y₅, x₁₃ = x₂₃ = y₆, x₁₄ = x₂₄ = y₃, x₃₄ = y₁₀`. -/
def v1aκ : Fin 11 → Fin 11 := ![0, 1, 2, 2, 2, 5, 6, 3, 6, 3, 10]

def v1aF : Fin 4 → Fin 8 → MvPolynomial (Fin 11) K :=
  ![![X 0, X 1, X 2, X 2, X 5, X 6, X 6, X 7],
    ![X 0, X 1, X 2, X 2, X 5, X 3, X 3, X 7],
    ![X 0, X 1, X 2, X 2, X 6, X 3, X 10, X 7],
    ![X 0, X 2, X 2, X 2, X 6, X 3, X 10, X 7]]

theorem v1a_lowerFace (y : Fin 11 → K) (ℓ : Fin 4) :
    update ((initialOfCoords (fun k ↦ y (v1aκ k))).lowerFace ℓ) 7 (y 7) =
      fun i ↦ eval y (v1aF ℓ i) := by
  funext i
  fin_cases ℓ <;> fin_cases i <;>
    simp [Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, face, initialOfCoords, v1aκ, v1aF, update]

theorem v1a_point [Infinite K] {R Q4 Q5 w : MvPolynomial (Fin 8) K} {m : Fin 4 → K}
    (hF : CrossFam R m Q4 Q5) (hmd : mobDet m ≠ 0) (hm : m 0 ≠ 0 ∨ m 1 ≠ 0)
    (d4 : col1 (pderiv 7 Q4) ≠ 0) (d45 : col1 (pderiv 7 Q4 + pderiv 7 Q5) ≠ 0) :
    ∃ y : Fin 11 → K, (∀ ℓ, eval y (aeval (v1aF ℓ) (pderiv 7 R)) ≠ 0) ∧
      eval y (v1P R w m v1aF 0) ≠ 0 ∧ eval y (v1P R w m v1aF 1) ≠ 0 ∧
      eval y (v1P R w m v1aF 2) ≠ 0 ∧
      eval y (aeval ![X 0, X 6, X 6, X 10, X 0, X 0, X 0, X 7] (pderiv 7 Q4 + pderiv 7 Q5)) ≠ 0 ∧
      eval y (aeval ![X 0, X 3, X 3, X 10, X 0, X 0, X 0, X 7] (pderiv 7 Q4 + pderiv 7 Q5)) ≠ 0 ∧
      m 0 + m 1 * y 1 ≠ 0 ∧ m 0 + m 1 * y 2 ≠ 0 ∧ m 0 + m 1 * y 6 ≠ 0 ∧ m 0 + m 1 * y 3 ≠ 0 ∧
      y 6 ≠ y 3 ∧ y 1 ≠ y 2 := by
  have h45 := V1237_add ((V1237.of_subset hF.v4).pderiv 7) ((V1237.of_subset hF.v5).pderiv 7)
  set φA : MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 11) K :=
    aeval ![X 0, X 1, X 1, X 3, X 4, X 5, X 6, X 7, X 8, X 9, X 10] with hφA
  set φB : MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 11) K :=
    aeval ![X 0, X 1, X 1, X 3, X 4, X 5, X 6, X 7, X 8, X 9, X 3] with hφB
  have nA0 : φA (aeval (v1aF 0) (pderiv 7 R)) ≠ 0 := by
    rw [aeval_spec φA (V := ![X 0, X 1, X 1, X 1, X 5, X 6, X 6, X 7])
      (fun i ↦ by fin_cases i <;> simp [hφA, v1aF])]
    exact famS4_ne_zero hF hm d4 (by decide) (by decide)
  have nA1 : φA (aeval (v1aF 1) (pderiv 7 R)) ≠ 0 := by
    rw [aeval_spec φA (V := ![X 0, X 1, X 1, X 1, X 5, X 3, X 3, X 7])
      (fun i ↦ by fin_cases i <;> simp [hφA, v1aF])]
    exact famS4_ne_zero hF hm d4 (by decide) (by decide)
  have nA2 : φB (aeval (v1aF 2) (pderiv 7 R)) ≠ 0 := by
    rw [aeval_spec φB (V := ![X 0, X 1, X 1, X 1, X 6, X 3, X 3, X 7])
      (fun i ↦ by fin_cases i <;> simp [hφB, v1aF])]
    exact famS4_ne_zero hF hm d4 (by decide) (by decide)
  have nA3 : φB (aeval (v1aF 3) (pderiv 7 R)) ≠ 0 := by
    rw [aeval_spec φB (V := ![X 0, X 1, X 1, X 1, X 6, X 3, X 3, X 7])
      (fun i ↦ by fin_cases i <;> simp [hφB, v1aF])]
    exact famS4_ne_zero hF hm d4 (by decide) (by decide)
  have P0 := v1P_ne_zero (w := w) hmd v1aF 0 φA (by simp [hφA]) (by simp [hφA]) nA0
  have P1 := v1P_ne_zero (w := w) hmd v1aF 1 φA (by simp [hφA]) (by simp [hφA]) nA1
  have P2 := v1P_ne_zero (w := w) hmd v1aF 2 φB (by simp [hφB]) (by simp [hφB]) nA2
  have S2 := dg45_ne_zero h45 d45 ![X 0, X 6, X 6, X 10, X 0, X 0, X 0, X 7]
    (aeval ![X 0, X 1, X 2, X 3, X 4, X 5, X 1, X 7, X 8, X 9, X 1]) (fun i ↦ by fin_cases i <;> simp)
  have S3 := dg45_ne_zero h45 d45 ![X 0, X 3, X 3, X 10, X 0, X 0, X 0, X 7]
    (aeval ![X 0, X 1, X 2, X 1, X 4, X 5, X 6, X 7, X 8, X 9, X 1]) (fun i ↦ by fin_cases i <;> simp)
  have hP1 := mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_zero_of_algHom φA nA0)
    (ne_zero_of_algHom φA nA1)) (ne_zero_of_algHom φB nA2)) (ne_zero_of_algHom φB nA3)
  have hP2 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hP1 P0) P1) P2) S2) S3
  have hP3 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hP2 (gam11_ne_zero hm 1))
    (gam11_ne_zero hm 2)) (gam11_ne_zero hm 6)) (gam11_ne_zero hm 3)
  have hPP := mul_ne_zero hP3 (mul_ne_zero (X11_ne (K := K) (a := 6) (b := 3) (by decide))
    (X11_ne (K := K) (a := 1) (b := 2) (by decide)))
  obtain ⟨y, hy⟩ := exists_eval_ne_zero_iff.mpr hPP
  simp only [map_mul, mul_ne_zero_iff] at hy
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨y0, y1⟩, y2⟩, y3⟩, p0⟩, p1⟩, p2⟩, yS2⟩, yS3⟩, g1⟩, g2⟩, g6⟩, g3⟩, d63, d12⟩ := hy
  simp only [map_add, map_sub, map_mul, eval_C, eval_X, ne_eq, sub_eq_zero] at g1 g2 g6 g3 d63 d12
  refine ⟨y, fun ℓ ↦ ?_, p0, p1, p2, yS2, yS3, g1, g2, g6, g3, d63, d12⟩
  fin_cases ℓ
  · exact y0
  · exact y1
  · exact y2
  · exact y3

theorem false_cfgV1a [Infinite K] {R Q4 Q5 w : MvPolynomial (Fin 8) K} {m : Fin 4 → K}
    (hR : PolyMA R) (hga : GenericAgree (evalP R)) (hF : CrossFam R m Q4 Q5) (hmd : mobDet m ≠ 0)
    (hm : m 0 ≠ 0 ∨ m 1 ≠ 0)
    (hW : (C (m 0) + C (m 1) * X 1) * R = pderiv 7 R * nV m 1 + (X 2 - X 1) * (X 3 - X 1) * w)
    (hw : InD2X0 w) (d4 : col1 (pderiv 7 Q4) ≠ 0) (d45 : col1 (pderiv 7 Q4 + pderiv 7 Q5) ≠ 0) :
    False := by
  obtain ⟨y, hA, hP0, hP1, hP2, hS2, hS3, g1, g2, g6, g3, d63, d12⟩ :=
    v1a_point (w := w) hF hmd hm d4 d45
  set z : Fin 11 → K := fun k ↦ y (v1aκ k) with hz
  set I := initialOfCoords z with hI
  have hsl : ∀ ℓ, slope (evalP R) (I.lowerFace ℓ) = eval y (aeval (v1aF ℓ) (pderiv 7 R)) := by
    intro ℓ
    rw [slope_evalP_eq' hR _ (y 7), hI, hz, v1a_lowerFace, eval_aeval11]
  have hl : ∀ ℓ, slope (evalP R) (I.lowerFace ℓ) ≠ 0 := fun ℓ ↦ by rw [hsl]; exact hA ℓ
  have hw7 : (7 : Fin 8) ∉ w.vars := fun h ↦ by
    have := hw.1 h; simp at this
  have hwv : ∀ ℓ, eval (update (I.lowerFace ℓ) 7 0) w = eval y (aeval (v1aF ℓ) w) := by
    intro ℓ
    rw [eval_aeval11, ← v1a_lowerFace]
    exact eval_congr_vars8 fun i hi ↦ by
      have : i ≠ 7 := fun e ↦ hw7 (e ▸ hi)
      rw [update_of_ne this, update_of_ne this]
  have hQv : ∀ (G : MvPolynomial (Fin 8) K), V1237 G → ∀ (F : Fin 8 → K)
      (D : Fin 8 → MvPolynomial (Fin 11) K), F 1 = eval y (D 1) → F 2 = eval y (D 2) →
      F 3 = eval y (D 3) → F 7 = eval y (D 7) → eval F G = eval y (aeval D G) := by
    intro G hG F D e1 e2 e3 e7
    rw [eval_aeval11]
    exact eval_congr_vars8 fun i hi ↦ by rcases hG i hi with rfl | rfl | rfl | rfl <;> assumption
  have h45 := V1237_add ((V1237.of_subset hF.v4).pderiv 7) ((V1237.of_subset hF.v5).pderiv 7)
  -- distance of a generic lower top (slot-1 value `y₁`, other level-one values `y₂`) from `ψ(y₂)`
  have key : ∀ ℓ : Fin 4, (I.lowerFace ℓ) 1 = y 1 → (I.lowerFace ℓ) 2 = y 2 →
      (I.lowerFace ℓ) 3 = y 2 → eval y (v1P R w m v1aF ℓ) ≠ 0 →
      solve (evalP R) (I.lowerFace ℓ) - psiV m (y 2) ≠ 0 := by
    intro ℓ f1 f2 f3 hPl h0
    have r := wform_solve_rel hR hW (by decide) (by decide) (by decide) _ (hl ℓ)
    rw [hwv, f1, f2, f3] at r
    have e := top_sub_psiV g1 g2 r
    rw [h0, mul_zero] at e
    apply hPl
    simp only [v1P, map_sub, map_mul, eval_C, eval_X, g11, map_add]
    rw [← hsl]
    have : (y 2 - y 1) * (mobDet m * slope (evalP R) (I.lowerFace ℓ) - (m 0 + m 1 * y 2) *
        (y 2 - y 1) * eval y (aeval (v1aF ℓ) w)) = 0 := by linear_combination -e
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm d12))
  have n0 := key 0 rfl rfl rfl hP0
  have n1 := key 1 rfl rfl rfl hP1
  have n2 := key 2 rfl rfl rfl hP2
  have t3 : solve (evalP R) (I.lowerFace 3) = psiV m (y 2) :=
    solve_eq_psiV_of_wform hR hW (by decide) (by decide) (by decide) _ (Or.inl rfl) (hl 3) g2
  have hU2 : slope (evalP R) (I.upperFace (evalP R) 2) ≠ 0 := by
    rw [slope_evalP_eq' hR _ (y 7), eval_pderiv_seven_fam hF]
    have q4 := hQv _ ((V1237.of_subset hF.v4).pderiv 7) (update (I.upperFace (evalP R) 2) 7 (y 7))
      ![X 0, X 6, X 6, X 10, X 0, X 0, X 0, X 7]
      (by simp [hz, hI, v1aκ, Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
        Initial.faceUpper₄, face, initialOfCoords, update])
      (by simp [hz, hI, v1aκ, Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
        Initial.faceUpper₄, face, initialOfCoords, update])
      (by simp [hz, hI, v1aκ, Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
        Initial.faceUpper₄, face, initialOfCoords, update])
      (by simp)
    have q5 := hQv _ ((V1237.of_subset hF.v5).pderiv 7) (update (I.upperFace (evalP R) 2) 7 (y 7))
      ![X 0, X 6, X 6, X 10, X 0, X 0, X 0, X 7]
      (by simp [hz, hI, v1aκ, Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
        Initial.faceUpper₄, face, initialOfCoords, update])
      (by simp [hz, hI, v1aκ, Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
        Initial.faceUpper₄, face, initialOfCoords, update])
      (by simp [hz, hI, v1aκ, Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
        Initial.faceUpper₄, face, initialOfCoords, update])
      (by simp)
    have hS := hS2
    rw [map_add, map_add] at hS
    rw [q4, q5]
    have u4 : update (I.upperFace (evalP R) 2) 7 (y 7) 4 = solve (evalP R) (I.lowerFace 0) := rfl
    have u5 : update (I.upperFace (evalP R) 2) 7 (y 7) 5 = solve (evalP R) (I.lowerFace 2) := rfl
    have u6 : update (I.upperFace (evalP R) 2) 7 (y 7) 6 = psiV m (y 2) := t3
    have u0 : update (I.upperFace (evalP R) 2) 7 (y 7) 0 = y 2 := rfl
    rw [u4, u5, u6, u0, n_eq_gam_mul g2, n_eq_gam_mul g2]
    have : (eval y (aeval (![X 0, X 6, X 6, X 10, X 0, X 0, X 0, X 7] : Fin 8 → MvPolynomial (Fin 11) K) (pderiv 7 Q4)) + eval y (aeval (![X 0, X 6, X 6, X 10, X 0, X 0, X 0, X 7] : Fin 8 → MvPolynomial (Fin 11) K) (pderiv 7 Q5))) * (m 0 + m 1 * y 2) *
        (solve (evalP R) (I.lowerFace 0) - psiV m (y 2)) * (solve (evalP R) (I.lowerFace 2) - psiV m (y 2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hS g2) n0) n2
    convert this using 1; ring
  have hU3 : slope (evalP R) (I.upperFace (evalP R) 3) ≠ 0 := by
    rw [slope_evalP_eq' hR _ (y 7), eval_pderiv_seven_fam hF]
    have q4 := hQv _ ((V1237.of_subset hF.v4).pderiv 7) (update (I.upperFace (evalP R) 3) 7 (y 7))
      ![X 0, X 3, X 3, X 10, X 0, X 0, X 0, X 7]
      (by simp [hz, hI, v1aκ, Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
        Initial.faceUpper₄, face, initialOfCoords, update])
      (by simp [hz, hI, v1aκ, Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
        Initial.faceUpper₄, face, initialOfCoords, update])
      (by simp [hz, hI, v1aκ, Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
        Initial.faceUpper₄, face, initialOfCoords, update])
      (by simp)
    have q5 := hQv _ ((V1237.of_subset hF.v5).pderiv 7) (update (I.upperFace (evalP R) 3) 7 (y 7))
      ![X 0, X 3, X 3, X 10, X 0, X 0, X 0, X 7]
      (by simp [hz, hI, v1aκ, Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
        Initial.faceUpper₄, face, initialOfCoords, update])
      (by simp [hz, hI, v1aκ, Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
        Initial.faceUpper₄, face, initialOfCoords, update])
      (by simp [hz, hI, v1aκ, Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
        Initial.faceUpper₄, face, initialOfCoords, update])
      (by simp)
    have hS := hS3
    rw [map_add, map_add] at hS
    rw [q4, q5]
    have u4 : update (I.upperFace (evalP R) 3) 7 (y 7) 4 = solve (evalP R) (I.lowerFace 1) := rfl
    have u5 : update (I.upperFace (evalP R) 3) 7 (y 7) 5 = solve (evalP R) (I.lowerFace 2) := rfl
    have u6 : update (I.upperFace (evalP R) 3) 7 (y 7) 6 = psiV m (y 2) := t3
    have u0 : update (I.upperFace (evalP R) 3) 7 (y 7) 0 = y 2 := rfl
    rw [u4, u5, u6, u0, n_eq_gam_mul g2, n_eq_gam_mul g2]
    have : (eval y (aeval (![X 0, X 3, X 3, X 10, X 0, X 0, X 0, X 7] : Fin 8 → MvPolynomial (Fin 11) K) (pderiv 7 Q4)) + eval y (aeval (![X 0, X 3, X 3, X 10, X 0, X 0, X 0, X 7] : Fin 8 → MvPolynomial (Fin 11) K) (pderiv 7 Q5))) * (m 0 + m 1 * y 2) *
        (solve (evalP R) (I.lowerFace 1) - psiV m (y 2)) * (solve (evalP R) (I.lowerFace 2) - psiV m (y 2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hS g2) n1) n2
    convert this using 1; ring
  exact false_of_two_upper hR hga hmd hW (by decide) (by decide) (by decide) z 2 3 hl hU2 hU3
    (Or.inl rfl) (Or.inl rfl) g6 g3 d63


/-! ## V1b -/

/-- `x = y₀, x₁ = x₄ = y₁, x₂ = x₃ = y₂, x₁₂ = x₂₃ = y₅, x₁₃ = x₃₄ = y₆, x₁₄ = y₃, x₂₄ = y₈`. -/
def v1bκ : Fin 11 → Fin 11 := ![0, 1, 2, 2, 1, 5, 6, 3, 5, 8, 6]

def v1bF : Fin 4 → Fin 8 → MvPolynomial (Fin 11) K :=
  ![![X 0, X 1, X 2, X 2, X 5, X 6, X 5, X 7],
    ![X 0, X 1, X 2, X 1, X 5, X 3, X 8, X 7],
    ![X 0, X 1, X 2, X 1, X 6, X 3, X 6, X 7],
    ![X 0, X 2, X 2, X 1, X 5, X 8, X 6, X 7]]

theorem v1b_lowerFace (y : Fin 11 → K) (ℓ : Fin 4) :
    update ((initialOfCoords (fun k ↦ y (v1bκ k))).lowerFace ℓ) 7 (y 7) =
      fun i ↦ eval y (v1bF ℓ i) := by
  funext i
  fin_cases ℓ <;> fin_cases i <;>
    simp [Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, face, initialOfCoords, v1bκ, v1bF, update]

theorem v1b_point [Infinite K] {R Q4 Q5 w : MvPolynomial (Fin 8) K} {m : Fin 4 → K}
    (hF : CrossFam R m Q4 Q5) (hmd : mobDet m ≠ 0) (hm : m 0 ≠ 0 ∨ m 1 ≠ 0)
    (d5 : col1 (pderiv 7 Q5) ≠ 0) (d45 : col1 (pderiv 7 Q4 + pderiv 7 Q5) ≠ 0) :
    ∃ y : Fin 11 → K, (∀ ℓ, eval y (aeval (v1bF ℓ) (pderiv 7 R)) ≠ 0) ∧
      eval y (v1P R w m v1bF 0) ≠ 0 ∧
      eval y (aeval ![X 0, X 5, X 5, X 8, X 0, X 0, X 0, X 7] (pderiv 7 Q4 + pderiv 7 Q5)) ≠ 0 ∧
      eval y (aeval ![X 0, X 6, X 5, X 6, X 0, X 0, X 0, X 7] (pderiv 7 Q4 + pderiv 7 Q5)) ≠ 0 ∧
      m 0 + m 1 * y 1 ≠ 0 ∧ m 0 + m 1 * y 2 ≠ 0 ∧ m 0 + m 1 * y 5 ≠ 0 ∧ m 0 + m 1 * y 6 ≠ 0 ∧
      y 5 ≠ y 6 ∧ y 1 ≠ y 2 := by
  have h45 := V1237_add ((V1237.of_subset hF.v4).pderiv 7) ((V1237.of_subset hF.v5).pderiv 7)
  set φA : MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 11) K :=
    aeval ![X 0, X 1, X 1, X 3, X 4, X 5, X 6, X 7, X 8, X 9, X 10] with hφA
  set φB : MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 11) K :=
    aeval ![X 0, X 1, X 1, X 3, X 4, X 5, X 6, X 7, X 5, X 9, X 10] with hφB
  have nA0 : φA (aeval (v1bF 0) (pderiv 7 R)) ≠ 0 := by
    rw [aeval_spec φA (V := ![X 0, X 1, X 1, X 1, X 5, X 6, X 5, X 7])
      (fun i ↦ by fin_cases i <;> simp [hφA, v1bF])]
    exact famS5_ne_zero hF hm d5 (by decide) (by decide)
  have nA1 : φB (aeval (v1bF 1) (pderiv 7 R)) ≠ 0 := by
    rw [aeval_spec φB (V := ![X 0, X 1, X 1, X 1, X 5, X 3, X 5, X 7])
      (fun i ↦ by fin_cases i <;> simp [hφB, v1bF])]
    exact famS5_ne_zero hF hm d5 (by decide) (by decide)
  have nA2 : φA (aeval (v1bF 2) (pderiv 7 R)) ≠ 0 := by
    rw [aeval_spec φA (V := ![X 0, X 1, X 1, X 1, X 6, X 3, X 6, X 7])
      (fun i ↦ by fin_cases i <;> simp [hφA, v1bF])]
    exact famS5_ne_zero hF hm d5 (by decide) (by decide)
  have nA3 : φB (aeval (v1bF 3) (pderiv 7 R)) ≠ 0 := by
    rw [aeval_spec φB (V := ![X 0, X 1, X 1, X 1, X 5, X 5, X 6, X 7])
      (fun i ↦ by fin_cases i <;> simp [hφB, v1bF])]
    exact famS45_ne_zero hF hm d45 (by decide) (by decide)
  have P0 := v1P_ne_zero (w := w) hmd v1bF 0 φA (by simp [hφA]) (by simp [hφA]) nA0
  have S1 := dg45_ne_zero h45 d45 ![X 0, X 5, X 5, X 8, X 0, X 0, X 0, X 7]
    (aeval ![X 0, X 1, X 2, X 3, X 4, X 1, X 6, X 7, X 1, X 9, X 10]) (fun i ↦ by fin_cases i <;> simp)
  have S2 := dg45_ne_zero h45 d45 ![X 0, X 6, X 5, X 6, X 0, X 0, X 0, X 7]
    (aeval ![X 0, X 1, X 2, X 3, X 4, X 1, X 1, X 7, X 8, X 9, X 10]) (fun i ↦ by fin_cases i <;> simp)
  have hP1 := mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_zero_of_algHom φA nA0)
    (ne_zero_of_algHom φB nA1)) (ne_zero_of_algHom φA nA2)) (ne_zero_of_algHom φB nA3)
  have hP2 := mul_ne_zero (mul_ne_zero (mul_ne_zero hP1 P0) S1) S2
  have hP3 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hP2 (gam11_ne_zero hm 1))
    (gam11_ne_zero hm 2)) (gam11_ne_zero hm 5)) (gam11_ne_zero hm 6)
  have hPP := mul_ne_zero hP3 (mul_ne_zero (X11_ne (K := K) (a := 5) (b := 6) (by decide))
    (X11_ne (K := K) (a := 1) (b := 2) (by decide)))
  obtain ⟨y, hy⟩ := exists_eval_ne_zero_iff.mpr hPP
  simp only [map_mul, mul_ne_zero_iff] at hy
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨y0, y1⟩, y2⟩, y3⟩, p0⟩, yS1⟩, yS2⟩, g1⟩, g2⟩, g5⟩, g6⟩, d56, d12⟩ := hy
  simp only [map_add, map_sub, map_mul, eval_C, eval_X, ne_eq, sub_eq_zero] at g1 g2 g5 g6 d56 d12
  refine ⟨y, fun ℓ ↦ ?_, p0, yS1, yS2, g1, g2, g5, g6, d56, d12⟩
  fin_cases ℓ
  · exact y0
  · exact y1
  · exact y2
  · exact y3

theorem false_cfgV1b [Infinite K] {R Q4 Q5 w : MvPolynomial (Fin 8) K} {m : Fin 4 → K}
    (hR : PolyMA R) (hga : GenericAgree (evalP R)) (hF : CrossFam R m Q4 Q5) (hmd : mobDet m ≠ 0)
    (hm : m 0 ≠ 0 ∨ m 1 ≠ 0)
    (hW : (C (m 0) + C (m 1) * X 1) * R = pderiv 7 R * nV m 1 + (X 2 - X 1) * (X 3 - X 1) * w)
    (hw : InD2X0 w) (d5 : col1 (pderiv 7 Q5) ≠ 0) (d45 : col1 (pderiv 7 Q4 + pderiv 7 Q5) ≠ 0) :
    False := by
  obtain ⟨y, hA, hP0, hS1, hS2, g1, g2, g5, g6, d56, d12⟩ :=
    v1b_point (w := w) hF hmd hm d5 d45
  set z : Fin 11 → K := fun k ↦ y (v1bκ k) with hz
  set I := initialOfCoords z with hI
  have hsl : ∀ ℓ, slope (evalP R) (I.lowerFace ℓ) = eval y (aeval (v1bF ℓ) (pderiv 7 R)) := by
    intro ℓ
    rw [slope_evalP_eq' hR _ (y 7), hI, hz, v1b_lowerFace, eval_aeval11]
  have hl : ∀ ℓ, slope (evalP R) (I.lowerFace ℓ) ≠ 0 := fun ℓ ↦ by rw [hsl]; exact hA ℓ
  have hw7 : (7 : Fin 8) ∉ w.vars := fun h ↦ by
    have := hw.1 h; simp at this
  have hwv : ∀ ℓ, eval (update (I.lowerFace ℓ) 7 0) w = eval y (aeval (v1bF ℓ) w) := by
    intro ℓ
    rw [eval_aeval11, ← v1b_lowerFace]
    exact eval_congr_vars8 fun i hi ↦ by
      have : i ≠ 7 := fun e ↦ hw7 (e ▸ hi)
      rw [update_of_ne this, update_of_ne this]
  have hQv : ∀ (G : MvPolynomial (Fin 8) K), V1237 G → ∀ (F : Fin 8 → K)
      (D : Fin 8 → MvPolynomial (Fin 11) K), F 1 = eval y (D 1) → F 2 = eval y (D 2) →
      F 3 = eval y (D 3) → F 7 = eval y (D 7) → eval F G = eval y (aeval D G) := by
    intro G hG F D e1 e2 e3 e7
    rw [eval_aeval11]
    exact eval_congr_vars8 fun i hi ↦ by rcases hG i hi with rfl | rfl | rfl | rfl <;> assumption
  have h45 := V1237_add ((V1237.of_subset hF.v4).pderiv 7) ((V1237.of_subset hF.v5).pderiv 7)
  -- distance of a generic lower top (slot-1 value `y₁`, other level-one values `y₂`) from `ψ(y₂)`
  have key : ∀ ℓ : Fin 4, (I.lowerFace ℓ) 1 = y 1 → (I.lowerFace ℓ) 2 = y 2 →
      (I.lowerFace ℓ) 3 = y 2 → eval y (v1P R w m v1bF ℓ) ≠ 0 →
      solve (evalP R) (I.lowerFace ℓ) - psiV m (y 2) ≠ 0 := by
    intro ℓ f1 f2 f3 hPl h0
    have r := wform_solve_rel hR hW (by decide) (by decide) (by decide) _ (hl ℓ)
    rw [hwv, f1, f2, f3] at r
    have e := top_sub_psiV g1 g2 r
    rw [h0, mul_zero] at e
    apply hPl
    simp only [v1P, map_sub, map_mul, eval_C, eval_X, g11, map_add]
    rw [← hsl]
    have : (y 2 - y 1) * (mobDet m * slope (evalP R) (I.lowerFace ℓ) - (m 0 + m 1 * y 2) *
        (y 2 - y 1) * eval y (aeval (v1bF ℓ) w)) = 0 := by linear_combination -e
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm d12))
  have n0 := key 0 rfl rfl rfl hP0
  have t1 : solve (evalP R) (I.lowerFace 1) = psiV m (y 1) :=
    solve_eq_psiV_of_wform hR hW (by decide) (by decide) (by decide) _ (Or.inr rfl) (hl 1) g1
  have t2 : solve (evalP R) (I.lowerFace 2) = psiV m (y 1) :=
    solve_eq_psiV_of_wform hR hW (by decide) (by decide) (by decide) _ (Or.inr rfl) (hl 2) g1
  have t3 : solve (evalP R) (I.lowerFace 3) = psiV m (y 2) :=
    solve_eq_psiV_of_wform hR hW (by decide) (by decide) (by decide) _ (Or.inl rfl) (hl 3) g2
  have hψ : psiV m (y 1) - psiV m (y 2) ≠ 0 := fun h ↦
    d12 (psiV_injective hmd g1 g2 (sub_eq_zero.mp h))
  have hU1 : slope (evalP R) (I.upperFace (evalP R) 1) ≠ 0 := by
    rw [slope_evalP_eq' hR _ (y 7), eval_pderiv_seven_fam hF]
    have q4 := hQv _ ((V1237.of_subset hF.v4).pderiv 7) (update (I.upperFace (evalP R) 1) 7 (y 7))
      ![X 0, X 5, X 5, X 8, X 0, X 0, X 0, X 7] (by simp [hz, hI, v1bκ, Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
        Initial.faceUpper₄, face, initialOfCoords, update]) (by simp [hz, hI, v1bκ, Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
        Initial.faceUpper₄, face, initialOfCoords, update]) (by simp [hz, hI, v1bκ, Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
        Initial.faceUpper₄, face, initialOfCoords, update]) (by simp)
    have q5 := hQv _ ((V1237.of_subset hF.v5).pderiv 7) (update (I.upperFace (evalP R) 1) 7 (y 7))
      ![X 0, X 5, X 5, X 8, X 0, X 0, X 0, X 7] (by simp [hz, hI, v1bκ, Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
        Initial.faceUpper₄, face, initialOfCoords, update]) (by simp [hz, hI, v1bκ, Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
        Initial.faceUpper₄, face, initialOfCoords, update]) (by simp [hz, hI, v1bκ, Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
        Initial.faceUpper₄, face, initialOfCoords, update]) (by simp)
    have hS := hS1
    rw [map_add, map_add] at hS
    rw [q4, q5]
    have u4 : update (I.upperFace (evalP R) 1) 7 (y 7) 4 = solve (evalP R) (I.lowerFace 0) := rfl
    have u5 : update (I.upperFace (evalP R) 1) 7 (y 7) 5 = psiV m (y 1) := t1
    have u6 : update (I.upperFace (evalP R) 1) 7 (y 7) 6 = psiV m (y 2) := t3
    have u0 : update (I.upperFace (evalP R) 1) 7 (y 7) 0 = y 2 := rfl
    rw [u4, u5, u6, u0, n_eq_gam_mul g2, n_eq_gam_mul g2]
    have : (eval y (aeval (![X 0, X 5, X 5, X 8, X 0, X 0, X 0, X 7] : Fin 8 → MvPolynomial (Fin 11) K) (pderiv 7 Q4)) + eval y (aeval (![X 0, X 5, X 5, X 8, X 0, X 0, X 0, X 7] : Fin 8 → MvPolynomial (Fin 11) K) (pderiv 7 Q5))) * (m 0 + m 1 * y 2) *
        (solve (evalP R) (I.lowerFace 0) - psiV m (y 2)) * (psiV m (y 1) - psiV m (y 2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hS g2) n0) hψ
    convert this using 1; ring
  have hU2 : slope (evalP R) (I.upperFace (evalP R) 2) ≠ 0 := by
    rw [slope_evalP_eq' hR _ (y 7), eval_pderiv_seven_fam hF]
    have q4 := hQv _ ((V1237.of_subset hF.v4).pderiv 7) (update (I.upperFace (evalP R) 2) 7 (y 7))
      ![X 0, X 6, X 5, X 6, X 0, X 0, X 0, X 7] (by simp [hz, hI, v1bκ, Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
        Initial.faceUpper₄, face, initialOfCoords, update]) (by simp [hz, hI, v1bκ, Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
        Initial.faceUpper₄, face, initialOfCoords, update]) (by simp [hz, hI, v1bκ, Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
        Initial.faceUpper₄, face, initialOfCoords, update]) (by simp)
    have q5 := hQv _ ((V1237.of_subset hF.v5).pderiv 7) (update (I.upperFace (evalP R) 2) 7 (y 7))
      ![X 0, X 6, X 5, X 6, X 0, X 0, X 0, X 7] (by simp [hz, hI, v1bκ, Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
        Initial.faceUpper₄, face, initialOfCoords, update]) (by simp [hz, hI, v1bκ, Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
        Initial.faceUpper₄, face, initialOfCoords, update]) (by simp [hz, hI, v1bκ, Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
        Initial.faceUpper₄, face, initialOfCoords, update]) (by simp)
    have hS := hS2
    rw [map_add, map_add] at hS
    rw [q4, q5]
    have u4 : update (I.upperFace (evalP R) 2) 7 (y 7) 4 = solve (evalP R) (I.lowerFace 0) := rfl
    have u5 : update (I.upperFace (evalP R) 2) 7 (y 7) 5 = psiV m (y 1) := t2
    have u6 : update (I.upperFace (evalP R) 2) 7 (y 7) 6 = psiV m (y 2) := t3
    have u0 : update (I.upperFace (evalP R) 2) 7 (y 7) 0 = y 2 := rfl
    rw [u4, u5, u6, u0, n_eq_gam_mul g2, n_eq_gam_mul g2]
    have : (eval y (aeval (![X 0, X 6, X 5, X 6, X 0, X 0, X 0, X 7] : Fin 8 → MvPolynomial (Fin 11) K) (pderiv 7 Q4)) + eval y (aeval (![X 0, X 6, X 5, X 6, X 0, X 0, X 0, X 7] : Fin 8 → MvPolynomial (Fin 11) K) (pderiv 7 Q5))) * (m 0 + m 1 * y 2) *
        (solve (evalP R) (I.lowerFace 0) - psiV m (y 2)) * (psiV m (y 1) - psiV m (y 2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hS g2) n0) hψ
    convert this using 1; ring
  exact false_of_two_upper hR hga hmd hW (by decide) (by decide) (by decide) z 1 2 hl hU1 hU2
    (Or.inl rfl) (Or.inr rfl) g5 g6 d56

theorem famCfgV1 : FamCfgV1 (K := K) := by
  intro _ R Q4 Q5 w m ⟨hR, hga, hF, hmd, hm, hw, hW⟩ d45 h
  rw [show oth (1 : Fin 8) = (2, 3) by decide] at hW
  rcases h with d4 | d5
  · exact false_cfgV1a hR hga hF hmd hm hW hw d4 d45
  · exact false_cfgV1b hR hga hF hmd hm hW hw d5 d45

/-- **O2F-86n. Proposition 86.9** (characteristic zero). -/
theorem prop86_9 [CharZero K] : Prop86_9 (K := K) :=
  prop86_9_of famCfgV1 famCfgV2N famCfgV3

end

end IntegrableSystems.CubeType.O2ConjS1
