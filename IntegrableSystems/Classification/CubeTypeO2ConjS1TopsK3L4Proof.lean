module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1TopsK3L4

/-!
# S1.8: Plane configurations `K3L4CfgA`, `K3L4CfgB` and Proposition 87.3 (O2F-86s)

Closes the two plane configurations of `CubeTypeO2ConjS1TopsK3L4`:
* `k3l4CfgA`: plane `X₃ = X₁`, data of V3a (`v3aκ`, `v3aF`), lower slopes via `famS5_ne_zero`,
  upper `∂₇Q⁴` factors from `k3l4s 1 (pderiv 7 Q4) ≠ 0`.
* `k3l4CfgB`: plane `X₃ = X₂`, `k3bκ = ![0, 1, 1, 1, 2, 5, 6, 6, 8, 8, 10]`, upper cubes `0, 1`,
  lower slopes via `famS5_ne_zero` and `famS45_ne_zero`, upper `∂₇Q⁴` factors from
  `k3l4s 2 (pderiv 7 Q4) ≠ 0`.
* `famCfgV3L4`, `prop87_3`: closes `FamCfgV3L4` and `Prop87_3`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower
open Function (update update_self update_of_ne)

noncomputable section

variable {K : Type*} [Field K]

/-! ## Helper: relabelling `k3l4s a (pderiv 7 Q4)` onto `Fin 11` -/

private theorem k3l4s_eq_rename (a : Fin 8) (p : MvPolynomial (Fin 8) K) :
    k3l4s a p = rename (update id 3 a) p := by
  rw [k3l4s]
  have h : (aeval (update X 3 (X a)) : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 8) K) =
      (rename (update id 3 a) : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 8) K) := by
    ext i
    by_cases hi : i = 3
    · subst hi; simp
    · simp [update_of_ne hi]
  exact congrArg (fun φ ↦ φ p) h

private theorem vars_k3l4s_sub {a : Fin 8} (ha : a = 1 ∨ a = 2) {p : MvPolynomial (Fin 8) K}
    (hp : V1237 p) : ∀ i ∈ (k3l4s a p).vars, i = 1 ∨ i = 2 ∨ i = 7 := by
  intro i hi
  rw [k3l4s_eq_rename] at hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hi)
  rcases hp j hj with rfl | rfl | rfl | rfl
  · left; simp [update]
  · right; left; simp [update]
  · rcases ha with rfl | rfl
    · left; simp
    · right; left; simp
  · right; right; simp [update]

private theorem aeval_k3l4s_eq {a : Fin 8} {F : Fin 8 → MvPolynomial (Fin 11) K} (h3 : F 3 = F a)
    (p : MvPolynomial (Fin 8) K) : aeval F (k3l4s a p) = aeval F p := by
  rw [k3l4s, ← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun g ↦ aeval g p) (funext fun i ↦ ?_)
  by_cases hi : i = 3
  · subst hi; simp [h3]
  · simp [update_of_ne hi]

private theorem aeval_k3l4s_ne_zero {a : Fin 8} (ha : a = 1 ∨ a = 2) {Q4 : MvPolynomial (Fin 8) K}
    (h4 : V1237 Q4) (hne : k3l4s a (pderiv 7 Q4) ≠ 0) {F : Fin 8 → MvPolynomial (Fin 11) K}
    (h3 : F 3 = F a) (κ : Fin 8 → Fin 11) (hκ : Function.Injective κ)
    (hF1 : F 1 = X (κ 1)) (hF2 : F 2 = X (κ 2)) (hF7 : F 7 = X (κ 7)) :
    aeval F (pderiv 7 Q4) ≠ 0 := by
  rw [← aeval_k3l4s_eq h3]
  refine aeval_ne_zero_of_relabel hne κ hκ fun i hi ↦ ?_
  rcases vars_k3l4s_sub ha (h4.pderiv 7) i hi with rfl | rfl | rfl
  · exact hF1
  · exact hF2
  · exact hF7

/-! ## Plane `X₃ = X₁`: `K3L4CfgA` -/

private theorem k3l4A_point [Infinite K] {R Q4 Q5 w : MvPolynomial (Fin 8) K} {m : Fin 4 → K}
    (hF : CrossFam R m Q4 Q5) (hmd : mobDet m ≠ 0) (hm : m 0 ≠ 0 ∨ m 1 ≠ 0)
    (d5 : col1 (pderiv 7 Q5) ≠ 0) (dk1 : k3l4s 1 (pderiv 7 Q4) ≠ 0) :
    ∃ y : Fin 11 → K, (∀ ℓ, eval y (aeval (v3aF ℓ) (pderiv 7 R)) ≠ 0) ∧
      eval y (v3aP R w m 1) ≠ 0 ∧ eval y (v3aP R w m 2) ≠ 0 ∧ eval y (v3aP R w m 3) ≠ 0 ∧
      eval y (aeval ![X 0, X 5, X 8, X 5, X 0, X 0, X 0, X 7] (pderiv 7 Q4)) ≠ 0 ∧
      eval y (aeval ![X 0, X 6, X 8, X 6, X 0, X 0, X 0, X 7] (pderiv 7 Q4)) ≠ 0 ∧
      m 0 + m 1 * y 1 ≠ 0 ∧ m 0 + m 1 * y 2 ≠ 0 ∧ m 0 + m 1 * y 5 ≠ 0 ∧ m 0 + m 1 * y 6 ≠ 0 ∧
      y 5 ≠ y 6 ∧ y 1 ≠ y 2 := by
  have h4 := V1237.of_subset hF.v4
  set φ0 : MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 11) K :=
    aeval ![X 0, X 1, X 1, X 3, X 4, X 5, X 6, X 7, X 5, X 9, X 10] with hφ0
  set φA : MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 11) K :=
    aeval ![X 0, X 1, X 1, X 3, X 4, X 5, X 6, X 7, X 8, X 9, X 10] with hφA
  set φ3 : MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 11) K :=
    aeval ![X 0, X 1, X 1, X 3, X 4, X 5, X 8, X 7, X 8, X 9, X 10] with hφ3
  have eA0 : φ0 (aeval (v3aF 0) (pderiv 7 R)) =
      aeval (![X 0, X 1, X 1, X 1, X 5, X 6, X 5, X 7] : Fin 8 → MvPolynomial (Fin 11) K) (pderiv 7 R) :=
    aeval_spec φ0 (fun i ↦ by fin_cases i <;> simp [hφ0, v3aF]) _
  have eA1 : φA (aeval (v3aF 1) (pderiv 7 R)) =
      aeval (![X 0, X 1, X 1, X 1, X 5, X 3, X 5, X 7] : Fin 8 → MvPolynomial (Fin 11) K) (pderiv 7 R) :=
    aeval_spec φA (fun i ↦ by fin_cases i <;> simp [hφA, v3aF]) _
  have eA2 : φA (aeval (v3aF 2) (pderiv 7 R)) =
      aeval (![X 0, X 1, X 1, X 1, X 6, X 3, X 6, X 7] : Fin 8 → MvPolynomial (Fin 11) K) (pderiv 7 R) :=
    aeval_spec φA (fun i ↦ by fin_cases i <;> simp [hφA, v3aF]) _
  have eA3 : φ3 (aeval (v3aF 3) (pderiv 7 R)) =
      aeval (![X 0, X 1, X 1, X 1, X 8, X 5, X 8, X 7] : Fin 8 → MvPolynomial (Fin 11) K) (pderiv 7 R) :=
    aeval_spec φ3 (fun i ↦ by fin_cases i <;> simp [hφ3, v3aF]) _
  have nA0 : φ0 (aeval (v3aF 0) (pderiv 7 R)) ≠ 0 := by
    rw [eA0]; exact famS5_ne_zero hF hm d5 (by decide) (by decide)
  have nA1 : φA (aeval (v3aF 1) (pderiv 7 R)) ≠ 0 := by
    rw [eA1]; exact famS5_ne_zero hF hm d5 (by decide) (by decide)
  have nA2 : φA (aeval (v3aF 2) (pderiv 7 R)) ≠ 0 := by
    rw [eA2]; exact famS5_ne_zero hF hm d5 (by decide) (by decide)
  have nA3 : φ3 (aeval (v3aF 3) (pderiv 7 R)) ≠ 0 := by
    rw [eA3]; exact famS5_ne_zero hF hm d5 (by decide) (by decide)
  have A0 := ne_zero_of_algHom φ0 nA0
  have A1 := ne_zero_of_algHom φA nA1
  have A2 := ne_zero_of_algHom φA nA2
  have A3 := ne_zero_of_algHom φ3 nA3
  have hP : ∀ (φ : MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 11) K) (ℓ : Fin 4),
      φ (X 1 - X 2) = 0 → φ (C (mobDet m)) = C (mobDet m) →
      φ (aeval (v3aF ℓ) (pderiv 7 R)) ≠ 0 → v3aP R w m ℓ ≠ 0 := by
    intro φ ℓ e1 e2 hn
    refine ne_zero_of_algHom φ ?_
    rw [v3aP, map_sub, map_mul, map_mul, map_mul, e1, e2, mul_zero, zero_mul, sub_zero]
    exact mul_ne_zero (by rwa [Ne, C_eq_zero]) hn
  have P1 := hP φA 1 (by simp [hφA]) (by simp [hφA]) nA1
  have P2 := hP φA 2 (by simp [hφA]) (by simp [hφA]) nA2
  have P3 := hP φ3 3 (by simp [hφ3]) (by simp [hφ3]) nA3
  have S2 : aeval (![X 0, X 5, X 8, X 5, X 0, X 0, X 0, X 7] : Fin 8 → MvPolynomial (Fin 11) K)
      (pderiv 7 Q4) ≠ 0 :=
    aeval_k3l4s_ne_zero (Or.inl rfl) h4 dk1 rfl ![0, 5, 8, 1, 2, 3, 4, 7] (by decide) rfl rfl rfl
  have S3 : aeval (![X 0, X 6, X 8, X 6, X 0, X 0, X 0, X 7] : Fin 8 → MvPolynomial (Fin 11) K)
      (pderiv 7 Q4) ≠ 0 :=
    aeval_k3l4s_ne_zero (Or.inl rfl) h4 dk1 rfl ![0, 6, 8, 1, 2, 3, 4, 7] (by decide) rfl rfl rfl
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

/-- **Plane `X₃ = X₁` configuration (`K3L4CfgA`).** -/
theorem k3l4CfgA : K3L4CfgA (K := K) := by
  intro hinf R Q4 Q5 w m hG d5 dk1
  obtain ⟨hR, hga, hF, hmd, hm, hw, hW⟩ := hG
  rw [oth_three] at hW
  obtain ⟨y, hA, hP1, hP2, hP3, hS2, hS3, g1, g2, g5, g6, d56, d12⟩ :=
    k3l4A_point (w := w) hF hmd hm d5 dk1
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

/-! ## Plane `X₃ = X₂`: `K3L4CfgB` -/

private def k3bκ : Fin 11 → Fin 11 := ![0, 1, 1, 1, 2, 5, 6, 6, 8, 8, 10]

private def k3bF : Fin 4 → Fin 8 → MvPolynomial (Fin 11) K :=
  ![![X 0, X 1, X 1, X 1, X 5, X 6, X 8, X 7],
    ![X 0, X 1, X 1, X 2, X 5, X 6, X 8, X 7],
    ![X 0, X 1, X 1, X 2, X 6, X 6, X 10, X 7],
    ![X 0, X 1, X 1, X 2, X 8, X 8, X 10, X 7]]

private theorem k3b_lowerFace (y : Fin 11 → K) (ℓ : Fin 4) :
    update ((initialOfCoords (fun k ↦ y (k3bκ k))).lowerFace ℓ) 7 (y 7) =
      fun i ↦ eval y (k3bF ℓ i) := by
  funext i
  fin_cases ℓ <;> fin_cases i <;>
    simp [Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, face, initialOfCoords, k3bκ, k3bF, update]

private def k3bP (R w : MvPolynomial (Fin 8) K) (m : Fin 4 → K) (ℓ : Fin 4) : MvPolynomial (Fin 11) K :=
  C (mobDet m) * aeval (k3bF ℓ) (pderiv 7 R) - g11 m 1 * (X 1 - X 2) * aeval (k3bF ℓ) w

private theorem k3l4B_point [Infinite K] {R Q4 Q5 w : MvPolynomial (Fin 8) K} {m : Fin 4 → K}
    (hF : CrossFam R m Q4 Q5) (hmd : mobDet m ≠ 0) (hm : m 0 ≠ 0 ∨ m 1 ≠ 0)
    (d5 : col1 (pderiv 7 Q5) ≠ 0) (d45 : col1 (pderiv 7 Q4 + pderiv 7 Q5) ≠ 0)
    (dk2 : k3l4s 2 (pderiv 7 Q4) ≠ 0) :
    ∃ y : Fin 11 → K, (∀ ℓ, eval y (aeval (k3bF ℓ) (pderiv 7 R)) ≠ 0) ∧
      eval y (k3bP R w m 1) ≠ 0 ∧ eval y (k3bP R w m 2) ≠ 0 ∧ eval y (k3bP R w m 3) ≠ 0 ∧
      eval y (aeval ![X 0, X 5, X 6, X 6, X 0, X 0, X 0, X 7] (pderiv 7 Q4)) ≠ 0 ∧
      eval y (aeval ![X 0, X 5, X 8, X 8, X 0, X 0, X 0, X 7] (pderiv 7 Q4)) ≠ 0 ∧
      m 0 + m 1 * y 1 ≠ 0 ∧ m 0 + m 1 * y 2 ≠ 0 ∧ m 0 + m 1 * y 6 ≠ 0 ∧ m 0 + m 1 * y 8 ≠ 0 ∧
      y 6 ≠ y 8 ∧ y 1 ≠ y 2 := by
  have h4 := V1237.of_subset hF.v4
  set φ0 : MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 11) K :=
    aeval ![X 0, X 1, X 1, X 3, X 4, X 5, X 6, X 7, X 5, X 9, X 10] with hφ0
  set φA : MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 11) K :=
    aeval ![X 0, X 1, X 1, X 3, X 4, X 5, X 6, X 7, X 8, X 9, X 10] with hφA
  have eA0 : φ0 (aeval (k3bF 0) (pderiv 7 R)) =
      aeval (![X 0, X 1, X 1, X 1, X 5, X 6, X 5, X 7] : Fin 8 → MvPolynomial (Fin 11) K) (pderiv 7 R) :=
    aeval_spec φ0 (fun i ↦ by fin_cases i <;> simp [hφ0, k3bF]) _
  have eA1 : φ0 (aeval (k3bF 1) (pderiv 7 R)) =
      aeval (![X 0, X 1, X 1, X 1, X 5, X 6, X 5, X 7] : Fin 8 → MvPolynomial (Fin 11) K) (pderiv 7 R) :=
    aeval_spec φ0 (fun i ↦ by fin_cases i <;> simp [hφ0, k3bF]) _
  have eA2 : φA (aeval (k3bF 2) (pderiv 7 R)) =
      aeval (![X 0, X 1, X 1, X 1, X 6, X 6, X 10, X 7] : Fin 8 → MvPolynomial (Fin 11) K) (pderiv 7 R) :=
    aeval_spec φA (fun i ↦ by fin_cases i <;> simp [hφA, k3bF]) _
  have eA3 : φA (aeval (k3bF 3) (pderiv 7 R)) =
      aeval (![X 0, X 1, X 1, X 1, X 8, X 8, X 10, X 7] : Fin 8 → MvPolynomial (Fin 11) K) (pderiv 7 R) :=
    aeval_spec φA (fun i ↦ by fin_cases i <;> simp [hφA, k3bF]) _
  have nA0 : φ0 (aeval (k3bF 0) (pderiv 7 R)) ≠ 0 := by
    rw [eA0]; exact famS5_ne_zero hF hm d5 (by decide) (by decide)
  have nA1 : φ0 (aeval (k3bF 1) (pderiv 7 R)) ≠ 0 := by
    rw [eA1]; exact famS5_ne_zero hF hm d5 (by decide) (by decide)
  have nA2 : φA (aeval (k3bF 2) (pderiv 7 R)) ≠ 0 := by
    rw [eA2]; exact famS45_ne_zero hF hm d45 (by decide) (by decide)
  have nA3 : φA (aeval (k3bF 3) (pderiv 7 R)) ≠ 0 := by
    rw [eA3]; exact famS45_ne_zero hF hm d45 (by decide) (by decide)
  have A0 := ne_zero_of_algHom φ0 nA0
  have A1 := ne_zero_of_algHom φ0 nA1
  have A2 := ne_zero_of_algHom φA nA2
  have A3 := ne_zero_of_algHom φA nA3
  have hP : ∀ (φ : MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 11) K) (ℓ : Fin 4),
      φ (X 1 - X 2) = 0 → φ (C (mobDet m)) = C (mobDet m) →
      φ (aeval (k3bF ℓ) (pderiv 7 R)) ≠ 0 → k3bP R w m ℓ ≠ 0 := by
    intro φ ℓ e1 e2 hn
    refine ne_zero_of_algHom φ ?_
    rw [k3bP, map_sub, map_mul, map_mul, map_mul, e1, e2, mul_zero, zero_mul, sub_zero]
    exact mul_ne_zero (by rwa [Ne, C_eq_zero]) hn
  have P1 := hP φ0 1 (by simp [hφ0]) (by simp [hφ0]) nA1
  have P2 := hP φA 2 (by simp [hφA]) (by simp [hφA]) nA2
  have P3 := hP φA 3 (by simp [hφA]) (by simp [hφA]) nA3
  have S0 : aeval (![X 0, X 5, X 6, X 6, X 0, X 0, X 0, X 7] : Fin 8 → MvPolynomial (Fin 11) K)
      (pderiv 7 Q4) ≠ 0 :=
    aeval_k3l4s_ne_zero (Or.inr rfl) h4 dk2 rfl ![0, 5, 6, 1, 2, 3, 4, 7] (by decide) rfl rfl rfl
  have S1 : aeval (![X 0, X 5, X 8, X 8, X 0, X 0, X 0, X 7] : Fin 8 → MvPolynomial (Fin 11) K)
      (pderiv 7 Q4) ≠ 0 :=
    aeval_k3l4s_ne_zero (Or.inr rfl) h4 dk2 rfl ![0, 5, 8, 1, 2, 3, 4, 7] (by decide) rfl rfl rfl
  have hP1 := mul_ne_zero (mul_ne_zero (mul_ne_zero A0 A1) A2) A3
  have hP2 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hP1 P1) P2) P3) S0) S1
  have hP3 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hP2 (gam11_ne_zero hm 1))
    (gam11_ne_zero hm 2)) (gam11_ne_zero hm 6)) (gam11_ne_zero hm 8)
  have hPP := mul_ne_zero hP3 (mul_ne_zero (X11_ne (K := K) (a := 6) (b := 8) (by decide))
    (X11_ne (K := K) (a := 1) (b := 2) (by decide)))
  obtain ⟨y, hy⟩ := exists_eval_ne_zero_iff.mpr hPP
  simp only [map_mul, mul_ne_zero_iff] at hy
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨y0, y1⟩, y2⟩, y3⟩, p1⟩, p2⟩, p3⟩, yS0⟩, yS1⟩, g1⟩, g2⟩, g6⟩, g8⟩, d68, d12⟩ := hy
  simp only [map_add, map_sub, map_mul, eval_C, eval_X, ne_eq, sub_eq_zero] at g1 g2 g6 g8 d68 d12
  refine ⟨y, fun ℓ ↦ ?_, p1, p2, p3, yS0, yS1, g1, g2, g6, g8, d68, d12⟩
  fin_cases ℓ
  · exact y0
  · exact y1
  · exact y2
  · exact y3

/-- **Plane `X₃ = X₂` configuration (`K3L4CfgB`).** -/
theorem k3l4CfgB : K3L4CfgB (K := K) := by
  intro hinf R Q4 Q5 w m hG d5 d45 dk2
  obtain ⟨hR, hga, hF, hmd, hm, hw, hW⟩ := hG
  rw [oth_three] at hW
  obtain ⟨y, hA, hP1, hP2, hP3, hS0, hS1, g1, g2, g6, g8, d68, d12⟩ :=
    k3l4B_point (w := w) hF hmd hm d5 d45 dk2
  set z : Fin 11 → K := fun k ↦ y (k3bκ k) with hz
  set I := initialOfCoords z with hI
  have hsl : ∀ ℓ, slope (evalP R) (I.lowerFace ℓ) = eval y (aeval (k3bF ℓ) (pderiv 7 R)) := by
    intro ℓ
    rw [slope_evalP_eq' hR _ (y 7), hI, hz, k3b_lowerFace, eval_aeval11]
  have hl : ∀ ℓ, slope (evalP R) (I.lowerFace ℓ) ≠ 0 := fun ℓ ↦ by rw [hsl]; exact hA ℓ
  have hw7 : (7 : Fin 8) ∉ w.vars := fun h ↦ by
    have := hw.1 h; simp at this
  have hwv : ∀ ℓ, eval (update (I.lowerFace ℓ) 7 0) w = eval y (aeval (k3bF ℓ) w) := by
    intro ℓ
    rw [eval_aeval11, ← k3b_lowerFace]
    exact eval_congr_vars8 fun i hi ↦ by
      have : i ≠ 7 := fun e ↦ hw7 (e ▸ hi)
      rw [update_of_ne this, update_of_ne this]
  have t0 : solve (evalP R) (I.lowerFace 0) = psiV m (y 1) :=
    solve_eq_psiV_of_wform hR hW (by decide) (by decide) (by decide) _ (Or.inl rfl) (hl 0) g1
  have key : ∀ ℓ : Fin 4, ℓ ≠ 0 → (I.lowerFace ℓ) 1 = y 1 → (I.lowerFace ℓ) 2 = y 1 →
      (I.lowerFace ℓ) 3 = y 2 → eval y (k3bP R w m ℓ) ≠ 0 →
      solve (evalP R) (I.lowerFace ℓ) - psiV m (y 1) ≠ 0 := by
    intro ℓ _ f1 f2 f3 hPl h0
    have r := wform_solve_rel hR hW (by decide) (by decide) (by decide) _ (hl ℓ)
    rw [hwv, f1, f2, f3] at r
    have e := top_sub_psiV g2 g1 r
    rw [h0, mul_zero] at e
    apply hPl
    simp only [k3bP, map_sub, map_mul, eval_C, eval_X, g11, map_add]
    rw [← hsl]
    have : (y 1 - y 2) * (mobDet m * slope (evalP R) (I.lowerFace ℓ) - (m 0 + m 1 * y 1) *
        (y 1 - y 2) * eval y (aeval (k3bF ℓ) w)) = 0 := by linear_combination -e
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
  have hU0 : slope (evalP R) (I.upperFace (evalP R) 0) ≠ 0 := by
    rw [slope_evalP_eq' hR _ (y 7), eval_pderiv_seven_fam hF]
    have q4 := hQv _ (h4.pderiv 7) (update (I.upperFace (evalP R) 0) 7 (y 7))
      ![X 0, X 5, X 6, X 6, X 0, X 0, X 0, X 7]
      (by simp [hz, hI, k3bκ, Initial.upperFace, Initial.faceUpper₁, face, initialOfCoords, update])
      (by simp [hz, hI, k3bκ, Initial.upperFace, Initial.faceUpper₁, face, initialOfCoords, update])
      (by simp [hz, hI, k3bκ, Initial.upperFace, Initial.faceUpper₁, face, initialOfCoords, update])
      (by simp)
    rw [q4]
    have u4 : update (I.upperFace (evalP R) 0) 7 (y 7) 4 = psiV m (y 1) := t0
    have u0 : update (I.upperFace (evalP R) 0) 7 (y 7) 0 = y 1 := rfl
    have u5 : update (I.upperFace (evalP R) 0) 7 (y 7) 5 = solve (evalP R) (I.lowerFace 1) := rfl
    have u6 : update (I.upperFace (evalP R) 0) 7 (y 7) 6 = solve (evalP R) (I.lowerFace 2) := rfl
    rw [u4, u0, u5, u6, n_eq_gam_mul g1, n_eq_gam_mul g1, sub_self, mul_zero, mul_zero, mul_zero, add_zero]
    exact mul_ne_zero hS0 (mul_ne_zero (fun h ↦ n2 (by linear_combination -h)) (mul_ne_zero g1 n1))
  have hU1 : slope (evalP R) (I.upperFace (evalP R) 1) ≠ 0 := by
    rw [slope_evalP_eq' hR _ (y 7), eval_pderiv_seven_fam hF]
    have q4 := hQv _ (h4.pderiv 7) (update (I.upperFace (evalP R) 1) 7 (y 7))
      ![X 0, X 5, X 8, X 8, X 0, X 0, X 0, X 7]
      (by simp [hz, hI, k3bκ, Initial.upperFace, Initial.faceUpper₂, face, initialOfCoords, update])
      (by simp [hz, hI, k3bκ, Initial.upperFace, Initial.faceUpper₂, face, initialOfCoords, update])
      (by simp [hz, hI, k3bκ, Initial.upperFace, Initial.faceUpper₂, face, initialOfCoords, update])
      (by simp)
    rw [q4]
    have u4 : update (I.upperFace (evalP R) 1) 7 (y 7) 4 = psiV m (y 1) := t0
    have u0 : update (I.upperFace (evalP R) 1) 7 (y 7) 0 = y 1 := rfl
    have u5 : update (I.upperFace (evalP R) 1) 7 (y 7) 5 = solve (evalP R) (I.lowerFace 1) := rfl
    have u6 : update (I.upperFace (evalP R) 1) 7 (y 7) 6 = solve (evalP R) (I.lowerFace 3) := rfl
    rw [u4, u0, u5, u6, n_eq_gam_mul g1, n_eq_gam_mul g1, sub_self, mul_zero, mul_zero, mul_zero, add_zero]
    exact mul_ne_zero hS1 (mul_ne_zero (fun h ↦ n3 (by linear_combination -h)) (mul_ne_zero g1 n1))
  exact false_of_two_upper hR hga hmd hW (by decide) (by decide) (by decide) z 0 1 hl hU0 hU1
    (Or.inr rfl) (Or.inr rfl) g6 g8 d68

/-! ## Assembly: `FamCfgV3L4` and `Prop87_3` -/

/-- **Closes `FamCfgV3L4`.** -/
theorem famCfgV3L4 : FamCfgV3L4 (K := K) :=
  famCfgV3L4_of k3l4CfgA k3l4CfgB

/-- **Closes Proposition 87.3 (`Prop87_3`, O2F-86s).** -/
theorem prop87_3_closed [Infinite K] : Prop87_3 (K := K) :=
  prop87_3_of_k3l4 k3l4CfgA k3l4CfgB

end

end IntegrableSystems.CubeType.O2ConjS1
