module

public import IntegrableSystems.Classification.CubeTypeO2Thm5Ident

/-! Shared candidate identities; no single-rule classification kernels. -/

@[expose] public section

namespace IntegrableSystems.CubeType
open MvPolynomial Finset O2Thm5Ident O2Thm5Family O2Thm5Cases
noncomputable section
variable {K : Type*} [Field K]

namespace O2Thm5CaseD
theorem eval_quadCand (a b : K) (x : Fin 8 → K) :
    MvPolynomial.eval x (linP cZd + C a * miwaP + C b * rP) = ∑ v, (cZd v : K) * x v +
      (b * (x 0 * x 5 + x 2 * x 7 - x 1 * x 3 - x 4 * x 6) +
        a * (x 0 * x 7 - x 1 * x 6 + x 2 * x 5 - x 3 * x 4)) := by
  simp [eval_linP, miwaP, rP]
  ring

theorem signOf_cZd : SignOf cZd 7 := by decide
end O2Thm5CaseD

namespace O2Thm5CaseE
/-- The first jet at the checkerboard. -/
def cZe : Fin 8 → ℤ := ![-1, 1, 1, 1, -1, -1, -1, 1]

/-- `Q_e(−1) = (−X₀ + X₂)(X₇ − X₅) − (−X₁ + X₄)(−X₃ + X₆)`. -/
def qeM : MvPolynomial (Fin 8) K :=
  -(X 0 * X 7) + X 0 * X 5 + X 2 * X 7 - X 2 * X 5 - X 1 * X 3 + X 1 * X 6 + X 3 * X 4 - X 4 * X 6

theorem linP_cZe : (linP cZe : MvPolynomial (Fin 8) K) =
    -X 0 + X 1 + X 2 + X 3 - X 4 - X 5 - X 6 + X 7 := by
  simp [linP, cZe, Fin.sum_univ_eight]; ring

theorem edgeCandE_eq {b : K} (hb : b ≠ 0) :
    linP cZe + C b * qeM = C b * u0EdgeQuad (-1) 1 (1 / b) := by
  have h : (C b : MvPolynomial (Fin 8) K) * C (1 / b) = 1 := by
    rw [← C_mul, mul_one_div_cancel hb, C_1]
  rw [linP_cZe]
  simp only [qeM, u0EdgeQuad, C_1, one_mul, map_neg]
  linear_combination (-(-X 0 + X 1 + X 2 + X 3 - X 4 - X 5 - X 6 + X 7)) * h

theorem totalDegree_edgeCandE (b : K) :
    (linP cZe + C b * qeM : MvPolynomial (Fin 8) K).totalDegree ≤ 3 := by
  have hX : ∀ i, (X i : MvPolynomial (Fin 8) K).totalDegree ≤ 2 := fun i ↦ by
    rw [totalDegree_X]; norm_num
  have hXX : ∀ i j, (X i * X j : MvPolynomial (Fin 8) K).totalDegree ≤ 2 := fun i j ↦
    (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])
  have hadd : ∀ p q : MvPolynomial (Fin 8) K, p.totalDegree ≤ 2 → q.totalDegree ≤ 2 →
      (p + q).totalDegree ≤ 2 := fun p q hp hq ↦ (totalDegree_add _ _).trans (max_le hp hq)
  have hsub : ∀ p q : MvPolynomial (Fin 8) K, p.totalDegree ≤ 2 → q.totalDegree ≤ 2 →
      (p - q).totalDegree ≤ 2 := fun p q hp hq ↦ (totalDegree_sub _ _).trans (max_le hp hq)
  have hneg : ∀ p : MvPolynomial (Fin 8) K, p.totalDegree ≤ 2 → (-p).totalDegree ≤ 2 :=
    fun p hp ↦ by rw [totalDegree_neg]; exact hp
  refine le_trans ?_ (by norm_num : 2 ≤ 3)
  rw [linP_cZe]
  refine hadd _ _ ?_ ?_
  · exact hadd _ _ (hsub _ _ (hsub _ _ (hsub _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hneg _ (hX _))
      (hX _)) (hX _)) (hX _)) (hX _)) (hX _)) (hX _)) (hX _)
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    simp only [qeM]
    exact hsub _ _ (hadd _ _ (hadd _ _ (hsub _ _ (hsub _ _ (hadd _ _ (hadd _ _ (hneg _ (hXX _ _))
      (hXX _ _)) (hXX _ _)) (hXX _ _)) (hXX _ _)) (hXX _ _)) (hXX _ _)) (hXX _ _)

theorem signOf_cZe : SignOf cZe 15 := by decide

end O2Thm5CaseE
end
end IntegrableSystems.CubeType
