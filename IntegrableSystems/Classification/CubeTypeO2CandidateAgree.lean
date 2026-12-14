module

public import IntegrableSystems.Classification.CubeTypeO2Thm5ParamRigCore
import IntegrableSystems.Classification.CubeTypeO2ListPoleRichCore

/-! Consistency for the four pair candidates, independent of whole-list soundness. -/

@[expose] public section
namespace IntegrableSystems.CubeType.O2CandidateAgree
open MvPolynomial O2Thm5Ident O2Thm5Cases O2Thm5ParamRig QuarticBinomials
noncomputable section
variable {K : Type*} [Field K]

/-- Nonzero scaling preserves generic agreement. -/
theorem genericAgree_C_mul {R : MvPolynomial (Fin 8) K} {c : K} (hc : c ≠ 0) :
    GenericAgree (evalP (C c * R)) ↔ GenericAgree (evalP R) := by
  have e : evalP (C c * R) = fun f ↦ c * evalP R f := by funext f; simp [evalP]
  rw [e]
  exact Symmetry.genericAgree_smul_iff hc _

/-- Narrow family soundness: affine, Miwa, and edge only. -/
theorem genericAgree_of_u0Family [Infinite K] {k : U0Kind} {R : MvPolynomial (Fin 8) K}
    (h : U0Family k R) : GenericAgree (evalP R) := by
  have hMA := h.polyMA
  cases k with
  | affine =>
    obtain ⟨hd, hr, hb⟩ := h
    let β : Fin 8 → K := fun i ↦ R.coeff (Finsupp.single i 1)
    have eR : R = C (R.coeff 0) + linPoly β := eq_C_add_sum_of_totalDegree_le_one hd
    have e : evalP R = fun f ↦ R.coeff 0 + linear β f := by
      funext f
      have hl := congrFun (evalP_linPoly (K := K) β) f
      simp only [evalP] at hl ⊢
      conv_lhs => rw [eR]
      rw [map_add, eval_C, hl]
    rw [e]
    exact (genericAgree_affineLinear_iff _ β).mpr ⟨hb 7, hr⟩
  | miwa =>
    obtain ⟨t, a, b, ha, hb, rfl⟩ := h
    rw [genericAgree_u0Transl_iff ((polyMA_u0Transl_iff _ _).mp hMA)]
    have e : evalP (u0MiwaPoly a b) = miwa a b (-b) b := by
      funext f
      simp only [evalP, u0MiwaPoly, miwa, map_add, map_sub, map_mul, eval_C, eval_X]
      ring
    rw [e]
    exact miwa_genericAgree_of_bkp a b ha
  | edge =>
    obtain ⟨c, a, b, d, hc, ha, hb, rfl⟩ := h
    exact (genericAgree_C_mul hc).mpr (u0EdgeQuad_genericAgree a b d ha hb)

/-- A witnessed common pullback transports the given family's consistency. -/
theorem genericAgree_cubePull [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hMA : PolyMA R) (hG : GenericAgree (evalP R)) (hpr : MixedTwistedPole.PoleRich (evalP R))
    {g : K × K × K × K} (hg : gdet g ≠ 0) :
    GenericAgree (evalP (cubePull R (fun _ ↦ g))) :=
  (genericAgree_iff_of_u0DeclEquiv (MixedTwistedPole.declared_cubePull_of_poleRich hMA hpr hg).1).mp hG

/-- The odd candidate is a common pullback of an agreeing binomial, or is linear. -/
theorem genericAgree_oddP' [Infinite K] [CharZero K] {cZ : Fin 8 → ℤ} {i : Fin 35}
    (hi : i ∈ agreeingIndices) (hs : SignOf cZ i) {p q r : ℤ} (hp : p * p = 1) (hq : q * q = 1)
    (hr : r * r = 1) (hc : cZ = ![p * q * r, q * r, p * r, p * q, r, q, p, 1]) (σ : K) :
    GenericAgree (evalP (oddP cZ σ)) := by
  by_cases hσ : σ = 0
  · subst hσ
    rw [oddP_zero, linP_eq_u0AffPoly hp hq hr hc]
    have h1 : ∀ z : ℤ, z * z = 1 → (z : K) ≠ 0 := by
      intro z hz h
      have he := congrArg (Int.cast : ℤ → K) hz
      push_cast at he
      rw [h, zero_mul] at he
      exact zero_ne_one he
    exact genericAgree_of_u0Family (k := .affine) (u0Family_affine_iff.mpr
      ⟨_, _, _, _, 0, mul_ne_zero (mul_ne_zero (h1 p hp) (h1 q hq)) (h1 r hr),
        h1 p hp, h1 q hq, h1 r hr, rfl⟩)
  · have h2σ : (2 : K) * σ ≠ 0 := mul_ne_zero two_ne_zero hσ
    have hg : gdet (σ, (1 : K), -σ, 1) ≠ 0 := by
      simp only [gdet]; intro h; apply h2σ; linear_combination h
    have hG := genericAgree_cubePull (polyMA_binomialPoly i (1 : K))
      ((genericAgree_binomialPoly_iff i one_ne_zero).mpr hi)
      (O2ListPoleRich.poleRich_binomialPoly hi one_ne_zero) hg
    rw [← two_mul_oddP_eq_cubePull hs σ] at hG
    exact (genericAgree_C_mul h2σ).mp hG

/-- The linear Segre candidate has rank-one coefficients. -/
theorem genericAgree_candP_zero [Infinite K] {p q r : K} (hp : p ≠ 0) (hq : q ≠ 0)
    (hr : r ≠ 0) (q' : K) : GenericAgree (evalP (candP (segreVec p q r) 0 q')) := by
  rw [candP_zero_eq hp hq hr]
  exact genericAgree_of_u0Family (k := .affine) (u0Family_affine_iff.mpr
    ⟨_, _, _, _, 0, mul_ne_zero (mul_ne_zero hp hq) hr,
      inv_ne_zero hp, inv_ne_zero hq, inv_ne_zero hr, rfl⟩)
end
end IntegrableSystems.CubeType.O2CandidateAgree
