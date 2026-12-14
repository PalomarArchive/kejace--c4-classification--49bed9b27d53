module

public import IntegrableSystems.Classification.CubeTypeO2ResidualD2MovingSetup
public import IntegrableSystems.Classification.CubeTypeO2ResidualWeightedCube

/-!
# Formal derivations, Taylor calculus, and moving-exit derivatives

Part 1 of `CubeTypeO2ResidualD2Realization`. Defines formal level derivatives and Taylor
extraction, then derives the moving-exit package.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ResidualD2Realization

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2Thm5Statement
open IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2ConjS
open IntegrableSystems.CubeType.O2ConjS2
open IntegrableSystems.CubeType.O2ConjSInfra
open IntegrableSystems.CubeType.O2Residual
open IntegrableSystems.CubeType.O2ResidualFactors
open IntegrableSystems.CubeType.O2ResidualFrame
open IntegrableSystems.CubeType.O2ResidualPivot
open IntegrableSystems.CubeType.O2ResidualWeightedDivisor
open IntegrableSystems.CubeType.O2ResidualWeightedCube
open IntegrableSystems.CubeType.O2ResidualD1Reduction
open IntegrableSystems.CubeType.O2ResidualD1DirectBridge
open IntegrableSystems.CubeType.O2ResidualD2Moving

-- Shared implementation lemmas live here so that later parts can reuse them.
namespace Internal
end Internal

open Internal

noncomputable section

/-- Transparent `Fin 7 → Fin 6` base-coordinate projection, definitionally equal to
`O2ResidualD2Moving.drop0`. -/
abbrev drop0 {L : Type*} [CommSemiring L] : MvPolynomial (Fin 7) L →ₐ[L] MvPolynomial (Fin 6) L :=
  aeval (Fin.cases (0 : MvPolynomial (Fin 6) L) X)

/-! ## Section 1: Formal derivations on `LevelField K` and `coefficientShift` Taylor calculus -/

section LevelDeriv

variable {K : Type*} [Field K]

private theorem emb_nzd_ne_zero (s : nonZeroDivisors (MvPolynomial (Fin 3) K)) :
    algebraMap (MvPolynomial (Fin 3) K) (LevelField K) (s : MvPolynomial (Fin 3) K) ≠ 0 := by
  intro h0
  exact mem_nonZeroDivisors_iff_ne_zero.mp s.2
    (IsFractionRing.injective (MvPolynomial (Fin 3) K) (LevelField K) (h0.trans (map_zero _).symm))

/-- Formal partial derivative `∂/∂(X k)` extended from `MvPolynomial (Fin 3) K` to
`LevelField K = FractionRing (MvPolynomial (Fin 3) K)` via the quotient rule. -/
def levelDeriv (k : Fin 3) (z : LevelField K) : LevelField K :=
  Localization.liftOn z
    (fun r s =>
      (algebraMap (MvPolynomial (Fin 3) K) (LevelField K) (pderiv k r) *
        algebraMap (MvPolynomial (Fin 3) K) (LevelField K) (s : MvPolynomial (Fin 3) K) -
      algebraMap (MvPolynomial (Fin 3) K) (LevelField K) r *
        algebraMap (MvPolynomial (Fin 3) K) (LevelField K) (pderiv k (s : MvPolynomial (Fin 3) K))) /
      (algebraMap (MvPolynomial (Fin 3) K) (LevelField K) (s : MvPolynomial (Fin 3) K)) ^ 2)
    (by
      intro r₁ r₂ s₁ s₂ hrel
      set emb := algebraMap (MvPolynomial (Fin 3) K) (LevelField K)
      have hne1 : emb (s₁ : MvPolynomial (Fin 3) K) ≠ 0 := emb_nzd_ne_zero s₁
      have hne2 : emb (s₂ : MvPolynomial (Fin 3) K) ≠ 0 := emb_nzd_ne_zero s₂
      have heq : r₁ * (s₂ : MvPolynomial (Fin 3) K) = r₂ * (s₁ : MvPolynomial (Fin 3) K) := by
        obtain ⟨c, hc⟩ := Localization.r_iff_exists.mp hrel
        have hc0 : (c : MvPolynomial (Fin 3) K) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp c.2
        have : (c : MvPolynomial (Fin 3) K) * (r₁ * (s₂ : MvPolynomial (Fin 3) K)) =
            (c : MvPolynomial (Fin 3) K) * (r₂ * (s₁ : MvPolynomial (Fin 3) K)) := by
          linear_combination hc
        exact mul_left_cancel₀ hc0 this
      have hpd := congrArg (pderiv k) heq
      simp only [Derivation.leibniz, smul_eq_mul] at hpd
      have heqL := congrArg emb heq
      have hpdL := congrArg emb hpd
      simp only [map_add, map_mul] at heqL hpdL
      rw [div_eq_div_iff (pow_ne_zero 2 hne1) (pow_ne_zero 2 hne2)]
      linear_combination
        emb (s₁ : MvPolynomial (Fin 3) K) * emb (s₂ : MvPolynomial (Fin 3) K) * hpdL -
        emb (pderiv k (s₁ : MvPolynomial (Fin 3) K)) * emb (s₂ : MvPolynomial (Fin 3) K) * heqL -
        emb (pderiv k (s₂ : MvPolynomial (Fin 3) K)) * emb (s₁ : MvPolynomial (Fin 3) K) * heqL)

theorem levelDeriv_emb (k : Fin 3) (P : MvPolynomial (Fin 3) K) :
    levelDeriv k (algebraMap (MvPolynomial (Fin 3) K) (LevelField K) P) =
      algebraMap (MvPolynomial (Fin 3) K) (LevelField K) (pderiv k P) := by
  change levelDeriv k (Localization.mk P 1) = _
  simp only [levelDeriv, Localization.liftOn_mk, OneMemClass.coe_one, map_one, pderiv_one,
    map_zero, mul_one, mul_zero, sub_zero, one_pow, div_one]

theorem levelDeriv_zero (k : Fin 3) : levelDeriv k (0 : LevelField K) = 0 := by
  rw [show (0 : LevelField K) = algebraMap (MvPolynomial (Fin 3) K) (LevelField K) 0 from (map_zero _).symm,
    levelDeriv_emb, map_zero, map_zero]

theorem levelDeriv_one (k : Fin 3) : levelDeriv k (1 : LevelField K) = 0 := by
  rw [show (1 : LevelField K) = algebraMap (MvPolynomial (Fin 3) K) (LevelField K) 1 from (map_one _).symm,
    levelDeriv_emb, pderiv_one, map_zero]

theorem levelDeriv_algebraMap (k : Fin 3) (c : K) :
    levelDeriv k (algebraMap K (LevelField K) c) = 0 := by
  have h : algebraMap K (LevelField K) c =
      algebraMap (MvPolynomial (Fin 3) K) (LevelField K) (C c) := rfl
  rw [h, levelDeriv_emb, pderiv_C, map_zero]

theorem levelDeriv_add (k : Fin 3) (a b : LevelField K) :
    levelDeriv k (a + b) = levelDeriv k a + levelDeriv k b := by
  refine Localization.induction_on₂ a b fun ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ => ?_
  rw [Localization.add_mk]
  simp only [levelDeriv, Localization.liftOn_mk, Submonoid.coe_mul, map_add, map_mul,
    Derivation.leibniz, smul_eq_mul]
  have hne1 : algebraMap (MvPolynomial (Fin 3) K) (LevelField K) (s₁ : MvPolynomial (Fin 3) K) ≠ 0 :=
    emb_nzd_ne_zero s₁
  have hne2 : algebraMap (MvPolynomial (Fin 3) K) (LevelField K) (s₂ : MvPolynomial (Fin 3) K) ≠ 0 :=
    emb_nzd_ne_zero s₂
  field_simp [hne1, hne2]
  ring

theorem levelDeriv_neg (k : Fin 3) (a : LevelField K) :
    levelDeriv k (-a) = -levelDeriv k a := by
  have h := levelDeriv_add k a (-a)
  rw [add_neg_cancel, levelDeriv_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem levelDeriv_sub (k : Fin 3) (a b : LevelField K) :
    levelDeriv k (a - b) = levelDeriv k a - levelDeriv k b := by
  rw [sub_eq_add_neg, levelDeriv_add, levelDeriv_neg, sub_eq_add_neg]

theorem levelDeriv_mul (k : Fin 3) (a b : LevelField K) :
    levelDeriv k (a * b) = levelDeriv k a * b + a * levelDeriv k b := by
  refine Localization.induction_on₂ a b fun ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ => ?_
  rw [Localization.mk_mul]
  simp only [levelDeriv, Localization.liftOn_mk, Submonoid.coe_mul, map_add, map_mul,
    Derivation.leibniz, smul_eq_mul]
  have hne1 : algebraMap (MvPolynomial (Fin 3) K) (LevelField K) (s₁ : MvPolynomial (Fin 3) K) ≠ 0 :=
    emb_nzd_ne_zero s₁
  have hne2 : algebraMap (MvPolynomial (Fin 3) K) (LevelField K) (s₂ : MvPolynomial (Fin 3) K) ≠ 0 :=
    emb_nzd_ne_zero s₂
  have hmk : ∀ (r : MvPolynomial (Fin 3) K) (s : nonZeroDivisors (MvPolynomial (Fin 3) K)),
      Localization.mk r s =
        algebraMap (MvPolynomial (Fin 3) K) (LevelField K) r /
          algebraMap (MvPolynomial (Fin 3) K) (LevelField K) (s : MvPolynomial (Fin 3) K) := by
    intro r s
    have hs : algebraMap (MvPolynomial (Fin 3) K) (LevelField K) (s : MvPolynomial (Fin 3) K) ≠ 0 :=
      emb_nzd_ne_zero s
    refine (eq_div_iff hs).mpr ?_
    change Localization.mk r s * Localization.mk (s : MvPolynomial (Fin 3) K) 1 = Localization.mk r 1
    rw [Localization.mk_mul, mul_one, Localization.mk_eq_mk_iff]
    refine Localization.r_iff_exists.mpr ⟨1, ?_⟩
    simp [mul_comm]
  rw [hmk r₁ s₁, hmk r₂ s₂]
  field_simp [hne1, hne2]
  ring

theorem levelDeriv_div (k : Fin 3) (a b : LevelField K) (hb : b ≠ 0) :
    levelDeriv k (a / b) = (levelDeriv k a * b - a * levelDeriv k b) / b ^ 2 := by
  have h := levelDeriv_mul k (a / b) b
  rw [div_mul_cancel₀ a hb] at h
  have h1 : levelDeriv k (a / b) * b ^ 2 = levelDeriv k a * b - a * levelDeriv k b := by
    have h2 : levelDeriv k (a / b) * b = levelDeriv k a - (a / b) * levelDeriv k b := by
      linear_combination -h
    have h3 : levelDeriv k (a / b) * b * b = (levelDeriv k a - (a / b) * levelDeriv k b) * b :=
      congrArg (· * b) h2
    rw [sub_mul, show a / b * levelDeriv k b * b = a / b * b * levelDeriv k b by ring,
      div_mul_cancel₀ _ hb] at h3
    linear_combination h3
  exact (eq_div_iff (pow_ne_zero 2 hb)).mpr h1

/-- Chain rule for `levelDeriv` composed with `MvPolynomial.aeval`. -/
theorem levelDeriv_aeval {m : ℕ} (k : Fin 3) (f : Fin m → LevelField K)
    (P : MvPolynomial (Fin m) K) :
    levelDeriv k (aeval f P) = ∑ i : Fin m, levelDeriv k (f i) * aeval f (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C, levelDeriv_algebraMap, pderiv_C, map_zero, mul_zero, Finset.sum_const_zero]
  | add p q hp hq =>
    simp only [map_add, levelDeriv_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, levelDeriv_mul, hp, Derivation.leibniz, smul_eq_mul,
      map_add, Finset.sum_mul]
    have hX : ∀ i : Fin m, aeval f (pderiv i (X j : MvPolynomial (Fin m) K)) =
        if i = j then (1 : LevelField K) else 0 := fun i => by
      rw [pderiv_X]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    simp_rw [hX, mul_ite, mul_one, mul_zero, mul_add, mul_ite, mul_zero]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [add_comm]
    refine congrArg₂ (· + ·) (mul_comm _ _) (Finset.sum_congr rfl fun i _ => by ring)

theorem levelDeriv_X_emb (k j : Fin 3) :
    levelDeriv k (algebraMap (MvPolynomial (Fin 3) K) (LevelField K) (X j)) =
      if k = j then 1 else 0 := by
  rw [levelDeriv_emb, pderiv_X]
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [hkj]

end LevelDeriv

/-! ### `coefficientShift` Taylor calculus -/

section TaylorCalculus

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem pderiv_coefficientShift (z : Fin 7 → L) (i : Fin 7) (P : MvPolynomial (Fin 7) K) :
    pderiv i (coefficientShift z P) = coefficientShift z (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hC : coefficientShift z (C c : MvPolynomial (Fin 7) K) = C (algebraMap K L c) := by
      simp [coefficientShift, shiftHom]
    rw [hC, pderiv_C, pderiv_C, map_zero]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp, map_add]
    have hX : coefficientShift z (X j : MvPolynomial (Fin 7) K) = X j + C (z j) := by
      simp [coefficientShift, shiftHom]
    have hpX : pderiv i (X j + C (z j) : MvPolynomial (Fin 7) L) =
        if i = j then 1 else 0 := by
      rw [map_add, pderiv_C, add_zero, pderiv_X]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    have hpXK : coefficientShift z (pderiv i (X j : MvPolynomial (Fin 7) K)) =
        if i = j then 1 else 0 := by
      rw [pderiv_X]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hX, hpX, hpXK]

theorem eval_zero_coefficientShift (z : Fin 7 → L) (P : MvPolynomial (Fin 7) K) :
    MvPolynomial.eval (0 : Fin 7 → L) (coefficientShift z P) = aeval z P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp [coefficientShift, shiftHom]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    have hX : coefficientShift z (X j : MvPolynomial (Fin 7) K) = X j + C (z j) := by
      simp [coefficientShift, shiftHom]
    rw [map_mul, map_mul, map_mul, hX, hp, map_add, eval_X, eval_C, aeval_X]
    simp

theorem degreeOf_coefficientShift_zero (z : Fin 7 → L) (i : Fin 7) (Q : MvPolynomial (Fin 7) K)
    (hQ : Q.degreeOf i = 0) : (coefficientShift z Q).degreeOf i = 0 := by
  rw [Q.as_sum, map_sum]
  apply Nat.eq_zero_of_le_zero
  refine le_trans (degreeOf_sum_le _ _ _) (Finset.sup_le fun m hm => ?_)
  have hmi : m i = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support i hm).trans (le_of_eq hQ))
  rw [monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
  have hC : coefficientShift z (C (Q.coeff m) : MvPolynomial (Fin 7) K) = C (algebraMap K L (Q.coeff m)) := by
    simp [coefficientShift, shiftHom]
  rw [hC]
  refine le_trans (degreeOf_mul_le _ _ _) ?_
  rw [degreeOf_C, zero_add]
  have hprod : ∀ S : Finset (Fin 7),
      (∏ j ∈ S, coefficientShift z ((X j : MvPolynomial (Fin 7) K) ^ m j)).degreeOf i = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      apply Nat.eq_zero_of_le_zero
      refine le_trans (degreeOf_mul_le _ _ _) ?_
      rw [ih, add_zero, map_pow]
      have hXa : coefficientShift z (X a : MvPolynomial (Fin 7) K) = X a + C (z a) := by
        simp [coefficientShift, shiftHom]
      rw [hXa]
      by_cases hai : a = i
      · subst hai; rw [hmi, pow_zero, degreeOf_one]
      · refine le_trans (degreeOf_pow_le _ _ _) ?_
        have h1 : (X a + C (z a) : MvPolynomial (Fin 7) L).degreeOf i = 0 := by
          apply Nat.eq_zero_of_le_zero
          refine le_trans (degreeOf_add_le _ _ _) (max_le ?_ (by simp))
          rw [degreeOf_X, ite_eq_right (Ne.symm hai)]
        rw [h1, mul_zero]
  exact le_of_eq (hprod Finset.univ)

theorem degreeOf_coefficientShift_le (z : Fin 7 → L) (P : MvPolynomial (Fin 7) K)
    (hP : ∀ j : Fin 7, P.degreeOf j ≤ 1) (i : Fin 7) :
    (coefficientShift z P).degreeOf i ≤ 1 := by
  obtain ⟨hdec, hA, hB⟩ := affine_decomp_var i (hP i)
  rw [hdec, map_add, map_mul]
  have hX : coefficientShift z (X i : MvPolynomial (Fin 7) K) = X i + C (z i) := by
    simp [coefficientShift, shiftHom]
  rw [hX]
  refine le_trans (degreeOf_add_le _ _ _) (max_le ?_ (by rw [degreeOf_coefficientShift_zero z i _ hB]; exact Nat.zero_le 1))
  refine le_trans (degreeOf_mul_le _ _ _) ?_
  rw [degreeOf_coefficientShift_zero z i _ hA, add_zero]
  refine le_trans (degreeOf_add_le _ _ _) (max_le ?_ (by simp))
  rw [degreeOf_X]; simp

theorem degreeOf_homogeneousComponent_le {n : ℕ} (d : ℕ) (F : MvPolynomial (Fin n) L) (i : Fin n) :
    (homogeneousComponent d F).degreeOf i ≤ F.degreeOf i := by
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm => ?_
  rw [mem_support_iff, coeff_homogeneousComponent] at hm
  split_ifs at hm with hdeg
  · exact le_degreeOf_of_mem_support i (mem_support_iff.mpr hm)
  · exact absurd rfl hm

theorem degreeOf_drop0_le (F : MvPolynomial (Fin 7) L) (i : Fin 6) :
    (drop0 F).degreeOf i ≤ F.degreeOf i.succ := by
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm => ?_
  by_contra hgt; push Not at hgt
  apply (mem_support_iff.mp hm)
  rw [F.as_sum, map_sum, coeff_sum]
  refine Finset.sum_eq_zero fun n hn => ?_
  rw [drop0, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    MvPolynomial.algebraMap_eq]
  by_cases hn0 : n 0 = 0
  · have hprod : (∏ j : Fin 7, Fin.cases (motive := fun _ => MvPolynomial (Fin 6) L) 0 X j ^ n j) =
        monomial (Finsupp.comapDomain Fin.succ n (Fin.succ_injective _).injOn) 1 := by
      rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_succ]
      simp [hn0]
    rw [hprod, coeff_C_mul, coeff_monomial]
    have hne : Finsupp.comapDomain Fin.succ n (Fin.succ_injective _).injOn ≠ m := fun heq => by
      have h1 := congrArg (fun f : Fin 6 →₀ ℕ => f i) heq
      simp only [Finsupp.comapDomain_apply] at h1
      have h2 := le_degreeOf_of_mem_support i.succ hn
      omega
    simp [hne]
  · have hzero : (∏ j : Fin 7, Fin.cases (motive := fun _ => MvPolynomial (Fin 6) L) 0 X j ^ n j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 7)) (by simp [zero_pow hn0])
    rw [hzero, mul_zero]; rfl

theorem pivot7Free_ma {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (i : Fin 7) :
    (pivot7Free R).degreeOf i ≤ 1 := by
  have h1 : pderiv (7 : Fin 8) R = rename Fin.castSucc (pivot7Free R) := by
    have h0 := congrArg (pderiv (7 : Fin 8)) (eq_X7_mul_pivot7Free_add_const7Free hR)
    have hpd_ren : ∀ F : MvPolynomial (Fin 7) K, pderiv (7 : Fin 8) (rename Fin.castSucc F) = 0 :=
      fun F => pderiv_eq_zero_of_notMem_vars fun hm => by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (vars_rename Fin.castSucc F hm)
        exact Fin.castSucc_ne_last j hj
    simpa [Derivation.leibniz, smul_eq_mul, pderiv_X, hpd_ren] using h0
  have hd := degreeOf_rename_of_injective (Fin.castSucc_injective 7) (p := pivot7Free R) i
  rw [← h1] at hd
  have hle : (pderiv (7 : Fin 8) R).degreeOf i.castSucc ≤ R.degreeOf i.castSucc := by
    rw [degreeOf_eq_sup]
    refine Finset.sup_le fun m hm => ?_
    have hne : R.coeff (m + Finsupp.single 7 1) ≠ 0 :=
      left_ne_zero_of_mul (by rwa [← coeff_pderiv, ← mem_support_iff])
    have := le_degreeOf_of_mem_support i.castSucc (mem_support_iff.mpr hne)
    simp only [Finsupp.coe_add, Pi.add_apply] at this; omega
  exact hd.symm.trans_le (hle.trans (hR i.castSucc))

theorem const7Free_ma {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (i : Fin 7) :
    (const7Free R).degreeOf i ≤ 1 := by
  have h1 := eq_X7_mul_pivot7Free_add_const7Free hR
  have hev := congrArg (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0)) h1
  have hB_eq : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0) R =
      rename Fin.castSucc (const7Free R) := by
    rw [hev, map_add, map_mul, aeval_X, update_self, zero_mul, zero_add, aeval_rename,
      rename_eq_aeval]
    congr 2; funext j; simp [update, show j.castSucc ≠ (7 : Fin 8) from Fin.castSucc_ne_last j]
  have hd := degreeOf_rename_of_injective (Fin.castSucc_injective 7) (p := const7Free R) i
  rw [← hB_eq] at hd
  have hle : (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0) R).degreeOf i.castSucc ≤
      R.degreeOf i.castSucc := by
    rw [degreeOf_eq_sup]
    refine Finset.sup_le fun m hm => ?_
    by_contra hlt; push Not at hlt
    apply (mem_support_iff.mp hm)
    rw [R.as_sum, map_sum, coeff_sum]
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    by_cases hn7 : n 7 = 0
    · have hprod : ∏ k : Fin 8, update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0 k ^ n k =
          monomial n 1 := by
        rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        refine Finset.prod_congr rfl fun k _ => ?_
        by_cases hk7 : k = 7
        · subst hk7; simp [hn7]
        · simp [update, hk7]
      rw [hprod, MvPolynomial.algebraMap_eq, coeff_C_mul, coeff_monomial]
      have hne : n ≠ m := fun heq => by subst heq; have := le_degreeOf_of_mem_support i.castSucc hn; omega
      simp [hne]
    · have hzero : ∏ k : Fin 8, update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0 k ^ n k = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ 7) (by simp [update, zero_pow hn7])
      rw [hzero, mul_zero]; rfl
  exact hd.symm.trans_le (hle.trans (hR i.castSucc))

theorem eval_zero_eq_coeff_zero {n : ℕ} (F : MvPolynomial (Fin n) L) :
    MvPolynomial.eval (0 : Fin n → L) F = F.coeff 0 := by
  rw [F.as_sum, map_sum, Finset.sum_eq_single 0]
  · simp
  · intro m _ hm0
    have hex : ∃ i, m i ≠ 0 := by
      by_contra h; push Not at h; exact hm0 (Finsupp.ext h)
    obtain ⟨i, hi⟩ := hex
    rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi]), mul_zero]
  · intro h0
    rw [mem_support_iff, not_not] at h0
    rw [h0, map_zero, map_zero]

theorem Internal.finsupp_degree_eq_sum {n : ℕ} (m : Fin n →₀ ℕ) :
    m.degree = ∑ i : Fin n, m i := by
  change ∑ i ∈ m.support, m i = ∑ i : Fin n, m i
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi

theorem homogeneousComponent_zero_eq_C_eval_zero {n : ℕ} (F : MvPolynomial (Fin n) L) :
    homogeneousComponent 0 F = C (MvPolynomial.eval (0 : Fin n → L) F) := by
  ext m
  rw [coeff_homogeneousComponent, coeff_C, eval_zero_eq_coeff_zero]
  by_cases hm : m = 0
  · subst hm; simp
  · have hne : m.degree ≠ 0 := by
      intro h0
      apply hm
      ext i
      rw [finsupp_degree_eq_sum] at h0
      have hle : m i ≤ ∑ j : Fin n, m j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
    simp [hne, Ne.symm hm]

theorem eval_zero_pderiv {n : ℕ} (i : Fin n) (F : MvPolynomial (Fin n) L) :
    MvPolynomial.eval (0 : Fin n → L) (pderiv i F) = F.coeff (Finsupp.single i 1) := by
  rw [eval_zero_eq_coeff_zero, coeff_pderiv]
  simp

theorem eval_zero_pderiv_pderiv {n : ℕ} {i j : Fin n} (hij : i ≠ j) (F : MvPolynomial (Fin n) L) :
    MvPolynomial.eval (0 : Fin n → L) (pderiv i (pderiv j F)) =
      F.coeff (Finsupp.single i 1 + Finsupp.single j 1) := by
  rw [eval_zero_eq_coeff_zero, coeff_pderiv, coeff_pderiv]
  have h1 : (0 + Finsupp.single i 1 : Fin n →₀ ℕ) j = 0 := by
    rw [zero_add, Finsupp.single_eq_of_ne hij.symm]
  rw [h1]
  simp [add_comm]

theorem eval_zero_pderiv_pderiv_pderiv {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (F : MvPolynomial (Fin n) L) :
    MvPolynomial.eval (0 : Fin n → L) (pderiv i (pderiv j (pderiv k F))) =
      F.coeff (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1) := by
  rw [eval_zero_eq_coeff_zero, coeff_pderiv, coeff_pderiv, coeff_pderiv]
  have h1 : (0 + Finsupp.single i 1 : Fin n →₀ ℕ) j = 0 := by
    rw [zero_add, Finsupp.single_eq_of_ne hij.symm]
  have h2 : (0 + Finsupp.single i 1 + Finsupp.single j 1 : Fin n →₀ ℕ) k = 0 := by
    rw [zero_add, Finsupp.add_apply, Finsupp.single_eq_of_ne hik.symm, Finsupp.single_eq_of_ne hjk.symm, add_zero]
  rw [h1, h2]
  simp [add_comm, add_left_comm]

theorem pderiv_pderiv_self_of_degreeOf_le_one {n : ℕ} {i : Fin n} {F : MvPolynomial (Fin n) L}
    (hF : F.degreeOf i ≤ 1) : pderiv i (pderiv i F) = 0 := by
  ext m
  change (pderiv i (pderiv i F)).coeff m = 0
  rw [coeff_pderiv, coeff_pderiv]
  have h0 : F.coeff (m + Finsupp.single i 1 + Finsupp.single i 1) = 0 := by
    by_contra hne
    have hle := le_degreeOf_of_mem_support i (mem_support_iff.mpr hne)
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at hle
    omega
  rw [h0, zero_mul, zero_mul]

/-- Explicit degree-1 formula for `homogeneousComponent 1 F`. -/
theorem homogeneousComponent_one_eq_sum {n : ℕ} (F : MvPolynomial (Fin n) L) :
    homogeneousComponent 1 F = ∑ i : Fin n, C (MvPolynomial.eval (0 : Fin n → L) (pderiv i F)) * X i := by
  ext m
  rw [coeff_homogeneousComponent, coeff_sum]
  by_cases hdeg : m.degree = 1
  · rw [ite_eq_left hdeg]
    have hsum1 : ∑ i : Fin n, m i = 1 := by rwa [finsupp_degree_eq_sum] at hdeg
    have hex : ∃ i : Fin n, m = Finsupp.single i 1 := by
      have hex1 : ∃ i : Fin n, m i ≠ 0 := by
        by_contra hall; push Not at hall
        have : ∑ i : Fin n, m i = 0 := Finset.sum_eq_zero fun i _ => hall i
        omega
      obtain ⟨i, hi⟩ := hex1
      have hle : m i ≤ ∑ j : Fin n, m j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hmi1 : m i = 1 := by omega
      refine ⟨i, Finsupp.ext fun j => ?_⟩
      by_cases hji : j = i
      · subst hji; simp [hmi1]
      · rw [Finsupp.single_eq_of_ne hji]
        by_contra hj0
        have hsum2 : m i + m j ≤ ∑ k : Fin n, m k :=
          Finset.add_le_sum (f := fun k => m k) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ i) (Finset.mem_univ j) (Ne.symm hji)
        omega
    obtain ⟨i, rfl⟩ := hex
    rw [Finset.sum_eq_single i]
    · rw [eval_zero_pderiv, coeff_C_mul, coeff_X, ite_eq_left rfl, mul_one]
    · intro j _ hji
      rw [coeff_C_mul, coeff_X]
      have hne : Finsupp.single j 1 ≠ Finsupp.single i 1 := fun h =>
        hji (by have := congrArg (fun f : Fin n →₀ ℕ => f j) h; simp [hji] at this)
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [ite_eq_right hdeg]
    symm; refine Finset.sum_eq_zero fun j _ => ?_
    rw [coeff_C_mul, coeff_X]
    have hne : Finsupp.single j 1 ≠ m := fun h => hdeg (by rw [← h]; simp)
    simp [hne]

/-- Degree-2 vanishing in slot `0` for a multiaffine `Fin 7` polynomial. -/
theorem homogeneousComponent_two_degreeOf_zero_eq_zero {F : MvPolynomial (Fin 7) L}
    (hF : ∀ i : Fin 7, F.degreeOf i ≤ 1)
    (h0j : ∀ j : Fin 6, MvPolynomial.eval (0 : Fin 7 → L) (pderiv 0 (pderiv j.succ F)) = 0) :
    (homogeneousComponent 2 F).degreeOf 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm => ?_
  by_contra hpos; push Not at hpos
  rw [mem_support_iff, coeff_homogeneousComponent] at hm
  split_ifs at hm with hdeg
  · have hm_le : ∀ i : Fin 7, m i ≤ 1 := fun i =>
      (le_degreeOf_of_mem_support i (mem_support_iff.mpr hm)).trans (hF i)
    have hm0 : m 0 = 1 := by have := hm_le 0; omega
    have hex : ∃ j : Fin 6, m = Finsupp.single 0 1 + Finsupp.single j.succ 1 := by
      have hsum : ∑ i : Fin 7, m i = 2 := by rw [← finsupp_degree_eq_sum]; exact hdeg
      rw [Fin.sum_univ_succ, hm0] at hsum
      have hexj : ∃ j : Fin 6, m j.succ ≠ 0 := by
        by_contra hall; push Not at hall
        have : ∑ j : Fin 6, m j.succ = 0 := Finset.sum_eq_zero fun j _ => hall j
        omega
      obtain ⟨j, hj⟩ := hexj
      have hmj : m j.succ = 1 := by have := hm_le j.succ; omega
      refine ⟨j, Finsupp.ext fun k => ?_⟩
      refine Fin.cases (by simp [hm0]) (fun r => ?_) k
      by_cases hrj : r = j
      · subst hrj; simp [hmj]
      · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Fin.succ_ne_zero r),
          Finsupp.single_eq_of_ne (Fin.succ_injective _ |>.ne hrj), add_zero]
        by_contra hr0
        have hsum2 : m j.succ + m r.succ ≤ ∑ l : Fin 6, m l.succ :=
          Finset.add_le_sum (f := fun l : Fin 6 => m l.succ) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ j) (Finset.mem_univ r) (Ne.symm hrj)
        omega
    obtain ⟨j, rfl⟩ := hex
    rw [← eval_zero_pderiv_pderiv (Fin.succ_ne_zero j).symm F] at hm
    exact hm (h0j j)
  · exact hm rfl

/-- Degree-3 vanishing in slot `0` for a multiaffine `Fin 7` polynomial. -/
theorem homogeneousComponent_three_degreeOf_zero_eq_zero {F : MvPolynomial (Fin 7) L}
    (hF : ∀ i : Fin 7, F.degreeOf i ≤ 1)
    (h0jk : ∀ j k : Fin 6, j ≠ k → MvPolynomial.eval (0 : Fin 7 → L) (pderiv 0 (pderiv j.succ (pderiv k.succ F))) = 0) :
    (homogeneousComponent 3 F).degreeOf 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm => ?_
  by_contra hpos; push Not at hpos
  rw [mem_support_iff, coeff_homogeneousComponent] at hm
  split_ifs at hm with hdeg
  · have hm_le : ∀ i : Fin 7, m i ≤ 1 := fun i =>
      (le_degreeOf_of_mem_support i (mem_support_iff.mpr hm)).trans (hF i)
    have hm0 : m 0 = 1 := by have := hm_le 0; omega
    have hsum : ∑ i : Fin 7, m i = 3 := by rw [← finsupp_degree_eq_sum]; exact hdeg
    rw [Fin.sum_univ_succ, hm0] at hsum
    have hS : (Finset.univ.filter fun r : Fin 6 => m r.succ = 1).card = 2 := by
      have h1 : ∑ r : Fin 6, m r.succ =
          ∑ r ∈ Finset.univ.filter (fun r : Fin 6 => m r.succ = 1), (1 : ℕ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun r _ => ?_
        have := hm_le r.succ
        by_cases h1 : m r.succ = 1 <;> simp [h1]; omega
      rw [Finset.sum_const, smul_eq_mul, mul_one] at h1
      omega
    obtain ⟨j, k, hjk, hpair⟩ := Finset.card_eq_two.mp hS
    have hm_eq : m = Finsupp.single 0 1 + Finsupp.single j.succ 1 + Finsupp.single k.succ 1 := by
      ext r
      refine Fin.cases (by simp [hm0]) (fun s => ?_) r
      by_cases hsj : s = j
      · subst hsj
        have : s ∈ ({s, k} : Finset (Fin 6)) := by simp
        rw [← hpair, Finset.mem_filter] at this
        simp [this.2, Fin.succ_injective _ |>.ne hjk]
      · by_cases hsk : s = k
        · subst hsk
          have : s ∈ ({j, s} : Finset (Fin 6)) := by simp
          rw [← hpair, Finset.mem_filter] at this
          simp [this.2, Fin.succ_injective _ |>.ne (Ne.symm hjk)]
        · have hnot : s ∉ ({j, k} : Finset (Fin 6)) := by simp [hsj, hsk]
          rw [← hpair, Finset.mem_filter] at hnot
          have hs0 : m s.succ = 0 := by have := hm_le s.succ; simp at hnot; omega
          simp [hs0, Fin.succ_injective _ |>.ne hsj, Fin.succ_injective _ |>.ne hsk]
    rw [hm_eq, ← eval_zero_pderiv_pderiv_pderiv (Fin.succ_ne_zero j).symm
      (Fin.succ_ne_zero k).symm (Fin.succ_injective _ |>.ne hjk) F] at hm
    exact hm (h0jk j k hjk)
  · exact hm rfl

theorem Internal.mapDomain_succ_apply (m : Fin 6 →₀ ℕ) (i : Fin 6) :
    Finsupp.mapDomain Fin.succ m i.succ = m i := by
  rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; rw [Finsupp.single_eq_of_ne (Fin.succ_injective 6 |>.ne hji.symm)]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem Internal.coeff_drop0 (G : MvPolynomial (Fin 7) L) (m : Fin 6 →₀ ℕ) :
    (drop0 G).coeff m = G.coeff (Finsupp.mapDomain Fin.succ m) := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum, coeff_sum]
  rw [Finset.sum_eq_single (Finsupp.mapDomain Fin.succ m)]
  · rw [drop0, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      MvPolynomial.algebraMap_eq, Fin.prod_univ_succ]
    have h0 : Finsupp.mapDomain Fin.succ m 0 = 0 := by
      rw [Finsupp.mapDomain_of_notMem_range]; intro ⟨k, hk⟩; exact Fin.succ_ne_zero k hk
    simp only [h0, pow_zero, one_mul, Fin.cases_succ, mapDomain_succ_apply]
    have hmon : (C (G.coeff (Finsupp.mapDomain Fin.succ m)) * ∏ i : Fin 6, (X i : MvPolynomial (Fin 6) L) ^ m i) =
        monomial m (G.coeff (Finsupp.mapDomain Fin.succ m)) := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rw [hmon, coeff_monomial, ite_eq_left rfl]
  · intro n _ hne
    rw [drop0, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      MvPolynomial.algebraMap_eq, Fin.prod_univ_succ]
    by_cases hn0 : n 0 = 0
    · simp only [hn0, pow_zero, one_mul, Fin.cases_succ]
      have hprod : (∏ i : Fin 6, (X i : MvPolynomial (Fin 6) L) ^ n i.succ) =
          monomial (Finsupp.comapDomain Fin.succ n (Fin.succ_injective _).injOn) 1 := by
        rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        rfl
      rw [hprod, coeff_C_mul, coeff_monomial]
      have hneq : Finsupp.comapDomain Fin.succ n (Fin.succ_injective _).injOn ≠ m := by
        intro heq; apply hne
        ext r
        refine Fin.cases ?_ (fun i => ?_) r
        · rw [hn0, Finsupp.mapDomain_of_notMem_range]
          intro ⟨k, hk⟩; exact Fin.succ_ne_zero k hk
        · rw [mapDomain_succ_apply, ← heq, Finsupp.comapDomain_apply]
      simp [hneq]
    · have hz : (Fin.cases (motive := fun _ => MvPolynomial (Fin 6) L) 0 X 0) ^ n 0 = 0 := by
        simp [zero_pow hn0]
      rw [hz, zero_mul, mul_zero]; rfl
  · intro hnot
    rw [mem_support_iff, not_not] at hnot
    rw [hnot, map_zero]; rfl

/-- Exact bilinear polar identity for `drop0 (homogeneousComponent 2 F)` when `F` is multiaffine:
`eval (v + w) Q - eval v Q - eval w Q = ∑ j, v j * (∑ k, w k * eval 0 (pderiv j.succ (pderiv k.succ F)))`. -/
theorem eval_polar_drop0_homog2 {F : MvPolynomial (Fin 7) L}
    (hF : ∀ i : Fin 7, F.degreeOf i ≤ 1) (v w : Fin 6 → L) :
    let Q := drop0 (homogeneousComponent 2 F)
    MvPolynomial.eval (fun i => v i + w i) Q - MvPolynomial.eval v Q - MvPolynomial.eval w Q =
      ∑ j : Fin 6, v j * ∑ k : Fin 6, w k * MvPolynomial.eval (0 : Fin 7 → L) (pderiv j.succ (pderiv k.succ F)) := by
  intro Q
  have hQ_eq : Q = ∑ j : Fin 6, ∑ k ∈ Finset.Ioi j,
      C (MvPolynomial.eval (0 : Fin 7 → L) (pderiv j.succ (pderiv k.succ F))) * (X j * X k) := by
    ext m
    rw [coeff_sum, show Q.coeff m = (homogeneousComponent 2 F).coeff (Finsupp.mapDomain Fin.succ m) from
      coeff_drop0 _ m, coeff_homogeneousComponent]
    have hcoeff_term : ∀ (j k : Fin 6) (c : L),
        (C c * (X j * X k) : MvPolynomial (Fin 6) L).coeff m =
          if Finsupp.single j 1 + Finsupp.single k 1 = m then c else 0 := fun j k c => by
      rw [show (X j * X k : MvPolynomial (Fin 6) L) =
          monomial (Finsupp.single j 1 + Finsupp.single k 1) 1 by
        simp [MvPolynomial.X, monomial_mul_monomial], coeff_C_mul, coeff_monomial]
      split_ifs <;> simp
    simp_rw [coeff_sum, hcoeff_term]
    have hdeg_map_eq : (Finsupp.mapDomain Fin.succ m).degree = m.degree := by
      rw [finsupp_degree_eq_sum, finsupp_degree_eq_sum, Fin.sum_univ_succ]
      have h0 : Finsupp.mapDomain Fin.succ m 0 = 0 := by
        rw [Finsupp.mapDomain_of_notMem_range]; intro ⟨k, hk⟩; exact Fin.succ_ne_zero k hk
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun i _ => mapDomain_succ_apply m i
    rw [hdeg_map_eq]
    by_cases hvalid : m.degree = 2 ∧ ∀ i : Fin 6, m i ≤ 1
    · obtain ⟨hdeg2, hle1⟩ := hvalid
      rw [ite_eq_left hdeg2]
      have hS : (Finset.univ.filter fun r : Fin 6 => m r = 1).card = 2 := by
        have h1 : ∑ r : Fin 6, m r =
            ∑ r ∈ Finset.univ.filter (fun r : Fin 6 => m r = 1), (1 : ℕ) := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun r _ => ?_
          have := hle1 r; by_cases hr : m r = 1 <;> simp [hr]; omega
        rw [Finset.sum_const, smul_eq_mul, mul_one] at h1
        have h2 : ∑ r : Fin 6, m r = 2 := by rw [← finsupp_degree_eq_sum]; exact hdeg2
        omega
      obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp hS
      wlog hlt : a < b generalizing a b
      · exact this b a (Ne.symm hab) (by rw [Finset.pair_comm]; exact hpair)
          (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hab))
      have hm_eq : m = Finsupp.single a 1 + Finsupp.single b 1 := by
        ext r
        by_cases hra : r = a
        · subst hra
          have : r ∈ ({r, b} : Finset (Fin 6)) := by simp
          rw [← hpair, Finset.mem_filter] at this; simp [this.2, hab]
        · by_cases hrb : r = b
          · subst hrb
            have : r ∈ ({a, r} : Finset (Fin 6)) := by simp
            rw [← hpair, Finset.mem_filter] at this; simp [this.2, Ne.symm hab]
          · have hnot : r ∉ ({a, b} : Finset (Fin 6)) := by simp [hra, hrb]
            rw [← hpair, Finset.mem_filter] at hnot
            have hr0 : m r = 0 := by have := hle1 r; simp at hnot; omega
            simp [hr0, hra, hrb]
      have huniq : ∀ j k : Fin 6, j < k →
          (Finsupp.single j 1 + Finsupp.single k 1 = m ↔ j = a ∧ k = b) := fun j k hjk => by
        constructor
        · intro heq
          have hj1 : m j = 1 := by rw [← heq]; simp [ne_of_lt hjk]
          have hk1 : m k = 1 := by rw [← heq]; simp [ne_of_gt hjk]
          have hj_in : j ∈ ({a, b} : Finset (Fin 6)) := by
            rw [← hpair, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hj1⟩
          have hk_in : k ∈ ({a, b} : Finset (Fin 6)) := by
            rw [← hpair, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hk1⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj_in hk_in
          rcases hj_in with rfl | rfl <;> rcases hk_in with rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | omega
        · rintro ⟨rfl, rfl⟩; exact hm_eq.symm
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · rw [ite_eq_left hm_eq.symm, eval_zero_pderiv_pderiv (Fin.succ_injective _ |>.ne hab) F]
          rw [hm_eq, Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
        · intro k hk hkb
          rw [ite_eq_right]; intro heq; exact hkb ((huniq a k (Finset.mem_Ioi.mp hk)).mp heq).2
        · intro hnb; exact absurd (Finset.mem_Ioi.mpr hlt) hnb
      · intro j _ hja
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [ite_eq_right]; intro heq; exact hja ((huniq j k (Finset.mem_Ioi.mp hk)).mp heq).1
      · intro hna; exact absurd (Finset.mem_univ _) hna
    · have hlhs : (if m.degree = 2 then F.coeff (Finsupp.mapDomain Fin.succ m) else 0) = 0 := by
        split_ifs with hd
        · by_contra hne
          apply hvalid
          refine ⟨hd, fun i => ?_⟩
          have h1 := le_degreeOf_of_mem_support i.succ (mem_support_iff.mpr hne)
          rw [mapDomain_succ_apply] at h1
          exact h1.trans (hF i.succ)
        · rfl
      rw [hlhs]
      symm
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k hk => ?_
      rw [ite_eq_right]; intro heq
      apply hvalid
      have hjk : j ≠ k := ne_of_lt (Finset.mem_Ioi.mp hk)
      rw [← heq]
      refine ⟨by rw [finsupp_degree_eq_sum]; simp [Finset.sum_add_distrib], fun i => ?_⟩
      by_cases hij : i = j
      · subst hij; simp [hjk]
      · by_cases hik : i = k
        · subst hik; simp [Ne.symm hjk]
        · simp [hij, hik]
  rw [hQ_eq]
  simp only [map_sum, map_mul, eval_C, eval_X]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have h1 : ∀ j : Fin 6,
      (∑ k ∈ Finset.Ioi j, MvPolynomial.eval (0 : Fin 7 → L) (pderiv j.succ (pderiv k.succ F)) * ((v j + w j) * (v k + w k))) -
      (∑ k ∈ Finset.Ioi j, MvPolynomial.eval (0 : Fin 7 → L) (pderiv j.succ (pderiv k.succ F)) * (v j * v k)) -
      (∑ k ∈ Finset.Ioi j, MvPolynomial.eval (0 : Fin 7 → L) (pderiv j.succ (pderiv k.succ F)) * (w j * w k)) =
      ∑ k ∈ Finset.Ioi j, MvPolynomial.eval (0 : Fin 7 → L) (pderiv j.succ (pderiv k.succ F)) * (v j * w k + v k * w j) := fun j => by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [h1]
  have hsplit : ∀ j : Fin 6,
      ∑ k ∈ Finset.Ioi j, MvPolynomial.eval (0 : Fin 7 → L) (pderiv j.succ (pderiv k.succ F)) * (v j * w k + v k * w j) =
      (∑ k ∈ Finset.Ioi j, v j * (w k * MvPolynomial.eval (0 : Fin 7 → L) (pderiv j.succ (pderiv k.succ F)))) +
      (∑ k ∈ Finset.Ioi j, v k * (w j * MvPolynomial.eval (0 : Fin 7 → L) (pderiv j.succ (pderiv k.succ F)))) := fun j => by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap : (∑ j : Fin 6, ∑ k ∈ Finset.Ioi j,
        v k * (w j * MvPolynomial.eval (0 : Fin 7 → L) (pderiv j.succ (pderiv k.succ F)))) =
      ∑ k : Fin 6, ∑ j ∈ Finset.Iio k,
        v k * (w j * MvPolynomial.eval (0 : Fin 7 → L) (pderiv k.succ (pderiv j.succ F))) := by
    have hIoi : ∀ j : Fin 6, ∑ k ∈ Finset.Ioi j,
          v k * (w j * MvPolynomial.eval (0 : Fin 7 → L) (pderiv j.succ (pderiv k.succ F))) =
        ∑ k : Fin 6, if j < k then
          v k * (w j * MvPolynomial.eval (0 : Fin 7 → L) (pderiv j.succ (pderiv k.succ F))) else 0 := fun j => by
      rw [← Finset.sum_filter]; congr 1; ext k; simp
    have hIio : ∀ k : Fin 6, ∑ j ∈ Finset.Iio k,
          v k * (w j * MvPolynomial.eval (0 : Fin 7 → L) (pderiv k.succ (pderiv j.succ F))) =
        ∑ j : Fin 6, if j < k then
          v k * (w j * MvPolynomial.eval (0 : Fin 7 → L) (pderiv k.succ (pderiv j.succ F))) else 0 := fun k => by
      rw [← Finset.sum_filter]; congr 1; ext j; simp
    simp_rw [hIoi, hIio]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [pderiv_comm_fin j.succ k.succ F]
    · rfl
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  have hpart : (∑ k : Fin 6, v j * (w k * MvPolynomial.eval (0 : Fin 7 → L) (pderiv j.succ (pderiv k.succ F)))) =
      (∑ k ∈ Finset.Ioi j, v j * (w k * MvPolynomial.eval (0 : Fin 7 → L) (pderiv j.succ (pderiv k.succ F)))) +
      (∑ k ∈ Finset.Iio j, v j * (w k * MvPolynomial.eval (0 : Fin 7 → L) (pderiv j.succ (pderiv k.succ F)))) +
      v j * (w j * MvPolynomial.eval (0 : Fin 7 → L) (pderiv j.succ (pderiv j.succ F))) := by
    have hdisj : Disjoint (Finset.Ioi j) (Finset.Iio j) := Finset.disjoint_left.mpr fun k hk1 hk2 =>
      lt_asymm (Finset.mem_Ioi.mp hk1) (Finset.mem_Iio.mp hk2)
    have hunion : (Finset.Ioi j ∪ Finset.Iio j) ∪ {j} = Finset.univ := by
      ext k; simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_singleton,
        Finset.mem_univ, iff_true]
      rcases lt_trichotomy j k with hlt | rfl | hgt
      · exact Or.inl (Or.inl hlt)
      · exact Or.inr rfl
      · exact Or.inl (Or.inr hgt)
    have hdisj2 : Disjoint (Finset.Ioi j ∪ Finset.Iio j) {j} := Finset.disjoint_singleton_right.mpr fun h => by
      simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, lt_self_iff_false, or_self] at h
    rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj, Finset.sum_singleton]
  rw [hpart, pderiv_pderiv_self_of_degreeOf_le_one (hF j.succ), map_zero, mul_zero, mul_zero, add_zero]

end TaylorCalculus

/-! ### Transcendentality of the moving exit value `y = ψ(q)` and its derivatives -/

section ExitDerivatives

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- For an irreducible `c₀₂ : MvPolynomial (Fin 2) K` with `1 ≤ c₀₂.degreeOf 0` and
`c₀₂.degreeOf 1 = 1`, the generic exit value `y = -δ₂(q) / γ₂(q)` in `LevelField K` is
transcendental over `K`: every nonzero univariate polynomial in `K[X]` is nonzero at `y`. -/
theorem aeval_exit_ne_zero_of_ne_zero {c₀₂ : MvPolynomial (Fin 2) K}
    (hc₂ : Irreducible c₀₂) (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc1 : c₀₂.degreeOf 1 = 1)
    {P : Polynomial K} (hP : P ≠ 0) :
    let L := LevelField K
    let q : L := algebraMap (MvPolynomial (Fin 3) K) L (X 2)
    let γ₂ := pderiv (1 : Fin 2) c₀₂
    let δ₂ := aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂
    let y : L := -(aeval (![q, 0] : Fin 2 → L) δ₂) / (aeval (![q, 0] : Fin 2 → L) γ₂)
    Polynomial.aeval y P ≠ 0 := by
  intro L q γ₂ δ₂ y
  obtain ⟨hdec, hγ1, hδ1⟩ := affine_decomp_var (1 : Fin 2) (le_of_eq hdc1)
  change c₀₂ = X 1 * γ₂ + δ₂ at hdec
  change γ₂.degreeOf 1 = 0 at hγ1
  change δ₂.degreeOf 1 = 0 at hδ1
  have hγ_ne : γ₂ ≠ 0 := by
    intro h0; rw [h0, mul_zero, zero_add] at hdec; rw [hdec] at hdc1; omega
  have heval_q : ∀ Q : MvPolynomial (Fin 2) K, Q.degreeOf 1 = 0 → Q ≠ 0 →
      aeval (![q, 0] : Fin 2 → L) Q ≠ 0 := by
    intro Q hQ1 hQ_ne h0
    have h1 : aeval (![q, 0] : Fin 2 → L) Q =
        algebraMap (MvPolynomial (Fin 3) K) L (rename (![2, 0] : Fin 2 → Fin 3) Q) := by
      have hvec : (fun i : Fin 3 => algebraMap (MvPolynomial (Fin 3) K) L (X i)) ∘ (![2, 0] : Fin 2 → Fin 3) =
          ![q, algebraMap (MvPolynomial (Fin 3) K) L (X 0)] := by funext i; fin_cases i <;> rfl
      rw [← aeval_levelField_X, aeval_rename, hvec]
      exact aeval_eq_of_degreeOf_eq_zero hQ1 fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj
    rw [h1] at h0
    have hren0 : rename (![2, 0] : Fin 2 → Fin 3) Q = 0 :=
      IsFractionRing.injective (MvPolynomial (Fin 3) K) L (h0.trans (map_zero _).symm)
    exact hQ_ne (rename_injective (![2, 0] : Fin 2 → Fin 3) (by decide) (hren0.trans (map_zero _).symm))
  have hγ_ev : aeval (![q, 0] : Fin 2 → L) γ₂ ≠ 0 := heval_q γ₂ hγ1 hγ_ne
  -- Show `y` cannot equal `algebraMap K L r` for any `r : K`!
  have hy_not_const : ∀ r : K, y ≠ algebraMap K L r := by
    intro r hr
    have heq : algebraMap K L r * aeval (![q, 0] : Fin 2 → L) γ₂ + aeval (![q, 0] : Fin 2 → L) δ₂ = 0 := by
      dsimp only [y] at hr
      have h1 := congrArg (· * aeval (![q, 0] : Fin 2 → L) γ₂) hr
      rw [div_mul_cancel₀ _ hγ_ev] at h1
      linear_combination -h1
    have hpoly_ev : aeval (![q, 0] : Fin 2 → L) (C r * γ₂ + δ₂) = 0 := by
      simpa [map_add, map_mul] using heq
    have hpoly_d1 : (C r * γ₂ + δ₂).degreeOf 1 = 0 := by
      apply Nat.eq_zero_of_le_zero
      refine le_trans (degreeOf_add_le _ _ _) (max_le ?_ (le_of_eq hδ1))
      refine le_trans (degreeOf_mul_le _ _ _) ?_; rw [degreeOf_C, zero_add]; exact le_of_eq hγ1
    have hpoly0 : C r * γ₂ + δ₂ = 0 := by
      by_contra hne; exact heval_q _ hpoly_d1 hne hpoly_ev
    have hfac : c₀₂ = (X 1 - C r) * γ₂ := by
      rw [hdec]; linear_combination hpoly0
    have hXr_ne : (X 1 - C r : MvPolynomial (Fin 2) K) ≠ 0 := by
      intro h0
      have hc := congrArg (fun F : MvPolynomial (Fin 2) K => F.coeff (Finsupp.single 1 1)) h0
      change (X 1 - C r : MvPolynomial (Fin 2) K).coeff (Finsupp.single 1 1) = 0 at hc
      rw [coeff_sub, coeff_X, coeff_C] at hc
      simp [Finsupp.ext_iff, Fin.forall_fin_succ] at hc
    rcases hc₂.isUnit_or_isUnit hfac with hu1 | hu2
    · obtain ⟨v, hv⟩ := hu1.exists_right_inv
      have hv0 : v ≠ 0 := fun h => by rw [h, mul_zero] at hv; exact zero_ne_one hv
      have hd := degreeOf_mul_eq (n := (1 : Fin 2)) hXr_ne hv0
      have hdX : (X 1 - C r : MvPolynomial (Fin 2) K).degreeOf 1 = 1 := by
        apply le_antisymm
        · refine le_trans (degreeOf_sub_le _ _ _) (max_le (by rw [degreeOf_X]; simp) (by simp))
        · have hc : (X 1 - C r : MvPolynomial (Fin 2) K).coeff (Finsupp.single 1 1) = 1 := by
            rw [coeff_sub, coeff_X, coeff_C]; simp [Finsupp.ext_iff, Fin.forall_fin_succ]
          have hle := le_degreeOf_of_mem_support (1 : Fin 2)
            (mem_support_iff.mpr (by rw [hc]; exact one_ne_zero) : Finsupp.single 1 1 ∈ (X 1 - C r : MvPolynomial (Fin 2) K).support)
          simpa using hle
      rw [hv, degreeOf_one, hdX] at hd; omega
    · obtain ⟨v, hv⟩ := hu2.exists_right_inv
      have hv0 : v ≠ 0 := fun h => by rw [h, mul_zero] at hv; exact zero_ne_one hv
      have hd := degreeOf_mul_eq (n := (0 : Fin 2)) hγ_ne hv0
      rw [hv, degreeOf_one] at hd
      have hγ0 : γ₂.degreeOf 0 = 0 := by omega
      have hX0 : (X 1 - C r : MvPolynomial (Fin 2) K).degreeOf 0 = 0 := by
        apply Nat.eq_zero_of_le_zero
        exact le_trans (degreeOf_sub_le _ _ _) (max_le (by rw [degreeOf_X]; simp) (by simp))
      have hc0 : c₀₂.degreeOf 0 = 0 := by
        rw [hfac, degreeOf_mul_eq hXr_ne hγ_ne, hX0, hγ0]
      omega
  have hsplit := IsAlgClosed.splits P
  rw [Polynomial.splits_iff_exists_multiset] at hsplit
  obtain ⟨roots, hP_eq⟩ := hsplit
  intro hPy0
  rw [hP_eq, map_mul, map_multiset_prod] at hPy0
  have hlc : Polynomial.aeval y (Polynomial.C P.leadingCoeff) ≠ 0 := by
    simp [Polynomial.leadingCoeff_ne_zero.mpr hP]
  have hprod0 := (mul_eq_zero.mp hPy0).resolve_left hlc
  rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod0
  obtain ⟨lin, hlin_mem, hlin0⟩ := hprod0
  rw [Multiset.mem_map] at hlin_mem
  obtain ⟨r, _, rfl⟩ := hlin_mem
  have : y - algebraMap K L r = 0 := by simpa using hlin0
  exact hy_not_const r (sub_eq_zero.mp this)

/-- Every nonzero `Q : MvPolynomial (Fin 2) K` with `Q.degreeOf 1 = 0` is nonzero at `![y, 0]`. -/
theorem aeval_exit_mv_ne_zero {c₀₂ : MvPolynomial (Fin 2) K}
    (hc₂ : Irreducible c₀₂) (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc1 : c₀₂.degreeOf 1 = 1)
    {Q : MvPolynomial (Fin 2) K} (hQ1 : Q.degreeOf 1 = 0) (hQ_ne : Q ≠ 0) :
    let L := LevelField K
    let q : L := algebraMap (MvPolynomial (Fin 3) K) L (X 2)
    let γ₂ := pderiv (1 : Fin 2) c₀₂
    let δ₂ := aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂
    let y : L := -(aeval (![q, 0] : Fin 2 → L) δ₂) / (aeval (![q, 0] : Fin 2 → L) γ₂)
    aeval (![y, 0] : Fin 2 → L) Q ≠ 0 := by
  intro L q γ₂ δ₂ y
  let toUni : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
    aeval (![Polynomial.X, (0 : Polynomial K)] : Fin 2 → Polynomial K)
  let fromUni : Polynomial K →ₐ[K] MvPolynomial (Fin 2) K :=
    Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K)
  have hround : fromUni (toUni Q) = Q := by
    have hcomp : ∀ p : MvPolynomial (Fin 2) K,
        fromUni (toUni p) = aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) p := by
      intro p; induction p using MvPolynomial.induction_on with
      | C c => simp [fromUni, toUni]
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | mul_X a j ha =>
        rw [map_mul, map_mul, map_mul, ha]
        congr 1; fin_cases j <;> simp [fromUni, toUni, aeval_X]
    rw [hcomp Q]
    have h1 : aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) Q =
        aeval (X : Fin 2 → MvPolynomial (Fin 2) K) Q :=
      aeval_eq_of_degreeOf_eq_zero hQ1 (f := ![X 0, 0]) (g := X) fun j hj => by
        fin_cases j
        · rfl
        · exact absurd rfl hj
    rw [h1, aeval_X_left_apply]
  have hP_ne : toUni Q ≠ 0 := fun h0 => hQ_ne (by rw [← hround, h0, map_zero])
  have hev_gen : ∀ (P : MvPolynomial (Fin 2) K) (t : L),
      Polynomial.aeval t (toUni P) = aeval (![t, 0] : Fin 2 → L) P := by
    intro P t
    induction P using MvPolynomial.induction_on with
    | C c => simp [toUni]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | mul_X a j ha =>
      rw [map_mul, map_mul, map_mul, ha]
      congr 1; fin_cases j <;> simp [toUni, aeval_X]
  rw [← hev_gen Q y]
  exact aeval_exit_ne_zero_of_ne_zero hc₂ hdc0 hdc1 hP_ne

/-- Complete generic derivative package for a moving D2 exit `c₀₂`:
defines `y = ψ(q)`, `a₄ = ψ(y)`, `κ₂ = ψ'(q)`, `κ₃ = ψ'(y)`, and proves:
- `γ₂(q) ≠ 0`, `γ₂(y) ≠ 0`, `c₀₂(q, y) = 0`, `c₀₂(y, a₄) = 0`,
- `κ₂ ≠ 0`, `κ₃ ≠ 0`,
- `levelDeriv 0 y = 0`, `levelDeriv 1 y = 0`, `levelDeriv 2 y = κ₂`,
- `levelDeriv 0 a₄ = 0`, `levelDeriv 1 a₄ = 0`, `levelDeriv 2 a₄ = κ₂ * κ₃`. -/
theorem d2_exit_deriv_package {c₀₂ : MvPolynomial (Fin 2) K}
    (hc₂ : Irreducible c₀₂) (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc1 : c₀₂.degreeOf 1 = 1) :
    let L := LevelField K
    let q : L := algebraMap (MvPolynomial (Fin 3) K) L (X 2)
    let γ₂ := pderiv (1 : Fin 2) c₀₂
    let δ₂ := aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂
    let y : L := -(aeval (![q, 0] : Fin 2 → L) δ₂) / (aeval (![q, 0] : Fin 2 → L) γ₂)
    let a₄ : L := -(aeval (![y, 0] : Fin 2 → L) δ₂) / (aeval (![y, 0] : Fin 2 → L) γ₂)
    let κ₂ : L := -(aeval (![q, y] : Fin 2 → L) (pderiv 0 c₀₂)) / (aeval (![q, 0] : Fin 2 → L) γ₂)
    let κ₃ : L := -(aeval (![y, a₄] : Fin 2 → L) (pderiv 0 c₀₂)) / (aeval (![y, 0] : Fin 2 → L) γ₂)
    aeval (![q, 0] : Fin 2 → L) γ₂ ≠ 0 ∧
    aeval (![y, 0] : Fin 2 → L) γ₂ ≠ 0 ∧
    aeval (![q, y] : Fin 2 → L) c₀₂ = 0 ∧
    aeval (![y, a₄] : Fin 2 → L) c₀₂ = 0 ∧
    κ₂ ≠ 0 ∧ κ₃ ≠ 0 ∧
    levelDeriv 0 y = 0 ∧ levelDeriv 1 y = 0 ∧ levelDeriv 2 y = κ₂ ∧
    levelDeriv 0 a₄ = 0 ∧ levelDeriv 1 a₄ = 0 ∧ levelDeriv 2 a₄ = κ₂ * κ₃ := by
  intro L q γ₂ δ₂ y a₄ κ₂ κ₃
  obtain ⟨hdec, hγ1, hδ1⟩ := affine_decomp_var (1 : Fin 2) (le_of_eq hdc1)
  change c₀₂ = X 1 * γ₂ + δ₂ at hdec
  change γ₂.degreeOf 1 = 0 at hγ1
  change δ₂.degreeOf 1 = 0 at hδ1
  have hγ_ne : γ₂ ≠ 0 := by intro h0; rw [h0, mul_zero, zero_add] at hdec; rw [hdec] at hdc1; omega
  have heval_q : ∀ Q : MvPolynomial (Fin 2) K, Q.degreeOf 1 = 0 → Q ≠ 0 →
      aeval (![q, 0] : Fin 2 → L) Q ≠ 0 := by
    intro Q hQ1 hQ_ne h0
    have h1 : aeval (![q, 0] : Fin 2 → L) Q =
        algebraMap (MvPolynomial (Fin 3) K) L (rename (![2, 0] : Fin 2 → Fin 3) Q) := by
      have hvec : (fun i : Fin 3 => algebraMap (MvPolynomial (Fin 3) K) L (X i)) ∘ (![2, 0] : Fin 2 → Fin 3) =
          ![q, algebraMap (MvPolynomial (Fin 3) K) L (X 0)] := by funext i; fin_cases i <;> rfl
      rw [← aeval_levelField_X, aeval_rename, hvec]
      exact aeval_eq_of_degreeOf_eq_zero hQ1 fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj
    rw [h1] at h0
    have hren0 : rename (![2, 0] : Fin 2 → Fin 3) Q = 0 :=
      IsFractionRing.injective (MvPolynomial (Fin 3) K) L (h0.trans (map_zero _).symm)
    exact hQ_ne (rename_injective (![2, 0] : Fin 2 → Fin 3) (by decide) (hren0.trans (map_zero _).symm))
  have hγ_q : aeval (![q, 0] : Fin 2 → L) γ₂ ≠ 0 := heval_q γ₂ hγ1 hγ_ne
  have hγ_y : aeval (![y, 0] : Fin 2 → L) γ₂ ≠ 0 := aeval_exit_mv_ne_zero hc₂ hdc0 hdc1 hγ1 hγ_ne
  have hc_qy : aeval (![q, y] : Fin 2 → L) c₀₂ = 0 := by
    rw [hdec, map_add, map_mul, aeval_X,
      aeval_eq_of_degreeOf_eq_zero hγ1 (f := ![q, y]) (g := ![q, 0])
        (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj),
      aeval_eq_of_degreeOf_eq_zero hδ1 (f := ![q, y]) (g := ![q, 0])
        (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)]
    change y * aeval (![q, 0] : Fin 2 → L) γ₂ + aeval (![q, 0] : Fin 2 → L) δ₂ = 0
    dsimp only [y]; rw [div_mul_cancel₀ _ hγ_q]; ring
  have hc_ya4 : aeval (![y, a₄] : Fin 2 → L) c₀₂ = 0 := by
    rw [hdec, map_add, map_mul, aeval_X,
      aeval_eq_of_degreeOf_eq_zero hγ1 (f := ![y, a₄]) (g := ![y, 0])
        (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj),
      aeval_eq_of_degreeOf_eq_zero hδ1 (f := ![y, a₄]) (g := ![y, 0])
        (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)]
    change a₄ * aeval (![y, 0] : Fin 2 → L) γ₂ + aeval (![y, 0] : Fin 2 → L) δ₂ = 0
    dsimp only [a₄]; rw [div_mul_cancel₀ _ hγ_y]; ring
  -- Nonvanishing of `κ₂` and `κ₃` via the 2-variable Wronskian `W = γ₂ * ∂₀ δ₂ - δ₂ * ∂₀ γ₂ ≠ 0`
  let W : MvPolynomial (Fin 2) K := γ₂ * pderiv 0 δ₂ - δ₂ * pderiv 0 γ₂
  have hpd_d1 : ∀ Q : MvPolynomial (Fin 2) K, Q.degreeOf 1 = 0 → (pderiv 0 Q).degreeOf 1 = 0 := by
    intro Q hQ1
    apply Nat.eq_zero_of_le_zero
    rw [degreeOf_le_iff]; intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    have hle := le_degreeOf_of_mem_support (1 : Fin 2) (mem_support_iff.mpr (left_ne_zero_of_mul hm))
    rw [hQ1] at hle
    simp only [Finsupp.coe_add, Pi.add_apply] at hle
    exact le_trans (Nat.le_add_right _ _) hle
  have hW_d1 : W.degreeOf 1 = 0 := by
    apply Nat.eq_zero_of_le_zero
    refine le_trans (degreeOf_sub_le _ _ _) (max_le ?_ ?_)
    · refine le_trans (degreeOf_mul_le _ _ _) ?_; rw [hγ1, hpd_d1 δ₂ hδ1]
    · refine le_trans (degreeOf_mul_le _ _ _) ?_; rw [hδ1, hpd_d1 γ₂ hγ1]
  have hW_id : γ₂ * pderiv 0 c₀₂ = pderiv 0 γ₂ * c₀₂ + W := by
    have hpd0 : pderiv (0 : Fin 2) c₀₂ = X 1 * pderiv 0 γ₂ + pderiv 0 δ₂ := by
      conv_lhs => rw [hdec]
      rw [map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_X]
      simp
    rw [hpd0]; conv_rhs => rw [hdec]
    dsimp only [W]; ring
  have hW_ne : W ≠ 0 := by
    intro hW0
    rw [hW0, add_zero] at hW_id
    have hpc₂ : Prime c₀₂ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hc₂
    have hnot_γ : ¬ c₀₂ ∣ γ₂ := fun ⟨M, hM⟩ => by
      have hM_ne : M ≠ 0 := right_ne_zero_of_mul (hM ▸ hγ_ne)
      have := degreeOf_mul_eq (n := (1 : Fin 2)) hc₂.ne_zero hM_ne
      rw [← hM, hγ1, hdc1] at this; omega
    have hdvd_pd : c₀₂ ∣ pderiv 0 c₀₂ :=
      (hpc₂.dvd_or_dvd ⟨pderiv 0 γ₂, by linear_combination hW_id⟩).resolve_left hnot_γ
    have hpd_ne : pderiv (0 : Fin 2) c₀₂ ≠ 0 := by
      intro hz
      have hne : c₀₂.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro he
        have : c₀₂ = 0 := support_eq_empty.mp he
        rw [this, degreeOf_zero] at hdc0; omega
      obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image c₀₂.support (fun m => m 0) hne
      have hm0 : m 0 = c₀₂.degreeOf 0 := le_antisymm (le_degreeOf_of_mem_support 0 hm) (by rw [degreeOf_le_iff]; exact hmax)
      have hm0_pos : 1 ≤ m 0 := by omega
      let m' : Fin 2 →₀ ℕ := m - Finsupp.single 0 1
      have hm'_add : m' + Finsupp.single 0 1 = m := by
        ext j; simp only [m', Finsupp.add_apply, Finsupp.tsub_apply]
        fin_cases j
        · change m 0 - (Finsupp.single (0 : Fin 2) 1) 0 + (Finsupp.single (0 : Fin 2) 1) 0 = m 0
          rw [Finsupp.single_eq_same]; omega
        · change m 1 - (Finsupp.single (0 : Fin 2) 1) 1 + (Finsupp.single (0 : Fin 2) 1) 1 = m 1
          rw [Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]; omega
      have hcoeff := congrArg (fun P => P.coeff m') hz
      rw [show (0 : MvPolynomial (Fin 2) K).coeff m' = 0 from rfl, coeff_pderiv, hm'_add] at hcoeff
      exact mul_ne_zero (mem_support_iff.mp hm) (Nat.cast_add_one_ne_zero (m' 0)) hcoeff
    have hpd_lt : (pderiv 0 c₀₂).degreeOf 0 < c₀₂.degreeOf 0 := by
      have hle : (pderiv 0 c₀₂).degreeOf 0 ≤ c₀₂.degreeOf 0 - 1 := by
        rw [degreeOf_le_iff]; intro m hm
        rw [mem_support_iff, coeff_pderiv] at hm
        have hsupp := le_degreeOf_of_mem_support 0 (mem_support_iff.mpr (left_ne_zero_of_mul hm))
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at hsupp; omega
      omega
    obtain ⟨M, hM⟩ := hdvd_pd
    have hM_ne : M ≠ 0 := right_ne_zero_of_mul (hM ▸ hpd_ne)
    have := degreeOf_mul_eq (n := (0 : Fin 2)) hc₂.ne_zero hM_ne
    rw [← hM] at this; omega
  have hκ₂_ne : κ₂ ≠ 0 := by
    have hev := congrArg (aeval (![q, y] : Fin 2 → L)) hW_id
    simp only [map_mul, map_add, hc_qy, mul_zero, zero_add] at hev
    rw [aeval_eq_of_degreeOf_eq_zero hγ1 (f := ![q, y]) (g := ![q, 0])
          (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj),
        aeval_eq_of_degreeOf_eq_zero hW_d1 (f := ![q, y]) (g := ![q, 0])
          (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)] at hev
    have hpd_ne : aeval (![q, y] : Fin 2 → L) (pderiv 0 c₀₂) ≠ 0 := fun hz => by
      rw [hz, mul_zero] at hev; exact heval_q W hW_d1 hW_ne hev.symm
    exact div_ne_zero (neg_ne_zero.mpr hpd_ne) hγ_q
  have hκ₃_ne : κ₃ ≠ 0 := by
    have hev := congrArg (aeval (![y, a₄] : Fin 2 → L)) hW_id
    simp only [map_mul, map_add, hc_ya4, mul_zero, zero_add] at hev
    rw [aeval_eq_of_degreeOf_eq_zero hγ1 (f := ![y, a₄]) (g := ![y, 0])
          (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj),
        aeval_eq_of_degreeOf_eq_zero hW_d1 (f := ![y, a₄]) (g := ![y, 0])
          (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)] at hev
    have hpd_ne : aeval (![y, a₄] : Fin 2 → L) (pderiv 0 c₀₂) ≠ 0 := fun hz => by
      rw [hz, mul_zero] at hev; exact aeval_exit_mv_ne_zero hc₂ hdc0 hdc1 hW_d1 hW_ne hev.symm
    exact div_ne_zero (neg_ne_zero.mpr hpd_ne) hγ_y
  -- Compute `levelDeriv k y` and `levelDeriv k a₄` by differentiating `hc_qy` and `hc_ya4`!
  have hdy : ∀ k : Fin 3,
      levelDeriv k q * aeval (![q, y] : Fin 2 → L) (pderiv 0 c₀₂) +
      levelDeriv k y * aeval (![q, 0] : Fin 2 → L) γ₂ = 0 := fun k => by
    have h := congrArg (levelDeriv k) hc_qy
    rw [levelDeriv_aeval, levelDeriv_zero, Fin.sum_univ_two] at h
    change levelDeriv k q * aeval (![q, y] : Fin 2 → L) (pderiv 0 c₀₂) +
      levelDeriv k y * aeval (![q, y] : Fin 2 → L) γ₂ = 0 at h
    rwa [aeval_eq_of_degreeOf_eq_zero hγ1 (f := ![q, y]) (g := ![q, 0])
      (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)] at h
  have hda₄ : ∀ k : Fin 3,
      levelDeriv k y * aeval (![y, a₄] : Fin 2 → L) (pderiv 0 c₀₂) +
      levelDeriv k a₄ * aeval (![y, 0] : Fin 2 → L) γ₂ = 0 := fun k => by
    have h := congrArg (levelDeriv k) hc_ya4
    rw [levelDeriv_aeval, levelDeriv_zero, Fin.sum_univ_two] at h
    change levelDeriv k y * aeval (![y, a₄] : Fin 2 → L) (pderiv 0 c₀₂) +
      levelDeriv k a₄ * aeval (![y, a₄] : Fin 2 → L) γ₂ = 0 at h
    rwa [aeval_eq_of_degreeOf_eq_zero hγ1 (f := ![y, a₄]) (g := ![y, 0])
      (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)] at h
  have hdy0 : levelDeriv 0 y = 0 := by
    have h := hdy 0
    have hq0 : levelDeriv 0 q = 0 := by dsimp only [q]; rw [levelDeriv_X_emb]; simp
    rw [hq0, zero_mul, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_right hγ_q
  have hdy1 : levelDeriv 1 y = 0 := by
    have h := hdy 1
    have hq1 : levelDeriv 1 q = 0 := by dsimp only [q]; rw [levelDeriv_X_emb]; simp
    rw [hq1, zero_mul, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_right hγ_q
  have hdy2 : levelDeriv 2 y = κ₂ := by
    have h := hdy 2
    have hq2 : levelDeriv 2 q = 1 := by dsimp only [q]; rw [levelDeriv_X_emb]; simp
    rw [hq2, one_mul] at h
    dsimp only [κ₂]; exact (eq_div_iff hγ_q).mpr (by linear_combination h)
  have hda0 : levelDeriv 0 a₄ = 0 := by
    have h := hda₄ 0; rw [hdy0, zero_mul, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_right hγ_y
  have hda1 : levelDeriv 1 a₄ = 0 := by
    have h := hda₄ 1; rw [hdy1, zero_mul, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_right hγ_y
  have hda2 : levelDeriv 2 a₄ = κ₂ * κ₃ := by
    have h := hda₄ 2; rw [hdy2] at h
    dsimp only [κ₃]
    rw [mul_div_assoc', eq_div_iff hγ_y]
    linear_combination h
  exact ⟨hγ_q, hγ_y, hc_qy, hc_ya4, hκ₂_ne, hκ₃_ne, hdy0, hdy1, hdy2, hda0, hda1, hda2⟩

end ExitDerivatives

end

end IntegrableSystems.CubeType.O2ResidualD2Realization
