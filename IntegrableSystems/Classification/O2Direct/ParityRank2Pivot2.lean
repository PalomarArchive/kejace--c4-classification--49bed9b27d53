module

public import IntegrableSystems.Classification.O2Direct.ParityRank2Pivot
public import IntegrableSystems.Classification.O2Direct.IrrClassHelpers

/-!
# O2-PAR2 Case 2 (`s₀ = 2` or `s₇ = 2`): Direct Exclusion

Direct, purely algebraic proof that NO irreducible, full-support, multi-affine GA cube rule of
parity-flattening rank `≤ 2` has pivot rank `2` (`s₀ = 2` or `s₇ = 2`).

## Terminal exclusion via `CubeTypeU0R2.slopePoly_mem_span_of_genericAgree`
The four candidate degree-`2` normal forms (for pairs `(P6, P1)` and `(P4, P3)` with `n = κ y^{±1}`)
all have total degree `≤ 2` and a nonzero coefficient of `X 4`, `X 5`, or `X 6` in `slopePoly P`,
immediately contradicting `slopePoly_mem_span_of_genericAgree` (which requires
`slopePoly P ∈ span {1, X 0, X 2}`).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Direct

open Function Finset MvPolynomial
open ParityPencil

noncomputable section

variable {K : Type*} [Field K]

/-- Any `P` with `PolyMA P`, `P.totalDegree ≤ 2`, `Irreducible P`, `P.vars = univ`, and
`GenericAgree (evalP P)` has `(slopePoly P).coeff (Finsupp.single v 1) = 0` for `v ∈ {4, 5, 6}`! -/
theorem slopePoly_coeff_eq_zero_of_ga_deg2 [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hdeg : P.totalDegree ≤ 2)
    (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P))
    {v : Fin 8} (hv0 : v ≠ 0) (hv2 : v ≠ 2) :
    (slopePoly P).coeff (Finsupp.single v 1) = 0 := by
  obtain ⟨s₀, s₂, s₇, hs⟩ := slopePoly_mem_span_of_genericAgree hirr hMA hdeg hvars hGA
  rw [hs]
  have hne0 : Finsupp.single (0 : Fin 8) 1 ≠ Finsupp.single v 1 := fun h ↦
    hv0 ((Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)).mp h).symm
  have hne2 : Finsupp.single (2 : Fin 8) 1 ≠ Finsupp.single v 1 := fun h ↦
    hv2 ((Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)).mp h).symm
  have hneZ : (0 : Fin 8 →₀ ℕ) ≠ Finsupp.single v 1 :=
    (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
    MvPolynomial.coeff_C, ite_eq_right hne0, ite_eq_right hne2, ite_eq_right hneZ, mul_zero, add_zero]

/-- **Case 2 terminal exclusion (P6, P1), `+` sign**:
`P = (a X₀ + b - X₆)(X₂ - X₃) - κ (X₄ - X₅)(c X₇ + d - X₁)` with `c * κ ≠ 0` CANNOT be an
irreducible, full-support GA rule! -/
theorem not_ga_pivot2_P6_P1_plus [Infinite K] (a b c d κ : K) (hc : c ≠ 0) (hκ : κ ≠ 0)
    (hirr : Irreducible (((C a * X 0 + C b - X 6) * (X 2 - X 3) -
        C κ * (X 4 - X 5) * (C c * X 7 + C d - X 1)) : MvPolynomial (Fin 8) K))
    (hvars : (((C a * X 0 + C b - X 6) * (X 2 - X 3) -
        C κ * (X 4 - X 5) * (C c * X 7 + C d - X 1)) : MvPolynomial (Fin 8) K).vars = Finset.univ)
    (hGA : GenericAgree (evalP (((C a * X 0 + C b - X 6) * (X 2 - X 3) -
        C κ * (X 4 - X 5) * (C c * X 7 + C d - X 1)) : MvPolynomial (Fin 8) K))) : False := by
  set P : MvPolynomial (Fin 8) K :=
    (C a * X 0 + C b - X 6) * (X 2 - X 3) - C κ * (X 4 - X 5) * (C c * X 7 + C d - X 1)
  have hMA : PolyMA P := by
    intro v
    have hd : P.totalDegree ≤ 2 := by
      have h1 : ((C a * X 0 + C b - X 6 : MvPolynomial (Fin 8) K) * (X 2 - X 3)).totalDegree ≤ 2 :=
        (totalDegree_mul _ _).trans (by
          have ha : (C a * X 0 + C b - X 6 : MvPolynomial (Fin 8) K).totalDegree ≤ 1 :=
            (totalDegree_sub _ _).trans (max_le
              ((totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp)) (by simp)))
              (by simp))
          have hb : (X 2 - X 3 : MvPolynomial (Fin 8) K).totalDegree ≤ 1 :=
            (totalDegree_sub _ _).trans (max_le (by simp) (by simp))
          omega)
      have h2 : (C κ * (X 4 - X 5 : MvPolynomial (Fin 8) K) * (C c * X 7 + C d - X 1)).totalDegree ≤ 2 :=
        (totalDegree_mul _ _).trans (by
          have ha : (C κ * (X 4 - X 5 : MvPolynomial (Fin 8) K)).totalDegree ≤ 1 :=
            (totalDegree_mul _ _).trans (by
              have : (X 4 - X 5 : MvPolynomial (Fin 8) K).totalDegree ≤ 1 :=
                (totalDegree_sub _ _).trans (max_le (by simp) (by simp))
              simp; omega)
          have hb : (C c * X 7 + C d - X 1 : MvPolynomial (Fin 8) K).totalDegree ≤ 1 :=
            (totalDegree_sub _ _).trans (max_le
              ((totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp)) (by simp)))
              (by simp))
          omega)
      exact (totalDegree_sub _ _).trans (max_le h1 h2)
    -- Actually check degree in each variable directly via `pderiv_X` or `degreeOf_sub_le`!
    have hX : ∀ i : Fin 8, (X i : MvPolynomial (Fin 8) K).degreeOf v = if v = i then 1 else 0 := by
      intro i; rw [degreeOf_X]
    refine (degreeOf_sub_le v _ _).trans (max_le ?_ ?_)
    · refine (degreeOf_mul_le v _ _).trans ?_
      have h1 : (C a * X 0 + C b - X 6 : MvPolynomial (Fin 8) K).degreeOf v ≤ if v = 0 ∨ v = 6 then 1 else 0 := by
        refine (degreeOf_sub_le v _ _).trans (max_le ?_ ?_)
        · refine (degreeOf_add_le v _ _).trans (max_le ?_ (by simp))
          refine (degreeOf_C_mul_le _ _ _).trans ?_
          rw [hX 0]; split_ifs <;> omega
        · rw [hX 6]; split_ifs <;> omega
      have h2 : (X 2 - X 3 : MvPolynomial (Fin 8) K).degreeOf v ≤ if v = 2 ∨ v = 3 then 1 else 0 := by
        refine (degreeOf_sub_le v _ _).trans (max_le ?_ ?_) <;> (rw [hX]; split_ifs <;> omega)
      fin_cases v <;> simp at h1 h2 ⊢ <;> omega
    · refine (degreeOf_mul_le v _ _).trans ?_
      have h1 : (C κ * (X 4 - X 5 : MvPolynomial (Fin 8) K)).degreeOf v ≤ if v = 4 ∨ v = 5 then 1 else 0 := by
        refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_sub_le v _ _).trans (max_le ?_ ?_)) <;>
          (rw [hX]; split_ifs <;> omega)
      have h2 : (C c * X 7 + C d - X 1 : MvPolynomial (Fin 8) K).degreeOf v ≤ if v = 7 ∨ v = 1 then 1 else 0 := by
        refine (degreeOf_sub_le v _ _).trans (max_le ?_ ?_)
        · refine (degreeOf_add_le v _ _).trans (max_le ?_ (by simp))
          refine (degreeOf_C_mul_le _ _ _).trans ?_
          rw [hX 7]; split_ifs <;> omega
        · rw [hX 1]; split_ifs <;> omega
      fin_cases v <;> simp at h1 h2 ⊢ <;> omega
  have hdeg : P.totalDegree ≤ 2 := by
    have h1 : ((C a * X 0 + C b - X 6 : MvPolynomial (Fin 8) K) * (X 2 - X 3)).totalDegree ≤ 2 :=
      (totalDegree_mul _ _).trans (by
        have ha : (C a * X 0 + C b - X 6 : MvPolynomial (Fin 8) K).totalDegree ≤ 1 :=
          (totalDegree_sub _ _).trans (max_le
            ((totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp)) (by simp)))
            (by simp))
        have hb : (X 2 - X 3 : MvPolynomial (Fin 8) K).totalDegree ≤ 1 :=
          (totalDegree_sub _ _).trans (max_le (by simp) (by simp))
        omega)
    have h2 : (C κ * (X 4 - X 5 : MvPolynomial (Fin 8) K) * (C c * X 7 + C d - X 1)).totalDegree ≤ 2 :=
      (totalDegree_mul _ _).trans (by
        have ha : (C κ * (X 4 - X 5 : MvPolynomial (Fin 8) K)).totalDegree ≤ 1 :=
          (totalDegree_mul _ _).trans (by
            have : (X 4 - X 5 : MvPolynomial (Fin 8) K).totalDegree ≤ 1 :=
              (totalDegree_sub _ _).trans (max_le (by simp) (by simp))
            simp; omega)
        have hb : (C c * X 7 + C d - X 1 : MvPolynomial (Fin 8) K).totalDegree ≤ 1 :=
          (totalDegree_sub _ _).trans (max_le
            ((totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp)) (by simp)))
            (by simp))
        omega)
    exact (totalDegree_sub _ _).trans (max_le h1 h2)
  have h0 := slopePoly_coeff_eq_zero_of_ga_deg2 hirr hMA hdeg hvars hGA
    (v := 4) (by decide) (by decide)
  -- Compute `slopePoly P = pderiv 7 P = -C (κ * c) * (X 4 - X 5)`!
  have hsl : slopePoly P = -C (κ * c) * (X 4 - X 5) := by
    have hsp : slopePoly P = pderiv 7 P := by
      refine MvPolynomial.funext fun z ↦ ?_
      rw [eval_slopePoly, slope, evalP, evalP]
      have h7 := eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)
      have hcon : ∀ Q : MvPolynomial (Fin 8) K, (7 : Fin 8) ∉ Q.vars →
          ∀ t : K, MvPolynomial.eval (update z 7 t) Q = MvPolynomial.eval z Q := fun Q h7Q t ↦
        eval_congr_vars fun v hv ↦ update_of_ne (show v ≠ 7 from fun h ↦ h7Q (h ▸ hv)) t z
      conv_lhs => rw [h7]
      simp only [map_add, map_mul, eval_X, update_self,
        hcon _ (notMem_vars_pderiv_of_deg_le_one (hMA 7)),
        hcon _ (notMem_vars_evalVarZero 7 P)]
      ring
    rw [hsp]
    simp only [P, map_sub, map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X,
      Pi.single_apply, show (0 : Fin 8) ≠ 7 by decide, show (1 : Fin 8) ≠ 7 by decide,
      show (2 : Fin 8) ≠ 7 by decide, show (3 : Fin 8) ≠ 7 by decide,
      show (4 : Fin 8) ≠ 7 by decide, show (5 : Fin 8) ≠ 7 by decide,
      show (6 : Fin 8) ≠ 7 by decide, ↓reduceIte, mul_one, mul_zero, add_zero, sub_self, map_mul]
    ring
  rw [hsl] at h0
  have hval : (-C (κ * c) * (X 4 - X 5 : MvPolynomial (Fin 8) K)).coeff (Finsupp.single 4 1) = -(κ * c) := by
    rw [← map_neg, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sub, MvPolynomial.coeff_X,
      MvPolynomial.coeff_X, ite_eq_left rfl,
      ite_eq_right (fun h ↦ absurd ((Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)).mp h) (by decide))]
    ring
  rw [hval, neg_eq_zero] at h0
  exact mul_ne_zero hκ hc h0

/-- Helper: `slopePoly P = pderiv 7 P` for any multi-affine polynomial `P` over an infinite field. -/
theorem slopePoly_eq_pderiv7 [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) :
    slopePoly P = pderiv 7 P := by
  refine MvPolynomial.funext fun z ↦ ?_
  rw [eval_slopePoly, slope, evalP, evalP]
  have h7 := eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)
  have hcon : ∀ Q : MvPolynomial (Fin 8) K, (7 : Fin 8) ∉ Q.vars →
      ∀ t : K, MvPolynomial.eval (update z 7 t) Q = MvPolynomial.eval z Q := fun Q h7Q t ↦
    eval_congr_vars fun v hv ↦ update_of_ne (show v ≠ 7 from fun h ↦ h7Q (h ▸ hv)) t z
  conv_lhs => rw [h7]
  simp only [map_add, map_mul, eval_X, update_self,
    hcon _ (notMem_vars_pderiv_of_deg_le_one (hMA 7)),
    hcon _ (notMem_vars_evalVarZero 7 P)]
  ring

/-- Helper: a sum of two products of disjoint affine-linear factors in `Fin 8` is multi-affine of
total degree `≤ 2`. -/
private theorem polyMA_and_deg2_of_two_lin_prods {L1 L2 M1 M2 : MvPolynomial (Fin 8) K}
    (hL1 : L1.totalDegree ≤ 1) (hL2 : L2.totalDegree ≤ 1)
    (hM1 : M1.totalDegree ≤ 1) (hM2 : M2.totalDegree ≤ 1)
    (hdisjL : Disjoint L1.vars L2.vars) (hdisjM : Disjoint M1.vars M2.vars) :
    PolyMA (L1 * L2 - M1 * M2) ∧ (L1 * L2 - M1 * M2).totalDegree ≤ 2 := by
  have hMA_prod : ∀ A B : MvPolynomial (Fin 8) K,
      A.totalDegree ≤ 1 → B.totalDegree ≤ 1 → Disjoint A.vars B.vars → PolyMA (A * B) := by
    intro A B hA hB hdisj v
    refine (degreeOf_mul_le v A B).trans ?_
    by_cases hvA : v ∈ A.vars
    · have hvB : v ∉ B.vars := Finset.disjoint_left.mp hdisj hvA
      have hB0 : B.degreeOf v = 0 := by
        by_contra hne; exact hvB (mem_vars_iff_degreeOf_ne_zero.mpr hne)
      have hA1 : A.degreeOf v ≤ 1 := (degreeOf_le_totalDegree A v).trans hA
      omega
    · have hA0 : A.degreeOf v = 0 := by
        by_contra hne; exact hvA (mem_vars_iff_degreeOf_ne_zero.mpr hne)
      have hB1 : B.degreeOf v ≤ 1 := (degreeOf_le_totalDegree B v).trans hB
      omega
  refine ⟨fun v ↦ (degreeOf_sub_le v _ _).trans
    (max_le (hMA_prod L1 L2 hL1 hL2 hdisjL v) (hMA_prod M1 M2 hM1 hM2 hdisjM v)),
    (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans (by omega))
      ((totalDegree_mul _ _).trans (by omega)))⟩

/-- **Case 2 terminal exclusion (P6, P1), `−` sign**:
`P = (a X₀ + b - X₆)(c X₇ + d - X₁) - κ (X₄ - X₅)(X₂ - X₃)` (`c, κ ≠ 0`) CANNOT be GA!
Actually `(a X₀ + b - X₆)(c X₇ + d - X₁) - κ (X₄ - X₅)(X₂ - X₃)` has `slopePoly P = c (a X₀ + b - X₆)`
whose `X₆` coefficient is `-c ≠ 0`! -/
theorem not_ga_pivot2_P6_P1_minus [Infinite K] (a b c d κ : K) (hc : c ≠ 0)
    (hirr : Irreducible (((C a * X 0 + C b - X 6) * (C c * X 7 + C d - X 1) -
        C κ * (X 4 - X 5) * (X 2 - X 3)) : MvPolynomial (Fin 8) K))
    (hvars : (((C a * X 0 + C b - X 6) * (C c * X 7 + C d - X 1) -
        C κ * (X 4 - X 5) * (X 2 - X 3)) : MvPolynomial (Fin 8) K).vars = Finset.univ)
    (hGA : GenericAgree (evalP (((C a * X 0 + C b - X 6) * (C c * X 7 + C d - X 1) -
        C κ * (X 4 - X 5) * (X 2 - X 3)) : MvPolynomial (Fin 8) K))) : False := by
  set P : MvPolynomial (Fin 8) K :=
    (C a * X 0 + C b - X 6) * (C c * X 7 + C d - X 1) - (C κ * (X 4 - X 5)) * (X 2 - X 3)
  have h1 : (C a * X 0 + C b - X 6 : MvPolynomial (Fin 8) K).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
      (max_le ((totalDegree_mul _ _).trans (by simp)) (by simp))) (by simp))
  have h2 : (C c * X 7 + C d - X 1 : MvPolynomial (Fin 8) K).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
      (max_le ((totalDegree_mul _ _).trans (by simp)) (by simp))) (by simp))
  have h3 : (C κ * (X 4 - X 5 : MvPolynomial (Fin 8) K)).totalDegree ≤ 1 :=
    (totalDegree_mul _ _).trans (by
      have : (X 4 - X 5 : MvPolynomial (Fin 8) K).totalDegree ≤ 1 :=
        (totalDegree_sub _ _).trans (max_le (by simp) (by simp))
      simp; omega)
  have h4 : (X 2 - X 3 : MvPolynomial (Fin 8) K).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (by simp) (by simp))
  have hv1 : (C a * X 0 + C b - X 6 : MvPolynomial (Fin 8) K).vars ⊆ {0, 6} := by
    classical
    refine (vars_sub_subset _).trans (union_subset ?_ (by simp))
    exact (vars_add_subset _ _).trans (union_subset ((vars_mul _ _).trans (by simp)) (by simp))
  have hv2 : (C c * X 7 + C d - X 1 : MvPolynomial (Fin 8) K).vars ⊆ {1, 7} := by
    classical
    refine (vars_sub_subset _).trans (union_subset ?_ (by simp))
    exact (vars_add_subset _ _).trans (union_subset ((vars_mul _ _).trans (by simp)) (by simp))
  have hv3 : (C κ * (X 4 - X 5 : MvPolynomial (Fin 8) K)).vars ⊆ {4, 5} := by
    classical
    exact (vars_mul _ _).trans (union_subset (by simp) ((vars_sub_subset _).trans (by simp)))
  have hv4 : (X 2 - X 3 : MvPolynomial (Fin 8) K).vars ⊆ {2, 3} := by
    classical
    exact (vars_sub_subset _).trans (by simp)
  obtain ⟨hMA, hdeg⟩ := polyMA_and_deg2_of_two_lin_prods h1 h2 h3 h4
    (Disjoint.mono hv1 hv2 (by decide))
    (Disjoint.mono hv3 hv4 (by decide))
  have h0 := slopePoly_coeff_eq_zero_of_ga_deg2 hirr hMA hdeg hvars hGA
    (v := 6) (by decide) (by decide)
  rw [slopePoly_eq_pderiv7 hMA] at h0
  have hp7 : pderiv 7 P = C c * (C a * X 0 + C b - X 6) := by
    simp only [P, map_sub, map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X,
      Pi.single_apply, show (0 : Fin 8) ≠ 7 by decide, show (1 : Fin 8) ≠ 7 by decide,
      show (2 : Fin 8) ≠ 7 by decide, show (3 : Fin 8) ≠ 7 by decide,
      show (4 : Fin 8) ≠ 7 by decide, show (5 : Fin 8) ≠ 7 by decide,
      show (6 : Fin 8) ≠ 7 by decide, ↓reduceIte, mul_one, mul_zero, add_zero, sub_self]
    ring
  rw [hp7] at h0
  have hval : (C c * (C a * X 0 + C b - X 6 : MvPolynomial (Fin 8) K)).coeff (Finsupp.single 6 1) = -c := by
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_C, MvPolynomial.coeff_X,
      ite_eq_left rfl,
      ite_eq_right (fun h ↦ absurd ((Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)).mp h) (by decide)),
      ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero).symm]
    ring
  rw [hval, neg_eq_zero] at h0
  exact hc h0

/-- **Case 2 terminal exclusion (P4, P3), `+` sign**:
`P = (a X₀ + b - X₄)(X₁ - X₂) - κ (X₅ - X₆)(c X₇ + d - X₃)` (`c, κ ≠ 0`) CANNOT be GA! -/
theorem not_ga_pivot2_P4_P3_plus [Infinite K] (a b c d κ : K) (hc : c ≠ 0) (hκ : κ ≠ 0)
    (hirr : Irreducible (((C a * X 0 + C b - X 4) * (X 1 - X 2) -
        C κ * (X 5 - X 6) * (C c * X 7 + C d - X 3)) : MvPolynomial (Fin 8) K))
    (hvars : (((C a * X 0 + C b - X 4) * (X 1 - X 2) -
        C κ * (X 5 - X 6) * (C c * X 7 + C d - X 3)) : MvPolynomial (Fin 8) K).vars = Finset.univ)
    (hGA : GenericAgree (evalP (((C a * X 0 + C b - X 4) * (X 1 - X 2) -
        C κ * (X 5 - X 6) * (C c * X 7 + C d - X 3)) : MvPolynomial (Fin 8) K))) : False := by
  set P : MvPolynomial (Fin 8) K :=
    (C a * X 0 + C b - X 4) * (X 1 - X 2) - (C κ * (X 5 - X 6)) * (C c * X 7 + C d - X 3)
  have h1 : (C a * X 0 + C b - X 4 : MvPolynomial (Fin 8) K).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
      (max_le ((totalDegree_mul _ _).trans (by simp)) (by simp))) (by simp))
  have h2 : (X 1 - X 2 : MvPolynomial (Fin 8) K).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (by simp) (by simp))
  have h3 : (C κ * (X 5 - X 6 : MvPolynomial (Fin 8) K)).totalDegree ≤ 1 :=
    (totalDegree_mul _ _).trans (by
      have : (X 5 - X 6 : MvPolynomial (Fin 8) K).totalDegree ≤ 1 :=
        (totalDegree_sub _ _).trans (max_le (by simp) (by simp))
      simp; omega)
  have h4 : (C c * X 7 + C d - X 3 : MvPolynomial (Fin 8) K).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
      (max_le ((totalDegree_mul _ _).trans (by simp)) (by simp))) (by simp))
  have hv1 : (C a * X 0 + C b - X 4 : MvPolynomial (Fin 8) K).vars ⊆ {0, 4} := by
    classical
    refine (vars_sub_subset _).trans (union_subset ?_ (by simp))
    exact (vars_add_subset _ _).trans (union_subset ((vars_mul _ _).trans (by simp)) (by simp))
  have hv2 : (X 1 - X 2 : MvPolynomial (Fin 8) K).vars ⊆ {1, 2} := by
    classical exact (vars_sub_subset _).trans (by simp)
  have hv3 : (C κ * (X 5 - X 6 : MvPolynomial (Fin 8) K)).vars ⊆ {5, 6} := by
    classical
    exact (vars_mul _ _).trans (union_subset (by simp) ((vars_sub_subset _).trans (by simp)))
  have hv4 : (C c * X 7 + C d - X 3 : MvPolynomial (Fin 8) K).vars ⊆ {3, 7} := by
    classical
    refine (vars_sub_subset _).trans (union_subset ?_ (by simp))
    exact (vars_add_subset _ _).trans (union_subset ((vars_mul _ _).trans (by simp)) (by simp))
  obtain ⟨hMA, hdeg⟩ := polyMA_and_deg2_of_two_lin_prods h1 h2 h3 h4
    (Disjoint.mono hv1 hv2 (by decide))
    (Disjoint.mono hv3 hv4 (by decide))
  have h0 := slopePoly_coeff_eq_zero_of_ga_deg2 hirr hMA hdeg hvars hGA
    (v := 5) (by decide) (by decide)
  rw [slopePoly_eq_pderiv7 hMA] at h0
  have hp7 : pderiv 7 P = -C (κ * c) * (X 5 - X 6) := by
    simp only [P, map_sub, map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X,
      Pi.single_apply, show (0 : Fin 8) ≠ 7 by decide, show (1 : Fin 8) ≠ 7 by decide,
      show (2 : Fin 8) ≠ 7 by decide, show (3 : Fin 8) ≠ 7 by decide,
      show (4 : Fin 8) ≠ 7 by decide, show (5 : Fin 8) ≠ 7 by decide,
      show (6 : Fin 8) ≠ 7 by decide, ↓reduceIte, mul_one, mul_zero, add_zero, sub_self, map_mul]
    ring
  rw [hp7] at h0
  have hval : (-C (κ * c) * (X 5 - X 6 : MvPolynomial (Fin 8) K)).coeff (Finsupp.single 5 1) = -(κ * c) := by
    rw [← map_neg, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sub, MvPolynomial.coeff_X,
      MvPolynomial.coeff_X, ite_eq_left rfl,
      ite_eq_right (fun h ↦ absurd ((Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)).mp h) (by decide))]
    ring
  rw [hval, neg_eq_zero] at h0
  exact mul_ne_zero hκ hc h0

/-- **Case 2 terminal exclusion (P4, P3), `−` sign**:
`P = (a X₀ + b - X₄)(c X₇ + d - X₃) - κ (X₅ - X₆)(X₁ - X₂)` (`c ≠ 0`) CANNOT be GA! -/
theorem not_ga_pivot2_P4_P3_minus [Infinite K] (a b c d κ : K) (hc : c ≠ 0)
    (hirr : Irreducible (((C a * X 0 + C b - X 4) * (C c * X 7 + C d - X 3) -
        C κ * (X 5 - X 6) * (X 1 - X 2)) : MvPolynomial (Fin 8) K))
    (hvars : (((C a * X 0 + C b - X 4) * (C c * X 7 + C d - X 3) -
        C κ * (X 5 - X 6) * (X 1 - X 2)) : MvPolynomial (Fin 8) K).vars = Finset.univ)
    (hGA : GenericAgree (evalP (((C a * X 0 + C b - X 4) * (C c * X 7 + C d - X 3) -
        C κ * (X 5 - X 6) * (X 1 - X 2)) : MvPolynomial (Fin 8) K))) : False := by
  set P : MvPolynomial (Fin 8) K :=
    (C a * X 0 + C b - X 4) * (C c * X 7 + C d - X 3) - (C κ * (X 5 - X 6)) * (X 1 - X 2)
  have h1 : (C a * X 0 + C b - X 4 : MvPolynomial (Fin 8) K).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
      (max_le ((totalDegree_mul _ _).trans (by simp)) (by simp))) (by simp))
  have h2 : (C c * X 7 + C d - X 3 : MvPolynomial (Fin 8) K).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
      (max_le ((totalDegree_mul _ _).trans (by simp)) (by simp))) (by simp))
  have h3 : (C κ * (X 5 - X 6 : MvPolynomial (Fin 8) K)).totalDegree ≤ 1 :=
    (totalDegree_mul _ _).trans (by
      have : (X 5 - X 6 : MvPolynomial (Fin 8) K).totalDegree ≤ 1 :=
        (totalDegree_sub _ _).trans (max_le (by simp) (by simp))
      simp; omega)
  have h4 : (X 1 - X 2 : MvPolynomial (Fin 8) K).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (by simp) (by simp))
  have hv1 : (C a * X 0 + C b - X 4 : MvPolynomial (Fin 8) K).vars ⊆ {0, 4} := by
    classical
    refine (vars_sub_subset _).trans (union_subset ?_ (by simp))
    exact (vars_add_subset _ _).trans (union_subset ((vars_mul _ _).trans (by simp)) (by simp))
  have hv2 : (C c * X 7 + C d - X 3 : MvPolynomial (Fin 8) K).vars ⊆ {3, 7} := by
    classical
    refine (vars_sub_subset _).trans (union_subset ?_ (by simp))
    exact (vars_add_subset _ _).trans (union_subset ((vars_mul _ _).trans (by simp)) (by simp))
  have hv3 : (C κ * (X 5 - X 6 : MvPolynomial (Fin 8) K)).vars ⊆ {5, 6} := by
    classical
    exact (vars_mul _ _).trans (union_subset (by simp) ((vars_sub_subset _).trans (by simp)))
  have hv4 : (X 1 - X 2 : MvPolynomial (Fin 8) K).vars ⊆ {1, 2} := by
    classical exact (vars_sub_subset _).trans (by simp)
  obtain ⟨hMA, hdeg⟩ := polyMA_and_deg2_of_two_lin_prods h1 h2 h3 h4
    (Disjoint.mono hv1 hv2 (by decide))
    (Disjoint.mono hv3 hv4 (by decide))
  have h0 := slopePoly_coeff_eq_zero_of_ga_deg2 hirr hMA hdeg hvars hGA
    (v := 4) (by decide) (by decide)
  rw [slopePoly_eq_pderiv7 hMA] at h0
  have hp7 : pderiv 7 P = C c * (C a * X 0 + C b - X 4) := by
    simp only [P, map_sub, map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X,
      Pi.single_apply, show (0 : Fin 8) ≠ 7 by decide, show (1 : Fin 8) ≠ 7 by decide,
      show (2 : Fin 8) ≠ 7 by decide, show (3 : Fin 8) ≠ 7 by decide,
      show (4 : Fin 8) ≠ 7 by decide, show (5 : Fin 8) ≠ 7 by decide,
      show (6 : Fin 8) ≠ 7 by decide, ↓reduceIte, mul_one, mul_zero, add_zero, sub_self]
    ring
  rw [hp7] at h0
  have hval : (C c * (C a * X 0 + C b - X 4 : MvPolynomial (Fin 8) K)).coeff (Finsupp.single 4 1) = -c := by
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_C, MvPolynomial.coeff_X,
      ite_eq_left rfl,
      ite_eq_right (fun h ↦ absurd ((Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)).mp h) (by decide)),
      ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero).symm]
    ring
  rw [hval, neg_eq_zero] at h0
  exact hc h0

end

end IntegrableSystems.CubeType.O2Direct
