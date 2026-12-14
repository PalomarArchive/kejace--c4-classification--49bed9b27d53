module

public import IntegrableSystems.Classification.CubeTypeO2ResidualD2MovingSetup
public import IntegrableSystems.Classification.CubeTypeO2ResidualWeightedBetaAssembly

/-!
# Bridge from `IsD2Const00Shape` to Constant-Exit Zero-Gradient Data

Connects the constant-exit `(0, 0)` D2 normal shape (`O2ResidualD2Moving.IsD2Const00Shape R`)
returned by `O2ResidualD2Complement.exists_normal_frame_d1_or_d2const00` directly to the
hypotheses of `O2ResidualWeightedBetaAssembly.hasConstantExitZeroGrad_of_goodRule_constantExit`
and `O2ResidualWeightedZeroGrad.false_of_goodRule_constantExit_zeroGrad`:

* `exists_constantExit_data_of_d2Const00Shape`: any multiaffine `R` with `IsD2Const00Shape R`
  has an explicit constant exit `y₀ : K` satisfying `HasLowerPivotNonzero R`,
  `HasDoublySingularUpperPivot R y₀`, and `rename levelMap (evalAtExit R y₀) = 0`.
* `exists_constantExit_zeroGrad_of_d2Const00Shape`: combining the above with the unconditionally
  proved `O2ResidualWeightedBetaAssembly.hasConstantExitZeroGrad_of_goodRule_constantExit`,
  every `GoodRule R` with `IsD2Const00Shape R` has `∃ y₀, HasLowerPivotNonzero R ∧
  HasDoublySingularUpperPivot R y₀ ∧ HasConstantExitZeroGrad R y₀`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ResidualD2Const00Bridge

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2Residual
open IntegrableSystems.CubeType.O2ResidualFactors
open IntegrableSystems.CubeType.O2ResidualPivot
open IntegrableSystems.CubeType.O2ResidualD1Reduction
open IntegrableSystems.CubeType.O2ResidualD2Moving
open IntegrableSystems.CubeType.O2ResidualWeightedNormal
open IntegrableSystems.CubeType.O2ResidualWeightedBetaAssembly
open IntegrableSystems.CubeType.O2ConjS2

noncomputable section

variable {K : Type*} [Field K]

/-- A polynomial `P : MvPolynomial (Fin 2) K` with `P.degreeOf 0 = 0` and `P.degreeOf 1 = 1`
has the affine form `C a * (X 1 - C y₀)` with `a ≠ 0`. -/
private theorem linear_var1_form {P : MvPolynomial (Fin 2) K}
    (hd0 : P.degreeOf 0 = 0) (hd1 : P.degreeOf 1 = 1) :
    ∃ (a y₀ : K), a ≠ 0 ∧ P = C a * (X 1 - C y₀) := by
  let e1 : Fin 2 →₀ ℕ := Finsupp.single 1 1
  let a : K := P.coeff e1
  let b : K := P.coeff 0
  have hP : P = C a * X 1 + C b := by
    have hrhs : C a * X 1 + C b = monomial e1 a + monomial 0 b := by
      simp only [e1, C_mul_X_eq_monomial]
      rw [C_apply]
    rw [hrhs]
    ext m
    have hadd : (monomial e1 a + monomial 0 b).coeff m =
        (monomial e1 a).coeff m + (monomial 0 b).coeff m := rfl
    rw [hadd, coeff_monomial, coeff_monomial]
    by_cases hm : m 0 = 0 ∧ m 1 ≤ 1
    · obtain ⟨hm0, hm1⟩ := hm
      rcases (by omega : m 1 = 0 ∨ m 1 = 1) with h1 | h1
      · have hmeq : m = 0 := by ext i; fin_cases i <;> simp [hm0, h1]
        subst hmeq
        simp [e1, b, Finsupp.ext_iff, Fin.forall_fin_succ]
      · have hmeq : m = e1 := by ext i; fin_cases i <;> simp [e1, hm0, h1]
        subst hmeq
        simp [e1, a, Finsupp.ext_iff, Fin.forall_fin_succ]
    · have hPm : P.coeff m = 0 := by
        by_contra hne
        have hmem := mem_support_iff.mpr hne
        have h0 := le_trans (le_degreeOf_of_mem_support 0 hmem) (le_of_eq hd0)
        have h1 := le_trans (le_degreeOf_of_mem_support 1 hmem) (le_of_eq hd1)
        exact hm ⟨Nat.eq_zero_of_le_zero h0, h1⟩
      have hne1 : e1 ≠ m := fun h => hm (by rw [← h]; simp [e1])
      have hne0 : (0 : Fin 2 →₀ ℕ) ≠ m := fun h => hm (by rw [← h]; simp)
      rw [hPm, ite_eq_right_iff.mpr (fun h => absurd h hne1),
        ite_eq_right_iff.mpr (fun h => absurd h hne0), add_zero]
  have ha : a ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul, zero_add] at hP
    rw [hP, degreeOf_C] at hd1
    omega
  refine ⟨a, -b / a, ha, ?_⟩
  rw [hP]
  have hmul : (C a * C (-b / a) : MvPolynomial (Fin 2) K) = C (-b) := by
    rw [← map_mul, mul_div_cancel₀ _ ha]
  rw [mul_sub, hmul, map_neg, sub_neg_eq_add]

/-- Every multiaffine rule `R` with `IsD2Const00Shape R` has an explicit constant exit `y₀ : K`
with nonzero lower pivot, doubly singular upper pivot, and vanishing level specialization. -/
theorem exists_constantExit_data_of_d2Const00Shape {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (h00 : IsD2Const00Shape R) :
    ∃ y₀ : K,
      HasLowerPivotNonzero R ∧
      HasDoublySingularUpperPivot R y₀ ∧
      rename levelMap (evalAtExit R y₀) = 0 := by
  obtain ⟨S₀, c₀, ς₂, hfac, hS₀, _, hc₀, _, hς₂_ne,
    S₀₂, c₀₂, ς'', _, _, _, _, hdc1, hdc0, _, _, hc_eq, hς_eq, _, _⟩ := h00
  obtain ⟨a, y₀, ha_ne, hc₀₂_eq⟩ := linear_var1_form hdc0 hdc1
  have hS₀_ren_ne : rename embLeft S₀ ≠ 0 := fun h0 =>
    hS₀.ne_zero (rename_injective embLeft (by decide) (h0.trans (map_zero _).symm))
  have hς₂_ren_ne : rename embMid ς₂ ≠ 0 := fun h0 =>
    hς₂_ne (rename_injective embMid (by decide) (h0.trans (map_zero _).symm))
  -- `rename embRight c₀ = C a * (X 3 - C y₀)`
  have hrenR : rename embRight c₀ = C a * (X 3 - C y₀) := by
    rw [hc_eq, hc₀₂_eq, rename_rename]
    simp only [map_mul, map_sub, rename_C, rename_X]
    have hidx : (embRight ∘ midToRight) (1 : Fin 2) = 3 := by decide
    rw [hidx]
  -- `rename embMid c₀₂ = C a * (X 2 - C y₀)`
  have hrenM_c : rename embMid c₀₂ = C a * (X 2 - C y₀) := by
    rw [hc₀₂_eq]
    simp only [map_mul, map_sub, rename_C, rename_X]
    have hidx : embMid (1 : Fin 2) = 2 := by decide
    rw [hidx]
  -- `rename levelMap7 (pivot7Free R) = rename embLeft S₀ * rename embMid ς₂ * C a`
  have hpiv7_eq : rename levelMap7 (pivot7Free R) =
      rename embLeft S₀ * rename embMid ς₂ * C a := by
    rw [← pderiv_3_levelPoly hR, hfac, hrenR]
    have hpdL : pderiv (3 : Fin 4) (rename embLeft S₀) = 0 := by
      rw [pderiv_rename_fin]
      exact Finset.sum_eq_zero fun i _ => by fin_cases i <;> simp [embLeft]
    have hpdM : pderiv (3 : Fin 4) (rename embMid ς₂) = 0 := by
      rw [pderiv_rename_fin]
      exact Finset.sum_eq_zero fun i _ => by fin_cases i <;> simp [embMid]
    simp only [Derivation.leibniz, smul_eq_mul, hpdL, hpdM, map_sub, pderiv_C, pderiv_X,
      Pi.single_eq_same, mul_zero, add_zero, sub_zero, mul_one]
  -- `rename levelMap (pderiv 7 R) = rename levelMap7 (pivot7Free R)`
  have hpiv_map : rename levelMap (pderiv 7 R) = rename levelMap7 (pivot7Free R) := by
    have h7 := eq_X7_mul_pivot7Free_add_const7Free hR
    have hpd : pderiv (7 : Fin 8) R = rename Fin.castSucc (pivot7Free R) := by
      conv_lhs => rw [h7]
      have hfree : ∀ P : MvPolynomial (Fin 7) K,
          pderiv (7 : Fin 8) (rename Fin.castSucc P) = 0 := fun P => by
        rw [pderiv_rename_fin]
        exact Finset.sum_eq_zero fun i _ => by
          have : Fin.castSucc i ≠ (7 : Fin 8) := Fin.castSucc_ne_last i
          simp [this]
      simp [Derivation.leibniz, hfree]
    rw [hpd, rename_rename]
    have hcomp : levelMap ∘ Fin.castSucc = levelMap7 := by funext i; fin_cases i <;> rfl
    rw [hcomp]
  refine ⟨y₀, ?_, ?_, ?_⟩
  · -- 1. `HasLowerPivotNonzero R`
    unfold HasLowerPivotNonzero
    rw [hpiv_map, hpiv7_eq]
    exact mul_ne_zero (mul_ne_zero hS₀_ren_ne hς₂_ren_ne) (C_ne_zero.mpr ha_ne)
  · -- 2. `HasDoublySingularUpperPivot R y₀`
    unfold HasDoublySingularUpperPivot
    have hvec : (![X 1, X 2, X 2, X 2, C y₀, C y₀, C y₀] : Fin 7 → MvPolynomial (Fin 3) K) =
        (![X 1, X 2, C y₀, 0] : Fin 4 → MvPolynomial (Fin 3) K) ∘ levelMap7 := by
      funext i; fin_cases i <;> rfl
    rw [hvec, ← aeval_rename, hpiv7_eq, hς_eq]
    simp only [map_mul, hrenM_c, map_sub, aeval_X, aeval_C]
    have h2 : (![X 1, X 2, C y₀, 0] : Fin 4 → MvPolynomial (Fin 3) K) 2 = C y₀ := rfl
    rw [h2, MvPolynomial.algebraMap_eq, sub_self, mul_zero, mul_zero, zero_mul, mul_zero, zero_mul]
  · -- 3. `rename levelMap (evalAtExit R y₀) = 0`
    rw [evalAtExit_eq_linear hR y₀, map_add, map_mul, rename_C, rename_rename, rename_rename]
    have hcomp : levelMap ∘ Fin.castSucc = levelMap7 := by funext i; fin_cases i <;> rfl
    rw [hcomp]
    have hev : C y₀ * rename levelMap7 (pivot7Free R) + rename levelMap7 (const7Free R) =
        aeval (update (X : Fin 4 → MvPolynomial (Fin 4) K) 3 (C y₀)) (levelPoly R) := by
      rw [levelPoly_eq_X3_mul_add hR, map_add, map_mul, aeval_X, update_self]
      have hfix : ∀ P : MvPolynomial (Fin 7) K,
          aeval (update (X : Fin 4 → MvPolynomial (Fin 4) K) 3 (C y₀)) (rename levelMap7 P) =
            rename levelMap7 P := fun P => by
        rw [aeval_rename, rename_eq_aeval]
        congr 2
        funext i
        have hne : levelMap7 i ≠ 3 := by fin_cases i <;> decide
        simp [hne]
      rw [hfix, hfix]
    rw [hev, hfac, hrenR]
    simp only [map_mul, map_sub, aeval_X, aeval_C, update_self, MvPolynomial.algebraMap_eq]
    simp

/-- Every `GoodRule R` over a characteristic-zero field with `IsD2Const00Shape R` has an explicit
constant exit `y₀ : K` satisfying `HasLowerPivotNonzero R`, `HasDoublySingularUpperPivot R y₀`,
and `HasConstantExitZeroGrad R y₀`. -/
theorem exists_constantExit_zeroGrad_of_d2Const00Shape [CharZero K]
    {R : MvPolynomial (Fin 8) K} (hR : GoodRule R) (h00 : IsD2Const00Shape R) :
    ∃ y₀ : K,
      HasLowerPivotNonzero R ∧
      HasDoublySingularUpperPivot R y₀ ∧
      HasConstantExitZeroGrad R y₀ := by
  obtain ⟨y₀, hLP, hUp, hCE⟩ := exists_constantExit_data_of_d2Const00Shape hR.1 h00
  exact ⟨y₀, hLP, hUp, hasConstantExitZeroGrad_of_goodRule_constantExit hR hLP hUp hCE⟩

end
end IntegrableSystems.CubeType.O2ResidualD2Const00Bridge
