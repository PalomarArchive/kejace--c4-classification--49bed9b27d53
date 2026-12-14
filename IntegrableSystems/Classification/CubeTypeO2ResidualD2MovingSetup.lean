module

public import IntegrableSystems.Classification.CubeTypeO2ResidualFrame
public import IntegrableSystems.Classification.CubeTypeO2ResidualD1DirectBridge
public import IntegrableSystems.Classification.CubeTypeO2ResidualRRegUnconditional
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Setup for Nonconstant-Exit D2 Exclusion (`docs/conjectures/o2-rds-astra.md` §§9, 13–18)

This module establishes the foundational definitions and unconditional algebraic infrastructure
for the nonconstant-exit doubly singular D2 class (`Theorem 18.3`) and its vertex-complement
consequence (`Corollary 18.4`):

1. **Exact normal D2 shape predicates** matching `O2ResidualFactors.doubly_singular_shapes_of_frame`
   and `O2ResidualFrame.exists_normal_frame_shapes_of_RReg`:
   - `IsD2MovingShape R`: either D2-proportional (`e₂ = 1`, `d₁ = 1`) or D2-non-proportional with
     nonconstant exit `1 ≤ c₀₂.degreeOf 0` (shapes `(0,1)`, `(1,1)`, `(0,2)`).
   - `IsD2ConstPosD1Shape R`: D2-non-proportional with constant exit `c₀₂.degreeOf 0 = 0` and
     `1 ≤ S₀₂.degreeOf 1` (shapes `(1,0)` and `(2,0)`).
   - `IsD2Const00Shape R`: D2-non-proportional with `c₀₂.degreeOf 0 = 0` and `S₀₂.degreeOf 1 = 0`
     (shape `(0,0)`).
   - `d2_shapes_partition`: every D2 alternative from `exists_normal_frame_shapes_of_RReg` falls
     into exactly one of `IsD2MovingShape`, `IsD2ConstPosD1Shape`, or `IsD2Const00Shape`.
2. **Generic D2 moving-exit level datum (`d2_moving_generic_levelDatum`)**:
   Over `L = LevelField K`, constructs the generic lower level datum `(x, p, q)`, lower solve
   `y = ψ(q)`, lower pivot `a ≠ 0`, lower gradient `G : Fin 6 → L`, and singular upper point
   `μ = upperLevel7 p q y`, proving unconditionally:
   - `G 0 + G 1 + G 2 = 0` (level-one sum vanishes),
   - `G 3 + G 4 + G 5 ≠ 0` (level-two sum equals `ψ'(q) ≠ 0`),
   - `aeval μ (pivot7Free R) = 0` and `aeval μ (const7Free R) = 0`,
   - `aeval μ (pderiv 0 (pivot7Free R)) = 0` and `aeval μ (pderiv 0 (const7Free R)) = 0`.
3. **Simple vs repeated singular factor dichotomy (`d2_moving_simple_or_repeated`)**:
   For any `GoodRule R` with `IsD2MovingShape R` over `[IsAlgClosed K] [CharZero K]`:
   - Either the singular factor `c₀₂` is **simple** (`¬ c₀₂ ∣ ς''`), in which case
     `aeval μ (pderiv 4 (pivot7Free R)) + aeval μ (pderiv 5 (pivot7Free R)) +
       aeval μ (pderiv 6 (pivot7Free R)) ≠ 0` (so `A₁|Λ ≠ 0`, feeding Theorem 13.3);
   - Or `c₀₂` is **repeated** (`c₀₂ ∣ ς''`), which forces `c₀₂.degreeOf 0 = 1` (Möbius exit),
     and an explicit invertible common Möbius map `g` (`gdet g ≠ 0`) conjugates `R` to
     `R' = cubePull R (fun _ ↦ g)` with
     `levelPoly R' = rename embLeft M * (X 2 - C κ * X 1 - C c) ^ 2 * (X 3 - C κ * X 2 - C c)`
     where `κ ≠ 0`, `M ≠ 0`, and `M.degreeOf 2 = 0` (covering both `M(x,p) = λ(p - Y(x))` and
     `M(x,p) = λ S₀(x) S₀(p)`, including when `M` becomes a nonzero constant, as in Lemma 18.2).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ResidualD2Moving

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2Thm5Statement
open IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2Residual
open IntegrableSystems.CubeType.O2ResidualFactors
open IntegrableSystems.CubeType.O2ResidualFrame
open IntegrableSystems.CubeType.O2ResidualPivot
open IntegrableSystems.CubeType.O2ResidualWeightedCube
open IntegrableSystems.CubeType.O2ResidualD1Reduction
open IntegrableSystems.CubeType.O2ResidualD1DirectBridge
open IntegrableSystems.CubeType.O2ConjS
open IntegrableSystems.CubeType.O2ConjS2
open IntegrableSystems.CubeType.CornerReversal

noncomputable section

variable {K : Type*} [Field K]

/-! ## Section 1: Exact D2 shape predicates and partition -/

/-- A normal-frame rule has a **nonconstant-exit (moving) D2 shape** if its level polynomial
factors as `rename embLeft S₀ * rename embMid ς₂ * rename embRight c₀` in either the
D2-proportional branch (`e₂ = 1`) or the D2-non-proportional branch with `1 ≤ c₀₂.degreeOf 0`
(shapes `(0,1)`, `(1,1)`, `(0,2)`). -/
def IsD2MovingShape (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ (S₀ c₀ : MvPolynomial (Fin 3) K) (ς₂ : MvPolynomial (Fin 2) K),
    levelPoly R = rename embLeft S₀ * rename embMid ς₂ * rename embRight c₀ ∧
    Irreducible S₀ ∧ S₀.degreeOf 0 = 1 ∧
    Irreducible c₀ ∧ c₀.degreeOf 2 = 1 ∧
    ς₂ ≠ 0 ∧
    ((∃ c₀₂ ς'' : MvPolynomial (Fin 2) K,
        Irreducible c₀₂ ∧ c₀₂.degreeOf 0 = 1 ∧ c₀₂.degreeOf 1 = 1 ∧
        Associated S₀ (rename midToLeft c₀₂) ∧ c₀ = rename midToRight c₀₂ ∧
        ς₂ = c₀₂ * ς'' ∧ ς''.degreeOf 0 ≤ 1 ∧ ς''.degreeOf 1 ≤ 1) ∨
      (∃ S₀₂ c₀₂ ς'' : MvPolynomial (Fin 2) K,
        Irreducible S₀₂ ∧ Irreducible c₀₂ ∧ ¬ Associated S₀₂ c₀₂ ∧
        S₀₂.degreeOf 0 = 1 ∧ c₀₂.degreeOf 1 = 1 ∧
        1 ≤ c₀₂.degreeOf 0 ∧
        S₀ = rename midToLeft S₀₂ ∧ c₀ = rename midToRight c₀₂ ∧
        ς₂ = S₀₂ * c₀₂ * ς'' ∧
        S₀₂.degreeOf 1 + c₀₂.degreeOf 0 ≤ 2 ∧
        S₀₂.degreeOf 1 + c₀₂.degreeOf 0 + ς''.degreeOf 0 ≤ 2 ∧
        S₀₂.degreeOf 1 + c₀₂.degreeOf 0 + ς''.degreeOf 1 ≤ 2))

/-- A normal-frame rule has a **constant-exit D2 shape with `d₁ ≥ 1`** (shapes `(1,0)` and `(2,0)`). -/
def IsD2ConstPosD1Shape (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ (S₀ c₀ : MvPolynomial (Fin 3) K) (ς₂ : MvPolynomial (Fin 2) K),
    levelPoly R = rename embLeft S₀ * rename embMid ς₂ * rename embRight c₀ ∧
    Irreducible S₀ ∧ S₀.degreeOf 0 = 1 ∧
    Irreducible c₀ ∧ c₀.degreeOf 2 = 1 ∧
    ς₂ ≠ 0 ∧
    ∃ S₀₂ c₀₂ ς'' : MvPolynomial (Fin 2) K,
      Irreducible S₀₂ ∧ Irreducible c₀₂ ∧ ¬ Associated S₀₂ c₀₂ ∧
      S₀₂.degreeOf 0 = 1 ∧ c₀₂.degreeOf 1 = 1 ∧
      c₀₂.degreeOf 0 = 0 ∧ 1 ≤ S₀₂.degreeOf 1 ∧
      S₀ = rename midToLeft S₀₂ ∧ c₀ = rename midToRight c₀₂ ∧
      ς₂ = S₀₂ * c₀₂ * ς'' ∧
      S₀₂.degreeOf 1 + c₀₂.degreeOf 0 ≤ 2 ∧
      S₀₂.degreeOf 1 + c₀₂.degreeOf 0 + ς''.degreeOf 0 ≤ 2 ∧
      S₀₂.degreeOf 1 + c₀₂.degreeOf 0 + ς''.degreeOf 1 ≤ 2

/-- A normal-frame rule has a **constant-exit D2 shape `(0,0)`**. -/
def IsD2Const00Shape (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ (S₀ c₀ : MvPolynomial (Fin 3) K) (ς₂ : MvPolynomial (Fin 2) K),
    levelPoly R = rename embLeft S₀ * rename embMid ς₂ * rename embRight c₀ ∧
    Irreducible S₀ ∧ S₀.degreeOf 0 = 1 ∧
    Irreducible c₀ ∧ c₀.degreeOf 2 = 1 ∧
    ς₂ ≠ 0 ∧
    ∃ S₀₂ c₀₂ ς'' : MvPolynomial (Fin 2) K,
      Irreducible S₀₂ ∧ Irreducible c₀₂ ∧ ¬ Associated S₀₂ c₀₂ ∧
      S₀₂.degreeOf 0 = 1 ∧ c₀₂.degreeOf 1 = 1 ∧
      c₀₂.degreeOf 0 = 0 ∧ S₀₂.degreeOf 1 = 0 ∧
      S₀ = rename midToLeft S₀₂ ∧ c₀ = rename midToRight c₀₂ ∧
      ς₂ = S₀₂ * c₀₂ * ς'' ∧
      ς''.degreeOf 0 ≤ 2 ∧ ς''.degreeOf 1 ≤ 2

/-- Every D2 alternative returned by `doubly_singular_shapes_of_frame` /
`exists_normal_frame_shapes_of_RReg` is one of `IsD2MovingShape`, `IsD2ConstPosD1Shape`, or
`IsD2Const00Shape`. -/
theorem d2_shapes_partition {R : MvPolynomial (Fin 8) K}
    {S₀ c₀ : MvPolynomial (Fin 3) K} {ς₂ : MvPolynomial (Fin 2) K}
    (hfac : levelPoly R = rename embLeft S₀ * rename embMid ς₂ * rename embRight c₀)
    (hS₀ : Irreducible S₀) (hS₀_d0 : S₀.degreeOf 0 = 1)
    (hc₀ : Irreducible c₀) (hc₀_d2 : c₀.degreeOf 2 = 1) (hς₂_ne : ς₂ ≠ 0)
    (hd2 :
      (∃ c₀₂ ς'' : MvPolynomial (Fin 2) K,
        Irreducible c₀₂ ∧ c₀₂.degreeOf 0 = 1 ∧ c₀₂.degreeOf 1 = 1 ∧
        Associated S₀ (rename midToLeft c₀₂) ∧ c₀ = rename midToRight c₀₂ ∧
        ς₂ = c₀₂ * ς'' ∧ ς''.degreeOf 0 ≤ 1 ∧ ς''.degreeOf 1 ≤ 1) ∨
      (∃ S₀₂ c₀₂ ς'' : MvPolynomial (Fin 2) K,
        Irreducible S₀₂ ∧ Irreducible c₀₂ ∧ ¬ Associated S₀₂ c₀₂ ∧
        S₀₂.degreeOf 0 = 1 ∧ c₀₂.degreeOf 1 = 1 ∧
        S₀ = rename midToLeft S₀₂ ∧ c₀ = rename midToRight c₀₂ ∧
        ς₂ = S₀₂ * c₀₂ * ς'' ∧
        S₀₂.degreeOf 1 + c₀₂.degreeOf 0 ≤ 2 ∧
        S₀₂.degreeOf 1 + c₀₂.degreeOf 0 + ς''.degreeOf 0 ≤ 2 ∧
        S₀₂.degreeOf 1 + c₀₂.degreeOf 0 + ς''.degreeOf 1 ≤ 2)) :
    IsD2MovingShape R ∨ IsD2ConstPosD1Shape R ∨ IsD2Const00Shape R := by
  rcases hd2 with hprop | hnonprop
  · exact Or.inl ⟨S₀, c₀, ς₂, hfac, hS₀, hS₀_d0, hc₀, hc₀_d2, hς₂_ne, Or.inl hprop⟩
  · obtain ⟨S₀₂, c₀₂, ς'', hS₂, hc₂, hnassoc, hdS0, hdc1, hS_eq, hc_eq, hς_eq, hb1, hb2, hb3⟩ := hnonprop
    by_cases he2 : 1 ≤ c₀₂.degreeOf 0
    · exact Or.inl ⟨S₀, c₀, ς₂, hfac, hS₀, hS₀_d0, hc₀, hc₀_d2, hς₂_ne,
        Or.inr ⟨S₀₂, c₀₂, ς'', hS₂, hc₂, hnassoc, hdS0, hdc1, he2, hS_eq, hc_eq, hς_eq, hb1, hb2, hb3⟩⟩
    · have he2_0 : c₀₂.degreeOf 0 = 0 := by omega
      by_cases hd1 : 1 ≤ S₀₂.degreeOf 1
      · exact Or.inr (Or.inl ⟨S₀, c₀, ς₂, hfac, hS₀, hS₀_d0, hc₀, hc₀_d2, hς₂_ne,
          S₀₂, c₀₂, ς'', hS₂, hc₂, hnassoc, hdS0, hdc1, he2_0, hd1, hS_eq, hc_eq, hς_eq, hb1, hb2, hb3⟩)
      · have hd1_0 : S₀₂.degreeOf 1 = 0 := by omega
        exact Or.inr (Or.inr ⟨S₀, c₀, ς₂, hfac, hS₀, hS₀_d0, hc₀, hc₀_d2, hς₂_ne,
          S₀₂, c₀₂, ς'', hS₂, hc₂, hnassoc, hdS0, hdc1, he2_0, hd1_0, hS_eq, hc_eq, hς_eq,
          by omega, by omega⟩)

/-! ## Section 2: Unified D2 moving-exit factorization & generic level datum -/

private theorem rename_eq_of_vars {α β : Type*} [Fintype α] (f g : α → β) (p : MvPolynomial α K)
    (h : ∀ i ∈ p.vars, f i = g i) : rename f p = rename g p := by
  rw [rename_eq_aeval, rename_eq_aeval, aeval_def, aeval_def, eval₂_eq', eval₂_eq']
  refine Finset.sum_congr rfl fun d hd => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hdi : d i = 0
  · simp [hdi]
  · simp only [Function.comp_apply]
    rw [h i ((mem_vars_iff_mem_support i).mpr ⟨d, hd, Finsupp.mem_support_iff.mpr hdi⟩)]

/-- Unpacks any `IsD2MovingShape R` into a unified factorization
`levelPoly R = rename embLeft S₀ * rename embMid (c₀₂ * ς_rem) * rename embRight (rename midToRight c₀₂)`
with `1 ≤ c₀₂.degreeOf 0`, `c₀₂.degreeOf 1 = 1`, `Irreducible c₀₂`, `ς_rem ≠ 0`, and
`S₀.degreeOf 2 = 0`. -/
theorem unpack_d2_moving {R : MvPolynomial (Fin 8) K} (hM : IsD2MovingShape R) :
    ∃ (S₀ c₀ : MvPolynomial (Fin 3) K) (c₀₂ ς_rem : MvPolynomial (Fin 2) K),
      levelPoly R = rename embLeft S₀ * rename embMid (c₀₂ * ς_rem) * rename embRight c₀ ∧
      Irreducible S₀ ∧ S₀.degreeOf 0 = 1 ∧ S₀.degreeOf 2 = 0 ∧
      Irreducible c₀ ∧ Irreducible c₀₂ ∧
      c₀ = rename midToRight c₀₂ ∧
      1 ≤ c₀₂.degreeOf 0 ∧ c₀₂.degreeOf 0 ≤ 2 ∧ c₀₂.degreeOf 1 = 1 ∧
      ς_rem ≠ 0 ∧
      (c₀₂ ∣ ς_rem → c₀₂.degreeOf 0 = 1 ∧
        ∃ M₂ : MvPolynomial (Fin 2) K, M₂ ≠ 0 ∧
          M₂.degreeOf 0 ≤ 1 ∧ M₂.degreeOf 1 ≤ 1 ∧
          levelPoly R = rename embLeft (rename midToLeft M₂) *
            (rename embMid c₀₂) ^ 2 * rename embRight (rename midToRight c₀₂)) := by
  obtain ⟨S₀, c₀, ς₂, hfac, hS₀, hS₀_d0, hc₀, hc₀_d2, hς₂_ne, hbranch⟩ := hM
  rcases hbranch with
    ⟨c₀₂, ς'', hc₂, hdc0, hdc1, hassocS, hc_eq, hς_eq, hς0, hς1⟩ |
    ⟨S₀₂, c₀₂, ς'', hS₂, hc₂, hnassoc, hdS0, hdc1, he2, hS_eq, hc_eq, hς_eq, hb1, hb2, hb3⟩
  · have hS₀_d2 : S₀.degreeOf 2 = 0 := by
      obtain ⟨u, hu⟩ := hassocS
      have hren2 : (rename midToLeft c₀₂).degreeOf 2 = 0 :=
        degreeOf_eq_zero_of_notMem fun hm => by
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename midToLeft c₀₂ hm)
          fin_cases i <;> simp [midToLeft] at hi
      have hne1 : S₀ ≠ 0 := hS₀.ne_zero
      have hne2 : (u : MvPolynomial (Fin 3) K) ≠ 0 := u.isUnit.ne_zero
      have hdeg := degreeOf_mul_eq (n := (2 : Fin 3)) hne1 hne2
      rw [hu, hren2] at hdeg; omega
    have hς''_ne : ς'' ≠ 0 := right_ne_zero_of_mul (hς_eq ▸ hς₂_ne)
    refine ⟨S₀, c₀, c₀₂, ς'', hς_eq ▸ hfac, hS₀, hS₀_d0, hS₀_d2, hc₀, hc₂, hc_eq,
      by omega, by omega, hdc1, hς''_ne, fun hdvd => ?_⟩
    obtain ⟨q, hq⟩ := hdvd
    have hq_ne : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hς''_ne)
    have hq_d0 : q.degreeOf 0 = 0 := by
      have := degreeOf_mul_eq (n := (0 : Fin 2)) hc₂.ne_zero hq_ne
      rw [← hq, hdc0] at this; omega
    have hq_d1 : q.degreeOf 1 = 0 := by
      have := degreeOf_mul_eq (n := (1 : Fin 2)) hc₂.ne_zero hq_ne
      rw [← hq, hdc1] at this; omega
    set q₀ : K := q.coeff 0
    have hq_const : q = C q₀ := by
      ext m
      by_cases hm : m = 0
      · subst hm; simp [q₀]
      · rw [coeff_C, ite_eq_right (Ne.symm hm)]
        by_contra hne
        have hm0 : m 0 = 0 := Nat.eq_zero_of_le_zero <|
          le_trans (le_degreeOf_of_mem_support 0 (mem_support_iff.mpr hne)) (le_of_eq hq_d0)
        have hm1 : m 1 = 0 := Nat.eq_zero_of_le_zero <|
          le_trans (le_degreeOf_of_mem_support 1 (mem_support_iff.mpr hne)) (le_of_eq hq_d1)
        exact hm (by ext i; fin_cases i; exact hm0; exact hm1)
    have hq0_ne : q₀ ≠ 0 := fun h => hq_ne (by rw [hq_const, h, map_zero])
    obtain ⟨u, hu⟩ := hassocS
    have hu_d0 : (u : MvPolynomial (Fin 3) K).degreeOf 0 = 0 := by
      obtain ⟨v, hv⟩ := u.isUnit.exists_right_inv
      have hv0 : v ≠ 0 := fun h => by rw [h, mul_zero] at hv; exact zero_ne_one hv
      have := degreeOf_mul_eq (n := (0 : Fin 3)) u.isUnit.ne_zero hv0
      rw [hv, degreeOf_one] at this; omega
    have hu_d1 : (u : MvPolynomial (Fin 3) K).degreeOf 1 = 0 := by
      obtain ⟨v, hv⟩ := u.isUnit.exists_right_inv
      have hv0 : v ≠ 0 := fun h => by rw [h, mul_zero] at hv; exact zero_ne_one hv
      have := degreeOf_mul_eq (n := (1 : Fin 3)) u.isUnit.ne_zero hv0
      rw [hv, degreeOf_one] at this; omega
    have hu_d2 : (u : MvPolynomial (Fin 3) K).degreeOf 2 = 0 := by
      obtain ⟨v, hv⟩ := u.isUnit.exists_right_inv
      have hv0 : v ≠ 0 := fun h => by rw [h, mul_zero] at hv; exact zero_ne_one hv
      have := degreeOf_mul_eq (n := (2 : Fin 3)) u.isUnit.ne_zero hv0
      rw [hv, degreeOf_one] at this; omega
    set u₀ : K := (u : MvPolynomial (Fin 3) K).coeff 0
    have hu_const : (u : MvPolynomial (Fin 3) K) = C u₀ := by
      ext m
      by_cases hm : m = 0
      · subst hm; simp [u₀]
      · rw [coeff_C, ite_eq_right (Ne.symm hm)]
        by_contra hne
        have hm0 : m 0 = 0 := Nat.eq_zero_of_le_zero <|
          le_trans (le_degreeOf_of_mem_support 0 (mem_support_iff.mpr hne)) (le_of_eq hu_d0)
        have hm1 : m 1 = 0 := Nat.eq_zero_of_le_zero <|
          le_trans (le_degreeOf_of_mem_support 1 (mem_support_iff.mpr hne)) (le_of_eq hu_d1)
        have hm2 : m 2 = 0 := Nat.eq_zero_of_le_zero <|
          le_trans (le_degreeOf_of_mem_support 2 (mem_support_iff.mpr hne)) (le_of_eq hu_d2)
        exact hm (by ext i; fin_cases i; exact hm0; exact hm1; exact hm2)
    have hu₀_ne : u₀ ≠ 0 := fun h => u.isUnit.ne_zero (by rw [hu_const, h, map_zero])
    have hS₀_eq : S₀ = rename midToLeft (C u₀⁻¹ * c₀₂) := by
      have h1 : S₀ * C u₀ = rename midToLeft c₀₂ := by rwa [← hu_const]
      have h2 := congrArg (C u₀⁻¹ * ·) h1
      simp only [map_mul, rename_C] at h2 ⊢
      have hinv : (C u₀⁻¹ * C u₀ : MvPolynomial (Fin 3) K) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hu₀_ne, map_one]
      linear_combination h2 - S₀ * hinv
    have hM2_ne : C (q₀ * u₀⁻¹) * c₀₂ ≠ 0 :=
      mul_ne_zero (by simp [hq0_ne, hu₀_ne]) hc₂.ne_zero
    have hM2_d0 : (C (q₀ * u₀⁻¹) * c₀₂).degreeOf 0 ≤ 1 := by
      rw [degreeOf_mul_eq (by simp [hq0_ne, hu₀_ne]) hc₂.ne_zero, degreeOf_C, hdc0]
    have hM2_d1 : (C (q₀ * u₀⁻¹) * c₀₂).degreeOf 1 ≤ 1 := by
      rw [degreeOf_mul_eq (by simp [hq0_ne, hu₀_ne]) hc₂.ne_zero, degreeOf_C, hdc1]
    refine ⟨hdc0, C (q₀ * u₀⁻¹) * c₀₂, hM2_ne, hM2_d0, hM2_d1, ?_⟩
    rw [hfac, hS₀_eq, hς_eq, hq, hq_const, hc_eq]
    simp only [map_mul, rename_C]
    ring
  · have hS₀_d2 : S₀.degreeOf 2 = 0 := by
      rw [hS_eq]
      exact degreeOf_eq_zero_of_notMem fun hm => by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename midToLeft S₀₂ hm)
        fin_cases i <;> simp [midToLeft] at hi
    have hς_rew : ς₂ = c₀₂ * (S₀₂ * ς'') := by rw [hς_eq]; ring
    have hrem_ne : S₀₂ * ς'' ≠ 0 := right_ne_zero_of_mul (hς_rew ▸ hς₂_ne)
    refine ⟨S₀, c₀, c₀₂, S₀₂ * ς'', hς_rew ▸ hfac, hS₀, hS₀_d0, hS₀_d2, hc₀, hc₂, hc_eq,
      he2, by omega, hdc1, hrem_ne, fun hdvd => ?_⟩
    have hpc₂ : Prime c₀₂ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hc₂
    have hc₂_dvd_ς'' : c₀₂ ∣ ς'' := by
      rcases hpc₂.dvd_or_dvd hdvd with h1 | h2
      · exact absurd (hc₂.associated_of_dvd hS₂ h1).symm hnassoc
      · exact h2
    obtain ⟨q, hq⟩ := hc₂_dvd_ς''
    have hς''_ne : ς'' ≠ 0 := right_ne_zero_of_mul hrem_ne
    have hq_ne : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hς''_ne)
    have hς''_d0 : ς''.degreeOf 0 = c₀₂.degreeOf 0 + q.degreeOf 0 := by
      rw [hq, degreeOf_mul_eq hc₂.ne_zero hq_ne]
    have hς''_d1 : ς''.degreeOf 1 = 1 + q.degreeOf 1 := by
      rw [hq, degreeOf_mul_eq hc₂.ne_zero hq_ne, hdc1]
    have hdc0 : c₀₂.degreeOf 0 = 1 := by omega
    have hdS1 : S₀₂.degreeOf 1 = 0 := by omega
    have hq_d0 : q.degreeOf 0 = 0 := by omega
    have hq_d1 : q.degreeOf 1 = 0 := by omega
    set q₀ : K := q.coeff 0
    have hq_const : q = C q₀ := by
      ext m
      by_cases hm : m = 0
      · subst hm; simp [q₀]
      · rw [coeff_C, ite_eq_right (Ne.symm hm)]
        by_contra hne
        have hm0 : m 0 = 0 := Nat.eq_zero_of_le_zero <|
          le_trans (le_degreeOf_of_mem_support 0 (mem_support_iff.mpr hne)) (le_of_eq hq_d0)
        have hm1 : m 1 = 0 := Nat.eq_zero_of_le_zero <|
          le_trans (le_degreeOf_of_mem_support 1 (mem_support_iff.mpr hne)) (le_of_eq hq_d1)
        exact hm (by ext i; fin_cases i; exact hm0; exact hm1)
    have hq0_ne : q₀ ≠ 0 := fun h => hq_ne (by rw [hq_const, h, map_zero])
    let S₀₂_swap : MvPolynomial (Fin 2) K := rename (![1, 0] : Fin 2 → Fin 2) S₀₂
    have hS₀₂_mid : rename embMid S₀₂ = rename embLeft (rename midToLeft S₀₂_swap) := by
      rw [rename_rename, rename_rename]
      have hfree1 : (1 : Fin 2) ∉ S₀₂.vars := fun hm => by
        obtain ⟨m, hms, h1m⟩ := (mem_vars_iff_mem_support 1).mp hm
        have := le_trans (le_degreeOf_of_mem_support 1 hms) (le_of_eq hdS1)
        have := Finsupp.mem_support_iff.mp h1m
        omega
      refine rename_eq_of_vars _ _ S₀₂ fun i hi => ?_
      fin_cases i
      · rfl
      · exact absurd hi hfree1
    have hswap_inj : Function.Injective (![1, 0] : Fin 2 → Fin 2) := by decide
    have hS₀₂_swap_ne : S₀₂_swap ≠ 0 := fun h =>
      hS₂.ne_zero (rename_injective _ hswap_inj (h.trans (map_zero _).symm))
    have hS₀₂_swap_d0 : S₀₂_swap.degreeOf 0 = 0 := by
      have h := degreeOf_rename_of_injective hswap_inj (p := S₀₂) 1
      change S₀₂_swap.degreeOf 0 = S₀₂.degreeOf 1 at h
      omega
    have hS₀₂_swap_d1 : S₀₂_swap.degreeOf 1 = 1 := by
      have h := degreeOf_rename_of_injective hswap_inj (p := S₀₂) 0
      change S₀₂_swap.degreeOf 1 = S₀₂.degreeOf 0 at h
      omega
    have hM2_ne : C q₀ * S₀₂ * S₀₂_swap ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by simp [hq0_ne]) hS₂.ne_zero) hS₀₂_swap_ne
    have hM2_d0 : (C q₀ * S₀₂ * S₀₂_swap).degreeOf 0 ≤ 1 := by
      rw [degreeOf_mul_eq (mul_ne_zero (by simp [hq0_ne]) hS₂.ne_zero) hS₀₂_swap_ne,
        degreeOf_mul_eq (by simp [hq0_ne]) hS₂.ne_zero, degreeOf_C, hdS0, hS₀₂_swap_d0]
    have hM2_d1 : (C q₀ * S₀₂ * S₀₂_swap).degreeOf 1 ≤ 1 := by
      rw [degreeOf_mul_eq (mul_ne_zero (by simp [hq0_ne]) hS₂.ne_zero) hS₀₂_swap_ne,
        degreeOf_mul_eq (by simp [hq0_ne]) hS₂.ne_zero, degreeOf_C, hdS1, hS₀₂_swap_d1]
    refine ⟨hdc0, C q₀ * S₀₂ * S₀₂_swap, hM2_ne, hM2_d0, hM2_d1, ?_⟩
    rw [hfac, hS_eq, hς_eq, hq, hq_const, hc_eq]
    simp only [map_mul, rename_C, hS₀₂_mid]
    ring

/-- Helper: `rename embLeft S₀` is independent of `X 3`, `rename embMid ς₂` is independent of `X 0, X 3`,
and `rename embRight c₀` is independent of `X 0`. -/
private theorem pderiv_rename_embLeft_3 (S₀ : MvPolynomial (Fin 3) K) :
    pderiv (3 : Fin 4) (rename embLeft S₀) = 0 :=
  pderiv_eq_zero_of_notMem_vars fun hm => by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename embLeft S₀ hm)
    fin_cases i <;> simp [embLeft] at hi

private theorem pderiv_rename_embMid_3 (ς₂ : MvPolynomial (Fin 2) K) :
    pderiv (3 : Fin 4) (rename embMid ς₂) = 0 :=
  pderiv_eq_zero_of_notMem_vars fun hm => by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename embMid ς₂ hm)
    fin_cases i <;> simp [embMid] at hi

private theorem pderiv_rename_embMid_0 (ς₂ : MvPolynomial (Fin 2) K) :
    pderiv (0 : Fin 4) (rename embMid ς₂) = 0 :=
  pderiv_eq_zero_of_notMem_vars fun hm => by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename embMid ς₂ hm)
    fin_cases i <;> simp [embMid] at hi

private theorem pderiv_rename_embRight_0 (c₀ : MvPolynomial (Fin 3) K) :
    pderiv (0 : Fin 4) (rename embRight c₀) = 0 :=
  pderiv_eq_zero_of_notMem_vars fun hm => by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename embRight c₀ hm)
    fin_cases i <;> simp [embRight] at hi

set_option maxHeartbeats 400000 in
/-- **Generic D2 moving-exit level datum** over `L = LevelField K`:
establishes lower pivot nonvanishing `a ≠ 0`, lower solve `y = ψ(q)`, lower gradient `G : Fin 6 → L`
with `G 0 + G 1 + G 2 = 0` and `G 3 + G 4 + G 5 ≠ 0`, singular upper point `μ = upperLevel7 p q y`
with `A(μ) = B(μ) = 0` and `∂₀ A(μ) = ∂₀ B(μ) = 0`, and shows that in the simple-factor case
`¬ (c₀₂ ∣ ς_rem)`, the right-layer derivative sum `∂₄ A(μ) + ∂₅ A(μ) + ∂₆ A(μ)` is nonzero. -/
theorem d2_moving_generic_levelDatum [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {S₀ c₀ : MvPolynomial (Fin 3) K} {c₀₂ ς_rem : MvPolynomial (Fin 2) K}
    (hfac : levelPoly R = rename embLeft S₀ * rename embMid (c₀₂ * ς_rem) * rename embRight c₀)
    (hS₀ : Irreducible S₀) (hS₀_d2 : S₀.degreeOf 2 = 0)
    (hc₀ : Irreducible c₀) (hc₂ : Irreducible c₀₂)
    (hc_eq : c₀ = rename midToRight c₀₂)
    (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc1 : c₀₂.degreeOf 1 = 1) (hrem_ne : ς_rem ≠ 0) :
    let L := LevelField K
    let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
    let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
    let c₀A : MvPolynomial (Fin 3) K := pderiv 2 c₀
    let c₀B : MvPolynomial (Fin 3) K := aeval (update (X : Fin 3 → MvPolynomial (Fin 3) K) 2 0) c₀
    let y : L := -(aeval (![p, q, 0] : Fin 3 → L) c₀B) / (aeval (![p, q, 0] : Fin 3 → L) c₀A)
    let a : L := aeval (lowerLevel7 x p q) (pivot7Free R)
    let G : Fin 6 → L := fun k =>
      -(aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
        y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R))) / a
    let μ : Fin 7 → L := upperLevel7 p q y
    a ≠ 0 ∧
    aeval (lowerLevel7 x p q) (const7Free R) + y * a = 0 ∧
    (∀ k : Fin 6,
      aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
        y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R)) = -(a * G k)) ∧
    G 0 + G 1 + G 2 = 0 ∧
    G 3 + G 4 + G 5 ≠ 0 ∧
    aeval μ (pivot7Free R) = 0 ∧
    aeval μ (const7Free R) = 0 ∧
    aeval μ (pderiv 0 (pivot7Free R)) = 0 ∧
    aeval μ (pderiv 0 (const7Free R)) = 0 ∧
    (¬ c₀₂ ∣ ς_rem →
      aeval μ (pderiv 4 (pivot7Free R)) + aeval μ (pderiv 5 (pivot7Free R)) +
        aeval μ (pderiv 6 (pivot7Free R)) ≠ 0) := by
  intro L emb x p q c₀A c₀B y a G μ
  have hmidR_inj : Function.Injective midToRight := by decide
  have hc₀_d2 : c₀.degreeOf 2 = 1 := by
    rw [hc_eq]
    have h := degreeOf_rename_of_injective hmidR_inj (p := c₀₂) 1
    change (rename midToRight c₀₂).degreeOf 2 = c₀₂.degreeOf 1 at h
    omega
  have hc₀_d1 : 1 ≤ c₀.degreeOf 1 := by
    rw [hc_eq]
    have h := degreeOf_rename_of_injective hmidR_inj (p := c₀₂) 0
    change (rename midToRight c₀₂).degreeOf 1 = c₀₂.degreeOf 0 at h
    omega
  have hc₀_d0 : c₀.degreeOf 0 = 0 := by
    rw [hc_eq]
    exact degreeOf_eq_zero_of_notMem fun hm => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename midToRight c₀₂ hm)
      fin_cases i <;> simp [midToRight] at hi
  obtain ⟨hdec, hA2, hB2⟩ := affine_decomp_var (2 : Fin 3) (le_of_eq hc₀_d2)
  change c₀ = X 2 * c₀A + c₀B at hdec
  change c₀A.degreeOf 2 = 0 at hA2
  change c₀B.degreeOf 2 = 0 at hB2
  have hA_ne : c₀A ≠ 0 := by
    intro h; rw [h, mul_zero, zero_add] at hdec; rw [hdec] at hc₀_d2; omega
  have hemb_inj : Function.Injective emb := IsFractionRing.injective (MvPolynomial (Fin 3) K) L
  have heval_xpq : ∀ (Q : MvPolynomial (Fin 3) K), Q ≠ 0 → aeval (![x, p, q] : Fin 3 → L) Q ≠ 0 := by
    intro Q hQne
    have hvec : (![x, p, q] : Fin 3 → L) = fun i : Fin 3 => emb (X i) := by
      funext i; fin_cases i <;> rfl
    rw [hvec, aeval_levelField_X]
    exact fun h => hQne (hemb_inj (by rwa [map_zero]))
  have heval_pq : ∀ (Q : MvPolynomial (Fin 3) K), Q.degreeOf 2 = 0 → Q ≠ 0 →
      aeval (![p, q, 0] : Fin 3 → L) Q ≠ 0 := by
    intro Q hQ2 hQne
    let Q2 : MvPolynomial (Fin 2) K := aeval (![X 0, X 1, 0] : Fin 3 → MvPolynomial (Fin 2) K) Q
    have hQ_eq : Q = rename (![0, 1] : Fin 2 → Fin 3) Q2 := by
      rw [rename_eq_aeval_X, aeval_comp_aeval]
      conv_lhs => rw [← aeval_update_zero_of_degreeOf_eq_zero hQ2]
      congr 2; funext i; fin_cases i <;> simp
    have hQ2_ne : Q2 ≠ 0 := by intro h; rw [h, map_zero] at hQ_eq; exact hQne hQ_eq
    have hQ_ren : aeval (![p, q, 0] : Fin 3 → L) Q =
        aeval (![x, p, q] : Fin 3 → L) (rename (![1, 2] : Fin 2 → Fin 3) Q2) := by
      conv_lhs => rw [hQ_eq]
      rw [aeval_rename, aeval_rename]
      congr 2; funext i; fin_cases i <;> rfl
    rw [hQ_ren]
    refine heval_xpq _ fun h => hQ2_ne (rename_injective (![1, 2] : Fin 2 → Fin 3)
      (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all) (by simpa using h))
  have heval_pq2 : ∀ (Q : MvPolynomial (Fin 2) K), Q ≠ 0 → aeval (![p, q] : Fin 2 → L) Q ≠ 0 := by
    intro Q hQne
    have hren : aeval (![p, q] : Fin 2 → L) Q =
        aeval (![x, p, q] : Fin 3 → L) (rename (![1, 2] : Fin 2 → Fin 3) Q) := by
      rw [aeval_rename]; congr 2; funext i; fin_cases i <;> rfl
    rw [hren]
    refine heval_xpq _ fun h => hQne (rename_injective (![1, 2] : Fin 2 → Fin 3)
      (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all) (by simpa using h))
  have hA_ev : aeval (![p, q, 0] : Fin 3 → L) c₀A ≠ 0 := heval_pq c₀A hA2 hA_ne
  have hc₀_zero : aeval (![p, q, y] : Fin 3 → L) c₀ = 0 := by
    rw [hdec, map_add, map_mul, aeval_X,
      aeval_eq_of_degreeOf_eq_zero hA2 (f := ![p, q, y]) (g := ![p, q, 0])
        (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj),
      aeval_eq_of_degreeOf_eq_zero hB2 (f := ![p, q, y]) (g := ![p, q, 0])
        (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj),
      show (![p, q, y] : Fin 3 → L) 2 = y from rfl]
    dsimp only [y]; rw [div_mul_cancel₀ _ hA_ev]; ring
  have hc₂_zero : aeval (![q, y] : Fin 2 → L) c₀₂ = 0 := by
    have h := hc₀_zero
    rw [hc_eq, aeval_rename] at h
    have hcomp : (![p, q, y] : Fin 3 → L) ∘ midToRight = ![q, y] := by funext i; fin_cases i <;> rfl
    rwa [hcomp] at h
  have hcomp_low : (![x, p, q, y] : Fin 4 → L) ∘ levelMap7 = lowerLevel7 x p q := by
    funext i; fin_cases i <;> rfl
  have hcomp_up : (![p, q, y, 0] : Fin 4 → L) ∘ levelMap7 = μ := by
    funext i; fin_cases i <;> rfl
  have hpiv_fac : rename levelMap7 (pivot7Free R) =
      rename embLeft S₀ * rename embMid (c₀₂ * ς_rem) * rename embRight c₀A := by
    rw [← pderiv_3_levelPoly hR, hfac]
    have hpd3_R : pderiv (3 : Fin 4) (rename embRight c₀) = rename embRight c₀A := by
      rw [pderiv_rename_fin, Finset.sum_eq_single (2 : Fin 3)]
      · simp [embRight, c₀A]
      · intro i _ hi; fin_cases i <;> simp [embRight] at hi ⊢
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [Derivation.leibniz, pderiv_rename_embLeft_3, pderiv_rename_embMid_3, hpd3_R,
      smul_eq_mul, mul_zero, add_zero]
  have hSς_ne : aeval (![x, p, q] : Fin 3 → L) S₀ * aeval (![p, q] : Fin 2 → L) (c₀₂ * ς_rem) ≠ 0 :=
    mul_ne_zero (heval_xpq S₀ hS₀.ne_zero) (heval_pq2 (c₀₂ * ς_rem) (mul_ne_zero hc₂.ne_zero hrem_ne))
  have ha_val : a = aeval (![x, p, q] : Fin 3 → L) S₀ * aeval (![p, q] : Fin 2 → L) (c₀₂ * ς_rem) *
      aeval (![p, q, 0] : Fin 3 → L) c₀A := by
    have ha_eq : a = aeval (![x, p, q, y] : Fin 4 → L) (rename levelMap7 (pivot7Free R)) := by
      rw [aeval_rename, hcomp_low]
    rw [ha_eq, hpiv_fac, map_mul, map_mul, aeval_rename, aeval_rename, aeval_rename]
    have hL_vec : (![x, p, q, y] : Fin 4 → L) ∘ embLeft = ![x, p, q] := by funext i; fin_cases i <;> rfl
    have hM_vec : (![x, p, q, y] : Fin 4 → L) ∘ embMid = ![p, q] := by funext i; fin_cases i <;> rfl
    have hR_vec : (![x, p, q, y] : Fin 4 → L) ∘ embRight = ![p, q, y] := by funext i; fin_cases i <;> rfl
    rw [hL_vec, hM_vec, hR_vec,
      aeval_eq_of_degreeOf_eq_zero hA2 (f := ![p, q, y]) (g := ![p, q, 0])
        (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)]
  have ha_ne : a ≠ 0 := by rw [ha_val]; exact mul_ne_zero hSς_ne hA_ev
  have hsol : aeval (lowerLevel7 x p q) (const7Free R) + y * a = 0 := by
    have hev := congrArg (aeval (![x, p, q, y] : Fin 4 → L)) (levelPoly_eq_X3_mul_add hR)
    rw [hfac] at hev
    simp only [map_add, map_mul, aeval_X, aeval_rename, hcomp_low] at hev
    have hR_vec : (![x, p, q, y] : Fin 4 → L) ∘ embRight = ![p, q, y] := by funext i; fin_cases i <;> rfl
    rw [hR_vec, hc₀_zero, mul_zero, show (![x, p, q, y] : Fin 4 → L) 3 = y from rfl] at hev
    linear_combination -hev
  have hgrad : ∀ k : Fin 6,
      aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
        y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R)) = -(a * G k) := fun k => by
    dsimp only [G]; rw [mul_div_cancel₀ _ ha_ne]; ring
  -- `G 0 + G 1 + G 2 = 0` via `pderiv 1 (levelPoly R)` at `![x, p, q, y]`
  have hG123 : G 0 + G 1 + G 2 = 0 := by
    have hpoly := congrArg (pderiv (1 : Fin 4)) (levelPoly_eq_X3_mul_add hR)
    rw [hfac] at hpoly
    have hp1X : pderiv (1 : Fin 4) (X 3 : MvPolynomial (Fin 4) K) = 0 := by simp
    have hp1R : pderiv (1 : Fin 4) (rename embRight c₀) = 0 := by
      have hc0_p0 : pderiv (0 : Fin 3) c₀ = 0 :=
        pderiv_eq_zero_of_notMem_vars fun hm => by
          obtain ⟨m, hms, h0m⟩ := (mem_vars_iff_mem_support 0).mp hm
          have := le_trans (le_degreeOf_of_mem_support 0 hms) (le_of_eq hc₀_d0)
          have := Finsupp.mem_support_iff.mp h0m
          omega
      rw [pderiv_rename_fin]
      refine Finset.sum_eq_zero fun i _ => ?_
      fin_cases i
      · simp [embRight, hc0_p0]
      · simp [embRight]
      · simp [embRight]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, hp1X, hp1R, pderiv_1_rename_levelMap7,
      mul_zero, add_zero, zero_add] at hpoly
    have h1 := congrArg (aeval (![x, p, q, y] : Fin 4 → L)) hpoly
    simp only [map_add, map_mul, aeval_X, aeval_rename, hcomp_low] at h1
    have hR_vec : (![x, p, q, y] : Fin 4 → L) ∘ embRight = ![p, q, y] := by funext i; fin_cases i <;> rfl
    rw [hR_vec, hc₀_zero, zero_mul, show (![x, p, q, y] : Fin 4 → L) 3 = y from rfl] at h1
    have hg0 := hgrad 0; have hg1 := hgrad 1; have hg2 := hgrad 2
    change aeval (lowerLevel7 x p q) (pderiv 1 (const7Free R)) +
        y * aeval (lowerLevel7 x p q) (pderiv 1 (pivot7Free R)) = -(a * G 0) at hg0
    change aeval (lowerLevel7 x p q) (pderiv 2 (const7Free R)) +
        y * aeval (lowerLevel7 x p q) (pderiv 2 (pivot7Free R)) = -(a * G 1) at hg1
    change aeval (lowerLevel7 x p q) (pderiv 3 (const7Free R)) +
        y * aeval (lowerLevel7 x p q) (pderiv 3 (pivot7Free R)) = -(a * G 2) at hg2
    have hsum : y * (aeval (lowerLevel7 x p q) (pderiv 1 (pivot7Free R)) +
          aeval (lowerLevel7 x p q) (pderiv 2 (pivot7Free R)) +
          aeval (lowerLevel7 x p q) (pderiv 3 (pivot7Free R))) +
        (aeval (lowerLevel7 x p q) (pderiv 1 (const7Free R)) +
          aeval (lowerLevel7 x p q) (pderiv 2 (const7Free R)) +
          aeval (lowerLevel7 x p q) (pderiv 3 (const7Free R))) = -(a * (G 0 + G 1 + G 2)) := by
      linear_combination hg0 + hg1 + hg2
    rw [hsum] at h1
    exact (mul_eq_zero.mp (neg_eq_zero.mp h1.symm)).resolve_left ha_ne
  -- `G 3 + G 4 + G 5 ≠ 0` via `pderiv 2 (levelPoly R)` + `nonbinary_exit_wronskian_ne_zero`
  have hG456 : G 3 + G 4 + G 5 ≠ 0 := by
    have he_eq : (G 3 + G 4 + G 5) * aeval (![p, q, 0] : Fin 3 → L) c₀A =
        -aeval (![p, q, y] : Fin 3 → L) (pderiv 1 c₀) := by
      have hpoly := congrArg (pderiv (2 : Fin 4)) (levelPoly_eq_X3_mul_add hR)
      rw [hfac] at hpoly
      have hp2X : pderiv (2 : Fin 4) (X 3 : MvPolynomial (Fin 4) K) = 0 := by simp
      have hp2R : pderiv (2 : Fin 4) (rename embRight c₀) = rename embRight (pderiv 1 c₀) := by
        rw [pderiv_rename_fin, Finset.sum_eq_single (1 : Fin 3)]
        · simp [embRight]
        · intro i _ hi; fin_cases i <;> simp [embRight] at hi ⊢
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [map_add, Derivation.leibniz, smul_eq_mul, hp2X, hp2R, pderiv_2_rename_levelMap7,
        mul_zero, add_zero] at hpoly
      have h1 := congrArg (aeval (![x, p, q, y] : Fin 4 → L)) hpoly
      simp only [map_add, map_mul, aeval_X, aeval_rename, hcomp_low] at h1
      have hL_vec : (![x, p, q, y] : Fin 4 → L) ∘ embLeft = ![x, p, q] := by funext i; fin_cases i <;> rfl
      have hM_vec : (![x, p, q, y] : Fin 4 → L) ∘ embMid = ![p, q] := by funext i; fin_cases i <;> rfl
      have hR_vec : (![x, p, q, y] : Fin 4 → L) ∘ embRight = ![p, q, y] := by funext i; fin_cases i <;> rfl
      rw [hL_vec, hM_vec, hR_vec, hc₀_zero, zero_mul, add_zero,
        show (![x, p, q, y] : Fin 4 → L) 3 = y from rfl] at h1
      have hg3 := hgrad 3; have hg4 := hgrad 4; have hg5 := hgrad 5
      change aeval (lowerLevel7 x p q) (pderiv 4 (const7Free R)) +
          y * aeval (lowerLevel7 x p q) (pderiv 4 (pivot7Free R)) = -(a * G 3) at hg3
      change aeval (lowerLevel7 x p q) (pderiv 5 (const7Free R)) +
          y * aeval (lowerLevel7 x p q) (pderiv 5 (pivot7Free R)) = -(a * G 4) at hg4
      change aeval (lowerLevel7 x p q) (pderiv 6 (const7Free R)) +
          y * aeval (lowerLevel7 x p q) (pderiv 6 (pivot7Free R)) = -(a * G 5) at hg5
      have hsum : y * (aeval (lowerLevel7 x p q) (pderiv 4 (pivot7Free R)) +
            aeval (lowerLevel7 x p q) (pderiv 5 (pivot7Free R)) +
            aeval (lowerLevel7 x p q) (pderiv 6 (pivot7Free R))) +
          (aeval (lowerLevel7 x p q) (pderiv 4 (const7Free R)) +
            aeval (lowerLevel7 x p q) (pderiv 5 (const7Free R)) +
            aeval (lowerLevel7 x p q) (pderiv 6 (const7Free R))) = -(a * (G 3 + G 4 + G 5)) := by
        linear_combination hg3 + hg4 + hg5
      rw [hsum, ha_val, map_mul] at h1
      have hcancel : (aeval (![x, p, q] : Fin 3 → L) S₀ *
            (aeval (![p, q] : Fin 2 → L) c₀₂ * aeval (![p, q] : Fin 2 → L) ς_rem)) *
          ((G 3 + G 4 + G 5) * aeval (![p, q, 0] : Fin 3 → L) c₀A +
            aeval (![p, q, y] : Fin 3 → L) (pderiv 1 c₀)) = 0 := by
        linear_combination h1
      have hSς_ne' : aeval (![x, p, q] : Fin 3 → L) S₀ *
          (aeval (![p, q] : Fin 2 → L) c₀₂ * aeval (![p, q] : Fin 2 → L) ς_rem) ≠ 0 := by
        simpa [map_mul] using hSς_ne
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hcancel).resolve_left hSς_ne')
    obtain ⟨hid1, hW1_d2, hW1_ne⟩ :=
      nonbinary_exit_wronskian_ne_zero hc₀ hc₀_d2 (k := 1) (by decide) hc₀_d1
    have hW1_ev : aeval (![p, q, 0] : Fin 3 → L) (c₀A * pderiv 1 c₀B - c₀B * pderiv 1 c₀A) ≠ 0 :=
      heval_pq _ hW1_d2 hW1_ne
    have hev := congrArg (aeval (![p, q, y] : Fin 3 → L)) hid1
    simp only [map_mul, map_add, hc₀_zero, mul_zero, zero_add] at hev
    rw [aeval_eq_of_degreeOf_eq_zero hA2 (f := ![p, q, y]) (g := ![p, q, 0])
          (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj),
        aeval_eq_of_degreeOf_eq_zero hW1_d2 (f := ![p, q, y]) (g := ![p, q, 0])
          (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)] at hev
    intro he0
    rw [he0, zero_mul] at he_eq
    rw [neg_eq_zero.mp he_eq.symm, mul_zero] at hev
    exact hW1_ev hev.symm
  -- Upper point `μ = upperLevel7 p q y`: `A(μ) = B(μ) = 0` and `∂₀ A(μ) = ∂₀ B(μ) = 0`
  have hup_A : aeval μ (pivot7Free R) = 0 := by
    have h1 : aeval μ (pivot7Free R) = aeval (![p, q, y, 0] : Fin 4 → L) (rename levelMap7 (pivot7Free R)) := by
      rw [aeval_rename, hcomp_up]
    have hM_vec : (![p, q, y, 0] : Fin 4 → L) ∘ embMid = ![q, y] := by funext i; fin_cases i <;> rfl
    rw [h1, hpiv_fac]
    simp only [map_mul, aeval_rename, hM_vec, hc₂_zero, zero_mul, mul_zero]
  have hup_B : aeval μ (const7Free R) = 0 := by
    have h1 := congrArg (aeval (![p, q, y, 0] : Fin 4 → L)) (levelPoly_eq_X3_mul_add hR)
    rw [hfac] at h1
    have hM_vec : (![p, q, y, 0] : Fin 4 → L) ∘ embMid = ![q, y] := by funext i; fin_cases i <;> rfl
    simp only [map_add, map_mul, aeval_X, aeval_rename, hcomp_up, hM_vec, hc₂_zero,
      zero_mul, mul_zero] at h1
    rw [show (![p, q, y, 0] : Fin 4 → L) 3 = 0 from rfl, zero_mul, zero_add] at h1
    exact h1.symm
  have hup_d0A : aeval μ (pderiv 0 (pivot7Free R)) = 0 := by
    have h1 := congrArg (aeval (![p, q, y, 0] : Fin 4 → L)) (congrArg (pderiv (0 : Fin 4)) hpiv_fac)
    rw [pderiv_0_rename_levelMap7, aeval_rename, hcomp_up] at h1
    have hM_vec : (![p, q, y, 0] : Fin 4 → L) ∘ embMid = ![q, y] := by funext i; fin_cases i <;> rfl
    simp only [Derivation.leibniz, smul_eq_mul, pderiv_rename_embMid_0, pderiv_rename_embRight_0,
      mul_zero, add_zero, zero_add, map_mul, aeval_rename, hM_vec, hc₂_zero, zero_mul] at h1
    exact h1
  have hup_d0B : aeval μ (pderiv 0 (const7Free R)) = 0 := by
    have hpoly := congrArg (pderiv (0 : Fin 4)) (levelPoly_eq_X3_mul_add hR)
    rw [hfac] at hpoly
    have hp0X : pderiv (0 : Fin 4) (X 3 : MvPolynomial (Fin 4) K) = 0 := by simp
    simp only [map_add, Derivation.leibniz, smul_eq_mul, hp0X, pderiv_rename_embMid_0,
      pderiv_rename_embRight_0, pderiv_0_rename_levelMap7, mul_zero, add_zero, zero_add] at hpoly
    have h1 := congrArg (aeval (![p, q, y, 0] : Fin 4 → L)) hpoly
    have hM_vec : (![p, q, y, 0] : Fin 4 → L) ∘ embMid = ![q, y] := by funext i; fin_cases i <;> rfl
    simp only [map_add, map_mul, aeval_X, aeval_rename, hcomp_up, hM_vec, hc₂_zero,
      zero_mul, mul_zero] at h1
    rw [show (![p, q, y, 0] : Fin 4 → L) 3 = 0 from rfl, zero_mul, zero_add] at h1
    exact h1.symm
  -- Simple singular factor: `¬ c₀₂ ∣ ς_rem → ∂₄ A(μ) + ∂₅ A(μ) + ∂₆ A(μ) ≠ 0`
  have hsimple : ¬ c₀₂ ∣ ς_rem →
      aeval μ (pderiv 4 (pivot7Free R)) + aeval μ (pderiv 5 (pivot7Free R)) +
        aeval μ (pderiv 6 (pivot7Free R)) ≠ 0 := by
    intro hndvd
    have h1 := congrArg (aeval (![p, q, y, 0] : Fin 4 → L)) (congrArg (pderiv (2 : Fin 4)) hpiv_fac)
    rw [pderiv_2_rename_levelMap7] at h1
    simp only [map_add, aeval_rename, hcomp_up] at h1
    have hpd2_c : pderiv (2 : Fin 4) (rename embMid c₀₂) = rename embMid (pderiv 1 c₀₂) := by
      rw [pderiv_rename_fin, Finset.sum_eq_single (1 : Fin 2)]
      · simp [embMid]
      · intro i _ hi; fin_cases i <;> simp [embMid] at hi ⊢
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hpd2_c, aeval_rename, map_add] at h1
    have hL_vec : (![p, q, y, 0] : Fin 4 → L) ∘ embLeft = ![p, q, y] := by funext i; fin_cases i <;> rfl
    have hM_vec : (![p, q, y, 0] : Fin 4 → L) ∘ embMid = ![q, y] := by funext i; fin_cases i <;> rfl
    have hR_vec : (![p, q, y, 0] : Fin 4 → L) ∘ embRight = ![q, y, 0] := by funext i; fin_cases i <;> rfl
    simp only [hL_vec, hM_vec, hR_vec, hc₂_zero, zero_mul, mul_zero, zero_add, add_zero] at h1
    -- Every remaining factor on the RHS of `h1` is nonzero at `(p, q, y)`!
    -- 1) `S₀(p, q, y) = S₀(p, q, 0) ≠ 0` (since `S₀.degreeOf 2 = 0`)
    have hS_ev : aeval (![p, q, y] : Fin 3 → L) S₀ ≠ 0 := by
      rw [aeval_eq_of_degreeOf_eq_zero hS₀_d2 (f := ![p, q, y]) (g := ![p, q, 0])
        (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)]
      exact heval_pq S₀ hS₀_d2 hS₀.ne_zero
    -- 2) `(pderiv 1 c₀₂)(q, y) = c₀A(p, q, 0) ≠ 0` (since `c₀ = rename midToRight c₀₂` and `c₀₂.degreeOf 1 = 1`)
    have hc₂_d1_eq : rename midToRight (pderiv 1 c₀₂) = c₀A := by
      dsimp only [c₀A]; rw [hc_eq, pderiv_rename_fin, Finset.sum_eq_single (1 : Fin 2)]
      · simp [midToRight]
      · intro i _ hi; fin_cases i <;> simp [midToRight] at hi ⊢
      · intro h; exact absurd (Finset.mem_univ _) h
    have hpd1_ev : aeval (![q, y] : Fin 2 → L) (pderiv 1 c₀₂) ≠ 0 := by
      have h1' : aeval (![p, q, y] : Fin 3 → L) c₀A = aeval (![q, y] : Fin 2 → L) (pderiv 1 c₀₂) := by
        rw [← hc₂_d1_eq, aeval_rename]
        congr 2; funext i; fin_cases i <;> rfl
      rw [← h1', aeval_eq_of_degreeOf_eq_zero hA2 (f := ![p, q, y]) (g := ![p, q, 0])
        (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)]
      exact hA_ev
    -- 3) `ς_rem(q, y) ≠ 0` (since `¬ c₀₂ ∣ ς_rem` and `c₀₂` is irreducible of degree 1 in `X 1`!)
    have hrem_ev : aeval (![q, y] : Fin 2 → L) ς_rem ≠ 0 := by
      intro h0
      -- Pseudo-divide `ς_rem` by `c₀₂ = X 1 * γ₁ + δ₁` over `K[X 0]`
      have hγ₂_ne : pderiv 1 c₀₂ ≠ 0 := fun hz => by
        rw [hz, map_zero] at hpd1_ev; exact hpd1_ev rfl
      have hγ₂_d1 : (pderiv 1 c₀₂).degreeOf 1 = 0 :=
        (affine_decomp_var (1 : Fin 2) (le_of_eq hdc1)).2.1
      have hδ₂_d1 : (aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂).degreeOf 1 = 0 :=
        (affine_decomp_var (1 : Fin 2) (le_of_eq hdc1)).2.2
      have hrem_dvd : c₀₂ ∣ (pderiv 1 c₀₂) ^ ς_rem.totalDegree * ς_rem := by
        let γ₂ := pderiv 1 c₀₂
        let δ₂ := aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂
        have hc₂_dec : c₀₂ = X 1 * γ₂ + δ₂ := (affine_decomp_var (1 : Fin 2) (le_of_eq hdc1)).1
        set d : ℕ := ς_rem.totalDegree
        -- `c₀₂ ∣ γ₂ ^ d * ς_rem - R₀` where `R₀` has `degreeOf 1 = 0`
        let R₀ : MvPolynomial (Fin 2) K :=
          ∑ m ∈ ς_rem.support, C (ς_rem.coeff m) * X 0 ^ m 0 * γ₂ ^ (d - m 1) * (-δ₂) ^ m 1
        have hsub_dvd : c₀₂ ∣ γ₂ ^ d * ς_rem - R₀ := by
          have hsum : γ₂ ^ d * ς_rem - R₀ =
              ∑ m ∈ ς_rem.support, C (ς_rem.coeff m) * X 0 ^ m 0 * γ₂ ^ (d - m 1) *
                ((γ₂ * X 1) ^ m 1 - (-δ₂) ^ m 1) := by
            conv_lhs =>
              arg 1; arg 2; rw [ς_rem.as_sum]
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun m hm => ?_
            have hle : m 1 ≤ d :=
              (monomial_le_degreeOf 1 hm).trans (degreeOf_le_totalDegree ς_rem 1)
            have hpow : γ₂ ^ d = γ₂ ^ (d - m 1) * γ₂ ^ m 1 := by
              rw [← pow_add, Nat.sub_add_cancel hle]
            rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, hpow, mul_pow]
            ring
          rw [hsum]
          refine Finset.dvd_sum fun m _ => dvd_mul_of_dvd_right ?_ _
          have : γ₂ * X 1 - (-δ₂) = c₀₂ := by rw [hc₂_dec]; ring
          rw [← this]; exact sub_dvd_pow_sub_pow (γ₂ * X 1) (-δ₂) (m 1)
        have hR₀_d1 : R₀.degreeOf 1 = 0 := by
          apply Nat.eq_zero_of_le_zero
          refine le_trans (degreeOf_sum_le _ _ _) (Finset.sup_le fun m _ => ?_)
          refine le_trans (degreeOf_mul_le _ _ _) ?_
          have hd_neg : (-δ₂).degreeOf 1 = 0 := by rw [degreeOf_neg]; exact hδ₂_d1
          have hd_pow1 : ((-δ₂) ^ m 1).degreeOf 1 = 0 := Nat.eq_zero_of_le_zero
            (le_trans (degreeOf_pow_le _ _ _) (by rw [hd_neg, mul_zero]))
          have hd_pow2 : (γ₂ ^ (d - m 1)).degreeOf 1 = 0 := Nat.eq_zero_of_le_zero
            (le_trans (degreeOf_pow_le _ _ _) (by rw [hγ₂_d1, mul_zero]))
          rw [hd_pow1, add_zero]
          refine le_trans (degreeOf_mul_le _ _ _) ?_
          rw [hd_pow2, add_zero]
          refine le_trans (degreeOf_mul_le _ _ _) ?_
          rw [degreeOf_C, zero_add]
          exact le_trans (degreeOf_pow_le _ _ _) (by rw [degreeOf_X]; simp)
        have hR₀_ev : aeval (![q, y] : Fin 2 → L) R₀ = 0 := by
          obtain ⟨q', hq'⟩ := hsub_dvd
          have hev' := congrArg (aeval (![q, y] : Fin 2 → L)) hq'
          simp only [map_sub, map_mul, h0, mul_zero, zero_sub, hc₂_zero, zero_mul] at hev'
          exact neg_eq_zero.mp hev'
        have hR₀_zero : R₀ = 0 := by
          by_contra hne
          have h1' : aeval (![q, 0] : Fin 2 → L) R₀ = 0 := by
            rw [← aeval_eq_of_degreeOf_eq_zero hR₀_d1 (f := ![q, y]) (g := ![q, 0])
              (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)]
            exact hR₀_ev
          have h2' : aeval (![p, q] : Fin 2 → L) (rename (![1, 0] : Fin 2 → Fin 2) R₀) = 0 := by
            rw [aeval_rename]
            have hcomp : (![p, q] : Fin 2 → L) ∘ ![1, 0] = ![q, p] := by funext i; fin_cases i <;> rfl
            rw [hcomp, aeval_eq_of_degreeOf_eq_zero hR₀_d1 (f := ![q, p]) (g := ![q, 0])
              (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)]
            exact h1'
          exact heval_pq2 (rename (![1, 0] : Fin 2 → Fin 2) R₀)
            (fun hz => hne (rename_injective (![1, 0] : Fin 2 → Fin 2)
              (by decide) (hz.trans (map_zero _).symm))) h2'
        rwa [hR₀_zero, sub_zero] at hsub_dvd
      have hpc₂ : Prime c₀₂ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hc₂
      have hnot_dvd_γ : ¬ c₀₂ ∣ pderiv 1 c₀₂ := fun ⟨q', hq'⟩ => by
        have hq'_ne : q' ≠ 0 := right_ne_zero_of_mul (hq' ▸ hγ₂_ne)
        have := degreeOf_mul_eq (n := (1 : Fin 2)) hc₂.ne_zero hq'_ne
        rw [← hq', hγ₂_d1, hdc1] at this; omega
      exact hndvd ((hpc₂.dvd_or_dvd hrem_dvd).resolve_left fun hd => hnot_dvd_γ (hpc₂.dvd_of_dvd_pow hd))
    -- 4) `c₀A(q, y, 0) ≠ 0` (by `O2ResidualFrame.gamma_shifted_ne_zero` — since `c₀A = rename midToRight (pderiv 1 c₀₂)`!)
    have hA_shift_ev : aeval (![q, y, 0] : Fin 3 → L) c₀A ≠ 0 := by
      -- Since `c₀A = rename midToRight (pderiv 1 c₀₂)` depends only on `X 1` (which maps to `y`),
      -- wait: `c₀A(q, y, 0) = (pderiv 1 c₀₂)(y, 0)`!
      -- Use `gamma_shifted_ne_zero` on `(pderiv 1 c₀₂, aeval (update X 1 0) c₀₂)`!
      let γ₂ : MvPolynomial (Fin 2) K := pderiv 1 c₀₂
      let δ₂ : MvPolynomial (Fin 2) K := aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂
      have hγ₂_d1 : γ₂.degreeOf 1 = 0 := (affine_decomp_var (1 : Fin 2) (le_of_eq hdc1)).2.1
      have hδ₂_d1 : δ₂.degreeOf 1 = 0 := (affine_decomp_var (1 : Fin 2) (le_of_eq hdc1)).2.2
      have hγ₂_ne : γ₂ ≠ 0 := fun hz => hpd1_ev (by change aeval (![q, y] : Fin 2 → L) γ₂ = 0; rw [hz, map_zero])
      have hrel : IsRelPrime γ₂ δ₂ := by
        intro d hd1 hd2
        have hdc₂ : d ∣ c₀₂ := by
          rw [(affine_decomp_var (1 : Fin 2) (le_of_eq hdc1)).1]
          exact dvd_add (dvd_mul_of_dvd_right hd1 _) hd2
        obtain ⟨k, hk⟩ := hdc₂
        rcases hc₂.isUnit_or_isUnit hk with hu | hk_u
        · exact hu
        · exfalso
          have hd_d1 : d.degreeOf 1 = 0 := by
            obtain ⟨m, hm⟩ := hd1
            have hm_ne : m ≠ 0 := right_ne_zero_of_mul (hm ▸ hγ₂_ne)
            have hd_ne : d ≠ 0 := left_ne_zero_of_mul (hm ▸ hγ₂_ne)
            have := degreeOf_mul_eq (n := (1 : Fin 2)) hd_ne hm_ne
            rw [← hm, hγ₂_d1] at this; omega
          have hk_d1 : k.degreeOf 1 = 0 := by
            obtain ⟨v, hv⟩ := hk_u.exists_right_inv
            have hv0 : v ≠ 0 := fun h => by rw [h, mul_zero] at hv; exact zero_ne_one hv
            have := degreeOf_mul_eq (n := (1 : Fin 2)) hk_u.ne_zero hv0
            rw [hv, degreeOf_one] at this; omega
          have := degreeOf_mul_eq (n := (1 : Fin 2)) (left_ne_zero_of_mul (hk ▸ hc₂.ne_zero)) hk_u.ne_zero
          rw [← hk, hdc1, hd_d1, hk_d1] at this; omega
      -- Lift to `MvPolynomial (Fin 2) K` with `γ₂` in `X 1` (by swapping `0 ↔ 1`) to apply `gamma_shifted_ne_zero`
      let sw : Fin 2 → Fin 2 := ![1, 0]
      have hsw_inj : Function.Injective sw := by decide
      have hrel_sw : IsRelPrime (rename sw γ₂) (rename sw δ₂) := by
        have hsw_id : sw ∘ sw = id := by funext i; fin_cases i <;> rfl
        intro d hd1 hd2
        have h1' : rename sw d ∣ γ₂ := by
          obtain ⟨c, hc⟩ := hd1
          refine ⟨rename sw c, ?_⟩
          have := congrArg (rename sw) hc
          rwa [rename_rename, hsw_id, rename_id, map_mul] at this
        have h2' : rename sw d ∣ δ₂ := by
          obtain ⟨c, hc⟩ := hd2
          refine ⟨rename sw c, ?_⟩
          have := congrArg (rename sw) hc
          rwa [rename_rename, hsw_id, rename_id, map_mul] at this
        have hu := hrel h1' h2'
        have hu' := hu.map (rename sw)
        rwa [rename_rename, hsw_id, rename_id] at hu'
      have hsh_ne : O2ConjSInfra.clearComp (rename sw γ₂) ![X 1, -rename sw δ₂] ![1, rename sw γ₂] ≠ 0 :=
        gamma_shifted_ne_zero (fun h => hγ₂_ne (rename_injective sw hsw_inj (h.trans (map_zero _).symm))) hrel_sw
      have hsh_ev : aeval (![p, q] : Fin 2 → L)
          (O2ConjSInfra.clearComp (rename sw γ₂) ![X 1, -rename sw δ₂] ![1, rename sw γ₂]) ≠ 0 :=
        heval_pq2 _ hsh_ne
      -- Map `clearComp` by `aeval ![p, q]`
      have hγ_sw_ev : aeval (![p, q] : Fin 2 → L) (rename sw γ₂) ≠ 0 := by
        rw [aeval_rename]
        have hcomp : (![p, q] : Fin 2 → L) ∘ sw = ![q, p] := by funext i; fin_cases i <;> rfl
        rw [hcomp, aeval_eq_of_degreeOf_eq_zero hγ₂_d1 (f := ![q, p]) (g := ![q, y])
          (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)]
        exact hpd1_ev
      have hD : ∀ k : Fin 2, aeval (![p, q] : Fin 2 → L)
          ((![1, rename sw γ₂] : Fin 2 → MvPolynomial (Fin 2) K) k) ≠ 0 := fun k => by
        fin_cases k <;> simp [hγ_sw_ev]
      have hmc := O2ConjSInfra.map_clearComp (aeval (![p, q] : Fin 2 → L)) (rename sw γ₂)
        ![X 1, -rename sw δ₂] ![1, rename sw γ₂] hD
      rw [hmc] at hsh_ev
      have hval_ne := right_ne_zero_of_mul hsh_ev
      -- Identify `aeval (fun k => ...) (rename sw γ₂)` with `aeval ![q, y, 0] c₀A`!
      have hy_eq : -(aeval (![p, q] : Fin 2 → L) (rename sw δ₂)) /
          aeval (![p, q] : Fin 2 → L) (rename sw γ₂) = y := by
        dsimp only [y]
        have hnum : aeval (![p, q] : Fin 2 → L) (rename sw δ₂) = aeval (![p, q, 0] : Fin 3 → L) c₀B := by
          have hB_eq : c₀B = rename midToRight δ₂ := by
            dsimp only [c₀B, δ₂]; rw [hc_eq, aeval_rename, rename_eq_aeval, aeval_comp_aeval]
            congr 2; funext i; fin_cases i <;> simp [midToRight, update]
          rw [hB_eq, aeval_rename, aeval_rename]
          have h1' : (![p, q] : Fin 2 → L) ∘ sw = ![q, p] := by funext i; fin_cases i <;> rfl
          have h2' : (![p, q, 0] : Fin 3 → L) ∘ midToRight = ![q, 0] := by funext i; fin_cases i <;> rfl
          rw [h1', h2']
          exact aeval_eq_of_degreeOf_eq_zero hδ₂_d1
            (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)
        have hden : aeval (![p, q] : Fin 2 → L) (rename sw γ₂) = aeval (![p, q, 0] : Fin 3 → L) c₀A := by
          rw [← hc₂_d1_eq, aeval_rename, aeval_rename]
          have h1' : (![p, q] : Fin 2 → L) ∘ sw = ![q, p] := by funext i; fin_cases i <;> rfl
          have h2' : (![p, q, 0] : Fin 3 → L) ∘ midToRight = ![q, 0] := by funext i; fin_cases i <;> rfl
          rw [h1', h2']
          exact aeval_eq_of_degreeOf_eq_zero hγ₂_d1
            (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)
        rw [hnum, hden]
      have harg : (fun k : Fin 2 =>
            aeval (![p, q] : Fin 2 → L) ((![X 1, -rename sw δ₂] : Fin 2 → MvPolynomial (Fin 2) K) k) /
              aeval (![p, q] : Fin 2 → L) ((![1, rename sw γ₂] : Fin 2 → MvPolynomial (Fin 2) K) k)) =
          ![q, y] := by
        funext k; fin_cases k
        · simp
        · change aeval (![p, q] : Fin 2 → L) (-rename sw δ₂) /
            aeval (![p, q] : Fin 2 → L) (rename sw γ₂) = y
          rw [map_neg, hy_eq]
      rw [harg, aeval_rename] at hval_ne
      have hcomp_sw : (![q, y] : Fin 2 → L) ∘ sw = ![y, q] := by funext i; fin_cases i <;> rfl
      rw [hcomp_sw] at hval_ne
      have hA_eq' : aeval (![q, y, 0] : Fin 3 → L) c₀A = aeval (![y, q] : Fin 2 → L) γ₂ := by
        rw [← hc₂_d1_eq, aeval_rename]
        have h2' : (![q, y, 0] : Fin 3 → L) ∘ midToRight = ![y, 0] := by funext i; fin_cases i <;> rfl
        rw [h2']
        exact aeval_eq_of_degreeOf_eq_zero hγ₂_d1
          (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)
      rwa [hA_eq']
    rw [h1]
    exact mul_ne_zero hA_shift_ev (mul_ne_zero hS_ev (mul_ne_zero hrem_ev hpd1_ev))
  exact ⟨ha_ne, hsol, hgrad, hG123, hG456, hup_A, hup_B, hup_d0A, hup_d0B, hsimple⟩

/-! ## Section 3: Unconditional Möbius affine normalization for repeated D2 moving shapes (§18.3) -/

/-- A polynomial `P : MvPolynomial (Fin 2) K` with `P.degreeOf 0 ≤ 1` and `P.degreeOf 1 ≤ 1`
has the exact bilinear form `a * X 0 * X 1 + b * X 0 + d * X 1 + e`. -/
private theorem bilinear_form_fin2 {P : MvPolynomial (Fin 2) K}
    (hd0 : P.degreeOf 0 ≤ 1) (hd1 : P.degreeOf 1 ≤ 1) :
    ∃ a b d e : K, P = C a * X 0 * X 1 + C b * X 0 + C d * X 1 + C e := by
  let e0 : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let e1 : Fin 2 →₀ ℕ := Finsupp.single 1 1
  refine ⟨P.coeff (e0 + e1), P.coeff e0, P.coeff e1, P.coeff 0, ?_⟩
  have hrhs : C (P.coeff (e0 + e1)) * X 0 * X 1 + C (P.coeff e0) * X 0 +
      C (P.coeff e1) * X 1 + C (P.coeff 0) =
      monomial (e0 + e1) (P.coeff (e0 + e1)) + monomial e0 (P.coeff e0) +
      monomial e1 (P.coeff e1) + monomial 0 (P.coeff 0) := by
    simp only [e0, e1, C_mul_X_eq_monomial]
    rw [C_apply, show (X 1 : MvPolynomial (Fin 2) K) = monomial (Finsupp.single 1 1) 1 from rfl,
      monomial_mul_monomial, mul_one]
  rw [hrhs]; ext m
  have hadd : ∀ A B : MvPolynomial (Fin 2) K, (A + B).coeff m = A.coeff m + B.coeff m := fun _ _ => rfl
  simp only [hadd, coeff_monomial]
  by_cases hm : m 0 ≤ 1 ∧ m 1 ≤ 1
  · obtain ⟨h0, h1⟩ := hm
    rcases (by omega : m 0 = 0 ∨ m 0 = 1) with h0' | h0' <;>
      rcases (by omega : m 1 = 0 ∨ m 1 = 1) with h1' | h1'
    · have hm_eq : m = 0 := by ext i; fin_cases i <;> simp [h0', h1']
      subst hm_eq; simp [e0, e1, Finsupp.ext_iff, Fin.forall_fin_succ]
    · have hm_eq : m = e1 := by ext i; fin_cases i <;> simp [e1, h0', h1']
      subst hm_eq; simp [e0, e1, Finsupp.ext_iff, Fin.forall_fin_succ]
    · have hm_eq : m = e0 := by ext i; fin_cases i <;> simp [e0, h0', h1']
      subst hm_eq; simp [e0, e1, Finsupp.ext_iff, Fin.forall_fin_succ]
    · have hm_eq : m = e0 + e1 := by ext i; fin_cases i <;> simp [e0, e1, h0', h1']
      subst hm_eq; simp [e0, e1, Finsupp.ext_iff, Fin.forall_fin_succ]
  · have hP0 : P.coeff m = 0 := by
      by_contra hne
      have hmem := mem_support_iff.mpr hne
      exact hm ⟨le_trans (le_degreeOf_of_mem_support 0 hmem) hd0,
        le_trans (le_degreeOf_of_mem_support 1 hmem) hd1⟩
    have hne_all : ∀ n : Fin 2 →₀ ℕ, n 0 ≤ 1 → n 1 ≤ 1 → n ≠ m := fun n h0 h1 hnm => hm (hnm ▸ ⟨h0, h1⟩)
    rw [hP0, ite_eq_right_iff.mpr (fun h => absurd h (hne_all (e0 + e1) (by simp [e0, e1]) (by simp [e0, e1]))),
      ite_eq_right_iff.mpr (fun h => absurd h (hne_all e0 (by simp [e0]) (by simp [e0]))),
      ite_eq_right_iff.mpr (fun h => absurd h (hne_all e1 (by simp [e1]) (by simp [e1]))),
      ite_eq_right_iff.mpr (fun h => absurd h (hne_all 0 (by simp) (by simp)))]
    simp

/-- Non-degeneracy `a * e - b * d ≠ 0` for an irreducible bilinear `c₀₂ : MvPolynomial (Fin 2) K`. -/
private theorem bilinear_det_ne_zero_fin2 {c₀₂ : MvPolynomial (Fin 2) K}
    (hc₂ : Irreducible c₀₂) (hd0 : c₀₂.degreeOf 0 = 1) (hd1 : c₀₂.degreeOf 1 = 1)
    {a b d e : K} (heq : c₀₂ = C a * X 0 * X 1 + C b * X 0 + C d * X 1 + C e) :
    a * e - b * d ≠ 0 := by
  intro hdet
  by_cases ha : a = 0
  · have hbd : b * d = 0 := by linear_combination -hdet + ha * e
    rcases mul_eq_zero.mp hbd with hb | hd
    · have : c₀₂ = C d * X 1 + C e := by rw [heq, ha, hb]; simp
      have h0 : c₀₂.degreeOf 0 = 0 := by
        rw [this]; exact Nat.eq_zero_of_le_zero (le_trans (degreeOf_add_le _ _ _)
          (max_le (le_trans (degreeOf_mul_le _ _ _) (by rw [degreeOf_C, zero_add, degreeOf_X]; simp))
            (by rw [degreeOf_C])))
      omega
    · have : c₀₂ = C b * X 0 + C e := by rw [heq, ha, hd]; simp
      have h1 : c₀₂.degreeOf 1 = 0 := by
        rw [this]; exact Nat.eq_zero_of_le_zero (le_trans (degreeOf_add_le _ _ _)
          (max_le (le_trans (degreeOf_mul_le _ _ _) (by rw [degreeOf_C, zero_add, degreeOf_X]; simp))
            (by rw [degreeOf_C])))
      omega
  · have hfac : c₀₂ = (C a⁻¹ * (C a * X 0 + C d)) * (C a * X 1 + C b) := by
      have hae : a * e = b * d := sub_eq_zero.mp hdet
      rw [heq]
      have h1 : (C a * (C a * X 0 * X 1 + C b * X 0 + C d * X 1 + C e) : MvPolynomial (Fin 2) K) =
          (C a * X 0 + C d) * (C a * X 1 + C b) := by
        have hCe : (C a * C e : MvPolynomial (Fin 2) K) = C b * C d := by rw [← map_mul, ← map_mul, hae]
        linear_combination hCe
      have h2 := congrArg (C a⁻¹ * ·) h1
      simpa only [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul] using h2
    rcases hc₂.isUnit_or_isUnit hfac with hu1 | hu2
    · have h0 : (C a⁻¹ * (C a * X 0 + C d) : MvPolynomial (Fin 2) K).degreeOf 0 = 0 := by
        obtain ⟨v, hv⟩ := hu1.exists_right_inv
        have hv0 : v ≠ 0 := fun h => by rw [h, mul_zero] at hv; exact zero_ne_one hv
        have := degreeOf_mul_eq (n := (0 : Fin 2)) hu1.ne_zero hv0
        rw [hv, degreeOf_one] at this; omega
      have h1 : (C a⁻¹ * (C a * X 0 + C d) : MvPolynomial (Fin 2) K) = X 0 + C (a⁻¹ * d) := by
        simp only [mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
      rw [h1] at h0
      have hc1 : (X 0 + C (a⁻¹ * d) : MvPolynomial (Fin 2) K).coeff (Finsupp.single 0 1) = 1 := by
        rw [show (X 0 + C (a⁻¹ * d) : MvPolynomial (Fin 2) K).coeff (Finsupp.single 0 1) =
          (X 0 : MvPolynomial (Fin 2) K).coeff (Finsupp.single 0 1) +
          (C (a⁻¹ * d) : MvPolynomial (Fin 2) K).coeff (Finsupp.single 0 1) from rfl,
          coeff_X, coeff_C]
        simp [Finsupp.ext_iff, Fin.forall_fin_succ]
      have hle := le_degreeOf_of_mem_support (0 : Fin 2) (mem_support_iff.mpr (by rw [hc1]; exact one_ne_zero))
      rw [h0] at hle; simp at hle
    · have h1 : (C a * X 1 + C b : MvPolynomial (Fin 2) K).degreeOf 1 = 0 := by
        obtain ⟨v, hv⟩ := hu2.exists_right_inv
        have hv0 : v ≠ 0 := fun h => by rw [h, mul_zero] at hv; exact zero_ne_one hv
        have := degreeOf_mul_eq (n := (1 : Fin 2)) hu2.ne_zero hv0
        rw [hv, degreeOf_one] at this; omega
      have hc1 : (C a * X 1 + C b : MvPolynomial (Fin 2) K).coeff (Finsupp.single 1 1) = a := by
        rw [show (C a * X 1 + C b : MvPolynomial (Fin 2) K).coeff (Finsupp.single 1 1) =
          (C a * X 1 : MvPolynomial (Fin 2) K).coeff (Finsupp.single 1 1) +
          (C b : MvPolynomial (Fin 2) K).coeff (Finsupp.single 1 1) from rfl,
          coeff_C_mul, coeff_X, coeff_C]
        simp [Finsupp.ext_iff, Fin.forall_fin_succ]
      have hle := le_degreeOf_of_mem_support (1 : Fin 2) (mem_support_iff.mpr (by rw [hc1]; exact ha))
      rw [h1] at hle; simp at hle

/-- **Affine normalization of a repeated D2 moving shape (§18.3, Lemma 18.2)**:
if `levelPoly R = rename embLeft (rename midToLeft M₂) * (rename embMid c₀₂) ^ 2 * rename embRight (rename midToRight c₀₂)`
with `M₂ ≠ 0`, `Irreducible c₀₂`, `c₀₂.degreeOf 0 = 1`, `c₀₂.degreeOf 1 = 1`, and
`M₂.degreeOf 0 ≤ 1`, `M₂.degreeOf 1 ≤ 1`, then over `[IsAlgClosed K] [CharZero K]` there exist
an invertible common Möbius map `g` (`gdet g ≠ 0`), affine exit parameters `κ ≠ 0, c`, and a
nonzero polynomial `M : MvPolynomial (Fin 2) K` (possibly a nonzero constant!) such that
`R' = cubePull R (fun _ ↦ g)` satisfies `GoodRule R'`, `IrrClass R' → IrrClass R`, and
`levelPoly R' = rename embLeft (rename midToLeft M) * (X 2 - C κ * X 1 - C c) ^ 2 * (X 3 - C κ * X 2 - C c)`. -/
theorem exists_affine_d2_repeated [CharZero K] [IsAlgClosed K]
    {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    {M₂ c₀₂ : MvPolynomial (Fin 2) K}
    (hM₂_ne : M₂ ≠ 0) (hM₂_d0 : M₂.degreeOf 0 ≤ 1) (hM₂_d1 : M₂.degreeOf 1 ≤ 1)
    (hc₂ : Irreducible c₀₂) (hdc0 : c₀₂.degreeOf 0 = 1) (hdc1 : c₀₂.degreeOf 1 = 1)
    (hfac : levelPoly R = rename embLeft (rename midToLeft M₂) *
      (rename embMid c₀₂) ^ 2 * rename embRight (rename midToRight c₀₂)) :
    ∃ (g : K × K × K × K) (κ c : K) (M : MvPolynomial (Fin 2) K),
      gdet g ≠ 0 ∧ κ ≠ 0 ∧ M ≠ 0 ∧
      GoodRule (cubePull R (fun _ ↦ g)) ∧
      (IrrClass (cubePull R (fun _ ↦ g)) → IrrClass R) ∧
      levelPoly (cubePull R (fun _ ↦ g)) =
        rename embLeft (rename midToLeft M) *
          (X 2 - C κ * X 1 - C c) ^ 2 * (X 3 - C κ * X 2 - C c) := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  obtain ⟨a, b, d, e, hc₂_eq⟩ := bilinear_form_fin2 (le_of_eq hdc0) (le_of_eq hdc1)
  have hdet : a * e - b * d ≠ 0 := bilinear_det_ne_zero_fin2 hc₂ hdc0 hdc1 hc₂_eq
  by_cases ha : a = 0
  · -- Already affine: take `g = (1, 0, 0, 1)`
    have hbd : b * d ≠ 0 := fun h0 => hdet (by rw [ha, zero_mul, h0, sub_self])
    have hb : b ≠ 0 := left_ne_zero_of_mul hbd
    have hd : d ≠ 0 := right_ne_zero_of_mul hbd
    let g : K × K × K × K := (1, 0, 0, 1)
    have hg : gdet g ≠ 0 := by simp [g, gdet]
    have hpull : cubePull R (fun _ ↦ g) = R := by simpa [g] using cubePull_id hGood.1
    let κ : K := -b / d
    let c : K := -e / d
    have hκ : κ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) hd
    have hc₂_lin : c₀₂ = C d * (X 1 - C κ * X 0 - C c) := by
      rw [hc₂_eq, ha]; simp only [map_zero, zero_mul, zero_add, κ, c]
      have h1 : (C d * C (-b / d) : MvPolynomial (Fin 2) K) = C (-b) := by rw [← map_mul, mul_div_cancel₀ _ hd]
      have h2 : (C d * C (-e / d) : MvPolynomial (Fin 2) K) = C (-e) := by rw [← map_mul, mul_div_cancel₀ _ hd]
      simp only [map_neg] at h1 h2
      linear_combination h1 * X 0 + h2
    refine ⟨g, κ, c, C (d ^ 3) * M₂, hg, hκ,
      mul_ne_zero (C_ne_zero.mpr (pow_ne_zero 3 hd)) hM₂_ne,
      by rwa [hpull], fun h => by rwa [hpull] at h, ?_⟩
    rw [hpull, hfac, hc₂_lin]
    simp only [map_mul, map_sub, map_pow, rename_C, rename_X, embMid, embRight, midToRight]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · -- `a ≠ 0`: move a fixed point `t₀` of `a t² + (b + d) t + e = 0` to `∞` via `g = (t₀, 1, 1, 0)`
    let qpoly : Polynomial K :=
      Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C (b + d) * Polynomial.X + Polynomial.C e
    have hdeg_q : qpoly.degree ≠ 0 := by
      have hnd : qpoly.natDegree = 2 := by
        have h1 : (Polynomial.C a * Polynomial.X ^ 2).natDegree = 2 :=
          Polynomial.natDegree_C_mul_X_pow 2 a ha
        have h2 : (Polynomial.C (b + d) * Polynomial.X + Polynomial.C e).natDegree < 2 :=
          lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
            (max_lt (lt_of_le_of_lt Polynomial.natDegree_mul_le (by simp)) (by simp))
        rw [show qpoly = Polynomial.C a * Polynomial.X ^ 2 +
              (Polynomial.C (b + d) * Polynomial.X + Polynomial.C e) by ring,
          Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
      rw [Polynomial.degree_eq_natDegree (fun h0 => by rw [h0, Polynomial.natDegree_zero] at hnd; omega), hnd]
      decide
    obtain ⟨t₀, ht₀⟩ := IsAlgClosed.exists_root qpoly hdeg_q
    have hroot : a * t₀ ^ 2 + (b + d) * t₀ + e = 0 := by simpa [qpoly, Polynomial.IsRoot] using ht₀
    have hprod_ne : (a * t₀ + d) * (a * t₀ + b) ≠ 0 := by
      have hid : (a * t₀ + d) * (a * t₀ + b) = a * (a * t₀ ^ 2 + (b + d) * t₀ + e) - (a * e - b * d) := by ring
      rw [hid, hroot, mul_zero, zero_sub]; exact neg_ne_zero.mpr hdet
    have hA_ne : a * t₀ + d ≠ 0 := left_ne_zero_of_mul hprod_ne
    have hB_ne : a * t₀ + b ≠ 0 := right_ne_zero_of_mul hprod_ne
    let g : K × K × K × K := (t₀, 1, 1, 0)
    have hg : gdet g ≠ 0 := by simp [g, gdet]
    let R' := cubePull R (fun _ ↦ g)
    let κ : K := -(a * t₀ + d) / (a * t₀ + b)
    let c : K := -a / (a * t₀ + b)
    have hκ : κ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hA_ne) hB_ne
    -- Pull `M₂ = m11 X0 X1 + m10 X0 + m01 X1 + m00` back via `u ↦ t₀ + u⁻¹` cleared by `X 0 * X 1`
    obtain ⟨m11, m10, m01, m00, hM₂_eq⟩ := bilinear_form_fin2 hM₂_d0 hM₂_d1
    let M : MvPolynomial (Fin 2) K :=
      C ((a * t₀ + b) ^ 3) *
        (C (m11 * t₀ ^ 2 + (m10 + m01) * t₀ + m00) * X 0 * X 1 +
         C (m11 * t₀ + m01) * X 0 + C (m11 * t₀ + m10) * X 1 + C m11)
    have hM_ne : M ≠ 0 := by
      intro hM0
      have hinner : C (m11 * t₀ ^ 2 + (m10 + m01) * t₀ + m00) * X 0 * X 1 +
          C (m11 * t₀ + m01) * X 0 + C (m11 * t₀ + m10) * X 1 + C m11 = (0 : MvPolynomial (Fin 2) K) :=
        (mul_eq_zero.mp hM0).resolve_left (C_ne_zero.mpr (pow_ne_zero 3 hB_ne))
      have he00 := congrArg (MvPolynomial.eval (![0, 0] : Fin 2 → K)) hinner
      have he10 := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → K)) hinner
      have he01 := congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → K)) hinner
      have he11 := congrArg (MvPolynomial.eval (![1, 1] : Fin 2 → K)) hinner
      simp only [map_add, map_mul, map_zero, eval_C, eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, add_zero, zero_add, mul_one] at he00 he10 he01 he11
      have hm11 : m11 = 0 := he00
      have hm01 : m01 = 0 := by linear_combination he10 - hm11 * (t₀ + 1)
      have hm10 : m10 = 0 := by linear_combination he01 - hm11 * (t₀ + 1)
      have hm00 : m00 = 0 := by
        linear_combination he11 - hm11 * (t₀ ^ 2 + 2 * t₀ + 1) - (hm10 + hm01) * (t₀ + 1)
      exact hM₂_ne (by rw [hM₂_eq, hm11, hm10, hm01, hm00]; simp)
    -- Verify `levelPoly R' = rename embLeft (rename midToLeft M) * (X 2 - C κ * X 1 - C c) ^ 2 * (X 3 - C κ * X 2 - C c)`
    -- by evaluating at all `u : Fin 4 → K` with `u 0 * u 1 * u 2 * u 3 ≠ 0`!
    have hfac' : levelPoly R' =
        rename embLeft (rename midToLeft M) *
          (X 2 - C κ * X 1 - C c) ^ 2 * (X 3 - C κ * X 2 - C c) := by
      set lhs := levelPoly R'
      set rhs := rename embLeft (rename midToLeft M) *
        (X 2 - C κ * X 1 - C c) ^ 2 * (X 3 - C κ * X 2 - C c)
      have hmul : (X 0 * X 1 * X 2 * X 3 : MvPolynomial (Fin 4) K) * (lhs - rhs) = 0 := by
        refine MvPolynomial.funext fun u => ?_
        rw [map_mul, map_sub, map_zero]
        by_cases hu : eval u (X 0 * X 1 * X 2 * X 3 : MvPolynomial (Fin 4) K) = 0
        · rw [hu, zero_mul]
        · refine mul_eq_zero_of_right _ (sub_eq_zero.mpr ?_)
          simp only [map_mul, eval_X] at hu
          have hu0 : u 0 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hu))
          have hu1 : u 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hu))
          have hu2 : u 2 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hu)
          have hu3 : u 3 ≠ 0 := right_ne_zero_of_mul hu
          have hden : ∀ i : Fin 4, g.2.2.1 * u i + g.2.2.2 ≠ 0 := fun i => by
            fin_cases i <;> simp [g, hu0, hu1, hu2, hu3]
          have hev := eval_levelPoly_cubePull_const hGood.1 g u hden
          change eval u lhs = _ at hev
          rw [hev, hfac]
          have hmob : ∀ t : K, t ≠ 0 → (g.1 * t + g.2.1) / (g.2.2.1 * t + g.2.2.2) = t₀ + t⁻¹ :=
            fun t ht => by simp only [g, one_mul, add_zero]; field_simp [ht]
          have hc_id : ∀ s t : K, s ≠ 0 → t ≠ 0 →
              s * t * eval ![t₀ + s⁻¹, t₀ + t⁻¹] c₀₂ = (a * t₀ + b) * (t - κ * s - c) := fun s t hs ht => by
            rw [hc₂_eq]
            simp only [map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, κ, c]
            field_simp [hs, ht, hB_ne]
            linear_combination s * t * hroot
          have hM_id : u 0 * u 1 * eval ![t₀ + (u 0)⁻¹, t₀ + (u 1)⁻¹] M₂ =
              eval ![u 0, u 1] (C (m11 * t₀ ^ 2 + (m10 + m01) * t₀ + m00) * X 0 * X 1 +
                C (m11 * t₀ + m01) * X 0 + C (m11 * t₀ + m10) * X 1 + C m11) := by
            rw [hM₂_eq]
            simp only [map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
            field_simp [hu0, hu1]; ring
          have hvecL : (fun i : Fin 4 => (g.1 * u i + g.2.1) / (g.2.2.1 * u i + g.2.2.2)) ∘
              embLeft ∘ midToLeft = ![t₀ + (u 0)⁻¹, t₀ + (u 1)⁻¹] := by
            funext i; fin_cases i <;> simp [embLeft, midToLeft, hmob _ hu0, hmob _ hu1]
          have hvecM : (fun i : Fin 4 => (g.1 * u i + g.2.1) / (g.2.2.1 * u i + g.2.2.2)) ∘
              embMid = ![t₀ + (u 1)⁻¹, t₀ + (u 2)⁻¹] := by
            funext i; fin_cases i <;> simp [embMid, hmob _ hu1, hmob _ hu2]
          have hvecR : (fun i : Fin 4 => (g.1 * u i + g.2.1) / (g.2.2.1 * u i + g.2.2.2)) ∘
              embRight ∘ midToRight = ![t₀ + (u 2)⁻¹, t₀ + (u 3)⁻¹] := by
            funext i; fin_cases i <;> simp [embRight, midToRight, hmob _ hu2, hmob _ hu3]
          simp only [map_mul, map_pow, eval_rename]
          rw [Function.comp_assoc, hvecL, hvecM, Function.comp_assoc, hvecR]
          simp only [g, one_mul, add_zero]
          have hprod_eq : (u 0 * u 1 ^ 3 * u 2 ^ 3 * u 3) *
              (eval ![t₀ + (u 0)⁻¹, t₀ + (u 1)⁻¹] M₂ * eval ![t₀ + (u 1)⁻¹, t₀ + (u 2)⁻¹] c₀₂ ^ 2 *
                eval ![t₀ + (u 2)⁻¹, t₀ + (u 3)⁻¹] c₀₂) =
              (u 0 * u 1 * eval ![t₀ + (u 0)⁻¹, t₀ + (u 1)⁻¹] M₂) *
                (u 1 * u 2 * eval ![t₀ + (u 1)⁻¹, t₀ + (u 2)⁻¹] c₀₂) ^ 2 *
                (u 2 * u 3 * eval ![t₀ + (u 2)⁻¹, t₀ + (u 3)⁻¹] c₀₂) := by ring
          rw [hprod_eq, hM_id, hc_id (u 1) (u 2) hu1 hu2, hc_id (u 2) (u 3) hu2 hu3]
          have hvecU : u ∘ embLeft ∘ midToLeft = ![u 0, u 1] := by
            funext i; fin_cases i <;> rfl
          simp only [rhs, M, map_mul, map_pow, map_sub, map_add, eval_rename, eval_C, eval_X]
          rw [Function.comp_assoc, hvecU]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
      have hXne : (X 0 * X 1 * X 2 * X 3 : MvPolynomial (Fin 4) K) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) (X_ne_zero 2)) (X_ne_zero 3)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hXne)
    exact ⟨g, κ, c, M, hg, hκ, hM_ne, O2ConjSInfra.goodRule_cubePull_const_of_gdet hGood hg,
      O2ConjSInfra.irrClass_of_irrClass_cubePull_const_of_gdet hGood hg, hfac'⟩

end

end IntegrableSystems.CubeType.O2ResidualD2Moving
