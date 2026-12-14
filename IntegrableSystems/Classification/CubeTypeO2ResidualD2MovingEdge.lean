module

public import IntegrableSystems.Classification.CubeTypeO2ResidualD2MovingSetup
public import IntegrableSystems.Classification.CubeTypeO2ResidualD2MovingMixed
public import IntegrableSystems.Classification.CubeTypeO2ResidualWeightedCube

/-!
# Edge-Jet Exclusions for Nonconstant-Exit D2 Shapes (`docs/conjectures/o2-rds-astra.md` §10 & §18.1)

This module proves two core edge-jet results unconditionally:

1. **Lemma 18.1 (`mobius_of_outerEdge_rational_deg_le_one`)**:
   If an irreducible polynomial `c₀₂ : MvPolynomial (Fin 2) K` with `c₀₂.degreeOf 1 = 1` and
   `1 ≤ c₀₂.degreeOf 0` satisfies an affine-in-`X 0` rational identity `A' * c₀B = B' * c₀A`
   over any field extension `L/K` (`A' ≠ 0`, `A'.natDegree ≤ 1`, `B'.natDegree ≤ 1`), then
   `c₀₂.degreeOf 0 = 1`, i.e., the exit map `ψ` is Möbius.
   This covers BOTH outer-edge jets `ψ' e₄` and `ψ' e₆` (and the middle-edge Möbius step in §10.1).
2. **Theorem 10.1 (`false_of_middle_edge_affine`)**:
   After affine normalization `Y(t) = κ t + c` (`κ ≠ 0`), no irreducible full-support multiaffine
   GA rule `R` has `W = B + (κ X₅ + c) A` vanishing on `Π₁`, `L₁₂ ∩ {H₄ = 0}`, and `L₂₃ ∩ {H₆ = 0}`,
   with `A|_{Π₁} ≠ 0`, `A|_{L₁₂ ∩ {H₄ = 0}} ≠ 0`, `f|_{L₁₂}` blind to `X₆`, and `f|_{L₂₃}` blind
   to `X₄`. Both pivot cases (§10.3 nonzero hypersurface pivots and §10.4 vanishing hypersurface
   pivots) are proved directly, yielding `W = 0` and contradicting `Irreducible R ∧ R.vars = univ`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ResidualD2Moving

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2Thm5Statement
open IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2ConjSInfra
open IntegrableSystems.CubeType.O2Residual
open IntegrableSystems.CubeType.O2ResidualPivot
open IntegrableSystems.CubeType.O2ResidualJacobianRational
open IntegrableSystems.CubeType.O2ResidualD1Reduction
open IntegrableSystems.CubeType.O2ResidualD1DirectBridge

noncomputable section

private theorem aeval_aeval_edge {R : Type*} [CommSemiring R] {α β γ : Type*}
    (g : β → MvPolynomial γ R) (f : α → MvPolynomial β R) (P : MvPolynomial α R) :
    aeval g (aeval f P) = aeval (fun i => aeval g (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C, MvPolynomial.algebraMap_eq, aeval_C, MvPolynomial.algebraMap_eq, aeval_C, MvPolynomial.algebraMap_eq]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | mul_X a i ha => rw [map_mul, map_mul, map_mul, ha, aeval_X, aeval_X]

/-! ## Section 1: Lemma 18.1 — Outer-edge (and middle-edge) Möbius rigidity -/

section Lemma181

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **Lemma 18.1 (algebraic core)**: if `c₀₂ : MvPolynomial (Fin 2) K` is irreducible with
`c₀₂.degreeOf 1 = 1`, `1 ≤ c₀₂.degreeOf 0`, and its `X 1`-coefficients
`c₀A = pderiv 1 c₀₂`, `c₀B = aeval (update X 1 0) c₀₂` (viewed as univariate polynomials in `X 0`
over `K`, then mapped to `Polynomial L`) satisfy `A' * c₀B_L = B' * c₀A_L` for some
`A', B' : Polynomial L` with `A' ≠ 0`, `A'.natDegree ≤ 1`, `B'.natDegree ≤ 1`,
then `c₀₂.degreeOf 0 = 1` (i.e., `ψ` is Möbius). -/
theorem mobius_of_rational_deg_le_one
    {c₀₂ : MvPolynomial (Fin 2) K} (hc₂ : Irreducible c₀₂)
    (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc1 : c₀₂.degreeOf 1 = 1)
    {A' B' : Polynomial L} (hA' : A' ≠ 0) (hA'_deg : A'.natDegree ≤ 1) (hB'_deg : B'.natDegree ≤ 1)
    (hid : A' * Polynomial.map (algebraMap K L)
        (aeval (![Polynomial.X, (0 : Polynomial K)] : Fin 2 → Polynomial K)
          (aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂)) =
      B' * Polynomial.map (algebraMap K L)
        (aeval (![Polynomial.X, (0 : Polynomial K)] : Fin 2 → Polynomial K) (pderiv 1 c₀₂))) :
    c₀₂.degreeOf 0 = 1 := by
  -- Extract `c₀₂ = X 1 * γ₂ + δ₂` with `γ₂, δ₂` free of `X 1`
  obtain ⟨hdec, hγ_d1, hδ_d1⟩ := affine_decomp_var (1 : Fin 2) (le_of_eq hdc1)
  set γ₂ := pderiv (1 : Fin 2) c₀₂
  set δ₂ := aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂
  let toUni : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
    aeval (![Polynomial.X, (0 : Polynomial K)] : Fin 2 → Polynomial K)
  let fromUni : Polynomial K →ₐ[K] MvPolynomial (Fin 2) K :=
    Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K)
  have hround : ∀ f : MvPolynomial (Fin 2) K, f.degreeOf 1 = 0 → fromUni (toUni f) = f := by
    intro f hf1
    have hcomp : ∀ p : MvPolynomial (Fin 2) K,
        fromUni (toUni p) = aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => simp [fromUni, toUni]
      | add a b ha hb => simp [map_add, ha, hb]
      | mul_X a j ha =>
        fin_cases j <;> simp [fromUni, toUni, ha]
    rw [hcomp f]
    conv_rhs => rw [← aeval_X_left_apply f]
    exact aeval_eq_of_degreeOf_eq_zero hf1 (fun j hj => by fin_cases j <;> simp at hj ⊢)
  have hdeg_uni : ∀ f : MvPolynomial (Fin 2) K, f.degreeOf 1 = 0 → (toUni f).natDegree = f.degreeOf 0 := by
    intro f hf1
    have hle1 : (toUni f).natDegree ≤ f.degreeOf 0 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro n hn
      have h1 : f = fromUni (toUni f) := (hround f hf1).symm
      -- Compare `coeff (Finsupp.single 0 n)` of `fromUni p` = `p.coeff n`!
      have hc : (fromUni (toUni f)).coeff (Finsupp.single 0 n) = (toUni f).coeff n := by
        induction (toUni f) using Polynomial.induction_on' with
        | add p q hp hq => simp [map_add, hp, hq]
        | monomial k a =>
          simp only [fromUni, Polynomial.aeval_monomial, Polynomial.coeff_monomial,
            MvPolynomial.algebraMap_eq]
          rw [coeff_C_mul, show (X 0 : MvPolynomial (Fin 2) K) ^ k = monomial (Finsupp.single 0 k) 1 by
            rw [MvPolynomial.X, monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one], coeff_monomial]
          by_cases hkn : k = n
          · subst hkn; simp
          · have hne : Finsupp.single (0 : Fin 2) k ≠ Finsupp.single 0 n := fun h =>
              hkn (by have := congrArg (fun g : Fin 2 →₀ ℕ => g 0) h; simpa using this)
            simp [hne, hkn]
      rw [← hc, ← h1]
      by_contra hne
      have := le_degreeOf_of_mem_support (0 : Fin 2) (mem_support_iff.mpr hne)
      simp at this; omega
    have hle2 : f.degreeOf 0 ≤ (toUni f).natDegree := by
      conv_lhs => rw [← hround f hf1]
      -- `fromUni p` has `degreeOf 0 ≤ p.natDegree`
      have hfrom : ∀ p : Polynomial K, (fromUni p).degreeOf 0 ≤ p.natDegree := by
        intro p
        rw [degreeOf_eq_sup]
        refine Finset.sup_le fun m hm => ?_
        by_contra hlt
        push Not at hlt
        apply (mem_support_iff.mp hm)
        rw [p.as_sum_range, map_sum, coeff_sum]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hklt : k < p.natDegree + 1 := Finset.mem_range.mp hk
        simp only [fromUni, Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
        rw [coeff_C_mul, show (X 0 : MvPolynomial (Fin 2) K) ^ k = monomial (Finsupp.single 0 k) 1 by
          rw [MvPolynomial.X, monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one], coeff_monomial]
        have hne : Finsupp.single (0 : Fin 2) k ≠ m := fun h => by
          have := congrArg (fun g : Fin 2 →₀ ℕ => g 0) h; simp at this; omega
        simp [hne]
      exact hfrom (toUni f)
    omega
  -- `toUni γ₂` and `toUni δ₂` are coprime in `Polynomial K` (since `c₀₂ = X 1 * γ₂ + δ₂` is irreducible)!
  have hrel_K : IsRelPrime (toUni γ₂) (toUni δ₂) := by
    intro d hd1 hd2
    have h1 : fromUni d ∣ γ₂ := by
      obtain ⟨q, hq⟩ := hd1; refine ⟨fromUni q, ?_⟩
      rw [← hround γ₂ hγ_d1, hq, map_mul]
    have h2 : fromUni d ∣ δ₂ := by
      obtain ⟨q, hq⟩ := hd2; refine ⟨fromUni q, ?_⟩
      rw [← hround δ₂ hδ_d1, hq, map_mul]
    have hd_c : fromUni d ∣ c₀₂ := by rw [hdec]; exact dvd_add (dvd_mul_of_dvd_right h1 _) h2
    obtain ⟨k, hk⟩ := hd_c
    rcases hc₂.isUnit_or_isUnit hk with hu | hk_u
    · -- `IsUnit (fromUni d)` ⇒ `IsUnit d`
      obtain ⟨v, hv⟩ := hu.exists_right_inv
      have hv_d1 : v.degreeOf 1 = 0 := by
        have hv_ne : v ≠ 0 := fun h => by rw [h, mul_zero] at hv; exact zero_ne_one hv
        have := degreeOf_mul_eq (n := (1 : Fin 2)) hu.ne_zero hv_ne
        rw [hv, degreeOf_one] at this; omega
      have : d * toUni v = 1 := by
        have h' := congrArg toUni hv
        rw [map_mul, map_one] at h'
        have htf : ∀ p : Polynomial K, toUni (fromUni p) = p := fun p => by
          induction p using Polynomial.induction_on' with
          | add a b ha hb => rw [map_add, map_add, ha, hb]
          | monomial k a => simp [fromUni, toUni, Polynomial.C_mul_X_pow_eq_monomial]
        rwa [htf d] at h'
      exact isUnit_iff_exists_inv.mpr ⟨toUni v, this⟩
    · exfalso
      have hfd_d1_all : ∀ p : Polynomial K, (fromUni p).degreeOf 1 = 0 := fun p => by
        induction p using Polynomial.induction_on' with
        | add a b ha hb =>
          rw [map_add]
          exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le ha.le hb.le))
        | monomial k a =>
          simp only [fromUni, Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
          exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by
            rw [degreeOf_C, zero_add]
            exact (degreeOf_pow_le _ _ _).trans (by rw [degreeOf_X]; simp)))
      have hfd_d1 : (fromUni d).degreeOf 1 = 0 := hfd_d1_all d
      have hk_d1 : k.degreeOf 1 = 0 := by
        obtain ⟨v, hv⟩ := hk_u.exists_right_inv
        have hv0 : v ≠ 0 := fun h => by rw [h, mul_zero] at hv; exact zero_ne_one hv
        have := degreeOf_mul_eq (n := (1 : Fin 2)) hk_u.ne_zero hv0
        rw [hv, degreeOf_one] at this; omega
      have := degreeOf_mul_eq (n := (1 : Fin 2)) (left_ne_zero_of_mul (hk ▸ hc₂.ne_zero)) hk_u.ne_zero
      rw [← hk, hdc1, hfd_d1, hk_d1] at this; omega
  -- Bezout in `Polynomial K` (a PID) transports coprimality to `Polynomial L`!
  have hbez := IsRelPrime.isCoprime hrel_K
  obtain ⟨u, v, huv⟩ := hbez
  have huv_L : Polynomial.map (algebraMap K L) u * Polynomial.map (algebraMap K L) (toUni γ₂) +
      Polynomial.map (algebraMap K L) v * Polynomial.map (algebraMap K L) (toUni δ₂) = 1 := by
    have := congrArg (Polynomial.map (algebraMap K L)) huv
    simpa [Polynomial.map_add, Polynomial.map_mul] using this
  have hcop_L : IsCoprime (Polynomial.map (algebraMap K L) (toUni γ₂))
      (Polynomial.map (algebraMap K L) (toUni δ₂)) := ⟨_, _, huv_L⟩
  -- Since `A' * δ_L = B' * γ_L` and `IsCoprime γ_L δ_L`, `γ_L ∣ A'` and `δ_L ∣ B'`!
  have hγ_dvd : Polynomial.map (algebraMap K L) (toUni γ₂) ∣ A' :=
    hcop_L.dvd_of_dvd_mul_right ⟨B', by linear_combination hid⟩
  have hδ_dvd : Polynomial.map (algebraMap K L) (toUni δ₂) ∣ B' :=
    hcop_L.symm.dvd_of_dvd_mul_right ⟨A', by linear_combination -hid⟩
  have hγ_deg : (toUni γ₂).natDegree ≤ 1 := by
    have h1 := Polynomial.natDegree_le_of_dvd hγ_dvd hA'
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective] at h1
    omega
  have hδ_deg : (toUni δ₂).natDegree ≤ 1 := by
    by_cases hB'0 : B' = 0
    · rw [hB'0, zero_mul] at hid
      have hδ0 : Polynomial.map (algebraMap K L) (toUni δ₂) = 0 :=
        (mul_eq_zero.mp hid).resolve_left hA'
      have : toUni δ₂ = 0 := Polynomial.map_injective _ (algebraMap K L).injective (by simpa using hδ0)
      rw [this, Polynomial.natDegree_zero]; omega
    · have h1 := Polynomial.natDegree_le_of_dvd hδ_dvd hB'0
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective] at h1
      omega
  rw [hdeg_uni γ₂ hγ_d1] at hγ_deg
  rw [hdeg_uni δ₂ hδ_d1] at hδ_deg
  -- `c₀₂ = X 1 * γ₂ + δ₂` ⇒ `c₀₂.degreeOf 0 ≤ max (γ₂.degreeOf 0) (δ₂.degreeOf 0) ≤ 1`!
  have hle : c₀₂.degreeOf 0 ≤ 1 := by
    rw [hdec]
    refine le_trans (degreeOf_add_le _ _ _) (max_le ?_ hδ_deg)
    refine le_trans (degreeOf_mul_le _ _ _) ?_
    rw [degreeOf_X]; simp; exact hγ_deg
  omega

end Lemma181

/-! ## Section 2: Theorem 10.1 — Middle-edge global factorization and contradiction -/

section Theorem101

variable {K : Type*} [Field K]

/-- Decomposition of any polynomial `W : MvPolynomial (Fin 7) K` that is multiaffine in
`X 1, X 2, X 3` and vanishes on the diagonal `Π₁ = {X 1 = X 2 = X 3}`:
`W = (X 1 - X 2) * L₁ + (X 3 - X 2) * L₃`,
with `L₁` free of `X 1, X 2`, `L₃` free of `X 2, X 3`, and `L₁.degreeOf 3 ≤ 1`, `L₃.degreeOf 1 ≤ 1`,
and `L₁, L₃` inheriting the `X 4, X 6` degree bounds of `W`. -/
theorem diag_vanish_decomp_fin7 {W : MvPolynomial (Fin 7) K}
    (h1 : W.degreeOf 1 ≤ 1) (h2 : W.degreeOf 2 ≤ 1) (h3 : W.degreeOf 3 ≤ 1)
    (h4 : W.degreeOf 4 ≤ 1) (h6 : W.degreeOf 6 ≤ 1)
    (hdiag : aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) W = 0) :
    ∃ L₁ L₃ : MvPolynomial (Fin 7) K,
      W = (X 1 - X 2) * L₁ + (X 3 - X 2) * L₃ ∧
      L₁.degreeOf 1 = 0 ∧ L₁.degreeOf 2 = 0 ∧ L₁.degreeOf 3 ≤ 1 ∧ L₁.degreeOf 6 ≤ 1 ∧
      L₃.degreeOf 2 = 0 ∧ L₃.degreeOf 3 = 0 ∧ L₃.degreeOf 1 ≤ 1 ∧ L₃.degreeOf 4 ≤ 1 := by
  -- Extract the 8 multiaffine coefficients in `(X 1, X 2, X 3)` via `pderiv` and evaluation at `0`!
  let ev1 : MvPolynomial (Fin 7) K →ₐ[K] MvPolynomial (Fin 7) K := aeval (update X 1 0)
  let ev2 : MvPolynomial (Fin 7) K →ₐ[K] MvPolynomial (Fin 7) K := aeval (update X 2 0)
  let ev3 : MvPolynomial (Fin 7) K →ₐ[K] MvPolynomial (Fin 7) K := aeval (update X 3 0)
  -- Helper: `pderiv` and `ev` preserve `degreeOf j ≤ d` and kill their own variable
  have hdec1 := affine_decomp_var (1 : Fin 7) h1
  have hdec2 := affine_decomp_var (2 : Fin 7) h2
  have hdec3 := affine_decomp_var (3 : Fin 7) h3
  -- Better: expand `W` directly via `hdec1`, then `hdec2` on each part, then `hdec3` on each part!
  set A1 := pderiv (1 : Fin 7) W
  set B1 := ev1 W
  have hW1 : W = X 1 * A1 + B1 := hdec1.1
  have hA1_d1 : A1.degreeOf 1 = 0 := hdec1.2.1
  have hB1_d1 : B1.degreeOf 1 = 0 := hdec1.2.2
  have hpd_le : ∀ (i j : Fin 7) (P : MvPolynomial (Fin 7) K), (pderiv i P).degreeOf j ≤ P.degreeOf j := by
    intro i j P
    rw [degreeOf_eq_sup]
    refine Finset.sup_le fun m hm => ?_
    rw [mem_support_iff, coeff_pderiv] at hm
    have hne : P.coeff (m + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul hm
    have hle := le_degreeOf_of_mem_support j (mem_support_iff.mpr hne)
    simp only [Finsupp.coe_add, Pi.add_apply] at hle; omega
  have hev_le : ∀ (i j : Fin 7) (P : MvPolynomial (Fin 7) K),
      (aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) i 0) P).degreeOf j ≤ P.degreeOf j := by
    intro i j P
    rw [degreeOf_eq_sup]
    refine Finset.sup_le fun m hm => ?_
    by_contra hlt; push Not at hlt
    apply (mem_support_iff.mp hm)
    rw [P.as_sum, map_sum, coeff_sum]
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    by_cases hni : n i = 0
    · have hprod : ∏ k : Fin 7, update (X : Fin 7 → MvPolynomial (Fin 7) K) i 0 k ^ n k =
          monomial n 1 := by
        rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        refine Finset.prod_congr rfl fun k _ => ?_
        by_cases hki : k = i
        · subst hki; simp [hni]
        · simp [update, hki]
      rw [hprod, MvPolynomial.algebraMap_eq, coeff_C_mul, coeff_monomial]
      have hne : n ≠ m := fun heq => by
        subst heq; have := le_degreeOf_of_mem_support j hn; omega
      simp [hne]
    · have hzero : ∏ k : Fin 7, update (X : Fin 7 → MvPolynomial (Fin 7) K) i 0 k ^ n k = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [update, zero_pow hni])
      rw [hzero, mul_zero]; rfl
  -- Expand `A1` and `B1` in `X 2`:
  have hA1_2 := affine_decomp_var (2 : Fin 7) (le_trans (hpd_le 1 2 W) h2)
  have hB1_2 := affine_decomp_var (2 : Fin 7) (le_trans (hev_le 1 2 W) h2)
  set w12_full := pderiv (2 : Fin 7) A1
  set w1_full := ev2 A1
  set w2_full := pderiv (2 : Fin 7) B1
  set w0_full := ev2 B1
  -- Expand each in `X 3`:
  have hw12_3 := affine_decomp_var (3 : Fin 7) (le_trans (hpd_le 2 3 A1) (le_trans (hpd_le 1 3 W) h3))
  have hw1_3 := affine_decomp_var (3 : Fin 7) (le_trans (hev_le 2 3 A1) (le_trans (hpd_le 1 3 W) h3))
  have hw2_3 := affine_decomp_var (3 : Fin 7) (le_trans (hpd_le 2 3 B1) (le_trans (hev_le 1 3 W) h3))
  have hw0_3 := affine_decomp_var (3 : Fin 7) (le_trans (hev_le 2 3 B1) (le_trans (hev_le 1 3 W) h3))
  set w123 := pderiv (3 : Fin 7) w12_full
  set w12 := ev3 w12_full
  set w13 := pderiv (3 : Fin 7) w1_full
  set w1 := ev3 w1_full
  set w23 := pderiv (3 : Fin 7) w2_full
  set w2 := ev3 w2_full
  set w3 := pderiv (3 : Fin 7) w0_full
  set w0 := ev3 w0_full
  have hW_exp : W = w0 + X 1 * w1 + X 2 * w2 + X 3 * w3 +
      X 1 * X 2 * w12 + X 1 * X 3 * w13 + X 2 * X 3 * w23 + X 1 * X 2 * X 3 * w123 := by
    have e1 := hW1; have e2 := hA1_2.1; have e3 := hB1_2.1
    have e4 := hw12_3.1; have e5 := hw1_3.1; have e6 := hw2_3.1; have e7 := hw0_3.1
    change A1 = X 2 * w12_full + w1_full at e2
    change B1 = X 2 * w2_full + w0_full at e3
    change w12_full = X 3 * w123 + w12 at e4
    change w1_full = X 3 * w13 + w1 at e5
    change w2_full = X 3 * w23 + w2 at e6
    change w0_full = X 3 * w3 + w0 at e7
    rw [e1, e2, e3, e4, e5, e6, e7]; ring
  -- Every `w_*` has `degreeOf 1 = degreeOf 2 = degreeOf 3 = 0` and `degreeOf 4 ≤ 1`, `degreeOf 6 ≤ 1`!
  have hfree : ∀ (P : MvPolynomial (Fin 7) K),
      P = w0 ∨ P = w1 ∨ P = w2 ∨ P = w3 ∨ P = w12 ∨ P = w13 ∨ P = w23 ∨ P = w123 →
      P.degreeOf 1 = 0 ∧ P.degreeOf 2 = 0 ∧ P.degreeOf 3 = 0 ∧ P.degreeOf 4 ≤ 1 ∧ P.degreeOf 6 ≤ 1 := by
    intro P hP
    have hd1 : ∀ (a : MvPolynomial (Fin 7) K), a.degreeOf 1 = 0 →
        (pderiv 2 a).degreeOf 1 = 0 ∧ (ev2 a).degreeOf 1 = 0 ∧
        (pderiv 3 a).degreeOf 1 = 0 ∧ (ev3 a).degreeOf 1 = 0 := fun a ha =>
      ⟨Nat.eq_zero_of_le_zero ((hpd_le 2 1 a).trans ha.le),
       Nat.eq_zero_of_le_zero ((hev_le 2 1 a).trans ha.le),
       Nat.eq_zero_of_le_zero ((hpd_le 3 1 a).trans ha.le),
       Nat.eq_zero_of_le_zero ((hev_le 3 1 a).trans ha.le)⟩
    have hd2 : ∀ (a : MvPolynomial (Fin 7) K), a.degreeOf 2 = 0 →
        (pderiv 3 a).degreeOf 2 = 0 ∧ (ev3 a).degreeOf 2 = 0 := fun a ha =>
      ⟨Nat.eq_zero_of_le_zero ((hpd_le 3 2 a).trans ha.le),
       Nat.eq_zero_of_le_zero ((hev_le 3 2 a).trans ha.le)⟩
    rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(hd1 _ (hd1 _ hB1_d1).2.1).2.2.2, (hd2 _ hB1_2.2.2).2, hw0_3.2.2,
        (hev_le 3 4 _).trans ((hev_le 2 4 _).trans ((hev_le 1 4 _).trans h4)),
        (hev_le 3 6 _).trans ((hev_le 2 6 _).trans ((hev_le 1 6 _).trans h6))⟩
    · exact ⟨(hd1 _ (hd1 _ hA1_d1).2.1).2.2.2, (hd2 _ hA1_2.2.2).2, hw1_3.2.2,
        (hev_le 3 4 _).trans ((hev_le 2 4 _).trans ((hpd_le 1 4 _).trans h4)),
        (hev_le 3 6 _).trans ((hev_le 2 6 _).trans ((hpd_le 1 6 _).trans h6))⟩
    · exact ⟨(hd1 _ (hd1 _ hB1_d1).1).2.2.2, (hd2 _ hB1_2.2.1).2, hw2_3.2.2,
        (hev_le 3 4 _).trans ((hpd_le 2 4 _).trans ((hev_le 1 4 _).trans h4)),
        (hev_le 3 6 _).trans ((hpd_le 2 6 _).trans ((hev_le 1 6 _).trans h6))⟩
    · exact ⟨(hd1 _ (hd1 _ hB1_d1).2.1).2.2.1, (hd2 _ hB1_2.2.2).1, hw0_3.2.1,
        (hpd_le 3 4 _).trans ((hev_le 2 4 _).trans ((hev_le 1 4 _).trans h4)),
        (hpd_le 3 6 _).trans ((hev_le 2 6 _).trans ((hev_le 1 6 _).trans h6))⟩
    · exact ⟨(hd1 _ (hd1 _ hA1_d1).1).2.2.2, (hd2 _ hA1_2.2.1).2, hw12_3.2.2,
        (hev_le 3 4 _).trans ((hpd_le 2 4 _).trans ((hpd_le 1 4 _).trans h4)),
        (hev_le 3 6 _).trans ((hpd_le 2 6 _).trans ((hpd_le 1 6 _).trans h6))⟩
    · exact ⟨(hd1 _ (hd1 _ hA1_d1).2.1).2.2.1, (hd2 _ hA1_2.2.2).1, hw1_3.2.1,
        (hpd_le 3 4 _).trans ((hev_le 2 4 _).trans ((hpd_le 1 4 _).trans h4)),
        (hpd_le 3 6 _).trans ((hev_le 2 6 _).trans ((hpd_le 1 6 _).trans h6))⟩
    · exact ⟨(hd1 _ (hd1 _ hB1_d1).1).2.2.1, (hd2 _ hB1_2.2.1).1, hw2_3.2.1,
        (hpd_le 3 4 _).trans ((hpd_le 2 4 _).trans ((hev_le 1 4 _).trans h4)),
        (hpd_le 3 6 _).trans ((hpd_le 2 6 _).trans ((hev_le 1 6 _).trans h6))⟩
    · exact ⟨(hd1 _ (hd1 _ hA1_d1).1).2.2.1, (hd2 _ hA1_2.2.1).1, hw12_3.2.1,
        (hpd_le 3 4 _).trans ((hpd_le 2 4 _).trans ((hpd_le 1 4 _).trans h4)),
        (hpd_le 3 6 _).trans ((hpd_le 2 6 _).trans ((hpd_le 1 6 _).trans h6))⟩
  -- Substitute `X 1 = X 2 = X 3` into `hW_exp`: `w0 + X 1 * (w1 + w2 + w3) + X 1 ^ 2 * (w12 + w13 + w23) + X 1 ^ 3 * w123 = 0`!
  let diagMap : Fin 7 → MvPolynomial (Fin 7) K := ![X 0, X 1, X 1, X 1, X 4, X 5, X 6]
  have hfix_diag : ∀ P : MvPolynomial (Fin 7) K,
      P.degreeOf 1 = 0 → P.degreeOf 2 = 0 → P.degreeOf 3 = 0 → aeval diagMap P = P := fun P h1P h2P h3P => by
    have ha := aeval_eq_of_degreeOf_eq_zero (f := diagMap)
      (g := (![X 0, X 1, X 2, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K)) h2P
      (fun j hj => by fin_cases j <;> simp [diagMap] at hj ⊢)
    have hb := aeval_eq_of_degreeOf_eq_zero
      (f := (![X 0, X 1, X 2, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K))
      (g := X) h3P (fun j hj => by fin_cases j <;> simp at hj ⊢)
    rw [ha, hb, aeval_X_left_apply]
  have hpoly_X1 : w0 + X 1 * (w1 + w2 + w3) + X 1 ^ 2 * (w12 + w13 + w23) + X 1 ^ 3 * w123 = 0 := by
    have h : aeval diagMap W = 0 := hdiag
    rw [hW_exp] at h
    simp only [map_add, map_mul, aeval_X,
      hfix_diag w0 (hfree _ (Or.inl rfl)).1 (hfree _ (Or.inl rfl)).2.1 (hfree _ (Or.inl rfl)).2.2.1,
      hfix_diag w1 (hfree _ (Or.inr (Or.inl rfl))).1 (hfree _ (Or.inr (Or.inl rfl))).2.1 (hfree _ (Or.inr (Or.inl rfl))).2.2.1,
      hfix_diag w2 (hfree _ (Or.inr (Or.inr (Or.inl rfl)))).1 (hfree _ (Or.inr (Or.inr (Or.inl rfl)))).2.1 (hfree _ (Or.inr (Or.inr (Or.inl rfl)))).2.2.1,
      hfix_diag w3 (hfree _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).1 (hfree _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).2.1 (hfree _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).2.2.1,
      hfix_diag w12 (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).1 (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).2.1 (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).2.2.1,
      hfix_diag w13 (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).1 (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).2.1 (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).2.2.1,
      hfix_diag w23 (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))).1 (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))).2.1 (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))).2.2.1,
      hfix_diag w123 (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))).1 (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))).2.1 (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))).2.2.1] at h
    simp only [diagMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h
  -- Extract coefficients of `X 1^0, X 1^1, X 1^2, X 1^3` (all `w_*` have `degreeOf 1 = 0`!)
  have hcoeff_X1 : ∀ (c0 c1 c2 c3 : MvPolynomial (Fin 7) K),
      c0.degreeOf 1 = 0 → c1.degreeOf 1 = 0 → c2.degreeOf 1 = 0 → c3.degreeOf 1 = 0 →
      c0 + X 1 * c1 + X 1 ^ 2 * c2 + X 1 ^ 3 * c3 = 0 →
      c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
    intro c0 c1 c2 c3 h0 h1' h2' h3' heq
    have hcoeff_k : ∀ (k : ℕ) (c : MvPolynomial (Fin 7) K) (m : Fin 7 →₀ ℕ),
        c.degreeOf 1 = 0 → m 1 = 0 → (X 1 ^ k * c).coeff (m + Finsupp.single 1 k) = c.coeff m ∧
        ∀ j : ℕ, j ≠ k → (X 1 ^ j * c).coeff (m + Finsupp.single 1 k) = 0 := by
      intro k c m hc hm1
      have hXpow : ∀ j : ℕ, (X 1 : MvPolynomial (Fin 7) K) ^ j * c =
          monomial (Finsupp.single 1 j) 1 * c := fun j => by
        rw [MvPolynomial.X, monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
      constructor
      · rw [hXpow k, coeff_monomial_mul', if_pos (by intro i; by_cases hi : i = 1 <;> simp [hi, Finsupp.single_apply])]
        simp
      · intro j hjk
        rw [hXpow j, coeff_monomial_mul']
        split_ifs with hle
        · by_contra hne
          have hdeg := le_trans (le_degreeOf_of_mem_support 1 (mem_support_iff.mpr (by simpa using hne))) (le_of_eq hc)
          have hsub : ((m + Finsupp.single (1 : Fin 7) k - Finsupp.single (1 : Fin 7) j) : Fin 7 →₀ ℕ) 1 = k - j := by
            simp [Finsupp.tsub_apply, hm1]
          have hle1 : j ≤ k := by have := hle 1; simp [hm1] at this; exact this
          omega
        · rfl
    have hc0 : c0 = 0 := by
      ext m
      by_cases hm1 : m 1 = 0
      · have h := congrArg (fun P : MvPolynomial (Fin 7) K => P.coeff (m + Finsupp.single 1 0)) heq
        simp only [Finsupp.single_zero, add_zero] at h
        have h10 := (hcoeff_k 0 c1 m h1' hm1).2 1 (by decide)
        have h20 := (hcoeff_k 0 c2 m h2' hm1).2 2 (by decide)
        have h30 := (hcoeff_k 0 c3 m h3' hm1).2 3 (by decide)
        simp only [Finsupp.single_zero, add_zero, pow_one] at h10 h20 h30
        simpa [AddMonoidAlgebra.coeff_add, h10, h20, h30] using h
      · by_contra hne
        have := le_trans (le_degreeOf_of_mem_support 1 (mem_support_iff.mpr hne)) (le_of_eq h0); omega
    have hc1 : c1 = 0 := by
      ext m
      by_cases hm1 : m 1 = 0
      · have h := congrArg (fun P : MvPolynomial (Fin 7) K => P.coeff (m + Finsupp.single 1 1)) heq
        rw [hc0, zero_add] at h
        have h11 := (hcoeff_k 1 c1 m h1' hm1).1
        have h21 := (hcoeff_k 1 c2 m h2' hm1).2 2 (by decide)
        have h31 := (hcoeff_k 1 c3 m h3' hm1).2 3 (by decide)
        simp only [pow_one] at h11
        simpa [AddMonoidAlgebra.coeff_add, h11, h21, h31] using h
      · by_contra hne
        have := le_trans (le_degreeOf_of_mem_support 1 (mem_support_iff.mpr hne)) (le_of_eq h1'); omega
    have hc2 : c2 = 0 := by
      ext m
      by_cases hm1 : m 1 = 0
      · have h := congrArg (fun P : MvPolynomial (Fin 7) K => P.coeff (m + Finsupp.single 1 2)) heq
        rw [hc0, hc1, mul_zero, add_zero, zero_add] at h
        have h22 := (hcoeff_k 2 c2 m h2' hm1).1
        have h32 := (hcoeff_k 2 c3 m h3' hm1).2 3 (by decide)
        simpa [AddMonoidAlgebra.coeff_add, h22, h32] using h
      · by_contra hne
        have := le_trans (le_degreeOf_of_mem_support 1 (mem_support_iff.mpr hne)) (le_of_eq h2'); omega
    have hc3 : c3 = 0 := by
      ext m
      by_cases hm1 : m 1 = 0
      · have h := congrArg (fun P : MvPolynomial (Fin 7) K => P.coeff (m + Finsupp.single 1 3)) heq
        rw [hc0, hc1, hc2, mul_zero, mul_zero, add_zero, zero_add, zero_add] at h
        have h33 := (hcoeff_k 3 c3 m h3' hm1).1
        simpa [h33] using h
      · by_contra hne
        have := le_trans (le_degreeOf_of_mem_support 1 (mem_support_iff.mpr hne)) (le_of_eq h3'); omega
    exact ⟨hc0, hc1, hc2, hc3⟩
  have hsum1_d1 : (w1 + w2 + w3).degreeOf 1 = 0 := Nat.eq_zero_of_le_zero <|
    (degreeOf_add_le _ _ _).trans (max_le ((degreeOf_add_le _ _ _).trans (max_le
      (hfree _ (Or.inr (Or.inl rfl))).1.le (hfree _ (Or.inr (Or.inr (Or.inl rfl)))).1.le))
      (hfree _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).1.le)
  have hsum2_d1 : (w12 + w13 + w23).degreeOf 1 = 0 := Nat.eq_zero_of_le_zero <|
    (degreeOf_add_le _ _ _).trans (max_le ((degreeOf_add_le _ _ _).trans (max_le
      (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).1.le
      (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).1.le))
      (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))).1.le)
  obtain ⟨hw0_0, hw123_sum, hw2_sum, hw123_0⟩ := hcoeff_X1 w0 (w1 + w2 + w3) (w12 + w13 + w23) w123
    (hfree _ (Or.inl rfl)).1 hsum1_d1 hsum2_d1
    (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))).1 hpoly_X1
  -- Set `L₁ = w1 + (w13 + w12) * X 3` and `L₃ = w3 - w12 * X 1`!
  refine ⟨w1 + (w13 + w12) * X 3, w3 - w12 * X 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination hW_exp + hw0_0 + X 2 * hw123_sum + X 2 * X 3 * hw2_sum + X 1 * X 2 * X 3 * hw123_0
  · exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le
      (hfree _ (Or.inr (Or.inl rfl))).1.le
      ((degreeOf_mul_le _ _ _).trans (by
        rw [degreeOf_X]; simp
        exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le
          (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).1.le
          (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).1.le))))))
  · exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le
      (hfree _ (Or.inr (Or.inl rfl))).2.1.le
      ((degreeOf_mul_le _ _ _).trans (by
        rw [degreeOf_X]; simp
        exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le
          (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).2.1.le
          (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).2.1.le))))))
  · exact (degreeOf_add_le _ _ _).trans (max_le
      (by rw [(hfree _ (Or.inr (Or.inl rfl))).2.2.1]; omega)
      ((degreeOf_mul_le _ _ _).trans (by
        rw [degreeOf_X]; simp
        have h30 : (w13 + w12).degreeOf 3 = 0 := Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le
          (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).2.2.1.le
          (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).2.2.1.le))
        rw [h30])))
  · exact (degreeOf_add_le _ _ _).trans (max_le
      (hfree _ (Or.inr (Or.inl rfl))).2.2.2.2
      ((degreeOf_mul_le _ _ _).trans (by
        rw [degreeOf_X]; simp
        exact (degreeOf_add_le _ _ _).trans (max_le
          (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).2.2.2.2
          (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).2.2.2.2))))
  · exact Nat.eq_zero_of_le_zero ((degreeOf_sub_le _ _ _).trans (max_le
      (hfree _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).2.1.le
      ((degreeOf_mul_le _ _ _).trans (by
        rw [degreeOf_X]; simp
        exact (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).2.1))))
  · exact Nat.eq_zero_of_le_zero ((degreeOf_sub_le _ _ _).trans (max_le
      (hfree _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).2.2.1.le
      ((degreeOf_mul_le _ _ _).trans (by
        rw [degreeOf_X]; simp
        exact (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).2.2.1))))
  · exact (degreeOf_sub_le _ _ _).trans (max_le
      (by rw [(hfree _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).1]; omega)
      ((degreeOf_mul_le _ _ _).trans (by
        rw [degreeOf_X]; simp
        rw [(hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).1])))
  · exact (degreeOf_sub_le _ _ _).trans (max_le
      (hfree _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).2.2.2.1
      ((degreeOf_mul_le _ _ _).trans (by
        rw [degreeOf_X]; simp
        exact (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).2.2.2.1)))

/-- Helper: if `P : MvPolynomial (Fin 7) K` is affine in `X i` and `X j` (`i ≠ j`) and vanishes
when `X j ↦ C κ * X i + C c` (`κ ≠ 0`), then `P = (X j - C κ * X i - C c) * Q` where
`Q.degreeOf i = 0` and `Q.degreeOf j = 0`. -/
theorem dvd_affine_diff_fin7 {i j : Fin 7} (hij : i ≠ j) {κ c : K} (hκ : κ ≠ 0)
    {P : MvPolynomial (Fin 7) K} (hi : P.degreeOf i ≤ 1) (hj : P.degreeOf j ≤ 1)
    (hvan : aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) j (C κ * X i + C c)) P = 0) :
    ∃ Q : MvPolynomial (Fin 7) K,
      P = (X j - C κ * X i - C c) * Q ∧ Q.degreeOf i = 0 ∧ Q.degreeOf j = 0 := by
  obtain ⟨hdec, hA_dj, hB_dj⟩ := affine_decomp_var j hj
  set A := pderiv j P
  set B := aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) j 0) P
  -- `aeval (update X j (C κ * X i + C c))` fixes `A` and `B` (since both have `degreeOf j = 0`)!
  have hfix : ∀ F : MvPolynomial (Fin 7) K, F.degreeOf j = 0 →
      aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) j (C κ * X i + C c)) F = F := fun F hFj => by
    conv_rhs => rw [← aeval_X_left_apply F]
    exact aeval_eq_of_degreeOf_eq_zero hFj (fun k hk => by simp [update, hk])
  have hB_eq : B = -(C κ * X i + C c) * A := by
    have h := hvan
    rw [hdec, map_add, map_mul, aeval_X, update_self, hfix A hA_dj, hfix B hB_dj] at h
    linear_combination h
  have hP_eq : P = (X j - C κ * X i - C c) * A := by
    rw [hdec, hB_eq]; ring
  -- Now `P.degreeOf i ≤ 1` forces `A.degreeOf i = 0` (since `X j - C κ * X i - C c` has `degreeOf i = 1`)!
  have hA_di : A.degreeOf i = 0 := by
    by_cases hA0 : A = 0
    · rw [hA0, degreeOf_zero]
    · have hfac_ne : (X j - C κ * X i - C c : MvPolynomial (Fin 7) K) ≠ 0 := by
        intro h0
        have := congrArg (fun F : MvPolynomial (Fin 7) K => F.coeff (Finsupp.single j 1)) h0
        change _ = 0 at this
        have hj_coeff : (X j - C κ * X i - C c : MvPolynomial (Fin 7) K).coeff (Finsupp.single j 1) = 1 := by
          simp only [coeff_sub, coeff_X, coeff_C_mul, coeff_C]
          have h1 : Finsupp.single i 1 ≠ Finsupp.single j 1 := fun heq =>
            hij (by have := congrArg (fun f : Fin 7 →₀ ℕ => f i) heq; simp [Finsupp.single_apply, hij] at this)
          have h2 : (0 : Fin 7 →₀ ℕ) ≠ Finsupp.single j 1 := fun heq => by
            have := congrArg (fun f : Fin 7 →₀ ℕ => f j) heq; simp at this
          simp [h1, h2]
        rw [hj_coeff] at this; exact one_ne_zero this
      have hfac_di : (X j - C κ * X i - C c : MvPolynomial (Fin 7) K).degreeOf i = 1 := by
        apply le_antisymm
        · refine (degreeOf_sub_le _ _ _).trans (max_le ((degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)) ?_)
          · rw [degreeOf_X]; split_ifs <;> omega
          · refine (degreeOf_mul_le _ _ _).trans ?_; rw [degreeOf_C, degreeOf_X]; simp
          · rw [degreeOf_C]; omega
        · have hi_coeff : (X j - C κ * X i - C c : MvPolynomial (Fin 7) K).coeff (Finsupp.single i 1) = -κ := by
            simp only [coeff_sub, coeff_X, coeff_C_mul, coeff_C]
            have h1 : Finsupp.single j 1 ≠ Finsupp.single i 1 := fun heq =>
              hij ((by have := congrArg (fun f : Fin 7 →₀ ℕ => f j) heq; simp [Finsupp.single_apply, hij.symm] at this : j = i).symm)
            have h2 : (0 : Fin 7 →₀ ℕ) ≠ Finsupp.single i 1 := fun heq => by
              have := congrArg (fun f : Fin 7 →₀ ℕ => f i) heq; simp at this
            simp [h1, h2]
          have hle := le_degreeOf_of_mem_support i (mem_support_iff.mpr (by rw [hi_coeff]; exact neg_ne_zero.mpr hκ))
          simpa using hle
      have hdeg := degreeOf_mul_eq (n := i) hfac_ne hA0
      rw [← hP_eq, hfac_di] at hdeg; omega
  exact ⟨A, hP_eq, hA_di, hA_dj⟩

/-- **Global contradiction from `W = 0`** (§10.5): if `B + (C κ * X 5 + C c) * A = 0` for a
multiaffine irreducible full-support `R`, then `False`. -/
theorem false_of_middle_W_eq_zero {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (hIrr : Irreducible R) (hvars : R.vars = Finset.univ)
    {κ c : K} (hW0 : const7Free R + (C κ * X 5 + C c) * pivot7Free R = 0) : False := by
  -- `R = (X 7 - C κ * X 5 - C c) * rename Fin.castSucc (pivot7Free R)`!
  have hfac : R = (X 7 - C κ * X 5 - C c) * rename Fin.castSucc (pivot7Free R) := by
    have h1 := eq_X7_mul_pivot7Free_add_const7Free hR
    have h2 := congrArg (rename (Fin.castSucc : Fin 7 → Fin 8)) hW0
    simp only [map_add, map_mul, rename_C, rename_X, map_zero] at h2
    have h5 : (Fin.castSucc (5 : Fin 7) : Fin 8) = 5 := rfl
    rw [h5] at h2
    linear_combination h1 + h2
  rcases hIrr.isUnit_or_isUnit hfac with hu1 | hu2
  · -- `X 7 - C κ * X 5 - C c` cannot be a unit (its `degreeOf 7` is `1`)!
    obtain ⟨v, hv⟩ := hu1.exists_right_inv
    have hv0 : v ≠ 0 := fun h => by rw [h, mul_zero] at hv; exact zero_ne_one hv
    have hd := degreeOf_mul_eq (n := (7 : Fin 8)) hu1.ne_zero hv0
    rw [hv, degreeOf_one] at hd
    have h7 : (X 7 - C κ * X 5 - C c : MvPolynomial (Fin 8) K).coeff (Finsupp.single 7 1) = 1 := by
      simp only [coeff_sub, coeff_X, coeff_C_mul, coeff_C]
      have h1 : Finsupp.single (5 : Fin 8) 1 ≠ Finsupp.single 7 1 := fun heq => by
        have := congrArg (fun f : Fin 8 →₀ ℕ => f 5) heq; simp at this
      have h2 : (0 : Fin 8 →₀ ℕ) ≠ Finsupp.single 7 1 := fun heq => by
        have := congrArg (fun f : Fin 8 →₀ ℕ => f 7) heq; simp at this
      simp [h1, h2]
    have hle := le_degreeOf_of_mem_support (7 : Fin 8) (mem_support_iff.mpr (by rw [h7]; exact one_ne_zero))
    simp at hle; omega
  · -- If `rename Fin.castSucc (pivot7Free R)` is a unit (a nonzero constant), then `R` omits `X 0`, contradicting `R.vars = univ`!
    have h0_deg : (rename Fin.castSucc (pivot7Free R)).degreeOf 0 = 0 := by
      obtain ⟨v, hv⟩ := hu2.exists_right_inv
      have hv0 : v ≠ 0 := fun h => by rw [h, mul_zero] at hv; exact zero_ne_one hv
      have hd := degreeOf_mul_eq (n := (0 : Fin 8)) hu2.ne_zero hv0
      rw [hv, degreeOf_one] at hd; omega
    have hR0 : R.degreeOf 0 = 0 := by
      rw [hfac]
      apply Nat.eq_zero_of_le_zero
      refine (degreeOf_mul_le _ _ _).trans ?_
      rw [h0_deg, add_zero]
      refine (degreeOf_sub_le _ _ _).trans (max_le ((degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)) ?_)
      · rw [degreeOf_X]; simp
      · refine (degreeOf_mul_le _ _ _).trans ?_; rw [degreeOf_C, degreeOf_X]; simp
      · simp [degreeOf_C]
    have h0_mem : (0 : Fin 8) ∈ R.vars := by rw [hvars]; exact Finset.mem_univ 0
    obtain ⟨m, hms, h0m⟩ := (mem_vars_iff_mem_support 0).mp h0_mem
    have := le_trans (le_degreeOf_of_mem_support 0 hms) (le_of_eq hR0)
    have := Finsupp.mem_support_iff.mp h0m; omega

set_option maxHeartbeats 1200000 in
/-- **Theorem 10.1 (global algebraic exclusion of the middle edge, §§10.1–10.5)** after affine
normalization `Y(t) = κ t + c` (`κ ≠ 0`):
given an irreducible full-support multiaffine GA rule `R` with `W = const7Free R + (C κ * X 5 + C c) * pivot7Free R`
satisfying:
1. `W|_{Π₁} = 0` (`X₁ = X₂ = X₃`),
2. `W|_{L₁₂, H₄ = 0} = 0` and `W|_{L₂₃, H₆ = 0} = 0`,
3. `f|_{L₁₂}` blind to `X₆` (`(∂₆ W) A = W (∂₆ A)` on `L₁₂`) and `f|_{L₂₃}` blind to `X₄`
   (`(∂₄ W) A = W (∂₄ A)` on `L₂₃`),
4. `A|_{Π₁} ≠ 0` and `A|_{L₁₂, H₄ = 0} ≠ 0`,
we obtain `False` (both nonzero-pivot §10.3 and vanishing-pivot §10.4 cases proved directly!). -/
theorem false_of_middle_edge_affine [CharZero K]
    {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (hIrr : Irreducible R)
    (hvars : R.vars = Finset.univ) (hGA : GenericAgree (evalP R))
    {κ c : K} (hκ : κ ≠ 0)
    (hW_Pi1 : aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K)
      (const7Free R + (C κ * X 5 + C c) * pivot7Free R) = 0)
    (hW_L12_H4 : aeval (![X 0, X 1, X 1, X 3, C κ * X 1 + C c, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K)
      (const7Free R + (C κ * X 5 + C c) * pivot7Free R) = 0)
    (hW_L23_H6 : aeval (![X 0, X 1, X 2, X 2, X 4, X 5, C κ * X 2 + C c] : Fin 7 → MvPolynomial (Fin 7) K)
      (const7Free R + (C κ * X 5 + C c) * pivot7Free R) = 0)
    (hA_Pi1 : aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K)
      (pivot7Free R) ≠ 0)
    (hA_L12_H4 : aeval (![X 0, X 1, X 1, X 3, C κ * X 1 + C c, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K)
      (pivot7Free R) ≠ 0)
    (hblind_L12 : aeval (![X 0, X 1, X 1, X 3, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K)
      (pderiv 6 (const7Free R + (C κ * X 5 + C c) * pivot7Free R) * pivot7Free R -
        (const7Free R + (C κ * X 5 + C c) * pivot7Free R) * pderiv 6 (pivot7Free R)) = 0)
    (hblind_L23 : aeval (![X 0, X 1, X 2, X 2, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K)
      (pderiv 4 (const7Free R + (C κ * X 5 + C c) * pivot7Free R) * pivot7Free R -
        (const7Free R + (C κ * X 5 + C c) * pivot7Free R) * pderiv 4 (pivot7Free R)) = 0) :
    False := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  set A := pivot7Free R
  set B := const7Free R
  set W := B + (C κ * X 5 + C c) * A
  -- Degree bounds on `A, B, W`
  have hA_ma : ∀ i : Fin 7, A.degreeOf i ≤ 1 := fun i => by
    have h1 : pderiv (7 : Fin 8) R = rename Fin.castSucc A := by
      have h0 := congrArg (pderiv (7 : Fin 8)) (eq_X7_mul_pivot7Free_add_const7Free hR)
      have hpd_ren : ∀ F : MvPolynomial (Fin 7) K, pderiv (7 : Fin 8) (rename Fin.castSucc F) = 0 := fun F =>
        pderiv_eq_zero_of_notMem_vars fun hm => by
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (vars_rename Fin.castSucc F hm)
          exact Fin.castSucc_ne_last j hj
      simpa [A, Derivation.leibniz, smul_eq_mul, pderiv_X, hpd_ren] using h0
    have hd := degreeOf_rename_of_injective (Fin.castSucc_injective 7) (p := A) i
    rw [← h1] at hd
    have hle : (pderiv (7 : Fin 8) R).degreeOf i.castSucc ≤ R.degreeOf i.castSucc := by
      rw [degreeOf_eq_sup]
      refine Finset.sup_le fun m hm => ?_
      have hne : R.coeff (m + Finsupp.single 7 1) ≠ 0 := left_ne_zero_of_mul (by rwa [← coeff_pderiv, ← mem_support_iff])
      have := le_degreeOf_of_mem_support i.castSucc (mem_support_iff.mpr hne)
      simp only [Finsupp.coe_add, Pi.add_apply] at this; omega
    exact hd.symm.trans_le (hle.trans (hR i.castSucc))
  have hB_ma : ∀ i : Fin 7, B.degreeOf i ≤ 1 := fun i => by
    have h1 := eq_X7_mul_pivot7Free_add_const7Free hR
    have hev := congrArg (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0)) h1
    have hB_eq : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0) R = rename Fin.castSucc B := by
      rw [hev, map_add, map_mul, aeval_X, update_self, zero_mul, zero_add, aeval_rename]
      rw [rename_eq_aeval]; congr 2; funext j
      exact update_of_ne (show j.castSucc ≠ (7 : Fin 8) from Fin.castSucc_ne_last j) _ _
    have hd := degreeOf_rename_of_injective (Fin.castSucc_injective 7) (p := B) i
    rw [← hB_eq] at hd
    have hle : (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0) R).degreeOf i.castSucc ≤ R.degreeOf i.castSucc := by
      rw [degreeOf_eq_sup]
      refine Finset.sup_le fun m hm => ?_
      by_contra hlt; push Not at hlt
      apply (mem_support_iff.mp hm)
      rw [R.as_sum, map_sum, coeff_sum]
      refine Finset.sum_eq_zero fun n hn => ?_
      rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      by_cases hn7 : n 7 = 0
      · have hprod : ∏ k : Fin 8, update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0 k ^ n k = monomial n 1 := by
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
  have hW_deg : ∀ i : Fin 7, i ≠ 5 → W.degreeOf i ≤ 1 := fun i hi5 => by
    refine (degreeOf_add_le _ _ _).trans (max_le (hB_ma i) ((degreeOf_mul_le _ _ _).trans ?_))
    have hlin0 : (C κ * X 5 + C c : MvPolynomial (Fin 7) K).degreeOf i = 0 := Nat.eq_zero_of_le_zero <|
      (degreeOf_add_le _ _ _).trans (max_le ((degreeOf_mul_le _ _ _).trans (by rw [degreeOf_C, degreeOf_X]; simp [hi5]))
        (by rw [degreeOf_C]))
    rw [hlin0, zero_add]; exact hA_ma i
  -- Step 1: Global decomposition (10.3) `W = (X 1 - X 2) L₁ + (X 3 - X 2) L₃`
  obtain ⟨L₁, L₃, hW_103, hL1_d1, hL1_d2, hL1_d3, hL1_d6, hL3_d2, hL3_d3, hL3_d1, hL3_d4⟩ :=
    diag_vanish_decomp_fin7 (hW_deg 1 (by decide)) (hW_deg 2 (by decide)) (hW_deg 3 (by decide))
      (hW_deg 4 (by decide)) (hW_deg 6 (by decide)) hW_Pi1
  -- Step 2: Global factorization (10.6) `W = (X 1 - X 2) * (X 6 - C κ * X 3 - C c) * K₁ + (X 3 - X 2) * (X 4 - C κ * X 1 - C c) * K₃`!
  have hL3_van : aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 4 (C κ * X 1 + C c)) L₃ = 0 := by
    have h := hW_L12_H4
    rw [hW_103, map_add, map_mul, map_mul, map_sub, map_sub, aeval_X, aeval_X, aeval_X] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_self, zero_mul, zero_add] at h
    have hX31 : (X 3 - X 1 : MvPolynomial (Fin 7) K) ≠ 0 := by
      intro h0
      have := congrArg (fun P : MvPolynomial (Fin 7) K => P.coeff (Finsupp.single 3 1)) h0
      simp [coeff_X, Finsupp.ext_iff, Fin.forall_fin_succ] at this
    have hL3_eq : aeval (![X 0, X 1, X 1, X 3, C κ * X 1 + C c, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) L₃ =
        aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 4 (C κ * X 1 + C c)) L₃ :=
      aeval_eq_of_degreeOf_eq_zero hL3_d2 (fun j hj => by fin_cases j <;> simp [update] at hj ⊢)
    rw [hL3_eq] at h
    exact (mul_eq_zero.mp h).resolve_left hX31
  obtain ⟨K₃, hL3_fac, hK3_d1, hK3_d4⟩ := dvd_affine_diff_fin7 (i := 1) (j := 4) (by decide) hκ hL3_d1 hL3_d4 hL3_van
  have hL1_van : aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 6 (C κ * X 3 + C c)) L₁ = 0 := by
    -- Swap `X 2` and `X 3` via `hW_L23_H6`: on `X 2 = X 3`, `L₁` has `degreeOf 2 = 0`, so `aeval ![X0, X1, X2, X2, X4, X5, κ X2 + c] L₁ = rename (swap 2 3) (aeval (update X 6 (κ X3 + c)) L₁)`!
    let σ23 : Fin 7 → Fin 7 := ![0, 1, 3, 2, 4, 5, 6]
    have hσ23_inj : Function.Injective σ23 := by decide
    have h := congrArg (rename σ23) hW_L23_H6
    rw [hW_103, map_zero, map_add, map_mul, map_mul, map_sub, map_sub, aeval_X, aeval_X, aeval_X] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_self, zero_mul, add_zero,
      map_mul, map_sub, rename_X] at h
    have hX13 : (X 1 - X 3 : MvPolynomial (Fin 7) K) ≠ 0 := by
      intro h0
      have := congrArg (fun P : MvPolynomial (Fin 7) K => P.coeff (Finsupp.single 1 1)) h0
      simp [coeff_X', Finsupp.ext_iff, Fin.forall_fin_succ] at this
    have hL1_eq : rename σ23 (aeval (![X 0, X 1, X 2, X 2, X 4, X 5, C κ * X 2 + C c] : Fin 7 → MvPolynomial (Fin 7) K) L₁) =
        aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 6 (C κ * X 3 + C c)) L₁ := by
      rw [rename_eq_aeval, aeval_aeval_edge]
      refine aeval_eq_of_degreeOf_eq_zero hL1_d2 fun j hj => ?_
      fin_cases j <;> simp [σ23, update] at hj ⊢
    rw [hL1_eq] at h
    exact (mul_eq_zero.mp h).resolve_left (by simpa [σ23] using hX13)
  obtain ⟨K₁, hL1_fac, hK1_d3, hK1_d6⟩ := dvd_affine_diff_fin7 (i := 3) (j := 6) (by decide) hκ hL1_d3 hL1_d6 hL1_van
  -- Also `K₃` has `degreeOf 2 = degreeOf 3 = 0` and `K₁` has `degreeOf 1 = degreeOf 2 = 0`!
  have hK3_d2 : K₃.degreeOf 2 = 0 := by
    by_cases h0 : K₃ = 0
    · rw [h0, degreeOf_zero]
    · have hfac_ne : (X 4 - C κ * X 1 - C c : MvPolynomial (Fin 7) K) ≠ 0 := by
        intro hz
        have := congrArg (fun P : MvPolynomial (Fin 7) K => P.coeff (Finsupp.single 4 1)) hz
        simp [coeff_X', Finsupp.ext_iff, Fin.forall_fin_succ] at this
      have := degreeOf_mul_eq (n := (2 : Fin 7)) hfac_ne h0
      rw [← hL3_fac, hL3_d2] at this; omega
  have hK3_d3 : K₃.degreeOf 3 = 0 := by
    by_cases h0 : K₃ = 0
    · rw [h0, degreeOf_zero]
    · have hfac_ne : (X 4 - C κ * X 1 - C c : MvPolynomial (Fin 7) K) ≠ 0 := by
        intro hz
        have := congrArg (fun P : MvPolynomial (Fin 7) K => P.coeff (Finsupp.single 4 1)) hz
        simp [coeff_X', Finsupp.ext_iff, Fin.forall_fin_succ] at this
      have := degreeOf_mul_eq (n := (3 : Fin 7)) hfac_ne h0
      rw [← hL3_fac, hL3_d3] at this; omega
  have hK1_d1 : K₁.degreeOf 1 = 0 := by
    by_cases h0 : K₁ = 0
    · rw [h0, degreeOf_zero]
    · have hfac_ne : (X 6 - C κ * X 3 - C c : MvPolynomial (Fin 7) K) ≠ 0 := by
        intro hz
        have := congrArg (fun P : MvPolynomial (Fin 7) K => P.coeff (Finsupp.single 6 1)) hz
        simp [coeff_X', Finsupp.ext_iff, Fin.forall_fin_succ] at this
      have := degreeOf_mul_eq (n := (1 : Fin 7)) hfac_ne h0
      rw [← hL1_fac, hL1_d1] at this; omega
  have hK1_d2 : K₁.degreeOf 2 = 0 := by
    by_cases h0 : K₁ = 0
    · rw [h0, degreeOf_zero]
    · have hfac_ne : (X 6 - C κ * X 3 - C c : MvPolynomial (Fin 7) K) ≠ 0 := by
        intro hz
        have := congrArg (fun P : MvPolynomial (Fin 7) K => P.coeff (Finsupp.single 6 1)) hz
        simp [coeff_X', Finsupp.ext_iff, Fin.forall_fin_succ] at this
      have := degreeOf_mul_eq (n := (2 : Fin 7)) hfac_ne h0
      rw [← hL1_fac, hL1_d2] at this; omega
  -- Global identity (10.6):
  have hW_106 : W = (X 1 - X 2) * (X 6 - C κ * X 3 - C c) * K₁ +
      (X 3 - X 2) * (X 4 - C κ * X 1 - C c) * K₃ := by
    rw [hW_103, hL1_fac, hL3_fac]; ring
  -- Step 3 (§10.2): Restrict `crossPoly_eq_zero_of_genericAgree hR hGA 1 2` to `{x₁ = x₂ = x₃ = x₄ = p}`!
  -- Coordinates in `MvPolynomial (Fin 11) K`: `0 ↦ x, 1..4 ↦ p, 5..10 ↦ (x₁₂, x₁₃, x₁₄, x₂₃, x₂₄, x₃₄)`.
  let spec11 : Fin 11 → MvPolynomial (Fin 8) K :=
    ![X 0, X 1, X 1, X 1, X 1, X 2, X 3, X 4, X 5, X 6, X 7]
  -- On `spec11`, every lower face `ℓ` maps to `Π₁`, so `lowerA` is nonzero and `lowerB = -Y(q_ℓ) * lowerA`!
  have hlow_eq : ∀ ℓ : Fin 4,
      let q_ℓ : MvPolynomial (Fin 8) K := ![X 3, X 4, X 4, X 6] ℓ
      aeval spec11 (lowerA (evalP R) ℓ) ≠ 0 ∧
      aeval spec11 (lowerB (evalP R) ℓ) = -(C κ * q_ℓ + C c) * aeval spec11 (lowerA (evalP R) ℓ) := by
    intro ℓ q_ℓ
    -- `lowerA ℓ = rename (lowerFaceMap ℓ) A` and `lowerB ℓ = rename (lowerFaceMap ℓ) B`!
    rw [O2ResidualWeightedCube.lowerA_eq_rename hR ℓ, O2ResidualWeightedCube.lowerB_eq_rename hR ℓ,
      aeval_rename, aeval_rename]
    -- Each `spec11 ∘ lowerFaceMap ℓ` factors through `![X 0, X 1, X 1, X 1, X 4, X 5, X 6]` via an injective rename!
    let τ_ℓ : Fin 7 → Fin 8 :=
      ![![0, 1, 1, 1, 2, 3, 5],
        ![0, 1, 1, 1, 2, 4, 6],
        ![0, 1, 1, 1, 3, 4, 7],
        ![0, 1, 1, 1, 5, 6, 7]] ℓ
    have hcomp : spec11 ∘ O2ResidualWeightedCube.lowerFaceMap ℓ = fun i => X (τ_ℓ i) := by
      funext i; fin_cases ℓ <;> fin_cases i <;> rfl
    rw [hcomp]
    let emb_ℓ : Fin 7 → Fin 8 :=
      ![![0, 1, 0, 0, 2, 3, 5],
        ![0, 1, 0, 0, 2, 4, 6],
        ![0, 1, 0, 0, 3, 4, 7],
        ![0, 1, 0, 0, 5, 6, 7]] ℓ
    have hfactor : ∀ F : MvPolynomial (Fin 7) K,
        aeval (fun i : Fin 7 => (X (τ_ℓ i) : MvPolynomial (Fin 8) K)) F =
        rename emb_ℓ (aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) F) := by
      intro F
      rw [rename_eq_aeval, aeval_aeval_edge]
      congr 2; funext i; fin_cases ℓ <;> fin_cases i <;> simp [τ_ℓ, emb_ℓ]
    have hW_zero : aeval (fun i : Fin 7 => (X (τ_ℓ i) : MvPolynomial (Fin 8) K)) W = 0 := by
      rw [hfactor W, hW_Pi1, map_zero]
    have hB_rel : aeval (fun i : Fin 7 => (X (τ_ℓ i) : MvPolynomial (Fin 8) K)) B =
        -(C κ * q_ℓ + C c) * aeval (fun i : Fin 7 => (X (τ_ℓ i) : MvPolynomial (Fin 8) K)) A := by
      simp only [W, map_add, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq] at hW_zero
      have hq : (X (τ_ℓ 5) : MvPolynomial (Fin 8) K) = q_ℓ := by fin_cases ℓ <;> rfl
      rw [hq] at hW_zero
      linear_combination hW_zero
    refine ⟨?_, hB_rel⟩
    rw [hfactor A]
    -- `aeval (![X0, X1, X1, X1, X4, X5, X6]) A` has vars in `{0, 1, 4, 5, 6}`, on which `emb_ℓ` is injective!
    intro hz
    let back_ℓ : Fin 8 → MvPolynomial (Fin 7) K :=
      ![![X 0, X 1, X 4, X 5, 0, X 6, 0, 0],
        ![X 0, X 1, X 4, 0, X 5, 0, X 6, 0],
        ![X 0, X 1, 0, X 4, X 5, 0, 0, X 6],
        ![X 0, X 1, 0, 0, 0, X 4, X 5, X 6]] ℓ
    have hback := congrArg (aeval back_ℓ) hz
    rw [map_zero, aeval_rename, aeval_aeval_edge] at hback
    have hback_id : aeval (fun i : Fin 7 => aeval (back_ℓ ∘ emb_ℓ)
          ((![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) i)) A =
        aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) A := by
      congr 2; funext i; fin_cases ℓ <;> fin_cases i <;> simp [back_ℓ, emb_ℓ]
    rw [hback_id] at hback
    exact hA_Pi1 hback
  -- Specialize `crossPoly_eq_zero_of_genericAgree hR hGA 1 2` (`up-2` vs `up-3`) at `spec11`:
  -- Gives `A(up2) * W(up3) = A(up3) * W(up2)` where
  -- `up2 = ![X 1, X 2, X 5, X 6, Y(X 3), Y(X 4), Y(X 6)]` (`∈ H₆`)
  -- `up3 = ![X 1, X 3, X 5, X 7, Y(X 3), Y(X 4), Y(X 6)]` (`∈ H₄`)!
  let up2 : Fin 7 → MvPolynomial (Fin 8) K :=
    ![X 1, X 2, X 5, X 6, C κ * X 3 + C c, C κ * X 4 + C c, C κ * X 6 + C c]
  let up3 : Fin 7 → MvPolynomial (Fin 8) K :=
    ![X 1, X 3, X 5, X 7, C κ * X 3 + C c, C κ * X 4 + C c, C κ * X 6 + C c]
  have hcross_23 : aeval up2 A * aeval up3 W = aeval up3 A * aeval up2 W := by
    have hden_ne : aeval spec11 (O2ResidualWeightedCube.lowDen R) ≠ 0 := by
      simp only [O2ResidualWeightedCube.lowDen, map_mul]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hlow_eq 0).1 (hlow_eq 1).1) (hlow_eq 2).1) (hlow_eq 3).1
    have hlowDen_ne : O2ResidualWeightedCube.lowDen R ≠ 0 := fun hz =>
      hden_ne (by rw [hz, map_zero])
    have hcr := O2ResidualWeightedCube.cross_identity_away_all hR hGA hlowDen_ne 1 2
    -- Lift `aeval spec11` to `Localization.Away (lowDen R) →+* FractionRing (MvPolynomial (Fin 8) K)`!
    let F8 := FractionRing (MvPolynomial (Fin 8) K)
    let emb8 : MvPolynomial (Fin 8) K →+* F8 := algebraMap (MvPolynomial (Fin 8) K) F8
    have hemb8_inj : Function.Injective emb8 := IsFractionRing.injective (MvPolynomial (Fin 8) K) F8
    let evF : MvPolynomial (Fin 11) K →+* F8 := emb8.comp (aeval spec11).toRingHom
    have hunit : IsUnit (evF (O2ResidualWeightedCube.lowDen R)) :=
      isUnit_iff_ne_zero.mpr (fun hz => hden_ne (hemb8_inj (by simpa [evF] using hz)))
    let ψ : Localization.Away (O2ResidualWeightedCube.lowDen R) →+* F8 :=
      IsLocalization.Away.lift (O2ResidualWeightedCube.lowDen R) hunit
    have hψ_alg : ∀ f : MvPolynomial (Fin 11) K,
        ψ (algebraMap _ (Localization.Away (O2ResidualWeightedCube.lowDen R)) f) = evF f :=
      IsLocalization.Away.lift_eq (O2ResidualWeightedCube.lowDen R) hunit
    have hψ_up : ∀ (k : Fin 4) (u : Fin 7 → MvPolynomial (Fin 8) K),
        (∀ i : Fin 7, aeval spec11 (O2ResidualWeightedCube.upNum R k i) =
          u i * aeval spec11 (O2ResidualWeightedCube.lowDen R)) →
        ∀ P : MvPolynomial (Fin 7) K,
          ψ (ratLocMapHom (O2ResidualWeightedCube.upNum R k) (dvd_refl (O2ResidualWeightedCube.lowDen R)) P) = emb8 (aeval u P) := by
      intro k u hu P
      have hhom : ψ.comp (ratLocMapHom (O2ResidualWeightedCube.upNum R k) (dvd_refl (O2ResidualWeightedCube.lowDen R))) =
          emb8.comp (aeval u).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro r
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            ratLocMapHom, ratLocHom_C, hψ_alg, evF, aeval_C, MvPolynomial.algebraMap_eq]
        · intro i
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
          have hmul := congrArg ψ (ratLocHom_X_mul_q (O2ResidualWeightedCube.upNum R k)
            (dvd_refl (O2ResidualWeightedCube.lowDen R))
            (Localization.Away (O2ResidualWeightedCube.lowDen R)) i)
          rw [map_mul, hψ_alg, hψ_alg] at hmul
          apply hunit.mul_right_cancel
          change ψ (ratLocHom (O2ResidualWeightedCube.upNum R k) (dvd_refl (O2ResidualWeightedCube.lowDen R)) _ (X i)) *
              evF (O2ResidualWeightedCube.lowDen R) =
            emb8 (u i) * evF (O2ResidualWeightedCube.lowDen R)
          rw [hmul]
          simpa only [evF, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul] using
            congrArg emb8 (hu i)
      exact RingHom.congr_fun hhom P
    have hup2_eq : ∀ i : Fin 7, aeval spec11 (O2ResidualWeightedCube.upNum R 1 i) =
        up2 i * aeval spec11 (O2ResidualWeightedCube.lowDen R) := by
      intro i
      have h0 : aeval spec11 (lowerB (evalP R) 0) = -(C κ * X 3 + C c) * aeval spec11 (lowerA (evalP R) 0) := (hlow_eq 0).2
      have h1 : aeval spec11 (lowerB (evalP R) 1) = -(C κ * X 4 + C c) * aeval spec11 (lowerA (evalP R) 1) := (hlow_eq 1).2
      have h3 : aeval spec11 (lowerB (evalP R) 3) = -(C κ * X 6 + C c) * aeval spec11 (lowerA (evalP R) 3) := (hlow_eq 3).2
      match i with
      | 0 =>
        change aeval spec11 (O2ResidualWeightedCube.lowDen R * X 2) = X 1 * aeval spec11 (O2ResidualWeightedCube.lowDen R)
        rw [map_mul, aeval_X]; change _ * X 1 = _; ring
      | 1 =>
        change aeval spec11 (O2ResidualWeightedCube.lowDen R * X 5) = X 2 * aeval spec11 (O2ResidualWeightedCube.lowDen R)
        rw [map_mul, aeval_X]; change _ * X 2 = _; ring
      | 2 =>
        change aeval spec11 (O2ResidualWeightedCube.lowDen R * X 8) = X 5 * aeval spec11 (O2ResidualWeightedCube.lowDen R)
        rw [map_mul, aeval_X]; change _ * X 5 = _; ring
      | 3 =>
        change aeval spec11 (O2ResidualWeightedCube.lowDen R * X 9) = X 6 * aeval spec11 (O2ResidualWeightedCube.lowDen R)
        rw [map_mul, aeval_X]; change _ * X 6 = _; ring
      | 4 =>
        change aeval spec11 (-lowerB (evalP R) 0 * (lowerA (evalP R) 1 * lowerA (evalP R) 2 * lowerA (evalP R) 3)) =
          (C κ * X 3 + C c) * aeval spec11 (O2ResidualWeightedCube.lowDen R)
        simp only [O2ResidualWeightedCube.lowDen, map_mul, map_neg, h0]; ring
      | 5 =>
        change aeval spec11 (-lowerB (evalP R) 1 * (lowerA (evalP R) 0 * lowerA (evalP R) 2 * lowerA (evalP R) 3)) =
          (C κ * X 4 + C c) * aeval spec11 (O2ResidualWeightedCube.lowDen R)
        simp only [O2ResidualWeightedCube.lowDen, map_mul, map_neg, h1]; ring
      | 6 =>
        change aeval spec11 (-lowerB (evalP R) 3 * (lowerA (evalP R) 0 * lowerA (evalP R) 1 * lowerA (evalP R) 2)) =
          (C κ * X 6 + C c) * aeval spec11 (O2ResidualWeightedCube.lowDen R)
        simp only [O2ResidualWeightedCube.lowDen, map_mul, map_neg, h3]; ring
    have hup3_eq : ∀ i : Fin 7, aeval spec11 (O2ResidualWeightedCube.upNum R 2 i) =
        up3 i * aeval spec11 (O2ResidualWeightedCube.lowDen R) := by
      intro i
      have h0 : aeval spec11 (lowerB (evalP R) 0) = -(C κ * X 3 + C c) * aeval spec11 (lowerA (evalP R) 0) := (hlow_eq 0).2
      have h2 : aeval spec11 (lowerB (evalP R) 2) = -(C κ * X 4 + C c) * aeval spec11 (lowerA (evalP R) 2) := (hlow_eq 2).2
      have h3 : aeval spec11 (lowerB (evalP R) 3) = -(C κ * X 6 + C c) * aeval spec11 (lowerA (evalP R) 3) := (hlow_eq 3).2
      match i with
      | 0 =>
        change aeval spec11 (O2ResidualWeightedCube.lowDen R * X 3) = X 1 * aeval spec11 (O2ResidualWeightedCube.lowDen R)
        rw [map_mul, aeval_X]; change _ * X 1 = _; ring
      | 1 =>
        change aeval spec11 (O2ResidualWeightedCube.lowDen R * X 6) = X 3 * aeval spec11 (O2ResidualWeightedCube.lowDen R)
        rw [map_mul, aeval_X]; change _ * X 3 = _; ring
      | 2 =>
        change aeval spec11 (O2ResidualWeightedCube.lowDen R * X 8) = X 5 * aeval spec11 (O2ResidualWeightedCube.lowDen R)
        rw [map_mul, aeval_X]; change _ * X 5 = _; ring
      | 3 =>
        change aeval spec11 (O2ResidualWeightedCube.lowDen R * X 10) = X 7 * aeval spec11 (O2ResidualWeightedCube.lowDen R)
        rw [map_mul, aeval_X]; change _ * X 7 = _; ring
      | 4 =>
        change aeval spec11 (-lowerB (evalP R) 0 * (lowerA (evalP R) 1 * lowerA (evalP R) 2 * lowerA (evalP R) 3)) =
          (C κ * X 3 + C c) * aeval spec11 (O2ResidualWeightedCube.lowDen R)
        simp only [O2ResidualWeightedCube.lowDen, map_mul, map_neg, h0]; ring
      | 5 =>
        change aeval spec11 (-lowerB (evalP R) 2 * (lowerA (evalP R) 0 * lowerA (evalP R) 1 * lowerA (evalP R) 3)) =
          (C κ * X 4 + C c) * aeval spec11 (O2ResidualWeightedCube.lowDen R)
        simp only [O2ResidualWeightedCube.lowDen, map_mul, map_neg, h2]; ring
      | 6 =>
        change aeval spec11 (-lowerB (evalP R) 3 * (lowerA (evalP R) 0 * lowerA (evalP R) 1 * lowerA (evalP R) 2)) =
          (C κ * X 6 + C c) * aeval spec11 (O2ResidualWeightedCube.lowDen R)
        simp only [O2ResidualWeightedCube.lowDen, map_mul, map_neg, h3]; ring
    have hAB := congrArg ψ hcr
    rw [map_mul, map_mul, hψ_up 1 up2 hup2_eq, hψ_up 1 up2 hup2_eq,
        hψ_up 2 up3 hup3_eq, hψ_up 2 up3 hup3_eq, ← map_mul, ← map_mul] at hAB
    have hAB' : aeval up2 A * aeval up3 B = aeval up3 A * aeval up2 B := hemb8_inj hAB
    simp only [W, map_add, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq, up2, up3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination hAB'
  -- Notice `A|_{H₆} ≠ 0` follows immediately from `hA_L12_H4`? Wait: `hA_L12_H4` gives `A|_{H₄} ≠ 0`!
  -- Because `L₁₂ ∩ {H₄ = 0} ⊂ {H₄ = 0}`!
  have hA_H4 : aeval up3 A ≠ 0 := by
    intro hz
    -- Specialize `up3` at `X 2 ↦ X 0, X 1 ↦ X 0, X 3 ↦ X 1, X 5 ↦ X 1, X 7 ↦ X 3, X 4 ↦ (X 5 - c)/κ, X 6 ↦ (X 6 - c)/κ`!
    let σ4 : Fin 8 → MvPolynomial (Fin 7) K :=
      ![0, X 0, 0, X 1, C κ⁻¹ * (X 5 - C c), X 1, C κ⁻¹ * (X 6 - C c), X 3]
    have h1 := congrArg (aeval σ4) hz
    rw [map_zero, aeval_aeval_edge] at h1
    have hκi : (C κ * C κ⁻¹ : MvPolynomial (Fin 7) K) = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hκ, map_one]
    have hvec : (fun i : Fin 7 => aeval σ4 (up3 i)) =
        ![X 0, X 1, X 1, X 3, C κ * X 1 + C c, X 5, X 6] := by
      funext i; fin_cases i
      · simp [up3, σ4]
      · simp [up3, σ4]
      · simp [up3, σ4]
      · simp [up3, σ4]
      · simp [up3, σ4]
      · change aeval σ4 (C κ * X 4 + C c) = X 5
        simp only [map_add, map_mul, aeval_C, aeval_X, σ4, MvPolynomial.algebraMap_eq,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination (X 5 - C c) * hκi
      · change aeval σ4 (C κ * X 6 + C c) = X 6
        simp only [map_add, map_mul, aeval_C, aeval_X, σ4, MvPolynomial.algebraMap_eq,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination (X 6 - C c) * hκi
    rw [hvec] at h1
    exact hA_L12_H4 h1
  -- Also `A(up2) ≠ 0`! (If `A(up2) = 0`, then `hcross_23` gives `A(up3) * W(up2) = 0`, so `W(up2) = 0`,
  -- hence `B(up2) = 0`, so `H₆ ∣ A` and `H₆ ∣ B`, hence `H₆ ∣ R`, contradicting `Irreducible R ∧ R.vars = univ`!)
  have hA_H6 : aeval up2 A ≠ 0 := by
    intro hA2_0
    rw [hA2_0, zero_mul] at hcross_23
    have hW2_0 : aeval up2 W = 0 := (mul_eq_zero.mp hcross_23.symm).resolve_left hA_H4
    -- Pull `up2` back via the section `σ6 : Fin 8 → MvPolynomial (Fin 7) K` onto `H₆ = {X 6 = C κ * X 3 + C c}`!
    let σ6 : Fin 8 → MvPolynomial (Fin 7) K :=
      ![0, X 0, X 1, C κ⁻¹ * (X 4 - C c), C κ⁻¹ * (X 5 - C c), X 2, X 3, 0]
    have hκi : (C κ * C κ⁻¹ : MvPolynomial (Fin 7) K) = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hκ, map_one]
    have hvec6 : (fun i : Fin 7 => aeval σ6 (up2 i)) =
        update (X : Fin 7 → MvPolynomial (Fin 7) K) 6 (C κ * X 3 + C c) := by
      funext i; fin_cases i
      · simp [up2, σ6, update]
      · simp [up2, σ6, update]
      · simp [up2, σ6, update]
      · simp [up2, σ6, update]
      · change aeval σ6 (C κ * X 3 + C c) = X 4
        simp only [map_add, map_mul, aeval_C, aeval_X, σ6, MvPolynomial.algebraMap_eq,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination (X 4 - C c) * hκi
      · change aeval σ6 (C κ * X 4 + C c) = X 5
        simp only [map_add, map_mul, aeval_C, aeval_X, σ6, MvPolynomial.algebraMap_eq,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination (X 5 - C c) * hκi
      · simp [up2, σ6, update]
    have hA_H6_0 : aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 6 (C κ * X 3 + C c)) A = 0 := by
      have := congrArg (aeval σ6) hA2_0; rwa [map_zero, aeval_aeval_edge, hvec6] at this
    have hW_H6_0 : aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 6 (C κ * X 3 + C c)) W = 0 := by
      have := congrArg (aeval σ6) hW2_0; rwa [map_zero, aeval_aeval_edge, hvec6] at this
    have hB_H6_0 : aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 6 (C κ * X 3 + C c)) B = 0 := by
      simp only [W, map_add, map_mul, hA_H6_0, mul_zero, add_zero] at hW_H6_0; exact hW_H6_0
    obtain ⟨qA, hqA, _, _⟩ := dvd_affine_diff_fin7 (i := 3) (j := 6) (by decide) hκ (hA_ma 3) (hA_ma 6) hA_H6_0
    obtain ⟨qB, hqB, _, _⟩ := dvd_affine_diff_fin7 (i := 3) (j := 6) (by decide) hκ (hB_ma 3) (hB_ma 6) hB_H6_0
    -- Thus `(X 6 - C κ * X 3 - C c) ∣ R`, contradicting `Irreducible R ∧ R.vars = univ`!
    have hR_fac : R = (X 6 - C κ * X 3 - C c) *
        (X 7 * rename Fin.castSucc qA + rename Fin.castSucc qB) := by
      have h1 : R = X 7 * rename Fin.castSucc A + rename Fin.castSucc B :=
        eq_X7_mul_pivot7Free_add_const7Free hR
      rw [hqA, hqB, map_mul, map_mul] at h1
      simp only [map_sub, map_mul, rename_X, rename_C] at h1
      have h3 : (Fin.castSucc (3 : Fin 7) : Fin 8) = 3 := rfl
      have h6 : (Fin.castSucc (6 : Fin 7) : Fin 8) = 6 := rfl
      rw [h3, h6] at h1; linear_combination h1
    rcases hIrr.isUnit_or_isUnit hR_fac with hu1 | hu2
    · obtain ⟨v, hv⟩ := hu1.exists_right_inv
      have hv0 : v ≠ 0 := fun h => by rw [h, mul_zero] at hv; exact zero_ne_one hv
      have hd := degreeOf_mul_eq (n := (6 : Fin 8)) hu1.ne_zero hv0
      rw [hv, degreeOf_one] at hd
      have h6c : (X 6 - C κ * X 3 - C c : MvPolynomial (Fin 8) K).coeff (Finsupp.single 6 1) = 1 := by
        simp [coeff_X, Finsupp.ext_iff, Fin.forall_fin_succ]
      have hle := le_degreeOf_of_mem_support (6 : Fin 8) (mem_support_iff.mpr (by rw [h6c]; exact one_ne_zero))
      simp at hle; omega
    · have h0_deg : (X 7 * rename Fin.castSucc qA + rename Fin.castSucc qB).degreeOf 0 = 0 := by
        obtain ⟨v, hv⟩ := hu2.exists_right_inv
        have hv0 : v ≠ 0 := fun h => by rw [h, mul_zero] at hv; exact zero_ne_one hv
        have hd := degreeOf_mul_eq (n := (0 : Fin 8)) hu2.ne_zero hv0
        rw [hv, degreeOf_one] at hd; omega
      have hR0 : R.degreeOf 0 = 0 := by
        rw [hR_fac]; apply Nat.eq_zero_of_le_zero
        refine (degreeOf_mul_le _ _ _).trans ?_; rw [h0_deg, add_zero]
        refine (degreeOf_sub_le _ _ _).trans (max_le ((degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)) ?_)
        · rw [degreeOf_X]; simp
        · refine (degreeOf_mul_le _ _ _).trans ?_; rw [degreeOf_C, degreeOf_X]; simp
        · simp [degreeOf_C]
      have h0_mem : (0 : Fin 8) ∈ R.vars := by rw [hvars]; exact Finset.mem_univ 0
      obtain ⟨m, hms, h0m⟩ := (mem_vars_iff_mem_support 0).mp h0_mem
      have := le_trans (le_degreeOf_of_mem_support 0 hms) (le_of_eq hR0)
      have := Finsupp.mem_support_iff.mp h0m; omega
  -- Step 4 (§10.3): Deduce `K₃ = 0`, then `K₁ = 0`, hence `W = 0`!
  -- First show `K₃ = 0`:
  have hK3_zero : K₃ = 0 := by
    by_contra hK3_ne
    -- Differentiate `hcross_23` w.r.t. `X 2` (private to `up2 1`):
    -- `pderiv 2 (aeval up2 F) = aeval up2 (pderiv 1 F)`, `pderiv 2 (aeval up3 F) = 0`!
    have hpd2_up3 : ∀ F : MvPolynomial (Fin 7) K, pderiv (2 : Fin 8) (aeval up3 F) = 0 := fun F => by
      induction F using MvPolynomial.induction_on with
      | C r => simp
      | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
      | mul_X f i hf =>
        simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hf, mul_zero, add_zero]
        fin_cases i <;> simp [up3, pderiv_X]
    have hpd2_up2 : ∀ F : MvPolynomial (Fin 7) K,
        pderiv (2 : Fin 8) (aeval up2 F) = aeval up2 (pderiv 1 F) := fun F => by
      induction F using MvPolynomial.induction_on with
      | C r => simp
      | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
      | mul_X f i hf =>
        simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hf, pderiv_X, map_add]
        fin_cases i <;> simp [up2, pderiv_X] <;> ring
    have hd := congrArg (pderiv (2 : Fin 8)) hcross_23
    simp only [Derivation.leibniz, smul_eq_mul, hpd2_up3, hpd2_up2, mul_zero, add_zero, zero_add] at hd
    have hmul : aeval up3 A * (aeval up2 (pderiv 1 W) * aeval up2 A - aeval up2 W * aeval up2 (pderiv 1 A)) = 0 := by
      linear_combination -(aeval up2 A) * hd + aeval up2 (pderiv 1 A) * hcross_23
    have hW1A : aeval up2 (pderiv 1 W * A - W * pderiv 1 A) = 0 := by
      simp only [map_sub, map_mul]; exact (mul_eq_zero.mp hmul).resolve_left hA_H4
    -- Pull `hW1A` back onto `H₆ = {X 6 = C κ * X 3 + C c}` via `σ6`:
    let σ6 : Fin 8 → MvPolynomial (Fin 7) K :=
      ![0, X 0, X 1, C κ⁻¹ * (X 4 - C c), C κ⁻¹ * (X 5 - C c), X 2, X 3, 0]
    let H6map : Fin 7 → MvPolynomial (Fin 7) K := update X 6 (C κ * X 3 + C c)
    have hκi : (C κ * C κ⁻¹ : MvPolynomial (Fin 7) K) = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hκ, map_one]
    have hvec6 : (fun i : Fin 7 => aeval σ6 (up2 i)) = H6map := by
      funext i; fin_cases i
      · simp [up2, σ6, H6map, update]
      · simp [up2, σ6, H6map, update]
      · simp [up2, σ6, H6map, update]
      · simp [up2, σ6, H6map, update]
      · change aeval σ6 (C κ * X 3 + C c) = X 4
        simp only [map_add, map_mul, aeval_C, aeval_X, σ6, MvPolynomial.algebraMap_eq,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination (X 4 - C c) * hκi
      · change aeval σ6 (C κ * X 4 + C c) = X 5
        simp only [map_add, map_mul, aeval_C, aeval_X, σ6, MvPolynomial.algebraMap_eq,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination (X 5 - C c) * hκi
      · simp [up2, σ6, H6map, update]
    have hH6_ind1 : aeval H6map (pderiv 1 W) * aeval H6map A = aeval H6map W * aeval H6map (pderiv 1 A) := by
      have h := congrArg (aeval σ6) hW1A
      rw [map_zero, aeval_aeval_edge, hvec6, map_sub, map_mul, map_mul] at h
      exact sub_eq_zero.mp h
    -- On `H₆`, `W|_{H₆} = (X 3 - X 2) * (X 4 - C κ * X 1 - C c) * aeval H6map K₃` and
    -- `(pderiv 1 W)|_{H₆} = (X 3 - X 2) * (-C κ) * aeval H6map K₃`!
    have hK3_H6_ne : aeval H6map K₃ ≠ 0 := by
      intro hz
      -- `K₃` has `degreeOf 3 = 0`, so `aeval H6map` substitutes `X 6 ↦ C κ * X 3 + C c` which is injective on `K₃`!
      let back6 : Fin 7 → MvPolynomial (Fin 7) K := update X 3 (C κ⁻¹ * (X 6 - C c))
      have h1 := congrArg (aeval back6) hz
      rw [map_zero, aeval_aeval_edge] at h1
      have hfixK3 : aeval (fun i : Fin 7 => aeval back6 (H6map i)) K₃ = K₃ := by
        conv_rhs => rw [← aeval_X_left_apply K₃]
        refine aeval_eq_of_degreeOf_eq_zero hK3_d3 (fun j hj => ?_)
        fin_cases j <;> simp [back6, H6map, update] at hj ⊢
        linear_combination (X 6 - C c) * hκi
      rw [hfixK3] at h1; exact hK3_ne h1
    have hWH6_eq : aeval H6map W = (X 3 - X 2) * (X 4 - C κ * X 1 - C c) * aeval H6map K₃ := by
      rw [hW_106]
      simp only [map_add, map_mul, map_sub, aeval_X, aeval_C, H6map, MvPolynomial.algebraMap_eq,
        update_self, update_of_ne (show (1 : Fin 7) ≠ 6 by decide),
        update_of_ne (show (2 : Fin 7) ≠ 6 by decide),
        update_of_ne (show (3 : Fin 7) ≠ 6 by decide),
        update_of_ne (show (4 : Fin 7) ≠ 6 by decide)]
      ring
    have hp1WH6_eq : aeval H6map (pderiv 1 W) = (X 3 - X 2) * (-C κ) * aeval H6map K₃ := by
      have hp1K1 : pderiv (1 : Fin 7) K₁ = 0 := pderiv_eq_zero_of_notMem_vars fun hm => by
        obtain ⟨m, hms, h1m⟩ := (mem_vars_iff_mem_support 1).mp hm
        have := le_trans (le_degreeOf_of_mem_support 1 hms) (le_of_eq hK1_d1)
        have := Finsupp.mem_support_iff.mp h1m; omega
      have hp1K3 : pderiv (1 : Fin 7) K₃ = 0 := pderiv_eq_zero_of_notMem_vars fun hm => by
        obtain ⟨m, hms, h1m⟩ := (mem_vars_iff_mem_support 1).mp hm
        have := le_trans (le_degreeOf_of_mem_support 1 hms) (le_of_eq hK3_d1)
        have := Finsupp.mem_support_iff.mp h1m; omega
      rw [hW_106]
      simp only [map_add, Derivation.leibniz, smul_eq_mul, map_sub, pderiv_X, pderiv_C,
        hp1K1, hp1K3, mul_zero, add_zero, zero_add, sub_zero, zero_sub]
      simp only [map_add, map_mul, map_sub, map_neg, aeval_X, aeval_C, H6map,
        MvPolynomial.algebraMap_eq, Pi.single_apply,
        update_self, update_of_ne (show (1 : Fin 7) ≠ 6 by decide),
        update_of_ne (show (2 : Fin 7) ≠ 6 by decide),
        update_of_ne (show (3 : Fin 7) ≠ 6 by decide),
        update_of_ne (show (4 : Fin 7) ≠ 6 by decide)]
      simp only [show (2 : Fin 7) ≠ 1 by decide, show (3 : Fin 7) ≠ 1 by decide,
        show (4 : Fin 7) ≠ 1 by decide, show (6 : Fin 7) ≠ 1 by decide, ↓reduceIte,
        map_one, map_zero]
      ring
    -- Plug `hWH6_eq` and `hp1WH6_eq` into `hH6_ind1` and cancel `(X 3 - X 2) * aeval H6map K₃ ≠ 0`!
    rw [hWH6_eq, hp1WH6_eq] at hH6_ind1
    have hX32 : (X 3 - X 2 : MvPolynomial (Fin 7) K) ≠ 0 := by
      intro h0
      have := congrArg (fun P : MvPolynomial (Fin 7) K => P.coeff (Finsupp.single 3 1)) h0
      simp [coeff_X, Finsupp.ext_iff, Fin.forall_fin_succ] at this
    have hAH6_eq : -C κ * aeval H6map A = (X 4 - C κ * X 1 - C c) * aeval H6map (pderiv 1 A) := by
      have hmul : ((X 3 - X 2) * aeval H6map K₃) *
          (-C κ * aeval H6map A - (X 4 - C κ * X 1 - C c) * aeval H6map (pderiv 1 A)) = 0 := by
        linear_combination hH6_ind1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hX32 hK3_H6_ne))
    let L12map : Fin 7 → MvPolynomial (Fin 7) K := ![X 0, X 1, X 1, X 3, X 4, X 5, X 6]
    have hWL12 : aeval L12map W = (X 3 - X 1) * (X 4 - C κ * X 1 - C c) * K₃ := by
      have hfixK3 : aeval L12map K₃ = K₃ := by
        conv_rhs => rw [← aeval_X_left_apply K₃]
        exact aeval_eq_of_degreeOf_eq_zero hK3_d2 (fun j hj => by fin_cases j <;> simp [L12map] at hj ⊢)
      rw [hW_106]
      simp only [map_add, map_mul, map_sub, aeval_X, aeval_C, MvPolynomial.algebraMap_eq, L12map, hfixK3,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_self, zero_mul, zero_add]
    set C3 : MvPolynomial (Fin 7) K := -C κ⁻¹ * aeval H6map (pderiv 1 A)
    have hAH6_C3 : aeval H6map A = (X 4 - C κ * X 1 - C c) * C3 := by
      dsimp only [C3]
      linear_combination -C κ⁻¹ * hAH6_eq - aeval H6map A * hκi
    have hpd6_L12 : ∀ F : MvPolynomial (Fin 7) K,
        pderiv (6 : Fin 7) (aeval L12map F) = aeval L12map (pderiv 6 F) := fun F => by
      induction F using MvPolynomial.induction_on with
      | C r => simp
      | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
      | mul_X f i hf =>
        simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hf, pderiv_X, map_add]
        fin_cases i <;> simp [L12map, pderiv_X] <;> ring
    have hblind6 : pderiv (6 : Fin 7) (aeval L12map W) * aeval L12map A =
        aeval L12map W * pderiv (6 : Fin 7) (aeval L12map A) := by
      have h : aeval L12map (pderiv 6 W * A - W * pderiv 6 A) = 0 := hblind_L12
      simp only [map_sub, map_mul, ← hpd6_L12] at h
      exact sub_eq_zero.mp h
    have hAL12_ne : aeval L12map A ≠ 0 := by
      intro hz
      have h := congrArg (aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 4 (C κ * X 1 + C c))) hz
      rw [map_zero, aeval_aeval_edge] at h
      have hfun : (fun i : Fin 7 => aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 4 (C κ * X 1 + C c)) (L12map i)) =
          ![X 0, X 1, X 1, X 3, C κ * X 1 + C c, X 5, X 6] := by
        funext i; fin_cases i <;> simp [L12map, update]
      rw [hfun] at h; exact hA_L12_H4 h
    -- By `mv_prop_of_pderiv_cross_eq` at `i = 6`, `∃ a b, b ≠ 0 ∧ a.degreeOf 6 = 0 ∧ b.degreeOf 6 = 0 ∧ b * W|_{L₁₂} = a * A|_{L₁₂}`!
    obtain ⟨a6, b6, hb6_ne, ha6_d6, hb6_d6, hab6⟩ :=
      mv_prop_of_pderiv_cross_eq (6 : Fin 7) hAL12_ne hblind6
    -- Evaluate `hab6` at `H6map = update X 6 (C κ * X 3 + C c)` (which fixes `a6, b6` since they have `degreeOf 6 = 0`!):
    have hfix6 : ∀ F : MvPolynomial (Fin 7) K, F.degreeOf 6 = 0 → aeval H6map F = F := fun F hF6 => by
      conv_rhs => rw [← aeval_X_left_apply F]
      exact aeval_eq_of_degreeOf_eq_zero hF6 (fun j hj => by simp [H6map, hj])
    have hab6_H6 := congrArg (aeval H6map) hab6
    simp only [map_mul, hfix6 a6 ha6_d6, hfix6 b6 hb6_d6] at hab6_H6
    -- Eliminate `a6, b6`: `b6 * (W|_{L₁₂} * A|_{L₁₂, H₆} - W|_{L₁₂, H₆} * A|_{L₁₂}) = 0`!
    have hcross_L12 : aeval L12map W * aeval H6map (aeval L12map A) =
        aeval H6map (aeval L12map W) * aeval L12map A := by
      have hmul : b6 * (aeval L12map W * aeval H6map (aeval L12map A) -
          aeval H6map (aeval L12map W) * aeval L12map A) = 0 := by
        linear_combination aeval H6map (aeval L12map A) * hab6 - aeval L12map A * hab6_H6
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hb6_ne)
    -- Rewrite `aeval H6map (aeval L12map A) = (X 4 - C κ * X 1 - C c) * aeval L12map C3` and
    -- `aeval H6map (aeval L12map W) = (X 3 - X 1) * (X 4 - C κ * X 1 - C c) * aeval H6map K₃`!
    have hcomm_L12_H6 : ∀ F : MvPolynomial (Fin 7) K,
        aeval H6map (aeval L12map F) = aeval L12map (aeval H6map F) := fun F => by
      rw [aeval_aeval_edge, aeval_aeval_edge]
      congr 2; funext i; fin_cases i <;> simp [H6map, L12map, update]
    have hA_term : aeval H6map (aeval L12map A) = (X 4 - C κ * X 1 - C c) * aeval L12map C3 := by
      rw [hcomm_L12_H6 A, hAH6_C3, map_mul, map_sub, map_sub, map_mul, aeval_X, aeval_X, aeval_C,
        aeval_C, MvPolynomial.algebraMap_eq]
      rfl
    have hW_term : aeval H6map (aeval L12map W) =
        (X 3 - X 1) * (X 4 - C κ * X 1 - C c) * aeval H6map K₃ := by
      rw [hWL12, map_mul, map_mul, map_sub, map_sub, map_sub, map_mul, aeval_X, aeval_X, aeval_X,
        aeval_C, aeval_C, MvPolynomial.algebraMap_eq]
      simp only [H6map, update_of_ne (show (1 : Fin 7) ≠ 6 by decide),
        update_of_ne (show (3 : Fin 7) ≠ 6 by decide),
        update_of_ne (show (4 : Fin 7) ≠ 6 by decide)]
    rw [hA_term, hW_term, hWL12] at hcross_L12
    -- Cancel one factor `(X 4 - C κ * X 1 - C c) ≠ 0` from `hcross_L12`:
    have hH4_ne : (X 4 - C κ * X 1 - C c : MvPolynomial (Fin 7) K) ≠ 0 := by
      intro hz
      have := congrArg (fun P : MvPolynomial (Fin 7) K => P.coeff (Finsupp.single 4 1)) hz
      simp [coeff_X, Finsupp.ext_iff, Fin.forall_fin_succ] at this
    have hcancelled2 : (X 3 - X 1) * (X 4 - C κ * X 1 - C c) * K₃ * aeval L12map C3 =
        (X 3 - X 1) * aeval H6map K₃ * aeval L12map A := by
      have hmul : (X 4 - C κ * X 1 - C c) *
          ((X 3 - X 1) * (X 4 - C κ * X 1 - C c) * K₃ * aeval L12map C3 -
            (X 3 - X 1) * aeval H6map K₃ * aeval L12map A) = 0 := by
        linear_combination hcross_L12
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hH4_ne)
    have hev4 := congrArg (aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 4 (C κ * X 1 + C c))) hcancelled2
    have hLHS0 : aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 4 (C κ * X 1 + C c))
        ((X 3 - X 1) * (X 4 - C κ * X 1 - C c) * K₃ * aeval L12map C3) = 0 := by
      simp only [map_mul, map_sub, aeval_X, aeval_C, MvPolynomial.algebraMap_eq,
        update_self, update_of_ne (show (1 : Fin 7) ≠ 4 by decide),
        update_of_ne (show (3 : Fin 7) ≠ 4 by decide)]
      ring
    rw [hLHS0] at hev4
    have hX31 : aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 4 (C κ * X 1 + C c)) (X 3 - X 1 : MvPolynomial (Fin 7) K) = X 3 - X 1 := by
      simp [update]
    have hK3_fix4 : aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 4 (C κ * X 1 + C c)) (aeval H6map K₃) =
        aeval H6map K₃ := by
      have hK3H6_d4 : (aeval H6map K₃).degreeOf 4 = 0 := by
        have h1 : aeval H6map K₃ = aeval (update H6map 4 0) K₃ :=
          aeval_eq_of_degreeOf_eq_zero hK3_d4 (fun j hj => by simp [update, hj])
        rw [h1]
        have hdeg0 : ∀ (F : MvPolynomial (Fin 7) K), (aeval (update H6map 4 0) F).degreeOf 4 = 0 := fun F => by
          induction F using MvPolynomial.induction_on with
          | C r => rw [aeval_C, MvPolynomial.algebraMap_eq, degreeOf_C]
          | add a b ha hb => rw [map_add]; exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le ha.le hb.le))
          | mul_X a j ha =>
            rw [map_mul, aeval_X]
            refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans ?_)
            rw [ha, zero_add]
            fin_cases j
            · simp [H6map, degreeOf_X]
            · simp [H6map, degreeOf_X]
            · simp [H6map, degreeOf_X]
            · simp [H6map, degreeOf_X]
            · simp [H6map]
            · simp [H6map, degreeOf_X]
            · simp only [H6map, update_of_ne (show (6 : Fin 7) ≠ 4 by decide), update_self]
              exact (degreeOf_add_le _ _ _).trans (max_le
                ((degreeOf_mul_le _ _ _).trans (by rw [degreeOf_C, degreeOf_X]; simp)) (by rw [degreeOf_C]))
        exact hdeg0 K₃
      conv_rhs => rw [← aeval_X_left_apply (aeval H6map K₃)]
      exact aeval_eq_of_degreeOf_eq_zero hK3H6_d4 (fun j hj => by simp [update, hj])
    have hA_fix4 : aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 4 (C κ * X 1 + C c)) (aeval L12map A) =
        aeval (![X 0, X 1, X 1, X 3, C κ * X 1 + C c, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) A := by
      rw [aeval_aeval_edge]
      congr 2; funext i; fin_cases i <;> simp [L12map, update]
    rw [map_mul, map_mul, hX31, hK3_fix4, hA_fix4] at hev4
    have hX31_ne : (X 3 - X 1 : MvPolynomial (Fin 7) K) ≠ 0 := by
      intro h0
      have := congrArg (fun P : MvPolynomial (Fin 7) K => P.coeff (Finsupp.single 3 1)) h0
      simp [coeff_X, Finsupp.ext_iff, Fin.forall_fin_succ] at this
    exact mul_ne_zero (mul_ne_zero hX31_ne hK3_H6_ne) hA_L12_H4 hev4.symm
  -- Now `K₃ = 0`! Hence `W|_{H₆} = 0`, so `aeval up2 W = 0`, so `hcross_23` gives `aeval up3 W = 0`, hence `K₁ = 0`!
  have hK1_zero : K₁ = 0 := by
    by_contra hK1_ne
    have hW_up2 : aeval up2 W = 0 := by
      rw [hW_106, hK3_zero, mul_zero, add_zero]
      simp only [map_mul, map_sub, aeval_X, aeval_C, up2, MvPolynomial.algebraMap_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hW_up2, mul_zero] at hcross_23
    have hW_up3 : aeval up3 W = 0 := (mul_eq_zero.mp hcross_23).resolve_left hA_H6
    -- Pull `hW_up3` back onto `H₄ = {X 4 = C κ * X 1 + C c}`!
    let σ4 : Fin 8 → MvPolynomial (Fin 7) K :=
      ![0, X 0, 0, X 1, C κ⁻¹ * (X 5 - C c), X 2, C κ⁻¹ * (X 6 - C c), X 3]
    let H4map : Fin 7 → MvPolynomial (Fin 7) K := update X 4 (C κ * X 1 + C c)
    have hκi : (C κ * C κ⁻¹ : MvPolynomial (Fin 7) K) = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hκ, map_one]
    have hvec4 : (fun i : Fin 7 => aeval σ4 (up3 i)) = H4map := by
      funext i; fin_cases i
      · simp [up3, σ4, H4map, update]
      · simp [up3, σ4, H4map, update]
      · simp [up3, σ4, H4map, update]
      · simp [up3, σ4, H4map, update]
      · simp [up3, σ4, H4map, update]
      · change aeval σ4 (C κ * X 4 + C c) = X 5
        simp only [map_add, map_mul, aeval_C, aeval_X, σ4, MvPolynomial.algebraMap_eq,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination (X 5 - C c) * hκi
      · change aeval σ4 (C κ * X 6 + C c) = X 6
        simp only [map_add, map_mul, aeval_C, aeval_X, σ4, MvPolynomial.algebraMap_eq,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination (X 6 - C c) * hκi
    have hWH4 : aeval H4map W = 0 := by
      have := congrArg (aeval σ4) hW_up3; rwa [map_zero, aeval_aeval_edge, hvec4] at this
    rw [hW_106, hK3_zero, mul_zero, add_zero] at hWH4
    simp only [map_mul, map_sub, aeval_X, aeval_C, H4map, MvPolynomial.algebraMap_eq,
      update_of_ne (show (1 : Fin 7) ≠ 4 by decide),
      update_of_ne (show (2 : Fin 7) ≠ 4 by decide),
      update_of_ne (show (3 : Fin 7) ≠ 4 by decide),
      update_of_ne (show (6 : Fin 7) ≠ 4 by decide)] at hWH4
    have hX12 : (X 1 - X 2 : MvPolynomial (Fin 7) K) ≠ 0 := by
      intro h0
      have := congrArg (fun P : MvPolynomial (Fin 7) K => P.coeff (Finsupp.single 1 1)) h0
      simp [coeff_X, Finsupp.ext_iff, Fin.forall_fin_succ] at this
    have hH6_ne : (X 6 - C κ * X 3 - C c : MvPolynomial (Fin 7) K) ≠ 0 := by
      intro hz
      have := congrArg (fun P : MvPolynomial (Fin 7) K => P.coeff (Finsupp.single 6 1)) hz
      simp [coeff_X, Finsupp.ext_iff, Fin.forall_fin_succ] at this
    have hK1_H4 : aeval H4map K₁ = 0 :=
      (mul_eq_zero.mp hWH4).resolve_left (mul_ne_zero hX12 hH6_ne)
    -- `K₁` has `degreeOf 1 = 0`, so `H4map` (`X 4 ↦ C κ * X 1 + C c`) is injective on `K₁`!
    let back4 : Fin 7 → MvPolynomial (Fin 7) K := update X 1 (C κ⁻¹ * (X 4 - C c))
    have h1 := congrArg (aeval back4) hK1_H4
    rw [map_zero, aeval_aeval_edge] at h1
    have hfixK1 : aeval (fun i : Fin 7 => aeval back4 (H4map i)) K₁ = K₁ := by
      conv_rhs => rw [← aeval_X_left_apply K₁]
      refine aeval_eq_of_degreeOf_eq_zero hK1_d1 (fun j hj => ?_)
      fin_cases j <;> simp [back4, H4map, update] at hj ⊢
      linear_combination (X 4 - C c) * hκi
    rw [hfixK1] at h1; exact hK1_ne h1
  -- Both `K₁ = 0` and `K₃ = 0` ⇒ `W = 0` ⇒ contradiction by `false_of_middle_W_eq_zero`!
  have hW0 : W = 0 := by rw [hW_106, hK1_zero, hK3_zero]; ring
  exact false_of_middle_W_eq_zero hR hIrr hvars hW0

end Theorem101

end

end IntegrableSystems.CubeType.O2ResidualD2Moving
