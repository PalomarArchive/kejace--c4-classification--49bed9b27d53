module

public import IntegrableSystems.Classification.CubeTypeO2ResidualD1ReductionCubeJet
public import IntegrableSystems.Classification.CubeTypeO2ResidualD1Reduction
public import IntegrableSystems.Classification.CubeTypeO2W2Mob

/-!
# Upstream D1 Exit Reductions for O2 `(R-ds)` (`docs/conjectures/o2-rds-astra.md` §§20–21)

This module discharges concrete upstream obligations of `D1NonbinaryExitExcluded` and
`D1BinaryAffineToAlternatingJet` using the actual-cube-jet bridge in
`CubeTypeO2ResidualD1ReductionCubeJet`:

1. **Proved direction-reversal (`Symmetry.gen 2`: `1 ↔ 3, 4 ↔ 6`) transport** (no arbitrary `S₃`
   permutations):
   - `pivot7Free_rename_gen2`, `const7Free_rename_gen2`, `levelJet_rename_gen2`
   - Mirrored actual-`GoodRule` exclusions `false_of_goodRule_jet20_1_rev`,
     `false_of_goodRule_jet20_2_rev`, `false_of_goodRule_jet20_3_rev`,
     `false_of_goodRule_jet21_1_rev`.

2. **Unconditional affine-binary D1 generic level datum & gradient sum laws (§21):**
   - `affine_binary_levelPoly_factor`: `levelPoly R = (X 3 - C κ * X 1 - C c) * levelPivot R` and
     `levelPivot R = (X 2 - C κ * X 0 - C c) * ς` with `ς ≠ 0`, `ς.degreeOf 0 = 0`, `ς.degreeOf 3 = 0`.
   - `affine_binary_generic_levelDatum`: over `L = FractionRing (MvPolynomial (Fin 3) K)`, proves
     unconditionally `ha_ne`, `hsol`, `hgrad`, `hup_zero`, `hα₀ : ∂₀ A(μ) ≠ 0`,
     `G 0 + G 1 + G 2 = κ`, `G 3 + G 4 + G 5 = 0`, `α₁ + α₂ + α₃ = 0`,
     `α₀ + κ * (α₄ + α₅ + α₆) = 0`.
   - `affine_binary_level2_zero_of_prime_list`: under the exact Theorem 99.5 D1 prime-list
     consequence (nonzero level-two part forces level-one part in `{κ e₁, κ e₂, κ e₃}`),
     unconditionally forces `G 3 = 0 ∧ G 4 = 0 ∧ G 5 = 0` for any actual `GoodRule R`.

3. **Unconditional nonbinary D1 generic level datum, `α₀ ≠ 0`, & §20 coverage:**
   - `nonbinary_d1_generic_levelDatum`: for any `GoodRule R` with D1 factorization
     `levelPoly R = rename embLeft S₀ * rename embMid ς₂ * rename embRight c₀`
     (`Associated S₀ c₀`, `c₀.degreeOf 0 = 1`, `c₀.degreeOf 2 = 1`, `ς₂ ≠ 0`),
     proves unconditionally over `L = FractionRing (MvPolynomial (Fin 3) K)` that `ha_ne`, `hsol`,
     `hgrad`, `hup_zero`, and `hα₀ : ∂₀ A(μ) ≠ 0`.
   - `d1NonbinaryExitExcluded_of_thm127_2`: discharges `D1NonbinaryExitExcluded` from the exact
     minimal Theorem 127.2 first-order row list (all 7 rows of §§20.1–20.4 and their `Symmetry.gen 2`
     mirrors are excluded unconditionally by our proved `GoodRule R → False` theorems).

Not claimed here: Theorem 127.2, Theorem 99.5, or higher-order §§21.2/21.4/23–25 Taylor reductions
(see `CubeTypeO2ResidualD1ReductionTaylor`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ResidualD1Reduction

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2Thm5Statement
open IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2Residual
open IntegrableSystems.CubeType.O2ResidualFactors
open IntegrableSystems.CubeType.O2ResidualPivot
open IntegrableSystems.CubeType.O2ResidualWeightedCube
open IntegrableSystems.CubeType.O2ConjS
open IntegrableSystems.CubeType.O2ConjS2
open IntegrableSystems.CubeType.CornerReversal

noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-! ## Section 0: Small polynomial derivative & linear-factor helpers -/

/-- Composition of `aeval` with `aeval`. -/
theorem aeval_comp_aeval {n m : ℕ} {S : Type*} [CommSemiring S] [Algebra K S]
    (f : Fin m → S) (g : Fin n → MvPolynomial (Fin m) K) (P : MvPolynomial (Fin n) K) :
    aeval f (aeval g P) = aeval (fun i => aeval f (g i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p k hp => rw [map_mul, map_mul, map_mul, aeval_X, aeval_X, hp]

/-- `rename f P = aeval (X ∘ f) P`. -/
theorem rename_eq_aeval_X {n m : ℕ} (f : Fin n → Fin m) (P : MvPolynomial (Fin n) K) :
    rename f P = aeval (X ∘ f) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [algebraMap_eq]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp => simp [map_mul, hp]

/-- Chain rule for `pderiv` under `rename f` on finite variable sets. -/
theorem pderiv_rename_fin {n m : ℕ} (f : Fin n → Fin m) (j : Fin m)
    (P : MvPolynomial (Fin n) K) :
    pderiv j (rename f P) = ∑ i : Fin n, if f i = j then rename f (pderiv i P) else 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  | mul_X p k hp =>
    simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, hp, Pi.single_apply, smul_eq_mul]
    have hX : (if f k = j then (1 : MvPolynomial (Fin m) K) else 0) =
        ∑ i : Fin n, if f i = j then (if k = i then (1 : MvPolynomial (Fin m) K) else 0) else 0 := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [Ne.symm hik]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hX, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hfi : f i = j <;> by_cases hki : k = i <;>
      simp [hfi, hki, map_add, map_mul, rename_X]

/-- `pderiv` commutes with renaming by an equivalence `e : Fin n ≃ Fin n`. -/
theorem pderiv_rename_equiv {n : ℕ} (e : Fin n ≃ Fin n) (j : Fin n)
    (P : MvPolynomial (Fin n) K) :
    pderiv j (rename e P) = rename e (pderiv (e.symm j) P) := by
  rw [pderiv_rename_fin]
  rw [Finset.sum_eq_single (e.symm j)]
  · simp
  · intro i _ hi
    have hne : e i ≠ j := fun h => hi (by simpa using congrArg e.symm h)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `pderiv i P = 0` when `P.degreeOf i = 0`. -/
theorem pderiv_eq_zero_of_degreeOf_eq_zero {n : ℕ} {i : Fin n}
    {P : MvPolynomial (Fin n) K} (hd : P.degreeOf i = 0) : pderiv i P = 0 := by
  ext m
  rw [coeff_pderiv, show (0 : MvPolynomial (Fin n) K).coeff m = 0 from rfl]
  by_cases h : (m + Finsupp.single i 1) ∈ P.support
  · have hle := le_degreeOf_of_mem_support i h
    rw [hd] at hle
    simp at hle
  · rw [notMem_support_iff.mp h, zero_mul]

/-- If `P.degreeOf i ≤ 1`, then `P = X i * pderiv i P + aeval (update X i 0) P` and both
`pderiv i P` and `aeval (update X i 0) P` have `degreeOf i = 0`. -/
theorem affine_decomp_var {n : ℕ} (i : Fin n) {P : MvPolynomial (Fin n) K}
    (hd : P.degreeOf i ≤ 1) :
    P = X i * pderiv i P + aeval (update (X : Fin n → MvPolynomial (Fin n) K) i 0) P ∧
    (pderiv i P).degreeOf i = 0 ∧
    (aeval (update (X : Fin n → MvPolynomial (Fin n) K) i 0) P).degreeOf i = 0 := by
  set A := pderiv i P
  set B := aeval (update (X : Fin n → MvPolynomial (Fin n) K) i 0) P
  have hA0 : A.degreeOf i = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [degreeOf_le_iff]
    intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    have hne : P.coeff (m + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul hm
    have hle := le_trans (le_degreeOf_of_mem_support i (mem_support_iff.mpr hne)) hd
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at hle
    omega
  have hcoeff_B : ∀ (Q : MvPolynomial (Fin n) K) (m : Fin n →₀ ℕ), m i ≠ 0 →
      (aeval (update (X : Fin n → MvPolynomial (Fin n) K) i 0) Q).coeff m = 0 := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a =>
      intro m hmi
      simp only [aeval_C, algebraMap_eq, coeff_C]
      split_ifs with hm0
      · subst hm0; simp at hmi
      · rfl
    | add p q hp hq =>
      intro m hmi
      rw [map_add, MvPolynomial.coeff_add, hp m hmi, hq m hmi, add_zero]
    | mul_X p k hp =>
      intro m hmi
      rw [map_mul, aeval_X]
      by_cases hki : k = i
      · subst hki; simp
      · rw [update_of_ne hki, coeff_mul_X']
        split_ifs with hk
        · apply hp
          simp [Finsupp.single_eq_of_ne (Ne.symm hki), hmi]
        · rfl
  have hB0 : B.degreeOf i = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [degreeOf_le_iff]
    intro m hm
    by_contra hpos
    exact (mem_support_iff.mp hm) (hcoeff_B P m (by omega))
  have hB_coeff_eq : ∀ (Q : MvPolynomial (Fin n) K) (m : Fin n →₀ ℕ), m i = 0 →
      (aeval (update (X : Fin n → MvPolynomial (Fin n) K) i 0) Q).coeff m = Q.coeff m := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => intro m _; simp [coeff_C]
    | add p q hp hq =>
      intro m hmi
      rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp m hmi, hq m hmi]
    | mul_X p k hp =>
      intro m hmi
      rw [map_mul, aeval_X]
      by_cases hki : k = i
      · subst hki
        rw [update_self, mul_zero, show (0 : MvPolynomial (Fin n) K).coeff m = 0 from rfl, coeff_mul_X']
        rw [if_neg (by simp [Finsupp.mem_support_iff, hmi])]
      · rw [update_of_ne hki, coeff_mul_X', coeff_mul_X']
        split_ifs with hk
        · exact hp _ (by simp [Finsupp.single_eq_of_ne (Ne.symm hki), hmi])
        · rfl
  have hdecomp : P = X i * A + B := by
    ext m
    change P.coeff m = (X i * A).coeff m + B.coeff m
    rw [coeff_X_mul']
    by_cases hmi : m i = 0
    · rw [if_neg (by simp [Finsupp.mem_support_iff, hmi]), zero_add]
      exact (hB_coeff_eq P m hmi).symm
    · have hm_mem : i ∈ m.support := Finsupp.mem_support_iff.mpr hmi
      have hm_ge : Finsupp.single i 1 ≤ m := by
        intro k
        by_cases hki : k = i
        · subst hki; simp; omega
        · rw [Finsupp.single_eq_of_ne hki]; exact Nat.zero_le _
      rw [if_pos hm_mem]
      have hB_zero : B.coeff m = 0 := by
        by_contra hne
        have hle := le_degreeOf_of_mem_support i (mem_support_iff.mpr hne)
        rw [hB0] at hle; omega
      rw [hB_zero, add_zero, coeff_pderiv]
      have hsub_add : m - Finsupp.single i 1 + Finsupp.single i 1 = m := tsub_add_cancel_of_le hm_ge
      rw [hsub_add]
      by_cases hm_sup : m ∈ P.support
      · have hle1 : m i ≤ 1 := le_trans (le_degreeOf_of_mem_support i hm_sup) hd
        have hmi1 : m i = 1 := by omega
        simp [Finsupp.tsub_apply, hmi1]
      · rw [notMem_support_iff.mp hm_sup, zero_mul]
  exact ⟨hdecomp, hA0, hB0⟩

/-- If `P.degreeOf i = 0`, then `aeval (update X i 0) P = P`. -/
theorem aeval_update_zero_of_degreeOf_eq_zero {n : ℕ} {i : Fin n}
    {P : MvPolynomial (Fin n) K} (hd : P.degreeOf i = 0) :
    aeval (update (X : Fin n → MvPolynomial (Fin n) K) i 0) P = P := by
  have h := (affine_decomp_var i (P := P) (by omega)).1
  rw [pderiv_eq_zero_of_degreeOf_eq_zero hd, mul_zero, zero_add] at h
  exact h.symm

/-- If `P.degreeOf i = 0` and `f, g` agree away from `i`, then `aeval f P = aeval g P`. -/
theorem aeval_eq_of_degreeOf_eq_zero {n : ℕ} {S : Type*} [CommSemiring S] [Algebra K S]
    {i : Fin n} {P : MvPolynomial (Fin n) K} (hd : P.degreeOf i = 0)
    {f g : Fin n → S} (hfg : ∀ j, j ≠ i → f j = g j) :
    aeval f P = aeval g P := by
  rw [← aeval_update_zero_of_degreeOf_eq_zero hd, aeval_comp_aeval, aeval_comp_aeval]
  congr 2
  funext j
  by_cases hji : j = i
  · subst hji; simp
  · simp [update_of_ne hji, hfg j hji]

/-- Remainder lemma for dividing by a monic linear polynomial `X i - Q`:
for any `P`, `X i - Q` divides `P - aeval (update X i Q) P`. -/
theorem linear_sub_dvd_sub_aeval {n : ℕ} (i : Fin n) {Q : MvPolynomial (Fin n) K}
    (P : MvPolynomial (Fin n) K) :
    (X i - Q) ∣ (P - aeval (update (X : Fin n → MvPolynomial (Fin n) K) i Q) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add]
    have heq : p + q - (aeval (update X i Q) p + aeval (update X i Q) q) =
        (p - aeval (update X i Q) p) + (q - aeval (update X i Q) q) := by ring
    rw [heq]
    exact dvd_add hp hq
  | mul_X p k hp =>
    rw [map_mul, aeval_X]
    by_cases hki : k = i
    · subst hki
      rw [update_self]
      have heq : p * X k - aeval (update X k Q) p * Q =
          (p - aeval (update X k Q) p) * X k + aeval (update X k Q) p * (X k - Q) := by ring
      rw [heq]
      exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_left _ _)
    · rw [update_of_ne hki]
      have heq : p * X k - aeval (update X i Q) p * X k =
          (p - aeval (update X i Q) p) * X k := by ring
      rw [heq]
      exact dvd_mul_of_dvd_left hp _

/-! ## Section 1: Proved `Symmetry.gen 2` (`1 ↔ 3, 4 ↔ 6`) direction-reversal transport -/

/-- The 7-slot direction reversal `0 ↦ 0, 1 ↔ 3, 2 ↦ 2, 4 ↔ 6, 5 ↦ 5`. -/
def rev7 : Fin 7 ≃ Fin 7 where
  toFun := ![0, 3, 2, 1, 6, 5, 4]
  invFun := ![0, 3, 2, 1, 6, 5, 4]
  left_inv := fun i => by fin_cases i <;> rfl
  right_inv := fun i => by fin_cases i <;> rfl

/-- The 6-slot gradient reversal `(G₁,G₂,G₃; G₄,G₅,G₆) ↦ (G₃,G₂,G₁; G₆,G₅,G₄)`. -/
def revG (G : Fin 6 → L) : Fin 6 → L := ![G 2, G 1, G 0, G 5, G 4, G 3]

/-- `Symmetry.gen 2` on `Fin.castSucc` equals `Fin.castSucc ∘ rev7`. -/
lemma gen2_castSucc (i : Fin 7) :
    Symmetry.gen 2 i.castSucc = (rev7 i).castSucc := by
  fin_cases i <;> rfl

/-- `pivot7Free` transforms by `rename rev7` under `Symmetry.gen 2`. -/
theorem pivot7Free_rename_gen2 {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) :
    pivot7Free (rename (Symmetry.gen 2) R) = rename rev7 (pivot7Free R) := by
  have hR' : PolyMA (rename (Symmetry.gen 2) R) := polyMA_rename_gen_two hR
  have h1 := congrArg (pderiv (7 : Fin 8)) (eq_X7_mul_pivot7Free_add_const7Free hR')
  have hpd7 : ∀ P : MvPolynomial (Fin 7) K, pderiv (7 : Fin 8) (rename Fin.castSucc P) = 0 := by
    intro P
    rw [pderiv_rename_fin]
    exact Finset.sum_eq_zero fun i _ => by fin_cases i <;> simp
  simp only [map_add, Derivation.leibniz, pderiv_X_self, smul_eq_mul, mul_one, hpd7, mul_zero,
    add_zero, zero_add] at h1
  have h2 := pderiv_rename_equiv (Symmetry.gen 2) (7 : Fin 8) R
  have hsym7 : (Symmetry.gen 2).symm (7 : Fin 8) = 7 := rfl
  rw [hsym7] at h2
  have h3 := congrArg (pderiv (7 : Fin 8)) (eq_X7_mul_pivot7Free_add_const7Free hR)
  simp only [map_add, Derivation.leibniz, pderiv_X_self, smul_eq_mul, mul_one, hpd7, mul_zero,
    add_zero, zero_add] at h3
  rw [h3] at h2
  rw [h2] at h1
  have hcomp : rename (Symmetry.gen 2) (rename Fin.castSucc (pivot7Free R)) =
      rename Fin.castSucc (rename rev7 (pivot7Free R)) := by
    rw [rename_rename, rename_rename]
    congr 2; funext i; exact gen2_castSucc i
  rw [hcomp] at h1
  exact rename_injective _ (Fin.castSucc_injective 7) h1.symm

/-- `const7Free` transforms by `rename rev7` under `Symmetry.gen 2`. -/
theorem const7Free_rename_gen2 {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) :
    const7Free (rename (Symmetry.gen 2) R) = rename rev7 (const7Free R) := by
  have hR' : PolyMA (rename (Symmetry.gen 2) R) := polyMA_rename_gen_two hR
  have h1 := eq_X7_mul_pivot7Free_add_const7Free hR'
  have h2 := congrArg (rename (Symmetry.gen 2)) (eq_X7_mul_pivot7Free_add_const7Free hR)
  simp only [map_add, map_mul, rename_X, show Symmetry.gen 2 (7 : Fin 8) = 7 from rfl] at h2
  have hcomp : ∀ P : MvPolynomial (Fin 7) K,
      rename (Symmetry.gen 2) (rename Fin.castSucc P) = rename Fin.castSucc (rename rev7 P) := by
    intro P; rw [rename_rename, rename_rename]; congr 2; funext i; exact gen2_castSucc i
  rw [hcomp, hcomp, ← pivot7Free_rename_gen2 hR] at h2
  have h3 : rename Fin.castSucc (const7Free (rename (Symmetry.gen 2) R)) =
      rename Fin.castSucc (rename rev7 (const7Free R)) := by
    linear_combination h2 - h1
  exact rename_injective _ (Fin.castSucc_injective 7) h3

lemma lowerLevel7_comp_rev7 (a₀ a₁ a₂ : L) :
    lowerLevel7 a₀ a₁ a₂ ∘ rev7 = lowerLevel7 a₀ a₁ a₂ := by
  funext i; fin_cases i <;> rfl

lemma upperLevel7_comp_rev7 (a₁ a₂ a₃ : L) :
    upperLevel7 a₁ a₂ a₃ ∘ rev7 = upperLevel7 a₁ a₂ a₃ := by
  funext i; fin_cases i <;> rfl

/-- Transport of all lower-level-jet and upper-singularity hypotheses under `Symmetry.gen 2`. -/
theorem levelJet_rename_gen2 {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {a₀ a₁ a₂ a₃ : L} {G : Fin 6 → L}
    (ha_ne : aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) ≠ 0)
    (hsol : aeval (lowerLevel7 a₀ a₁ a₂) (const7Free R) +
      a₃ * aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) = 0)
    (hgrad : ∀ k : Fin 6,
      aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (const7Free R)) +
        a₃ * aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (pivot7Free R)) =
        -(aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) * G k))
    (hup_zero : aeval (upperLevel7 a₁ a₂ a₃) (pivot7Free R) = 0)
    (hα₀ : aeval (upperLevel7 a₁ a₂ a₃) (pderiv 0 (pivot7Free R)) ≠ 0) :
    aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free (rename (Symmetry.gen 2) R)) ≠ 0 ∧
    aeval (lowerLevel7 a₀ a₁ a₂) (const7Free (rename (Symmetry.gen 2) R)) +
      a₃ * aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free (rename (Symmetry.gen 2) R)) = 0 ∧
    (∀ k : Fin 6,
      aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (const7Free (rename (Symmetry.gen 2) R))) +
        a₃ * aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (pivot7Free (rename (Symmetry.gen 2) R))) =
        -(aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free (rename (Symmetry.gen 2) R)) * revG G k)) ∧
    aeval (upperLevel7 a₁ a₂ a₃) (pivot7Free (rename (Symmetry.gen 2) R)) = 0 ∧
    aeval (upperLevel7 a₁ a₂ a₃) (pderiv 0 (pivot7Free (rename (Symmetry.gen 2) R))) ≠ 0 := by
  rw [pivot7Free_rename_gen2 hR, const7Free_rename_gen2 hR]
  have hpiv_low : aeval (lowerLevel7 a₀ a₁ a₂) (rename rev7 (pivot7Free R)) =
      aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) := by
    rw [aeval_rename, lowerLevel7_comp_rev7]
  have hcon_low : aeval (lowerLevel7 a₀ a₁ a₂) (rename rev7 (const7Free R)) =
      aeval (lowerLevel7 a₀ a₁ a₂) (const7Free R) := by
    rw [aeval_rename, lowerLevel7_comp_rev7]
  refine ⟨by rwa [hpiv_low], by rwa [hpiv_low, hcon_low], fun k => ?_, ?_, ?_⟩
  · rw [pderiv_rename_equiv, pderiv_rename_equiv, aeval_rename, aeval_rename,
      lowerLevel7_comp_rev7, hpiv_low]
    fin_cases k
    · exact hgrad 2
    · exact hgrad 1
    · exact hgrad 0
    · exact hgrad 5
    · exact hgrad 4
    · exact hgrad 3
  · rw [aeval_rename, upperLevel7_comp_rev7]; exact hup_zero
  · rw [pderiv_rename_equiv, aeval_rename, upperLevel7_comp_rev7]
    simpa [rev7] using hα₀

/-- Mirrored **§20.1** exclusion for actual `GoodRule R` via `Symmetry.gen 2`:
`G = ![a₃, a₂, 0, v, 0, 0]` (`a₂ ≠ 0`, `v ≠ 0`) → `False`. -/
theorem false_of_goodRule_jet20_1_rev [CharZero K] {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    {a₀ a₁ a₂ a₃ : L} {b₂ b₃ v : L} (hb₂ : b₂ ≠ 0) (hv : v ≠ 0)
    (ha_ne : aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) ≠ 0)
    (hsol : aeval (lowerLevel7 a₀ a₁ a₂) (const7Free R) +
      a₃ * aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) = 0)
    (hgrad : ∀ k : Fin 6,
      aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (const7Free R)) +
        a₃ * aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (pivot7Free R)) =
        -(aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) * (![b₃, b₂, 0, v, 0, 0] : Fin 6 → L) k))
    (hup_zero : aeval (upperLevel7 a₁ a₂ a₃) (pivot7Free R) = 0)
    (hα₀ : aeval (upperLevel7 a₁ a₂ a₃) (pderiv 0 (pivot7Free R)) ≠ 0) : False := by
  have hGood' : GoodRule (rename (Symmetry.gen 2) R) := (goodRule_rename_gen_two_iff R).mpr hGood
  obtain ⟨ha', hsol', hgrad', hup', hα₀'⟩ := levelJet_rename_gen2 hGood.1 ha_ne hsol hgrad hup_zero hα₀
  have hrevG : revG (![b₃, b₂, 0, v, 0, 0] : Fin 6 → L) = ![0, b₂, b₃, 0, 0, v] := by
    funext k; fin_cases k <;> rfl
  rw [hrevG] at hgrad'
  exact false_of_goodRule_jet20_1 hGood' hb₂ hv ha' hsol' hgrad' hup' hα₀'

/-- Mirrored **§20.2** exclusion for actual `GoodRule R` via `Symmetry.gen 2`:
`G = ![r, 0, 0, -z, z, u]` (`u ≠ 0`) → `False`. -/
theorem false_of_goodRule_jet20_2_rev [CharZero K] {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    {a₀ a₁ a₂ a₃ : L} {r u z : L} (hu : u ≠ 0)
    (ha_ne : aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) ≠ 0)
    (hsol : aeval (lowerLevel7 a₀ a₁ a₂) (const7Free R) +
      a₃ * aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) = 0)
    (hgrad : ∀ k : Fin 6,
      aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (const7Free R)) +
        a₃ * aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (pivot7Free R)) =
        -(aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) * (![r, 0, 0, -z, z, u] : Fin 6 → L) k))
    (hup_zero : aeval (upperLevel7 a₁ a₂ a₃) (pivot7Free R) = 0)
    (hα₀ : aeval (upperLevel7 a₁ a₂ a₃) (pderiv 0 (pivot7Free R)) ≠ 0) : False := by
  have hGood' : GoodRule (rename (Symmetry.gen 2) R) := (goodRule_rename_gen_two_iff R).mpr hGood
  obtain ⟨ha', hsol', hgrad', hup', hα₀'⟩ := levelJet_rename_gen2 hGood.1 ha_ne hsol hgrad hup_zero hα₀
  have hrevG : revG (![r, 0, 0, -z, z, u] : Fin 6 → L) = ![0, 0, r, u, z, -z] := by
    funext k; fin_cases k <;> rfl
  rw [hrevG] at hgrad'
  exact false_of_goodRule_jet20_2 hGood' hu ha' hsol' hgrad' hup' hα₀'

/-- Mirrored **§20.3** exclusion for actual `GoodRule R` via `Symmetry.gen 2`:
`G = ![r, 0, 0, v, u, 0]` (`r ≠ 0`, `u ≠ 0 ∨ v ≠ 0`) → `False`. -/
theorem false_of_goodRule_jet20_3_rev [CharZero K] {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    {a₀ a₁ a₂ a₃ : L} {r u v : L} (hr : r ≠ 0) (huv : u ≠ 0 ∨ v ≠ 0)
    (ha_ne : aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) ≠ 0)
    (hsol : aeval (lowerLevel7 a₀ a₁ a₂) (const7Free R) +
      a₃ * aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) = 0)
    (hgrad : ∀ k : Fin 6,
      aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (const7Free R)) +
        a₃ * aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (pivot7Free R)) =
        -(aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) * (![r, 0, 0, v, u, 0] : Fin 6 → L) k))
    (hup_zero : aeval (upperLevel7 a₁ a₂ a₃) (pivot7Free R) = 0)
    (hα₀ : aeval (upperLevel7 a₁ a₂ a₃) (pderiv 0 (pivot7Free R)) ≠ 0) : False := by
  have hGood' : GoodRule (rename (Symmetry.gen 2) R) := (goodRule_rename_gen_two_iff R).mpr hGood
  obtain ⟨ha', hsol', hgrad', hup', hα₀'⟩ := levelJet_rename_gen2 hGood.1 ha_ne hsol hgrad hup_zero hα₀
  have hrevG : revG (![r, 0, 0, v, u, 0] : Fin 6 → L) = ![0, 0, r, 0, u, v] := by
    funext k; fin_cases k <;> rfl
  rw [hrevG] at hgrad'
  exact false_of_goodRule_jet20_3 hGood' hr huv ha' hsol' hgrad' hup' hα₀'

/-- Mirrored **§21.1** exclusion for actual `GoodRule R` via `Symmetry.gen 2`:
`G = ![0, 0, κ, v, w, u]` (`u + w + v = 0`, `u ≠ 0 ∨ w ≠ 0 ∨ v ≠ 0`) → `False`. -/
theorem false_of_goodRule_jet21_1_rev [CharZero K] {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    {a₀ a₁ a₂ a₃ : L} {κ u w v : L} (hsum : u + w + v = 0)
    (hne : u ≠ 0 ∨ w ≠ 0 ∨ v ≠ 0)
    (ha_ne : aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) ≠ 0)
    (hsol : aeval (lowerLevel7 a₀ a₁ a₂) (const7Free R) +
      a₃ * aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) = 0)
    (hgrad : ∀ k : Fin 6,
      aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (const7Free R)) +
        a₃ * aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (pivot7Free R)) =
        -(aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) * (![0, 0, κ, v, w, u] : Fin 6 → L) k))
    (hup_zero : aeval (upperLevel7 a₁ a₂ a₃) (pivot7Free R) = 0)
    (hα₀ : aeval (upperLevel7 a₁ a₂ a₃) (pderiv 0 (pivot7Free R)) ≠ 0) : False := by
  have hGood' : GoodRule (rename (Symmetry.gen 2) R) := (goodRule_rename_gen_two_iff R).mpr hGood
  obtain ⟨ha', hsol', hgrad', hup', hα₀'⟩ := levelJet_rename_gen2 hGood.1 ha_ne hsol hgrad hup_zero hα₀
  have hrevG : revG (![0, 0, κ, v, w, u] : Fin 6 → L) = ![κ, 0, 0, u, w, v] := by
    funext k; fin_cases k <;> rfl
  rw [hrevG] at hgrad'
  exact false_of_goodRule_jet21_1 hGood' hsum hne ha' hsol' hgrad' hup' hα₀'

/-! ## Section 2: Unconditional affine-binary D1 generic level datum & gradient sum laws (§21) -/

/-- Level projection on the 7 input slots: `0 ↦ 0, 1..3 ↦ 1, 4..6 ↦ 2`. -/
def levelMap7 : Fin 7 → Fin 4 := ![0, 1, 1, 1, 2, 2, 2]

lemma pderiv_0_rename_levelMap7 (P : MvPolynomial (Fin 7) K) :
    pderiv (0 : Fin 4) (rename levelMap7 P) = rename levelMap7 (pderiv 0 P) := by
  rw [pderiv_rename_fin, Fin.sum_univ_seven]
  have h0 : levelMap7 0 = 0 := rfl
  have h1 : levelMap7 1 = 1 := rfl
  have h2 : levelMap7 2 = 1 := rfl
  have h3 : levelMap7 3 = 1 := rfl
  have h4 : levelMap7 4 = 2 := rfl
  have h5 : levelMap7 5 = 2 := rfl
  have h6 : levelMap7 6 = 2 := rfl
  simp [h0, h1, h2, h3, h4, h5, h6]

lemma pderiv_1_rename_levelMap7 (P : MvPolynomial (Fin 7) K) :
    pderiv (1 : Fin 4) (rename levelMap7 P) =
      rename levelMap7 (pderiv 1 P) + rename levelMap7 (pderiv 2 P) + rename levelMap7 (pderiv 3 P) := by
  rw [pderiv_rename_fin, Fin.sum_univ_seven]
  have h0 : levelMap7 0 = 0 := rfl
  have h1 : levelMap7 1 = 1 := rfl
  have h2 : levelMap7 2 = 1 := rfl
  have h3 : levelMap7 3 = 1 := rfl
  have h4 : levelMap7 4 = 2 := rfl
  have h5 : levelMap7 5 = 2 := rfl
  have h6 : levelMap7 6 = 2 := rfl
  simp [h0, h1, h2, h3, h4, h5, h6]

lemma pderiv_2_rename_levelMap7 (P : MvPolynomial (Fin 7) K) :
    pderiv (2 : Fin 4) (rename levelMap7 P) =
      rename levelMap7 (pderiv 4 P) + rename levelMap7 (pderiv 5 P) + rename levelMap7 (pderiv 6 P) := by
  rw [pderiv_rename_fin, Fin.sum_univ_seven]
  have h0 : levelMap7 0 = 0 := rfl
  have h1 : levelMap7 1 = 1 := rfl
  have h2 : levelMap7 2 = 1 := rfl
  have h3 : levelMap7 3 = 1 := rfl
  have h4 : levelMap7 4 = 2 := rfl
  have h5 : levelMap7 5 = 2 := rfl
  have h6 : levelMap7 6 = 2 := rfl
  simp [h0, h1, h2, h3, h4, h5, h6]

/-- `levelPoly R = X 3 * rename levelMap7 (pivot7Free R) + rename levelMap7 (const7Free R)`. -/
theorem levelPoly_eq_X3_mul_add {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) :
    levelPoly R = X 3 * rename levelMap7 (pivot7Free R) + rename levelMap7 (const7Free R) := by
  have h := congrArg (rename levelMap) (eq_X7_mul_pivot7Free_add_const7Free hR)
  simp only [map_add, map_mul, rename_X, rename_rename] at h
  have hcomp : levelMap ∘ Fin.castSucc = levelMap7 := by funext i; fin_cases i <;> rfl
  have h7 : levelMap (7 : Fin 8) = 3 := rfl
  rw [hcomp, h7] at h
  exact h

/-- `pderiv 3 (levelPoly R) = rename levelMap7 (pivot7Free R)`. -/
theorem pderiv_3_levelPoly {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) :
    pderiv 3 (levelPoly R) = rename levelMap7 (pivot7Free R) := by
  rw [levelPoly_eq_X3_mul_add hR]
  have h0 : ∀ P : MvPolynomial (Fin 7) K, pderiv 3 (rename levelMap7 P) = 0 := by
    intro P
    rw [pderiv_rename_fin]
    exact Finset.sum_eq_zero fun i _ => by fin_cases i <;> simp [levelMap7]
  simp [h0]

/-- Exact polynomial factorization of `levelPoly R` and `rename levelMap7 (pivot7Free R)` for
an affine-binary D1 rule. -/
theorem affine_binary_levelPoly_factor {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {κ c : K} (hκ : κ ≠ 0) (hL : levelPoly R ≠ 0)
    (hdvdR : (X 3 - C κ * X 1 - C c) ∣ levelPoly R)
    (hdvdL : (X 2 - C κ * X 0 - C c) ∣ levelPoly R) :
    levelPoly R = (X 3 - C κ * X 1 - C c) * rename levelMap7 (pivot7Free R) ∧
    ∃ ς : MvPolynomial (Fin 4) K,
      rename levelMap7 (pivot7Free R) = (X 2 - C κ * X 0 - C c) * ς ∧
      ς ≠ 0 ∧ ς.degreeOf 0 = 0 ∧ ς.degreeOf 3 = 0 := by
  obtain ⟨Q, hQ⟩ := hdvdR
  have hQ_ne : Q ≠ 0 := by intro h; rw [h, mul_zero] at hQ; exact hL hQ
  have hlinR_ne : (X 3 - C κ * X 1 - C c : MvPolynomial (Fin 4) K) ≠ 0 := by
    intro h
    have := congrArg (pderiv (3 : Fin 4)) h
    simp at this
  have hlinR_d3 : (X 3 - C κ * X 1 - C c : MvPolynomial (Fin 4) K).degreeOf 3 = 1 := by
    apply le_antisymm
    · refine le_trans (degreeOf_sub_le _ _ _) (max_le ?_ (by rw [degreeOf_C]; omega))
      refine le_trans (degreeOf_sub_le _ _ _) (max_le (by rw [degreeOf_X]; simp) ?_)
      refine le_trans (degreeOf_mul_le _ _ _) ?_
      rw [degreeOf_C, zero_add, degreeOf_X]; simp
    · have hne13 : Finsupp.single (1 : Fin 4) 1 ≠ Finsupp.single 3 1 := by
        intro h; have := congrArg (fun f => f 3) h; simp at this
      have hne03 : (0 : Fin 4 →₀ ℕ) ≠ Finsupp.single 3 1 := by
        intro h; have := congrArg (fun f => f 3) h; simp at this
      have hcoeff : (X 3 - C κ * X 1 - C c : MvPolynomial (Fin 4) K).coeff (Finsupp.single 3 1) = 1 := by
        simp [coeff_X, coeff_C, coeff_C_mul, hne13, hne03]
      have hmem : Finsupp.single (3 : Fin 4) 1 ∈ (X 3 - C κ * X 1 - C c : MvPolynomial (Fin 4) K).support :=
        mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero)
      simpa using le_degreeOf_of_mem_support 3 hmem
  have hL_d3 : (levelPoly R).degreeOf 3 ≤ 1 := (degreeOf_levelPoly_le hR).2.2.2
  have hQ_d3 : Q.degreeOf 3 = 0 := by
    have hmul := degreeOf_mul_eq (n := (3 : Fin 4)) hlinR_ne hQ_ne
    rw [← hQ, hlinR_d3] at hmul; omega
  have hQ_eq : Q = rename levelMap7 (pivot7Free R) := by
    rw [← pderiv_3_levelPoly hR, hQ, Derivation.leibniz, pderiv_eq_zero_of_degreeOf_eq_zero hQ_d3]
    simp
  rw [hQ_eq] at hQ
  -- Step 2: `(X 2 - C κ * X 0 - C c) ∣ rename levelMap7 (pivot7Free R)`
  set P := rename levelMap7 (pivot7Free R)
  have hP_ne : P ≠ 0 := by intro h; rw [h, mul_zero] at hQ; exact hL hQ
  set sub2 : Fin 4 → MvPolynomial (Fin 4) K := update X 2 (C κ * X 0 + C c)
  have hrem := linear_sub_dvd_sub_aeval (2 : Fin 4) (Q := C κ * X 0 + C c) P
  have hsub_eq : X 2 - (C κ * X 0 + C c) = (X 2 - C κ * X 0 - C c : MvPolynomial (Fin 4) K) := by ring
  rw [hsub_eq] at hrem
  have haev_L : aeval sub2 (levelPoly R) = 0 := by
    obtain ⟨M, hM⟩ := hdvdL
    rw [hM, map_mul]
    have h0 : aeval sub2 (X 2 - C κ * X 0 - C c : MvPolynomial (Fin 4) K) = 0 := by
      simp [sub2]
    rw [h0, zero_mul]
  rw [hQ, map_mul] at haev_L
  have hlinR_sub : aeval sub2 (X 3 - C κ * X 1 - C c : MvPolynomial (Fin 4) K) =
      X 3 - C κ * X 1 - C c := by simp [sub2]
  rw [hlinR_sub] at haev_L
  have haev_P : aeval sub2 P = 0 := (mul_eq_zero.mp haev_L).resolve_left hlinR_ne
  rw [haev_P, sub_zero] at hrem
  obtain ⟨ς, hς⟩ := hrem
  have hς_ne : ς ≠ 0 := by intro h; rw [h, mul_zero] at hς; exact hP_ne hς
  have hlinL_ne : (X 2 - C κ * X 0 - C c : MvPolynomial (Fin 4) K) ≠ 0 := by
    intro h
    have := congrArg (pderiv (2 : Fin 4)) h
    simp at this
  have hlinL_d0 : (X 2 - C κ * X 0 - C c : MvPolynomial (Fin 4) K).degreeOf 0 = 1 := by
    apply le_antisymm
    · refine le_trans (degreeOf_sub_le _ _ _) (max_le ?_ (by rw [degreeOf_C]; omega))
      refine le_trans (degreeOf_sub_le _ _ _) (max_le (by rw [degreeOf_X]; simp) ?_)
      refine le_trans (degreeOf_mul_le _ _ _) ?_
      rw [degreeOf_C, zero_add, degreeOf_X]; simp
    · have hne20 : Finsupp.single (2 : Fin 4) 1 ≠ Finsupp.single 0 1 := by
        intro h; have := congrArg (fun f => f 0) h; simp at this
      have hne00 : (0 : Fin 4 →₀ ℕ) ≠ Finsupp.single 0 1 := by
        intro h; have := congrArg (fun f => f 0) h; simp at this
      have hcoeff : (X 2 - C κ * X 0 - C c : MvPolynomial (Fin 4) K).coeff (Finsupp.single 0 1) = -κ := by
        simp [coeff_X, coeff_C, coeff_C_mul, hne20, hne00]
      have hmem : Finsupp.single (0 : Fin 4) 1 ∈ (X 2 - C κ * X 0 - C c : MvPolynomial (Fin 4) K).support :=
        mem_support_iff.mpr (by rw [hcoeff]; exact neg_ne_zero.mpr hκ)
      simpa using le_degreeOf_of_mem_support 0 hmem
  have hP_d0 : P.degreeOf 0 ≤ 1 := by
    have hL_d0 : (levelPoly R).degreeOf 0 ≤ 1 := (degreeOf_levelPoly_le hR).1
    have hmul := degreeOf_mul_eq (n := (0 : Fin 4)) hlinR_ne hP_ne
    rw [← hQ] at hmul; omega
  have hς_d0 : ς.degreeOf 0 = 0 := by
    have hmul := degreeOf_mul_eq (n := (0 : Fin 4)) hlinL_ne hς_ne
    rw [← hς, hlinL_d0] at hmul; omega
  have hς_d3 : ς.degreeOf 3 = 0 := by
    have hP_d3 : P.degreeOf 3 = 0 := by rw [← hQ_eq]; exact hQ_d3
    have hmul := degreeOf_mul_eq (n := (3 : Fin 4)) hlinL_ne hς_ne
    rw [← hς, hP_d3] at hmul; omega
  exact ⟨hQ, ς, hς, hς_ne, hς_d0, hς_d3⟩

/-- Generic function field `K(x, p, q)` of the 3-dimensional lower level locus. -/
abbrev LevelField (K : Type*) [Field K] := FractionRing (MvPolynomial (Fin 3) K)

/-- Evaluating a 3-variable polynomial at the generic variables `emb (X i)` in `LevelField K`
is `emb`. -/
lemma aeval_levelField_X (Q : MvPolynomial (Fin 3) K) :
    aeval (fun i : Fin 3 => algebraMap (MvPolynomial (Fin 3) K) (LevelField K) (X i)) Q =
      algebraMap (MvPolynomial (Fin 3) K) (LevelField K) Q := by
  induction Q using MvPolynomial.induction_on with
  | C r =>
    rw [aeval_C, ← algebraMap_eq (R := K), ← IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 3) K) (LevelField K)]
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | mul_X f k hf => rw [map_mul, map_mul, aeval_X, hf]

/-- Unconditional generic level datum, upper singularity `α₀ ≠ 0`, and exact gradient/pivot sum
laws `(21.1)` over `L = FractionRing (MvPolynomial (Fin 3) K)` for any affine-binary D1 rule. -/
theorem affine_binary_generic_levelDatum {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {κ c : K} (hκ : κ ≠ 0) (hL : levelPoly R ≠ 0)
    (hdvdR : (X 3 - C κ * X 1 - C c) ∣ levelPoly R)
    (hdvdL : (X 2 - C κ * X 0 - C c) ∣ levelPoly R) :
    let L := LevelField K
    let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
    let x : L := emb (X 0)
    let p : L := emb (X 1)
    let q : L := emb (X 2)
    let y : L := algebraMap K L κ * p + algebraMap K L c
    let a : L := aeval (lowerLevel7 x p q) (pivot7Free R)
    let G : Fin 6 → L := fun k =>
      -(aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
        y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R))) / a
    a ≠ 0 ∧
    aeval (lowerLevel7 x p q) (const7Free R) + y * a = 0 ∧
    (∀ k : Fin 6,
      aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
        y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R)) = -(a * G k)) ∧
    aeval (upperLevel7 p q y) (pivot7Free R) = 0 ∧
    aeval (upperLevel7 p q y) (pderiv 0 (pivot7Free R)) ≠ 0 ∧
    G 0 + G 1 + G 2 = algebraMap K L κ ∧
    G 3 + G 4 + G 5 = 0 ∧
    aeval (upperLevel7 p q y) (pderiv 1 (pivot7Free R)) +
      aeval (upperLevel7 p q y) (pderiv 2 (pivot7Free R)) +
      aeval (upperLevel7 p q y) (pderiv 3 (pivot7Free R)) = 0 ∧
    aeval (upperLevel7 p q y) (pderiv 0 (pivot7Free R)) +
      algebraMap K L κ * (aeval (upperLevel7 p q y) (pderiv 4 (pivot7Free R)) +
        aeval (upperLevel7 p q y) (pderiv 5 (pivot7Free R)) +
        aeval (upperLevel7 p q y) (pderiv 6 (pivot7Free R))) = 0 := by
  intro L emb x p q y a G
  obtain ⟨hfacL, ς, hfacP, hς_ne, hς_d0, hς_d3⟩ :=
    affine_binary_levelPoly_factor hR hκ hL hdvdR hdvdL
  have hemb_inj : Function.Injective emb := IsFractionRing.injective (MvPolynomial (Fin 3) K) L
  have hcomp_low : (![x, p, q, y] : Fin 4 → L) ∘ levelMap7 = lowerLevel7 x p q := by
    funext i; fin_cases i <;> rfl
  have hcomp_up : (![p, q, y, 0] : Fin 4 → L) ∘ levelMap7 = upperLevel7 p q y := by
    funext i; fin_cases i <;> rfl
  -- Helper: a nonzero polynomial in `Fin 4` with `degreeOf 3 = 0` is nonzero at `![x, p, q, y]`
  have heval_fin3 : ∀ (P : MvPolynomial (Fin 4) K), P.degreeOf 3 = 0 → P ≠ 0 →
      aeval (![x, p, q, y] : Fin 4 → L) P ≠ 0 := by
    intro P hP3 hPne
    let proj : Fin 4 → MvPolynomial (Fin 3) K := ![X 0, X 1, X 2, 0]
    have hP_eq : P = rename (Fin.castSucc : Fin 3 → Fin 4) (aeval proj P) := by
      rw [rename_eq_aeval_X, aeval_comp_aeval]
      conv_lhs => rw [← aeval_update_zero_of_degreeOf_eq_zero hP3]
      congr 2; funext i; fin_cases i <;> simp [proj]
    have hproj_ne : aeval proj P ≠ 0 := by
      intro hz; rw [hz, map_zero] at hP_eq; exact hPne hP_eq
    rw [hP_eq, aeval_rename]
    have hvec : (![x, p, q, y] : Fin 4 → L) ∘ Fin.castSucc = fun i : Fin 3 => emb (X i) := by
      funext i; fin_cases i <;> rfl
    rw [hvec, aeval_levelField_X]
    exact fun h => hproj_ne (hemb_inj (by rwa [map_zero]))
  -- 1. `a ≠ 0`
  have ha_eq : a = aeval (![x, p, q, y] : Fin 4 → L) (rename levelMap7 (pivot7Free R)) := by
    rw [aeval_rename, hcomp_low]
  have hP_d3 : (rename levelMap7 (pivot7Free R)).degreeOf 3 = 0 := by
    rw [hfacP]
    refine Nat.eq_zero_of_le_zero (le_trans (degreeOf_mul_le _ _ _) ?_)
    rw [hς_d3, add_zero]
    refine le_trans (degreeOf_sub_le _ _ _) (max_le ?_ (by rw [degreeOf_C]))
    refine le_trans (degreeOf_sub_le _ _ _) (max_le (by rw [degreeOf_X]; simp) ?_)
    refine le_trans (degreeOf_mul_le _ _ _) ?_
    rw [degreeOf_C, zero_add, degreeOf_X]; simp
  have hP_ne : rename levelMap7 (pivot7Free R) ≠ 0 := by
    intro h; rw [h, mul_zero] at hfacL; exact hL hfacL
  have ha_ne : a ≠ 0 := by rw [ha_eq]; exact heval_fin3 _ hP_d3 hP_ne
  -- 2. `hsol`
  have hsol : aeval (lowerLevel7 x p q) (const7Free R) + y * a = 0 := by
    have h1 := congrArg (aeval (![x, p, q, y] : Fin 4 → L)) (levelPoly_eq_X3_mul_add hR)
    rw [hfacL] at h1
    simp only [map_mul, map_sub, map_add, aeval_X, aeval_C, aeval_rename, hcomp_low] at h1
    rw [show (![x, p, q, y] : Fin 4 → L) 3 = y from rfl,
      show (![x, p, q, y] : Fin 4 → L) 1 = p from rfl] at h1
    have hy : y - algebraMap K L κ * p - algebraMap K L c = 0 := by simp [y]
    rw [hy, zero_mul] at h1
    linear_combination -h1
  -- 3. `hgrad`
  have hgrad : ∀ k : Fin 6,
      aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
        y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R)) = -(a * G k) := fun k => by
    dsimp only [G]; rw [mul_div_cancel₀ _ ha_ne]; ring
  -- 4. `hup_zero`
  have hup_zero : aeval (upperLevel7 p q y) (pivot7Free R) = 0 := by
    have h1 : aeval (upperLevel7 p q y) (pivot7Free R) =
        aeval (![p, q, y, 0] : Fin 4 → L) (rename levelMap7 (pivot7Free R)) := by
      rw [aeval_rename, hcomp_up]
    rw [h1, hfacP, map_mul, map_sub, map_sub, map_mul, aeval_X, aeval_X, aeval_C, aeval_C]
    simp [y]
  -- 5. `hα₀`
  have hpderiv0_P : rename levelMap7 (pderiv 0 (pivot7Free R)) = -C κ * ς := by
    rw [← pderiv_0_rename_levelMap7, hfacP, Derivation.leibniz,
      pderiv_eq_zero_of_degreeOf_eq_zero hς_d0]
    simp [smul_eq_mul, mul_comm]
  have hα₀ : aeval (upperLevel7 p q y) (pderiv 0 (pivot7Free R)) ≠ 0 := by
    have h1 : aeval (upperLevel7 p q y) (pderiv 0 (pivot7Free R)) =
        aeval (![p, q, y, 0] : Fin 4 → L) (rename levelMap7 (pderiv 0 (pivot7Free R))) := by
      rw [aeval_rename, hcomp_up]
    rw [h1, hpderiv0_P, map_mul, map_neg, aeval_C]
    refine mul_ne_zero (neg_ne_zero.mpr (map_ne_zero_of_mem_nonZeroDivisors _
      (RingHom.injective (algebraMap K L)) (mem_nonZeroDivisors_of_ne_zero hκ))) ?_
    let subUp : Fin 4 → MvPolynomial (Fin 3) K := ![0, X 2, C κ * X 1 + C c, 0]
    let subInv : Fin 3 → MvPolynomial (Fin 3) K := ![0, C κ⁻¹ * (X 2 - C c), X 1]
    have hς_both : aeval (![0, X 1, X 2, 0] : Fin 4 → MvPolynomial (Fin 4) K) ς = ς := by
      have h0 := aeval_update_zero_of_degreeOf_eq_zero hς_d0
      have h3 := aeval_update_zero_of_degreeOf_eq_zero hς_d3
      conv_rhs => rw [← h3, ← h0]
      rw [aeval_comp_aeval]
      congr 2; funext i; fin_cases i <;> simp
    have hς_eq : ς = rename (Fin.castSucc : Fin 3 → Fin 4)
        (aeval (![0, X 1, X 2, 0] : Fin 4 → MvPolynomial (Fin 3) K) ς) := by
      rw [rename_eq_aeval_X, aeval_comp_aeval]
      conv_lhs => rw [← hς_both]
      congr 2; funext i; fin_cases i <;> simp
    have hς_subUp : aeval (![p, q, y, 0] : Fin 4 → L) ς = emb (aeval subUp ς) := by
      conv_lhs => rw [hς_eq]
      rw [aeval_rename, aeval_comp_aeval, ← aeval_levelField_X, aeval_comp_aeval]
      congr 2; funext i; fin_cases i <;> simp [subUp, emb, p, q, y, algebraMap_eq] <;> rfl
    rw [hς_subUp]
    intro hz
    have hz' : aeval subUp ς = 0 := hemb_inj (by rwa [map_zero])
    have hinv : aeval subInv (aeval subUp ς) =
        aeval (![0, X 1, X 2, 0] : Fin 4 → MvPolynomial (Fin 3) K) ς := by
      rw [aeval_comp_aeval]
      congr 2; funext i; fin_cases i
      · simp [subUp, subInv]
      · simp [subUp, subInv]
      · change aeval subInv (C κ * X 1 + C c) = X 2
        simp only [map_add, map_mul, aeval_C, aeval_X, algebraMap_eq]
        change C κ * (C κ⁻¹ * (X 2 - C c)) + C c = X 2
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hκ, map_one, one_mul]; ring
      · simp [subUp, subInv]
    rw [hz', map_zero] at hinv
    rw [← hinv, map_zero] at hς_eq
    exact hς_ne hς_eq
  -- 6 & 7: Gradient sum laws `G 0 + G 1 + G 2 = κ` and `G 3 + G 4 + G 5 = 0`
  have hpd_L : ∀ j : Fin 4,
      pderiv j (levelPoly R) =
        (if j = 3 then 1 else 0) * rename levelMap7 (pivot7Free R) +
        X 3 * pderiv j (rename levelMap7 (pivot7Free R)) +
        pderiv j (rename levelMap7 (const7Free R)) := fun j => by
    rw [levelPoly_eq_X3_mul_add hR, map_add, Derivation.leibniz, pderiv_X, Pi.single_apply,
      smul_eq_mul, smul_eq_mul]
    have hif : (if j = 3 then (1 : MvPolynomial (Fin 4) K) else 0) =
        if (3 : Fin 4) = j then 1 else 0 := by by_cases h : j = 3 <;> simp [h, eq_comm]
    rw [hif]; ring
  have hsum1 : G 0 + G 1 + G 2 = algebraMap K L κ := by
    have h1 := congrArg (aeval (![x, p, q, y] : Fin 4 → L)) (hpd_L 1)
    rw [hfacL, Derivation.leibniz] at h1
    have h1_rhs : pderiv (1 : Fin 4) (X 3 - C κ * X 1 - C c : MvPolynomial (Fin 4) K) = -C κ := by
      simp
    rw [h1_rhs, smul_eq_mul, smul_eq_mul, pderiv_1_rename_levelMap7, pderiv_1_rename_levelMap7] at h1
    simp only [map_add, map_mul, map_sub, map_neg, aeval_X, aeval_C, aeval_rename, hcomp_low,
      show (1 : Fin 4) ≠ 3 by decide, ↓reduceIte, zero_mul, zero_add] at h1
    rw [show (![x, p, q, y] : Fin 4 → L) 3 = y from rfl,
      show (![x, p, q, y] : Fin 4 → L) 1 = p from rfl] at h1
    have hy0 : y - algebraMap K L κ * p - algebraMap K L c = 0 := by simp [y]
    rw [hy0, zero_mul, zero_add] at h1
    have h2 : -(a * (G 0 + G 1 + G 2)) = -(algebraMap K L κ * a) := by
      have hg0 : aeval (lowerLevel7 x p q) (pderiv 1 (const7Free R)) +
          y * aeval (lowerLevel7 x p q) (pderiv 1 (pivot7Free R)) = -(a * G 0) := hgrad 0
      have hg1 : aeval (lowerLevel7 x p q) (pderiv 2 (const7Free R)) +
          y * aeval (lowerLevel7 x p q) (pderiv 2 (pivot7Free R)) = -(a * G 1) := hgrad 1
      have hg2 : aeval (lowerLevel7 x p q) (pderiv 3 (const7Free R)) +
          y * aeval (lowerLevel7 x p q) (pderiv 3 (pivot7Free R)) = -(a * G 2) := hgrad 2
      linear_combination -hg0 - hg1 - hg2 - h1
    exact mul_left_cancel₀ ha_ne (by linear_combination -h2)
  have hsum2 : G 3 + G 4 + G 5 = 0 := by
    have h1 := congrArg (aeval (![x, p, q, y] : Fin 4 → L)) (hpd_L 2)
    rw [hfacL, Derivation.leibniz] at h1
    have h2_rhs : pderiv (2 : Fin 4) (X 3 - C κ * X 1 - C c : MvPolynomial (Fin 4) K) = 0 := by
      simp
    rw [h2_rhs, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
      pderiv_2_rename_levelMap7, pderiv_2_rename_levelMap7] at h1
    simp only [map_add, map_mul, map_sub, aeval_X, aeval_C, aeval_rename, hcomp_low,
      show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte, zero_mul, zero_add] at h1
    rw [show (![x, p, q, y] : Fin 4 → L) 3 = y from rfl,
      show (![x, p, q, y] : Fin 4 → L) 1 = p from rfl] at h1
    have hy0 : y - algebraMap K L κ * p - algebraMap K L c = 0 := by simp [y]
    rw [hy0, zero_mul] at h1
    have h2 : -(a * (G 3 + G 4 + G 5)) = 0 := by
      have hg3 : aeval (lowerLevel7 x p q) (pderiv 4 (const7Free R)) +
          y * aeval (lowerLevel7 x p q) (pderiv 4 (pivot7Free R)) = -(a * G 3) := hgrad 3
      have hg4 : aeval (lowerLevel7 x p q) (pderiv 5 (const7Free R)) +
          y * aeval (lowerLevel7 x p q) (pderiv 5 (pivot7Free R)) = -(a * G 4) := hgrad 4
      have hg5 : aeval (lowerLevel7 x p q) (pderiv 6 (const7Free R)) +
          y * aeval (lowerLevel7 x p q) (pderiv 6 (pivot7Free R)) = -(a * G 5) := hgrad 5
      linear_combination -hg3 - hg4 - hg5 - h1
    exact mul_left_cancel₀ ha_ne (by linear_combination -h2)
  -- 8 & 9: Upper pivot derivative sum laws `(21.1)`
  have hα123 : aeval (upperLevel7 p q y) (pderiv 1 (pivot7Free R)) +
      aeval (upperLevel7 p q y) (pderiv 2 (pivot7Free R)) +
      aeval (upperLevel7 p q y) (pderiv 3 (pivot7Free R)) = 0 := by
    have h1 : aeval (![p, q, y, 0] : Fin 4 → L) (pderiv 1 (rename levelMap7 (pivot7Free R))) =
        aeval (upperLevel7 p q y) (pderiv 1 (pivot7Free R)) +
          aeval (upperLevel7 p q y) (pderiv 2 (pivot7Free R)) +
          aeval (upperLevel7 p q y) (pderiv 3 (pivot7Free R)) := by
      rw [pderiv_1_rename_levelMap7, map_add, map_add, aeval_rename, aeval_rename, aeval_rename, hcomp_up]
    rw [← h1, hfacP, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hlin1 : pderiv (1 : Fin 4) (X 2 - C κ * X 0 - C c : MvPolynomial (Fin 4) K) = 0 := by simp
    rw [hlin1, mul_zero, add_zero, map_mul, map_sub, map_sub, map_mul, aeval_X, aeval_X, aeval_C, aeval_C,
      show (![p, q, y, 0] : Fin 4 → L) 2 = y from rfl,
      show (![p, q, y, 0] : Fin 4 → L) 0 = p from rfl]
    simp [y]
  have hα0456 : aeval (upperLevel7 p q y) (pderiv 0 (pivot7Free R)) +
      algebraMap K L κ * (aeval (upperLevel7 p q y) (pderiv 4 (pivot7Free R)) +
        aeval (upperLevel7 p q y) (pderiv 5 (pivot7Free R)) +
        aeval (upperLevel7 p q y) (pderiv 6 (pivot7Free R))) = 0 := by
    have h0 : aeval (upperLevel7 p q y) (pderiv 0 (pivot7Free R)) =
        aeval (![p, q, y, 0] : Fin 4 → L) (pderiv 0 (rename levelMap7 (pivot7Free R))) := by
      rw [pderiv_0_rename_levelMap7, aeval_rename, hcomp_up]
    have h2 : aeval (upperLevel7 p q y) (pderiv 4 (pivot7Free R)) +
        aeval (upperLevel7 p q y) (pderiv 5 (pivot7Free R)) +
        aeval (upperLevel7 p q y) (pderiv 6 (pivot7Free R)) =
        aeval (![p, q, y, 0] : Fin 4 → L) (pderiv 2 (rename levelMap7 (pivot7Free R))) := by
      rw [pderiv_2_rename_levelMap7, map_add, map_add, aeval_rename, aeval_rename, aeval_rename, hcomp_up]
    rw [h0, h2, hfacP, Derivation.leibniz, Derivation.leibniz,
      pderiv_eq_zero_of_degreeOf_eq_zero hς_d0]
    have hp0 : pderiv (0 : Fin 4) (X 2 - C κ * X 0 - C c : MvPolynomial (Fin 4) K) = -C κ := by simp
    have hp2 : pderiv (2 : Fin 4) (X 2 - C κ * X 0 - C c : MvPolynomial (Fin 4) K) = 1 := by simp
    rw [hp0, hp2, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    simp only [map_add, map_mul, map_sub, map_neg, map_one, aeval_X, aeval_C, mul_zero, zero_add]
    rw [show (![p, q, y, 0] : Fin 4 → L) 2 = y from rfl,
      show (![p, q, y, 0] : Fin 4 → L) 0 = p from rfl]
    have hy0 : y - algebraMap K L κ * p - algebraMap K L c = 0 := by simp [y]
    rw [hy0]; ring
  exact ⟨ha_ne, hsol, hgrad, hup_zero, hα₀, hsum1, hsum2, hα123, hα0456⟩

/-- Abstract version of **§21.1** over any field extension `L / K`: if `G 3 + G 4 + G 5 = 0` and
nonzero level-two part forces `(G 0, G 1, G 2) ∈ {(κ,0,0), (0,κ,0), (0,0,κ)}`, then
`G 3 = 0 ∧ G 4 = 0 ∧ G 5 = 0`. -/
theorem level2_zero_of_prime_list_abstract [CharZero K]
    {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    {a₀ a₁ a₂ a₃ κL : L} {G : Fin 6 → L} (hκL : κL ≠ 0)
    (ha_ne : aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) ≠ 0)
    (hsol : aeval (lowerLevel7 a₀ a₁ a₂) (const7Free R) +
      a₃ * aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) = 0)
    (hgrad : ∀ k : Fin 6,
      aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (const7Free R)) +
        a₃ * aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (pivot7Free R)) =
        -(aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) * G k))
    (hup_zero : aeval (upperLevel7 a₁ a₂ a₃) (pivot7Free R) = 0)
    (hα₀ : aeval (upperLevel7 a₁ a₂ a₃) (pderiv 0 (pivot7Free R)) ≠ 0)
    (hsum2 : G 3 + G 4 + G 5 = 0)
    (hPrime99 : (G 3 ≠ 0 ∨ G 4 ≠ 0 ∨ G 5 ≠ 0) →
      (G 0 = κL ∧ G 1 = 0 ∧ G 2 = 0) ∨
      (G 0 = 0 ∧ G 1 = κL ∧ G 2 = 0) ∨
      (G 0 = 0 ∧ G 1 = 0 ∧ G 2 = κL)) :
    G 3 = 0 ∧ G 4 = 0 ∧ G 5 = 0 := by
  by_contra hnot
  have hne : G 3 ≠ 0 ∨ G 4 ≠ 0 ∨ G 5 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hnot hall
  rcases hPrime99 hne with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · have hgeq : G = ![κL, 0, 0, G 3, G 4, G 5] := by
      funext k; fin_cases k <;> simp [h0, h1, h2]
    rw [hgeq] at hgrad
    exact false_of_goodRule_jet21_1 hGood hsum2 hne ha_ne hsol hgrad hup_zero hα₀
  · have hgeq : G = ![0, κL, 0, G 3, G 4, G 5] := by
      funext k; fin_cases k <;> simp [h0, h1, h2]
    rw [hgeq] at hgrad
    exact false_of_goodRule_jet20_4 hGood hκL hne ha_ne hsol hgrad hup_zero hα₀
  · have hgeq : G = ![0, 0, κL, G 3, G 4, G 5] := by
      funext k; fin_cases k <;> simp [h0, h1, h2]
    rw [hgeq] at hgrad
    have hs2' : G 5 + G 4 + G 3 = 0 := by linear_combination hsum2
    have hne' : G 5 ≠ 0 ∨ G 4 ≠ 0 ∨ G 3 ≠ 0 := by
      rcases hne with h | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
    exact false_of_goodRule_jet21_1_rev (L := L) (κ := κL) (u := G 5) (w := G 4) (v := G 3)
      hGood hs2' hne' ha_ne hsol hgrad hup_zero hα₀

/-- **§21.1 exclusion of nonzero level-two gradients**:
for any affine-binary D1 `GoodRule R`, if the Theorem 99.5 D1 prime-list consequence holds
(nonzero level-two part forces `(G 0, G 1, G 2) ∈ {(κ,0,0), (0,κ,0), (0,0,κ)}`), then
`G 3 = 0 ∧ G 4 = 0 ∧ G 5 = 0` holds unconditionally! -/
theorem affine_binary_level2_zero_of_prime_list [CharZero K]
    {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    {κ c : K} (hκ : κ ≠ 0) (hL : levelPoly R ≠ 0)
    (hdvdR : (X 3 - C κ * X 1 - C c) ∣ levelPoly R)
    (hdvdL : (X 2 - C κ * X 0 - C c) ∣ levelPoly R)
    (hPrime99 :
      let L := LevelField K
      let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
      let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
      let y : L := algebraMap K L κ * p + algebraMap K L c
      let a : L := aeval (lowerLevel7 x p q) (pivot7Free R)
      let G : Fin 6 → L := fun k =>
        -(aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
          y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R))) / a
      (G 3 ≠ 0 ∨ G 4 ≠ 0 ∨ G 5 ≠ 0) →
        (G 0 = algebraMap K L κ ∧ G 1 = 0 ∧ G 2 = 0) ∨
        (G 0 = 0 ∧ G 1 = algebraMap K L κ ∧ G 2 = 0) ∨
        (G 0 = 0 ∧ G 1 = 0 ∧ G 2 = algebraMap K L κ)) :
    let L := LevelField K
    let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
    let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
    let y : L := algebraMap K L κ * p + algebraMap K L c
    let a : L := aeval (lowerLevel7 x p q) (pivot7Free R)
    let G : Fin 6 → L := fun k =>
      -(aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
        y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R))) / a
    G 3 = 0 ∧ G 4 = 0 ∧ G 5 = 0 := by
  intro L emb x p q y a G
  obtain ⟨ha_ne, hsol, hgrad, hup_zero, hα₀, _, hsum2, _, _⟩ :=
    affine_binary_generic_levelDatum hGood.1 hκ hL hdvdR hdvdL
  have hκL : algebraMap K L κ ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ (RingHom.injective (algebraMap K L))
      (mem_nonZeroDivisors_of_ne_zero hκ)
  exact level2_zero_of_prime_list_abstract hGood hκL ha_ne hsol hgrad hup_zero hα₀ hsum2 hPrime99

/-! ## Section 3: Unconditional nonbinary D1 generic level datum, `α₀ ≠ 0`, & §20 coverage -/

/-- Exact §20 Theorem 127.2 first-order row list (the 4 rows of §§20.1–20.4 and the 3 `Symmetry.gen 2`
mirrors) for a gradient `G : Fin 6 → L`. -/
def NonbinaryD1Thm127Row (G : Fin 6 → L) : Prop :=
  -- §20.1 and mirror
  (∃ a₂ a₃ v : L, a₂ ≠ 0 ∧ v ≠ 0 ∧ G = ![0, a₂, a₃, 0, 0, v]) ∨
  (∃ a₂ a₃ v : L, a₂ ≠ 0 ∧ v ≠ 0 ∧ G = ![a₃, a₂, 0, v, 0, 0]) ∨
  -- §20.2 and mirror
  (∃ r u z : L, r ≠ 0 ∧ u ≠ 0 ∧ G = ![0, 0, r, u, z, -z]) ∨
  (∃ r u z : L, r ≠ 0 ∧ u ≠ 0 ∧ G = ![r, 0, 0, -z, z, u]) ∨
  -- §20.3 and mirror
  (∃ r u v : L, r ≠ 0 ∧ (u ≠ 0 ∨ v ≠ 0) ∧ G = ![0, 0, r, 0, u, v]) ∨
  (∃ r u v : L, r ≠ 0 ∧ (u ≠ 0 ∨ v ≠ 0) ∧ G = ![r, 0, 0, v, u, 0]) ∨
  -- §20.4 (self-mirror)
  (∃ r u w v : L, r ≠ 0 ∧ (u ≠ 0 ∨ w ≠ 0 ∨ v ≠ 0) ∧ G = ![0, r, 0, u, w, v])

/-- Any `GoodRule R` with a generic level datum whose gradient satisfies `NonbinaryD1Thm127Row G`
and `α₀ = ∂₀ A(μ) ≠ 0` is impossible (discharges §§20.1–20.4 and all mirrors unconditionally). -/
theorem false_of_goodRule_nonbinaryD1Thm127Row [CharZero K]
    {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    {a₀ a₁ a₂ a₃ : L} {G : Fin 6 → L}
    (ha_ne : aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) ≠ 0)
    (hsol : aeval (lowerLevel7 a₀ a₁ a₂) (const7Free R) +
      a₃ * aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) = 0)
    (hgrad : ∀ k : Fin 6,
      aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (const7Free R)) +
        a₃ * aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (pivot7Free R)) =
        -(aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) * G k))
    (hup_zero : aeval (upperLevel7 a₁ a₂ a₃) (pivot7Free R) = 0)
    (hα₀ : aeval (upperLevel7 a₁ a₂ a₃) (pderiv 0 (pivot7Free R)) ≠ 0)
    (hrow : NonbinaryD1Thm127Row G) : False := by
  rcases hrow with
    ⟨b₂, b₃, v, hb₂, hv, rfl⟩ | ⟨b₂, b₃, v, hb₂, hv, rfl⟩ |
    ⟨r, u, z, _, hu, rfl⟩ | ⟨r, u, z, _, hu, rfl⟩ |
    ⟨r, u, v, hr, huv, rfl⟩ | ⟨r, u, v, hr, huv, rfl⟩ |
    ⟨r, u, w, v, hr, huv, rfl⟩
  · exact false_of_goodRule_jet20_1 hGood hb₂ hv ha_ne hsol hgrad hup_zero hα₀
  · exact false_of_goodRule_jet20_1_rev hGood hb₂ hv ha_ne hsol hgrad hup_zero hα₀
  · exact false_of_goodRule_jet20_2 hGood hu ha_ne hsol hgrad hup_zero hα₀
  · exact false_of_goodRule_jet20_2_rev hGood hu ha_ne hsol hgrad hup_zero hα₀
  · exact false_of_goodRule_jet20_3 hGood hr huv ha_ne hsol hgrad hup_zero hα₀
  · exact false_of_goodRule_jet20_3_rev hGood hr huv ha_ne hsol hgrad hup_zero hα₀
  · exact false_of_goodRule_jet20_4 hGood hr huv ha_ne hsol hgrad hup_zero hα₀

/-- For an irreducible `c₀ : MvPolynomial (Fin 3) K` with `c₀.degreeOf 0 = 1` and `c₀.degreeOf 2 = 1`,
write `c₀ = X 2 * c₀A + c₀B`. Over `L = FractionRing (MvPolynomial (Fin 3) K)` with `p = X 1, q = X 2`
and `y = -c₀B(p,q) / c₀A(p,q)`, any nonzero `P : MvPolynomial (Fin 2) K` satisfies `aeval ![q, y] P ≠ 0`. -/
theorem aeval_nonbinary_exit_ne_zero {c₀ : MvPolynomial (Fin 3) K}
    (hc₀ : Irreducible c₀) (hd0 : c₀.degreeOf 0 = 1) (hd2 : c₀.degreeOf 2 = 1)
    {P : MvPolynomial (Fin 2) K} (hP : P ≠ 0) :
    let L := LevelField K
    let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
    let p : L := emb (X 1); let q : L := emb (X 2)
    let c₀A : MvPolynomial (Fin 3) K := pderiv 2 c₀
    let c₀B : MvPolynomial (Fin 3) K := aeval (update (X : Fin 3 → MvPolynomial (Fin 3) K) 2 0) c₀
    let y : L := -(aeval (![p, q, 0] : Fin 3 → L) c₀B) / (aeval (![p, q, 0] : Fin 3 → L) c₀A)
    aeval (![q, y] : Fin 2 → L) P ≠ 0 := by
  intro L emb p q c₀A c₀B y
  obtain ⟨hdec, hA2, hB2⟩ := affine_decomp_var (2 : Fin 3) (le_of_eq hd2)
  change c₀ = X 2 * c₀A + c₀B at hdec
  change c₀A.degreeOf 2 = 0 at hA2
  change c₀B.degreeOf 2 = 0 at hB2
  have hA_ne : c₀A ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_add] at hdec
    rw [hdec] at hd2; omega
  have hemb_inj : Function.Injective emb := IsFractionRing.injective (MvPolynomial (Fin 3) K) L
  -- Helper: any nonzero `Q : MvPolynomial (Fin 3) K` with `Q.degreeOf 2 = 0` is nonzero at `![p, q, 0]`
  have heval_pq : ∀ (Q : MvPolynomial (Fin 3) K), Q.degreeOf 2 = 0 → Q ≠ 0 →
      aeval (![p, q, 0] : Fin 3 → L) Q ≠ 0 := by
    intro Q hQ2 hQne
    let shift : Fin 3 → MvPolynomial (Fin 3) K := ![X 1, X 2, 0]
    have hsh_eq : aeval (![p, q, 0] : Fin 3 → L) Q = emb (aeval shift Q) := by
      rw [← aeval_levelField_X, aeval_comp_aeval]
      congr 2; funext i; fin_cases i <;> simp [shift, emb, p, q] <;> rfl
    rw [hsh_eq]
    intro hz
    have hz' : aeval shift Q = 0 := hemb_inj (by rwa [map_zero])
    let back : Fin 3 → MvPolynomial (Fin 3) K := ![0, X 0, X 1]
    have hback : aeval back (aeval shift Q) = Q := by
      rw [aeval_comp_aeval]
      conv_rhs => rw [← aeval_update_zero_of_degreeOf_eq_zero hQ2]
      congr 2; funext i; fin_cases i <;> simp [shift, back]
    rw [hz', map_zero] at hback
    exact hQne hback.symm
  have hA_ev : aeval (![p, q, 0] : Fin 3 → L) c₀A ≠ 0 := heval_pq c₀A hA2 hA_ne
  intro hPz
  let P' : MvPolynomial (Fin 3) K := rename (![1, 2] : Fin 2 → Fin 3) P
  have hP'_ne : P' ≠ 0 := by
    intro h
    exact hP (rename_injective (![1, 2] : Fin 2 → Fin 3)
      (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all) (by simpa [P'] using h))
  have hP'_d0 : P'.degreeOf 0 = 0 := by
    have h0 : ∀ R : MvPolynomial (Fin 2) K, (rename (![1, 2] : Fin 2 → Fin 3) R).degreeOf 0 = 0 := by
      intro R
      induction R using MvPolynomial.induction_on with
      | C a => simp
      | add f g hf hg =>
        rw [map_add]
        exact Nat.eq_zero_of_le_zero (le_trans (degreeOf_add_le _ _ _) (max_le (le_of_eq hf) (le_of_eq hg)))
      | mul_X f k hf =>
        rw [map_mul]
        refine Nat.eq_zero_of_le_zero (le_trans (degreeOf_mul_le _ _ _) ?_)
        rw [hf, zero_add, rename_X, degreeOf_X]; fin_cases k <;> simp
    exact h0 P
  -- Polynomial division by `c₀ = X 2 * c₀A + c₀B` clearing powers of `c₀A`
  have hdiv : ∀ (R : MvPolynomial (Fin 3) K),
      ∃ (d : ℕ) (Q : MvPolynomial (Fin 3) K), Q.degreeOf 2 = 0 ∧ c₀ ∣ (c₀A ^ d * R - Q) := by
    intro R
    induction R using MvPolynomial.induction_on with
    | C a => exact ⟨0, C a, degreeOf_C _ _, by simp⟩
    | add f g hf hg =>
      obtain ⟨df, Qf, hQf0, hdf⟩ := hf
      obtain ⟨dg, Qg, hQg0, hdg⟩ := hg
      refine ⟨df + dg, c₀A ^ dg * Qf + c₀A ^ df * Qg, ?_, ?_⟩
      · refine Nat.eq_zero_of_le_zero (le_trans (degreeOf_add_le _ _ _) (max_le ?_ ?_))
        · refine le_trans (degreeOf_mul_le _ _ _) ?_
          rw [hQf0, add_zero]
          exact le_trans (degreeOf_pow_le _ _ _) (by rw [hA2]; simp)
        · refine le_trans (degreeOf_mul_le _ _ _) ?_
          rw [hQg0, add_zero]
          exact le_trans (degreeOf_pow_le _ _ _) (by rw [hA2]; simp)
      · have heq : c₀A ^ (df + dg) * (f + g) - (c₀A ^ dg * Qf + c₀A ^ df * Qg) =
            c₀A ^ dg * (c₀A ^ df * f - Qf) + c₀A ^ df * (c₀A ^ dg * g - Qg) := by ring
        rw [heq]
        exact dvd_add (dvd_mul_of_dvd_right hdf _) (dvd_mul_of_dvd_right hdg _)
    | mul_X f k hf =>
      obtain ⟨df, Qf, hQf0, hdf⟩ := hf
      by_cases hk2 : k = 2
      · subst hk2
        refine ⟨df + 1, -c₀B * Qf, ?_, ?_⟩
        · refine Nat.eq_zero_of_le_zero (le_trans (degreeOf_mul_le _ _ _) ?_)
          rw [degreeOf_neg, hB2, hQf0]
        · have heq : c₀A ^ (df + 1) * (f * X 2) - (-c₀B * Qf) =
              (c₀A ^ df * f - Qf) * (X 2 * c₀A) + Qf * (X 2 * c₀A + c₀B) := by ring
          rw [heq, ← hdec]
          exact dvd_add (dvd_mul_of_dvd_left hdf _) (dvd_mul_left _ _)
      · refine ⟨df, Qf * X k, ?_, ?_⟩
        · refine Nat.eq_zero_of_le_zero (le_trans (degreeOf_mul_le _ _ _) ?_)
          rw [hQf0, zero_add, degreeOf_X]; simp [Ne.symm hk2]
        · have heq : c₀A ^ df * (f * X k) - Qf * X k = (c₀A ^ df * f - Qf) * X k := by ring
          rw [heq]
          exact dvd_mul_of_dvd_left hdf _
  obtain ⟨d, Q, hQ2, hc₀_dvd⟩ := hdiv P'
  have hc₀_zero : aeval (![p, q, y] : Fin 3 → L) c₀ = 0 := by
    rw [hdec, map_add, map_mul, aeval_X,
      aeval_eq_of_degreeOf_eq_zero hA2 (f := ![p, q, y]) (g := ![p, q, 0]) (fun j hj => by fin_cases j <;> simp_all),
      aeval_eq_of_degreeOf_eq_zero hB2 (f := ![p, q, y]) (g := ![p, q, 0]) (fun j hj => by fin_cases j <;> simp_all),
      show (![p, q, y] : Fin 3 → L) 2 = y from rfl]
    dsimp only [y]
    rw [div_mul_cancel₀ _ hA_ev]; ring
  have hQ_zero : Q = 0 := by
    by_contra hQne
    have hQev : aeval (![p, q, 0] : Fin 3 → L) Q ≠ 0 := heval_pq Q hQ2 hQne
    have hQ_same : aeval (![p, q, y] : Fin 3 → L) Q = aeval (![p, q, 0] : Fin 3 → L) Q :=
      aeval_eq_of_degreeOf_eq_zero hQ2 (fun j hj => by fin_cases j <;> simp_all)
    obtain ⟨M, hM⟩ := hc₀_dvd
    have hev := congrArg (aeval (![p, q, y] : Fin 3 → L)) hM
    have hP'_ev : aeval (![p, q, y] : Fin 3 → L) P' = 0 := by
      rw [aeval_rename]
      have hvec : (![p, q, y] : Fin 3 → L) ∘ ![1, 2] = ![q, y] := by funext i; fin_cases i <;> rfl
      rw [hvec]; exact hPz
    simp only [map_sub, map_mul, map_pow, hP'_ev, mul_zero, zero_sub, hc₀_zero, zero_mul] at hev
    rw [hQ_same] at hev
    exact hQev (neg_eq_zero.mp hev)
  rw [hQ_zero, sub_zero] at hc₀_dvd
  have hc₀_prime : Prime c₀ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hc₀
  have hnot_dvd_A : ¬ (c₀ ∣ c₀A) := by
    intro ⟨M, hM⟩
    have hM_ne : M ≠ 0 := by intro h; rw [h, mul_zero] at hM; exact hA_ne hM
    have hmul := degreeOf_mul_eq (n := (2 : Fin 3)) hc₀.ne_zero hM_ne
    rw [← hM, hA2, hd2] at hmul; omega
  have hc₀_dvd_P' : c₀ ∣ P' := by
    rcases hc₀_prime.dvd_or_dvd hc₀_dvd with hpow | hP'd
    · exact absurd (hc₀_prime.dvd_of_dvd_pow hpow) hnot_dvd_A
    · exact hP'd
  obtain ⟨M, hM⟩ := hc₀_dvd_P'
  have hM_ne : M ≠ 0 := by intro h; rw [h, mul_zero] at hM; exact hP'_ne hM
  have hmul := degreeOf_mul_eq (n := (0 : Fin 3)) hc₀.ne_zero hM_ne
  rw [← hM, hP'_d0, hd0] at hmul; omega

/-- Unconditional generic level datum and `α₀ = ∂₀ A(μ) ≠ 0` for nonbinary D1 rules
(`levelPoly R = rename embLeft S₀ * rename embMid ς₂ * rename embRight c₀` with `Associated S₀ c₀`,
`c₀.degreeOf 0 = 1`, `c₀.degreeOf 2 = 1`, `ς₂ ≠ 0`). -/
theorem nonbinary_d1_generic_levelDatum {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {S₀ c₀ : MvPolynomial (Fin 3) K} {ς₂ : MvPolynomial (Fin 2) K}
    (hfac : levelPoly R = rename embLeft S₀ * rename embMid ς₂ * rename embRight c₀)
    (hS₀ : Irreducible S₀) (hS₀_d0 : S₀.degreeOf 0 = 1)
    (hc₀ : Irreducible c₀) (hc₀_d0 : c₀.degreeOf 0 = 1) (hc₀_d2 : c₀.degreeOf 2 = 1)
    (hς₂_ne : ς₂ ≠ 0) (hassoc : Associated S₀ c₀) :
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
    a ≠ 0 ∧
    aeval (lowerLevel7 x p q) (const7Free R) + y * a = 0 ∧
    (∀ k : Fin 6,
      aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
        y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R)) = -(a * G k)) ∧
    aeval (upperLevel7 p q y) (pivot7Free R) = 0 ∧
    aeval (upperLevel7 p q y) (pderiv 0 (pivot7Free R)) ≠ 0 := by
  intro L emb x p q c₀A c₀B y a G
  obtain ⟨hdec, hA2, hB2⟩ := affine_decomp_var (2 : Fin 3) (le_of_eq hc₀_d2)
  change c₀ = X 2 * c₀A + c₀B at hdec
  change c₀A.degreeOf 2 = 0 at hA2
  change c₀B.degreeOf 2 = 0 at hB2
  have hA_ne : c₀A ≠ 0 := by intro h; rw [h, mul_zero, zero_add] at hdec; rw [hdec] at hc₀_d2; omega
  have hemb_inj : Function.Injective emb := IsFractionRing.injective (MvPolynomial (Fin 3) K) L
  have hcomp_low : (![x, p, q, y] : Fin 4 → L) ∘ levelMap7 = lowerLevel7 x p q := by
    funext i; fin_cases i <;> rfl
  have hcomp_up : (![p, q, y, 0] : Fin 4 → L) ∘ levelMap7 = upperLevel7 p q y := by
    funext i; fin_cases i <;> rfl
  have hpiv_fac : rename levelMap7 (pivot7Free R) =
      rename embLeft S₀ * rename embMid ς₂ * rename embRight c₀A := by
    rw [← pderiv_3_levelPoly hR, hfac]
    have hpd3_L : pderiv (3 : Fin 4) (rename embLeft S₀) = 0 := by
      rw [pderiv_rename_fin]; exact Finset.sum_eq_zero fun i _ => by fin_cases i <;> simp [embLeft]
    have hpd3_M : pderiv (3 : Fin 4) (rename embMid ς₂) = 0 := by
      rw [pderiv_rename_fin]; exact Finset.sum_eq_zero fun i _ => by fin_cases i <;> simp [embMid]
    have hpd3_R : pderiv (3 : Fin 4) (rename embRight c₀) = rename embRight c₀A := by
      rw [pderiv_rename_fin]
      rw [Finset.sum_eq_single (2 : Fin 3)]
      · simp [embRight, c₀A]
      · intro i _ hi; fin_cases i <;> simp [embRight] at hi ⊢
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [Derivation.leibniz, hpd3_L, hpd3_M, hpd3_R, smul_eq_mul, mul_zero, zero_mul,
      add_zero, zero_add]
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
    refine heval_xpq _ ?_
    intro h
    exact hQ2_ne (rename_injective (![1, 2] : Fin 2 → Fin 3)
      (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all) (by simpa using h))
  have heval_pq2 : ∀ (Q : MvPolynomial (Fin 2) K), Q ≠ 0 → aeval (![p, q] : Fin 2 → L) Q ≠ 0 := by
    intro Q hQne
    have hren : aeval (![p, q] : Fin 2 → L) Q =
        aeval (![x, p, q] : Fin 3 → L) (rename (![1, 2] : Fin 2 → Fin 3) Q) := by
      rw [aeval_rename]; congr 2; funext i; fin_cases i <;> rfl
    rw [hren]
    refine heval_xpq _ ?_
    intro h
    exact hQne (rename_injective (![1, 2] : Fin 2 → Fin 3)
      (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all) (by simpa using h))
  have hA_ev : aeval (![p, q, 0] : Fin 3 → L) c₀A ≠ 0 := heval_pq c₀A hA2 hA_ne
  -- 1. `a ≠ 0`
  have ha_ne : a ≠ 0 := by
    have ha_eq : a = aeval (![x, p, q, y] : Fin 4 → L) (rename levelMap7 (pivot7Free R)) := by
      rw [aeval_rename, hcomp_low]
    rw [ha_eq, hpiv_fac, map_mul, map_mul, aeval_rename, aeval_rename, aeval_rename]
    have hL_vec : (![x, p, q, y] : Fin 4 → L) ∘ embLeft = ![x, p, q] := by funext i; fin_cases i <;> rfl
    have hM_vec : (![x, p, q, y] : Fin 4 → L) ∘ embMid = ![p, q] := by funext i; fin_cases i <;> rfl
    have hR_vec : (![x, p, q, y] : Fin 4 → L) ∘ embRight = ![p, q, y] := by funext i; fin_cases i <;> rfl
    rw [hL_vec, hM_vec, hR_vec,
      aeval_eq_of_degreeOf_eq_zero hA2 (f := ![p, q, y]) (g := ![p, q, 0]) (fun j hj => by fin_cases j <;> simp_all)]
    exact mul_ne_zero (mul_ne_zero (heval_xpq S₀ hS₀.ne_zero) (heval_pq2 ς₂ hς₂_ne)) hA_ev
  -- `c₀(p, q, y) = 0`
  have hc₀_zero : aeval (![p, q, y] : Fin 3 → L) c₀ = 0 := by
    rw [hdec, map_add, map_mul, aeval_X,
      aeval_eq_of_degreeOf_eq_zero hA2 (f := ![p, q, y]) (g := ![p, q, 0]) (fun j hj => by fin_cases j <;> simp_all),
      aeval_eq_of_degreeOf_eq_zero hB2 (f := ![p, q, y]) (g := ![p, q, 0]) (fun j hj => by fin_cases j <;> simp_all),
      show (![p, q, y] : Fin 3 → L) 2 = y from rfl]
    dsimp only [y]
    rw [div_mul_cancel₀ _ hA_ev]; ring
  -- 2. `hsol`
  have hsol : aeval (lowerLevel7 x p q) (const7Free R) + y * a = 0 := by
    have h1 := congrArg (aeval (![x, p, q, y] : Fin 4 → L)) (levelPoly_eq_X3_mul_add hR)
    rw [hfac] at h1
    simp only [map_mul, map_add, aeval_X, aeval_rename, hcomp_low] at h1
    rw [show (![x, p, q, y] : Fin 4 → L) 3 = y from rfl] at h1
    have hR_vec : (![x, p, q, y] : Fin 4 → L) ∘ embRight = ![p, q, y] := by funext i; fin_cases i <;> rfl
    rw [hR_vec, hc₀_zero, mul_zero] at h1
    linear_combination -h1
  -- 3. `hgrad`
  have hgrad : ∀ k : Fin 6,
      aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
        y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R)) = -(a * G k) := fun k => by
    dsimp only [G]; rw [mul_div_cancel₀ _ ha_ne]; ring
  -- 4. `hup_zero`
  obtain ⟨uS, huS⟩ := hassoc
  have hup_zero : aeval (upperLevel7 p q y) (pivot7Free R) = 0 := by
    have h1 : aeval (upperLevel7 p q y) (pivot7Free R) =
        aeval (![p, q, y, 0] : Fin 4 → L) (rename levelMap7 (pivot7Free R)) := by
      rw [aeval_rename, hcomp_up]
    rw [h1, hpiv_fac, map_mul, map_mul, aeval_rename]
    have hL_vec : (![p, q, y, 0] : Fin 4 → L) ∘ embLeft = ![p, q, y] := by funext i; fin_cases i <;> rfl
    rw [hL_vec]
    have hS_eq : S₀ = c₀ * (uS⁻¹ : (MvPolynomial (Fin 3) K)ˣ) := by
      rw [← huS, mul_assoc, Units.mul_inv, mul_one]
    rw [hS_eq, map_mul, hc₀_zero, zero_mul, zero_mul, zero_mul]
  -- 5. `hα₀`
  have hα₀ : aeval (upperLevel7 p q y) (pderiv 0 (pivot7Free R)) ≠ 0 := by
    have h1 : aeval (upperLevel7 p q y) (pderiv 0 (pivot7Free R)) =
        aeval (![p, q, y, 0] : Fin 4 → L) (pderiv 0 (rename levelMap7 (pivot7Free R))) := by
      rw [pderiv_0_rename_levelMap7, aeval_rename, hcomp_up]
    rw [h1, hpiv_fac]
    have hpd0_L : pderiv (0 : Fin 4) (rename embLeft S₀) = rename embLeft (pderiv 0 S₀) := by
      rw [pderiv_rename_fin]
      rw [Finset.sum_eq_single (0 : Fin 3)]
      · simp [embLeft]
      · intro i _ hi; fin_cases i <;> simp [embLeft] at hi ⊢
      · intro h; exact absurd (Finset.mem_univ _) h
    have hpd0_M : pderiv (0 : Fin 4) (rename embMid ς₂) = 0 := by
      rw [pderiv_rename_fin]; exact Finset.sum_eq_zero fun i _ => by fin_cases i <;> simp [embMid]
    have hpd0_R : pderiv (0 : Fin 4) (rename embRight c₀A) = 0 := by
      rw [pderiv_rename_fin]; exact Finset.sum_eq_zero fun i _ => by fin_cases i <;> simp [embRight]
    simp only [Derivation.leibniz, hpd0_L, hpd0_M, hpd0_R, smul_eq_mul, mul_zero, zero_mul,
      add_zero, zero_add, map_mul, aeval_rename]
    have hL_vec : (![p, q, y, 0] : Fin 4 → L) ∘ embLeft = ![p, q, y] := by funext i; fin_cases i <;> rfl
    have hM_vec : (![p, q, y, 0] : Fin 4 → L) ∘ embMid = ![q, y] := by funext i; fin_cases i <;> rfl
    have hR_vec : (![p, q, y, 0] : Fin 4 → L) ∘ embRight = ![q, y, 0] := by funext i; fin_cases i <;> rfl
    rw [hL_vec, hM_vec, hR_vec]
    have hS0_ne : pderiv 0 S₀ ≠ 0 := by
      intro hz
      have hdecS := (affine_decomp_var (0 : Fin 3) (le_of_eq hS₀_d0)).1
      rw [hz, mul_zero, zero_add] at hdecS
      have hd0S := (affine_decomp_var (0 : Fin 3) (le_of_eq hS₀_d0)).2.2
      rw [← hdecS] at hd0S; omega
    have hS0_d0 : (pderiv 0 S₀).degreeOf 0 = 0 := (affine_decomp_var (0 : Fin 3) (le_of_eq hS₀_d0)).2.1
    let S0_2 : MvPolynomial (Fin 2) K := aeval (![0, X 0, X 1] : Fin 3 → MvPolynomial (Fin 2) K) (pderiv 0 S₀)
    have hS0_eq : pderiv 0 S₀ = rename (![1, 2] : Fin 2 → Fin 3) S0_2 := by
      rw [rename_eq_aeval_X, aeval_comp_aeval]
      conv_lhs => rw [← aeval_update_zero_of_degreeOf_eq_zero hS0_d0]
      congr 2; funext i; fin_cases i <;> simp
    have hS0_2_ne : S0_2 ≠ 0 := by intro h; rw [h, map_zero] at hS0_eq; exact hS0_ne hS0_eq
    have hf1 : aeval (![p, q, y] : Fin 3 → L) (pderiv 0 S₀) ≠ 0 := by
      rw [hS0_eq, aeval_rename]
      have hv : (![p, q, y] : Fin 3 → L) ∘ ![1, 2] = ![q, y] := by funext i; fin_cases i <;> rfl
      rw [hv]
      exact aeval_nonbinary_exit_ne_zero hc₀ hc₀_d0 hc₀_d2 hS0_2_ne
    have hf2 : aeval (![q, y] : Fin 2 → L) ς₂ ≠ 0 :=
      aeval_nonbinary_exit_ne_zero hc₀ hc₀_d0 hc₀_d2 hς₂_ne
    let c₀A_2 : MvPolynomial (Fin 2) K := aeval (![X 0, X 1, 0] : Fin 3 → MvPolynomial (Fin 2) K) c₀A
    have hc₀A_eq : c₀A = rename (![0, 1] : Fin 2 → Fin 3) c₀A_2 := by
      rw [rename_eq_aeval_X, aeval_comp_aeval]
      conv_lhs => rw [← aeval_update_zero_of_degreeOf_eq_zero hA2]
      congr 2; funext i; fin_cases i <;> simp
    have hc₀A_2_ne : c₀A_2 ≠ 0 := by intro h; rw [h, map_zero] at hc₀A_eq; exact hA_ne hc₀A_eq
    have hf3 : aeval (![q, y, 0] : Fin 3 → L) c₀A ≠ 0 := by
      rw [hc₀A_eq, aeval_rename]
      have hv : (![q, y, 0] : Fin 3 → L) ∘ ![0, 1] = ![q, y] := by funext i; fin_cases i <;> rfl
      rw [hv]
      exact aeval_nonbinary_exit_ne_zero hc₀ hc₀_d0 hc₀_d2 hc₀A_2_ne
    exact mul_ne_zero hf3 (mul_ne_zero hf2 hf1)
  exact ⟨ha_ne, hsol, hgrad, hup_zero, hα₀⟩

/-- **Reduction of `D1NonbinaryExitExcluded` to the exact Theorem 127.2 first-order row list**:
if the generic lower level gradient of every nonbinary D1 `GoodRule` lies in `NonbinaryD1Thm127Row`,
then `D1NonbinaryExitExcluded K` holds! -/
theorem d1NonbinaryExitExcluded_of_thm127_2 [CharZero K]
    (hThm127 : ∀ (R : MvPolynomial (Fin 8) K) (S₀ c₀ : MvPolynomial (Fin 3) K) (ς₂ : MvPolynomial (Fin 2) K),
      GoodRule R → SplitLevel R →
      ¬ LevelDatumReg R → ¬ LevelDatumReg (revPoly R) →
      levelPoly R = rename embLeft S₀ * rename embMid ς₂ * rename embRight c₀ →
      Irreducible S₀ → S₀.degreeOf 0 = 1 →
      Irreducible c₀ → c₀.degreeOf 0 = 1 → 1 ≤ c₀.degreeOf 1 → c₀.degreeOf 1 ≤ 2 → c₀.degreeOf 2 = 1 →
      ς₂ ≠ 0 → Associated S₀ c₀ →
      ς₂.degreeOf 0 + c₀.degreeOf 1 ≤ 2 → ς₂.degreeOf 1 + c₀.degreeOf 1 ≤ 2 →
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
      NonbinaryD1Thm127Row G) :
    D1NonbinaryExitExcluded K := by
  intro R S₀ c₀ ς₂ hGood hsp hnR hnRev hfac hS₀ hS₀_d0 hc₀ hc₀_d0 hc₀_d1_ge hc₀_d1_le hc₀_d2
    hς₂_ne hassoc hς0 hς1
  obtain ⟨ha_ne, hsol, hgrad, hup_zero, hα₀⟩ :=
    nonbinary_d1_generic_levelDatum hGood.1 hfac hS₀ hS₀_d0 hc₀ hc₀_d0 hc₀_d2 hς₂_ne hassoc
  have hrow := hThm127 R S₀ c₀ ς₂ hGood hsp hnR hnRev hfac hS₀ hS₀_d0 hc₀ hc₀_d0 hc₀_d1_ge hc₀_d1_le
    hc₀_d2 hς₂_ne hassoc hς0 hς1
  exact false_of_goodRule_nonbinaryD1Thm127Row hGood ha_ne hsol hgrad hup_zero hα₀ hrow

end

end IntegrableSystems.CubeType.O2ResidualD1Reduction
