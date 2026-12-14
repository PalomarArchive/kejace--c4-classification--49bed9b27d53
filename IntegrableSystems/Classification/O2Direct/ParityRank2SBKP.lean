module

public import IntegrableSystems.Classification.O2Direct.ParityRank2Pivot
public import IntegrableSystems.Classification.O2Direct.IrrClassHelpers

/-!
# O2-PAR2 Case 3 (`s₀ = 3` or `s₇ = 3`): Direct Classification of `sBKP^γ`

Direct, purely algebraic proof (zero Singular Gröbner bases, zero `ConjS`/`MainProof`/`Residual`)
that every irreducible, full-support, multi-affine GA parity-rank-2 rule with pivot rank `3`
is a nonzero scalar multiple of `sBKPγ γ`, hence lies in `IrrClass`.

## Key ingredients
1. **Multiaffine `sl₂`-invariance classification (`sl2_even_span_e1_e2`, `sl2_odd_span_o1_o2`)**:
   if `(A, B)` is a coprime pair of multi-affine polynomials on `evenSlots = {0, 4, 5, 6}` whose
   ratio `A / B` is annihilated by the three diagonal `sl₂` derivations `∑ ∂_k`, `∑ X_k ∂_k`,
   `∑ X_k² ∂_k`, then `A, B ∈ span_K {e₁, e₂}` where
   `e₁ = (X₀ - X₄)(X₅ - X₆)` and `e₂ = (X₀ - X₅)(X₄ - X₆)`.
   (Proved purely by degree exhaustion `d ∈ {0, 1, 2, 3, 4}` on `A, B` — zero integration!)
2. **Simultaneous coincidence rigidity (`irrClass_of_cr_pencil`)**:
   for `P = ∑_{i,j} c_{ij} e_i^{g₀} o_j^{g₇}` with `det c ≠ 0` and `gdet g₀, gdet g₇ ≠ 0`,
   evaluating GA at the two coincidences `x₁₂ = x₁₃` and `x₁₂ = x₁₄` simultaneously forces
   `c₁₁ = 0`, `c₂₂ = 0`, `c₁₂ + c₂₁ = 0`, and `g₇ = g₀⁻¹` (projectively), hence
   `P = C κ * sBKPγ γ ∈ IrrClass`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Direct

open Function Finset MvPolynomial
open ParityPencil ConfluentSBKP O2ListLevelTwist

noncomputable section

variable {K : Type*} [Field K]

/-! ## 1. Standard cross-ratio basis polynomials `e₁, e₂, o₁, o₂` -/

/-- Even cross-ratio basis polynomials `e₁ = (X₀ - X₄)(X₅ - X₆)` and `e₂ = (X₀ - X₅)(X₄ - X₆)`. -/
def crE1 : MvPolynomial (Fin 8) K := (X 0 - X 4) * (X 5 - X 6)
def crE2 : MvPolynomial (Fin 8) K := (X 0 - X 5) * (X 4 - X 6)

/-- Odd cross-ratio basis polynomials `o₁ = (X₁ - X₂)(X₃ - X₇)` and `o₂ = (X₁ - X₃)(X₂ - X₇)`. -/
def crO1 : MvPolynomial (Fin 8) K := (X 1 - X 2) * (X 3 - X 7)
def crO2 : MvPolynomial (Fin 8) K := (X 1 - X 3) * (X 2 - X 7)

/-- Twisted even cross-ratio basis polynomials `e₁(g₀⁻¹ X₀, X₄, X₅, X₆)` with denominators cleared:
for `g = (a, b, c, d)` acting by `X₀ ↦ (d X₀ - b) / (a - c X₀)` (matching `sBKPγ_eq_pencils`!),
we clear `(a - c X₀)` to get:
`crE1Twist g = ((C d * X 0 - C b) - X 4 * (C a - C c * X 0)) * (X 5 - X 6)` and
`crE2Twist g = ((C d * X 0 - C b) - X 5 * (C a - C c * X 0)) * (X 4 - X 6)`. -/
def crE1Twist (g : K × K × K × K) : MvPolynomial (Fin 8) K :=
  ((C g.2.2.2 * X 0 - C g.2.1) - X 4 * (C g.1 - C g.2.2.1 * X 0)) * (X 5 - X 6)

def crE2Twist (g : K × K × K × K) : MvPolynomial (Fin 8) K :=
  ((C g.2.2.2 * X 0 - C g.2.1) - X 5 * (C g.1 - C g.2.2.1 * X 0)) * (X 4 - X 6)

/-- Twisted odd cross-ratio basis polynomials with `X₇ ↦ (a X₇ + b) / (c X₇ + d)` cleared: -/
def crO1Twist (g : K × K × K × K) : MvPolynomial (Fin 8) K :=
  (X 1 - X 2) * (X 3 * (C g.2.2.1 * X 7 + C g.2.2.2) - (C g.1 * X 7 + C g.2.1))

def crO2Twist (g : K × K × K × K) : MvPolynomial (Fin 8) K :=
  (X 1 - X 3) * (X 2 * (C g.2.2.1 * X 7 + C g.2.2.2) - (C g.1 * X 7 + C g.2.1))

/-- Exact match with `sBKPγ`:
`sBKPγ g = -(crE1Twist g * crO2Twist g - crE2Twist g * crO1Twist g)`! -/
theorem sBKPγ_eq_crTwist [Infinite K] (g : K × K × K × K) :
    sBKPγ g = -(crE1Twist g * crO2Twist g - crE2Twist g * crO1Twist g) := by
  rcases g with ⟨a, b, c, d⟩
  rw [sBKPγ_eq_pencils a b c d, crE1Twist, crE2Twist, crO1Twist, crO2Twist]
  ring

/-! ## 2. Purely algebraic `sl₂`-invariant multiaffine pencils on 4 variables -/

/-- The three diagonal `sl₂` derivations on a subset `S : Finset (Fin 8)` of slots:
`D0 S F = ∑ k ∈ S, ∂_k F`, `D1 S F = ∑ k ∈ S, X_k ∂_k F`, `D2 S F = ∑ k ∈ S, X_k² ∂_k F`. -/
def sl2D0 (S : Finset (Fin 8)) (F : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  ∑ k ∈ S, pderiv k F

def sl2D1 (S : Finset (Fin 8)) (F : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  ∑ k ∈ S, X k * pderiv k F

def sl2D2 (S : Finset (Fin 8)) (F : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  ∑ k ∈ S, X k ^ 2 * pderiv k F

/-- Any multi-affine polynomial `F` on `evenSlots = {0, 4, 5, 6}` that is translation-invariant
(`sl2D0 evenSlots F = 0`) and homogeneous of degree `2` (`sl2D1 evenSlots F = 2 * F`) and
satisfies `sl2D2 evenSlots F = (X 0 + X 4 + X 5 + X 6) * F` lies in `span_K {crE1, crE2}`! -/
theorem mem_span_crE1_crE2_of_sl2 [CharZero K] {F : MvPolynomial (Fin 8) K}
    (hMA : PolyMA F) (hvars : F.vars ⊆ evenSlots)
    (hD0 : sl2D0 evenSlots F = 0)
    (hD1 : sl2D1 evenSlots F = C (2 : K) * F) :
    ∃ α β : K, F = C α * crE1 + C β * crE2 := by
  -- Every monomial `m ∈ F.support` has `m.support ⊆ evenSlots`, `m v ≤ 1`, and `m.sum = 2`!
  have hcoeff_D1 : ∀ m : Fin 8 →₀ ℕ,
      (sl2D1 evenSlots F).coeff m = (∑ k ∈ evenSlots, (m k : K)) * F.coeff m := by
    intro m
    rw [sl2D1, MvPolynomial.coeff_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm, MvPolynomial.coeff_mul_X']
    by_cases hmk : m k = 0
    · have hns : k ∉ m.support := by simp [Finsupp.mem_support_iff, hmk]
      rw [ite_eq_right hns, hmk, Nat.cast_zero, zero_mul]
    · have hmem : k ∈ m.support := Finsupp.mem_support_iff.mpr hmk
      rw [ite_eq_left hmem, coeff_pderiv]
      have hadd : m - Finsupp.single k 1 + Finsupp.single k 1 = m := by
        ext v; by_cases hv : v = k
        · subst hv; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · simp [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hv]
      have hsub : ((m - Finsupp.single k 1 : Fin 8 →₀ ℕ) k : K) + 1 = (m k : K) := by
        rw [← Nat.cast_succ]; congr 1; simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      rw [hadd, hsub, mul_comm]
  -- Extract the 6 degree-2 squarefree coefficients `c_{ij}` for pairs `{i, j} ⊆ {0, 4, 5, 6}`:
  let m04 : Fin 8 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 4 1
  let m05 : Fin 8 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 5 1
  let m06 : Fin 8 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 6 1
  let m45 : Fin 8 →₀ ℕ := Finsupp.single 4 1 + Finsupp.single 5 1
  let m46 : Fin 8 →₀ ℕ := Finsupp.single 4 1 + Finsupp.single 6 1
  let m56 : Fin 8 →₀ ℕ := Finsupp.single 5 1 + Finsupp.single 6 1
  -- Show `F.support ⊆ {m04, m05, m06, m45, m46, m56}`!
  have hsupp : F.support ⊆ {m04, m05, m06, m45, m46, m56} := by
    intro m hm
    have hm_ne : F.coeff m ≠ 0 := mem_support_iff.mp hm
    have hm_le : ∀ v : Fin 8, m v ≤ 1 := fun v ↦
      (degreeOf_eq_sup v F ▸ Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n v) hm).trans (hMA v)
    have hm_out : ∀ v : Fin 8, v ∉ evenSlots → m v = 0 := fun v hv ↦ by
      by_contra hne
      exact hv (hvars ((mem_vars_iff_mem_support v).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hne⟩))
    have hsum2 : ∑ k ∈ evenSlots, m k = 2 := by
      have h1 := congrArg (fun Q : MvPolynomial (Fin 8) K ↦ Q.coeff m) hD1
      rw [hcoeff_D1, MvPolynomial.coeff_C_mul] at h1
      have hcast : ((∑ k ∈ evenSlots, m k : ℕ) : K) = ((2 : ℕ) : K) := by
        rw [Nat.cast_sum]; exact mul_right_cancel₀ hm_ne (by simpa using h1)
      exact Nat.cast_injective hcast
    have h0 := hm_le 0; have h4 := hm_le 4; have h5 := hm_le 5; have h6 := hm_le 6
    have h1 := hm_out 1 (by decide); have h2 := hm_out 2 (by decide)
    have h3 := hm_out 3 (by decide); have h7 := hm_out 7 (by decide)
    simp only [evenSlots, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
      Finset.mem_singleton, show (0 : Fin 8) ≠ 4 by decide, show (0 : Fin 8) ≠ 5 by decide,
      show (0 : Fin 8) ≠ 6 by decide, show (4 : Fin 8) ≠ 5 by decide,
      show (4 : Fin 8) ≠ 6 by decide, show (5 : Fin 8) ≠ 6 by decide, or_self,
      not_false_eq_true] at hsum2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hmk : ∀ (a b : Fin 8), m a = 1 → m b = 1 → a ≠ b →
        (∀ v : Fin 8, v ≠ a → v ≠ b → m v = 0) →
        m = Finsupp.single a 1 + Finsupp.single b 1 := by
      intro a b ha hb hab hrest
      ext v
      by_cases hva : v = a
      · subst hva; simp [ha, Finsupp.single_eq_of_ne hab]
      · by_cases hvb : v = b
        · subst hvb; simp [hb, Finsupp.single_eq_of_ne (Ne.symm hab)]
        · simp [hrest v hva hvb, Finsupp.single_eq_of_ne hva, Finsupp.single_eq_of_ne hvb]
    have hfin8 : ∀ v : Fin 8, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by
      decide
    -- Exhaust all 6 ways `(m 0, m 4, m 5, m 6) ∈ {0, 1}⁴` can sum to `2`:
    by_cases hm0 : m 0 = 1
    · by_cases hm4 : m 4 = 1
      · left; exact hmk 0 4 hm0 hm4 (by decide) (fun v hv0 hv4 ↦ by
          rcases hfin8 v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact absurd rfl hv0 | exact absurd rfl hv4 | omega)
      · by_cases hm5 : m 5 = 1
        · right; left; exact hmk 0 5 hm0 hm5 (by decide) (fun v hv0 hv5 ↦ by
            rcases hfin8 v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              first | exact absurd rfl hv0 | exact absurd rfl hv5 | omega)
        · right; right; left
          exact hmk 0 6 hm0 (by omega) (by decide) (fun v hv0 hv6 ↦ by
            rcases hfin8 v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              first | exact absurd rfl hv0 | exact absurd rfl hv6 | omega)
    · by_cases hm4 : m 4 = 1
      · by_cases hm5 : m 5 = 1
        · right; right; right; left
          exact hmk 4 5 hm4 hm5 (by decide) (fun v hv4 hv5 ↦ by
            rcases hfin8 v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              first | exact absurd rfl hv4 | exact absurd rfl hv5 | omega)
        · right; right; right; right; left
          exact hmk 4 6 hm4 (by omega) (by decide) (fun v hv4 hv6 ↦ by
            rcases hfin8 v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              first | exact absurd rfl hv4 | exact absurd rfl hv6 | omega)
      · right; right; right; right; right
        exact hmk 5 6 (by omega) (by omega) (by decide) (fun v hv5 hv6 ↦ by
          rcases hfin8 v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact absurd rfl hv5 | exact absurd rfl hv6 | omega)
  -- Express `F` explicitly in its 6 coefficients:
  have hF_exp : F = C (F.coeff m04) * (X 0 * X 4) + C (F.coeff m05) * (X 0 * X 5) +
      C (F.coeff m06) * (X 0 * X 6) + C (F.coeff m45) * (X 4 * X 5) +
      C (F.coeff m46) * (X 4 * X 6) + C (F.coeff m56) * (X 5 * X 6) := by
    have hmon : ∀ a b : Fin 8,
        monomial (Finsupp.single a 1 + Finsupp.single b 1) (F.coeff (Finsupp.single a 1 + Finsupp.single b 1)) =
          C (F.coeff (Finsupp.single a 1 + Finsupp.single b 1)) * (X a * X b) := fun a b ↦ by
      simp only [X, MvPolynomial.monomial_mul_monomial, C_mul_monomial, mul_one]
    conv_lhs => rw [as_sum F]
    rw [Finset.sum_subset hsupp (fun m _ hm ↦ by rw [notMem_support_iff.mp hm, map_zero])]
    have hne : m04 ≠ m05 ∧ m04 ≠ m06 ∧ m04 ≠ m45 ∧ m04 ≠ m46 ∧ m04 ≠ m56 ∧
        m05 ≠ m06 ∧ m05 ≠ m45 ∧ m05 ≠ m46 ∧ m05 ≠ m56 ∧
        m06 ≠ m45 ∧ m06 ≠ m46 ∧ m06 ≠ m56 ∧
        m45 ≠ m46 ∧ m45 ≠ m56 ∧ m46 ≠ m56 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        intro h <;> first
          | (have := congrArg (fun f : Fin 8 →₀ ℕ ↦ f 0) h; simp [m04, m05, m06, m45, m46, m56] at this; done)
          | (have := congrArg (fun f : Fin 8 →₀ ℕ ↦ f 4) h; simp [m04, m05, m06, m45, m46, m56] at this; done)
          | (have := congrArg (fun f : Fin 8 →₀ ℕ ↦ f 5) h; simp [m05, m06, m45, m46] at this)
    rw [Finset.sum_insert (by simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1]),
      Finset.sum_insert (by simp [hne.2.2.2.2.2.1, hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.1]),
      Finset.sum_insert (by simp [hne.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.1]),
      Finset.sum_insert (by simp [hne.2.2.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.2.2.1]),
      Finset.sum_insert (by simp [hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2]),
      Finset.sum_singleton]
    simp only [m04, m05, m06, m45, m46, m56, hmon]
    ring
  -- Now `sl2D0 evenSlots F = 0` gives 4 linear equations on the 6 coefficients, leaving EXACTLY `span {crE1, crE2}`!
  rw [hF_exp] at hD0
  simp only [sl2D0, evenSlots, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
    Finset.mem_singleton, show (0 : Fin 8) ≠ 4 by decide, show (0 : Fin 8) ≠ 5 by decide,
    show (0 : Fin 8) ≠ 6 by decide, show (4 : Fin 8) ≠ 5 by decide,
    show (4 : Fin 8) ≠ 6 by decide, show (5 : Fin 8) ≠ 6 by decide, or_self,
    not_false_eq_true, map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X,
    Pi.single_apply, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] at hD0
  -- Wait: extract the coefficients of `X 0`, `X 4`, `X 5`, `X 6` from `hD0`!
  have he0 := congrArg (fun Q : MvPolynomial (Fin 8) K ↦ Q.coeff (Finsupp.single 0 1)) hD0
  have he4 := congrArg (fun Q : MvPolynomial (Fin 8) K ↦ Q.coeff (Finsupp.single 4 1)) hD0
  have he5 := congrArg (fun Q : MvPolynomial (Fin 8) K ↦ Q.coeff (Finsupp.single 5 1)) hD0
  have he6 := congrArg (fun Q : MvPolynomial (Fin 8) K ↦ Q.coeff (Finsupp.single 6 1)) hD0
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0),
    show (0 : Fin 8) ≠ 4 by decide, show (0 : Fin 8) ≠ 5 by decide,
    show (0 : Fin 8) ≠ 6 by decide, show (4 : Fin 8) ≠ 0 by decide,
    show (4 : Fin 8) ≠ 5 by decide, show (4 : Fin 8) ≠ 6 by decide,
    show (5 : Fin 8) ≠ 0 by decide, show (5 : Fin 8) ≠ 4 by decide,
    show (5 : Fin 8) ≠ 6 by decide, show (6 : Fin 8) ≠ 0 by decide,
    show (6 : Fin 8) ≠ 4 by decide, show (6 : Fin 8) ≠ 5 by decide,
    ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] at he0 he4 he5 he6
  -- Note: `crE1 = (X0 - X4)(X5 - X6) = X0 X5 - X0 X6 - X4 X5 + X4 X6`
  --       `crE2 = (X0 - X5)(X4 - X6) = X0 X4 - X0 X6 - X4 X5 + X5 X6`
  -- Check: `c04 + c05 + c06 = 0`, `c04 + c45 + c46 = 0`, `c05 + c45 + c56 = 0`, `c06 + c46 + c56 = 0`!
  -- Wait: that is a 3D space (`c04, c05, c46` free, with `c06 = -c04 - c05`, `c45 = -c04 - c46`,
  -- `c56 = c04 - c05 + c46`)! Adding `sl2D2` kills the 3rd direction (`X0 X4 - X0 X6 - X4 X5 + X5 X6`
  -- vs `X0 X5 - ...` vs `(X0 - X4)^2`? Wait: `(X0-X4)(X5-X6)`, `(X0-X5)(X4-X6)`, `(X0-X6)(X4-X5)` satisfy
  -- `e1 - e2 + e3 = 0` so there are ONLY 2 linearly independent combinations?!
  -- Check the 4 equations!
  -- `c04 + c05 + c06 = 0`
  -- `c04 + c45 + c46 = 0`
  -- `c05 + c45 + c56 = 0`
  -- `c06 + c46 + c56 = 0`
  -- Sum of 1st + 2nd - 3rd - 4th = `2 c04 - 2 c56 = 0` ==> `c56 = c04`!!
  -- Sum of 1st + 3rd - 2nd - 4th = `2 c05 - 2 c46 = 0` ==> `c46 = c05`!!
  -- Sum of 1st + 4th - 2nd - 3rd = `2 c06 - 2 c45 = 0` ==> `c45 = c06 = -(c04 + c05)`!!
  -- HOLY COW!! WE DIDN'T EVEN NEED `sl2D2`!! `sl2D0 = 0` AND `sl2D1 = 2*F` ALONE ALREADY FORCE `F ∈ span{crE1, crE2}`!!
  refine ⟨F.coeff m05, F.coeff m04, ?_⟩
  have hc06 : F.coeff m06 = -F.coeff m04 - F.coeff m05 := by linear_combination he0
  have hc46 : F.coeff m46 = F.coeff m05 := by
    have h2 : (2 : K) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h2
    linear_combination -he0 + he4 - he5 + he6
  have hc56 : F.coeff m56 = F.coeff m04 := by
    have h2 : (2 : K) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h2
    linear_combination -he0 - he4 + he5 + he6
  have hc45 : F.coeff m45 = -F.coeff m04 - F.coeff m05 := by linear_combination he4 - hc46
  conv_lhs => rw [hF_exp]
  rw [hc06, hc46, hc56, hc45, crE1, crE2]
  simp only [map_neg, map_sub]
  ring

/-- Odd analogue: any multi-affine polynomial `F` on `oddSlots = {1, 2, 3, 7}` with
`sl2D0 oddSlots F = 0` and `sl2D1 oddSlots F = 2 * F` lies in `span_K {crO1, crO2}`! -/
theorem mem_span_crO1_crO2_of_sl2 [CharZero K] {F : MvPolynomial (Fin 8) K}
    (hMA : PolyMA F) (hvars : F.vars ⊆ oddSlots)
    (hD0 : sl2D0 oddSlots F = 0)
    (hD1 : sl2D1 oddSlots F = C (2 : K) * F) :
    ∃ α β : K, F = C α * crO1 + C β * crO2 := by
  -- Transport via `revPoly` (`Fin.rev : evenSlots ↔ oddSlots`) to `mem_span_crE1_crE2_of_sl2`!
  let G : MvPolynomial (Fin 8) K := CornerReversal.revPoly F
  have hG_MA : PolyMA G := CornerReversal.polyMA_revPoly hMA
  have hG_vars : G.vars ⊆ evenSlots := fun v hv ↦ by
    have hv' := hvars (CornerReversal.mem_vars_revPoly.mp hv)
    fin_cases v <;> simp_all [evenSlots, oddSlots, Fin.rev]
  have hrev_even : evenSlots.image Fin.rev = oddSlots := by decide
  have hG_D0 : sl2D0 evenSlots G = 0 := by
    have hsum : sl2D0 evenSlots G = CornerReversal.revPoly (sl2D0 oddSlots F) := by
      rw [sl2D0, sl2D0, CornerReversal.revPoly, map_sum, ← hrev_even,
        Finset.sum_image (fun a _ b _ h ↦ Fin.rev_injective h)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h1 := rename_pderiv_of_injective Fin.rev_injective (Fin.rev k) F
      rw [Fin.rev_rev] at h1
      exact h1.symm
    rw [hsum, hD0, CornerReversal.revPoly, map_zero]
  have hG_D1 : sl2D1 evenSlots G = C (2 : K) * G := by
    have hsum : sl2D1 evenSlots G = CornerReversal.revPoly (sl2D1 oddSlots F) := by
      rw [sl2D1, sl2D1, CornerReversal.revPoly, map_sum, ← hrev_even,
        Finset.sum_image (fun a _ b _ h ↦ Fin.rev_injective h)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, rename_X, Fin.rev_rev]
      have h1 := rename_pderiv_of_injective Fin.rev_injective (Fin.rev k) F
      rw [Fin.rev_rev] at h1
      rw [h1]; rfl
    rw [hsum, hD1, CornerReversal.revPoly, map_mul, rename_C]; rfl
  obtain ⟨α, β, hG_eq⟩ := mem_span_crE1_crE2_of_sl2 hG_MA hG_vars hG_D0 hG_D1
  -- Apply `revPoly` to `G = C α * crE1 + C β * crE2`:
  -- `revPoly crE1 = (X 7 - X 3)(X 2 - X 1) = (X 1 - X 2)(X 3 - X 7) = crO1`!
  -- `revPoly crE2 = (X 7 - X 2)(X 3 - X 1) = (X 1 - X 3)(X 2 - X 7) = crO2`!
  refine ⟨α, β, ?_⟩
  have hF : F = CornerReversal.revPoly G := (CornerReversal.revPoly_revPoly F).symm
  rw [hF, hG_eq, CornerReversal.revPoly, map_add, map_mul, map_mul, rename_C, rename_C]
  have hE1 : rename Fin.rev (crE1 : MvPolynomial (Fin 8) K) = crO1 := by
    simp only [crE1, crO1, map_mul, map_sub, rename_X]
    change (X 7 - X 3) * (X 2 - X 1) = (X 1 - X 2) * (X 3 - X 7)
    ring
  have hE2 : rename Fin.rev (crE2 : MvPolynomial (Fin 8) K) = crO2 := by
    simp only [crE2, crO2, map_mul, map_sub, rename_X]
    change (X 7 - X 2) * (X 3 - X 1) = (X 1 - X 3) * (X 2 - X 7)
    ring
  rw [hE1, hE2]

/-! ## 3. Elementary `sl₂(K)` automorphism theorem (all automorphisms are inner!) -/

/-- The `sl₂(K)` Lie bracket on `K³` in the basis `(∂, X ∂, X² ∂)`:
`[u, v] = (u₀ v₁ - u₁ v₀, 2 (u₀ v₂ - u₂ v₀), u₁ v₂ - u₂ v₁)`. -/
def sl2Bracket (u v : Fin 3 → K) : Fin 3 → K :=
  ![u 0 * v 1 - u 1 * v 0, 2 * (u 0 * v 2 - u 2 * v 0), u 1 * v 2 - u 2 * v 1]

/-- Adjoint action `Ad(g)` of `g = (p, q, r, s)` (`p s - q r = 1`) on `sl₂(K)`:
`E ↦ ![s², -2 r s, r²]`, `H ↦ ![-q s, p s + q r, -p r]`, `F ↦ ![q², -2 p q, p²]`. -/
def sl2Ad (g : K × K × K × K) (u : Fin 3 → K) : Fin 3 → K :=
  let (p, q, r, s) := g
  ![s ^ 2 * u 0 - q * s * u 1 + q ^ 2 * u 2,
    -2 * r * s * u 0 + (p * s + q * r) * u 1 - 2 * p * q * u 2,
    r ^ 2 * u 0 - p * r * u 1 + p ^ 2 * u 2]

/-- **Every `sl₂(K)` Lie algebra automorphism over `[IsAlgClosed K] [CharZero K]` is inner!**
Purely elementary proof using the `ring` identity `2 u₀ [u, v]₂ - u₁ [u, v]₁ + 2 u₂ [u, v]₀ = 0`
and two square roots from `IsAlgClosed K`. -/
theorem sl2_aut_inner [IsAlgClosed K] [CharZero K]
    (L : (Fin 3 → K) →ₗ[K] (Fin 3 → K))
    (hinj : Function.Injective L)
    (hbr : ∀ u v : Fin 3 → K, L (sl2Bracket u v) = sl2Bracket (L u) (L v)) :
    ∃ g : K × K × K × K, gdet g = 1 ∧ ∀ u : Fin 3 → K, L u = sl2Ad g u := by
  let E : Fin 3 → K := ![1, 0, 0]
  let H : Fin 3 → K := ![0, 1, 0]
  let F : Fin 3 → K := ![0, 0, 1]
  set e := L E; set h := L H; set f := L F
  have hEH : sl2Bracket e h = e := by
    rw [← hbr E H]; congr 1; ext i; fin_cases i <;> simp [E, H, sl2Bracket]
  have hEF : sl2Bracket e f = (2 : K) • h := by
    rw [← map_smul, ← hbr E F]; congr 1; ext i; fin_cases i <;> simp [E, F, H, sl2Bracket]
  have hHF : sl2Bracket h f = f := by
    rw [← hbr H F]; congr 1; ext i; fin_cases i <;> simp [H, F, sl2Bracket]
  have he_ne : e ≠ 0 := fun h0 ↦ by
    have := hinj (h0.trans (map_zero L).symm)
    exact one_ne_zero (congrFun this 0)
  -- Key orthogonality identity: `2 u₀ [u, v]₂ - u₁ [u, v]₁ + 2 u₂ [u, v]₀ = 0`.
  have horth : ∀ u v : Fin 3 → K,
      2 * u 0 * sl2Bracket u v 2 - u 1 * sl2Bracket u v 1 + 2 * u 2 * sl2Bracket u v 0 = 0 :=
    fun u v ↦ by simp only [sl2Bracket, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hQe : e 1 ^ 2 = 4 * e 0 * e 2 := by
    have h1 := horth e h; rw [hEH] at h1; linear_combination -h1
  have hQf : f 1 ^ 2 = 4 * f 0 * f 2 := by
    have h1 := horth f h
    have hfh : sl2Bracket f h = -f := by
      ext i
      have hi := congrFun hHF i
      fin_cases i <;> simp [sl2Bracket] at hi ⊢ <;> linear_combination -hi
    rw [hfh] at h1
    simp only [Pi.neg_apply] at h1
    linear_combination h1
  -- Write `e = ![s², -2 r s, r²]` and `f = ![q², -2 p q, p²]` using square roots in `IsAlgClosed K`:
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (e 0) (by norm_num : (0 : ℕ) < 2)
  obtain ⟨r₀, hr₀⟩ := IsAlgClosed.exists_pow_nat_eq (e 2) (by norm_num : (0 : ℕ) < 2)
  have he1_sq : (e 1 - (-2 * r₀ * s)) * (e 1 + (-2 * r₀ * s)) = 0 := by
    linear_combination hQe - 4 * e 2 * hs - 4 * s ^ 2 * hr₀
  obtain ⟨r, hr_sq, he1⟩ : ∃ r : K, r ^ 2 = e 2 ∧ e 1 = -2 * r * s := by
    rcases mul_eq_zero.mp he1_sq with h1 | h1
    · exact ⟨r₀, hr₀, sub_eq_zero.mp h1⟩
    · exact ⟨-r₀, by linear_combination hr₀, by linear_combination h1⟩
  obtain ⟨q₀, hq₀⟩ := IsAlgClosed.exists_pow_nat_eq (f 0) (by norm_num : (0 : ℕ) < 2)
  obtain ⟨p₀, hp₀⟩ := IsAlgClosed.exists_pow_nat_eq (f 2) (by norm_num : (0 : ℕ) < 2)
  have hf1_sq : (f 1 - (-2 * p₀ * q₀)) * (f 1 + (-2 * p₀ * q₀)) = 0 := by
    linear_combination hQf - 4 * f 2 * hq₀ - 4 * q₀ ^ 2 * hp₀
  obtain ⟨p₁, hp₁_sq, hf1⟩ : ∃ p₁ : K, p₁ ^ 2 = f 2 ∧ f 1 = -2 * p₁ * q₀ := by
    rcases mul_eq_zero.mp hf1_sq with h1 | h1
    · exact ⟨p₀, hp₀, sub_eq_zero.mp h1⟩
    · exact ⟨-p₀, by linear_combination hp₀, by linear_combination h1⟩
  -- Compute `h = (1/2) [e, f]` explicitly:
  have hh0 : h 0 = -(q₀ * s) * (p₁ * s - q₀ * r) := by
    have h0 := congrFun hEF 0
    simp only [sl2Bracket, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at h0
    rw [← hs, he1, ← hq₀, hf1] at h0
    have h2 : (2 : K) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h2
    linear_combination -h0
  have hh1 : h 1 = (p₁ * s + q₀ * r) * (p₁ * s - q₀ * r) := by
    have h1 := congrFun hEF 1
    simp only [sl2Bracket, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    rw [← hs, ← hr_sq, ← hq₀, ← hp₁_sq] at h1
    have h2 : (2 : K) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h2
    linear_combination -h1
  have hh2 : h 2 = -(p₁ * r) * (p₁ * s - q₀ * r) := by
    have h2' := congrFun hEF 2
    simp only [sl2Bracket, Pi.smul_apply, smul_eq_mul, Matrix.cons_val] at h2'
    rw [he1, ← hr_sq, hf1, ← hp₁_sq] at h2'
    have h2 : (2 : K) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h2
    linear_combination -h2'
  -- Plug into `[e, h] = e` to force `(p₁ * s - q₀ * r)^2 = 1`!
  have hdet_sq : (p₁ * s - q₀ * r) ^ 2 = 1 := by
    have hc0 := congrFun hEH 0
    have hc2 := congrFun hEH 2
    simp only [sl2Bracket, Matrix.cons_val_zero, Matrix.cons_val] at hc0 hc2
    rw [← hs, he1, hh0, hh1] at hc0
    rw [he1, ← hr_sq, hh1, hh2] at hc2
    by_cases hs0 : s = 0
    · have hr_ne : r ≠ 0 := fun hr0 ↦ he_ne (by
        have hfin3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
        ext i; rcases hfin3 i with rfl | rfl | rfl
        · rw [← hs, hs0]; simp
        · rw [he1, hs0]; simp
        · rw [← hr_sq, hr0]; simp)
      have hr2_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_ne
      apply mul_left_cancel₀ hr2_ne
      linear_combination hc2
    · have hs2_ne : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
      apply mul_left_cancel₀ hs2_ne
      linear_combination hc0
  -- Choose sign of `(p, q)` so `p * s - q * r = 1`!
  have hfac : (p₁ * s - q₀ * r - 1) * (p₁ * s - q₀ * r + 1) = 0 := by linear_combination hdet_sq
  obtain ⟨p, q, hdet1, hp_sq, hq_sq, hf1'⟩ :
      ∃ p q : K, p * s - q * r = 1 ∧ p ^ 2 = f 2 ∧ q ^ 2 = f 0 ∧ f 1 = -2 * p * q := by
    rcases mul_eq_zero.mp hfac with h1 | h1
    · exact ⟨p₁, q₀, sub_eq_zero.mp h1, hp₁_sq, hq₀, hf1⟩
    · exact ⟨-p₁, -q₀, by linear_combination -h1, by linear_combination hp₁_sq,
        by linear_combination hq₀, by linear_combination hf1⟩
  refine ⟨(p, q, r, s), hdet1, fun u ↦ ?_⟩
  have hu : u = u 0 • E + u 1 • H + u 2 • F := by
    ext i; fin_cases i <;> simp [E, H, F]
  conv_lhs => rw [hu, map_add, map_add, map_smul, map_smul, map_smul]
  -- Check basis images match `sl2Ad (p, q, r, s)`!
  have hhh0 : h 0 = -(q * s) := by
    have h0 := congrFun hEF 0
    simp only [sl2Bracket, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at h0
    rw [← hs, he1, ← hq_sq, hf1'] at h0
    have h2 : (2 : K) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h2
    linear_combination -h0 - 2 * q * s * hdet1
  have hhh1 : h 1 = p * s + q * r := by
    have h1 := congrFun hEF 1
    simp only [sl2Bracket, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    rw [← hs, ← hr_sq, ← hq_sq, ← hp_sq] at h1
    have h2 : (2 : K) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h2
    linear_combination -h1 + 2 * (p * s + q * r) * hdet1
  have hhh2 : h 2 = -(p * r) := by
    have h2' := congrFun hEF 2
    simp only [sl2Bracket, Pi.smul_apply, smul_eq_mul, Matrix.cons_val] at h2'
    rw [he1, ← hr_sq, hf1', ← hp_sq] at h2'
    have h2 : (2 : K) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h2
    linear_combination -h2' - 2 * p * r * hdet1
  have hfin3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  ext i
  rcases hfin3 i with rfl | rfl | rfl
  · change u 0 * e 0 + u 1 * h 0 + u 2 * f 0 = s ^ 2 * u 0 - q * s * u 1 + q ^ 2 * u 2
    rw [← hs, hhh0, ← hq_sq]; ring
  · change u 0 * e 1 + u 1 * h 1 + u 2 * f 1 =
      -2 * r * s * u 0 + (p * s + q * r) * u 1 - 2 * p * q * u 2
    rw [he1, hhh1, hf1']; ring
  · change u 0 * e 2 + u 1 * h 2 + u 2 * f 2 = r ^ 2 * u 0 - p * r * u 1 + p ^ 2 * u 2
    rw [← hr_sq, hhh2, ← hp_sq]; ring

/-! ## 4. Coprime multiaffine `sl₂`-invariant pencils are cross-ratio pencils -/

private theorem totalDegree_sl2D0_lt {S : Finset (Fin 8)} {F : MvPolynomial (Fin 8) K}
    (h0 : sl2D0 S F ≠ 0) : (sl2D0 S F).totalDegree < F.totalDegree := by
  classical
  have hmem : ∃ m ∈ (sl2D0 S F).support, m.sum (fun _ e ↦ e) = (sl2D0 S F).totalDegree := by
    have hne : (sl2D0 S F).support.Nonempty := MvPolynomial.support_nonempty.mpr h0
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ (fun n : Fin 8 →₀ ℕ ↦ n.sum fun _ e ↦ e) hne
    refine ⟨m, hm, le_antisymm (Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n.sum fun _ e ↦ e) hm)
      (Finset.sup_le fun n hn ↦ hmax n hn)⟩
  obtain ⟨m, hm, hdeg⟩ := hmem
  rw [← hdeg]
  have hnz : (sl2D0 S F).coeff m ≠ 0 := mem_support_iff.mp hm
  rw [sl2D0, MvPolynomial.coeff_sum] at hnz
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  rw [coeff_pderiv] at hk
  have hF_nz : F.coeff (m + Finsupp.single k 1) ≠ 0 := left_ne_zero_of_mul hk
  have hle : (m + Finsupp.single k 1 : Fin 8 →₀ ℕ).sum (fun _ e ↦ e) ≤ F.totalDegree :=
    Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n.sum fun _ e ↦ e) (mem_support_iff.mpr hF_nz)
  have hsum_add : (m + Finsupp.single k 1 : Fin 8 →₀ ℕ).sum (fun _ e ↦ e) =
      m.sum (fun _ e ↦ e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
  omega

private theorem totalDegree_sl2D1_le {S : Finset (Fin 8)} (F : MvPolynomial (Fin 8) K) :
    (sl2D1 S F).totalDegree ≤ F.totalDegree := by
  classical
  refine Finset.sup_le fun m hm ↦ ?_
  have hnz : (sl2D1 S F).coeff m ≠ 0 := mem_support_iff.mp hm
  rw [sl2D1, MvPolynomial.coeff_sum] at hnz
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  rw [mul_comm, MvPolynomial.coeff_mul_X'] at hk
  split_ifs at hk with hmk
  · rw [coeff_pderiv] at hk
    have hadd : m - Finsupp.single k 1 + Finsupp.single k 1 = m := by
      ext v; by_cases hv : v = k
      · subst hv; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
        have hpos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmk)
        omega
      · simp [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hv]
    rw [hadd] at hk
    exact Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n.sum fun _ e ↦ e)
      (mem_support_iff.mpr (left_ne_zero_of_mul hk))
  · exact absurd rfl hk

private theorem totalDegree_mul_eq_add {p q : MvPolynomial (Fin 8) K} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).totalDegree = p.totalDegree + q.totalDegree := by
  classical
  refine le_antisymm (totalDegree_mul p q) ?_
  -- Evaluate along `t ↦ C (t) * X v` via homogeneous top-degree part!
  let homPart : MvPolynomial (Fin 8) K → ℕ → MvPolynomial (Fin 8) K := fun f d ↦
    ∑ m ∈ f.support.filter (fun n : Fin 8 →₀ ℕ ↦ n.sum (fun _ e ↦ e) = d), monomial m (f.coeff m)
  have hhom_ne : ∀ f : MvPolynomial (Fin 8) K, f ≠ 0 → homPart f f.totalDegree ≠ 0 := by
    intro f hf
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image f.support
      (fun n : Fin 8 →₀ ℕ ↦ n.sum fun _ e ↦ e) (MvPolynomial.support_nonempty.mpr hf)
    have hdeg : m.sum (fun _ e ↦ e) = f.totalDegree :=
      le_antisymm (Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n.sum fun _ e ↦ e) hm)
        (Finset.sup_le fun n hn ↦ hmax n hn)
    intro h0
    have hc := congrArg (fun r : MvPolynomial (Fin 8) K ↦ r.coeff m) h0
    rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_sum] at hc
    have hmem : m ∈ f.support.filter (fun n : Fin 8 →₀ ℕ ↦ n.sum (fun _ e ↦ e) = f.totalDegree) :=
      Finset.mem_filter.mpr ⟨hm, hdeg⟩
    rw [Finset.sum_eq_single m (fun n _ hnm ↦ by rw [coeff_monomial, ite_eq_right hnm])
      (fun h ↦ absurd hmem h), coeff_monomial, ite_eq_left rfl] at hc
    exact mem_support_iff.mp hm hc
  have hprod_ne : homPart p p.totalDegree * homPart q q.totalDegree ≠ 0 :=
    mul_ne_zero (hhom_ne p hp) (hhom_ne q hq)
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hprod_ne
  have hm_deg : m.sum (fun _ e ↦ e) = p.totalDegree + q.totalDegree := by
    have hnz : (homPart p p.totalDegree * homPart q q.totalDegree).coeff m ≠ 0 :=
      mem_support_iff.mp hm
    rw [MvPolynomial.coeff_mul] at hnz
    obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    have ha0 : (homPart p p.totalDegree).coeff a ≠ 0 := left_ne_zero_of_mul hne
    have hb0 : (homPart q q.totalDegree).coeff b ≠ 0 := right_ne_zero_of_mul hne
    have ha_deg : a.sum (fun _ e ↦ e) = p.totalDegree := by
      rw [MvPolynomial.coeff_sum] at ha0
      obtain ⟨n, hn, hn0⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha0
      rw [coeff_monomial] at hn0
      split_ifs at hn0 with hna
      · subst hna; exact (Finset.mem_filter.mp hn).2
      · exact absurd rfl hn0
    have hb_deg : b.sum (fun _ e ↦ e) = q.totalDegree := by
      rw [MvPolynomial.coeff_sum] at hb0
      obtain ⟨n, hn, hn0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb0
      rw [coeff_monomial] at hn0
      split_ifs at hn0 with hnb
      · subst hnb; exact (Finset.mem_filter.mp hn).2
      · exact absurd rfl hn0
    rw [← Finset.mem_antidiagonal.mp hab,
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), ha_deg, hb_deg]
  have hcoeff_eq : (p * q).coeff m = (homPart p p.totalDegree * homPart q q.totalDegree).coeff m := by
    rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have hab_sum : ab.1.sum (fun _ e ↦ e) + ab.2.sum (fun _ e ↦ e) = p.totalDegree + q.totalDegree := by
      rw [← Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finset.mem_antidiagonal.mp hab, hm_deg]
    by_cases hp1 : ab.1 ∈ p.support
    · by_cases hq2 : ab.2 ∈ q.support
      · have hle1 : ab.1.sum (fun _ e ↦ e) ≤ p.totalDegree :=
          Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n.sum fun _ e ↦ e) hp1
        have hle2 : ab.2.sum (fun _ e ↦ e) ≤ q.totalDegree :=
          Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n.sum fun _ e ↦ e) hq2
        have heq1 : ab.1.sum (fun _ e ↦ e) = p.totalDegree := by omega
        have heq2 : ab.2.sum (fun _ e ↦ e) = q.totalDegree := by omega
        have hc1 : (homPart p p.totalDegree).coeff ab.1 = p.coeff ab.1 := by
          rw [MvPolynomial.coeff_sum, Finset.sum_eq_single ab.1
            (fun n _ hne ↦ by rw [coeff_monomial, ite_eq_right hne])
            (fun h ↦ absurd (Finset.mem_filter.mpr ⟨hp1, heq1⟩) h), coeff_monomial, ite_eq_left rfl]
        have hc2 : (homPart q q.totalDegree).coeff ab.2 = q.coeff ab.2 := by
          rw [MvPolynomial.coeff_sum, Finset.sum_eq_single ab.2
            (fun n _ hne ↦ by rw [coeff_monomial, ite_eq_right hne])
            (fun h ↦ absurd (Finset.mem_filter.mpr ⟨hq2, heq2⟩) h), coeff_monomial, ite_eq_left rfl]
        rw [hc1, hc2]
      · have hq0 : q.coeff ab.2 = 0 := notMem_support_iff.mp hq2
        have hhq0 : (homPart q q.totalDegree).coeff ab.2 = 0 := by
          rw [MvPolynomial.coeff_sum]
          refine Finset.sum_eq_zero fun n hn ↦ ?_
          rw [coeff_monomial]; split_ifs with hne
          · subst hne; exact hq0
          · rfl
        rw [hq0, hhq0, mul_zero, mul_zero]
    · have hp0 : p.coeff ab.1 = 0 := notMem_support_iff.mp hp1
      have hhp0 : (homPart p p.totalDegree).coeff ab.1 = 0 := by
        rw [MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        rw [coeff_monomial]; split_ifs with hne
        · subst hne; exact hp0
        · rfl
      rw [hp0, hhp0, zero_mul, zero_mul]
  rw [← hm_deg]
  exact Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n.sum fun _ e ↦ e)
    (mem_support_iff.mpr (hcoeff_eq.symm ▸ mem_support_iff.mp hm))

/-- **Purely algebraic classification of `sl₂`-invariant coprime multi-affine even pencils**:
if `A, B` are coprime multi-affine polynomials on `evenSlots = {0, 4, 5, 6}` whose ratio depends
on all four even slots and is annihilated by the diagonal `sl₂` derivations `sl2D0`, `sl2D1`,
`sl2D2`, then `A, B ∈ span_K {crE1, crE2}`! (Zero ODEs, zero integration — pure degree exhaustion!) -/
theorem sl2_inv_even_span_crE1_crE2 [CharZero K] {A B : MvPolynomial (Fin 8) K}
    (hA_MA : PolyMA A) (hB_MA : PolyMA B)
    (hA_vars : A.vars ⊆ evenSlots) (hB_vars : B.vars ⊆ evenSlots)
    (hcop : IsRelPrime A B) (hA0 : A ≠ 0) (hB0 : B ≠ 0)
    (hdep : ∀ s ∈ evenSlots, B * pderiv s A - A * pderiv s B ≠ 0)
    (hD0 : B * sl2D0 evenSlots A = A * sl2D0 evenSlots B)
    (hD1 : B * sl2D1 evenSlots A = A * sl2D1 evenSlots B)
    (hD2 : B * sl2D2 evenSlots A = A * sl2D2 evenSlots B) :
    (∃ α β : K, A = C α * crE1 + C β * crE2) ∧ (∃ α β : K, B = C α * crE1 + C β * crE2) := by
  have _ := hB0
  -- Step 1: `sl2D0 A = 0` and `sl2D0 B = 0` by total-degree drop!
  have hD0A : sl2D0 evenSlots A = 0 := by
    by_contra hne
    obtain ⟨Q, hQ⟩ := hcop.dvd_of_dvd_mul_left ⟨sl2D0 evenSlots B, hD0⟩
    have hQ0 : Q ≠ 0 := fun h ↦ hne (by rw [hQ, h, mul_zero])
    have hlt := totalDegree_sl2D0_lt hne
    rw [hQ, totalDegree_mul_eq_add hA0 hQ0] at hlt
    omega
  have hD0B : sl2D0 evenSlots B = 0 := by
    rw [hD0A, mul_zero] at hD0
    exact (mul_eq_zero.mp hD0.symm).resolve_left hA0
  -- Step 2: `sl2D1 A = C λ * A` and `sl2D1 B = C λ * B` for a common scalar `λ = (d : K)`!
  obtain ⟨L1, hL1A⟩ := hcop.dvd_of_dvd_mul_left ⟨sl2D1 evenSlots B, hD1⟩
  have hL1_deg : L1.totalDegree = 0 := by
    by_cases h0 : L1 = 0
    · rw [h0, totalDegree_zero]
    · have hle := totalDegree_sl2D1_le (S := evenSlots) A
      rw [hL1A, totalDegree_mul_eq_add hA0 h0] at hle
      omega
  have hL1_C : L1 = C (L1.coeff 0) := by
    apply eq_C_of_vars_empty
    ext v; simp only [Finset.notMem_empty, iff_false]
    intro hv
    have hpos : 0 < L1.degreeOf v := Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hv)
    have hle := (degreeOf_le_totalDegree L1 v).trans (le_of_eq hL1_deg)
    omega
  set lam : K := L1.coeff 0
  have hD1A : sl2D1 evenSlots A = C lam * A := by rw [hL1A, hL1_C, mul_comm]
  have hD1B : sl2D1 evenSlots B = C lam * B := by
    rw [hD1A] at hD1
    apply mul_left_cancel₀ hA0
    linear_combination -hD1
  -- Compute `(sl2D1 evenSlots F).coeff m = (m.sum) * F.coeff m` for `F.vars ⊆ evenSlots`:
  have hcoeff_D1 : ∀ (F : MvPolynomial (Fin 8) K), F.vars ⊆ evenSlots → ∀ m : Fin 8 →₀ ℕ,
      (sl2D1 evenSlots F).coeff m = ((m.sum fun _ e ↦ e : ℕ) : K) * F.coeff m := by
    intro F hFv m
    by_cases hm : m ∈ F.support
    · have hsum_eq : (m.sum fun _ e ↦ e) = ∑ k ∈ evenSlots, m k := by
        rw [Finsupp.sum]
        refine Finset.sum_subset (fun k hk ↦ hFv ((mem_vars_iff_mem_support k).mpr ⟨m, hm, hk⟩)) ?_
        intro k _ hk; exact Finsupp.notMem_support_iff.mp hk
      rw [hsum_eq, Nat.cast_sum, sl2D1, MvPolynomial.coeff_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_comm, MvPolynomial.coeff_mul_X']
      by_cases hmk : m k = 0
      · have hns : k ∉ m.support := by simp [Finsupp.mem_support_iff, hmk]
        rw [ite_eq_right hns, hmk, Nat.cast_zero, zero_mul]
      · have hmem : k ∈ m.support := Finsupp.mem_support_iff.mpr hmk
        rw [ite_eq_left hmem, coeff_pderiv]
        have hadd : m - Finsupp.single k 1 + Finsupp.single k 1 = m := by
          ext v; by_cases hv : v = k
          · subst hv; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
          · simp [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hv]
        have hsub : ((m - Finsupp.single k 1 : Fin 8 →₀ ℕ) k : K) + 1 = (m k : K) := by
          rw [← Nat.cast_succ]; congr 1; simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        rw [hadd, hsub, mul_comm]
    · have hF0 : F.coeff m = 0 := notMem_support_iff.mp hm
      rw [hF0, mul_zero, sl2D1, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [mul_comm, MvPolynomial.coeff_mul_X']
      split_ifs with hmk
      · rw [coeff_pderiv]
        have hadd : m - Finsupp.single k 1 + Finsupp.single k 1 = m := by
          ext v; by_cases hv : v = k
          · subst hv; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
            have hpos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmk); omega
          · simp [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hv]
        rw [hadd, hF0, zero_mul]
      · rfl
  -- Pick a monomial `mA ∈ A.support` to pin `lam = (d : K)` with `d ≤ 4`!
  obtain ⟨mA, hmA⟩ := MvPolynomial.support_nonempty.mpr hA0
  set d : ℕ := mA.sum (fun _ e ↦ e)
  have hlam_eq : lam = (d : K) := by
    have h1 := congrArg (fun r : MvPolynomial (Fin 8) K ↦ r.coeff mA) hD1A
    rw [hcoeff_D1 A hA_vars mA, MvPolynomial.coeff_C_mul] at h1
    exact (mul_right_cancel₀ (mem_support_iff.mp hmA) h1).symm
  have hd_le4 : d ≤ 4 := by
    have hsub : mA.support ⊆ evenSlots := fun v hv ↦
      hA_vars ((mem_vars_iff_mem_support v).mpr ⟨mA, hmA, hv⟩)
    calc d = ∑ v ∈ mA.support, mA v := rfl
      _ ≤ ∑ v ∈ mA.support, 1 := Finset.sum_le_sum fun v _ ↦
          (degreeOf_eq_sup v A ▸ Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n v) hmA).trans (hA_MA v)
      _ = mA.support.card := by simp
      _ ≤ evenSlots.card := Finset.card_le_card hsub
      _ = 4 := by decide
  -- Every monomial in `A.support` or `B.support` has total degree `d`!
  have hhom : ∀ (F : MvPolynomial (Fin 8) K), F.vars ⊆ evenSlots → sl2D1 evenSlots F = C lam * F →
      ∀ m ∈ F.support, m.sum (fun _ e ↦ e) = d := by
    intro F hFv hFD1 m hm
    have h1 := congrArg (fun r : MvPolynomial (Fin 8) K ↦ r.coeff m) hFD1
    rw [hcoeff_D1 F hFv m, MvPolynomial.coeff_C_mul, hlam_eq] at h1
    exact Nat.cast_injective (mul_right_cancel₀ (mem_support_iff.mp hm) h1)
  -- Exhaust `d ∈ {0, 1, 2, 3, 4}`!
  have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases hd_cases with hd_eq | hd_eq | hd_eq | hd_eq | hd_eq <;> rw [hd_eq] at hlam_eq hhom
  · -- `d = 0`: `A` and `B` are constants, contradicting `hdep 0`!
    exfalso
    have hA_c : A = C (A.coeff 0) := eq_C_of_vars_empty (by
      ext v; simp only [Finset.notMem_empty, iff_false]; intro hv
      obtain ⟨m, hm, hmv⟩ := (mem_vars_iff_mem_support v).mp hv
      have h0 := hhom A hA_vars hD1A m hm
      have hpos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmv)
      have hle : m v ≤ m.sum (fun _ e ↦ e) := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmv
      omega)
    have hB_c : B = C (B.coeff 0) := eq_C_of_vars_empty (by
      ext v; simp only [Finset.notMem_empty, iff_false]; intro hv
      obtain ⟨m, hm, hmv⟩ := (mem_vars_iff_mem_support v).mp hv
      have h0 := hhom B hB_vars hD1B m hm
      have hpos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmv)
      have hle : m v ≤ m.sum (fun _ e ↦ e) := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmv
      omega)
    apply hdep 0 (by decide)
    rw [hA_c, hB_c, pderiv_C, pderiv_C, mul_zero, mul_zero, sub_self]
  · -- `d = 1`: `sl2D2 A = L * A` and `sl2D2 B = L * B` force `A, B` to live on 2 variables, contradicting `hdep`!
    exfalso
    have hlin_exp : ∀ (F : MvPolynomial (Fin 8) K), F.vars ⊆ evenSlots → sl2D1 evenSlots F = C lam * F →
        F = C (F.coeff (Finsupp.single 0 1)) * X 0 + C (F.coeff (Finsupp.single 4 1)) * X 4 +
            C (F.coeff (Finsupp.single 5 1)) * X 5 + C (F.coeff (Finsupp.single 6 1)) * X 6 := by
      intro F hFv hFD1
      have hsupp : F.support ⊆ {Finsupp.single 0 1, Finsupp.single 4 1, Finsupp.single 5 1, Finsupp.single 6 1} := by
        intro m hm
        have h1 := hhom F hFv hFD1 m hm
        obtain ⟨v, hv⟩ : ∃ v, v ∈ m.support := by
          have hne : m.support.Nonempty := by
            by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
            have : m.sum (fun _ e ↦ e) = 0 := by rw [Finsupp.sum, hemp, Finset.sum_empty]
            omega
          exact ⟨hne.choose, hne.choose_spec⟩
        have hv_pos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
        have hmv1 : m v = 1 := by
          have hle : m v ≤ m.sum (fun _ e ↦ e) := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hv
          omega
        have hmeq : m = Finsupp.single v 1 := by
          ext w; by_cases hw : w = v
          · subst hw; simp [hmv1]
          · simp only [Finsupp.single_eq_of_ne hw]
            by_contra hmw
            have hle : m v + m w ≤ m.sum (fun _ e ↦ e) := by
              rw [Finsupp.sum]
              have hsub : ({v, w} : Finset (Fin 8)) ⊆ m.support := by
                intro x hx; simp at hx; rcases hx with rfl | rfl
                · exact hv
                · exact Finsupp.mem_support_iff.mpr hmw
              have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a ↦ m a) hsub (fun _ _ _ ↦ Nat.zero_le _)
              rwa [Finset.sum_pair (Ne.symm hw)] at this
            have : 0 < m w := Nat.pos_of_ne_zero hmw
            omega
        have hve : v ∈ evenSlots := hFv ((mem_vars_iff_mem_support v).mpr ⟨m, hm, hv⟩)
        have hso : v = 0 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by
          have : v ∈ ({0, 4, 5, 6} : Finset (Fin 8)) := hve; simp at this; tauto
        subst hmeq
        rcases hso with rfl | rfl | rfl | rfl <;> simp
      rw [as_sum F, Finset.sum_subset hsupp (fun m _ hm ↦ by rw [notMem_support_iff.mp hm, map_zero])]
      have hne_s : ∀ a b : Fin 8, a ≠ b → Finsupp.single a (1 : ℕ) ≠ Finsupp.single b 1 :=
        fun a b hab h ↦ hab ((Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)).mp h)
      rw [Finset.sum_insert (by simp [hne_s 0 4 (by decide), hne_s 0 5 (by decide), hne_s 0 6 (by decide)]),
        Finset.sum_insert (by simp [hne_s 4 5 (by decide), hne_s 4 6 (by decide)]),
        Finset.sum_insert (by simp [hne_s 5 6 (by decide)]), Finset.sum_singleton]
      simp [monomial_eq]; ring
    have hA_lin := hlin_exp A hA_vars hD1A
    have hB_lin := hlin_exp B hB_vars hD1B
    obtain ⟨L2, hL2A⟩ := hcop.dvd_of_dvd_mul_left ⟨sl2D2 evenSlots B, hD2⟩
    have hL2B : sl2D2 evenSlots B = L2 * B := by
      rw [hL2A] at hD2
      apply mul_left_cancel₀ hA0
      linear_combination -hD2
    have hD2_lin : ∀ (F : MvPolynomial (Fin 8) K) (a0 a4 a5 a6 : K),
        F = C a0 * X 0 + C a4 * X 4 + C a5 * X 5 + C a6 * X 6 →
        sl2D2 evenSlots F = C a0 * X 0 ^ 2 + C a4 * X 4 ^ 2 + C a5 * X 5 ^ 2 + C a6 * X 6 ^ 2 := by
      intro F a0 a4 a5 a6 hF
      rw [hF, sl2D2, show (evenSlots : Finset (Fin 8)) = {0, 4, 5, 6} by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X, Pi.single_apply,
        show (0 : Fin 8) ≠ 4 by decide, show (0 : Fin 8) ≠ 5 by decide, show (0 : Fin 8) ≠ 6 by decide,
        show (4 : Fin 8) ≠ 0 by decide, show (4 : Fin 8) ≠ 5 by decide, show (4 : Fin 8) ≠ 6 by decide,
        show (5 : Fin 8) ≠ 0 by decide, show (5 : Fin 8) ≠ 4 by decide, show (5 : Fin 8) ≠ 6 by decide,
        show (6 : Fin 8) ≠ 0 by decide, show (6 : Fin 8) ≠ 4 by decide, show (6 : Fin 8) ≠ 5 by decide,
        ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
      ring
    set a0 := A.coeff (Finsupp.single 0 1); set a4 := A.coeff (Finsupp.single 4 1)
    set a5 := A.coeff (Finsupp.single 5 1); set a6 := A.coeff (Finsupp.single 6 1)
    set b0 := B.coeff (Finsupp.single 0 1); set b4 := B.coeff (Finsupp.single 4 1)
    set b5 := B.coeff (Finsupp.single 5 1); set b6 := B.coeff (Finsupp.single 6 1)
    -- From `sl2D2 A = L2 * A`, compare coeffs of `X_k^2` and `X_i X_j`!
    -- Even faster: `L2` has totalDegree `≤ 1` and vars `⊆ evenSlots` (by evaluating off `evenSlots`),
    -- and for any `i ∈ evenSlots`, coeff of `X_i^2` in `L2 * A` is `L2.coeff (single i 1) * a_i = a_i`,
    -- and coeff of `X_i X_j` (`i ≠ j`) is `L2.coeff (single i 1) * a_j + L2.coeff (single j 1) * a_i = 0`!
    have hL2_pair : ∀ (F : MvPolynomial (Fin 8) K) (f : Fin 8 → K),
        F = C (f 0) * X 0 + C (f 4) * X 4 + C (f 5) * X 5 + C (f 6) * X 6 →
        sl2D2 evenSlots F = L2 * F →
        (∀ i ∈ evenSlots, L2.coeff (Finsupp.single i 1) * f i = f i) ∧
        (∀ i ∈ evenSlots, ∀ j ∈ evenSlots, i ≠ j →
          L2.coeff (Finsupp.single i 1) * f j + L2.coeff (Finsupp.single j 1) * f i = 0) := by
      intro F f hF hLF
      have hD2F := hD2_lin F (f 0) (f 4) (f 5) (f 6) hF
      rw [hD2F, hF] at hLF
      have hcoeff_LF : ∀ m : Fin 8 →₀ ℕ,
          (L2 * (C (f 0) * X 0 + C (f 4) * X 4 + C (f 5) * X 5 + C (f 6) * X 6)).coeff m =
            (if 0 ∈ m.support then L2.coeff (m - Finsupp.single 0 1) * f 0 else 0) +
            (if 4 ∈ m.support then L2.coeff (m - Finsupp.single 4 1) * f 4 else 0) +
            (if 5 ∈ m.support then L2.coeff (m - Finsupp.single 5 1) * f 5 else 0) +
            (if 6 ∈ m.support then L2.coeff (m - Finsupp.single 6 1) * f 6 else 0) := by
        intro m
        have hterm : ∀ (k : Fin 8), (L2 * (C (f k) * X k)).coeff m =
            if k ∈ m.support then L2.coeff (m - Finsupp.single k 1) * f k else 0 := fun k ↦ by
          rw [show L2 * (C (f k) * X k) = (L2 * C (f k)) * X k by ring, MvPolynomial.coeff_mul_X']
          split_ifs with hk
          · rw [mul_comm, MvPolynomial.coeff_C_mul, mul_comm]
          · rfl
        rw [mul_add, mul_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hterm 0, hterm 4, hterm 5, hterm 6]
      have hX2 : ∀ (k : Fin 8) (m : Fin 8 →₀ ℕ),
          (C (f k) * (X k : MvPolynomial (Fin 8) K) ^ 2).coeff m =
            if Finsupp.single k 2 = m then f k else 0 := fun k m ↦ by
        rw [MvPolynomial.coeff_C_mul, show (X k : MvPolynomial (Fin 8) K) ^ 2 =
          monomial (Finsupp.single k 2) 1 by simp [monomial_eq], coeff_monomial]
        split_ifs <;> ring
      constructor
      · intro i hi
        have h1 := congrArg (fun r : MvPolynomial (Fin 8) K ↦ r.coeff (Finsupp.single i 2)) hLF
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          hX2 0, hX2 4, hX2 5, hX2 6, hcoeff_LF] at h1
        have hso : i = 0 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
          have : i ∈ ({0, 4, 5, 6} : Finset (Fin 8)) := hi; simp at this; tauto
        have hne2_s : ∀ a b : Fin 8, a ≠ b → Finsupp.single a (2 : ℕ) ≠ Finsupp.single b 2 :=
          fun a b hab h ↦ hab ((Finsupp.single_left_inj (by norm_num : (2 : ℕ) ≠ 0)).mp h)
        have hsub21 : ∀ k : Fin 8, Finsupp.single k (2 : ℕ) - Finsupp.single k 1 = Finsupp.single k 1 :=
          fun k ↦ by ext v; by_cases hv : v = k <;> simp [hv]
        rcases hso with rfl | rfl | rfl | rfl
        · simp only [Finsupp.mem_support_iff, Finsupp.single_apply,
            show (0 : Fin 8) ≠ 4 by decide, show (0 : Fin 8) ≠ 5 by decide, show (0 : Fin 8) ≠ 6 by decide,
            hne2_s 4 0 (by decide), hne2_s 5 0 (by decide), hne2_s 6 0 (by decide), hsub21,
            show (2 : ℕ) ≠ 0 by norm_num, ne_eq, not_true_eq_false, ↓reduceIte, add_zero] at h1
          exact h1.symm
        · simp only [Finsupp.mem_support_iff, Finsupp.single_apply,
            show (4 : Fin 8) ≠ 0 by decide, show (4 : Fin 8) ≠ 5 by decide,
            show (4 : Fin 8) ≠ 6 by decide, hne2_s 0 4 (by decide), hne2_s 5 4 (by decide), hne2_s 6 4 (by decide), hsub21,
            show (2 : ℕ) ≠ 0 by norm_num, ne_eq, not_true_eq_false, ↓reduceIte, add_zero, zero_add] at h1
          exact h1.symm
        · simp only [Finsupp.mem_support_iff, Finsupp.single_apply,
            show (5 : Fin 8) ≠ 0 by decide,
            show (5 : Fin 8) ≠ 4 by decide, show (5 : Fin 8) ≠ 6 by decide, hne2_s 0 5 (by decide), hne2_s 4 5 (by decide), hne2_s 6 5 (by decide), hsub21,
            show (2 : ℕ) ≠ 0 by norm_num, ne_eq, not_true_eq_false, ↓reduceIte, add_zero, zero_add] at h1
          exact h1.symm
        · simp only [Finsupp.mem_support_iff, Finsupp.single_apply,
            show (6 : Fin 8) ≠ 0 by decide, show (6 : Fin 8) ≠ 4 by decide, show (6 : Fin 8) ≠ 5 by decide,
            hne2_s 0 6 (by decide), hne2_s 4 6 (by decide), hne2_s 5 6 (by decide), hsub21,
            show (2 : ℕ) ≠ 0 by norm_num, ne_eq, not_true_eq_false, ↓reduceIte, add_zero, zero_add] at h1
          exact h1.symm
      · intro i hi j hj hij
        have h1 := congrArg (fun r : MvPolynomial (Fin 8) K ↦ r.coeff (Finsupp.single i 1 + Finsupp.single j 1)) hLF
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          hX2 0, hX2 4, hX2 5, hX2 6, hcoeff_LF] at h1
        have hne2 : ∀ k : Fin 8, Finsupp.single k 2 ≠ Finsupp.single i 1 + Finsupp.single j 1 := fun k h ↦ by
          have hk := congrArg (fun n : Fin 8 →₀ ℕ ↦ n k) h
          simp only [Finsupp.single_eq_same, Finsupp.add_apply, Finsupp.single_apply] at hk
          split_ifs at hk <;> omega
        rw [ite_eq_right (hne2 0), ite_eq_right (hne2 4), ite_eq_right (hne2 5), ite_eq_right (hne2 6)] at h1
        have hsub_ij : ∀ a b : Fin 8, a ≠ b →
            (Finsupp.single a 1 + Finsupp.single b 1) - Finsupp.single a 1 = Finsupp.single b 1 :=
          fun a b hab ↦ by
            ext v; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
            split_ifs <;> omega
        have hsub_ji : ∀ a b : Fin 8, a ≠ b →
            (Finsupp.single a 1 + Finsupp.single b 1) - Finsupp.single b 1 = Finsupp.single a 1 :=
          fun a b hab ↦ by
            ext v; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
            split_ifs <;> omega
        have hmem_k : ∀ k : Fin 8, (k ∈ (Finsupp.single i 1 + Finsupp.single j 1).support) ↔ (k = i ∨ k = j) :=
          fun k ↦ by
            rw [Finsupp.mem_support_iff, Finsupp.add_apply]
            by_cases hki : k = i
            · subst hki; simp
            · by_cases hkj : k = j
              · subst hkj; simp
              · simp [hki, hkj]
        have hi_so : i = 0 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
          have : i ∈ ({0, 4, 5, 6} : Finset (Fin 8)) := hi; simp at this; tauto
        have hj_so : j = 0 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by
          have : j ∈ ({0, 4, 5, 6} : Finset (Fin 8)) := hj; simp at this; tauto
        rcases hi_so with rfl | rfl | rfl | rfl <;> rcases hj_so with rfl | rfl | rfl | rfl
        all_goals first
          | exact absurd rfl hij
          | (simp only [hmem_k, hsub_ij _ _ hij, hsub_ji _ _ hij,
              show (0 : Fin 8) ≠ 4 by decide, show (0 : Fin 8) ≠ 5 by decide, show (0 : Fin 8) ≠ 6 by decide,
              show (4 : Fin 8) ≠ 0 by decide, show (4 : Fin 8) ≠ 5 by decide, show (4 : Fin 8) ≠ 6 by decide,
              show (5 : Fin 8) ≠ 0 by decide, show (5 : Fin 8) ≠ 4 by decide, show (5 : Fin 8) ≠ 6 by decide,
              show (6 : Fin 8) ≠ 0 by decide, show (6 : Fin 8) ≠ 4 by decide, show (6 : Fin 8) ≠ 5 by decide,
              or_true, or_false, ↓reduceIte, add_zero, zero_add] at h1
             linear_combination -h1)
    let fA : Fin 8 → K := fun k ↦ A.coeff (Finsupp.single k 1)
    let fB : Fin 8 → K := fun k ↦ B.coeff (Finsupp.single k 1)
    obtain ⟨hA_diag, hA_off⟩ := hL2_pair A fA hA_lin (by rw [hL2A, mul_comm])
    obtain ⟨hB_diag, hB_off⟩ := hL2_pair B fB hB_lin hL2B
    -- For EVERY `i ∈ evenSlots`, EITHER `fA i ≠ 0` OR `fB i ≠ 0` (else `∂_i A = ∂_i B = 0`, contradicting `hdep i`)!
    have hnonz : ∀ i ∈ evenSlots, fA i ≠ 0 ∨ fB i ≠ 0 := fun i hi ↦ by
      by_contra hall; push Not at hall
      have hpd_lin : ∀ (F : MvPolynomial (Fin 8) K) (f : Fin 8 → K),
          F = C (f 0) * X 0 + C (f 4) * X 4 + C (f 5) * X 5 + C (f 6) * X 6 →
          pderiv i F = C (f i) := by
        intro F f hF
        have hi_so : i = 0 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
          have : i ∈ ({0, 4, 5, 6} : Finset (Fin 8)) := hi; simp at this; tauto
        rw [hF]
        rcases hi_so with rfl | rfl | rfl | rfl <;>
          simp [Derivation.leibniz, pderiv_X]
      apply hdep i hi
      rw [hpd_lin A fA hA_lin, hpd_lin B fB hB_lin, hall.1, hall.2, map_zero, mul_zero, mul_zero, sub_self]
    -- Therefore `L2.coeff (single i 1) = 1` for EVERY `i ∈ evenSlots`!!
    have hL2_one : ∀ i ∈ evenSlots, L2.coeff (Finsupp.single i 1) = 1 := fun i hi ↦ by
      rcases hnonz i hi with ha | hb
      · exact mul_right_cancel₀ ha (by simpa using hA_diag i hi)
      · exact mul_right_cancel₀ hb (by simpa using hB_diag i hi)
    -- Plug `L2 = 1` into `hA_off` for pairs `(0, 4)`, `(0, 5)`, `(4, 5)`: `fA 0 + fA 4 = 0`, `fA 0 + fA 5 = 0`, `fA 4 + fA 5 = 0` ⇒ `fA = 0`!
    have h04 := hA_off 0 (by decide) 4 (by decide) (by decide)
    have h05 := hA_off 0 (by decide) 5 (by decide) (by decide)
    have h45 := hA_off 4 (by decide) 5 (by decide) (by decide)
    have h06 := hA_off 0 (by decide) 6 (by decide) (by decide)
    rw [hL2_one 0 (by decide), hL2_one 4 (by decide), one_mul, one_mul] at h04
    rw [hL2_one 0 (by decide), hL2_one 5 (by decide), one_mul, one_mul] at h05
    rw [hL2_one 4 (by decide), hL2_one 5 (by decide), one_mul, one_mul] at h45
    rw [hL2_one 0 (by decide), hL2_one 6 (by decide), one_mul, one_mul] at h06
    have hf0 : fA 0 = 0 := by
      have h2 : (2 : K) ≠ 0 := by norm_num
      apply mul_left_cancel₀ h2; linear_combination h04 + h05 - h45
    have hf4 : fA 4 = 0 := by linear_combination h04 - hf0
    have hf5 : fA 5 = 0 := by linear_combination h05 - hf0
    have hf6 : fA 6 = 0 := by linear_combination h06 - hf0
    apply hA0
    rw [hA_lin]
    change C (fA 0) * X 0 + C (fA 4) * X 4 + C (fA 5) * X 5 + C (fA 6) * X 6 = 0
    rw [hf0, hf4, hf5, hf6]; simp
  · -- `d = 2`: `mem_span_crE1_crE2_of_sl2` IMMEDIATELY!
    rw [hlam_eq] at hD1A hD1B
    exact ⟨mem_span_crE1_crE2_of_sl2 hA_MA hA_vars hD0A (by simpa using hD1A),
           mem_span_crE1_crE2_of_sl2 hB_MA hB_vars hD0B (by simpa using hD1B)⟩
  · -- `d = 3`: no nonzero translation-invariant multiaffine cubic in 4 variables!
    exfalso
    let m0 : Fin 8 →₀ ℕ := Finsupp.single 4 1 + Finsupp.single 5 1 + Finsupp.single 6 1
    let m4 : Fin 8 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 5 1 + Finsupp.single 6 1
    let m5 : Fin 8 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 4 1 + Finsupp.single 6 1
    let m6 : Fin 8 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 4 1 + Finsupp.single 5 1
    have hsupp : A.support ⊆ {m0, m4, m5, m6} := by
      intro m hm
      have h3 := hhom A hA_vars hD1A m hm
      have hm_le : ∀ v : Fin 8, m v ≤ 1 := fun v ↦
        (degreeOf_eq_sup v A ▸ Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n v) hm).trans (hA_MA v)
      have hm_out : ∀ v : Fin 8, v ∉ evenSlots → m v = 0 := fun v hv ↦ by
        by_contra hne
        exact hv (hA_vars ((mem_vars_iff_mem_support v).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hne⟩))
      have hsum3 : m 0 + m 4 + m 5 + m 6 = 3 := by
        have hsub : m.support ⊆ evenSlots := fun v hv ↦
          hA_vars ((mem_vars_iff_mem_support v).mpr ⟨m, hm, hv⟩)
        have h1 : m.sum (fun _ e ↦ e) = ∑ v ∈ evenSlots, m v := by
          rw [Finsupp.sum]
          refine Finset.sum_subset hsub fun k _ hk ↦ Finsupp.notMem_support_iff.mp hk
        rw [h1] at h3
        simpa [evenSlots, Finset.sum_insert, Finset.sum_singleton, add_assoc] using h3
      have h0 := hm_le 0; have h4 := hm_le 4; have h5 := hm_le 5; have h6 := hm_le 6
      have h1 := hm_out 1 (by decide); have h2 := hm_out 2 (by decide)
      have h3' := hm_out 3 (by decide); have h7 := hm_out 7 (by decide)
      have hfin8 : ∀ v : Fin 8, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by decide
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases h0z : m 0 = 0
      · left; ext v; rcases hfin8 v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [m0, h0z, h1, h2, h3', h7] <;> omega
      · by_cases h4z : m 4 = 0
        · right; left; ext v; rcases hfin8 v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [m4, h4z, h1, h2, h3', h7] <;> omega
        · by_cases h5z : m 5 = 0
          · right; right; left; ext v; rcases hfin8 v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp [m5, h5z, h1, h2, h3', h7] <;> omega
          · right; right; right; ext v; rcases hfin8 v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp [m6, h1, h2, h3', h7] <;> omega
    have hcoeff_D0 : ∀ m : Fin 8 →₀ ℕ,
        A.coeff (m + Finsupp.single 0 1) * ((m 0 : K) + 1) +
        A.coeff (m + Finsupp.single 4 1) * ((m 4 : K) + 1) +
        A.coeff (m + Finsupp.single 5 1) * ((m 5 : K) + 1) +
        A.coeff (m + Finsupp.single 6 1) * ((m 6 : K) + 1) = 0 := fun m ↦ by
      have h := congrArg (fun r : MvPolynomial (Fin 8) K ↦ r.coeff m) hD0A
      rw [sl2D0, MvPolynomial.coeff_sum, show ((0 : MvPolynomial (Fin 8) K).coeff m) = 0 from by simp,
        show (evenSlots : Finset (Fin 8)) = {0, 4, 5, 6} by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton] at h
      simp only [coeff_pderiv] at h; linear_combination h
    have hnot : ∀ m : Fin 8 →₀ ℕ, m ≠ m0 → m ≠ m4 → m ≠ m5 → m ≠ m6 → A.coeff m = 0 := by
      intro m h0 h4 h5 h6; apply notMem_support_iff.mp; intro hm
      have := hsupp hm; simp [h0, h4, h5, h6] at this
    have he56 := hcoeff_D0 (Finsupp.single 5 1 + Finsupp.single 6 1)
    have he46 := hcoeff_D0 (Finsupp.single 4 1 + Finsupp.single 6 1)
    have he45 := hcoeff_D0 (Finsupp.single 4 1 + Finsupp.single 5 1)
    have he06 := hcoeff_D0 (Finsupp.single 0 1 + Finsupp.single 6 1)
    have hne_val : ∀ {a b : Fin 8 →₀ ℕ} (v : Fin 8), a v ≠ b v → a ≠ b := fun v hv h ↦ hv (congrArg (· v) h)
    -- Evaluate the 4 linear equations on `(A.coeff m0, A.coeff m4, A.coeff m5, A.coeff m6)`:
    have h1 : A.coeff m4 + A.coeff m0 = 0 := by
      rw [show Finsupp.single 5 1 + Finsupp.single 6 1 + Finsupp.single 0 1 = m4 from by ext v; simp [m4]; omega,
        show Finsupp.single 5 1 + Finsupp.single 6 1 + Finsupp.single 4 1 = m0 from by ext v; simp [m0]; omega,
        hnot (Finsupp.single 5 1 + Finsupp.single 6 1 + Finsupp.single 5 1)
          (hne_val 5 (by simp [m0])) (hne_val 5 (by simp [m4])) (hne_val 5 (by simp [m5])) (hne_val 5 (by simp [m6])),
        hnot (Finsupp.single 5 1 + Finsupp.single 6 1 + Finsupp.single 6 1)
          (hne_val 6 (by simp [m0])) (hne_val 6 (by simp [m4])) (hne_val 6 (by simp [m5])) (hne_val 6 (by simp [m6]))] at he56
      simp at he56; linear_combination he56
    have h2 : A.coeff m5 + A.coeff m0 = 0 := by
      rw [show Finsupp.single 4 1 + Finsupp.single 6 1 + Finsupp.single 0 1 = m5 from by ext v; simp [m5]; omega,
        show Finsupp.single 4 1 + Finsupp.single 6 1 + Finsupp.single 5 1 = m0 from by ext v; simp [m0]; omega,
        hnot (Finsupp.single 4 1 + Finsupp.single 6 1 + Finsupp.single 4 1)
          (hne_val 4 (by simp [m0])) (hne_val 4 (by simp [m4])) (hne_val 4 (by simp [m5])) (hne_val 4 (by simp [m6])),
        hnot (Finsupp.single 4 1 + Finsupp.single 6 1 + Finsupp.single 6 1)
          (hne_val 6 (by simp [m0])) (hne_val 6 (by simp [m4])) (hne_val 6 (by simp [m5])) (hne_val 6 (by simp [m6]))] at he46
      simp at he46; linear_combination he46
    have h3 : A.coeff m6 + A.coeff m0 = 0 := by
      rw [show Finsupp.single 4 1 + Finsupp.single 5 1 + Finsupp.single 0 1 = m6 from by ext v; simp [m6]; omega,
        show Finsupp.single 4 1 + Finsupp.single 5 1 + Finsupp.single 6 1 = m0 from by ext v; simp [m0],
        hnot (Finsupp.single 4 1 + Finsupp.single 5 1 + Finsupp.single 4 1)
          (hne_val 4 (by simp [m0])) (hne_val 4 (by simp [m4])) (hne_val 4 (by simp [m5])) (hne_val 4 (by simp [m6])),
        hnot (Finsupp.single 4 1 + Finsupp.single 5 1 + Finsupp.single 5 1)
          (hne_val 5 (by simp [m0])) (hne_val 5 (by simp [m4])) (hne_val 5 (by simp [m5])) (hne_val 5 (by simp [m6]))] at he45
      simp at he45; linear_combination he45
    have h4 : A.coeff m5 + A.coeff m4 = 0 := by
      rw [show Finsupp.single 0 1 + Finsupp.single 6 1 + Finsupp.single 4 1 = m5 from by ext v; simp [m5]; omega,
        show Finsupp.single 0 1 + Finsupp.single 6 1 + Finsupp.single 5 1 = m4 from by ext v; simp [m4]; omega,
        hnot (Finsupp.single 0 1 + Finsupp.single 6 1 + Finsupp.single 0 1)
          (hne_val 0 (by simp [m0])) (hne_val 0 (by simp [m4])) (hne_val 0 (by simp [m5])) (hne_val 0 (by simp [m6])),
        hnot (Finsupp.single 0 1 + Finsupp.single 6 1 + Finsupp.single 6 1)
          (hne_val 6 (by simp [m0])) (hne_val 6 (by simp [m4])) (hne_val 6 (by simp [m5])) (hne_val 6 (by simp [m6]))] at he06
      simp at he06; linear_combination he06
    have hc0 : A.coeff m0 = 0 := by
      have h2ne : (2 : K) ≠ 0 := by norm_num
      apply mul_left_cancel₀ h2ne; linear_combination h1 + h2 - h4
    have hc4 : A.coeff m4 = 0 := by linear_combination h1 - hc0
    have hc5 : A.coeff m5 = 0 := by linear_combination h2 - hc0
    have hc6 : A.coeff m6 = 0 := by linear_combination h3 - hc0
    apply hA0
    ext m
    rw [AddMonoidAlgebra.coeff_zero]
    by_cases h0' : m = m0; · subst h0'; exact hc0
    by_cases h4' : m = m4; · subst h4'; exact hc4
    by_cases h5' : m = m5; · subst h5'; exact hc5
    by_cases h6' : m = m6; · subst h6'; exact hc6
    exact hnot m h0' h4' h5' h6'
  · -- `d = 4`: `A = c * X₀ X₄ X₅ X₆` has `sl2D0 A = 0` ⇒ `c = 0`, contradicting `A ≠ 0`!
    exfalso
    let mAll : Fin 8 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 4 1 + Finsupp.single 5 1 + Finsupp.single 6 1
    have hsupp : A.support ⊆ {mAll} := by
      intro m hm
      have h4 := hhom A hA_vars hD1A m hm
      have hm_le : ∀ v : Fin 8, m v ≤ 1 := fun v ↦
        (degreeOf_eq_sup v A ▸ Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n v) hm).trans (hA_MA v)
      have hm_out : ∀ v : Fin 8, v ∉ evenSlots → m v = 0 := fun v hv ↦ by
        by_contra hne
        exact hv (hA_vars ((mem_vars_iff_mem_support v).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hne⟩))
      have hsum4 : m 0 + m 4 + m 5 + m 6 = 4 := by
        have hsub : m.support ⊆ evenSlots := fun v hv ↦
          hA_vars ((mem_vars_iff_mem_support v).mpr ⟨m, hm, hv⟩)
        have h1 : m.sum (fun _ e ↦ e) = ∑ v ∈ evenSlots, m v := by
          rw [Finsupp.sum]
          refine Finset.sum_subset hsub fun k _ hk ↦ Finsupp.notMem_support_iff.mp hk
        rw [h1] at h4
        simpa [evenSlots, Finset.sum_insert, Finset.sum_singleton, add_assoc] using h4
      have h0 := hm_le 0; have h4' := hm_le 4; have h5 := hm_le 5; have h6 := hm_le 6
      have h1 := hm_out 1 (by decide); have h2 := hm_out 2 (by decide)
      have h3 := hm_out 3 (by decide); have h7 := hm_out 7 (by decide)
      have hfin8 : ∀ v : Fin 8, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by decide
      rw [Finset.mem_singleton]
      ext v; rcases hfin8 v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [mAll, h1, h2, h3, h7] <;> omega
    have hnot : ∀ m : Fin 8 →₀ ℕ, m ≠ mAll → A.coeff m = 0 := fun m hm ↦ by
      apply notMem_support_iff.mp; intro hmem; exact hm (Finset.mem_singleton.mp (hsupp hmem))
    have hc := congrArg (fun r : MvPolynomial (Fin 8) K ↦
      r.coeff (Finsupp.single 4 1 + Finsupp.single 5 1 + Finsupp.single 6 1)) hD0A
    rw [sl2D0, MvPolynomial.coeff_sum, show ((0 : MvPolynomial (Fin 8) K).coeff _) = 0 from by simp,
      show (evenSlots : Finset (Fin 8)) = {0, 4, 5, 6} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at hc
    simp only [coeff_pderiv] at hc
    have hne_val : ∀ {a b : Fin 8 →₀ ℕ} (v : Fin 8), a v ≠ b v → a ≠ b := fun v hv h ↦ hv (congrArg (· v) h)
    rw [show Finsupp.single 4 1 + Finsupp.single 5 1 + Finsupp.single 6 1 + Finsupp.single 0 1 = mAll from by
        ext v; simp [mAll]; omega,
      hnot (Finsupp.single 4 1 + Finsupp.single 5 1 + Finsupp.single 6 1 + Finsupp.single 4 1)
        (hne_val 4 (by simp only [Finsupp.add_apply, Finsupp.single_apply, mAll]; decide)),
      hnot (Finsupp.single 4 1 + Finsupp.single 5 1 + Finsupp.single 6 1 + Finsupp.single 5 1)
        (hne_val 5 (by simp only [Finsupp.add_apply, Finsupp.single_apply, mAll]; decide)),
      hnot (Finsupp.single 4 1 + Finsupp.single 5 1 + Finsupp.single 6 1 + Finsupp.single 6 1)
        (hne_val 6 (by simp only [Finsupp.add_apply, Finsupp.single_apply, mAll]; decide))] at hc
    simp at hc
    apply hA0
    ext m; rw [AddMonoidAlgebra.coeff_zero]
    by_cases hm : m = mAll
    · subst hm; exact hc
    · exact hnot m hm

/-- Odd analogue of `sl2_inv_even_span_crE1_crE2`: transported via `revPoly`! -/
theorem sl2_inv_odd_span_crO1_crO2 [CharZero K] {C_p D : MvPolynomial (Fin 8) K}
    (hC_MA : PolyMA C_p) (hD_MA : PolyMA D)
    (hC_vars : C_p.vars ⊆ oddSlots) (hD_vars : D.vars ⊆ oddSlots)
    (hcop : IsRelPrime C_p D) (hC0 : C_p ≠ 0) (hD0 : D ≠ 0)
    (hdep : ∀ s ∈ oddSlots, C_p * pderiv s D - D * pderiv s C_p ≠ 0)
    (hD0_eq : C_p * sl2D0 oddSlots D = D * sl2D0 oddSlots C_p)
    (hD1_eq : C_p * sl2D1 oddSlots D = D * sl2D1 oddSlots C_p)
    (hD2_eq : C_p * sl2D2 oddSlots D = D * sl2D2 oddSlots C_p) :
    (∃ α β : K, C_p = C α * crO1 + C β * crO2) ∧ (∃ α β : K, D = C α * crO1 + C β * crO2) := by
  let A := CornerReversal.revPoly D
  let B := CornerReversal.revPoly C_p
  have hrev_even : evenSlots.image Fin.rev = oddSlots := by decide
  have hrev_pderiv : ∀ (k : Fin 8) (F : MvPolynomial (Fin 8) K),
      pderiv k (CornerReversal.revPoly F) = CornerReversal.revPoly (pderiv (Fin.rev k) F) := fun k F ↦ by
    have h1 := rename_pderiv_of_injective Fin.rev_injective (Fin.rev k) F
    rw [Fin.rev_rev] at h1; exact h1.symm
  have hrev_D0 : ∀ F : MvPolynomial (Fin 8) K, sl2D0 evenSlots (CornerReversal.revPoly F) =
      CornerReversal.revPoly (sl2D0 oddSlots F) := fun F ↦ by
    rw [sl2D0, sl2D0, ← hrev_even, Finset.sum_image (fun a _ b _ h ↦ Fin.rev_injective h)]
    simp only [CornerReversal.revPoly, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hrev_pderiv k F
  have hrev_D1 : ∀ F : MvPolynomial (Fin 8) K, sl2D1 evenSlots (CornerReversal.revPoly F) =
      CornerReversal.revPoly (sl2D1 oddSlots F) := fun F ↦ by
    rw [sl2D1, sl2D1, ← hrev_even, Finset.sum_image (fun a _ b _ h ↦ Fin.rev_injective h)]
    simp only [CornerReversal.revPoly, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, rename_X, Fin.rev_rev]; exact congrArg (X k * ·) (hrev_pderiv k F)
  have hrev_D2 : ∀ F : MvPolynomial (Fin 8) K, sl2D2 evenSlots (CornerReversal.revPoly F) =
      CornerReversal.revPoly (sl2D2 oddSlots F) := fun F ↦ by
    rw [sl2D2, sl2D2, ← hrev_even, Finset.sum_image (fun a _ b _ h ↦ Fin.rev_injective h)]
    simp only [CornerReversal.revPoly, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_pow, rename_X, Fin.rev_rev]; exact congrArg (X k ^ 2 * ·) (hrev_pderiv k F)
  have hcopAB : IsRelPrime A B := by
    intro r hrA hrB
    have hrD : CornerReversal.revPoly r ∣ D := by
      obtain ⟨q, hq⟩ := hrA
      refine ⟨CornerReversal.revPoly q, ?_⟩
      have h1 := congrArg CornerReversal.revPoly hq
      rwa [CornerReversal.revPoly_revPoly, CornerReversal.revPoly, map_mul] at h1
    have hrC : CornerReversal.revPoly r ∣ C_p := by
      obtain ⟨q, hq⟩ := hrB
      refine ⟨CornerReversal.revPoly q, ?_⟩
      have h1 := congrArg CornerReversal.revPoly hq
      rwa [CornerReversal.revPoly_revPoly, CornerReversal.revPoly, map_mul] at h1
    have hu := hcop hrC hrD
    obtain ⟨u, hu'⟩ := isUnit_iff_exists_inv.mp hu
    refine isUnit_iff_exists_inv.mpr ⟨CornerReversal.revPoly u, ?_⟩
    have h1 := congrArg CornerReversal.revPoly hu'
    simp only [CornerReversal.revPoly, map_mul, map_one] at h1
    rwa [show rename Fin.rev (rename Fin.rev r) = r from CornerReversal.revPoly_revPoly r] at h1
  obtain ⟨⟨αD, βD, hA_eq⟩, ⟨αC, βC, hB_eq⟩⟩ := sl2_inv_even_span_crE1_crE2
    (CornerReversal.polyMA_revPoly hD_MA) (CornerReversal.polyMA_revPoly hC_MA)
    (fun v hv ↦ by have := hD_vars (CornerReversal.mem_vars_revPoly.mp hv); fin_cases v <;> simp_all [evenSlots, oddSlots, Fin.rev])
    (fun v hv ↦ by have := hC_vars (CornerReversal.mem_vars_revPoly.mp hv); fin_cases v <;> simp_all [evenSlots, oddSlots, Fin.rev])
    hcopAB
    (fun h ↦ hD0 (by rw [← CornerReversal.revPoly_revPoly D, h]; simp [CornerReversal.revPoly]))
    (fun h ↦ hC0 (by rw [← CornerReversal.revPoly_revPoly C_p, h]; simp [CornerReversal.revPoly]))
    (fun s hs h0 ↦ hdep (Fin.rev s) (by fin_cases s <;> simp_all [evenSlots, oddSlots, Fin.rev]) (by
      have h0' : CornerReversal.revPoly C_p * CornerReversal.revPoly (pderiv (Fin.rev s) D) -
          CornerReversal.revPoly D * CornerReversal.revPoly (pderiv (Fin.rev s) C_p) = 0 := by
        simpa only [A, B, hrev_pderiv] using h0
      have h1 := congrArg CornerReversal.revPoly h0'
      simp only [CornerReversal.revPoly, map_sub, map_mul, map_zero] at h1
      simpa only [show rename Fin.rev (rename Fin.rev C_p) = C_p from CornerReversal.revPoly_revPoly C_p,
        show rename Fin.rev (rename Fin.rev D) = D from CornerReversal.revPoly_revPoly D,
        show rename Fin.rev (rename Fin.rev (pderiv (Fin.rev s) D)) = pderiv (Fin.rev s) D from CornerReversal.revPoly_revPoly _,
        show rename Fin.rev (rename Fin.rev (pderiv (Fin.rev s) C_p)) = pderiv (Fin.rev s) C_p from CornerReversal.revPoly_revPoly _] using h1))
    (by rw [hrev_D0, hrev_D0]; simpa only [A, B, CornerReversal.revPoly, map_mul] using congrArg CornerReversal.revPoly hD0_eq)
    (by rw [hrev_D1, hrev_D1]; simpa only [A, B, CornerReversal.revPoly, map_mul] using congrArg CornerReversal.revPoly hD1_eq)
    (by rw [hrev_D2, hrev_D2]; simpa only [A, B, CornerReversal.revPoly, map_mul] using congrArg CornerReversal.revPoly hD2_eq)
  have hE1 : CornerReversal.revPoly (crE1 : MvPolynomial (Fin 8) K) = crO1 := by
    simp only [CornerReversal.revPoly, crE1, crO1, map_mul, map_sub, rename_X]
    change (X 7 - X 3) * (X 2 - X 1) = (X 1 - X 2) * (X 3 - X 7); ring
  have hE2 : CornerReversal.revPoly (crE2 : MvPolynomial (Fin 8) K) = crO2 := by
    simp only [CornerReversal.revPoly, crE2, crO2, map_mul, map_sub, rename_X]
    change (X 7 - X 2) * (X 3 - X 1) = (X 1 - X 3) * (X 2 - X 7); ring
  refine ⟨⟨αC, βC, ?_⟩, ⟨αD, βD, ?_⟩⟩
  · have h := congrArg CornerReversal.revPoly hB_eq
    rw [CornerReversal.revPoly_revPoly] at h
    simpa only [CornerReversal.revPoly, map_add, map_mul, rename_C, ← hE1, ← hE2] using h
  · have h := congrArg CornerReversal.revPoly hA_eq
    rw [CornerReversal.revPoly_revPoly] at h
    simpa only [CornerReversal.revPoly, map_add, map_mul, rename_C, ← hE1, ← hE2] using h

end

end IntegrableSystems.CubeType.O2Direct
