module

public import IntegrableSystems.Classification.O2Direct.ParityRank2
public import IntegrableSystems.Classification.O2DirectPhase2.Phase2Main

/-!
# Phase 3 (`W2BlowupBase`): The 64-Dimensional Space `W₂ = E₈ ⊗ O₈` and Canonical Decomposition

Foundation for the zero-Singular, pure-kernel 3-vertex blowup classification of
`W₂ = E₈ ⊗ O₈ = {P multi-affine : P|_{X₁=X₂=X₃} = 0 ∧ P|_{X₄=X₅=X₆} = 0}` directly into
`ParityRankLE2 P` (and hence `O2TriRankLE2 P` and `IrrClass P`).

## Main contents
* `VanishOddDiag P`, `VanishEvenDiag P`, `MemW2 P`: intrinsic diagonal-vanishing predicates.
* Full invariance: `memW2_C_mul`, `memW2_revPoly`, `memW2_rename_gen_two`, `memW2_cubePull_const`.
* `w2OddCoeff P : Fin 8 → MvPolynomial (Fin 8) K`: the 8 canonical even-slot coefficients
  `C₀, …, C₇ ∈ K[X₀, X₄, X₅, X₆]`.
* `w2_odd_expansion`: exact identity
  `P = (X 1 - X 3) * (C 0 + C 1 * X 2 + C 2 * X 7 + C 3 * X 2 * X 7)
     + (X 2 - X 3) * (C 4 + C 5 * X 1 + C 6 * X 7 + C 7 * X 1 * X 7)`
  for every multi-affine `P` with `VanishOddDiag P`, with `PolyMA (C i)`, `(C i).vars ⊆ evenSlots`,
  and `VanishEvenDiag P → VanishEvenDiag (C i)`.
* `w2_even_expansion`: exact dual expansion in `E₈` for any multi-affine even-slot polynomial
  vanishing on `X₄ = X₅ = X₆`.
* `w2A1`, `w2B1`, `w2A2`, `w2B2` (`∈ K[X₀, X₁, X₄, X₅, X₆]` using `X 1` as the diagonal parameter `a`)
  and exact face-pair specializations (`X₁ = X₂ = a`, `X₁ = X₃ = a`, `X₂ = X₃ = a`) plus the
  3-vertex blowup identity.

Dependency discipline: ZERO import of `CubeTypeO2MainProof`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open O2MainConditional O2Thm5Statement O2ListLevelTwist CornerReversal ParityPencil Symmetry

noncomputable section

variable {K : Type*} [Field K]

/-! ## §1. Intrinsic Diagonal-Vanishing Predicates and Symmetries -/

/-- `P` vanishes identically on the 3-way odd diagonal `X₁ = X₂ = X₃`. -/
def VanishOddDiag (P : MvPolynomial (Fin 8) K) : Prop :=
  aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6, X 7] : Fin 8 → MvPolynomial (Fin 8) K) P = 0

/-- `P` vanishes identically on the 3-way even diagonal `X₄ = X₅ = X₆`. -/
def VanishEvenDiag (P : MvPolynomial (Fin 8) K) : Prop :=
  aeval (![X 0, X 1, X 2, X 3, X 4, X 4, X 4, X 7] : Fin 8 → MvPolynomial (Fin 8) K) P = 0

/-- The 64-dimensional space `W₂ = E₈ ⊗ O₈`: multi-affine polynomials vanishing on both
3-way face diagonals `X₁ = X₂ = X₃` and `X₄ = X₅ = X₆`. -/
def MemW2 (P : MvPolynomial (Fin 8) K) : Prop :=
  VanishOddDiag P ∧ VanishEvenDiag P

theorem vanishOddDiag_C_mul (κ : K) {P : MvPolynomial (Fin 8) K} (h : VanishOddDiag P) :
    VanishOddDiag (C κ * P) := by
  simp only [VanishOddDiag, map_mul, aeval_C]
  rw [h, mul_zero]

theorem vanishEvenDiag_C_mul (κ : K) {P : MvPolynomial (Fin 8) K} (h : VanishEvenDiag P) :
    VanishEvenDiag (C κ * P) := by
  simp only [VanishEvenDiag, map_mul, aeval_C]
  rw [h, mul_zero]

theorem memW2_C_mul (κ : K) {P : MvPolynomial (Fin 8) K} (h : MemW2 P) :
    MemW2 (C κ * P) :=
  ⟨vanishOddDiag_C_mul κ h.1, vanishEvenDiag_C_mul κ h.2⟩

/-- Pointwise evaluation characterization of `VanishOddDiag` over an infinite field. -/
theorem vanishOddDiag_iff_eval [Infinite K] {P : MvPolynomial (Fin 8) K} :
    VanishOddDiag P ↔ ∀ x : Fin 8 → K, x 2 = x 1 → x 3 = x 1 → MvPolynomial.eval x P = 0 := by
  constructor
  · intro h x h2 h3
    have hev := congrArg (MvPolynomial.eval x) h
    rw [eval_aeval_eq, map_zero] at hev
    rw [← hev]
    refine eval_congr_vars fun v _ ↦ ?_
    fin_cases v <;> simp [h2, h3]
  · intro h
    refine MvPolynomial.funext fun x ↦ ?_
    rw [eval_aeval_eq, map_zero]
    exact h _ rfl rfl

/-- Pointwise evaluation characterization of `VanishEvenDiag` over an infinite field. -/
theorem vanishEvenDiag_iff_eval [Infinite K] {P : MvPolynomial (Fin 8) K} :
    VanishEvenDiag P ↔ ∀ x : Fin 8 → K, x 5 = x 4 → x 6 = x 4 → MvPolynomial.eval x P = 0 := by
  constructor
  · intro h x h5 h6
    have hev := congrArg (MvPolynomial.eval x) h
    rw [eval_aeval_eq, map_zero] at hev
    rw [← hev]
    refine eval_congr_vars fun v _ ↦ ?_
    fin_cases v <;> simp [h5, h6]
  · intro h
    refine MvPolynomial.funext fun x ↦ ?_
    rw [eval_aeval_eq, map_zero]
    exact h _ rfl rfl

theorem vanishOddDiag_revPoly [Infinite K] {P : MvPolynomial (Fin 8) K} (h : VanishEvenDiag P) :
    VanishOddDiag (revPoly P) := by
  rw [vanishOddDiag_iff_eval]
  intro x h2 h3
  rw [revPoly, eval_rename]
  exact (vanishEvenDiag_iff_eval.mp h) (x ∘ Fin.rev)
    (by change x 2 = x 3; rw [h2, h3])
    (by change x 1 = x 3; rw [h3])

theorem vanishEvenDiag_revPoly [Infinite K] {P : MvPolynomial (Fin 8) K} (h : VanishOddDiag P) :
    VanishEvenDiag (revPoly P) := by
  rw [vanishEvenDiag_iff_eval]
  intro x h5 h6
  rw [revPoly, eval_rename]
  exact (vanishOddDiag_iff_eval.mp h) (x ∘ Fin.rev)
    (by change x 5 = x 6; rw [h5, h6])
    (by change x 4 = x 6; rw [h6])

theorem memW2_revPoly [Infinite K] {P : MvPolynomial (Fin 8) K} (h : MemW2 P) :
    MemW2 (revPoly P) :=
  ⟨vanishOddDiag_revPoly h.2, vanishEvenDiag_revPoly h.1⟩

theorem memW2_rename_gen_two [Infinite K] {P : MvPolynomial (Fin 8) K} (h : MemW2 P) :
    MemW2 (rename (Symmetry.gen 2) P) := by
  constructor
  · rw [vanishOddDiag_iff_eval]
    intro x h2 h3
    rw [eval_rename]
    exact (vanishOddDiag_iff_eval.mp h.1) (x ∘ Symmetry.gen 2)
      (by change x 2 = x 3; rw [h2, h3])
      (by change x 1 = x 3; rw [h3])
  · rw [vanishEvenDiag_iff_eval]
    intro x h5 h6
    rw [eval_rename]
    exact (vanishEvenDiag_iff_eval.mp h.2) (x ∘ Symmetry.gen 2)
      (by change x 5 = x 6; rw [h5, h6])
      (by change x 4 = x 6; rw [h6])

/-- Evaluation of `cubePull P (fun _ ↦ (a, b, c, d))` when every denominator `c * x k + d ≠ 0`. -/
private theorem eval_cubePull_const_ne_zero {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (a b c d : K) (x : Fin 8 → K) (hden : ∀ k : Fin 8, c * x k + d ≠ 0) :
    MvPolynomial.eval x (cubePull P (fun _ ↦ (a, b, c, d))) =
      (∏ k : Fin 8, (c * x k + d)) *
        MvPolynomial.eval (fun k ↦ (a * x k + b) / (c * x k + d)) P := by
  rw [eval_cubePull]
  conv_rhs => rw [← Multiaffine.polynomial_recover P hMA]
  simp only [homogC, Multiaffine.polynomial, Multiaffine.recover, map_sum, map_mul, eval_C,
    map_prod, eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have h1 : ∏ k ∈ S, (a * x k + b) =
      (∏ k ∈ S, (c * x k + d)) * ∏ k ∈ S, ((a * x k + b) / (c * x k + d)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ (mul_div_cancel₀ _ (hden k)).symm
  have h2 : (∏ k ∈ S, (c * x k + d)) * (∏ k ∈ Sᶜ, (c * x k + d)) = ∏ k : Fin 8, (c * x k + d) :=
    Finset.prod_mul_prod_compl S (fun k ↦ c * x k + d)
  rw [h1]
  calc P.coeff (Multiaffine.squarefreeExponent S) *
        (((∏ k ∈ S, (c * x k + d)) * ∏ k ∈ S, ((a * x k + b) / (c * x k + d))) *
          ∏ k ∈ Sᶜ, (c * x k + d))
      = ((∏ k ∈ S, (c * x k + d)) * ∏ k ∈ Sᶜ, (c * x k + d)) *
        (P.coeff (Multiaffine.squarefreeExponent S) * ∏ k ∈ S, ((a * x k + b) / (c * x k + d))) := by
        ring
    _ = _ := by rw [h2]

theorem memW2_cubePull_const [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (h : MemW2 P) {g : K × K × K × K} (hg : gdet g ≠ 0) :
    MemW2 (cubePull P (fun _ ↦ g)) := by
  rcases g with ⟨a, b, c, d⟩
  have hcd_ne : ∀ k : Fin 8, (C c * X k + C d : MvPolynomial (Fin 8) K) ≠ 0 := fun k h0 ↦ by
    have h00 := congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) h0
    have h01 := congrArg (MvPolynomial.eval (fun _ ↦ (1 : K))) h0
    simp at h00 h01
    exact hg (by simp [gdet, h00, show c = 0 by linear_combination h01 - h00])
  have hprod_ne : (∏ k : Fin 8, (C c * X k + C d : MvPolynomial (Fin 8) K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ hcd_ne k
  constructor
  · let Q : MvPolynomial (Fin 8) K :=
      aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6, X 7] : Fin 8 → MvPolynomial (Fin 8) K)
        (cubePull P (fun _ ↦ (a, b, c, d)))
    change Q = 0
    have hmul : (∏ k : Fin 8, (C c * X k + C d)) * Q = 0 := by
      refine MvPolynomial.funext fun x ↦ ?_
      rw [map_mul, map_zero, map_prod]
      by_cases hden : ∀ k : Fin 8, c * x k + d ≠ 0
      · have hden' : ∀ k : Fin 8,
            c * (![x 0, x 1, x 1, x 1, x 4, x 5, x 6, x 7] k) + d ≠ 0 := fun k ↦ by
          fin_cases k <;> simp [hden]
        have hQx : MvPolynomial.eval x Q = 0 := by
          simp only [Q, eval_aeval_eq]
          have hvec : (fun s : Fin 8 ↦ MvPolynomial.eval x
              ((![X 0, X 1, X 1, X 1, X 4, X 5, X 6, X 7] : Fin 8 → MvPolynomial (Fin 8) K) s)) =
              ![x 0, x 1, x 1, x 1, x 4, x 5, x 6, x 7] := by funext s; fin_cases s <;> simp
          rw [hvec, eval_cubePull_const_ne_zero hMA a b c d _ hden']
          have hp0 : MvPolynomial.eval (fun k ↦
              (a * ![x 0, x 1, x 1, x 1, x 4, x 5, x 6, x 7] k + b) /
              (c * ![x 0, x 1, x 1, x 1, x 4, x 5, x 6, x 7] k + d)) P = 0 :=
            (vanishOddDiag_iff_eval.mp h.1) _ rfl rfl
          rw [hp0, mul_zero]
        rw [hQx, mul_zero]
      · push Not at hden
        obtain ⟨k0, hk0⟩ := hden
        have hp : ∏ k : Fin 8, MvPolynomial.eval x (C c * X k + C d) = 0 :=
          Finset.prod_eq_zero (mem_univ k0) (by simpa using hk0)
        rw [hp, zero_mul]
    exact (mul_eq_zero.mp hmul).resolve_left hprod_ne
  · let Q : MvPolynomial (Fin 8) K :=
      aeval (![X 0, X 1, X 2, X 3, X 4, X 4, X 4, X 7] : Fin 8 → MvPolynomial (Fin 8) K)
        (cubePull P (fun _ ↦ (a, b, c, d)))
    change Q = 0
    have hmul : (∏ k : Fin 8, (C c * X k + C d)) * Q = 0 := by
      refine MvPolynomial.funext fun x ↦ ?_
      rw [map_mul, map_zero, map_prod]
      by_cases hden : ∀ k : Fin 8, c * x k + d ≠ 0
      · have hden' : ∀ k : Fin 8,
            c * (![x 0, x 1, x 2, x 3, x 4, x 4, x 4, x 7] k) + d ≠ 0 := fun k ↦ by
          fin_cases k <;> simp [hden]
        have hQx : MvPolynomial.eval x Q = 0 := by
          simp only [Q, eval_aeval_eq]
          have hvec : (fun s : Fin 8 ↦ MvPolynomial.eval x
              ((![X 0, X 1, X 2, X 3, X 4, X 4, X 4, X 7] : Fin 8 → MvPolynomial (Fin 8) K) s)) =
              ![x 0, x 1, x 2, x 3, x 4, x 4, x 4, x 7] := by funext s; fin_cases s <;> simp
          rw [hvec, eval_cubePull_const_ne_zero hMA a b c d _ hden']
          have hp0 : MvPolynomial.eval (fun k ↦
              (a * ![x 0, x 1, x 2, x 3, x 4, x 4, x 4, x 7] k + b) /
              (c * ![x 0, x 1, x 2, x 3, x 4, x 4, x 4, x 7] k + d)) P = 0 :=
            (vanishEvenDiag_iff_eval.mp h.2) _ rfl rfl
          rw [hp0, mul_zero]
        rw [hQx, mul_zero]
      · push Not at hden
        obtain ⟨k0, hk0⟩ := hden
        have hp : ∏ k : Fin 8, MvPolynomial.eval x (C c * X k + C d) = 0 :=
          Finset.prod_eq_zero (mem_univ k0) (by simpa using hk0)
        rw [hp, zero_mul]
    exact (mul_eq_zero.mp hmul).resolve_left hprod_ne

/-! ## §2. Multi-Affine Coefficient Extraction Helpers -/

/-- Set a Finset `S` of variables to `0`. -/
def evalSetZero (S : Finset (Fin 8)) (P : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  aeval (fun v ↦ if v ∈ S then (0 : MvPolynomial (Fin 8) K) else X v) P

theorem coeff_evalSetZero (S : Finset (Fin 8)) (P : MvPolynomial (Fin 8) K) (m : Fin 8 →₀ ℕ) :
    (evalSetZero S P).coeff m = if ∀ v ∈ S, m v = 0 then P.coeff m else 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial d a =>
    simp only [evalSetZero, aeval_monomial, MvPolynomial.algebraMap_eq]
    by_cases hd : ∀ v ∈ S, d v = 0
    · have hprod : d.prod (fun i e ↦ (if i ∈ S then (0 : MvPolynomial (Fin 8) K) else X i) ^ e) =
          monomial d 1 := by
        rw [Finsupp.prod, monomial_eq, C_1, one_mul, Finsupp.prod]
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hiS : i ∉ S := fun hmem ↦ (Finsupp.mem_support_iff.mp hi) (hd i hmem)
        simp [hiS]
      rw [hprod, C_mul_monomial, mul_one, coeff_monomial]
      split_ifs with h1 h2 h2
      · rfl
      · subst h1; exact absurd hd h2
      · rfl
      · rfl
    · push Not at hd
      obtain ⟨v0, hv0S, hv0d⟩ := hd
      have hmem : v0 ∈ d.support := Finsupp.mem_support_iff.mpr hv0d
      have hprod : d.prod (fun i e ↦ (if i ∈ S then (0 : MvPolynomial (Fin 8) K) else X i) ^ e) = 0 := by
        rw [Finsupp.prod]
        exact Finset.prod_eq_zero hmem (by simp [hv0S, zero_pow hv0d])
      rw [hprod, mul_zero, MvPolynomial.coeff_zero, coeff_monomial]
      split_ifs with h1 h2
      · subst h2; exact absurd (h1 v0 hv0S) hv0d
      · rfl
      · rfl
  | add p q hp hq =>
    have hadd : evalSetZero S (p + q) = evalSetZero S p + evalSetZero S q := map_add _ p q
    rw [hadd, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp, hq]
    split_ifs <;> ring

theorem degreeOf_evalSetZero_le (S : Finset (Fin 8)) (P : MvPolynomial (Fin 8) K) (v : Fin 8) :
    (evalSetZero S P).degreeOf v ≤ P.degreeOf v := by
  classical
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  rw [mem_support_iff, coeff_evalSetZero] at hm
  split_ifs at hm with h0
  · exact degreeOf_eq_sup v P ▸ Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n v) (mem_support_iff.mpr hm)
  · exact absurd rfl hm

theorem vars_evalSetZero_subset (S : Finset (Fin 8)) (P : MvPolynomial (Fin 8) K) :
    (evalSetZero S P).vars ⊆ P.vars \ S := by
  classical
  intro v hv
  obtain ⟨m, hm, hmv⟩ := (mem_vars_iff_mem_support v).mp hv
  rw [mem_support_iff, coeff_evalSetZero] at hm
  split_ifs at hm with h0
  · refine Finset.mem_sdiff.mpr ⟨(mem_vars_iff_mem_support v).mpr ⟨m, mem_support_iff.mpr hm, hmv⟩, ?_⟩
    intro hvS
    exact Finsupp.mem_support_iff.mp hmv (h0 v hvS)
  · exact absurd rfl hm

/-- `evalVarZero s R = evalSetZero {s} R`. -/
theorem evalVarZero_eq_evalSetZero (s : Fin 8) (R : MvPolynomial (Fin 8) K) :
    evalVarZero s R = evalSetZero {s} R := by
  simp only [evalVarZero, evalSetZero]
  congr 2; funext w
  by_cases hw : w = s <;> simp [hw]

/-- If `a + b * X u + c * X u ^ 2 + d * X u ^ 3 = 0` where `u ∉ vars(a, b, c, d)`, then
`a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0`. -/
theorem cubic_coeff_eq_zero_of_notMem_vars {u : Fin 8} {a b c d : MvPolynomial (Fin 8) K}
    (ha : u ∉ a.vars) (hb : u ∉ b.vars) (hc : u ∉ c.vars) (hd : u ∉ d.vars)
    (h0 : a + b * X u + c * X u ^ 2 + d * X u ^ 3 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  classical
  have hzero : ∀ (f : MvPolynomial (Fin 8) K), u ∉ f.vars → ∀ m : Fin 8 →₀ ℕ, m u ≠ 0 → f.coeff m = 0 := by
    intro f hf m hm
    by_contra hnz
    exact hf ((mem_vars_iff_mem_support u).mpr ⟨m, mem_support_iff.mpr hnz, Finsupp.mem_support_iff.mpr hm⟩)
  have hpow : ∀ (f : MvPolynomial (Fin 8) K) (k : ℕ) (m : Fin 8 →₀ ℕ),
      (f * X u ^ k).coeff m = if k ≤ m u then f.coeff (m - Finsupp.single u k) else 0 := by
    intro f k m
    rw [show (X u : MvPolynomial (Fin 8) K) ^ k = monomial (Finsupp.single u k) 1 by
      rw [X, monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]]
    rw [MvPolynomial.coeff_mul_monomial']
    have hiff : Finsupp.single u k ≤ m ↔ k ≤ m u := by
      constructor
      · intro h; simpa using h u
      · intro h v; by_cases hv : v = u
        · subst hv; simpa using h
        · simp [Finsupp.single_eq_of_ne hv]
    by_cases hk : k ≤ m u
    · rw [if_pos (hiff.mpr hk), if_pos hk, mul_one]
    · rw [if_neg (mt hiff.mp hk), if_neg hk]
  have hstep : ∀ (k : ℕ) (f : MvPolynomial (Fin 8) K) (m : Fin 8 →₀ ℕ),
      (f * X u ^ k).coeff (m + Finsupp.single u k) = f.coeff m := by
    intro k f m
    rw [hpow, if_pos (by simp)]
    congr 1; ext v; by_cases hv : v = u <;> simp [hv]
  have hother : ∀ (k j : ℕ) (f : MvPolynomial (Fin 8) K), u ∉ f.vars →
      ∀ m : Fin 8 →₀ ℕ, m u = 0 → k ≠ j →
      (f * X u ^ k).coeff (m + Finsupp.single u j) = 0 := by
    intro k j f hf m hm hkj
    rw [hpow]
    split_ifs with hle
    · apply hzero f hf
      simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same, hm, zero_add] at hle ⊢
      omega
    · rfl
  have h0' : a * X u ^ 0 + b * X u ^ 1 + c * X u ^ 2 + d * X u ^ 3 = 0 := by
    simpa only [pow_zero, mul_one, pow_one] using h0
  have heq_m : ∀ (m : Fin 8 →₀ ℕ), m u = 0 →
      a.coeff m = 0 ∧ b.coeff m = 0 ∧ c.coeff m = 0 ∧ d.coeff m = 0 := by
    intro m hm
    have hA := congrArg (fun p : MvPolynomial (Fin 8) K ↦ p.coeff (m + Finsupp.single u 0)) h0'
    have hB := congrArg (fun p : MvPolynomial (Fin 8) K ↦ p.coeff (m + Finsupp.single u 1)) h0'
    have hC := congrArg (fun p : MvPolynomial (Fin 8) K ↦ p.coeff (m + Finsupp.single u 2)) h0'
    have hD := congrArg (fun p : MvPolynomial (Fin 8) K ↦ p.coeff (m + Finsupp.single u 3)) h0'
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_zero] at hA hB hC hD
    rw [hstep 0 a m, hother 1 0 b hb m hm (by decide), hother 2 0 c hc m hm (by decide),
      hother 3 0 d hd m hm (by decide)] at hA
    rw [hother 0 1 a ha m hm (by decide), hstep 1 b m, hother 2 1 c hc m hm (by decide),
      hother 3 1 d hd m hm (by decide)] at hB
    rw [hother 0 2 a ha m hm (by decide), hother 1 2 b hb m hm (by decide), hstep 2 c m,
      hother 3 2 d hd m hm (by decide)] at hC
    rw [hother 0 3 a ha m hm (by decide), hother 1 3 b hb m hm (by decide),
      hother 2 3 c hc m hm (by decide), hstep 3 d m] at hD
    exact ⟨by simpa using hA, by simpa using hB, by simpa using hC, by simpa using hD⟩
  have hof : ∀ (f : MvPolynomial (Fin 8) K), u ∉ f.vars →
      (∀ m : Fin 8 →₀ ℕ, m u = 0 → f.coeff m = 0) → f = 0 := by
    intro f hf hall
    ext m
    rw [MvPolynomial.coeff_zero]
    by_cases hm : m u = 0
    · exact hall m hm
    · exact hzero f hf m hm
  exact ⟨hof a ha fun m hm ↦ (heq_m m hm).1, hof b hb fun m hm ↦ (heq_m m hm).2.1,
    hof c hc fun m hm ↦ (heq_m m hm).2.2.1, hof d hd fun m hm ↦ (heq_m m hm).2.2.2⟩

/-- Linear version of `cubic_coeff_eq_zero_of_notMem_vars`: if `a + b * X u = 0` with `u ∉ vars(a, b)`,
then `a = 0 ∧ b = 0`. -/
theorem linear_coeff_eq_zero_of_notMem_vars {u : Fin 8} {a b : MvPolynomial (Fin 8) K}
    (ha : u ∉ a.vars) (hb : u ∉ b.vars) (h0 : a + b * X u = 0) : a = 0 ∧ b = 0 := by
  have hz : u ∉ (0 : MvPolynomial (Fin 8) K).vars := by simp
  have h := cubic_coeff_eq_zero_of_notMem_vars ha hb hz hz (by
    rw [zero_mul, add_zero, zero_mul, add_zero]; exact h0)
  exact ⟨h.1, h.2.1⟩

/-! ## §3. Canonical `E₈ ⊗ O₈` Expansion of `VanishOddDiag` and `VanishEvenDiag` -/

/-- The 8 canonical even-slot coefficients `C₀, …, C₇ ∈ K[X₀, X₄, X₅, X₆]` of a multi-affine
polynomial `P` vanishing on `X₁ = X₂ = X₃`:
`P = (X₁ - X₃)(C₀ + C₁ X₂ + C₂ X₇ + C₃ X₂ X₇) + (X₂ - X₃)(C₄ + C₅ X₁ + C₆ X₇ + C₇ X₁ X₇)`. -/
def w2OddCoeff (P : MvPolynomial (Fin 8) K) : Fin 8 → MvPolynomial (Fin 8) K
  | 0 => evalSetZero oddSlots (pderiv 1 P)
  | 1 => -evalSetZero oddSlots (pderiv 2 (pderiv 3 P))
  | 2 => evalSetZero oddSlots (pderiv 1 (pderiv 7 P))
  | 3 => -evalSetZero oddSlots (pderiv 2 (pderiv 3 (pderiv 7 P)))
  | 4 => evalSetZero oddSlots (pderiv 2 P)
  | 5 => -evalSetZero oddSlots (pderiv 1 (pderiv 3 P))
  | 6 => evalSetZero oddSlots (pderiv 2 (pderiv 7 P))
  | 7 => -evalSetZero oddSlots (pderiv 1 (pderiv 3 (pderiv 7 P)))

theorem polyMA_w2OddCoeff {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (i : Fin 8) :
    PolyMA (w2OddCoeff P i) := by
  intro v
  have hneg : ∀ Q : MvPolynomial (Fin 8) K, (-Q).degreeOf v ≤ Q.degreeOf v := fun Q ↦ by
    rw [show -Q = C (-1 : K) * Q by simp]; exact degreeOf_C_mul_le Q v (-1)
  fin_cases i <;> simp only [w2OddCoeff]
  · exact (degreeOf_evalSetZero_le _ _ v).trans ((degreeOf_pderiv_le_self _ _ _).trans (hMA v))
  · exact (hneg _).trans ((degreeOf_evalSetZero_le _ _ v).trans
      ((degreeOf_pderiv_le_self _ _ _).trans ((degreeOf_pderiv_le_self _ _ _).trans (hMA v))))
  · exact (degreeOf_evalSetZero_le _ _ v).trans
      ((degreeOf_pderiv_le_self _ _ _).trans ((degreeOf_pderiv_le_self _ _ _).trans (hMA v)))
  · exact (hneg _).trans ((degreeOf_evalSetZero_le _ _ v).trans
      ((degreeOf_pderiv_le_self _ _ _).trans
        ((degreeOf_pderiv_le_self _ _ _).trans ((degreeOf_pderiv_le_self _ _ _).trans (hMA v)))))
  · exact (degreeOf_evalSetZero_le _ _ v).trans ((degreeOf_pderiv_le_self _ _ _).trans (hMA v))
  · exact (hneg _).trans ((degreeOf_evalSetZero_le _ _ v).trans
      ((degreeOf_pderiv_le_self _ _ _).trans ((degreeOf_pderiv_le_self _ _ _).trans (hMA v))))
  · exact (degreeOf_evalSetZero_le _ _ v).trans
      ((degreeOf_pderiv_le_self _ _ _).trans ((degreeOf_pderiv_le_self _ _ _).trans (hMA v)))
  · exact (hneg _).trans ((degreeOf_evalSetZero_le _ _ v).trans
      ((degreeOf_pderiv_le_self _ _ _).trans
        ((degreeOf_pderiv_le_self _ _ _).trans ((degreeOf_pderiv_le_self _ _ _).trans (hMA v)))))

theorem vars_w2OddCoeff_subset (P : MvPolynomial (Fin 8) K) (i : Fin 8) :
    (w2OddCoeff P i).vars ⊆ evenSlots := by
  intro v hv
  have hdiff : ∀ Q : MvPolynomial (Fin 8) K, v ∈ (evalSetZero oddSlots Q).vars → v ∈ evenSlots := by
    intro Q hQ
    have hnot : v ∉ oddSlots := (Finset.mem_sdiff.mp (vars_evalSetZero_subset oddSlots Q hQ)).2
    fin_cases v <;> simp_all [oddSlots, evenSlots]
  fin_cases i <;> simp only [w2OddCoeff, vars_neg] at hv <;> exact hdiff _ hv

/-- **Helper**: expand any multi-affine polynomial `Q` with `7 ∉ Q.vars` in `(X 1, X 2, X 3)`
assuming `Q|_{X₁ = X₂ = X₃} = 0`. -/
private theorem odd3_expansion {Q : MvPolynomial (Fin 8) K}
    (hMA : PolyMA Q) (h7 : (7 : Fin 8) ∉ Q.vars)
    (hdiag : aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6, X 7] : Fin 8 → MvPolynomial (Fin 8) K) Q = 0) :
    Q = (X 1 - X 3) * (evalSetZero oddSlots (pderiv 1 Q) -
          evalSetZero oddSlots (pderiv 2 (pderiv 3 Q)) * X 2) +
        (X 2 - X 3) * (evalSetZero oddSlots (pderiv 2 Q) -
          evalSetZero oddSlots (pderiv 1 (pderiv 3 Q)) * X 1) := by
  classical
  -- Step 1: iterate `eq_pderiv_mul_X_add_of_deg_le_one` on slots `1, 2, 3`!
  let Q1 := pderiv 1 Q; let Q0 := evalVarZero 1 Q
  have hQ : Q = Q1 * X 1 + Q0 := eq_pderiv_mul_X_add_of_deg_le_one (hMA 1)
  have hQ1_MA : PolyMA Q1 := fun v ↦ (degreeOf_pderiv_le_self 1 v Q).trans (hMA v)
  have hQ0_MA : PolyMA Q0 := fun v ↦ by
    rw [show Q0 = evalSetZero {1} Q from evalVarZero_eq_evalSetZero 1 Q]
    exact (degreeOf_evalSetZero_le _ _ v).trans (hMA v)
  let Q12 := pderiv 2 Q1; let Q10 := evalVarZero 2 Q1
  let Q02 := pderiv 2 Q0; let Q00 := evalVarZero 2 Q0
  have hQ1 : Q1 = Q12 * X 2 + Q10 := eq_pderiv_mul_X_add_of_deg_le_one (hQ1_MA 2)
  have hQ0 : Q0 = Q02 * X 2 + Q00 := eq_pderiv_mul_X_add_of_deg_le_one (hQ0_MA 2)
  have hMA_ev0 : ∀ (s : Fin 8) (R : MvPolynomial (Fin 8) K), PolyMA R → PolyMA (evalVarZero s R) := by
    intro s R hR v
    rw [evalVarZero_eq_evalSetZero s R]
    exact (degreeOf_evalSetZero_le _ _ v).trans (hR v)
  have hMA_pd : ∀ (s : Fin 8) (R : MvPolynomial (Fin 8) K), PolyMA R → PolyMA (pderiv s R) :=
    fun s R hR v ↦ (degreeOf_pderiv_le_self s v R).trans (hR v)
  let c123 := pderiv 3 Q12; let c12 := evalVarZero 3 Q12
  let c13 := pderiv 3 Q10; let c1 := evalVarZero 3 Q10
  let c23 := pderiv 3 Q02; let c2 := evalVarZero 3 Q02
  let c3 := pderiv 3 Q00; let c0 := evalVarZero 3 Q00
  have hQ12 : Q12 = c123 * X 3 + c12 := eq_pderiv_mul_X_add_of_deg_le_one (hMA_pd 2 _ hQ1_MA 3)
  have hQ10 : Q10 = c13 * X 3 + c1 := eq_pderiv_mul_X_add_of_deg_le_one (hMA_ev0 2 _ hQ1_MA 3)
  have hQ02 : Q02 = c23 * X 3 + c2 := eq_pderiv_mul_X_add_of_deg_le_one (hMA_pd 2 _ hQ0_MA 3)
  have hQ00 : Q00 = c3 * X 3 + c0 := eq_pderiv_mul_X_add_of_deg_le_one (hMA_ev0 2 _ hQ0_MA 3)
  have hQ_exp : Q = c0 + c1 * X 1 + c2 * X 2 + c3 * X 3 +
      c12 * X 1 * X 2 + c13 * X 1 * X 3 + c23 * X 2 * X 3 + c123 * X 1 * X 2 * X 3 := by
    rw [hQ, hQ1, hQ0, hQ12, hQ10, hQ02, hQ00]; ring
  -- Track that all 8 coefficients `c0..c123` have no variables in `oddSlots = {1, 2, 3, 7}`!
  have hv_pd : ∀ (s : Fin 8) (R : MvPolynomial (Fin 8) K), PolyMA R → s ∉ (pderiv s R).vars :=
    fun s R hR ↦ notMem_vars_pderiv_of_deg_le_one (hR s)
  have hv_ev0 : ∀ (s : Fin 8) (R : MvPolynomial (Fin 8) K), s ∉ (evalVarZero s R).vars :=
    notMem_vars_evalVarZero
  have hv_pd_sub : ∀ (s : Fin 8) (R : MvPolynomial (Fin 8) K), (pderiv s R).vars ⊆ R.vars :=
    vars_pderiv_subset
  have hv_ev0_sub : ∀ (s : Fin 8) (R : MvPolynomial (Fin 8) K), (evalVarZero s R).vars ⊆ R.vars :=
    vars_evalVarZero_subset
  have hc_not : ∀ R ∈ ({c0, c1, c2, c3, c12, c13, c23, c123} : Finset (MvPolynomial (Fin 8) K)),
      ∀ s ∈ oddSlots, s ∉ R.vars := by
    intro R hR s hs
    have h1Q1 : (1 : Fin 8) ∉ Q1.vars := hv_pd 1 Q hMA
    have h1Q0 : (1 : Fin 8) ∉ Q0.vars := hv_ev0 1 Q
    have h7Q1 : (7 : Fin 8) ∉ Q1.vars := fun h ↦ h7 (hv_pd_sub 1 Q h)
    have h7Q0 : (7 : Fin 8) ∉ Q0.vars := fun h ↦ h7 (hv_ev0_sub 1 Q h)
    have h1Q12 : (1 : Fin 8) ∉ Q12.vars := fun h ↦ h1Q1 (hv_pd_sub 2 Q1 h)
    have h1Q10 : (1 : Fin 8) ∉ Q10.vars := fun h ↦ h1Q1 (hv_ev0_sub 2 Q1 h)
    have h1Q02 : (1 : Fin 8) ∉ Q02.vars := fun h ↦ h1Q0 (hv_pd_sub 2 Q0 h)
    have h1Q00 : (1 : Fin 8) ∉ Q00.vars := fun h ↦ h1Q0 (hv_ev0_sub 2 Q0 h)
    have h2Q12 : (2 : Fin 8) ∉ Q12.vars := hv_pd 2 Q1 hQ1_MA
    have h2Q10 : (2 : Fin 8) ∉ Q10.vars := hv_ev0 2 Q1
    have h2Q02 : (2 : Fin 8) ∉ Q02.vars := hv_pd 2 Q0 hQ0_MA
    have h2Q00 : (2 : Fin 8) ∉ Q00.vars := hv_ev0 2 Q0
    have h7Q12 : (7 : Fin 8) ∉ Q12.vars := fun h ↦ h7Q1 (hv_pd_sub 2 Q1 h)
    have h7Q10 : (7 : Fin 8) ∉ Q10.vars := fun h ↦ h7Q1 (hv_ev0_sub 2 Q1 h)
    have h7Q02 : (7 : Fin 8) ∉ Q02.vars := fun h ↦ h7Q0 (hv_pd_sub 2 Q0 h)
    have h7Q00 : (7 : Fin 8) ∉ Q00.vars := fun h ↦ h7Q0 (hv_ev0_sub 2 Q0 h)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hR
    have hfin : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 7 := by fin_cases s <;> simp_all [oddSlots]
    rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hfin with rfl | rfl | rfl | rfl
    · exact fun h ↦ h1Q00 (hv_ev0_sub 3 _ h)
    · exact fun h ↦ h2Q00 (hv_ev0_sub 3 _ h)
    · exact hv_ev0 3 _
    · exact fun h ↦ h7Q00 (hv_ev0_sub 3 _ h)
    · exact fun h ↦ h1Q10 (hv_ev0_sub 3 _ h)
    · exact fun h ↦ h2Q10 (hv_ev0_sub 3 _ h)
    · exact hv_ev0 3 _
    · exact fun h ↦ h7Q10 (hv_ev0_sub 3 _ h)
    · exact fun h ↦ h1Q02 (hv_ev0_sub 3 _ h)
    · exact fun h ↦ h2Q02 (hv_ev0_sub 3 _ h)
    · exact hv_ev0 3 _
    · exact fun h ↦ h7Q02 (hv_ev0_sub 3 _ h)
    · exact fun h ↦ h1Q00 (hv_pd_sub 3 _ h)
    · exact fun h ↦ h2Q00 (hv_pd_sub 3 _ h)
    · exact hv_pd 3 _ (hMA_ev0 2 _ hQ0_MA)
    · exact fun h ↦ h7Q00 (hv_pd_sub 3 _ h)
    · exact fun h ↦ h1Q12 (hv_ev0_sub 3 _ h)
    · exact fun h ↦ h2Q12 (hv_ev0_sub 3 _ h)
    · exact hv_ev0 3 _
    · exact fun h ↦ h7Q12 (hv_ev0_sub 3 _ h)
    · exact fun h ↦ h1Q10 (hv_pd_sub 3 _ h)
    · exact fun h ↦ h2Q10 (hv_pd_sub 3 _ h)
    · exact hv_pd 3 _ (hMA_ev0 2 _ hQ1_MA)
    · exact fun h ↦ h7Q10 (hv_pd_sub 3 _ h)
    · exact fun h ↦ h1Q02 (hv_pd_sub 3 _ h)
    · exact fun h ↦ h2Q02 (hv_pd_sub 3 _ h)
    · exact hv_pd 3 _ (hMA_pd 2 _ hQ0_MA)
    · exact fun h ↦ h7Q02 (hv_pd_sub 3 _ h)
    · exact fun h ↦ h1Q12 (hv_pd_sub 3 _ h)
    · exact fun h ↦ h2Q12 (hv_pd_sub 3 _ h)
    · exact hv_pd 3 _ (hMA_pd 2 _ hQ1_MA)
    · exact fun h ↦ h7Q12 (hv_pd_sub 3 _ h)
  -- Helper: `aeval` of `![X 0, X 1, X 1, X 1, X 4, X 5, X 6, X 7]` fixes any `R` with no `oddSlots` vars!
  have hfix : ∀ R : MvPolynomial (Fin 8) K, (∀ s ∈ oddSlots, s ∉ R.vars) →
      aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6, X 7] : Fin 8 → MvPolynomial (Fin 8) K) R = R := by
    intro R hR
    conv_rhs => rw [← aeval_X_left_apply (R := K) R]
    refine aeval_congr_vars fun v hv ↦ ?_
    have hv' : v ∉ oddSlots := fun hm ↦ hR v hm hv
    fin_cases v <;> simp_all [oddSlots]
  -- Apply `hdiag` to `hQ_exp`!
  rw [hQ_exp, map_add, map_add, map_add, map_add, map_add, map_add, map_add] at hdiag
  simp only [map_mul, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hdiag
  rw [hfix c0 (hc_not c0 (by simp)), hfix c1 (hc_not c1 (by simp)), hfix c2 (hc_not c2 (by simp)),
    hfix c3 (hc_not c3 (by simp)), hfix c12 (hc_not c12 (by simp)), hfix c13 (hc_not c13 (by simp)),
    hfix c23 (hc_not c23 (by simp)), hfix c123 (hc_not c123 (by simp))] at hdiag
  have hcub : c0 + (c1 + c2 + c3) * X 1 + (c12 + c13 + c23) * X 1 ^ 2 + c123 * X 1 ^ 3 = 0 := by
    linear_combination hdiag
  have hnot1 : ∀ R ∈ ({c0, c1, c2, c3, c12, c13, c23, c123} : Finset (MvPolynomial (Fin 8) K)),
      (1 : Fin 8) ∉ R.vars := fun R hR ↦ hc_not R hR 1 (by decide)
  have h123_sum : (1 : Fin 8) ∉ (c1 + c2 + c3).vars := fun h ↦ by
    rcases Finset.mem_union.mp (vars_add_subset _ _ h) with h12 | h3
    · rcases Finset.mem_union.mp (vars_add_subset _ _ h12) with h1 | h2
      · exact hnot1 c1 (by simp) h1
      · exact hnot1 c2 (by simp) h2
    · exact hnot1 c3 (by simp) h3
  have h12_sum : (1 : Fin 8) ∉ (c12 + c13 + c23).vars := fun h ↦ by
    rcases Finset.mem_union.mp (vars_add_subset _ _ h) with ha | hb
    · rcases Finset.mem_union.mp (vars_add_subset _ _ ha) with h1 | h2
      · exact hnot1 c12 (by simp) h1
      · exact hnot1 c13 (by simp) h2
    · exact hnot1 c23 (by simp) hb
  obtain ⟨hc0_0, hlin_0, hquad_0, hc123_0⟩ :=
    cubic_coeff_eq_zero_of_notMem_vars (hnot1 c0 (by simp)) h123_sum h12_sum (hnot1 c123 (by simp)) hcub
  -- Now identify `evalSetZero oddSlots (pderiv ...)` with `c1, c2, c23, c13`!
  have hev0_fix : ∀ R : MvPolynomial (Fin 8) K, (∀ s ∈ oddSlots, s ∉ R.vars) →
      evalSetZero oddSlots R = R := by
    intro R hR
    simp only [evalSetZero]
    conv_rhs => rw [← aeval_X_left_apply (R := K) R]
    refine aeval_congr_vars fun v hv ↦ ?_
    have hv' : v ∉ oddSlots := fun hm ↦ hR v hm hv
    simp [hv']
  have hp_id : ∀ (s : Fin 8) (R : MvPolynomial (Fin 8) K), s ∉ R.vars → pderiv s R = 0 :=
    fun s R hs ↦ pderiv_eq_zero_of_notMem_vars hs
  have hev0_X : ∀ s : Fin 8, s ∈ oddSlots → evalSetZero oddSlots (X s : MvPolynomial (Fin 8) K) = 0 :=
    fun s hs ↦ by simp [evalSetZero, hs]
  have hp1_Q : pderiv 1 Q = c1 + c12 * X 2 + c13 * X 3 + c123 * X 2 * X 3 := by
    rw [hQ_exp]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_apply,
      hp_id 1 c0 (hnot1 c0 (by simp)), hp_id 1 c1 (hnot1 c1 (by simp)),
      hp_id 1 c2 (hnot1 c2 (by simp)), hp_id 1 c3 (hnot1 c3 (by simp)),
      hp_id 1 c12 (hnot1 c12 (by simp)), hp_id 1 c13 (hnot1 c13 (by simp)),
      hp_id 1 c23 (hnot1 c23 (by simp)), hp_id 1 c123 (hnot1 c123 (by simp))]
    have h21 : (2 : Fin 8) ≠ 1 := by decide
    have h31 : (3 : Fin 8) ≠ 1 := by decide
    simp [h21, h31]; ring
  have hc1_eq : evalSetZero oddSlots (pderiv 1 Q) = c1 := by
    rw [hp1_Q]
    simp only [evalSetZero, map_add, map_mul, aeval_X]
    have h1 : evalSetZero oddSlots c1 = c1 := hev0_fix c1 (hc_not c1 (by simp))
    simp only [evalSetZero] at h1
    have h20 : (if (2 : Fin 8) ∈ oddSlots then (0 : MvPolynomial (Fin 8) K) else X 2) = 0 := if_pos (by decide)
    have h30 : (if (3 : Fin 8) ∈ oddSlots then (0 : MvPolynomial (Fin 8) K) else X 3) = 0 := if_pos (by decide)
    rw [h1, h20, h30]; ring
  have hp2_Q : pderiv 2 Q = c2 + c12 * X 1 + c23 * X 3 + c123 * X 1 * X 3 := by
    have hnot2 : ∀ R ∈ ({c0, c1, c2, c3, c12, c13, c23, c123} : Finset (MvPolynomial (Fin 8) K)),
        (2 : Fin 8) ∉ R.vars := fun R hR ↦ hc_not R hR 2 (by decide)
    rw [hQ_exp]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_apply,
      hp_id 2 c0 (hnot2 c0 (by simp)), hp_id 2 c1 (hnot2 c1 (by simp)),
      hp_id 2 c2 (hnot2 c2 (by simp)), hp_id 2 c3 (hnot2 c3 (by simp)),
      hp_id 2 c12 (hnot2 c12 (by simp)), hp_id 2 c13 (hnot2 c13 (by simp)),
      hp_id 2 c23 (hnot2 c23 (by simp)), hp_id 2 c123 (hnot2 c123 (by simp))]
    have h12 : (1 : Fin 8) ≠ 2 := by decide
    have h32 : (3 : Fin 8) ≠ 2 := by decide
    simp [h12, h32]; ring
  have hc2_eq : evalSetZero oddSlots (pderiv 2 Q) = c2 := by
    rw [hp2_Q]
    simp only [evalSetZero, map_add, map_mul, aeval_X]
    have h2 : evalSetZero oddSlots c2 = c2 := hev0_fix c2 (hc_not c2 (by simp))
    simp only [evalSetZero] at h2
    have h10 : (if (1 : Fin 8) ∈ oddSlots then (0 : MvPolynomial (Fin 8) K) else X 1) = 0 := if_pos (by decide)
    have h30 : (if (3 : Fin 8) ∈ oddSlots then (0 : MvPolynomial (Fin 8) K) else X 3) = 0 := if_pos (by decide)
    rw [h2, h10, h30]; ring
  have hp3_Q : pderiv 3 Q = c3 + c13 * X 1 + c23 * X 2 + c123 * X 1 * X 2 := by
    have hnot3 : ∀ R ∈ ({c0, c1, c2, c3, c12, c13, c23, c123} : Finset (MvPolynomial (Fin 8) K)),
        (3 : Fin 8) ∉ R.vars := fun R hR ↦ hc_not R hR 3 (by decide)
    rw [hQ_exp]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_apply,
      hp_id 3 c0 (hnot3 c0 (by simp)), hp_id 3 c1 (hnot3 c1 (by simp)),
      hp_id 3 c2 (hnot3 c2 (by simp)), hp_id 3 c3 (hnot3 c3 (by simp)),
      hp_id 3 c12 (hnot3 c12 (by simp)), hp_id 3 c13 (hnot3 c13 (by simp)),
      hp_id 3 c23 (hnot3 c23 (by simp)), hp_id 3 c123 (hnot3 c123 (by simp))]
    have h13 : (1 : Fin 8) ≠ 3 := by decide
    have h23 : (2 : Fin 8) ≠ 3 := by decide
    simp [h13, h23]
  have hc23_eq : evalSetZero oddSlots (pderiv 2 (pderiv 3 Q)) = c23 := by
    have hnot2 : ∀ R ∈ ({c0, c1, c2, c3, c12, c13, c23, c123} : Finset (MvPolynomial (Fin 8) K)),
        (2 : Fin 8) ∉ R.vars := fun R hR ↦ hc_not R hR 2 (by decide)
    have hp23 : pderiv 2 (pderiv 3 Q) = c23 + c123 * X 1 := by
      rw [hp3_Q]
      simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_apply,
        hp_id 2 c3 (hnot2 c3 (by simp)), hp_id 2 c13 (hnot2 c13 (by simp)),
        hp_id 2 c23 (hnot2 c23 (by simp)), hp_id 2 c123 (hnot2 c123 (by simp))]
      have h12 : (1 : Fin 8) ≠ 2 := by decide
      simp [h12]
    rw [hp23]
    simp only [evalSetZero, map_add, map_mul, aeval_X]
    have h23 : evalSetZero oddSlots c23 = c23 := hev0_fix c23 (hc_not c23 (by simp))
    simp only [evalSetZero] at h23
    have h10 : (if (1 : Fin 8) ∈ oddSlots then (0 : MvPolynomial (Fin 8) K) else X 1) = 0 := if_pos (by decide)
    rw [h23, h10]; ring
  have hc13_eq : evalSetZero oddSlots (pderiv 1 (pderiv 3 Q)) = c13 := by
    have hp13 : pderiv 1 (pderiv 3 Q) = c13 + c123 * X 2 := by
      rw [hp3_Q]
      simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_apply,
        hp_id 1 c3 (hnot1 c3 (by simp)), hp_id 1 c13 (hnot1 c13 (by simp)),
        hp_id 1 c23 (hnot1 c23 (by simp)), hp_id 1 c123 (hnot1 c123 (by simp))]
      have h21 : (2 : Fin 8) ≠ 1 := by decide
      simp [h21]; ring
    rw [hp13]
    simp only [evalSetZero, map_add, map_mul, aeval_X]
    have h13 : evalSetZero oddSlots c13 = c13 := hev0_fix c13 (hc_not c13 (by simp))
    simp only [evalSetZero] at h13
    have h20 : (if (2 : Fin 8) ∈ oddSlots then (0 : MvPolynomial (Fin 8) K) else X 2) = 0 := if_pos (by decide)
    rw [h13, h20]; ring
  rw [hc1_eq, hc2_eq, hc23_eq, hc13_eq, hQ_exp]
  linear_combination hc0_0 + X 3 * hlin_0 + X 1 * X 2 * hquad_0 + X 1 * X 2 * X 3 * hc123_0

/-- **Exact canonical `O₈` expansion**: every multi-affine `P` with `VanishOddDiag P` expands as
`P = (X 1 - X 3) * (C 0 + C 1 * X 2 + C 2 * X 7 + C 3 * X 2 * X 7)
   + (X 2 - X 3) * (C 4 + C 5 * X 1 + C 6 * X 7 + C 7 * X 1 * X 7)`. -/
theorem w2_odd_expansion {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (hodd : VanishOddDiag P) :
    P = (X 1 - X 3) * (w2OddCoeff P 0 + w2OddCoeff P 1 * X 2 +
          w2OddCoeff P 2 * X 7 + w2OddCoeff P 3 * X 2 * X 7) +
        (X 2 - X 3) * (w2OddCoeff P 4 + w2OddCoeff P 5 * X 1 +
          w2OddCoeff P 6 * X 7 + w2OddCoeff P 7 * X 1 * X 7) := by
  let A := pderiv 7 P
  let B := evalVarZero 7 P
  have hP : P = A * X 7 + B := eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)
  have hA7 : (7 : Fin 8) ∉ A.vars := notMem_vars_pderiv_of_deg_le_one (hMA 7)
  have hB7 : (7 : Fin 8) ∉ B.vars := notMem_vars_evalVarZero 7 P
  have hA_MA : PolyMA A := fun v ↦ (degreeOf_pderiv_le_self 7 v P).trans (hMA v)
  have hB_MA : PolyMA B := fun v ↦ by
    rw [show B = evalSetZero {7} P from evalVarZero_eq_evalSetZero 7 P]
    exact (degreeOf_evalSetZero_le _ _ v).trans (hMA v)
  let σ : Fin 8 → MvPolynomial (Fin 8) K := ![X 0, X 1, X 1, X 1, X 4, X 5, X 6, X 7]
  have hdiag : aeval σ B + aeval σ A * X 7 = 0 := by
    have h1 : aeval σ P = 0 := hodd
    rw [hP, map_add, map_mul, aeval_X] at h1
    change aeval σ A * X 7 + aeval σ B = 0 at h1
    linear_combination h1
  have hnot7_σ : ∀ R : MvPolynomial (Fin 8) K, (7 : Fin 8) ∉ R.vars → (7 : Fin 8) ∉ (aeval σ R).vars := by
    intro R hR h7
    have hsub : (aeval σ R).vars ⊆ R.vars.biUnion (fun v ↦ (σ v).vars) := by
      classical
      intro w hw
      have hmem : aeval σ R ∈ supported K (↑(R.vars.biUnion fun v ↦ (σ v).vars) : Set (Fin 8)) := by
        have hRmem : R ∈ supported K (↑R.vars : Set (Fin 8)) := mem_supported.mpr Subset.rfl
        rw [supported_eq_adjoin_X] at hRmem
        refine Algebra.adjoin_induction
          (p := fun q _ ↦ aeval σ q ∈ supported K (↑(R.vars.biUnion fun v ↦ (σ v).vars) : Set (Fin 8)))
          ?_ ?_ ?_ ?_ hRmem
        · rintro _ ⟨v, hv, rfl⟩
          rw [aeval_X, mem_supported]
          intro u hu
          exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨v, hv, hu⟩)
        · intro r; rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
        · intro a b _ _ ha hb; rw [map_add]; exact Subalgebra.add_mem _ ha hb
        · intro a b _ _ ha hb; rw [map_mul]; exact Subalgebra.mul_mem _ ha hb
      exact Finset.mem_coe.mp (mem_supported.mp hmem hw)
    obtain ⟨v, hvR, hv7⟩ := Finset.mem_biUnion.mp (hsub h7)
    fin_cases v <;> simp [σ] at hv7
    exact hR hvR
  obtain ⟨hB_diag, hA_diag⟩ := linear_coeff_eq_zero_of_notMem_vars (hnot7_σ B hB7) (hnot7_σ A hA7) hdiag
  have hA_exp := odd3_expansion hA_MA hA7 hA_diag
  have hB_exp := odd3_expansion hB_MA hB7 hB_diag
  have hpd_B : ∀ (s : Fin 8), s ≠ 7 → evalSetZero oddSlots (pderiv s B) = evalSetZero oddSlots (pderiv s P) := by
    intro s hs
    have h1 : pderiv s P = pderiv s A * X 7 + pderiv s B := by
      conv_lhs => rw [hP]
      simp [Derivation.leibniz, pderiv_X, Ne.symm hs]; ring
    rw [h1]
    simp only [evalSetZero, map_add, map_mul, aeval_X]
    have h70 : (if (7 : Fin 8) ∈ oddSlots then (0 : MvPolynomial (Fin 8) K) else X 7) = 0 := if_pos (by decide)
    rw [h70]; ring
  have hpd2_B : ∀ (s t : Fin 8), s ≠ 7 → t ≠ 7 →
      evalSetZero oddSlots (pderiv s (pderiv t B)) = evalSetZero oddSlots (pderiv s (pderiv t P)) := by
    intro s t hs ht
    have h1 : pderiv t P = pderiv t A * X 7 + pderiv t B := by
      conv_lhs => rw [hP]
      simp [Derivation.leibniz, pderiv_X, Ne.symm ht]; ring
    have h2 : pderiv s (pderiv t P) = pderiv s (pderiv t A) * X 7 + pderiv s (pderiv t B) := by
      rw [h1]; simp [Derivation.leibniz, pderiv_X, Ne.symm hs]; ring
    rw [h2]
    simp only [evalSetZero, map_add, map_mul, aeval_X]
    have h70 : (if (7 : Fin 8) ∈ oddSlots then (0 : MvPolynomial (Fin 8) K) else X 7) = 0 := if_pos (by decide)
    rw [h70]; ring
  have hsub : ∀ (q a b c d p0 p1 p2 p3 : MvPolynomial (Fin 8) K),
      q = (X 1 - X 3) * (a - b * X 2) + (X 2 - X 3) * (c - d * X 1) →
      a = p0 → -b = p1 → c = p2 → -d = p3 →
      q = (X 1 - X 3) * (p0 + p1 * X 2) + (X 2 - X 3) * (p2 + p3 * X 1) := by
    intro q a b c d p0 p1 p2 p3 hq h0 h1 h2 h3
    rw [hq, ← h0, ← h1, ← h2, ← h3]; ring
  have hA_eq : A = (X 1 - X 3) * (w2OddCoeff P 2 + w2OddCoeff P 3 * X 2) +
      (X 2 - X 3) * (w2OddCoeff P 6 + w2OddCoeff P 7 * X 1) :=
    hsub A _ _ _ _ _ _ _ _ hA_exp rfl rfl rfl rfl
  have hB_eq : B = (X 1 - X 3) * (w2OddCoeff P 0 + w2OddCoeff P 1 * X 2) +
      (X 2 - X 3) * (w2OddCoeff P 4 + w2OddCoeff P 5 * X 1) :=
    hsub B _ _ _ _ _ _ _ _ hB_exp (hpd_B 1 (by decide))
      (by change -evalSetZero oddSlots (pderiv 2 (pderiv 3 B)) = -evalSetZero oddSlots (pderiv 2 (pderiv 3 P))
          rw [hpd2_B 2 3 (by decide) (by decide)])
      (hpd_B 2 (by decide))
      (by change -evalSetZero oddSlots (pderiv 1 (pderiv 3 B)) = -evalSetZero oddSlots (pderiv 1 (pderiv 3 P))
          rw [hpd2_B 1 3 (by decide) (by decide)])
  have hcombine : ∀ (a b d0 d1 d2 d3 d4 d5 d6 d7 : MvPolynomial (Fin 8) K),
      P = a * X 7 + b →
      a = (X 1 - X 3) * (d2 + d3 * X 2) + (X 2 - X 3) * (d6 + d7 * X 1) →
      b = (X 1 - X 3) * (d0 + d1 * X 2) + (X 2 - X 3) * (d4 + d5 * X 1) →
      P = (X 1 - X 3) * (d0 + d1 * X 2 + d2 * X 7 + d3 * X 2 * X 7) +
          (X 2 - X 3) * (d4 + d5 * X 1 + d6 * X 7 + d7 * X 1 * X 7) := by
    intro a b d0 d1 d2 d3 d4 d5 d6 d7 hp ha hb
    rw [hp, ha, hb]; ring
  exact hcombine A B _ _ _ _ _ _ _ _ hP hA_eq hB_eq

/-- If `P` vanishes on the even diagonal `X₄ = X₅ = X₆`, then every `w2OddCoeff P i` also vanishes
on `X₄ = X₅ = X₆`. -/
theorem vanishEvenDiag_w2OddCoeff [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (h : MemW2 P) (i : Fin 8) :
    VanishEvenDiag (w2OddCoeff P i) := by
  rw [vanishEvenDiag_iff_eval]
  intro x h5 h6
  -- Evaluate `w2_odd_expansion` at `x` with `x 4 = x 5 = x 6` and arbitrary odd coordinates!
  have hvan : ∀ y1 y2 y3 y7 : K,
      (y1 - y3) * (MvPolynomial.eval x (w2OddCoeff P 0) + MvPolynomial.eval x (w2OddCoeff P 1) * y2 +
        MvPolynomial.eval x (w2OddCoeff P 2) * y7 + MvPolynomial.eval x (w2OddCoeff P 3) * y2 * y7) +
      (y2 - y3) * (MvPolynomial.eval x (w2OddCoeff P 4) + MvPolynomial.eval x (w2OddCoeff P 5) * y1 +
        MvPolynomial.eval x (w2OddCoeff P 6) * y7 + MvPolynomial.eval x (w2OddCoeff P 7) * y1 * y7) = 0 := by
    intro y1 y2 y3 y7
    let z : Fin 8 → K := ![x 0, y1, y2, y3, x 4, x 5, x 6, y7]
    have hzP : MvPolynomial.eval z P = 0 := (vanishEvenDiag_iff_eval.mp h.2) z h5 h6
    have hzC : ∀ j : Fin 8, MvPolynomial.eval z (w2OddCoeff P j) = MvPolynomial.eval x (w2OddCoeff P j) := by
      intro j
      refine eval_congr_vars fun v hv ↦ ?_
      have hev := vars_w2OddCoeff_subset P j hv
      fin_cases v <;> first | exact absurd hev (by decide) | rfl
    have hev := congrArg (MvPolynomial.eval z) (w2_odd_expansion hMA h.1)
    simp only [hzP, map_add, map_mul, map_sub, eval_X, hzC] at hev
    exact hev.symm
  -- Plug in 8 explicit `(y1, y2, y3, y7)` tuples on abstract scalars!
  have hzero : ∀ c0 c1 c2 c3 c4 c5 c6 c7 : K,
      (∀ y1 y2 y3 y7 : K,
        (y1 - y3) * (c0 + c1 * y2 + c2 * y7 + c3 * y2 * y7) +
        (y2 - y3) * (c4 + c5 * y1 + c6 * y7 + c7 * y1 * y7) = 0) →
      c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 ∧ c5 = 0 ∧ c6 = 0 ∧ c7 = 0 := by
    intro c0 c1 c2 c3 c4 c5 c6 c7 h
    have e0 : c0 = 0 := by have t := h 1 0 0 0; linear_combination t
    have e4 : c4 = 0 := by have t := h 0 1 0 0; linear_combination t
    have e2 : c2 = 0 := by have t := h 1 0 0 1; linear_combination t - e0
    have e6 : c6 = 0 := by have t := h 0 1 0 1; linear_combination t - e4
    have e1 : c1 = 0 := by have t := h 0 1 1 0; linear_combination -t - e0
    have e5 : c5 = 0 := by have t := h 1 0 1 0; linear_combination -t - e4
    have e3 : c3 = 0 := by have t := h 0 1 1 1; linear_combination -t - e0 - e1 - e2
    have e7 : c7 = 0 := by have t := h 1 0 1 1; linear_combination -t - e4 - e5 - e6
    exact ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := hzero _ _ _ _ _ _ _ _ hvan
  fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4
  · exact e5
  · exact e6
  · exact e7

/-! ## §4. The 3-Vertex Blowup Pencils `A₁, B₁, A₂, B₂` and Face-Pair Specializations -/

/-- `A₁(e, X₁) = C₀(e) + C₁(e) · X₁ ∈ K[X₀, X₁, X₄, X₅, X₆]`. -/
def w2A1 (P : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  w2OddCoeff P 0 + w2OddCoeff P 1 * X 1

/-- `B₁(e, X₁) = C₂(e) + C₃(e) · X₁ ∈ K[X₀, X₁, X₄, X₅, X₆]`. -/
def w2B1 (P : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  w2OddCoeff P 2 + w2OddCoeff P 3 * X 1

/-- `A₂(e, X₁) = C₄(e) + C₅(e) · X₁ ∈ K[X₀, X₁, X₄, X₅, X₆]`. -/
def w2A2 (P : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  w2OddCoeff P 4 + w2OddCoeff P 5 * X 1

/-- `B₂(e, X₁) = C₆(e) + C₇(e) · X₁ ∈ K[X₀, X₁, X₄, X₅, X₆]`. -/
def w2B2 (P : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  w2OddCoeff P 6 + w2OddCoeff P 7 * X 1

/-- **Face-pair specialization `X₁ = X₂ = a`**:
`P(x₀, a, a, x₃, x₄, x₅, x₆, x₇) = (a - x₃) * ((A₁ + A₂) + (B₁ + B₂) * x₇)`. -/
theorem eval_w2_eq12 {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (hodd : VanishOddDiag P)
    (x : Fin 8 → K) (h12 : x 2 = x 1) :
    MvPolynomial.eval x P =
      (x 1 - x 3) * ((MvPolynomial.eval x (w2A1 P) + MvPolynomial.eval x (w2A2 P)) +
        (MvPolynomial.eval x (w2B1 P) + MvPolynomial.eval x (w2B2 P)) * x 7) := by
  have h := congrArg (MvPolynomial.eval x) (w2_odd_expansion hMA hodd)
  simp only [map_add, map_mul, map_sub, eval_X, h12, w2A1, w2B1, w2A2, w2B2] at h ⊢
  linear_combination h

/-- **Face-pair specialization `X₁ = X₃ = a`**:
`P(x₀, a, x₂, a, x₄, x₅, x₆, x₇) = (x₂ - a) * (A₂ + B₂ * x₇)`. -/
theorem eval_w2_eq13 {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (hodd : VanishOddDiag P)
    (x : Fin 8 → K) (h13 : x 3 = x 1) :
    MvPolynomial.eval x P =
      (x 2 - x 1) * (MvPolynomial.eval x (w2A2 P) + MvPolynomial.eval x (w2B2 P) * x 7) := by
  have h := congrArg (MvPolynomial.eval x) (w2_odd_expansion hMA hodd)
  simp only [map_add, map_mul, map_sub, eval_X, h13, w2A2, w2B2] at h ⊢
  linear_combination h

/-- **Face-pair specialization `X₂ = X₃ = a`**:
`P(x₀, x₁, a, a, x₄, x₅, x₆, x₇) = (x₁ - a) * (A₁ + B₁ * x₇)` (evaluated with `X₁ := a`). -/
theorem eval_w2_eq23 {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (hodd : VanishOddDiag P)
    (x : Fin 8 → K) (h23 : x 3 = x 2) :
    MvPolynomial.eval x P =
      (x 1 - x 2) * (MvPolynomial.eval (update x 1 (x 2)) (w2A1 P) +
        MvPolynomial.eval (update x 1 (x 2)) (w2B1 P) * x 7) := by
  have h := congrArg (MvPolynomial.eval x) (w2_odd_expansion hMA hodd)
  have hC : ∀ i : Fin 8, MvPolynomial.eval (update x 1 (x 2)) (w2OddCoeff P i) =
      MvPolynomial.eval x (w2OddCoeff P i) := fun i ↦ by
    refine eval_congr_vars fun v hv ↦ ?_
    have hv1 : v ≠ 1 := fun h1 ↦ by
      have hev := vars_w2OddCoeff_subset P i (h1 ▸ hv)
      exact absurd hev (by decide)
    simp [update_of_ne hv1]
  simp only [map_add, map_mul, map_sub, eval_X, h23, w2A1, w2B1, hC, update_self] at h ⊢
  linear_combination h

/-- **3-vertex blowup expansion** at `(X₁, X₂, X₃) = (a + ε v₁, a + ε v₂, a + ε v₃)`:
equals `ε * [(v₁ - v₃)(A₁ + B₁ X₇) + (v₂ - v₃)(A₂ + B₂ X₇)] + ε² * (...)`. -/
theorem eval_w2_blowup {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (hodd : VanishOddDiag P)
    (x : Fin 8 → K) (a ε v1 v2 v3 : K) :
    MvPolynomial.eval ![x 0, a + ε * v1, a + ε * v2, a + ε * v3, x 4, x 5, x 6, x 7] P =
      ε * ((v1 - v3) * (MvPolynomial.eval (update x 1 a) (w2A1 P) +
              MvPolynomial.eval (update x 1 a) (w2B1 P) * x 7) +
           (v2 - v3) * (MvPolynomial.eval (update x 1 a) (w2A2 P) +
              MvPolynomial.eval (update x 1 a) (w2B2 P) * x 7)) +
      ε ^ 2 * ((v1 - v3) * v2 * (MvPolynomial.eval x (w2OddCoeff P 1) +
              MvPolynomial.eval x (w2OddCoeff P 3) * x 7) +
           (v2 - v3) * v1 * (MvPolynomial.eval x (w2OddCoeff P 5) +
              MvPolynomial.eval x (w2OddCoeff P 7) * x 7)) := by
  let z : Fin 8 → K := ![x 0, a + ε * v1, a + ε * v2, a + ε * v3, x 4, x 5, x 6, x 7]
  have hC1 : ∀ i : Fin 8, MvPolynomial.eval z (w2OddCoeff P i) = MvPolynomial.eval x (w2OddCoeff P i) := by
    intro i; refine eval_congr_vars fun v hv ↦ ?_
    have hev := vars_w2OddCoeff_subset P i hv
    fin_cases v <;> simp_all [evenSlots, z]
  have hC2 : ∀ i : Fin 8, MvPolynomial.eval (update x 1 a) (w2OddCoeff P i) =
      MvPolynomial.eval x (w2OddCoeff P i) := by
    intro i; refine eval_congr_vars fun v hv ↦ ?_
    have hv1 : v ≠ 1 := fun h1 ↦ absurd (vars_w2OddCoeff_subset P i (h1 ▸ hv)) (by decide)
    simp [update_of_ne hv1]
  have h := congrArg (MvPolynomial.eval z) (w2_odd_expansion hMA hodd)
  simp only [map_add, map_mul, map_sub, eval_X, hC1, w2A1, w2B1, w2A2, w2B2, hC2, update_self] at h ⊢
  change MvPolynomial.eval z P = _
  rw [h]
  simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

end

end IntegrableSystems.CubeType.O2DirectPhase3
