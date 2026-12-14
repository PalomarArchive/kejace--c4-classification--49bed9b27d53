module

public import IntegrableSystems.Classification.CubeTypeO2ResidualWeightedBetaLead

/-!
# Unconditional exclusion of all mixed lower gradients (§32 and §42.1)

Notes: `docs/conjectures/o2-rds-astra.md` §§32.1–32.3 and §42.1.

For a field `K` of characteristic zero and an irreducible multiaffine generically agreeing cube
rule `R : MvPolynomial (Fin 8) K` with `7 ∈ R.vars`, constant exit `y₀ : K`, nonzero lower level
pivot (`HasLowerPivotNonzero R`), and doubly singular upper pivot
(`HasDoublySingularUpperPivot R y₀`), this module unconditionally excludes every mixed lower
gradient `G = lowerGrad R y₀ = (a, b, c; u, w, v)`:
`(G 0 ≠ 0 ∨ G 1 ≠ 0 ∨ G 2 ≠ 0) ∧ (G 3 ≠ 0 ∨ G 4 ≠ 0 ∨ G 5 ≠ 0)`.

All four non-equivalent subcases (up to the proved order reversal `Symmetry.gen 2`, which swaps
`a ↔ c` and `u ↔ v`) are resolved directly from `O2ResidualWeightedBetaLead.exists_leadingPivot_data`
via directional-derivative annihilation along the kernels of submersive linear upper maps:
1. `a ≠ 0 ∧ c ≠ 0 ∧ v ≠ 0` (§42.1): `U₀, U₁, U₂` submersive force `D_lead = C d * X 4 ^ r`,
   contradicting `P ^ r ∣ Q ^ r` from `U₀ ∣ U₃`.
2. `a = 0 ∧ c ≠ 0 ∧ u = 0 ∧ v ≠ 0` (§32.3): `U₀, U₁, U₂` submersive force `D_lead = C d * X 4 ^ r`,
   contradicting `P ^ r ∣ Q ^ r`.
3. `a = 0 ∧ c ≠ 0 ∧ v = 0 ∧ u ≠ 0` (§32.3): `U₁, U₂, U₃` submersive with `Q = P + R` force
   `D_lead = C d * X 6 ^ r`, contradicting `S ^ r ∣ R ^ r` from `U₃ ∣ U₀`.
4. `a = 0 ∧ c ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0` (§32.2): `U₀, U₁, U₃` submersive force `D_lead = C d * X 5 ^ r`,
   contradicting `Q ^ r = C c₀₃ * R ^ r`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ResidualWeightedBetaMixed

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2ResidualWeightedCube
open IntegrableSystems.CubeType.O2ResidualWeightedNormal
open IntegrableSystems.CubeType.O2ResidualWeightedBetaLead
open IntegrableSystems.CubeType.O2ConjSInfra
open IntegrableSystems.CubeType.ReversalTransport

noncomputable section

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- A lower gradient `G = (a, b, c; u, w, v)` is mixed if both its singleton layer `(a, b, c)`
and its pair layer `(u, w, v)` are nonzero. -/
def IsMixedGrad {L : Type*} [Zero L] (G : Fin 6 → L) : Prop :=
  (G 0 ≠ 0 ∨ G 1 ≠ 0 ∨ G 2 ≠ 0) ∧ (G 3 ≠ 0 ∨ G 4 ≠ 0 ∨ G 5 ≠ 0)

/-! ## 1. Reusable algebraic tools: directional derivatives, block determinants, monomial extraction -/

section AlgebraicTools

variable {L : Type*} [Field L]

/-- Constant-coefficient directional derivative `Σ_k v_k ∂_k` on `SrcPoly L`. -/
def dirDeriv (v : Fin 10 → L) (F : SrcPoly L) : SrcPoly L :=
  ∑ k : Fin 10, C (v k) * pderiv k F

theorem dirDeriv_C (v : Fin 10 → L) (c : L) : dirDeriv v (C c) = 0 := by
  simp [dirDeriv]

theorem dirDeriv_add (v : Fin 10 → L) (F G : SrcPoly L) :
    dirDeriv v (F + G) = dirDeriv v F + dirDeriv v G := by
  simp only [dirDeriv, map_add, mul_add, Finset.sum_add_distrib]

theorem dirDeriv_mul (v : Fin 10 → L) (F G : SrcPoly L) :
    dirDeriv v (F * G) = dirDeriv v F * G + F * dirDeriv v G := by
  unfold dirDeriv
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pderiv_mul]
  ring

theorem dirDeriv_X (v : Fin 10 → L) (k : Fin 10) : dirDeriv v (X k) = C (v k) := by
  unfold dirDeriv
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    rw [pderiv_X, Pi.single_eq_of_ne (Ne.symm hjk), mul_zero]
  · intro hk; exact absurd (Finset.mem_univ k) hk

theorem dirDeriv_of_isHomogeneous_one (v : Fin 10 → L) {H : SrcPoly L} (hH : H.IsHomogeneous 1) :
    dirDeriv v H = C (MvPolynomial.eval v H) := by
  conv_lhs => rw [eq_sum_eval_pderiv_mul_X hH]
  conv_rhs => rw [eq_sum_eval_pderiv_mul_X hH]
  have hsum : ∀ (s : Finset (Fin 10)) (f : Fin 10 → SrcPoly L),
      dirDeriv v (∑ j ∈ s, f j) = ∑ j ∈ s, dirDeriv v (f j) := fun s f ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp [dirDeriv]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dirDeriv_add, ih]
  rw [hsum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dirDeriv_mul, dirDeriv_C, zero_mul, zero_add, dirDeriv_X, map_mul, eval_C, eval_X, map_mul]

/-- Chain rule for `dirDeriv v` composed with a homogeneous linear `aeval U`. -/
theorem dirDeriv_aeval (v : Fin 10 → L) {U : Fin 7 → SrcPoly L}
    (hU : ∀ i, (U i).IsHomogeneous 1) (P : MvPolynomial (Fin 7) L) :
    dirDeriv v (aeval U P) =
      aeval U (∑ i : Fin 7, C (MvPolynomial.eval v (U i)) * pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [dirDeriv_C, MvPolynomial.algebraMap_eq]
  | add p q hp hq =>
    simp only [map_add, dirDeriv_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul, aeval_X, dirDeriv_mul, hp, dirDeriv_of_isHomogeneous_one v (hU j)]
    have hsplit : (∑ i : Fin 7, C (MvPolynomial.eval v (U i)) * pderiv i (p * X j)) =
        (∑ i : Fin 7, C (MvPolynomial.eval v (U i)) * pderiv i p) * X j +
          C (MvPolynomial.eval v (U j)) * p := by
      rw [Finset.sum_mul]
      have h1 : ∀ i : Fin 7, C (MvPolynomial.eval v (U i)) * pderiv i (p * X j) =
          C (MvPolynomial.eval v (U i)) * pderiv i p * X j +
            C (MvPolynomial.eval v (U i)) * (p * Pi.single (M := fun _ ↦ MvPolynomial (Fin 7) L) i 1 j) :=
        fun i ↦ by rw [pderiv_mul, pderiv_X]; ring
      simp_rw [h1, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        rw [Pi.single_eq_of_ne (Ne.symm hij), mul_zero, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsplit, map_add, map_mul, map_mul, aeval_X, aeval_C, MvPolynomial.algebraMap_eq]
    ring

/-- **Kernel annihilation lemma**: if `aeval (betaLinMap G l) D = C c * aeval (betaLinMap G m) D`,
`aeval (betaLinMap G l)` is injective, and `v ∈ ker(betaLinMap G m)`, then
`∑ i, C (eval v (betaLinMap G l i)) * pderiv i D = 0`. -/
theorem sum_eval_mul_pderiv_eq_zero_of_ker {G : Fin 6 → L} {l m : Fin 4} {c : L}
    {D : MvPolynomial (Fin 7) L}
    (heq : aeval (betaLinMap G l) D = C c * aeval (betaLinMap G m) D)
    (hinj : Function.Injective (aeval (betaLinMap G l) : MvPolynomial (Fin 7) L →ₐ[L] SrcPoly L))
    (v : Fin 10 → L) (hker : ∀ i : Fin 7, MvPolynomial.eval v (betaLinMap G m i) = 0) :
    ∑ i : Fin 7, C (MvPolynomial.eval v (betaLinMap G l i)) * pderiv i D = 0 := by
  have h0 : dirDeriv v (aeval (betaLinMap G l) D) = 0 := by
    rw [heq, dirDeriv_mul, dirDeriv_C, zero_mul, zero_add,
      dirDeriv_aeval v (isHomogeneous_betaLinMap G m)]
    have hsum0 : ∑ i : Fin 7, C (MvPolynomial.eval v (betaLinMap G m i)) * pderiv i D = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hker i, map_zero, zero_mul]
    rw [hsum0, map_zero, mul_zero]
  rw [dirDeriv_aeval v (isHomogeneous_betaLinMap G l)] at h0
  exact hinj (by simpa using h0)

/-- A nonzero degree-`r` homogeneous polynomial over a `CharZero` field with vanishing partial
derivatives in all variables except `k₀` equals `C d * X k₀ ^ r` with `d ≠ 0`. -/
theorem eq_C_mul_X_pow_of_pderiv_eq_zero [CharZero L] {r : ℕ} {D : MvPolynomial (Fin 7) L}
    (hD : D.IsHomogeneous r) (hDne : D ≠ 0) (k₀ : Fin 7)
    (hpd : ∀ k : Fin 7, k ≠ k₀ → pderiv k D = 0) :
    ∃ d : L, d ≠ 0 ∧ D = C d * X k₀ ^ r := by
  have hwt : ∀ m : Fin 7 →₀ ℕ, Finsupp.weight (1 : Fin 7 → ℕ) m = m.degree := fun m ↦ by
    simp [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum]
  set d := D.coeff (Finsupp.single k₀ r)
  have hEq : D = C d * X k₀ ^ r := by
    ext m
    rw [coeff_C_mul, X_pow_eq_monomial, coeff_monomial]
    by_cases hm : Finsupp.single k₀ r = m
    · subst hm; simp [d]
    · rw [ite_eq_right hm, mul_zero]
      by_contra hne
      have hdeg : m.degree = r := by
        have h1 := hD hne
        rwa [hwt] at h1
      have hex : ∃ k : Fin 7, k ≠ k₀ ∧ m k ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hm
        ext j
        by_cases hj : j = k₀
        · rw [hj, Finsupp.single_eq_same]
          have hsupp : m.support ⊆ {k₀} := fun u hu ↦ by
            rw [Finset.mem_singleton]
            by_contra huk
            exact Finsupp.mem_support_iff.mp hu (hall u huk)
          have hsum : m.degree = m k₀ := by
            rw [Finsupp.degree_apply]
            by_cases hk : k₀ ∈ m.support
            · have hseq : m.support = {k₀} :=
                Finset.Subset.antisymm hsupp (Finset.singleton_subset_iff.mpr hk)
              rw [hseq, Finset.sum_singleton]
            · have hseq : m.support = ∅ := Finset.eq_empty_of_forall_notMem fun u hu ↦ by
                have := Finset.mem_singleton.mp (hsupp hu)
                subst this; exact hk hu
              rw [hseq, Finset.sum_empty, Finsupp.notMem_support_iff.mp hk]
          omega
        · rw [Finsupp.single_eq_of_ne hj, hall j hj]
      obtain ⟨k, hk, hmk⟩ := hex
      have hsub : (m - Finsupp.single k 1) + Finsupp.single k 1 = m := by
        ext j
        by_cases hj : j = k
        · rw [hj]; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · simp [Finsupp.single_eq_of_ne hj]
      have hpd0 := congrArg (fun P : MvPolynomial (Fin 7) L ↦ P.coeff (m - Finsupp.single k 1))
        (hpd k hk)
      rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, hsub] at hpd0
      have hcast : (((m - Finsupp.single k 1 : Fin 7 →₀ ℕ) k) : L) + 1 = (m k : L) := by
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
        have hpos : 1 ≤ m k := Nat.pos_of_ne_zero hmk
        exact_mod_cast Nat.sub_add_cancel hpos
      rw [hcast] at hpd0
      exact mul_ne_zero hne (Nat.cast_ne_zero.mpr hmk) hpd0
  refine ⟨d, ?_, hEq⟩
  intro hd0
  rw [hd0, map_zero, zero_mul] at hEq
  exact hDne hEq

/-- Contradiction from `P ^ r ∣ Q ^ r` (`r ≥ 1`) when `P, Q` are homogeneous linear, `Q ≠ 0`,
variable `idx` appears in `P`, and `idx` does not appear in `Q`. -/
theorem false_of_pow_dvd_pow_of_var {r : ℕ} (hr : 1 ≤ r) {P Q : SrcPoly L}
    (hQ : Q.IsHomogeneous 1) (hQne : Q ≠ 0)
    (hdvd : P ^ r ∣ Q ^ r) (idx : Fin 10)
    (hPidx : MvPolynomial.eval 0 (pderiv idx P) ≠ 0)
    (hQidx : MvPolynomial.eval 0 (pderiv idx Q) = 0) : False := by
  have hP_dvd : P ∣ Q ^ r := dvd_trans (dvd_pow_self P (by omega)) hdvd
  have hQ_notMem : idx ∉ Q.vars := by
    rw [eq_sum_eval_pderiv_mul_X hQ]
    intro hm
    have hsub := vars_sum_subset (Finset.univ : Finset (Fin 10))
      (fun v ↦ C (MvPolynomial.eval 0 (pderiv v Q)) * X v) hm
    rw [Finset.mem_biUnion] at hsub
    obtain ⟨v, _, hv⟩ := hsub
    by_cases hvi : v = idx
    · subst hvi; rw [hQidx, map_zero, zero_mul] at hv; simp at hv
    · have h1 := vars_mul _ _ hv
      rcases Finset.mem_union.mp h1 with hC | hX
      · simp [vars_C] at hC
      · rw [vars_X, Finset.mem_singleton] at hX
        exact hvi hX.symm
  have hQr_notMem : idx ∉ (Q ^ r).vars := fun hm ↦ hQ_notMem (vars_pow Q r hm)
  have hdeg_Qr : (Q ^ r).degreeOf idx = 0 := degreeOf_eq_zero_of_notMem hQr_notMem
  have hdeg_P : 1 ≤ P.degreeOf idx := by
    have hcoeff : P.coeff (Finsupp.single idx 1) ≠ 0 := by
      rwa [eval_zero, MvPolynomial.constantCoeff_eq, coeff_pderiv, zero_add,
        Finsupp.zero_apply, Nat.cast_zero, zero_add, mul_one] at hPidx
    have hle := monomial_le_degreeOf idx (MvPolynomial.mem_support_iff.mpr hcoeff)
    simpa using hle
  have hle := degreeOf_le_of_dvd hP_dvd (pow_ne_zero r hQne) idx
  omega

/-- Block-triangular `7 × 7` determinant: if the first 4 rows equal the first 4 standard basis
vectors, then `M.det` equals the determinant of the bottom-right `3 × 3` submatrix. -/
theorem det_block43 (M : Matrix (Fin 7) (Fin 7) L)
    (h0 : ∀ j : Fin 7, M 0 j = if j = 0 then 1 else 0)
    (h1 : ∀ j : Fin 7, M 1 j = if j = 1 then 1 else 0)
    (h2 : ∀ j : Fin 7, M 2 j = if j = 2 then 1 else 0)
    (h3 : ∀ j : Fin 7, M 3 j = if j = 3 then 1 else 0) :
    M.det = (Matrix.of fun i j : Fin 3 ↦ M ⟨i.val + 4, by omega⟩ ⟨j.val + 4, by omega⟩).det := by
  let e : Fin 4 ⊕ Fin 3 ≃ Fin 7 := finSumFinEquiv
  let M' : Matrix (Fin 4 ⊕ Fin 3) (Fin 4 ⊕ Fin 3) L := Matrix.reindex e.symm e.symm M
  have hdet : M'.det = M.det := Matrix.det_reindex_self e.symm M
  let B : Matrix (Fin 3) (Fin 4) L := Matrix.of fun i j ↦ M ⟨i.val + 4, by omega⟩ ⟨j.val, by omega⟩
  let D : Matrix (Fin 3) (Fin 3) L := Matrix.of fun i j ↦ M ⟨i.val + 4, by omega⟩ ⟨j.val + 4, by omega⟩
  have hM' : M' = Matrix.fromBlocks (1 : Matrix (Fin 4) (Fin 4) L) 0 B D := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        fin_cases i <;> fin_cases j <;>
          simp [M', e, Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv, h0, h1, h2, h3]
      | inr j =>
        fin_cases i <;> fin_cases j <;>
          simp [M', e, Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv, h0, h1, h2, h3]
    | inr i =>
      cases y with
      | inl j =>
        fin_cases i <;> fin_cases j <;>
          simp [M', B, e, Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv]
      | inr j =>
        fin_cases i <;> fin_cases j <;>
          simp [M', D, e, Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv]
  rw [← hdet, hM', Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

/-- Evaluates `constantCoeff (pderiv v (betaLinForm G ℓ))` explicitly. -/
theorem constantCoeff_pderiv_betaLinForm (G : Fin 6 → L) (ℓ : Fin 4) (v : Fin 10) :
    constantCoeff (pderiv v (betaLinForm G ℓ)) =
      ∑ i : Fin 6, if lowerFace6 ℓ i = v then G i else 0 := by
  unfold betaLinForm
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pderiv_C_mul, pderiv_X, map_mul, constantCoeff_C]
  by_cases h : lowerFace6 ℓ i = v
  · rw [ite_eq_left h, h, Pi.single_eq_same, map_one, mul_one]
  · rw [ite_eq_right h, Pi.single_eq_of_ne h, map_zero, mul_zero]

/-- Evaluates `eval 0 (pderiv v (betaLinForm G ℓ))` explicitly. -/
theorem eval_zero_pderiv_betaLinForm (G : Fin 6 → L) (ℓ : Fin 4) (v : Fin 10) :
    MvPolynomial.eval 0 (pderiv v (betaLinForm G ℓ)) =
      ∑ i : Fin 6, if lowerFace6 ℓ i = v then G i else 0 := by
  rw [eval_zero, constantCoeff_pderiv_betaLinForm]

/-- Evaluates `eval v (betaLinForm G ℓ)` explicitly. -/
theorem eval_betaLinForm (G : Fin 6 → L) (ℓ : Fin 4) (v : Fin 10 → L) :
    MvPolynomial.eval v (betaLinForm G ℓ) = ∑ i : Fin 6, G i * v (lowerFace6 ℓ i) := by
  unfold betaLinForm
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by simp

/-- Binomial coefficient extraction for `(X 4 + X 5)^n * monomial b 1`. -/
private theorem coeff_X4_add_X5_pow_mul_monomial (n : ℕ) (b m : Fin 7 →₀ ℕ) :
    (((X 4 + X 5 : MvPolynomial (Fin 7) L) ^ n) * monomial b 1).coeff m =
      ∑ j ∈ Finset.range (n + 1),
        if Finsupp.single 4 j + Finsupp.single 5 (n - j) + b = m then (n.choose j : L) else 0 := by
  rw [add_pow, Finset.sum_mul, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm : (X 4 : MvPolynomial (Fin 7) L) ^ j * X 5 ^ (n - j) * (n.choose j : MvPolynomial (Fin 7) L) *
      monomial b 1 =
      C (n.choose j : L) * monomial (Finsupp.single 4 j + Finsupp.single 5 (n - j) + b) 1 := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, show (n.choose j : MvPolynomial (Fin 7) L) =
      C (n.choose j : L) from (map_natCast C _).symm]
    calc
      monomial (Finsupp.single 4 j) 1 * monomial (Finsupp.single 5 (n - j)) 1 *
          C (n.choose j : L) * monomial b 1
        = C (n.choose j : L) *
            ((monomial (Finsupp.single 4 j) 1 * monomial (Finsupp.single 5 (n - j)) 1) *
              monomial b 1) := by ring
      _ = C (n.choose j : L) * monomial (Finsupp.single 4 j + Finsupp.single 5 (n - j) + b) 1 := by
          rw [monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul]
  rw [hterm, coeff_C_mul, coeff_monomial]
  split_ifs <;> simp

/-- If a nonzero polynomial `D : MvPolynomial (Fin 7) L` over a `CharZero` field is scaled by
the shear `X 4 ↦ X 4 + X 5`, then `pderiv 4 D = 0`. -/
private theorem pderiv_four_eq_zero_of_shear [CharZero L] {D : MvPolynomial (Fin 7) L}
    (hDne : D ≠ 0) {c : L}
    (hshift : aeval (![X 0, X 1, X 2, X 3, X 4 + X 5, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) L) D =
      C c * D) : pderiv 4 D = 0 := by
  let sh : Fin 7 → MvPolynomial (Fin 7) L := ![X 0, X 1, X 2, X 3, X 4 + X 5, X 5, X 6]
  have hsh_mon : ∀ (m' : Fin 7 →₀ ℕ),
      aeval sh (monomial m' (D.coeff m')) =
        C (D.coeff m') * ((X 4 + X 5) ^ (m' 4) * monomial (m' - Finsupp.single 4 (m' 4)) 1) :=
    fun m' ↦ by
      rw [aeval_monomial, MvPolynomial.algebraMap_eq]
      congr 1
      rw [monomial_eq, map_one, one_mul]
      have h1 : m' = Finsupp.single 4 (m' 4) + (m' - Finsupp.single 4 (m' 4)) := by
        ext j; by_cases hj : j = 4
        · rw [hj]; simp
        · simp
      conv_lhs => rw [h1]
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      congr 1
      · rw [Finsupp.prod_single_index (h := fun i e ↦ sh i ^ e) (pow_zero _)]
        rfl
      · refine Finsupp.prod_congr fun i hi ↦ ?_
        have hi4 : i ≠ 4 := fun h ↦ by subst h; simp at hi
        fin_cases i <;> first | exact absurd rfl hi4 | rfl
  have hc1 : c = 1 := by
    set k := D.degreeOf 4
    have hcoeff_k : ∃ m ∈ D.support, m 4 = k := by
      have hne : D.support.Nonempty := MvPolynomial.support_nonempty.mpr hDne
      obtain ⟨m, hm, hmk⟩ := Finset.exists_mem_eq_sup D.support hne (fun m : Fin 7 →₀ ℕ ↦ m 4)
      exact ⟨m, hm, hmk.symm.trans (degreeOf_eq_sup 4 D).symm⟩
    obtain ⟨m, hm, hmk⟩ := hcoeff_k
    have hcm_ne : D.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    have hlhs_m : (aeval sh D).coeff m = D.coeff m := by
      rw [D.as_sum, map_sum, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single m]
      · rw [hsh_mon, coeff_C_mul, coeff_X4_add_X5_pow_mul_monomial]
        rw [Finset.sum_eq_single (m 4)]
        · have hadd : Finsupp.single 4 (m 4) + Finsupp.single 5 (m 4 - m 4) +
              (m - Finsupp.single 4 (m 4)) = m := by
            ext u; fin_cases u <;> simp
          rw [ite_eq_left hadd]
          simp
        · intro j _ hjm
          have hne : Finsupp.single 4 j + Finsupp.single 5 (m 4 - j) +
              (m - Finsupp.single 4 (m 4)) ≠ m := fun heq ↦ by
            have h4 := congrArg (fun f : Fin 7 →₀ ℕ ↦ f 4) heq
            simp at h4; exact hjm h4
          exact ite_eq_right hne
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
      · intro m' hm' hm'ne
        rw [hsh_mon, coeff_C_mul, coeff_X4_add_X5_pow_mul_monomial]
        have h0 : (∑ j ∈ Finset.range (m' 4 + 1),
            if Finsupp.single 4 j + Finsupp.single 5 (m' 4 - j) +
              (m' - Finsupp.single 4 (m' 4)) = m then ((m' 4).choose j : L) else 0) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hne : Finsupp.single 4 j + Finsupp.single 5 (m' 4 - j) +
              (m' - Finsupp.single 4 (m' 4)) ≠ m := fun heq ↦ by
            have h4 := congrArg (fun f : Fin 7 →₀ ℕ ↦ f 4) heq
            simp at h4
            have hj_le : j ≤ m' 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hm'4_le : m' 4 ≤ k := monomial_le_degreeOf 4 hm'
            have hjeq : j = m' 4 := by omega
            rw [hjeq, Nat.sub_self, Finsupp.single_zero, add_zero] at heq
            have hadd : Finsupp.single 4 (m' 4) + (m' - Finsupp.single 4 (m' 4)) = m' := by
              ext u; fin_cases u <;> simp
            rw [hadd] at heq
            exact hm'ne heq
          exact ite_eq_right hne
        rw [h0, mul_zero]
      · intro h; exact absurd hm h
    have hcm := congrArg (fun P : MvPolynomial (Fin 7) L ↦ P.coeff m) hshift
    rw [show aeval (![X 0, X 1, X 2, X 3, X 4 + X 5, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) L) D =
        aeval sh D from rfl, hlhs_m, coeff_C_mul] at hcm
    have h1 : D.coeff m * 1 = D.coeff m * c := by linear_combination hcm
    exact (mul_left_cancel₀ hcm_ne h1).symm
  rw [hc1, map_one, one_mul] at hshift
  by_contra hne4
  set k := D.degreeOf 4
  have hk_pos : 1 ≤ k := by
    have h4mem : (4 : Fin 7) ∈ D.vars := by
      by_contra hnot
      exact hne4 (pderiv_eq_zero_of_notMem_vars hnot)
    exact degreeOf_pos_of_mem_vars h4mem
  have hcoeff_k : ∃ m ∈ D.support, m 4 = k := by
    have hne : D.support.Nonempty := MvPolynomial.support_nonempty.mpr hDne
    obtain ⟨m, hm, hmk⟩ := Finset.exists_mem_eq_sup D.support hne (fun m : Fin 7 →₀ ℕ ↦ m 4)
    exact ⟨m, hm, hmk.symm.trans (degreeOf_eq_sup 4 D).symm⟩
  obtain ⟨m, hm, hmk⟩ := hcoeff_k
  have hcm_ne : D.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  let m₁ : Fin 7 →₀ ℕ := (m - Finsupp.single 4 1) + Finsupp.single 5 1
  have hcm1 := congrArg (fun P : MvPolynomial (Fin 7) L ↦ P.coeff m₁) hshift
  change (aeval sh D).coeff m₁ = D.coeff m₁ at hcm1
  conv_lhs at hcm1 => rw [D.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum] at hcm1
  have hterm : ∀ m' ∈ D.support,
      (aeval sh (monomial m' (D.coeff m'))).coeff m₁ =
      if m' = m then (k : L) * D.coeff m
      else if m' = m₁ then D.coeff m₁
      else 0 := fun m' hm' ↦ by
    rw [hsh_mon, coeff_C_mul, coeff_X4_add_X5_pow_mul_monomial]
    have hm1_4 : m₁ 4 = k - 1 := by simp [m₁, hmk]
    have hm'4_le : m' 4 ≤ k := monomial_le_degreeOf 4 hm'
    by_cases h1 : m' = m
    · rw [h1, ite_eq_left rfl, Finset.sum_eq_single (k - 1)]
      · have heq_m1 : Finsupp.single 4 (k - 1) + Finsupp.single 5 (m 4 - (k - 1)) +
            (m - Finsupp.single 4 (m 4)) = m₁ := by
          ext u; fin_cases u <;> (simp [m₁, hmk]; try omega)
        rw [ite_eq_left heq_m1, hmk]
        have hch : Nat.choose k (k - 1) = k := by
          obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          rw [hn]
          simp [Nat.choose_succ_self_right]
        rw [hch, mul_comm]
      · intro j _ hjk
        have hne : Finsupp.single 4 j + Finsupp.single 5 (m 4 - j) +
            (m - Finsupp.single 4 (m 4)) ≠ m₁ := fun heq ↦ by
          have h4 := congrArg (fun f : Fin 7 →₀ ℕ ↦ f 4) heq
          simp [hm1_4] at h4; exact hjk h4
        exact ite_eq_right hne
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [ite_eq_right h1]
      by_cases h2 : m' = m₁
      · rw [h2, ite_eq_left rfl, Finset.sum_eq_single (k - 1)]
        · have heq_m1 : Finsupp.single 4 (k - 1) + Finsupp.single 5 (m₁ 4 - (k - 1)) +
              (m₁ - Finsupp.single 4 (m₁ 4)) = m₁ := by
            ext u; fin_cases u <;> simp [hm1_4]
          rw [ite_eq_left heq_m1, hm1_4, Nat.choose_self, Nat.cast_one, mul_one]
        · intro j _ hjk
          have hne : Finsupp.single 4 j + Finsupp.single 5 (m₁ 4 - j) +
              (m₁ - Finsupp.single 4 (m₁ 4)) ≠ m₁ := fun heq ↦ by
            have h4 := congrArg (fun f : Fin 7 →₀ ℕ ↦ f 4) heq
            simp [hm1_4] at h4; exact hjk h4
          exact ite_eq_right hne
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · rw [ite_eq_right h2]
        suffices h0 : (∑ j ∈ Finset.range (m' 4 + 1),
            if Finsupp.single 4 j + Finsupp.single 5 (m' 4 - j) +
              (m' - Finsupp.single 4 (m' 4)) = m₁ then ((m' 4).choose j : L) else 0) = 0 by
          rw [h0, mul_zero]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hne : Finsupp.single 4 j + Finsupp.single 5 (m' 4 - j) +
            (m' - Finsupp.single 4 (m' 4)) ≠ m₁ := fun heq ↦ by
          have h4 := congrArg (fun f : Fin 7 →₀ ℕ ↦ f 4) heq
          simp [hm1_4] at h4
          have hj_le : j ≤ m' 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hcases : m' 4 = k ∨ m' 4 = k - 1 := by omega
          rcases hcases with hm'k | hm'k1
          · apply h1
            ext u
            have hu := congrArg (fun f : Fin 7 →₀ ℕ ↦ f u) heq
            fin_cases u <;> simp [m₁, hmk, hm'k, h4] at hu ⊢ <;> omega
          · apply h2
            ext u
            have hu := congrArg (fun f : Fin 7 →₀ ℕ ↦ f u) heq
            fin_cases u <;> simp [m₁, hmk, hm'k1, h4] at hu ⊢ <;> omega
        exact ite_eq_right hne
  rw [Finset.sum_congr rfl hterm] at hcm1
  have hsum_val : (∑ x ∈ D.support,
      if x = m then (k : L) * D.coeff m else if x = m₁ then D.coeff m₁ else 0) =
      (k : L) * D.coeff m + D.coeff m₁ := by
    have hm_ne_m1 : m ≠ m₁ := fun heq ↦ by
      have h4 := congrArg (fun f : Fin 7 →₀ ℕ ↦ f 4) heq
      simp [m₁, hmk] at h4; omega
    rw [← Finset.add_sum_erase _ _ hm, ite_eq_left rfl]
    congr 1
    by_cases hm1_mem : m₁ ∈ D.support
    · have hm1_er : m₁ ∈ D.support.erase m := Finset.mem_erase.mpr ⟨hm_ne_m1.symm, hm1_mem⟩
      rw [Finset.sum_eq_single m₁]
      · rw [ite_eq_right hm_ne_m1.symm, ite_eq_left rfl]
      · intro x hx hx1
        have hxm : x ≠ m := (Finset.mem_erase.mp hx).1
        rw [ite_eq_right hxm, ite_eq_right hx1]
      · intro h; exact absurd hm1_er h
    · rw [MvPolynomial.notMem_support_iff.mp hm1_mem]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hxm : x ≠ m := (Finset.mem_erase.mp hx).1
      have hx1 : x ≠ m₁ := fun heq ↦ hm1_mem (heq ▸ Finset.mem_of_mem_erase hx)
      rw [ite_eq_right hxm, ite_eq_right hx1]
  rw [hsum_val] at hcm1
  have hkD : (k : L) * D.coeff m = 0 := by linear_combination hcm1
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hcm_ne hkD

end AlgebraicTools

/-! ## 2. Exact `7 × 7` Jacobian determinants for the linear upper maps -/

section Determinants

variable {L : Type*} [Field L]

private def e0 : Fin 7 → Fin 10 := ![0, 4, 5, 6, 7, 8, 9]
private def e3 : Fin 7 → Fin 10 := ![3, 6, 8, 9, 4, 5, 7]
private def e1_ac : Fin 7 → Fin 10 := ![1, 4, 7, 8, 0, 2, 3]
private def e2_ac : Fin 7 → Fin 10 := ![2, 5, 7, 9, 0, 1, 3]
private def e1_cv : Fin 7 → Fin 10 := ![1, 4, 7, 8, 2, 3, 9]
private def e2_cw : Fin 7 → Fin 10 := ![2, 5, 7, 9, 1, 3, 6]
private def e1_cw : Fin 7 → Fin 10 := ![1, 4, 7, 8, 2, 3, 6]

private theorem e0_inj : Function.Injective e0 := by decide
private theorem e3_inj : Function.Injective e3 := by decide
private theorem e1_ac_inj : Function.Injective e1_ac := by decide
private theorem e2_ac_inj : Function.Injective e2_ac := by decide
private theorem e1_cv_inj : Function.Injective e1_cv := by decide
private theorem e2_cw_inj : Function.Injective e2_cw := by decide
private theorem e1_cw_inj : Function.Injective e1_cw := by decide

private theorem det_U0 (G : Fin 6 → L) :
    (linJacMatrix G 0 e0).det = G 5 ^ 3 := by
  rw [det_block43]
  · rw [Matrix.det_fin_three]
    simp [linJacMatrix, betaLinMap, e0, constantCoeff_pderiv_betaLinForm, lowerFace6,
      Fin.sum_univ_six]
    ring
  all_goals intro j; fin_cases j <;> simp [linJacMatrix, betaLinMap, e0, pderiv_X]

private theorem det_U3 (G : Fin 6 → L) :
    (linJacMatrix G 3 e3).det = G 3 ^ 3 := by
  rw [det_block43]
  · rw [Matrix.det_fin_three]
    simp [linJacMatrix, betaLinMap, e3, constantCoeff_pderiv_betaLinForm, lowerFace6,
      Fin.sum_univ_six]
    ring
  all_goals intro j; fin_cases j <;> simp [linJacMatrix, betaLinMap, e3, pderiv_X]

private theorem det_U1_ac (G : Fin 6 → L) (hsum : G 0 + G 1 + G 2 = 0) :
    (linJacMatrix G 1 e1_ac).det = G 0 ^ 2 * G 2 := by
  rw [det_block43]
  · rw [Matrix.det_fin_three]
    simp [linJacMatrix, betaLinMap, e1_ac, constantCoeff_pderiv_betaLinForm, lowerFace6,
      Fin.sum_univ_six]
    linear_combination -G 0 * G 2 * hsum
  all_goals intro j; fin_cases j <;> simp [linJacMatrix, betaLinMap, e1_ac, pderiv_X]

private theorem det_U2_ac (G : Fin 6 → L) (hsum : G 0 + G 1 + G 2 = 0) :
    (linJacMatrix G 2 e2_ac).det = G 0 * G 2 ^ 2 := by
  rw [det_block43]
  · rw [Matrix.det_fin_three]
    simp [linJacMatrix, betaLinMap, e2_ac, constantCoeff_pderiv_betaLinForm, lowerFace6,
      Fin.sum_univ_six]
    linear_combination -G 0 * G 2 * hsum
  all_goals intro j; fin_cases j <;> simp [linJacMatrix, betaLinMap, e2_ac, pderiv_X]

private theorem det_U1_cv (G : Fin 6 → L) :
    (linJacMatrix G 1 e1_cv).det = G 2 ^ 2 * G 5 := by
  rw [det_block43]
  · rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, linJacMatrix, betaLinMap, e1_cv, eval_zero,
      constantCoeff_pderiv_betaLinForm, lowerFace6, Fin.sum_univ_six, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.reduceAdd, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, zero_add, add_zero]
    ring
  all_goals intro j; fin_cases j <;> simp [linJacMatrix, betaLinMap, e1_cv, pderiv_X]

private theorem det_U2_cw (G : Fin 6 → L) (ha : G 0 = 0) (hsum : G 0 + G 1 + G 2 = 0) :
    (linJacMatrix G 2 e2_cw).det = G 2 ^ 2 * G 4 := by
  rw [det_block43]
  · rw [Matrix.det_fin_three]
    simp [linJacMatrix, betaLinMap, e2_cw, constantCoeff_pderiv_betaLinForm, lowerFace6,
      Fin.sum_univ_six, ha]
    linear_combination -G 2 * G 4 * (by linear_combination hsum - ha : G 1 + G 2 = 0)
  all_goals intro j; fin_cases j <;> simp [linJacMatrix, betaLinMap, e2_cw, pderiv_X]

private theorem det_U1_cw (G : Fin 6 → L) :
    (linJacMatrix G 1 e1_cw).det = -(G 2 ^ 2 * G 4) := by
  rw [det_block43]
  · rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, linJacMatrix, betaLinMap, e1_cw, eval_zero,
      constantCoeff_pderiv_betaLinForm, lowerFace6, Fin.sum_univ_six, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.reduceAdd, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, zero_add, add_zero]
    ring
  all_goals intro j; fin_cases j <;> simp [linJacMatrix, betaLinMap, e1_cw, pderiv_X]

end Determinants

/-! ## 3. The four mixed-gradient subcases and unconditional exclusion -/

section MixedExclusion

variable {K : Type*} [Field K] [CharZero K]

/-- **Subcase 1 (§42.1)**: `G 0 ≠ 0 ∧ G 2 ≠ 0 ∧ G 5 ≠ 0` is impossible. -/
theorem false_of_mixed_a_c_v_ne_zero {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (hIrr : Irreducible R) (h7 : (7 : Fin 8) ∈ R.vars)
    (hGA : GenericAgree (evalP R)) {y₀ : K} (hLP : HasLowerPivotNonzero R)
    (hUp : HasDoublySingularUpperPivot R y₀) (hCE : rename levelMap (evalAtExit R y₀) = 0)
    (ha : lowerGrad R y₀ 0 ≠ 0) (hc : lowerGrad R y₀ 2 ≠ 0) (hv : lowerGrad R y₀ 5 ≠ 0) :
    False := by
  set L := RatFn (Fin 3) K
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨r, D, hr, hDhom, hDne, hpd0, hpd123, hdvd⟩ :=
    exists_leadingPivot_data hR hIrr h7 hGA hLP hUp hCE
  have hs1 : lowerGrad R y₀ 0 + lowerGrad R y₀ 1 + lowerGrad R y₀ 2 = 0 :=
    lowerGrad_singleton_sum hCE
  have hs2 : lowerGrad R y₀ 3 + lowerGrad R y₀ 4 + lowerGrad R y₀ 5 = 0 :=
    lowerGrad_pair_sum hCE
  set G := lowerGrad R y₀
  have hdet0 : (linJacMatrix G 0 e0).det ≠ 0 := by rw [det_U0]; exact pow_ne_zero 3 hv
  have hdet1 : (linJacMatrix G 1 e1_ac).det ≠ 0 := by
    rw [det_U1_ac G hs1]; exact mul_ne_zero (pow_ne_zero 2 ha) hc
  have hdet2 : (linJacMatrix G 2 e2_ac).det ≠ 0 := by
    rw [det_U2_ac G hs1]; exact mul_ne_zero ha (pow_ne_zero 2 hc)
  have hinj0 := aeval_betaLinMap_injective_of_linJac_ne_zero G 0 e0 e0_inj hdet0
  obtain ⟨c01, h01⟩ := aeval_betaLinMap_eq_C_mul_of_dvd hDhom (hdvd 1 0 e1_ac e1_ac_inj hdet1)
  obtain ⟨c02, h02⟩ := aeval_betaLinMap_eq_C_mul_of_dvd hDhom (hdvd 2 0 e2_ac e2_ac_inj hdet2)
  have hdvd03 := hdvd 0 3 e0 e0_inj hdet0
  -- Vector 1 in ker(U1): (c v, 0, -a v, -a v, 0, 0, 0, 0, 0, -a^2)
  let v1 : Fin 10 → L := ![G 2 * G 5, 0, -G 0 * G 5, -G 0 * G 5, 0, 0, 0, 0, 0, -(G 0 ^ 2)]
  have hv1_ker : ∀ i : Fin 7, MvPolynomial.eval v1 (betaLinMap G 1 i) = 0 := fun i ↦ by
    fin_cases i <;>
      simp [betaLinMap, eval_betaLinForm, lowerFace6, v1, Fin.sum_univ_six]
    · ring
    · ring
    · linear_combination -(G 0 * G 5) * hs1
  have hrel1 := sum_eval_mul_pderiv_eq_zero_of_ker h01 hinj0 v1 hv1_ker
  have hpd6 : pderiv 6 D = 0 := by
    have hv1_U0 : ∀ i : Fin 7, MvPolynomial.eval v1 (betaLinMap G 0 i) =
        ![G 2 * G 5, 0, 0, 0, 0, 0, G 0 * G 2 * G 5] i := fun i ↦ by
      fin_cases i <;>
        simp [betaLinMap, eval_betaLinForm, lowerFace6, v1, Fin.sum_univ_six]
      · ring
      · ring
      · linear_combination -(G 0 * G 5) * hs1
    simp only [Fin.sum_univ_seven, hv1_U0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hpd0, map_zero, zero_mul, mul_zero, zero_add, add_zero] at hrel1
    exact (mul_eq_zero.mp hrel1).resolve_left
      (fun h0 ↦ mul_ne_zero (mul_ne_zero ha hc) hv (C_eq_zero.mp h0))
  -- Vector 2 in ker(U1): (0, 0, -w v, 0, 0, c v, 0, 0, 0, b w)
  let v2 : Fin 10 → L := ![0, 0, -G 4 * G 5, 0, 0, G 2 * G 5, 0, 0, 0, G 1 * G 4]
  have hv2_ker : ∀ i : Fin 7, MvPolynomial.eval v2 (betaLinMap G 1 i) = 0 := fun i ↦ by
    fin_cases i <;>
      simp [betaLinMap, eval_betaLinForm, lowerFace6, v2, Fin.sum_univ_six] <;> ring
  have hrel2 := sum_eval_mul_pderiv_eq_zero_of_ker h01 hinj0 v2 hv2_ker
  have hpd2 : pderiv 2 D = 0 := by
    have hv2_U0 : ∀ i : Fin 7, MvPolynomial.eval v2 (betaLinMap G 0 i) =
        ![0, 0, G 2 * G 5, 0, 0, 0, G 2 * G 3 * G 5] i := fun i ↦ by
      fin_cases i <;>
        simp [betaLinMap, eval_betaLinForm, lowerFace6, v2, Fin.sum_univ_six] <;> ring
    simp only [Fin.sum_univ_seven, hv2_U0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hpd0, hpd6, map_zero, zero_mul, mul_zero, zero_add, add_zero] at hrel2
    exact (mul_eq_zero.mp hrel2).resolve_left (fun h0 ↦ mul_ne_zero hc hv (C_eq_zero.mp h0))
  -- Vector 3 in ker(U1): (0, 0, 0, -w v, 0, 0, c v, 0, 0, c w)
  let v3 : Fin 10 → L := ![0, 0, 0, -G 4 * G 5, 0, 0, G 2 * G 5, 0, 0, G 2 * G 4]
  have hv3_ker : ∀ i : Fin 7, MvPolynomial.eval v3 (betaLinMap G 1 i) = 0 := fun i ↦ by
    fin_cases i <;>
      simp [betaLinMap, eval_betaLinForm, lowerFace6, v3, Fin.sum_univ_six] <;> ring
  have hrel3 := sum_eval_mul_pderiv_eq_zero_of_ker h01 hinj0 v3 hv3_ker
  have hpd3 : pderiv 3 D = 0 := by
    have hv3_U0 : ∀ i : Fin 7, MvPolynomial.eval v3 (betaLinMap G 0 i) =
        ![0, 0, 0, G 2 * G 5, 0, 0, G 2 * G 4 * G 5] i := fun i ↦ by
      fin_cases i <;>
        simp [betaLinMap, eval_betaLinForm, lowerFace6, v3, Fin.sum_univ_six] <;> ring
    simp only [Fin.sum_univ_seven, hv3_U0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hpd0, hpd6, map_zero, zero_mul, mul_zero, zero_add, add_zero] at hrel3
    exact (mul_eq_zero.mp hrel3).resolve_left (fun h0 ↦ mul_ne_zero hc hv (C_eq_zero.mp h0))
  have hpd1 : pderiv 1 D = 0 := by linear_combination hpd123 - hpd2 - hpd3
  -- Three polynomial vectors in ker(U2) to kill pderiv 5 D:
  have hker2_pd5 : ∀ (w : Fin 10 → L),
      (∀ i : Fin 7, MvPolynomial.eval w (betaLinMap G 2 i) = 0) →
      MvPolynomial.eval w (betaLinForm G 1) ≠ 0 → pderiv 5 D = 0 := fun w hw hQ ↦ by
    have hrel := sum_eval_mul_pderiv_eq_zero_of_ker h02 hinj0 w hw
    simp only [Fin.sum_univ_seven, betaLinMap, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hpd0, hpd1, hpd2, hpd3, hpd6, mul_zero, zero_add, add_zero] at hrel
    have hP0 : MvPolynomial.eval w (betaLinForm G 0) = 0 := hw 4
    rw [hP0, map_zero, zero_mul, zero_add] at hrel
    exact (mul_eq_zero.mp hrel).resolve_left (fun h0 ↦ hQ (C_eq_zero.mp h0))
  have hpd5 : pderiv 5 D = 0 := by
    by_cases hu : G 3 ≠ 0
    · let w1 : Fin 10 → L := ![G 0 * G 2 * G 3, G 0 * G 2 * G 3, 0, -(G 0 ^ 2) * G 3,
        G 0 * G 2 ^ 2, 0, 0, 0, 0, 0]
      refine hker2_pd5 w1 (fun i ↦ ?_) ?_
      · fin_cases i <;>
          simp [betaLinMap, eval_betaLinForm, lowerFace6, w1, Fin.sum_univ_six]
        · linear_combination (G 0 * G 2 * G 3) * hs1
        · ring
        · ring
      · simp only [eval_betaLinForm, lowerFace6, w1, Fin.sum_univ_six, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        have hval : G 0 * (G 0 * G 2 * G 3) + G 1 * (G 0 * G 2 * G 3) + G 2 * (-(G 0 ^ 2) * G 3) +
            G 3 * (G 0 * G 2 ^ 2) + G 4 * 0 + G 5 * 0 = -(G 0 ^ 2 * G 2 * G 3) := by
          linear_combination (G 0 * G 2 * G 3) * hs1
        rw [hval]
        exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) hc) hu)
    · push Not at hu
      have hw_eq : G 4 = -G 5 := by linear_combination hs2 - hu
      by_cases hb : G 1 ≠ 0
      · let w2 : Fin 10 → L := ![G 1 * G 2 * G 4, -(G 0 * G 2 * G 4), 0, G 0 ^ 2 * G 4,
          0, 0, G 0 * G 2 ^ 2, 0, 0, 0]
        refine hker2_pd5 w2 (fun i ↦ ?_) ?_
        · fin_cases i <;>
            simp [betaLinMap, eval_betaLinForm, lowerFace6, w2, Fin.sum_univ_six]
          · ring
          · linear_combination (G 0 * G 2 * G 4) * hs1
          · ring
        · simp only [eval_betaLinForm, lowerFace6, w2, Fin.sum_univ_six, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]
          have hval : G 0 * (G 1 * G 2 * G 4) + G 1 * -(G 0 * G 2 * G 4) + G 2 * (G 0 ^ 2 * G 4) +
              G 3 * 0 + G 4 * (G 0 * G 2 ^ 2) + G 5 * 0 = -(G 0 * G 1 * G 2 * G 4) := by
            linear_combination (G 0 * G 2 * G 4) * hs1
          rw [hval]
          have hw_ne : G 4 ≠ 0 := by rw [hw_eq]; exact neg_ne_zero.mpr hv
          exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hw_ne)
      · push Not at hb
        let w3 : Fin 10 → L := ![-(G 1 * G 2 * G 4), G 0 * G 2 * G 4, 0, G 0 * G 1 * G 4,
          0, 0, 0, 0, G 0 * G 2 ^ 2, 0]
        refine hker2_pd5 w3 (fun i ↦ ?_) ?_
        · fin_cases i <;>
            simp [betaLinMap, eval_betaLinForm, lowerFace6, w3, Fin.sum_univ_six]
          · ring
          · ring
          · linear_combination (G 0 * G 2 * G 4) * hs1
        · simp only [eval_betaLinForm, lowerFace6, w3, Fin.sum_univ_six, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, hb]
          have hval : G 0 * -(0 * G 2 * G 4) + 0 * (G 0 * G 2 * G 4) + G 2 * (G 0 * 0 * G 4) +
              G 3 * 0 + G 4 * 0 + G 5 * (G 0 * G 2 ^ 2) = G 0 * G 2 ^ 2 * G 5 := by ring
          rw [hval]
          exact mul_ne_zero (mul_ne_zero ha (pow_ne_zero 2 hc)) hv
  -- Now D = C d * X 4 ^ r, so U0(D) ∣ U3(D) gives P ^ r ∣ Q ^ r, contradiction at X 7.
  obtain ⟨d, hdne, hDeq⟩ := eq_C_mul_X_pow_of_pderiv_eq_zero hDhom hDne 4 (fun k hk ↦ by
    fin_cases k
    · exact hpd0
    · exact hpd1
    · exact hpd2
    · exact hpd3
    · exact absurd rfl hk
    · exact hpd5
    · exact hpd6)
  rw [hDeq] at hdvd03
  simp only [map_mul, aeval_C, map_pow, aeval_X, MvPolynomial.algebraMap_eq, betaLinMap,
    Matrix.cons_val] at hdvd03
  have hdvd_pq : betaLinForm G 0 ^ r ∣ betaLinForm G 1 ^ r := by
    obtain ⟨q, hq⟩ := hdvd03
    refine ⟨q, ?_⟩
    have hCd : (C d : SrcPoly L) ≠ 0 := fun h0 ↦ hdne (C_eq_zero.mp h0)
    exact mul_left_cancel₀ hCd (by linear_combination hq)
  have hQne : betaLinForm G 1 ≠ 0 := by
    intro h0
    have h8 := congrArg (fun P ↦ MvPolynomial.eval 0 (pderiv 8 P)) h0
    rw [eval_zero_pderiv_betaLinForm] at h8
    simp [lowerFace6, Fin.sum_univ_six] at h8
    exact hv h8
  exact false_of_pow_dvd_pow_of_var hr
    (by simpa [betaLinMap] using isHomogeneous_betaLinMap G 0 5) hQne hdvd_pq 7
    (by rw [eval_zero_pderiv_betaLinForm]; simp [lowerFace6, Fin.sum_univ_six]; exact hv)
    (by rw [eval_zero_pderiv_betaLinForm]; simp [lowerFace6, Fin.sum_univ_six])

/-- **Subcase 2 (§32.3, `u = 0`)**: `G 0 = 0 ∧ G 2 ≠ 0 ∧ G 3 = 0 ∧ G 5 ≠ 0` is impossible. -/
theorem false_of_mixed_a_eq_zero_u_eq_zero {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (hIrr : Irreducible R) (h7 : (7 : Fin 8) ∈ R.vars)
    (hGA : GenericAgree (evalP R)) {y₀ : K} (hLP : HasLowerPivotNonzero R)
    (hUp : HasDoublySingularUpperPivot R y₀) (hCE : rename levelMap (evalAtExit R y₀) = 0)
    (ha : lowerGrad R y₀ 0 = 0) (hc : lowerGrad R y₀ 2 ≠ 0)
    (hu : lowerGrad R y₀ 3 = 0) (hv : lowerGrad R y₀ 5 ≠ 0) :
    False := by
  set L := RatFn (Fin 3) K
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨r, D, hr, hDhom, hDne, hpd0, hpd123, hdvd⟩ :=
    exists_leadingPivot_data hR hIrr h7 hGA hLP hUp hCE
  have hs1 : lowerGrad R y₀ 0 + lowerGrad R y₀ 1 + lowerGrad R y₀ 2 = 0 :=
    lowerGrad_singleton_sum hCE
  have hs2 : lowerGrad R y₀ 3 + lowerGrad R y₀ 4 + lowerGrad R y₀ 5 = 0 :=
    lowerGrad_pair_sum hCE
  set G := lowerGrad R y₀
  have hb : G 1 = -G 2 := by linear_combination hs1 - ha
  have hw : G 4 = -G 5 := by linear_combination hs2 - hu
  have hw_ne : G 4 ≠ 0 := by rw [hw]; exact neg_ne_zero.mpr hv
  have hdet0 : (linJacMatrix G 0 e0).det ≠ 0 := by rw [det_U0]; exact pow_ne_zero 3 hv
  have hdet1 : (linJacMatrix G 1 e1_cv).det ≠ 0 := by
    rw [det_U1_cv]; exact mul_ne_zero (pow_ne_zero 2 hc) hv
  have hdet2 : (linJacMatrix G 2 e2_cw).det ≠ 0 := by
    rw [det_U2_cw G ha hs1]; exact mul_ne_zero (pow_ne_zero 2 hc) hw_ne
  have hinj0 := aeval_betaLinMap_injective_of_linJac_ne_zero G 0 e0 e0_inj hdet0
  obtain ⟨c01, h01⟩ := aeval_betaLinMap_eq_C_mul_of_dvd hDhom (hdvd 1 0 e1_cv e1_cv_inj hdet1)
  obtain ⟨c02, h02⟩ := aeval_betaLinMap_eq_C_mul_of_dvd hDhom (hdvd 2 0 e2_cw e2_cw_inj hdet2)
  have hdvd03 := hdvd 0 3 e0 e0_inj hdet0
  -- Vector 1 in ker(U1): f = c, s2 = v, j = c → U0 = (0, 0, c, 0, 0, 0, 0) → pderiv 2 D = 0
  let v1 : Fin 10 → L := ![0, 0, G 5, 0, 0, G 2, 0, 0, 0, G 2]
  have hv1_ker : ∀ i : Fin 7, MvPolynomial.eval v1 (betaLinMap G 1 i) = 0 := fun i ↦ by
    fin_cases i <;>
      simp [betaLinMap, eval_betaLinForm, lowerFace6, v1, Fin.sum_univ_six, ha, hb, hu, hw] <;>
      ring
  have hpd2 : pderiv 2 D = 0 := by
    have hrel := sum_eval_mul_pderiv_eq_zero_of_ker h01 hinj0 v1 hv1_ker
    have hv1_U0 : ∀ i : Fin 7, MvPolynomial.eval v1 (betaLinMap G 0 i) =
        ![0, 0, G 2, 0, 0, 0, 0] i := fun i ↦ by
      fin_cases i <;>
        simp [betaLinMap, eval_betaLinForm, lowerFace6, v1, Fin.sum_univ_six, ha, hb, hu, hw] <;>
        ring
    simp only [Fin.sum_univ_seven, hv1_U0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, map_zero, zero_mul, zero_add, add_zero] at hrel
    exact (mul_eq_zero.mp hrel).resolve_left (fun h0 ↦ hc (C_eq_zero.mp h0))
  -- Vector 2 in ker(U2): e = 1 (all else 0) → U0 = (0, 1, 0, 0, 0, 0, 0) → pderiv 1 D = 0
  let v2 : Fin 10 → L := ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0]
  have hv2_ker : ∀ i : Fin 7, MvPolynomial.eval v2 (betaLinMap G 2 i) = 0 := fun i ↦ by
    fin_cases i <;>
      simp [betaLinMap, eval_betaLinForm, lowerFace6, v2, Fin.sum_univ_six, ha, hb, hu, hw]
  have hpd1 : pderiv 1 D = 0 := by
    have hrel := sum_eval_mul_pderiv_eq_zero_of_ker h02 hinj0 v2 hv2_ker
    have hv2_U0 : ∀ i : Fin 7, MvPolynomial.eval v2 (betaLinMap G 0 i) =
        ![0, 1, 0, 0, 0, 0, 0] i := fun i ↦ by
      fin_cases i <;>
        simp [betaLinMap, eval_betaLinForm, lowerFace6, v2, Fin.sum_univ_six, ha, hb, hu, hw]
    simp only [Fin.sum_univ_seven, hv2_U0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, map_zero, map_one, zero_mul, one_mul, zero_add, add_zero] at hrel
    exact hrel
  have hpd3 : pderiv 3 D = 0 := by linear_combination hpd123 - hpd1 - hpd2
  -- Vector 3 in ker(U1): g = c, s3 = v, j = -c → U0 = (0, 0, 0, c, 0, 0, -c v) → pderiv 6 D = 0
  let v3 : Fin 10 → L := ![0, 0, 0, G 5, 0, 0, G 2, 0, 0, -G 2]
  have hv3_ker : ∀ i : Fin 7, MvPolynomial.eval v3 (betaLinMap G 1 i) = 0 := fun i ↦ by
    fin_cases i <;>
      simp [betaLinMap, eval_betaLinForm, lowerFace6, v3, Fin.sum_univ_six, ha, hb, hu, hw] <;>
      ring
  have hpd6 : pderiv 6 D = 0 := by
    have hrel := sum_eval_mul_pderiv_eq_zero_of_ker h01 hinj0 v3 hv3_ker
    have hv3_U0 : ∀ i : Fin 7, MvPolynomial.eval v3 (betaLinMap G 0 i) =
        ![0, 0, 0, G 2, 0, 0, -(G 2 * G 5)] i := fun i ↦ by
      fin_cases i <;>
        simp [betaLinMap, eval_betaLinForm, lowerFace6, v3, Fin.sum_univ_six, ha, hb, hu, hw] <;>
        ring
    simp only [Fin.sum_univ_seven, hv3_U0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hpd3, map_zero, zero_mul, mul_zero, zero_add, add_zero] at hrel
    exact (mul_eq_zero.mp hrel).resolve_left
      (fun h0 ↦ neg_ne_zero.mpr (mul_ne_zero hc hv) (C_eq_zero.mp h0))
  -- Vector 4 in ker(U2): g = c, s3 = v, i = c → U0 = (0, 0, 0, c, 0, c v, 0) → pderiv 5 D = 0
  let v4 : Fin 10 → L := ![0, 0, 0, G 5, 0, 0, G 2, 0, G 2, 0]
  have hv4_ker : ∀ i : Fin 7, MvPolynomial.eval v4 (betaLinMap G 2 i) = 0 := fun i ↦ by
    fin_cases i <;>
      simp [betaLinMap, eval_betaLinForm, lowerFace6, v4, Fin.sum_univ_six, ha, hb, hu, hw] <;>
      ring
  have hpd5 : pderiv 5 D = 0 := by
    have hrel := sum_eval_mul_pderiv_eq_zero_of_ker h02 hinj0 v4 hv4_ker
    have hv4_U0 : ∀ i : Fin 7, MvPolynomial.eval v4 (betaLinMap G 0 i) =
        ![0, 0, 0, G 2, 0, G 2 * G 5, 0] i := fun i ↦ by
      fin_cases i <;>
        simp [betaLinMap, eval_betaLinForm, lowerFace6, v4, Fin.sum_univ_six, ha, hb, hu, hw] <;>
        ring
    simp only [Fin.sum_univ_seven, hv4_U0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hpd3, map_zero, zero_mul, mul_zero, zero_add, add_zero] at hrel
    exact (mul_eq_zero.mp hrel).resolve_left (fun h0 ↦ mul_ne_zero hc hv (C_eq_zero.mp h0))
  obtain ⟨d, hdne, hDeq⟩ := eq_C_mul_X_pow_of_pderiv_eq_zero hDhom hDne 4 (fun k hk ↦ by
    fin_cases k
    · exact hpd0
    · exact hpd1
    · exact hpd2
    · exact hpd3
    · exact absurd rfl hk
    · exact hpd5
    · exact hpd6)
  rw [hDeq] at hdvd03
  simp only [map_mul, aeval_C, map_pow, aeval_X, MvPolynomial.algebraMap_eq, betaLinMap,
    Matrix.cons_val] at hdvd03
  have hdvd_pq : betaLinForm G 0 ^ r ∣ betaLinForm G 1 ^ r := by
    obtain ⟨q, hq⟩ := hdvd03
    refine ⟨q, ?_⟩
    have hCd : (C d : SrcPoly L) ≠ 0 := fun h0 ↦ hdne (C_eq_zero.mp h0)
    exact mul_left_cancel₀ hCd (by linear_combination hq)
  have hQne : betaLinForm G 1 ≠ 0 := by
    intro h0
    have h8 := congrArg (fun P ↦ MvPolynomial.eval 0 (pderiv 8 P)) h0
    rw [eval_zero_pderiv_betaLinForm] at h8
    simp [lowerFace6, Fin.sum_univ_six] at h8
    exact hv h8
  exact false_of_pow_dvd_pow_of_var hr
    (by simpa [betaLinMap] using isHomogeneous_betaLinMap G 0 5) hQne hdvd_pq 7
    (by rw [eval_zero_pderiv_betaLinForm]; simp [lowerFace6, Fin.sum_univ_six]; exact hv)
    (by rw [eval_zero_pderiv_betaLinForm]; simp [lowerFace6, Fin.sum_univ_six])

/-- **Subcase 3 (§32.3, `v = 0`)**: `G 0 = 0 ∧ G 2 ≠ 0 ∧ G 5 = 0 ∧ G 3 ≠ 0` is impossible. -/
theorem false_of_mixed_a_eq_zero_v_eq_zero {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (hIrr : Irreducible R) (h7 : (7 : Fin 8) ∈ R.vars)
    (hGA : GenericAgree (evalP R)) {y₀ : K} (hLP : HasLowerPivotNonzero R)
    (hUp : HasDoublySingularUpperPivot R y₀) (hCE : rename levelMap (evalAtExit R y₀) = 0)
    (ha : lowerGrad R y₀ 0 = 0) (hc : lowerGrad R y₀ 2 ≠ 0)
    (hv : lowerGrad R y₀ 5 = 0) (hu : lowerGrad R y₀ 3 ≠ 0) :
    False := by
  set L := RatFn (Fin 3) K
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨r, D, hr, hDhom, hDne, hpd0, hpd123, hdvd⟩ :=
    exists_leadingPivot_data hR hIrr h7 hGA hLP hUp hCE
  have hs1 : lowerGrad R y₀ 0 + lowerGrad R y₀ 1 + lowerGrad R y₀ 2 = 0 :=
    lowerGrad_singleton_sum hCE
  have hs2 : lowerGrad R y₀ 3 + lowerGrad R y₀ 4 + lowerGrad R y₀ 5 = 0 :=
    lowerGrad_pair_sum hCE
  set G := lowerGrad R y₀
  have hb : G 1 = -G 2 := by linear_combination hs1 - ha
  have hw : G 4 = -G 3 := by linear_combination hs2 - hv
  have hw_ne : G 4 ≠ 0 := by rw [hw]; exact neg_ne_zero.mpr hu
  have hdet3 : (linJacMatrix G 3 e3).det ≠ 0 := by rw [det_U3]; exact pow_ne_zero 3 hu
  have hdet1 : (linJacMatrix G 1 e1_cw).det ≠ 0 := by
    rw [det_U1_cw]; exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hc) hw_ne)
  have hdet2 : (linJacMatrix G 2 e2_cw).det ≠ 0 := by
    rw [det_U2_cw G ha hs1]; exact mul_ne_zero (pow_ne_zero 2 hc) hw_ne
  have hinj3 := aeval_betaLinMap_injective_of_linJac_ne_zero G 3 e3 e3_inj hdet3
  have hinj2 := aeval_betaLinMap_injective_of_linJac_ne_zero G 2 e2_cw e2_cw_inj hdet2
  obtain ⟨c31, h31⟩ := aeval_betaLinMap_eq_C_mul_of_dvd hDhom (hdvd 1 3 e1_cw e1_cw_inj hdet1)
  obtain ⟨c32, h32⟩ := aeval_betaLinMap_eq_C_mul_of_dvd hDhom (hdvd 2 3 e2_cw e2_cw_inj hdet2)
  have hdvd30 := hdvd 3 0 e3 e3_inj hdet3
  -- Vector 1 in ker(U1): j = 1 → U3 = (0, 0, 0, 1, 0, 0, 0) → pderiv 3 D = 0
  let v1 : Fin 10 → L := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  have hv1_ker : ∀ i : Fin 7, MvPolynomial.eval v1 (betaLinMap G 1 i) = 0 := fun i ↦ by
    fin_cases i <;>
      simp [betaLinMap, eval_betaLinForm, lowerFace6, v1, Fin.sum_univ_six, ha, hb, hv, hw]
  have hpd3 : pderiv 3 D = 0 := by
    have hrel := sum_eval_mul_pderiv_eq_zero_of_ker h31 hinj3 v1 hv1_ker
    have hv1_U3 : ∀ i : Fin 7, MvPolynomial.eval v1 (betaLinMap G 3 i) =
        ![0, 0, 0, 1, 0, 0, 0] i := fun i ↦ by
      fin_cases i <;>
        simp [betaLinMap, eval_betaLinForm, lowerFace6, v1, Fin.sum_univ_six, ha, hb, hv, hw]
    simp only [Fin.sum_univ_seven, hv1_U3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, map_zero, map_one, zero_mul, one_mul, zero_add, add_zero] at hrel
    exact hrel
  -- Vector 2 in ker(U1): s2 = u, s3 = u, f = c, g = c → U3 = (u, c, 0, 0, 0, 0, 0) → pderiv 1 D = 0
  let v2 : Fin 10 → L := ![0, 0, G 3, G 3, 0, G 2, G 2, 0, 0, 0]
  have hv2_ker : ∀ i : Fin 7, MvPolynomial.eval v2 (betaLinMap G 1 i) = 0 := fun i ↦ by
    fin_cases i <;>
      simp [betaLinMap, eval_betaLinForm, lowerFace6, v2, Fin.sum_univ_six, ha, hb, hv, hw] <;>
      ring
  have hpd1 : pderiv 1 D = 0 := by
    have hrel := sum_eval_mul_pderiv_eq_zero_of_ker h31 hinj3 v2 hv2_ker
    have hv2_U3 : ∀ i : Fin 7, MvPolynomial.eval v2 (betaLinMap G 3 i) =
        ![G 3, G 2, 0, 0, 0, 0, 0] i := fun i ↦ by
      fin_cases i <;>
        simp [betaLinMap, eval_betaLinForm, lowerFace6, v2, Fin.sum_univ_six, ha, hb, hv, hw] <;>
        ring
    simp only [Fin.sum_univ_seven, hv2_U3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hpd0, map_zero, zero_mul, mul_zero, zero_add, add_zero] at hrel
    exact (mul_eq_zero.mp hrel).resolve_left (fun h0 ↦ hc (C_eq_zero.mp h0))
  have hpd2 : pderiv 2 D = 0 := by linear_combination hpd123 - hpd1 - hpd3
  -- Notice Q = P + R!
  have hQ_eq : betaLinForm G 1 = betaLinForm G 0 + betaLinForm G 2 := by
    simp only [betaLinForm, lowerFace6, Fin.sum_univ_six, ha, hb, hv, hw, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, map_zero, map_neg, zero_mul, zero_add, add_zero]
    ring
  -- Translate h32 into MvPolynomial (Fin 7) L: D(X 4 + X 5, X 5, X 6) = C c32 * D(X 4, X 5, X 6).
  let sh : Fin 7 → MvPolynomial (Fin 7) L := ![X 0, X 1, X 2, X 3, X 4 + X 5, X 5, X 6]
  have hshift1 : aeval sh D = C c32 * D := by
    apply hinj2
    rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq]
    have hcomp_alg : (aeval (betaLinMap G 2)).comp (aeval sh) =
        aeval (![X 2, X 5, X 7, X 9, betaLinForm G 1, betaLinForm G 2, betaLinForm G 3] :
          Fin 7 → SrcPoly L) := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i <;> simp [sh, betaLinMap, hQ_eq]
    rw [show aeval (betaLinMap G 2) (aeval sh D) =
        ((aeval (betaLinMap G 2)).comp (aeval sh)) D from rfl, hcomp_alg]
    have heq_U3 : aeval (![X 2, X 5, X 7, X 9, betaLinForm G 1, betaLinForm G 2, betaLinForm G 3] :
          Fin 7 → SrcPoly L) D = aeval (betaLinMap G 3) D := by
      rw [D.as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [aeval_monomial, aeval_monomial]
      congr 1
      refine Finsupp.prod_congr fun i hi ↦ ?_
      have hm_ne : D.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
      have hmi : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
      have hnot_lt : ∀ k : Fin 7, pderiv k D = 0 → m k = 0 := fun k hk ↦ by
        by_contra hmk
        have hsub : (m - Finsupp.single k 1) + Finsupp.single k 1 = m := by
          ext j
          by_cases hj : j = k
          · rw [hj]; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
          · simp [Finsupp.single_eq_of_ne hj]
        have h0 := congrArg (fun P : MvPolynomial (Fin 7) L ↦ P.coeff (m - Finsupp.single k 1)) hk
        rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, hsub] at h0
        have hcast : (((m - Finsupp.single k 1 : Fin 7 →₀ ℕ) k) : L) + 1 = (m k : L) := by
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
          exact_mod_cast Nat.sub_add_cancel (Nat.pos_of_ne_zero hmk)
        rw [hcast] at h0
        exact mul_ne_zero hm_ne (Nat.cast_ne_zero.mpr hmk) h0
      fin_cases i
      · exact absurd (hnot_lt 0 hpd0) hmi
      · exact absurd (hnot_lt 1 hpd1) hmi
      · exact absurd (hnot_lt 2 hpd2) hmi
      · exact absurd (hnot_lt 3 hpd3) hmi
      · rfl
      · rfl
      · rfl
    rw [heq_U3, h32]
  have hpd4 : pderiv 4 D = 0 := pderiv_four_eq_zero_of_shear hDne hshift1
  -- Step 3: pderiv 5 D = 0 via dirDeriv along X 4 (e appears in Q = U1[5] with coeff u, not in R, S).
  have hc31_ne : c31 ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at h31
    exact hDne (hinj3 (by simpa using h31))
  have hinj1 := aeval_betaLinMap_injective_of_linJac_ne_zero G 1 e1_cw e1_cw_inj hdet1
  have hpd5 : pderiv 5 D = 0 := by
    let ve : Fin 10 → L := ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0]
    have hd_lhs : dirDeriv ve (aeval (betaLinMap G 3) D) = 0 := by
      rw [dirDeriv_aeval ve (isHomogeneous_betaLinMap G 3)]
      have hve3 : ∀ i : Fin 7, MvPolynomial.eval ve (betaLinMap G 3 i) =
          ![0, 0, 0, 0, G 3, 0, 0] i := fun i ↦ by
        fin_cases i <;> simp [betaLinMap, eval_betaLinForm, lowerFace6, ve, Fin.sum_univ_six]
      have hsum0 : ∑ i : Fin 7, C (MvPolynomial.eval ve (betaLinMap G 3 i)) * pderiv i D = 0 := by
        simp only [Fin.sum_univ_seven, hve3, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, hpd4, map_zero, zero_mul, mul_zero, add_zero]
      rw [hsum0, map_zero]
    rw [h31, dirDeriv_mul, dirDeriv_C, zero_mul, zero_add,
      dirDeriv_aeval ve (isHomogeneous_betaLinMap G 1)] at hd_lhs
    have hve1 : ∀ i : Fin 7, MvPolynomial.eval ve (betaLinMap G 1 i) =
        ![0, 1, 0, 0, G 3, G 3, 0] i := fun i ↦ by
      fin_cases i <;> simp [betaLinMap, eval_betaLinForm, lowerFace6, ve, Fin.sum_univ_six]
    have hsum1 : ∑ i : Fin 7, C (MvPolynomial.eval ve (betaLinMap G 1 i)) * pderiv i D =
        C (G 3) * pderiv 5 D := by
      simp only [Fin.sum_univ_seven, hve1, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, hpd1, hpd4, map_zero, map_one, zero_mul, mul_zero, zero_add, add_zero]
    rw [hsum1, map_mul, aeval_C, MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul] at hd_lhs
    have h0 : aeval (betaLinMap G 1) (pderiv 5 D) = 0 :=
      (mul_eq_zero.mp hd_lhs).resolve_left (fun h ↦ mul_ne_zero hc31_ne hu (C_eq_zero.mp h))
    exact hinj1 (by simpa using h0)
  -- Now D = C d * X 6 ^ r, so U3(D) ∣ U0(D) gives S ^ r ∣ R ^ r, contradiction at X 7!
  obtain ⟨d, hdne, hDeq⟩ := eq_C_mul_X_pow_of_pderiv_eq_zero hDhom hDne 6 (fun k hk ↦ by
    fin_cases k
    · exact hpd0
    · exact hpd1
    · exact hpd2
    · exact hpd3
    · exact hpd4
    · exact hpd5
    · exact absurd rfl hk)
  rw [hDeq] at hdvd30
  simp only [map_mul, aeval_C, map_pow, aeval_X, MvPolynomial.algebraMap_eq, betaLinMap,
    Matrix.cons_val] at hdvd30
  have hdvd_sr : betaLinForm G 3 ^ r ∣ betaLinForm G 2 ^ r := by
    obtain ⟨q, hq⟩ := hdvd30
    refine ⟨q, ?_⟩
    have hCd : (C d : SrcPoly L) ≠ 0 := fun h0 ↦ hdne (C_eq_zero.mp h0)
    exact mul_left_cancel₀ hCd (by linear_combination hq)
  have hRne : betaLinForm G 2 ≠ 0 := by
    intro h0
    have h5 := congrArg (fun P ↦ MvPolynomial.eval 0 (pderiv 5 P)) h0
    rw [eval_zero_pderiv_betaLinForm] at h5
    simp [lowerFace6, Fin.sum_univ_six] at h5
    exact hu h5
  exact false_of_pow_dvd_pow_of_var hr
    (by simpa [betaLinMap] using isHomogeneous_betaLinMap G 0 6) hRne hdvd_sr 7
    (by rw [eval_zero_pderiv_betaLinForm]; simp [lowerFace6, Fin.sum_univ_six]; exact hu)
    (by rw [eval_zero_pderiv_betaLinForm]; simp [lowerFace6, Fin.sum_univ_six])

/-- **Subcase 4 (§32.2)**: `G 0 = 0 ∧ G 2 ≠ 0 ∧ G 3 ≠ 0 ∧ G 5 ≠ 0` is impossible. -/
theorem false_of_mixed_a_eq_zero_uv_ne_zero {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (hIrr : Irreducible R) (h7 : (7 : Fin 8) ∈ R.vars)
    (hGA : GenericAgree (evalP R)) {y₀ : K} (hLP : HasLowerPivotNonzero R)
    (hUp : HasDoublySingularUpperPivot R y₀) (hCE : rename levelMap (evalAtExit R y₀) = 0)
    (ha : lowerGrad R y₀ 0 = 0) (hc : lowerGrad R y₀ 2 ≠ 0)
    (hu : lowerGrad R y₀ 3 ≠ 0) (hv : lowerGrad R y₀ 5 ≠ 0) :
    False := by
  set L := RatFn (Fin 3) K
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨r, D, hr, hDhom, hDne, hpd0, hpd123, hdvd⟩ :=
    exists_leadingPivot_data hR hIrr h7 hGA hLP hUp hCE
  have hs1 : lowerGrad R y₀ 0 + lowerGrad R y₀ 1 + lowerGrad R y₀ 2 = 0 :=
    lowerGrad_singleton_sum hCE
  have hs2 : lowerGrad R y₀ 3 + lowerGrad R y₀ 4 + lowerGrad R y₀ 5 = 0 :=
    lowerGrad_pair_sum hCE
  set G := lowerGrad R y₀
  have hb : G 1 = -G 2 := by linear_combination hs1 - ha
  have hdet0 : (linJacMatrix G 0 e0).det ≠ 0 := by rw [det_U0]; exact pow_ne_zero 3 hv
  have hdet1 : (linJacMatrix G 1 e1_cv).det ≠ 0 := by
    rw [det_U1_cv]; exact mul_ne_zero (pow_ne_zero 2 hc) hv
  have hdet3 : (linJacMatrix G 3 e3).det ≠ 0 := by rw [det_U3]; exact pow_ne_zero 3 hu
  have hinj0 := aeval_betaLinMap_injective_of_linJac_ne_zero G 0 e0 e0_inj hdet0
  obtain ⟨c01, h01⟩ := aeval_betaLinMap_eq_C_mul_of_dvd hDhom (hdvd 1 0 e1_cv e1_cv_inj hdet1)
  obtain ⟨c03, h03⟩ := aeval_betaLinMap_eq_C_mul_of_dvd hDhom (hdvd 3 0 e3 e3_inj hdet3)
  -- Vector 1 in ker(U3): e = c, s1 = u → U0 = (0, c, 0, 0, 0, 0, 0) → pderiv 1 D = 0
  let v1 : Fin 10 → L := ![0, G 3, 0, 0, G 2, 0, 0, 0, 0, 0]
  have hv1_ker : ∀ i : Fin 7, MvPolynomial.eval v1 (betaLinMap G 3 i) = 0 := fun i ↦ by
    fin_cases i <;>
      (simp [betaLinMap, eval_betaLinForm, lowerFace6, v1, Fin.sum_univ_six, ha, hb]; try ring)
  have hpd1 : pderiv 1 D = 0 := by
    have hrel := sum_eval_mul_pderiv_eq_zero_of_ker h03 hinj0 v1 hv1_ker
    have hv1_U0 : ∀ i : Fin 7, MvPolynomial.eval v1 (betaLinMap G 0 i) =
        ![0, G 2, 0, 0, 0, 0, 0] i := fun i ↦ by
      fin_cases i <;>
        (simp [betaLinMap, eval_betaLinForm, lowerFace6, v1, Fin.sum_univ_six, ha, hb]; try ring)
    simp only [Fin.sum_univ_seven, hv1_U0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, map_zero, zero_mul, zero_add, add_zero] at hrel
    exact (mul_eq_zero.mp hrel).resolve_left (fun h0 ↦ hc (C_eq_zero.mp h0))
  -- Vector 2 in ker(U3): f = c, s2 = u, h = c → U0 = (0, 0, c, 0, 0, 0, 0) → pderiv 2 D = 0
  let v2 : Fin 10 → L := ![0, 0, G 3, 0, 0, G 2, 0, G 2, 0, 0]
  have hv2_ker : ∀ i : Fin 7, MvPolynomial.eval v2 (betaLinMap G 3 i) = 0 := fun i ↦ by
    fin_cases i <;>
      simp [betaLinMap, eval_betaLinForm, lowerFace6, v2, Fin.sum_univ_six, ha, hb] <;> ring
  have hpd2 : pderiv 2 D = 0 := by
    have hrel := sum_eval_mul_pderiv_eq_zero_of_ker h03 hinj0 v2 hv2_ker
    have hv2_U0 : ∀ i : Fin 7, MvPolynomial.eval v2 (betaLinMap G 0 i) =
        ![0, 0, G 2, 0, 0, 0, 0] i := fun i ↦ by
      fin_cases i <;>
        simp [betaLinMap, eval_betaLinForm, lowerFace6, v2, Fin.sum_univ_six, ha, hb]
      · linear_combination G 2 * hs2
      · ring
    simp only [Fin.sum_univ_seven, hv2_U0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, map_zero, zero_mul, zero_add, add_zero] at hrel
    exact (mul_eq_zero.mp hrel).resolve_left (fun h0 ↦ hc (C_eq_zero.mp h0))
  have hpd3 : pderiv 3 D = 0 := by linear_combination hpd123 - hpd1 - hpd2
  -- Vector 3 in ker(U1): f = c v, s2 = -w v, j = -c w → U0 = (0, 0, c v, 0, 0, 0, u c v) → pderiv 6 D = 0
  let v3 : Fin 10 → L := ![0, 0, -(G 4 * G 5), 0, 0, G 2 * G 5, 0, 0, 0, -(G 2 * G 4)]
  have hv3_ker : ∀ i : Fin 7, MvPolynomial.eval v3 (betaLinMap G 1 i) = 0 := fun i ↦ by
    fin_cases i <;>
      simp [betaLinMap, eval_betaLinForm, lowerFace6, v3, Fin.sum_univ_six, ha, hb] <;> ring
  have hpd6 : pderiv 6 D = 0 := by
    have hrel := sum_eval_mul_pderiv_eq_zero_of_ker h01 hinj0 v3 hv3_ker
    have hv3_U0 : ∀ i : Fin 7, MvPolynomial.eval v3 (betaLinMap G 0 i) =
        ![0, 0, G 2 * G 5, 0, 0, 0, G 2 * G 3 * G 5] i := fun i ↦ by
      fin_cases i <;>
        simp [betaLinMap, eval_betaLinForm, lowerFace6, v3, Fin.sum_univ_six, ha, hb] <;> ring
    simp only [Fin.sum_univ_seven, hv3_U0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hpd2, map_zero, zero_mul, mul_zero, zero_add, add_zero] at hrel
    exact (mul_eq_zero.mp hrel).resolve_left
      (fun h0 ↦ mul_ne_zero (mul_ne_zero hc hu) hv (C_eq_zero.mp h0))
  -- Differentiate h03 with dirDeriv (X 7): h appears in P (coeff v) and S (coeff u), not Q, R.
  let vh : Fin 10 → L := ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0]
  have hpd4 : pderiv 4 D = 0 := by
    have h0 : dirDeriv vh (aeval (betaLinMap G 0) D) = 0 := by
      rw [h03, dirDeriv_mul, dirDeriv_C, zero_mul, zero_add,
        dirDeriv_aeval vh (isHomogeneous_betaLinMap G 3)]
      have hvh3 : ∀ i : Fin 7, MvPolynomial.eval vh (betaLinMap G 3 i) =
          ![0, 0, 0, 0, 0, 0, G 3] i := fun i ↦ by
        fin_cases i <;> simp [betaLinMap, eval_betaLinForm, lowerFace6, vh, Fin.sum_univ_six]
      have hsum0 : ∑ i : Fin 7, C (MvPolynomial.eval vh (betaLinMap G 3 i)) * pderiv i D = 0 := by
        simp only [Fin.sum_univ_seven, hvh3, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, hpd6, map_zero, zero_mul, mul_zero, add_zero]
      rw [hsum0, map_zero, mul_zero]
    rw [dirDeriv_aeval vh (isHomogeneous_betaLinMap G 0)] at h0
    have hvh0 : ∀ i : Fin 7, MvPolynomial.eval vh (betaLinMap G 0 i) =
        ![0, 0, 0, 0, G 5, 0, 0] i := fun i ↦ by
      fin_cases i <;> simp [betaLinMap, eval_betaLinForm, lowerFace6, vh, Fin.sum_univ_six]
    have hsum1 : ∑ i : Fin 7, C (MvPolynomial.eval vh (betaLinMap G 0 i)) * pderiv i D =
        C (G 5) * pderiv 4 D := by
      simp only [Fin.sum_univ_seven, hvh0, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, map_zero, zero_mul, zero_add, add_zero]
    rw [hsum1] at h0
    have h1 : C (G 5) * pderiv 4 D = 0 := hinj0 (by rw [map_zero]; exact h0)
    exact (mul_eq_zero.mp h1).resolve_left (fun h ↦ hv (C_eq_zero.mp h))
  -- Now D = C d * X 5 ^ r, so U0(D) ∣ U3(D) gives Q ^ r ∣ R ^ r, contradicting X 8 (i)!
  obtain ⟨d, hdne, hDeq⟩ := eq_C_mul_X_pow_of_pderiv_eq_zero hDhom hDne 5 (fun k hk ↦ by
    fin_cases k
    · exact hpd0
    · exact hpd1
    · exact hpd2
    · exact hpd3
    · exact hpd4
    · exact absurd rfl hk
    · exact hpd6)
  have hdvd03 := hdvd 0 3 e0 e0_inj hdet0
  rw [hDeq] at hdvd03
  simp only [map_mul, aeval_C, map_pow, aeval_X, MvPolynomial.algebraMap_eq, betaLinMap,
    Matrix.cons_val] at hdvd03
  have hdvd_qr : betaLinForm G 1 ^ r ∣ betaLinForm G 2 ^ r := by
    obtain ⟨q, hq⟩ := hdvd03
    refine ⟨q, ?_⟩
    have hCd : (C d : SrcPoly L) ≠ 0 := fun h0 ↦ hdne (C_eq_zero.mp h0)
    exact mul_left_cancel₀ hCd (by linear_combination hq)
  have hRne : betaLinForm G 2 ≠ 0 := by
    intro h0
    have h9 := congrArg (fun P ↦ MvPolynomial.eval 0 (pderiv 9 P)) h0
    rw [eval_zero_pderiv_betaLinForm] at h9
    simp [lowerFace6, Fin.sum_univ_six] at h9
    exact hv h9
  exact false_of_pow_dvd_pow_of_var hr
    (by simpa [betaLinMap] using isHomogeneous_betaLinMap G 0 6) hRne hdvd_qr 8
    (by rw [eval_zero_pderiv_betaLinForm]; simp [lowerFace6, Fin.sum_univ_six]; exact hv)
    (by rw [eval_zero_pderiv_betaLinForm]; simp [lowerFace6, Fin.sum_univ_six])

/-- **Unconditional mixed-gradient exclusion (§32 + §42.1)**:
no irreducible multiaffine generically agreeing cube rule with `7 ∈ R.vars`, constant exit `y₀`,
nonzero lower level pivot, and doubly singular upper pivot can have a mixed lower gradient. -/
theorem false_of_mixed_lowerGrad {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (hIrr : Irreducible R) (h7 : (7 : Fin 8) ∈ R.vars)
    (hGA : GenericAgree (evalP R)) {y₀ : K} (hLP : HasLowerPivotNonzero R)
    (hUp : HasDoublySingularUpperPivot R y₀) (hCE : rename levelMap (evalAtExit R y₀) = 0)
    (hmix : IsMixedGrad (lowerGrad R y₀)) : False := by
  have hs1 : lowerGrad R y₀ 0 + lowerGrad R y₀ 1 + lowerGrad R y₀ 2 = 0 :=
    lowerGrad_singleton_sum hCE
  have hs2 : lowerGrad R y₀ 3 + lowerGrad R y₀ 4 + lowerGrad R y₀ 5 = 0 :=
    lowerGrad_pair_sum hCE
  have hpair : lowerGrad R y₀ 3 ≠ 0 ∨ lowerGrad R y₀ 5 ≠ 0 := by
    by_contra hnot
    push Not at hnot
    have h4 : lowerGrad R y₀ 4 = 0 := by linear_combination hs2 - hnot.1 - hnot.2
    rcases hmix.2 with h3 | h4' | h5
    · exact h3 hnot.1
    · exact h4' h4
    · exact h5 hnot.2
  have hsing : lowerGrad R y₀ 0 ≠ 0 ∨ lowerGrad R y₀ 2 ≠ 0 := by
    by_contra hnot
    push Not at hnot
    have h1 : lowerGrad R y₀ 1 = 0 := by linear_combination hs1 - hnot.1 - hnot.2
    rcases hmix.1 with h0 | h1' | h2
    · exact h0 hnot.1
    · exact h1' h1
    · exact h2 hnot.2
  have hrev_R : PolyMA (rename (Symmetry.gen 2) R) ∧
      Irreducible (rename (Symmetry.gen 2) R) ∧
      (7 : Fin 8) ∈ (rename (Symmetry.gen 2) R).vars ∧
      GenericAgree (evalP (rename (Symmetry.gen 2) R)) ∧
      HasLowerPivotNonzero (rename (Symmetry.gen 2) R) ∧
      HasDoublySingularUpperPivot (rename (Symmetry.gen 2) R) y₀ ∧
      rename levelMap (evalAtExit (rename (Symmetry.gen 2) R) y₀) = 0 := by
    refine ⟨polyMA_rename_gen2 hR, (irreducible_rename_iff R).mpr hIrr, ?_,
      (genericAgree_rename_iff R).mpr hGA, hasLowerPivotNonzero_rename_gen2 hLP,
      hasDoublySingularUpperPivot_rename_gen2 hR hUp, constantExit_rename_gen2 hCE⟩
    rw [mem_vars_iff_degreeOf_ne_zero] at h7 ⊢
    have hd := degreeOf_rename_of_injective (Symmetry.gen 2).injective (7 : Fin 8) (p := R)
    rw [show Symmetry.gen 2 7 = 7 from rfl] at hd
    rwa [hd]
  have hgrad_rev := lowerGrad_rename_gen2 hR y₀
  by_cases ha : lowerGrad R y₀ 0 = 0
  · have hc : lowerGrad R y₀ 2 ≠ 0 := hsing.resolve_left (not_not.mpr ha)
    by_cases hu : lowerGrad R y₀ 3 = 0
    · have hv : lowerGrad R y₀ 5 ≠ 0 := hpair.resolve_left (not_not.mpr hu)
      exact false_of_mixed_a_eq_zero_u_eq_zero hR hIrr h7 hGA hLP hUp hCE ha hc hu hv
    · by_cases hv : lowerGrad R y₀ 5 = 0
      · exact false_of_mixed_a_eq_zero_v_eq_zero hR hIrr h7 hGA hLP hUp hCE ha hc hv hu
      · exact false_of_mixed_a_eq_zero_uv_ne_zero hR hIrr h7 hGA hLP hUp hCE ha hc hu hv
  · by_cases hc : lowerGrad R y₀ 2 = 0
    · have ha' : lowerGrad (rename (Symmetry.gen 2) R) y₀ 0 = 0 := by
        rw [hgrad_rev]; exact hc
      have hc' : lowerGrad (rename (Symmetry.gen 2) R) y₀ 2 ≠ 0 := by
        rw [hgrad_rev]; exact ha
      have hpair' : lowerGrad (rename (Symmetry.gen 2) R) y₀ 3 ≠ 0 ∨
          lowerGrad (rename (Symmetry.gen 2) R) y₀ 5 ≠ 0 := by
        rw [hgrad_rev]; exact hpair.symm
      by_cases hu' : lowerGrad (rename (Symmetry.gen 2) R) y₀ 3 = 0
      · have hv' : lowerGrad (rename (Symmetry.gen 2) R) y₀ 5 ≠ 0 :=
          hpair'.resolve_left (not_not.mpr hu')
        exact false_of_mixed_a_eq_zero_u_eq_zero hrev_R.1 hrev_R.2.1 hrev_R.2.2.1
          hrev_R.2.2.2.1 hrev_R.2.2.2.2.1 hrev_R.2.2.2.2.2.1 hrev_R.2.2.2.2.2.2 ha' hc' hu' hv'
      · by_cases hv' : lowerGrad (rename (Symmetry.gen 2) R) y₀ 5 = 0
        · exact false_of_mixed_a_eq_zero_v_eq_zero hrev_R.1 hrev_R.2.1 hrev_R.2.2.1
            hrev_R.2.2.2.1 hrev_R.2.2.2.2.1 hrev_R.2.2.2.2.2.1 hrev_R.2.2.2.2.2.2 ha' hc' hv' hu'
        · exact false_of_mixed_a_eq_zero_uv_ne_zero hrev_R.1 hrev_R.2.1 hrev_R.2.2.1
            hrev_R.2.2.2.1 hrev_R.2.2.2.2.1 hrev_R.2.2.2.2.2.1 hrev_R.2.2.2.2.2.2 ha' hc' hu' hv'
    · rcases hpair with hu | hv
      · have ha' : lowerGrad (rename (Symmetry.gen 2) R) y₀ 0 ≠ 0 := by
          rw [hgrad_rev]; exact hc
        have hc' : lowerGrad (rename (Symmetry.gen 2) R) y₀ 2 ≠ 0 := by
          rw [hgrad_rev]; exact ha
        have hv' : lowerGrad (rename (Symmetry.gen 2) R) y₀ 5 ≠ 0 := by
          rw [hgrad_rev]; exact hu
        exact false_of_mixed_a_c_v_ne_zero hrev_R.1 hrev_R.2.1 hrev_R.2.2.1
          hrev_R.2.2.2.1 hrev_R.2.2.2.2.1 hrev_R.2.2.2.2.2.1 hrev_R.2.2.2.2.2.2 ha' hc' hv'
      · exact false_of_mixed_a_c_v_ne_zero hR hIrr h7 hGA hLP hUp hCE ha hc hv

end MixedExclusion

end
end IntegrableSystems.CubeType.O2ResidualWeightedBetaMixed
