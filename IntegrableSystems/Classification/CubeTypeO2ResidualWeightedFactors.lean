module

public import IntegrableSystems.Classification.CubeTypeO2ResidualWeightedNormal
public import IntegrableSystems.Classification.CubeTypeO2ConjS2Sigma
public import IntegrableSystems.Classification.CubeTypeReversalTransport

/-!
# No singleton difference factor for good rules (tower Lemma 111.1) and factor-free exclusion

Notes: `docs/conjectures/o2-jet-tower.md` Lemma 111.1 (lines 6131–6165) and
`docs/conjectures/o2-rds-astra.md` §38–39.

For a field `K` of characteristic zero and a `GoodRule R` (`PolyMA R ∧ Irreducible R ∧
R.vars = Finset.univ ∧ GenericAgree (evalP R)`), this module proves:

1. **Multiaffine difference-factor algebra**:
   - `rename_subEqMap_eq_zero_iff_dvd`: `(X i - X j) ∣ f ↔ rename (subEqMap i j) f = 0`.
   - `eq_zero_of_dvd_two_diffs`: a polynomial of degree `≤ 1` in `X a` and `X b` divisible by
     both `X a - X b` and `X a - X c` (`a, b, c` distinct) is zero.
2. **Hyperplane triangular dominance and upper-pivot vanishing**:
   - For any pair `(p, q) ∈ {(2, 3), (1, 3)}` with `(X p - X q) ∣ zs 7 R`, on each of the three
     hyperplanes `H_l` of Lemma 111.1, triangular independence (`eq_zero_of_eval_triangular`)
     shows the dominant upper cube has `upperB ≠ 0` on `H_l`, forcing `upperA = 0` on `H_l` for
     the vanishing upper cube `m`.
   - On `H_l`, triangular independence of the 6-tuple of `m` forces the special lower cube's
     solved value to be independent of its private singleton variable, which factors directly as
     `Q' * (A'|_{X_q = X_p}) = 0`, giving `(X s - X t) ∣ Q ∨ (X s - X t) ∣ A|_{X_q = X_p}`.
   - Since `Q ≠ 0` is multiaffine, at most one of `X 4 - X 5`, `X 4 - X 6`, `X 5 - X 6` divides
     `Q`; hence at least two divide `A|_{X_q = X_p}`, forcing `A|_{X_q = X_p} = 0`, i.e.,
     `(X p - X q) ∣ A`, contradicting `IsRelPrime A B`.
3. **Rule-level no-singleton-difference-factor theorem (`noSingletonDiffFactor_of_goodRule`)**:
   - Case `(1, 2)` reduces to `(2, 3)` via the proved order reversal `Symmetry.gen 2`
     (`CubeTypeReversalTransport`).
   - General `y₀ : K` reduces to `y₀ = 0` via common translation `goodRule_aeval_transl`
     (`CubeTypeO2ConjS2Sigma`).
4. **Factor-free constant-exit zero-gradient exclusion
   (`false_of_goodRule_constantExit_zeroGrad_flatnessCubicsZero`)**:
   - Eliminates `NoSingletonDiffFactor (evalAtExit R y₀)` from
     `O2ResidualWeightedNormal.false_of_constantExit_zeroGrad_of_noDiffFactor`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ResidualWeightedFactors

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2ResidualPivot
open IntegrableSystems.CubeType.O2ResidualHessian
open IntegrableSystems.CubeType.O2ResidualWeightedNormal
open IntegrableSystems.CubeType.O2ConjSInfra
open IntegrableSystems.CubeType.O2ConjS2 (GoodRule SolvedDep transl goodRule_aeval_transl)
open IntegrableSystems.CubeType.ReversalTransport

noncomputable section

variable {K : Type*} [Field K]

/-! ## 1. Elementary multiaffine difference-factor algebra -/

/-- Variable substitution map `j ↦ i`, fixing all other variables. -/
def subEqMap {σ : Type*} [DecidableEq σ] (i j : σ) : σ → σ :=
  update id j i

private theorem mem_vars_of_mem_support {σ : Type*} [DecidableEq σ] {P : MvPolynomial σ K}
    {m : σ →₀ ℕ} (hm : m ∈ P.support) {v : σ} (hv : v ∈ m.support) : v ∈ P.vars :=
  mem_vars_iff_degreeOf_ne_zero.mpr
    (ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv))
      (monomial_le_degreeOf v hm)))

private theorem aeval_congr_vars {σ : Type*} [DecidableEq σ] {A : Type*} [CommSemiring A]
    [Algebra K A] {f g : σ → A} (P : MvPolynomial σ K) (h : ∀ v ∈ P.vars, f v = g v) :
    aeval f P = aeval g P := by
  rw [P.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [aeval_monomial, aeval_monomial]
  congr 1
  refine Finsupp.prod_congr fun v hv ↦ ?_
  rw [h v (mem_vars_of_mem_support hm hv)]

private theorem rename_congr_vars {σ τ : Type*} [DecidableEq σ] {f g : σ → τ}
    (P : MvPolynomial σ K) (h : ∀ v ∈ P.vars, f v = g v) :
    rename f P = rename g P := by
  rw [rename_eq_aeval, rename_eq_aeval]
  exact aeval_congr_vars P fun v hv ↦ congrArg X (h v hv)

private theorem eval_congr_vars' {σ : Type*} [DecidableEq σ] {f g : σ → K}
    (P : MvPolynomial σ K) (h : ∀ v ∈ P.vars, f v = g v) :
    eval f P = eval g P := by
  rw [P.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [eval_monomial, eval_monomial]
  congr 1
  refine Finsupp.prod_congr fun v hv ↦ ?_
  rw [h v (mem_vars_of_mem_support hm hv)]

private theorem notMem_vars_mul {σ : Type*} [DecidableEq σ] {v : σ} {p q : MvPolynomial σ K}
    (hp : v ∉ p.vars) (hq : v ∉ q.vars) : v ∉ (p * q).vars := by
  rw [mem_vars_iff_degreeOf_ne_zero, not_not]
  have hle := degreeOf_mul_le v p q
  rw [degreeOf_eq_zero_of_notMem hp, degreeOf_eq_zero_of_notMem hq, add_zero] at hle
  exact Nat.eq_zero_of_le_zero hle

private theorem notMem_vars_sub {σ : Type*} [DecidableEq σ] {v : σ} {p q : MvPolynomial σ K}
    (hp : v ∉ p.vars) (hq : v ∉ q.vars) : v ∉ (p - q).vars := by
  rw [mem_vars_iff_degreeOf_ne_zero, not_not, sub_eq_add_neg]
  have hle := degreeOf_add_le v p (-q)
  rw [degreeOf_neg, degreeOf_eq_zero_of_notMem hp, degreeOf_eq_zero_of_notMem hq, max_self] at hle
  exact Nat.eq_zero_of_le_zero hle

private theorem notMem_vars_pderiv {σ : Type*} [DecidableEq σ] {v k : σ} {p : MvPolynomial σ K}
    (hp : v ∉ p.vars) : v ∉ (pderiv k p).vars := by
  rw [mem_vars_iff_degreeOf_ne_zero, not_not]
  have hle : (pderiv k p).degreeOf v ≤ p.degreeOf v := by
    rw [degreeOf_eq_sup, Finset.sup_le_iff]
    intro m hm
    have hmem : m + Finsupp.single k 1 ∈ p.support := by
      rw [mem_support_iff] at hm ⊢
      rw [coeff_pderiv] at hm
      intro h0; exact hm (by simp [h0])
    have hle' := monomial_le_degreeOf v hmem
    have : m v ≤ (m + Finsupp.single k 1 : σ →₀ ℕ) v := by simp
    exact this.trans hle'
  rw [degreeOf_eq_zero_of_notMem hp] at hle
  exact Nat.eq_zero_of_le_zero hle

theorem X_sub_X_ne_zero {σ : Type*} [DecidableEq σ] {i j : σ} (hij : i ≠ j) :
    (X i - X j : MvPolynomial σ K) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (Pi.single i (1 : K))) h
  simp [Pi.single_eq_same, Pi.single_eq_of_ne hij.symm] at this

theorem degreeOf_X_sub_X_left {σ : Type*} [DecidableEq σ] {i j : σ} (hij : i ≠ j) :
    (X i - X j : MvPolynomial σ K).degreeOf i = 1 := by
  have h1 : (X i : MvPolynomial σ K).degreeOf i = 1 := degreeOf_X_self i
  have h2 : (-X j : MvPolynomial σ K).degreeOf i = 0 := by
    rw [degreeOf_neg, degreeOf_X_of_ne hij]
  have hle : (X i - X j : MvPolynomial σ K).degreeOf i ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (degreeOf_add_le i _ _).trans (by rw [h1, h2]; exact max_le le_rfl (Nat.zero_le 1))
  have hpos : 0 < (X i - X j : MvPolynomial σ K).degreeOf i := by
    apply degreeOf_pos_of_mem_vars
    rw [mem_vars_iff_degreeOf_ne_zero]
    intro h0
    have hp0 : pderiv i (X i - X j : MvPolynomial σ K) = 0 :=
      pderiv_eq_zero_of_notMem_vars (by rwa [mem_vars_iff_degreeOf_ne_zero, not_not])
    simp [pderiv_X, hij.symm] at hp0
  omega

theorem degreeOf_X_sub_X_right {σ : Type*} [DecidableEq σ] {i j : σ} (hij : i ≠ j) :
    (X i - X j : MvPolynomial σ K).degreeOf j = 1 := by
  have h : (X i - X j : MvPolynomial σ K) = -(X j - X i) := by ring
  rw [h, degreeOf_neg]
  exact degreeOf_X_sub_X_left hij.symm

theorem not_isUnit_X_sub_X {σ : Type*} [DecidableEq σ] {i j : σ} (hij : i ≠ j) :
    ¬ IsUnit (X i - X j : MvPolynomial σ K) := by
  intro hu
  have h1 : (X i - X j : MvPolynomial σ K) ∣ 1 := hu.dvd
  have hd := degreeOf_le_of_dvd h1 one_ne_zero i
  rw [degreeOf_X_sub_X_left hij, degreeOf_one] at hd
  omega

theorem dvd_sub_rename_subEqMap {σ : Type*} [DecidableEq σ] (i j : σ) (f : MvPolynomial σ K) :
    (X i - X j) ∣ (f - rename (subEqMap i j) f) := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    simp only [rename_C, sub_self, dvd_zero]
  | add p q hp hq =>
    rw [map_add]
    have h : p + q - (rename (subEqMap i j) p + rename (subEqMap i j) q) =
        (p - rename (subEqMap i j) p) + (q - rename (subEqMap i j) q) := by ring
    rw [h]
    exact dvd_add hp hq
  | mul_X p k hp =>
    rw [map_mul, rename_X]
    have h : p * X k - rename (subEqMap i j) p * X (subEqMap i j k) =
        (p - rename (subEqMap i j) p) * X k + rename (subEqMap i j) p * (X k - X (subEqMap i j k)) := by ring
    rw [h]
    refine dvd_add (dvd_mul_of_dvd_left hp (X k)) (dvd_mul_of_dvd_right ?_ _)
    by_cases hkj : k = j
    · subst hkj
      simp only [subEqMap, update_self]
      exact ⟨-1, by ring⟩
    · simp [subEqMap, update_of_ne hkj]

/-- `(X i - X j) ∣ f` iff substituting `j ↦ i` kills `f`. -/
theorem rename_subEqMap_eq_zero_iff_dvd {σ : Type*} [DecidableEq σ] (i j : σ)
    (f : MvPolynomial σ K) : rename (subEqMap i j) f = 0 ↔ (X i - X j) ∣ f := by
  constructor
  · intro h
    have hd := dvd_sub_rename_subEqMap i j f
    rwa [h, sub_zero] at hd
  · rintro ⟨q, rfl⟩
    rw [map_mul, map_sub, rename_X, rename_X]
    by_cases hij : i = j
    · subst hij; simp [subEqMap]
    · simp [subEqMap, update_of_ne hij]

theorem rename_subEqMap_of_notMem_vars {σ : Type*} [DecidableEq σ] {i j : σ}
    {f : MvPolynomial σ K} (hj : j ∉ f.vars) : rename (subEqMap i j) f = f := by
  conv_rhs => rw [← rename_id_apply f]
  refine rename_congr_vars f fun k hk ↦ ?_
  have hkj : k ≠ j := fun h ↦ hj (h ▸ hk)
  simp [subEqMap, update_of_ne hkj]

theorem notMem_vars_rename_subEqMap_self {σ : Type*} [DecidableEq σ] {i j : σ} (hij : i ≠ j)
    (f : MvPolynomial σ K) : j ∉ (rename (subEqMap i j) f).vars := by
  intro hj
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (vars_rename _ f hj)
  by_cases hkj : k = j
  · subst hkj; simp [subEqMap] at hk; exact hij hk
  · simp [subEqMap, update_of_ne hkj] at hk; exact hkj hk

theorem notMem_vars_rename_subEqMap_of_ne {σ : Type*} [DecidableEq σ] {i j v : σ}
    (hvi : v ≠ i) {f : MvPolynomial σ K} (hv : v ∉ f.vars) :
    v ∉ (rename (subEqMap i j) f).vars := by
  intro h
  obtain ⟨k, hk, hvk⟩ := Finset.mem_image.mp (vars_rename _ f h)
  by_cases hkj : k = j
  · subst hkj; simp [subEqMap] at hvk; exact hvi hvk.symm
  · simp [subEqMap, update_of_ne hkj] at hvk; exact hv (hvk ▸ hk)

theorem degreeOf_rename_subEqMap_le_one {σ : Type*} [DecidableEq σ] {i j v : σ}
    (hvi : v ≠ i) (hvj : v ≠ j) {f : MvPolynomial σ K} (hf : f.degreeOf v ≤ 1) :
    (rename (subEqMap i j) f).degreeOf v ≤ 1 := by
  obtain ⟨a, b, ha, hb, rfl⟩ := aff_of_degreeOf_le hf
  have hXv : rename (subEqMap i j) (X v : MvPolynomial σ K) = X v := by
    rw [rename_X, subEqMap, update_of_ne hvj, id_eq]
  rw [map_add, map_mul, hXv]
  have ha' : v ∉ (rename (subEqMap i j) a).vars := notMem_vars_rename_subEqMap_of_ne hvi ha
  have hb' : v ∉ (rename (subEqMap i j) b).vars := notMem_vars_rename_subEqMap_of_ne hvi hb
  exact (degreeOf_add_le v _ _).trans (max_le
    ((degreeOf_mul_le v _ _).trans (by
      rw [degreeOf_X_self, degreeOf_eq_zero_of_notMem ha']))
    (by rw [degreeOf_eq_zero_of_notMem hb']; exact Nat.zero_le 1))

theorem rename_subEqMap_comm {σ : Type*} [DecidableEq σ] {i j s t : σ}
    (_his : i ≠ s) (hit : i ≠ t) (hjs : j ≠ s) (hjt : j ≠ t) (f : MvPolynomial σ K) :
    rename (subEqMap s t) (rename (subEqMap i j) f) =
      rename (subEqMap i j) (rename (subEqMap s t) f) := by
  rw [rename_rename, rename_rename]
  refine congrFun (congrArg DFunLike.coe (congrArg (rename (R := K)) (funext fun k ↦ ?_))) f
  by_cases hkj : k = j
  · subst hkj
    simp [Function.comp, subEqMap, update_self, update_of_ne hit, update_of_ne hjt]
  · by_cases hkt : k = t
    · subst hkt
      simp [Function.comp, subEqMap, update_self, update_of_ne hkj, update_of_ne hjs.symm]
    · simp [Function.comp, subEqMap, update_of_ne hkj, update_of_ne hkt]

/-- If `f` has degree `≤ 1` in `X a` and `X b` and `f = (X a - X b) * q` with `q ≠ 0`, then
`a, b ∉ q.vars` and `q.degreeOf v ≤ f.degreeOf v` for all `v`. -/
theorem quot_props_of_mul_X_sub_X {σ : Type*} [DecidableEq σ] {a b : σ} (hab : a ≠ b)
    {f q : MvPolynomial σ K} (ha : f.degreeOf a ≤ 1) (hb : f.degreeOf b ≤ 1)
    (hf : f = (X a - X b) * q) (hq : q ≠ 0) :
    a ∉ q.vars ∧ b ∉ q.vars ∧ ∀ v, q.degreeOf v ≤ f.degreeOf v := by
  have hne : (X a - X b : MvPolynomial σ K) ≠ 0 := X_sub_X_ne_zero hab
  have hda : q.degreeOf a = 0 := by
    have := degreeOf_mul_eq (n := a) hne hq
    rw [← hf, degreeOf_X_sub_X_left hab] at this
    omega
  have hdb : q.degreeOf b = 0 := by
    have := degreeOf_mul_eq (n := b) hne hq
    rw [← hf, degreeOf_X_sub_X_right hab] at this
    omega
  refine ⟨?_, ?_, fun v ↦ ?_⟩
  · rw [mem_vars_iff_degreeOf_ne_zero, not_not]; exact hda
  · rw [mem_vars_iff_degreeOf_ne_zero, not_not]; exact hdb
  · have := degreeOf_mul_eq (n := v) hne hq
    rw [← hf] at this
    omega

/-- A polynomial of degree `≤ 1` in `X a` and `X b` divisible by both `X a - X b` and `X a - X c`
(`a, b, c` pairwise distinct) must be zero. -/
theorem eq_zero_of_dvd_two_diffs {σ : Type*} [DecidableEq σ] {a b c : σ}
    (hab : a ≠ b) (_hac : a ≠ c) (hbc : b ≠ c) {f : MvPolynomial σ K}
    (ha : f.degreeOf a ≤ 1) (hb : f.degreeOf b ≤ 1)
    (h1 : (X a - X b) ∣ f) (h2 : (X a - X c) ∣ f) : f = 0 := by
  obtain ⟨q, rfl⟩ := h1
  by_cases hq : q = 0
  · simp [hq]
  · obtain ⟨haq, _, _⟩ := quot_props_of_mul_X_sub_X hab ha hb rfl hq
    have h2' : (X c - X a) ∣ ((X a - X b) * q) := by
      obtain ⟨r, hr⟩ := h2
      exact ⟨-r, by linear_combination hr⟩
    have hz : rename (subEqMap c a) ((X a - X b) * q) = 0 :=
      (rename_subEqMap_eq_zero_iff_dvd c a _).mpr h2'
    rw [map_mul, map_sub, rename_X, rename_X, rename_subEqMap_of_notMem_vars haq] at hz
    have hXa : subEqMap c a a = c := by simp [subEqMap]
    have hXb : subEqMap c a b = b := by simp [subEqMap, update_of_ne hab.symm]
    rw [hXa, hXb] at hz
    exact absurd ((mul_eq_zero.mp hz).resolve_left (X_sub_X_ne_zero hbc.symm)) hq

/-- A polynomial of degree `≤ 1` in `X 4, X 5, X 6` cannot be nonzero and divisible by two of
`X 4 - X 5`, `X 4 - X 6`, `X 5 - X 6`. -/
theorem eq_zero_of_dvd_two_pair_diffs {f : MvPolynomial (Fin 8) K}
    (h4 : f.degreeOf 4 ≤ 1) (h5 : f.degreeOf 5 ≤ 1) (h6 : f.degreeOf 6 ≤ 1)
    (h : ((X 4 - X 5) ∣ f ∧ (X 4 - X 6) ∣ f) ∨
         ((X 4 - X 5) ∣ f ∧ (X 5 - X 6) ∣ f) ∨
         ((X 4 - X 6) ∣ f ∧ (X 5 - X 6) ∣ f)) : f = 0 := by
  rcases h with ⟨h45, h46⟩ | ⟨h45, h56⟩ | ⟨h46, h56⟩
  · exact eq_zero_of_dvd_two_diffs (by decide) (by decide) (by decide) h4 h5 h45 h46
  · have h54 : (X 5 - X 4) ∣ f := by obtain ⟨r, hr⟩ := h45; exact ⟨-r, by linear_combination hr⟩
    exact eq_zero_of_dvd_two_diffs (by decide) (by decide) (by decide) h5 h4 h54 h56
  · have h64 : (X 6 - X 4) ∣ f := by obtain ⟨r, hr⟩ := h46; exact ⟨-r, by linear_combination hr⟩
    have h65 : (X 6 - X 5) ∣ f := by obtain ⟨r, hr⟩ := h56; exact ⟨-r, by linear_combination hr⟩
    exact eq_zero_of_dvd_two_diffs (by decide) (by decide) (by decide) h6 h4 h64 h65

/-- For a `GoodRule R`, `zs 7 R ≠ 0` (otherwise `X 7 ∣ R`, contradicting irreducibility + full
support). -/
theorem zs_seven_ne_zero_of_goodRule {R : MvPolynomial (Fin 8) K} (hR : GoodRule R) :
    zs 7 R ≠ 0 := by
  obtain ⟨hPM, hIrr, hv, _⟩ := hR
  intro hz
  have hR' : R = X 7 * pderiv 7 R := by
    have := (aff_of_degreeOf_le (hPM 7)).eq.1
    rwa [hz, add_zero] at this
  rcases hIrr.isUnit_or_isUnit hR' with hu7 | huA
  · have hd := degreeOf_le_of_dvd hu7.dvd one_ne_zero (7 : Fin 8)
    rw [degreeOf_X_self, degreeOf_one] at hd; omega
  · have h0 : (0 : Fin 8) ∈ R.vars := by rw [hv]; exact Finset.mem_univ 0
    have hA0 : (pderiv 7 R).degreeOf 0 = 0 := by
      have hd := degreeOf_le_of_dvd huA.dvd one_ne_zero (0 : Fin 8)
      rw [degreeOf_one] at hd; omega
    have hR0 : R.degreeOf 0 = 0 := by
      rw [hR']
      have := degreeOf_mul_le (0 : Fin 8) (X 7) (pderiv 7 R)
      rw [degreeOf_X_of_ne (by decide), hA0, add_zero] at this
      omega
    exact absurd hR0 (mem_vars_iff_degreeOf_ne_zero.mp h0)

/-- From `Irreducible R`, if `(X p - X q) ∣ zs 7 R` then `¬ ((X p - X q) ∣ pderiv 7 R)`. -/
theorem not_dvd_pderiv_seven_of_dvd_zs_seven {p q : Fin 8} (hpq : p ≠ q)
    {R : MvPolynomial (Fin 8) K} (hR : GoodRule R) (hB : (X p - X q) ∣ zs 7 R) :
    ¬ ((X p - X q) ∣ pderiv 7 R) := by
  intro hA
  have hrp := isRelPrime_pivot7_const7_of_vars hR.1 hR.2.1 hR.2.2.1
  exact not_isUnit_X_sub_X hpq (hrp hA hB)

/-! ## 2. All four lower faces and upper raw coordinates on `Fin 11` -/

/-- Slot maps for all four lower faces `0, 1, 2, 3` (`123, 124, 134, 234`); slot `7` is unused. -/
def fL4 : Fin 4 → Fin 8 → Fin 11 :=
  ![![0, 1, 2, 3, 5, 6, 8, 4],
    ![0, 1, 2, 4, 5, 7, 9, 3],
    ![0, 1, 3, 4, 6, 7, 10, 2],
    ![0, 2, 3, 4, 8, 9, 10, 1]]

/-- Raw initial coordinate slots `0..3` of each upper face `m : Fin 4`. -/
def uRaw : Fin 4 → Fin 4 → Fin 11 :=
  ![![1, 5, 6, 7],
    ![2, 5, 8, 9],
    ![3, 6, 8, 10],
    ![4, 7, 9, 10]]

theorem lowerFace_update_fL4 (z : Fin 11 → K) (ℓ : Fin 4) (t : K) :
    update ((initialOfCoords z).lowerFace ℓ) 7 t = update (z ∘ fL4 ℓ) 7 t := by
  fin_cases ℓ <;> ext j <;> fin_cases j <;>
    simp [Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, face, initialOfCoords, fL4]

theorem eval_rename_fL4_slope {R : MvPolynomial (Fin 8) K} (hP : PolyMA R) (z : Fin 11 → K)
    (ℓ : Fin 4) : eval z (rename (fL4 ℓ) (pderiv 7 R)) =
      slope (evalP R) ((initialOfCoords z).lowerFace ℓ) := by
  rw [eval_rename, slope, evalP, evalP, lowerFace_update_fL4, lowerFace_update_fL4,
    eval_update_seven hP, eval_update_seven hP]
  ring

theorem eval_rename_fL4_const {R : MvPolynomial (Fin 8) K} (hP : PolyMA R) (z : Fin 11 → K)
    (ℓ : Fin 4) : eval z (rename (fL4 ℓ) (zs 7 R)) =
      evalP R (update ((initialOfCoords z).lowerFace ℓ) 7 0) := by
  rw [eval_rename, evalP, lowerFace_update_fL4, eval_update_seven hP]
  ring

theorem eval_upperFace_raw (R : MvPolynomial (Fin 8) K) (z : Fin 11 → K) (m : Fin 4) (k : Fin 4) :
    (initialOfCoords z).upperFace (evalP R) m (Fin.castLE (by decide) k) = z (uRaw m k) := by
  fin_cases m <;> fin_cases k <;>
    simp [Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
      Initial.faceUpper₄, face, initialOfCoords, uRaw]

theorem eval_upperFace_low (R : MvPolynomial (Fin 8) K) (z : Fin 11 → K) (m : Fin 4) (k : Fin 3) :
    (initialOfCoords z).upperFace (evalP R) m ⟨k.val + 4, by omega⟩ =
      solve (evalP R) ((initialOfCoords z).lowerFace (upperLow m k)) := by
  fin_cases m <;> fin_cases k <;>
    simp [Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
      Initial.faceUpper₄, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄,
      Initial.lowerFace, face, upperLow]

theorem eval_upperFace_seven (R : MvPolynomial (Fin 8) K) (z : Fin 11 → K) (m : Fin 4) :
    (initialOfCoords z).upperFace (evalP R) m 7 = 0 := by
  fin_cases m <;>
    simp [Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
      Initial.faceUpper₄, face]

/-! ## 3. Renaming and differentiation on restricted variables -/

/-- If `f` is injective on `S` and `P.vars ⊆ S`, then `rename f P = 0 → P = 0`. -/
theorem eq_zero_of_rename_eq_zero_on {σ τ : Type*} [DecidableEq σ] [DecidableEq τ] [Nonempty σ]
    {f : σ → τ} {S : Finset σ} (hinj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b)
    {P : MvPolynomial σ K} (hP : P.vars ⊆ S) (h0 : rename f P = 0) : P = 0 := by
  classical
  let g : τ → σ := fun y ↦ if h : ∃ a ∈ S, f a = y then h.choose else Classical.arbitrary σ
  have hgf : ∀ a ∈ S, g (f a) = a := fun a ha ↦ by
    have hex : ∃ x ∈ S, f x = f a := ⟨a, ha, rfl⟩
    have hc := hex.choose_spec
    have : g (f a) = hex.choose := by simp only [g, hex, ↓reduceDIte]
    rw [this]
    exact hinj _ hc.1 a ha hc.2
  have hcomp : rename g (rename f P) = P := by
    rw [rename_rename]
    conv_rhs => rw [← rename_id_apply P]
    exact rename_congr_vars P fun a ha ↦ hgf a (hP ha)
  rw [← hcomp, h0, map_zero]

/-- Helper for `pderiv_rename_on`: monomial case by `Finsupp.induction`. -/
private theorem pderiv_rename_monomial_on {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    {f : σ → τ} {S : Finset σ} {a : σ}
    (huniq : ∀ b ∈ S, f b = f a → b = a)
    (m : σ →₀ ℕ) (c : K) (hm : ∀ b ∈ m.support, b ∈ S) :
    pderiv (f a) (rename f (monomial m c)) = rename f (pderiv a (monomial m c)) := by
  induction m using Finsupp.induction with
  | zero =>
    simp [monomial_zero']
  | single_add b n m' hbm hn ih =>
    have hbS : b ∈ S := hm b (by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.notMem_support_iff.mp hbm, add_zero]
      exact hn)
    have hm'S : ∀ x ∈ m'.support, x ∈ S := fun x hx ↦ hm x (by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply]
      have hx0 : m' x ≠ 0 := Finsupp.mem_support_iff.mp hx
      omega)
    have hsplit : monomial (Finsupp.single b n + m') c =
        (X b : MvPolynomial σ K) ^ n * monomial m' c := by
      rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    rw [hsplit, map_mul, map_pow, rename_X, Derivation.leibniz, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      map_add, map_mul, map_mul, map_pow (rename f), rename_X, ih hm'S]
    congr 1
    rw [Derivation.leibniz_pow, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul,
      map_nsmul, map_mul, map_pow (rename f), rename_X]
    by_cases hba : b = a
    · subst hba; simp
    · have hfba : f b ≠ f a := fun h ↦ hba (huniq b hbS h)
      simp [pderiv_X_of_ne hba, pderiv_X_of_ne hfba]

/-- If `f` maps `a ∈ S` uniquely to `f a` among elements of `S`, and `P.vars ⊆ S`, then
`pderiv (f a) (rename f P) = rename f (pderiv a P)`. -/
theorem pderiv_rename_on {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    {f : σ → τ} {S : Finset σ} {a : σ}
    (huniq : ∀ b ∈ S, f b = f a → b = a)
    {P : MvPolynomial σ K} (hP : P.vars ⊆ S) :
    pderiv (f a) (rename f P) = rename f (pderiv a P) := by
  rw [P.as_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦
    pderiv_rename_monomial_on huniq m (P.coeff m) fun b hb ↦ hP (mem_vars_of_mem_support hm hb)

/-- If `f` never hits `v` on `S`, and `P.vars ⊆ S`, then `pderiv v (rename f P) = 0`. -/
theorem pderiv_rename_eq_zero_on {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    {f : σ → τ} {S : Finset σ} {v : τ} (hv : ∀ a ∈ S, f a ≠ v)
    {P : MvPolynomial σ K} (hP : P.vars ⊆ S) : pderiv v (rename f P) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun h ↦ ?_
  obtain ⟨a, ha, hfa⟩ := Finset.mem_image.mp (vars_rename f P h)
  exact hv a (hP ha) hfa

/-! ## 4. Hyperplane dominance and special-cube dichotomy -/

/-- Helper: `vars ⊆ {0..6}` for `pderiv 7 R` and `zs 7 R` when `PolyMA R`. -/
private def fin7Set : Finset (Fin 8) := Finset.univ.erase 7

private theorem vars_pderiv_seven_subset {R : MvPolynomial (Fin 8) K} (hP : PolyMA R) :
    (pderiv 7 R).vars ⊆ fin7Set := fun v hv ↦ by
  rw [fin7Set, Finset.mem_erase]
  exact ⟨fun h ↦ (aff_of_degreeOf_le (hP 7)).eq.2 (h ▸ hv), Finset.mem_univ v⟩

private theorem vars_zs_seven_subset (R : MvPolynomial (Fin 8) K) :
    (zs 7 R).vars ⊆ fin7Set := fun v hv ↦ by
  rw [fin7Set, Finset.mem_erase]
  exact ⟨fun h ↦ notMem_vars_zs_self 7 R (h ▸ hv), Finset.mem_univ v⟩

private theorem fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

/-- **Step A (hyperplane dominance)**: if `upperFace m_dom` has a triangular ordering of its 3
lower faces and 4 raw variables on the hyperplane `e : Fin 11 → Fin 11`, then
`rename e (upperB (evalP R) m_dom) ≠ 0`. -/
private theorem rename_upperB_ne_zero_of_triangular [CharZero K]
    {R : MvPolynomial (Fin 8) K} (hR : GoodRule R) (e : Fin 11 → Fin 11) (m_dom : Fin 4)
    (π : Fin 3 → Fin 3) (hπ_inj : Injective π)
    (slot : Fin 3 → Fin 8)
    (hslot_ne7 : ∀ k, slot k ≠ 7)
    (hinj : ∀ k, ∀ a ∈ fin7Set, ∀ b ∈ fin7Set,
      e (fL4 (upperLow m_dom (π k)) a) = e (fL4 (upperLow m_dom (π k)) b) → a = b)
    (hlow_low : ∀ k i : Fin 3, k < i → ∀ a ∈ fin7Set,
      e (fL4 (upperLow m_dom (π i)) a) ≠ e (fL4 (upperLow m_dom (π k)) (slot k)))
    (hlow_raw : ∀ k : Fin 3, ∀ r : Fin 4,
      e (uRaw m_dom r) ≠ e (fL4 (upperLow m_dom (π k)) (slot k)))
    (hraw_inj : Injective fun r : Fin 4 ↦ e (uRaw m_dom r)) :
    rename e (upperB (evalP R) m_dom) ≠ 0 := by
  intro hB0
  have hB_ne : zs 7 R ≠ 0 := zs_seven_ne_zero_of_goodRule hR
  obtain ⟨hP, hIrr, hv, _⟩ := hR
  have hQ := multiAffine_evalP hP
  set A := pderiv 7 R with hAdef
  set B := zs 7 R with hBdef
  have hA0 : A ≠ 0 := pivot7_ne_zero_of_vars hP hv
  have hA_sub : A.vars ⊆ fin7Set := vars_pderiv_seven_subset hP
  have hB_sub : B.vars ⊆ fin7Set := vars_zs_seven_subset R
  have hA7 : (7 : Fin 8) ∉ A.vars := (aff_of_degreeOf_le (hP 7)).eq.2
  have hB7 : (7 : Fin 8) ∉ B.vars := notMem_vars_zs_self 7 R
  have hsd : ∀ s : Fin 8, s ≠ 7 → pderiv s A * B ≠ A * pderiv s B := fun s hs ↦ by
    have := solvedDep_of_irreducible hP hIrr hv hs
    have hBeq : R - X 7 * A = B := by linear_combination (aff_of_degreeOf_le (hP 7)).eq.1
    rwa [SolvedDep, ← hAdef, hBeq] at this
  let ℓ : Fin 3 → Fin 4 := fun k ↦ upperLow m_dom (π k)
  let N : Fin 7 → MvPolynomial (Fin 11) K := fun idx ↦
    if h : idx.val < 3 then -rename (e ∘ fL4 (ℓ ⟨idx.val, h⟩)) B
    else X (e (uRaw m_dom ⟨idx.val - 3, by omega⟩))
  let D : Fin 7 → MvPolynomial (Fin 11) K := fun idx ↦
    if h : idx.val < 3 then rename (e ∘ fL4 (ℓ ⟨idx.val, h⟩)) A else 1
  let j : Fin 7 → Fin 11 := fun idx ↦
    if h : idx.val < 3 then e (fL4 (ℓ ⟨idx.val, h⟩) (slot ⟨idx.val, h⟩))
    else e (uRaw m_dom ⟨idx.val - 3, by omega⟩)
  have hD : ∀ idx, D idx ≠ 0 := by
    intro idx
    by_cases h : idx.val < 3
    · simp only [D, h, ↓reduceDIte]
      intro h0
      exact hA0 (eq_zero_of_rename_eq_zero_on (hinj ⟨idx.val, h⟩) hA_sub h0)
    · simp only [D, h, ↓reduceDIte]
      exact one_ne_zero
  have hself : ∀ idx, D idx * pderiv (j idx) (N idx) ≠ N idx * pderiv (j idx) (D idx) := by
    intro idx
    by_cases h : idx.val < 3
    · simp only [D, N, j, h, ↓reduceDIte]
      set k : Fin 3 := ⟨idx.val, h⟩
      have hsl : slot k ∈ fin7Set := by
        rw [fin7Set, Finset.mem_erase]; exact ⟨hslot_ne7 k, Finset.mem_univ _⟩
      have huniq : ∀ b ∈ fin7Set, (e ∘ fL4 (ℓ k)) b = (e ∘ fL4 (ℓ k)) (slot k) → b = slot k :=
        fun b hb heq ↦ hinj k b hb (slot k) hsl heq
      have hpdB : pderiv (e (fL4 (ℓ k) (slot k))) (rename (e ∘ fL4 (ℓ k)) B) =
          rename (e ∘ fL4 (ℓ k)) (pderiv (slot k) B) :=
        pderiv_rename_on (f := e ∘ fL4 (ℓ k)) huniq hB_sub
      have hpdA : pderiv (e (fL4 (ℓ k) (slot k))) (rename (e ∘ fL4 (ℓ k)) A) =
          rename (e ∘ fL4 (ℓ k)) (pderiv (slot k) A) :=
        pderiv_rename_on (f := e ∘ fL4 (ℓ k)) huniq hA_sub
      rw [map_neg, hpdB, hpdA]
      intro heq
      apply hsd (slot k) (hslot_ne7 k)
      have hvars : (pderiv (slot k) A * B - A * pderiv (slot k) B).vars ⊆ fin7Set := fun v hv' ↦ by
        rw [fin7Set, Finset.mem_erase]
        refine ⟨fun h7 ↦ ?_, Finset.mem_univ v⟩
        subst h7
        exact notMem_vars_sub (notMem_vars_mul (notMem_vars_pderiv hA7) hB7)
          (notMem_vars_mul hA7 (notMem_vars_pderiv hB7)) hv'
      have hren0 : rename (e ∘ fL4 (ℓ k)) (pderiv (slot k) A * B - A * pderiv (slot k) B) = 0 := by
        rw [map_sub, map_mul, map_mul]
        linear_combination heq
      exact sub_eq_zero.mp (eq_zero_of_rename_eq_zero_on (hinj k) hvars hren0)
    · simp only [D, N, j, h, ↓reduceDIte, pderiv_X_self, pderiv_one, mul_one, mul_zero]
      exact one_ne_zero
  have hlow : ∀ k i : Fin 7, k < i → D i * pderiv (j k) (N i) = N i * pderiv (j k) (D i) := by
    intro k i hki
    by_cases hk : k.val < 3
    · by_cases hi : i.val < 3
      · simp only [D, N, j, hk, hi, ↓reduceDIte, map_neg]
        have hlt : (⟨k.val, hk⟩ : Fin 3) < ⟨i.val, hi⟩ := hki
        have hpdB : pderiv (e (fL4 (ℓ ⟨k.val, hk⟩) (slot ⟨k.val, hk⟩)))
            (rename (e ∘ fL4 (ℓ ⟨i.val, hi⟩)) B) = 0 :=
          pderiv_rename_eq_zero_on (f := e ∘ fL4 (ℓ ⟨i.val, hi⟩))
            (hlow_low ⟨k.val, hk⟩ ⟨i.val, hi⟩ hlt) hB_sub
        have hpdA : pderiv (e (fL4 (ℓ ⟨k.val, hk⟩) (slot ⟨k.val, hk⟩)))
            (rename (e ∘ fL4 (ℓ ⟨i.val, hi⟩)) A) = 0 :=
          pderiv_rename_eq_zero_on (f := e ∘ fL4 (ℓ ⟨i.val, hi⟩))
            (hlow_low ⟨k.val, hk⟩ ⟨i.val, hi⟩ hlt) hA_sub
        rw [hpdB, hpdA, neg_zero, mul_zero, mul_zero]
      · simp only [D, N, j, hk, hi, ↓reduceDIte, pderiv_one, mul_zero, one_mul]
        exact pderiv_X_of_ne (hlow_raw ⟨k.val, hk⟩ ⟨i.val - 3, by omega⟩)
    · have hi : ¬ i.val < 3 := by omega
      simp only [D, N, j, hk, hi, ↓reduceDIte, pderiv_one, mul_zero, one_mul]
      have hne : e (uRaw m_dom ⟨i.val - 3, by omega⟩) ≠ e (uRaw m_dom ⟨k.val - 3, by omega⟩) :=
        fun heq ↦ by
          have := hraw_inj heq
          have : i.val - 3 = k.val - 3 := congrArg Fin.val this
          omega
      exact pderiv_X_of_ne hne
  have hπ_bij : Bijective π := Finite.injective_iff_bijective.mp hπ_inj
  let πInv : Fin 3 → Fin 3 := (Equiv.ofBijective π hπ_bij).symm
  have hπ_inv : ∀ k : Fin 3, π (πInv k) = k := (Equiv.ofBijective π hπ_bij).apply_symm_apply
  let ρ : Fin 8 → Fin 7 :=
    ![3, 4, 5, 6, ⟨(πInv 0).val, by omega⟩, ⟨(πInv 1).val, by omega⟩, ⟨(πInv 2).val, by omega⟩, 0]
  have hGz : rename ρ B = 0 := by
    refine eq_zero_of_eval_triangular N D j hD hself hlow one_ne_zero fun t _ hDt ↦ ?_
    have hreg : ∀ s : Fin 3,
        slope (evalP R) ((initialOfCoords (t ∘ e)).lowerFace (upperLow m_dom s)) ≠ 0 := fun s ↦ by
      have hs := hDt ⟨(πInv s).val, by omega⟩
      simp only [D, show (πInv s).val < 3 by omega, ↓reduceDIte] at hs
      rw [← eval_rename_fL4_slope hP (t ∘ e), eval_rename]
      rw [eval_rename] at hs
      simpa only [ℓ, hπ_inv, Function.comp_assoc] using hs
    have h0 : eval (t ∘ e) (upperB (evalP R) m_dom) = 0 := by
      have := congrArg (MvPolynomial.eval t) hB0
      rwa [eval_rename, map_zero] at this
    rw [eval_upperB hQ (t ∘ e) m_dom hreg, mul_eq_zero] at h0
    have hU := h0.resolve_left (Finset.prod_ne_zero_iff.mpr fun s _ ↦ hreg s)
    rw [evalP, eval_update_seven hP, zero_mul, zero_add] at hU
    rw [eval_rename, ← hU]
    refine eval_congr_vars' B fun s hs ↦ ?_
    have hs7 : s ≠ 7 := (Finset.mem_erase.mp (hB_sub hs)).1
    fin_cases s
    · simpa [ρ, N, D] using (eval_upperFace_raw R (t ∘ e) m_dom 0).symm
    · simpa [ρ, N, D] using (eval_upperFace_raw R (t ∘ e) m_dom 1).symm
    · simpa [ρ, N, D] using (eval_upperFace_raw R (t ∘ e) m_dom 2).symm
    · simpa [ρ, N, D] using (eval_upperFace_raw R (t ∘ e) m_dom 3).symm
    · have hρ4 : ρ 4 = ⟨(πInv 0).val, by omega⟩ := rfl
      have h1 := eval_upperFace_low R (t ∘ e) m_dom 0
      change eval t (N (ρ 4)) / eval t (D (ρ 4)) =
        (initialOfCoords (t ∘ e)).upperFace (evalP R) m_dom ⟨(0 : Fin 3).val + 4, by omega⟩
      rw [hρ4, h1, solve]
      simp only [N, D, show (πInv 0).val < 3 by omega, ↓reduceDIte, map_neg, eval_rename, ℓ, hπ_inv]
      rw [← Function.comp_assoc t e, ← eval_rename (fL4 _), ← eval_rename (fL4 _),
        eval_rename_fL4_const hP, eval_rename_fL4_slope hP]
    · have hρ5 : ρ 5 = ⟨(πInv 1).val, by omega⟩ := rfl
      have h1 := eval_upperFace_low R (t ∘ e) m_dom 1
      change eval t (N (ρ 5)) / eval t (D (ρ 5)) =
        (initialOfCoords (t ∘ e)).upperFace (evalP R) m_dom ⟨(1 : Fin 3).val + 4, by omega⟩
      rw [hρ5, h1, solve]
      simp only [N, D, show (πInv 1).val < 3 by omega, ↓reduceDIte, map_neg, eval_rename, ℓ, hπ_inv]
      rw [← Function.comp_assoc t e, ← eval_rename (fL4 _), ← eval_rename (fL4 _),
        eval_rename_fL4_const hP, eval_rename_fL4_slope hP]
    · have hρ6 : ρ 6 = ⟨(πInv 2).val, by omega⟩ := rfl
      have h1 := eval_upperFace_low R (t ∘ e) m_dom 2
      change eval t (N (ρ 6)) / eval t (D (ρ 6)) =
        (initialOfCoords (t ∘ e)).upperFace (evalP R) m_dom ⟨(2 : Fin 3).val + 4, by omega⟩
      rw [hρ6, h1, solve]
      simp only [N, D, show (πInv 2).val < 3 by omega, ↓reduceDIte, map_neg, eval_rename, ℓ, hπ_inv]
      rw [← Function.comp_assoc t e, ← eval_rename (fL4 _), ← eval_rename (fL4 _),
        eval_rename_fL4_const hP, eval_rename_fL4_slope hP]
    · exact absurd rfl hs7
  apply hB_ne
  refine eq_zero_of_rename_eq_zero_on (S := fin7Set) (fun a ha b hb hab ↦ ?_) hB_sub hGz
  have ha7 : a ≠ 7 := (Finset.mem_erase.mp ha).1
  have hb7 : b ≠ 7 := (Finset.mem_erase.mp hb).1
  have hπInv_inj : Injective πInv := (Equiv.ofBijective π hπ_bij).symm.injective
  have hval := congrArg Fin.val hab
  have hlt0 : (πInv 0).val < 3 := (πInv 0).isLt
  have hlt1 : (πInv 1).val < 3 := (πInv 1).isLt
  have hlt2 : (πInv 2).val < 3 := (πInv 2).isLt
  fin_cases a <;> fin_cases b <;> dsimp [ρ] at hval
  all_goals first
    | rfl
    | omega
    | exact absurd rfl ha7
    | exact absurd rfl hb7
    | (have := hπInv_inj (Fin.ext hval); simp at this)

/-- **Step B (special-cube dichotomy)**: on the hyperplane `e`, if `B = (X p - X q) * Q`
(`p, q ∈ {1, 2, 3}`, `p ≠ q`), `rename e (upperB m_dom) ≠ 0`, `e (uRaw m p) = e (uRaw m q)`,
and `m` has two generic lower faces + one special lower face `ℓ_sp` where `e` identifies slots
`s` and `t` (`s, t ∈ {4, 5, 6}`, `s ≠ t`), then
`(X s - X t) ∣ Q ∨ (X s - X t) ∣ rename (subEqMap p q) A`. -/
private theorem dvd_Q_or_dvd_Aeq_on_hyperplane [CharZero K]
    {R : MvPolynomial (Fin 8) K} (hR : GoodRule R)
    {p q : Fin 4} (hpq : p ≠ q)
    {Q : MvPolynomial (Fin 8) K} (hBQ : zs 7 R = (X ⟨p.val, by omega⟩ - X ⟨q.val, by omega⟩) * Q)
    (hQ0 : Q ≠ 0)
    (e : Fin 11 → Fin 11) (m m_dom : Fin 4)
    (hdom : rename e (upperB (evalP R) m_dom) ≠ 0)
    (he_pq : e (uRaw m p) = e (uRaw m q))
    {s t : Fin 8} (hst : s ≠ t) (hs4 : 4 ≤ s.val ∧ s.val ≤ 6) (ht4 : 4 ≤ t.val ∧ t.val ≤ 6)
    (π : Fin 3 → Fin 3) (hπ_inj : Injective π)
    (slot0 slot1 r : Fin 8)
    (hslot0_ne7 : slot0 ≠ 7) (hslot1_ne7 : slot1 ≠ 7)
    (hr_pq : r = ⟨p.val, by omega⟩ ∨ r = ⟨q.val, by omega⟩)
    (hinj0 : ∀ a ∈ fin7Set, ∀ b ∈ fin7Set,
      e (fL4 (upperLow m (π 0)) a) = e (fL4 (upperLow m (π 0)) b) → a = b)
    (hinj1 : ∀ a ∈ fin7Set, ∀ b ∈ fin7Set,
      e (fL4 (upperLow m (π 1)) a) = e (fL4 (upperLow m (π 1)) b) → a = b)
    (hsp_st : e (fL4 (upperLow m (π 2)) t) = e (fL4 (upperLow m (π 2)) s))
    (hinj_sp : ∀ a ∈ fin7Set.erase t, ∀ b ∈ fin7Set.erase t,
      e (fL4 (upperLow m (π 2)) a) = e (fL4 (upperLow m (π 2)) b) → a = b)
    (h01 : ∀ a ∈ fin7Set,
      e (fL4 (upperLow m (π 1)) a) ≠ e (fL4 (upperLow m (π 0)) slot0))
    (h02 : ∀ a ∈ fin7Set,
      e (fL4 (upperLow m (π 2)) a) ≠ e (fL4 (upperLow m (π 0)) slot0))
    (h0r : ∀ k : Fin 4, e (uRaw m k) ≠ e (fL4 (upperLow m (π 0)) slot0))
    (h12 : ∀ a ∈ fin7Set,
      e (fL4 (upperLow m (π 2)) a) ≠ e (fL4 (upperLow m (π 1)) slot1))
    (h1r : ∀ k : Fin 4, e (uRaw m k) ≠ e (fL4 (upperLow m (π 1)) slot1))
    (h2r : ∀ k : Fin 4, e (uRaw m k) ≠ e (fL4 (upperLow m (π 2)) r))
    (raw3 : Fin 3 → Fin 4) (hraw3_ne : ∀ k, raw3 k ≠ q)
    (hraw3_inj : Injective fun k ↦ e (uRaw m (raw3 k))) :
    (X s - X t) ∣ Q ∨
      (X s - X t) ∣ rename (subEqMap ⟨p.val, by omega⟩ ⟨q.val, by omega⟩) (pderiv 7 R) := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hP : PolyMA R := hR.1
  have hIrr : Irreducible R := hR.2.1
  have hv : R.vars = Finset.univ := hR.2.2.1
  have hGA : GenericAgree (evalP R) := hR.2.2.2
  have hQ := multiAffine_evalP hP
  set p8 : Fin 8 := ⟨p.val, by omega⟩
  set q8 : Fin 8 := ⟨q.val, by omega⟩
  have hp8_lt : p8.val < 4 := p.isLt
  have hq8_lt : q8.val < 4 := q.isLt
  have hpq8 : p8 ≠ q8 := fun h ↦ hpq (Fin.ext (congrArg (Fin.val : Fin 8 → ℕ) h))
  set A := pderiv 7 R with hAdef
  set B := zs 7 R with hBdef
  have hA0 : A ≠ 0 := pivot7_ne_zero_of_vars hP hv
  have hA_sub : A.vars ⊆ fin7Set := vars_pderiv_seven_subset hP
  have hB_sub : B.vars ⊆ fin7Set := vars_zs_seven_subset R
  have hA7 : (7 : Fin 8) ∉ A.vars := (aff_of_degreeOf_le (hP 7)).eq.2
  have hB7 : (7 : Fin 8) ∉ B.vars := notMem_vars_zs_self 7 R
  have hB_MA : PolyMA B := fun v ↦ by
    by_cases hv7 : v = 7
    · subst hv7; rw [degreeOf_eq_zero_of_notMem hB7]; exact Nat.zero_le 1
    · exact (aff_zs (Ne.symm hv7) (aff_of_degreeOf_le (hP v))).degreeOf_le
  obtain ⟨hpQ, hqQ, hQ_deg⟩ := quot_props_of_mul_X_sub_X hpq8 (hB_MA p8) (hB_MA q8) hBQ hQ0
  have hQ7 : (7 : Fin 8) ∉ Q.vars := fun h7 ↦ by
    have := hQ_deg 7
    rw [degreeOf_eq_zero_of_notMem hB7] at this
    exact mem_vars_iff_degreeOf_ne_zero.mp h7 (Nat.eq_zero_of_le_zero this)
  have hA_MA : PolyMA A := fun v ↦ by
    by_cases hv7 : v = 7
    · subst hv7; rw [degreeOf_eq_zero_of_notMem hA7]; exact Nat.zero_le 1
    · exact (aff_pderiv 7 (aff_of_degreeOf_le (hP v))).degreeOf_le
  have hps : p8 ≠ s := fun h ↦ by have := congrArg (Fin.val : Fin 8 → ℕ) h; omega
  have hpt : p8 ≠ t := fun h ↦ by have := congrArg (Fin.val : Fin 8 → ℕ) h; omega
  have hqs : q8 ≠ s := fun h ↦ by have := congrArg (Fin.val : Fin 8 → ℕ) h; omega
  have hqt : q8 ≠ t := fun h ↦ by have := congrArg (Fin.val : Fin 8 → ℕ) h; omega
  set A' := rename (subEqMap s t) A with hA'def
  set Q' := rename (subEqMap s t) Q with hQ'def
  by_cases hA'0 : A' = 0
  · right
    rw [← rename_subEqMap_eq_zero_iff_dvd, rename_subEqMap_comm hps hpt hqs hqt, ← hA'def, hA'0,
      map_zero]
  let ℓ : Fin 3 → Fin 4 := fun k ↦ upperLow m (π k)
  have hsp_eq : ∀ P : MvPolynomial (Fin 8) K,
      rename (e ∘ fL4 (ℓ 2)) P = rename (e ∘ fL4 (ℓ 2)) (rename (subEqMap s t) P) := fun P ↦ by
    rw [rename_rename]
    refine congrFun (congrArg DFunLike.coe (congrArg (rename (R := K)) (funext fun k ↦ ?_))) P
    by_cases hkt : k = t
    · subst hkt; simp only [Function.comp_apply, subEqMap, update_self]; exact hsp_st
    · simp [Function.comp, subEqMap, update_of_ne hkt]
  have hA'_t : t ∉ A'.vars := notMem_vars_rename_subEqMap_self hst A
  have hA'_7 : (7 : Fin 8) ∉ A'.vars :=
    notMem_vars_rename_subEqMap_of_ne (by omega : (7 : Fin 8) ≠ s) hA7
  have hA'_sub : A'.vars ⊆ fin7Set.erase t := fun v hv' ↦ by
    rw [Finset.mem_erase]
    refine ⟨fun hvt ↦ hA'_t (hvt ▸ hv'), ?_⟩
    rw [fin7Set, Finset.mem_erase]
    exact ⟨fun hv7 ↦ hA'_7 (hv7 ▸ hv'), Finset.mem_univ v⟩
  have hD_sp_ne : rename (e ∘ fL4 (ℓ 2)) A ≠ 0 := by
    rw [hsp_eq A]
    intro h0
    exact hA'0 (eq_zero_of_rename_eq_zero_on hinj_sp hA'_sub h0)
  have hD0_ne : rename (e ∘ fL4 (ℓ 0)) A ≠ 0 := fun h0 ↦
    hA0 (eq_zero_of_rename_eq_zero_on hinj0 hA_sub h0)
  have hD1_ne : rename (e ∘ fL4 (ℓ 1)) A ≠ 0 := fun h0 ↦
    hA0 (eq_zero_of_rename_eq_zero_on hinj1 hA_sub h0)
  have hπ_bij : Bijective π := Finite.injective_iff_bijective.mp hπ_inj
  let πInv : Fin 3 → Fin 3 := (Equiv.ofBijective π hπ_bij).symm
  have hπ_inv : ∀ k : Fin 3, π (πInv k) = k := (Equiv.ofBijective π hπ_bij).apply_symm_apply
  have hD_all : ∀ k : Fin 3, rename (e ∘ fL4 (upperLow m k)) A ≠ 0 := fun k ↦ by
    have hk := hπ_inv k
    rcases fin3_cases (πInv k) with h0 | h1 | h2
    · rw [← hk, h0]; exact hD0_ne
    · rw [← hk, h1]; exact hD1_ne
    · rw [← hk, h2]; exact hD_sp_ne
  have hBm0 : rename e (upperB (evalP R) m) = 0 := by
    refine eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := ∏ k : Fin 3, rename (e ∘ fL4 (upperLow m k)) A)
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hD_all k) fun z hz ↦ ?_
    rw [map_prod] at hz
    have hreg : ∀ k : Fin 3,
        slope (evalP R) ((initialOfCoords (z ∘ e)).lowerFace (upperLow m k)) ≠ 0 := fun k ↦ by
      rw [← eval_rename_fL4_slope hP (z ∘ e), eval_rename]
      have hk := (Finset.prod_ne_zero_iff.mp hz) k (Finset.mem_univ k)
      rw [eval_rename] at hk
      simpa only [Function.comp_assoc] using hk
    rw [eval_rename, eval_upperB hQ (z ∘ e) m hreg]
    have hupB : evalP R (update ((initialOfCoords (z ∘ e)).upperFace (evalP R) m) 7 0) = 0 := by
      rw [evalP, eval_update_seven hP, zero_mul, zero_add]
      change eval ((initialOfCoords (z ∘ e)).upperFace (evalP R) m) B = 0
      rw [hBQ, map_mul, map_sub, eval_X, eval_X]
      have hp_ev := eval_upperFace_raw R (z ∘ e) m p
      have hq_ev := eval_upperFace_raw R (z ∘ e) m q
      change ((initialOfCoords (z ∘ e)).upperFace (evalP R) m (Fin.castLE (by decide) p) -
        (initialOfCoords (z ∘ e)).upperFace (evalP R) m (Fin.castLE (by decide) q)) * _ = 0
      rw [hp_ev, hq_ev, Function.comp_apply, Function.comp_apply, he_pq, sub_self, zero_mul]
    rw [hupB, mul_zero]
  have hAm0 : rename e (upperA (evalP R) m) = 0 := by
    have hcr := congrArg (rename e) (O2ConjSInfra.crossPoly_eq_zero_of_genericAgree hP hGA m_dom m)
    rw [crossPoly, map_sub, map_mul, map_mul, map_zero, hBm0, zero_mul, sub_zero] at hcr
    exact (mul_eq_zero.mp hcr).resolve_left hdom
  set N_sp := -rename (e ∘ fL4 (ℓ 2)) B
  set D_sp := rename (e ∘ fL4 (ℓ 2)) A
  set v_sp := e (fL4 (ℓ 2) r)
  by_cases hdep : D_sp * pderiv v_sp N_sp ≠ N_sp * pderiv v_sp D_sp
  · exfalso
    have hnotdvd := not_dvd_pderiv_seven_of_dvd_zs_seven hpq8 hR ⟨Q, hBQ⟩
    apply hnotdvd
    rw [← rename_subEqMap_eq_zero_iff_dvd]
    set Aeq := rename (subEqMap p8 q8) A with hAeq_def
    have hsd : ∀ k : Fin 8, k ≠ 7 → pderiv k A * B ≠ A * pderiv k B := fun k hk ↦ by
      have := solvedDep_of_irreducible hP hIrr hv hk
      have hBeq : R - X 7 * A = B := by linear_combination (aff_of_degreeOf_le (hP 7)).eq.1
      rwa [SolvedDep, ← hAdef, hBeq] at this
    let N : Fin 6 → MvPolynomial (Fin 11) K := fun idx ↦
      if h : idx.val < 3 then -rename (e ∘ fL4 (ℓ ⟨idx.val, h⟩)) B
      else X (e (uRaw m (raw3 ⟨idx.val - 3, by omega⟩)))
    let D : Fin 6 → MvPolynomial (Fin 11) K := fun idx ↦
      if h : idx.val < 3 then rename (e ∘ fL4 (ℓ ⟨idx.val, h⟩)) A else 1
    let j : Fin 6 → Fin 11 := fun idx ↦
      if idx.val = 0 then e (fL4 (ℓ 0) slot0)
      else if idx.val = 1 then e (fL4 (ℓ 1) slot1)
      else if idx.val = 2 then v_sp
      else e (uRaw m (raw3 ⟨idx.val - 3, by omega⟩))
    have hD6 : ∀ idx, D idx ≠ 0 := by
      intro idx
      by_cases h : idx.val < 3
      · simp only [D, h, ↓reduceDIte]
        rcases fin3_cases ⟨idx.val, h⟩ with h0 | h1 | h2
        · rw [h0]; exact hD0_ne
        · rw [h1]; exact hD1_ne
        · rw [h2]; exact hD_sp_ne
      · simp only [D, h, ↓reduceDIte]; exact one_ne_zero
    have hself01 : ∀ (idx : Fin 2) (sl : Fin 8) (hsl7 : sl ≠ 7)
        (hi : ∀ a ∈ fin7Set, ∀ b ∈ fin7Set,
          e (fL4 (ℓ idx.castSucc) a) = e (fL4 (ℓ idx.castSucc) b) → a = b),
        rename (e ∘ fL4 (ℓ idx.castSucc)) A *
          pderiv (e (fL4 (ℓ idx.castSucc) sl)) (-rename (e ∘ fL4 (ℓ idx.castSucc)) B) ≠
        -rename (e ∘ fL4 (ℓ idx.castSucc)) B *
          pderiv (e (fL4 (ℓ idx.castSucc) sl)) (rename (e ∘ fL4 (ℓ idx.castSucc)) A) := by
      intro idx sl hsl7 hi heq
      have hsl : sl ∈ fin7Set := by rw [fin7Set, Finset.mem_erase]; exact ⟨hsl7, Finset.mem_univ _⟩
      have hu : ∀ b ∈ fin7Set, (e ∘ fL4 (ℓ idx.castSucc)) b = (e ∘ fL4 (ℓ idx.castSucc)) sl → b = sl :=
        fun b hb h ↦ hi b hb sl hsl h
      have hpdB : pderiv (e (fL4 (ℓ idx.castSucc) sl)) (rename (e ∘ fL4 (ℓ idx.castSucc)) B) =
          rename (e ∘ fL4 (ℓ idx.castSucc)) (pderiv sl B) :=
        pderiv_rename_on (f := e ∘ fL4 (ℓ idx.castSucc)) hu hB_sub
      have hpdA : pderiv (e (fL4 (ℓ idx.castSucc) sl)) (rename (e ∘ fL4 (ℓ idx.castSucc)) A) =
          rename (e ∘ fL4 (ℓ idx.castSucc)) (pderiv sl A) :=
        pderiv_rename_on (f := e ∘ fL4 (ℓ idx.castSucc)) hu hA_sub
      rw [map_neg, hpdB, hpdA] at heq
      apply hsd sl hsl7
      have hvars : (pderiv sl A * B - A * pderiv sl B).vars ⊆ fin7Set := fun v hv' ↦ by
        rw [fin7Set, Finset.mem_erase]
        refine ⟨fun h7 ↦ ?_, Finset.mem_univ v⟩
        subst h7
        exact notMem_vars_sub (notMem_vars_mul (notMem_vars_pderiv hA7) hB7)
          (notMem_vars_mul hA7 (notMem_vars_pderiv hB7)) hv'
      have hren0 : rename (e ∘ fL4 (ℓ idx.castSucc)) (pderiv sl A * B - A * pderiv sl B) = 0 := by
        rw [map_sub, map_mul, map_mul]; linear_combination heq
      exact sub_eq_zero.mp (eq_zero_of_rename_eq_zero_on hi hvars hren0)
    have hself6 : ∀ idx, D idx * pderiv (j idx) (N idx) ≠ N idx * pderiv (j idx) (D idx) := by
      intro idx
      fin_cases idx
      · exact hself01 0 slot0 hslot0_ne7 hinj0
      · exact hself01 1 slot1 hslot1_ne7 hinj1
      · exact hdep
      all_goals
        simp [D, N, j]
    have hlow6 : ∀ k i : Fin 6, k < i → D i * pderiv (j k) (N i) = N i * pderiv (j k) (D i) := by
      intro k i hki
      by_cases hk : k.val < 3
      · by_cases hi : i.val < 3
        · simp only [D, N, hi, ↓reduceDIte, map_neg]
          rcases fin3_cases ⟨k.val, hk⟩ with hk0 | hk1 | hk2
          · have hk0' : k.val = 0 := congrArg Fin.val hk0
            have hi_ne : i.val = 1 ∨ i.val = 2 := by omega
            rcases hi_ne with hi1 | hi2
            · simp only [j, hk0', ↓reduceIte, show (⟨i.val, hi⟩ : Fin 3) = 1 from Fin.ext hi1]
              rw [pderiv_rename_eq_zero_on (f := e ∘ fL4 (ℓ 1)) h01 hB_sub,
                pderiv_rename_eq_zero_on (f := e ∘ fL4 (ℓ 1)) h01 hA_sub,
                neg_zero, mul_zero, mul_zero]
            · simp only [j, hk0', ↓reduceIte, show (⟨i.val, hi⟩ : Fin 3) = 2 from Fin.ext hi2]
              rw [pderiv_rename_eq_zero_on (f := e ∘ fL4 (ℓ 2)) h02 hB_sub,
                pderiv_rename_eq_zero_on (f := e ∘ fL4 (ℓ 2)) h02 hA_sub,
                neg_zero, mul_zero, mul_zero]
          · have hk1' : k.val = 1 := congrArg Fin.val hk1
            have hi2 : i.val = 2 := by omega
            simp only [j, hk1', show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
              show (⟨i.val, hi⟩ : Fin 3) = 2 from Fin.ext hi2]
            rw [pderiv_rename_eq_zero_on (f := e ∘ fL4 (ℓ 2)) h12 hB_sub,
              pderiv_rename_eq_zero_on (f := e ∘ fL4 (ℓ 2)) h12 hA_sub,
              neg_zero, mul_zero, mul_zero]
          · have : k.val = 2 := congrArg Fin.val hk2; omega
        · simp only [D, N, hi, ↓reduceDIte, pderiv_one, mul_zero, one_mul]
          rcases fin3_cases ⟨k.val, hk⟩ with hk0 | hk1 | hk2
          · have hk0' : k.val = 0 := congrArg Fin.val hk0
            simp only [j, hk0', ↓reduceIte]
            exact pderiv_X_of_ne (h0r (raw3 ⟨i.val - 3, by omega⟩))
          · have hk1' : k.val = 1 := congrArg Fin.val hk1
            simp only [j, hk1', show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
            exact pderiv_X_of_ne (h1r (raw3 ⟨i.val - 3, by omega⟩))
          · have hk2' : k.val = 2 := congrArg Fin.val hk2
            simp only [j, hk2', show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
            exact pderiv_X_of_ne (h2r (raw3 ⟨i.val - 3, by omega⟩))
      · have hi : ¬ i.val < 3 := by omega
        have hk0 : k.val ≠ 0 := by omega
        have hk1 : k.val ≠ 1 := by omega
        have hk2 : k.val ≠ 2 := by omega
        simp only [D, N, j, hi, hk0, hk1, hk2, ↓reduceDIte, ↓reduceIte, pderiv_one, mul_zero, one_mul]
        exact pderiv_X_of_ne fun heq ↦ by
          have := hraw3_inj heq
          have : i.val - 3 = k.val - 3 := congrArg Fin.val this
          omega
    have hraw3_bij : ∀ k : Fin 4, k ≠ q → ∃ i : Fin 3, raw3 i = k := by
      have hinj3 : Injective raw3 := fun a b h ↦ hraw3_inj (by dsimp only; rw [h])
      have hcard : (Finset.univ.image raw3).card = 3 := by
        rw [Finset.card_image_of_injective _ hinj3, Finset.card_fin]
      have hsub : Finset.univ.image raw3 ⊆ Finset.univ.erase q := fun x hx ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_erase.mpr ⟨hraw3_ne i, Finset.mem_univ _⟩
      have heq : Finset.univ.image raw3 = Finset.univ.erase q :=
        Finset.eq_of_subset_of_card_le hsub
          (by rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_fin])
      intro k hk
      have hk' : k ∈ Finset.univ.image raw3 := heq ▸ Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hk'
      exact ⟨i, hi⟩
    classical
    let rawIdx : Fin 4 → Fin 3 := fun k ↦
      if h : k ≠ q then (hraw3_bij k h).choose else 0
    have hrawIdx_spec : ∀ k : Fin 4, k ≠ q → raw3 (rawIdx k) = k := fun k hk ↦ by
      dsimp only [rawIdx]; split_ifs; exact (hraw3_bij k hk).choose_spec
    let ρ : Fin 8 → Fin 6 := fun v ↦
      if h : v.val < 4 then ⟨(rawIdx ⟨v.val, h⟩).val + 3, by omega⟩
      else if h7 : v.val < 7 then ⟨(πInv ⟨v.val - 4, by omega⟩).val, by omega⟩
      else 0
    have hρ_inj : ∀ a ∈ fin7Set.erase q8, ∀ b ∈ fin7Set.erase q8, ρ a = ρ b → a = b := by
      intro a ha b hb hab
      have haq : a ≠ q8 := (Finset.mem_erase.mp ha).1
      have ha7 : a ≠ 7 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
      have hbq : b ≠ q8 := (Finset.mem_erase.mp hb).1
      have hb7 : b ≠ 7 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
      by_cases ha4 : a.val < 4 <;> by_cases hb4 : b.val < 4
      · simp only [ρ, ha4, hb4, ↓reduceDIte, Fin.mk.injEq] at hab
        have hri : rawIdx ⟨a.val, ha4⟩ = rawIdx ⟨b.val, hb4⟩ := Fin.ext (by omega)
        have ha' : (⟨a.val, ha4⟩ : Fin 4) ≠ q := fun h ↦
          haq (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) h))
        have hb' : (⟨b.val, hb4⟩ : Fin 4) ≠ q := fun h ↦
          hbq (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) h))
        have := congrArg raw3 hri
        rw [hrawIdx_spec _ ha', hrawIdx_spec _ hb'] at this
        exact Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) this)
      · have hb7' : b.val < 7 := by omega
        simp only [ρ, ha4, hb4, hb7', ↓reduceDIte, Fin.mk.injEq] at hab
        omega
      · have ha7' : a.val < 7 := by omega
        simp only [ρ, ha4, ha7', hb4, ↓reduceDIte, Fin.mk.injEq] at hab
        omega
      · have ha7' : a.val < 7 := by omega
        have hb7' : b.val < 7 := by omega
        simp only [ρ, ha4, ha7', hb4, hb7', ↓reduceDIte, Fin.mk.injEq] at hab
        have hπInv_inj : Injective πInv := (Equiv.ofBijective π hπ_bij).symm.injective
        have := hπInv_inj (Fin.ext hab)
        have : a.val - 4 = b.val - 4 := congrArg Fin.val this
        exact Fin.ext (by omega)
    have hAeq_q : q8 ∉ Aeq.vars := notMem_vars_rename_subEqMap_self hpq8 A
    have hAeq_7 : (7 : Fin 8) ∉ Aeq.vars :=
      notMem_vars_rename_subEqMap_of_ne (by omega : (7 : Fin 8) ≠ p8) hA7
    have hAeq_sub : Aeq.vars ⊆ fin7Set.erase q8 := fun v hv' ↦ by
      rw [Finset.mem_erase]
      refine ⟨fun hvq ↦ hAeq_q (hvq ▸ hv'), ?_⟩
      rw [fin7Set, Finset.mem_erase]
      exact ⟨fun hv7 ↦ hAeq_7 (hv7 ▸ hv'), Finset.mem_univ v⟩
    have hG0 : rename ρ Aeq = 0 := by
      refine eq_zero_of_eval_triangular N D j hD6 hself6 hlow6 one_ne_zero fun z _ hDz ↦ ?_
      have hreg : ∀ s : Fin 3,
          slope (evalP R) ((initialOfCoords (z ∘ e)).lowerFace (upperLow m s)) ≠ 0 := fun s ↦ by
        have hs := hDz ⟨(πInv s).val, by omega⟩
        simp only [D, show (πInv s).val < 3 by omega, ↓reduceDIte, eval_rename] at hs
        rw [← eval_rename_fL4_slope hP (z ∘ e), eval_rename]
        simpa only [ℓ, hπ_inv, Function.comp_assoc] using hs
      have h0 : eval (z ∘ e) (upperA (evalP R) m) = 0 := by
        have := congrArg (MvPolynomial.eval z) hAm0
        rwa [eval_rename, map_zero] at this
      rw [eval_upperA hQ (z ∘ e) m hreg, mul_eq_zero] at h0
      have hU := h0.resolve_left (Finset.prod_ne_zero_iff.mpr fun s _ ↦ hreg s)
      have hA_eval : eval ((initialOfCoords (z ∘ e)).upperFace (evalP R) m) A = 0 := by
        rw [slope, evalP, evalP, eval_update_seven hP, eval_update_seven hP] at hU
        simpa [A] using hU
      have hAeq_eval : eval ((initialOfCoords (z ∘ e)).upperFace (evalP R) m) Aeq = 0 := by
        rw [← hA_eval, hAeq_def, eval_rename]
        refine congrArg (fun w ↦ MvPolynomial.eval w A) ?_
        funext v
        by_cases hvq : v = q8
        · subst hvq
          simp only [Function.comp_apply, subEqMap, update_self]
          have hp_ev := eval_upperFace_raw R (z ∘ e) m p
          have hq_ev := eval_upperFace_raw R (z ∘ e) m q
          change (initialOfCoords (z ∘ e)).upperFace (evalP R) m (Fin.castLE (by decide) p) =
            (initialOfCoords (z ∘ e)).upperFace (evalP R) m (Fin.castLE (by decide) q)
          rw [hp_ev, hq_ev, Function.comp_apply, Function.comp_apply, he_pq]
        · simp [Function.comp_apply, subEqMap, update_of_ne hvq]
      rw [← hAeq_eval, eval_rename]
      refine eval_congr_vars' Aeq fun v hv' ↦ ?_
      have hvq : v ≠ q8 := (Finset.mem_erase.mp (hAeq_sub hv')).1
      have hv7 : v ≠ 7 := (Finset.mem_erase.mp (Finset.mem_erase.mp (hAeq_sub hv')).2).1
      by_cases hv4 : v.val < 4
      · simp only [Function.comp_apply, ρ, hv4, ↓reduceDIte]
        have hvq' : (⟨v.val, hv4⟩ : Fin 4) ≠ q := fun h ↦
          hvq (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) h))
        have hraw := eval_upperFace_raw R (z ∘ e) m ⟨v.val, hv4⟩
        have hspec := hrawIdx_spec ⟨v.val, hv4⟩ hvq'
        simp only [N, D, show ¬ ((rawIdx ⟨v.val, hv4⟩).val + 3 < 3) by omega, ↓reduceDIte,
          eval_X, map_one, div_one, Nat.add_sub_cancel, Fin.eta, hspec]
        exact hraw.symm
      · have hv7' : v.val < 7 := by omega
        simp only [Function.comp_apply, ρ, hv4, hv7', ↓reduceDIte]
        set s : Fin 3 := ⟨v.val - 4, by omega⟩
        have hv_eq : v = ⟨s.val + 4, by omega⟩ := Fin.ext (by simp [s]; omega)
        rw [show (initialOfCoords (z ∘ e)).upperFace (evalP R) m v =
          (initialOfCoords (z ∘ e)).upperFace (evalP R) m ⟨s.val + 4, by omega⟩ from
          congrArg _ hv_eq, eval_upperFace_low R (z ∘ e) m s, solve]
        have hlt_s : (πInv ⟨v.val - 4, by omega⟩).val < 3 := (πInv _).isLt
        simp only [N, D, hlt_s, ↓reduceDIte, map_neg, eval_rename, ℓ, hπ_inv]
        rw [← Function.comp_assoc z e, ← eval_rename (fL4 _), ← eval_rename (fL4 _),
          eval_rename_fL4_const hP, eval_rename_fL4_slope hP]
    exact eq_zero_of_rename_eq_zero_on hρ_inj hAeq_sub hG0
  · push Not at hdep
    have hr_in : r ∈ fin7Set.erase t := by
      rw [Finset.mem_erase, fin7Set, Finset.mem_erase]
      rcases hr_pq with rfl | rfl
      · exact ⟨hpt, ⟨by omega, Finset.mem_univ _⟩⟩
      · exact ⟨hqt, ⟨by omega, Finset.mem_univ _⟩⟩
    have huniq_r : ∀ b ∈ fin7Set.erase t, (e ∘ fL4 (ℓ 2)) b = v_sp → b = r :=
      fun b hb heq ↦ hinj_sp b hb r hr_in heq
    have hQ'_t : t ∉ Q'.vars := notMem_vars_rename_subEqMap_self hst Q
    have hQ'_7 : (7 : Fin 8) ∉ Q'.vars :=
      notMem_vars_rename_subEqMap_of_ne (by omega : (7 : Fin 8) ≠ s) hQ7
    have hB'_eq : rename (subEqMap s t) B = (X p8 - X q8) * Q' := by
      have hp_st : subEqMap s t p8 = p8 := by simp [subEqMap, update_of_ne hpt]
      have hq_st : subEqMap s t q8 = q8 := by simp [subEqMap, update_of_ne hqt]
      rw [hBQ, map_mul, map_sub, rename_X, rename_X, hp_st, hq_st]
    have hB'_t : t ∉ ((X p8 - X q8) * Q').vars :=
      notMem_vars_mul (notMem_vars_sub (by simp [hpt.symm]) (by simp [hqt.symm])) hQ'_t
    have hB'_7 : (7 : Fin 8) ∉ ((X p8 - X q8) * Q').vars :=
      notMem_vars_mul (notMem_vars_sub (by simp [show (7 : Fin 8) ≠ p8 by omega])
        (by simp [show (7 : Fin 8) ≠ q8 by omega])) hQ'_7
    have hB'_sub : ((X p8 - X q8) * Q').vars ⊆ fin7Set.erase t := fun v hv' ↦ by
      rw [Finset.mem_erase]
      refine ⟨fun hvt ↦ hB'_t (hvt ▸ hv'), ?_⟩
      rw [fin7Set, Finset.mem_erase]
      exact ⟨fun hv7 ↦ hB'_7 (hv7 ▸ hv'), Finset.mem_univ v⟩
    have hpdB' : pderiv v_sp (rename (e ∘ fL4 (ℓ 2)) ((X p8 - X q8) * Q')) =
        rename (e ∘ fL4 (ℓ 2)) (pderiv r ((X p8 - X q8) * Q')) :=
      pderiv_rename_on (f := e ∘ fL4 (ℓ 2)) huniq_r hB'_sub
    have hpdA' : pderiv v_sp (rename (e ∘ fL4 (ℓ 2)) A') =
        rename (e ∘ fL4 (ℓ 2)) (pderiv r A') :=
      pderiv_rename_on (f := e ∘ fL4 (ℓ 2)) huniq_r hA'_sub
    have hdep' : rename (e ∘ fL4 (ℓ 2)) (A' * pderiv r ((X p8 - X q8) * Q') -
        (X p8 - X q8) * Q' * pderiv r A') = 0 := by
      rw [map_sub, map_mul (rename (e ∘ fL4 (ℓ 2))), map_mul (rename (e ∘ fL4 (ℓ 2))),
        ← hpdB', ← hpdA', ← hB'_eq, ← hsp_eq B, ← hsp_eq A]
      simp only [N_sp, D_sp, map_neg] at hdep
      linear_combination -hdep
    have hdiff_sub : (A' * pderiv r ((X p8 - X q8) * Q') -
        (X p8 - X q8) * Q' * pderiv r A').vars ⊆ fin7Set.erase t := fun v hv' ↦ by
      rw [Finset.mem_erase]
      refine ⟨fun hvt ↦ ?_, ?_⟩
      · subst hvt
        exact notMem_vars_sub (notMem_vars_mul hA'_t (notMem_vars_pderiv hB'_t))
          (notMem_vars_mul hB'_t (notMem_vars_pderiv hA'_t)) hv'
      · rw [fin7Set, Finset.mem_erase]
        refine ⟨fun hv7 ↦ ?_, Finset.mem_univ v⟩
        subst hv7
        exact notMem_vars_sub (notMem_vars_mul hA'_7 (notMem_vars_pderiv hB'_7))
          (notMem_vars_mul hB'_7 (notMem_vars_pderiv hA'_7)) hv'
    have hid : A' * pderiv r ((X p8 - X q8) * Q') = (X p8 - X q8) * Q' * pderiv r A' :=
      sub_eq_zero.mp (eq_zero_of_rename_eq_zero_on hinj_sp hdiff_sub hdep')
    have hpQ' : p8 ∉ Q'.vars := notMem_vars_rename_subEqMap_of_ne hps hpQ
    have hqQ' : q8 ∉ Q'.vars := notMem_vars_rename_subEqMap_of_ne hqs hqQ
    rcases hr_pq with rfl | rfl
    · have hA'deg : A'.degreeOf p8 ≤ 1 := degreeOf_rename_subEqMap_le_one hps hpt (hA_MA p8)
      obtain ⟨a₁, a₀, ha₁, ha₀, hA'eq⟩ := aff_of_degreeOf_le hA'deg
      have hpQ0 : pderiv p8 Q' = 0 := pderiv_eq_zero_of_notMem_vars hpQ'
      have hpA' : pderiv p8 A' = a₁ := by
        rw [hA'eq, map_add, Derivation.leibniz, pderiv_X_self, pderiv_eq_zero_of_notMem_vars ha₁,
          pderiv_eq_zero_of_notMem_vars ha₀]
        simp
      have hpN : pderiv p8 ((X p8 - X q8) * Q') = Q' := by
        rw [Derivation.leibniz, map_sub, pderiv_X_self, pderiv_X_of_ne hpq8.symm, hpQ0]
        simp
      rw [hpN, hpA'] at hid
      have hfac : Q' * (X q8 * a₁ + a₀) = 0 := by
        rw [hA'eq] at hid
        linear_combination hid
      rcases mul_eq_zero.mp hfac with hQ'0 | hA'q0
      · left; exact (rename_subEqMap_eq_zero_iff_dvd s t Q).mp hQ'0
      · right
        rw [← rename_subEqMap_eq_zero_iff_dvd, rename_subEqMap_comm hps hpt hqs hqt, ← hA'def]
        have hqp : rename (subEqMap q8 p8) A' = 0 := by
          rw [hA'eq, map_add, map_mul, rename_X, rename_subEqMap_of_notMem_vars ha₁,
            rename_subEqMap_of_notMem_vars ha₀]
          have hsub : subEqMap q8 p8 p8 = q8 := by simp [subEqMap]
          rw [hsub]
          exact hA'q0
        have hdvd : (X p8 - X q8) ∣ A' := by
          obtain ⟨u, hu⟩ := (rename_subEqMap_eq_zero_iff_dvd q8 p8 A').mp hqp
          exact ⟨-u, by linear_combination hu⟩
        exact (rename_subEqMap_eq_zero_iff_dvd p8 q8 A').mpr hdvd
    · have hA'deg : A'.degreeOf q8 ≤ 1 := degreeOf_rename_subEqMap_le_one hqs hqt (hA_MA q8)
      obtain ⟨a₁, a₀, ha₁, ha₀, hA'eq⟩ := aff_of_degreeOf_le hA'deg
      have hqQ0 : pderiv q8 Q' = 0 := pderiv_eq_zero_of_notMem_vars hqQ'
      have hqA' : pderiv q8 A' = a₁ := by
        rw [hA'eq, map_add, Derivation.leibniz, pderiv_X_self, pderiv_eq_zero_of_notMem_vars ha₁,
          pderiv_eq_zero_of_notMem_vars ha₀]
        simp
      have hqN : pderiv q8 ((X p8 - X q8) * Q') = -Q' := by
        rw [Derivation.leibniz, map_sub, pderiv_X_of_ne hpq8, pderiv_X_self, hqQ0]
        simp
      rw [hqN, hqA'] at hid
      have hfac : Q' * (X p8 * a₁ + a₀) = 0 := by
        rw [hA'eq] at hid
        linear_combination -hid
      rcases mul_eq_zero.mp hfac with hQ'0 | hA'p0
      · left; exact (rename_subEqMap_eq_zero_iff_dvd s t Q).mp hQ'0
      · right
        rw [← rename_subEqMap_eq_zero_iff_dvd, rename_subEqMap_comm hps hpt hqs hqt, ← hA'def]
        rw [hA'eq, map_add, map_mul, rename_X, rename_subEqMap_of_notMem_vars ha₁,
          rename_subEqMap_of_notMem_vars ha₀]
        have hsub : subEqMap p8 q8 q8 = p8 := by simp [subEqMap]
        rw [hsub]
        exact hA'p0

/-! ## 5. The three singleton difference factors at `y₀ = 0` -/

/-- Helper: combine the three pair dichotomies `(4,5)`, `(4,6)`, `(5,6)` into a contradiction. -/
private theorem false_of_three_dichotomies {p q : Fin 8} (hpq : p ≠ q)
    (hp4 : p.val < 4) (hq4 : q.val < 4)
    {R : MvPolynomial (Fin 8) K} (hR : GoodRule R)
    {Q : MvPolynomial (Fin 8) K} (hBQ : zs 7 R = (X p - X q) * Q)
    (h45 : (X 4 - X 5) ∣ Q ∨ (X 4 - X 5) ∣ rename (subEqMap p q) (pderiv 7 R))
    (h46 : (X 4 - X 6) ∣ Q ∨ (X 4 - X 6) ∣ rename (subEqMap p q) (pderiv 7 R))
    (h56 : (X 5 - X 6) ∣ Q ∨ (X 5 - X 6) ∣ rename (subEqMap p q) (pderiv 7 R)) : False := by
  have hB0 : zs 7 R ≠ 0 := zs_seven_ne_zero_of_goodRule hR
  have hQ0 : Q ≠ 0 := fun h ↦ hB0 (by rw [hBQ, h, mul_zero])
  have hB_MA : PolyMA (zs 7 R) := fun v ↦ by
    by_cases hv7 : v = 7
    · subst hv7; rw [degreeOf_eq_zero_of_notMem (notMem_vars_zs_self 7 R)]; exact Nat.zero_le 1
    · exact (aff_zs (Ne.symm hv7) (aff_of_degreeOf_le (hR.1 v))).degreeOf_le
  obtain ⟨_, _, hQ_deg⟩ := quot_props_of_mul_X_sub_X hpq (hB_MA p) (hB_MA q) hBQ hQ0
  have hA_MA : PolyMA (pderiv 7 R) := fun v ↦ by
    by_cases hv7 : v = 7
    · subst hv7
      rw [degreeOf_eq_zero_of_notMem (aff_of_degreeOf_le (hR.1 7)).eq.2]; exact Nat.zero_le 1
    · exact (aff_pderiv 7 (aff_of_degreeOf_le (hR.1 v))).degreeOf_le
  set Aeq := rename (subEqMap p q) (pderiv 7 R)
  have hAeq_ne : Aeq ≠ 0 := fun h0 ↦
    not_dvd_pderiv_seven_of_dvd_zs_seven hpq hR ⟨Q, hBQ⟩
      ((rename_subEqMap_eq_zero_iff_dvd p q _).mp h0)
  have hAeq4 : Aeq.degreeOf 4 ≤ 1 :=
    degreeOf_rename_subEqMap_le_one (by omega) (by omega) (hA_MA 4)
  have hAeq5 : Aeq.degreeOf 5 ≤ 1 :=
    degreeOf_rename_subEqMap_le_one (by omega) (by omega) (hA_MA 5)
  have hAeq6 : Aeq.degreeOf 6 ≤ 1 :=
    degreeOf_rename_subEqMap_le_one (by omega) (by omega) (hA_MA 6)
  have hQ4 : Q.degreeOf 4 ≤ 1 := (hQ_deg 4).trans (hB_MA 4)
  have hQ5 : Q.degreeOf 5 ≤ 1 := (hQ_deg 5).trans (hB_MA 5)
  have hQ6 : Q.degreeOf 6 ≤ 1 := (hQ_deg 6).trans (hB_MA 6)
  rcases h45 with hQ45 | hA45 <;> rcases h46 with hQ46 | hA46 <;> rcases h56 with hQ56 | hA56
  · exact hQ0 (eq_zero_of_dvd_two_pair_diffs hQ4 hQ5 hQ6 (Or.inl ⟨hQ45, hQ46⟩))
  · exact hQ0 (eq_zero_of_dvd_two_pair_diffs hQ4 hQ5 hQ6 (Or.inl ⟨hQ45, hQ46⟩))
  · exact hQ0 (eq_zero_of_dvd_two_pair_diffs hQ4 hQ5 hQ6 (Or.inr (Or.inl ⟨hQ45, hQ56⟩)))
  · exact hAeq_ne (eq_zero_of_dvd_two_pair_diffs hAeq4 hAeq5 hAeq6 (Or.inr (Or.inr ⟨hA46, hA56⟩)))
  · exact hQ0 (eq_zero_of_dvd_two_pair_diffs hQ4 hQ5 hQ6 (Or.inr (Or.inr ⟨hQ46, hQ56⟩)))
  · exact hAeq_ne (eq_zero_of_dvd_two_pair_diffs hAeq4 hAeq5 hAeq6 (Or.inr (Or.inl ⟨hA45, hA56⟩)))
  · exact hAeq_ne (eq_zero_of_dvd_two_pair_diffs hAeq4 hAeq5 hAeq6 (Or.inl ⟨hA45, hA46⟩))
  · exact hAeq_ne (eq_zero_of_dvd_two_pair_diffs hAeq4 hAeq5 hAeq6 (Or.inl ⟨hA45, hA46⟩))

/-- **Table 1 (`(p, q) = (2, 3)`)**: `¬ ((X 2 - X 3) ∣ zs 7 R)` for any `GoodRule R`. -/
theorem not_dvd_X2_sub_X3_zs_seven [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : GoodRule R) :
    ¬ ((X 2 - X 3) ∣ zs 7 R) := by
  rintro ⟨Q, hBQ⟩
  have hQ0 : Q ≠ 0 := fun h ↦ zs_seven_ne_zero_of_goodRule hR (by rw [hBQ, h, mul_zero])
  -- Row 1: `H₁ = {8 = 9}`, `m = 1`, `m_dom = 0`, `(s, t) = (4, 5)`
  have hdom1 : rename (update id 9 8) (upperB (evalP R) 0) ≠ 0 :=
    rename_upperB_ne_zero_of_triangular hR (update id 9 8) 0 ![2, 1, 0] (by decide) ![6, 3, 3]
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h45 := dvd_Q_or_dvd_Aeq_on_hyperplane hR (p := 2) (q := 3) (by decide)
    hBQ hQ0 (update id 9 8) 1 0 hdom1 (by decide) (s := 4) (t := 5) (by decide) (by decide) (by decide)
    ![0, 1, 2] (by decide) 5 5 3 (by decide) (by decide) (Or.inr rfl)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ![0, 1, 2] (by decide) (by decide)
  -- Row 2: `H₂ = {8 = 10}`, `m = 2`, `m_dom = 0`, `(s, t) = (4, 6)`
  have hdom2 : rename (update id 10 8) (upperB (evalP R) 0) ≠ 0 :=
    rename_upperB_ne_zero_of_triangular hR (update id 10 8) 0 ![1, 2, 0] (by decide) ![6, 3, 2]
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h46 := dvd_Q_or_dvd_Aeq_on_hyperplane hR (p := 2) (q := 3) (by decide)
    hBQ hQ0 (update id 10 8) 2 0 hdom2 (by decide) (s := 4) (t := 6) (by decide) (by decide) (by decide)
    ![0, 1, 2] (by decide) 4 5 3 (by decide) (by decide) (Or.inr rfl)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ![0, 1, 2] (by decide) (by decide)
  -- Row 3: `H₃ = {9 = 10}`, `m = 3`, `m_dom = 0`, `(s, t) = (5, 6)`
  have hdom3 : rename (update id 10 9) (upperB (evalP R) 0) ≠ 0 :=
    rename_upperB_ne_zero_of_triangular hR (update id 10 9) 0 ![0, 2, 1] (by decide) ![6, 2, 2]
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h56 := dvd_Q_or_dvd_Aeq_on_hyperplane hR (p := 2) (q := 3) (by decide)
    hBQ hQ0 (update id 10 9) 3 0 hdom3 (by decide) (s := 5) (t := 6) (by decide) (by decide) (by decide)
    ![0, 1, 2] (by decide) 4 4 2 (by decide) (by decide) (Or.inl rfl)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ![0, 1, 2] (by decide) (by decide)
  exact false_of_three_dichotomies (by decide) (by decide) (by decide) hR hBQ h45 h46 h56

/-- **Table 2 (`(p, q) = (1, 3)`)**: `¬ ((X 1 - X 3) ∣ zs 7 R)` for any `GoodRule R`. -/
theorem not_dvd_X1_sub_X3_zs_seven [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : GoodRule R) :
    ¬ ((X 1 - X 3) ∣ zs 7 R) := by
  rintro ⟨Q, hBQ⟩
  have hQ0 : Q ≠ 0 := fun h ↦ zs_seven_ne_zero_of_goodRule hR (by rw [hBQ, h, mul_zero])
  -- Row 1: `H = {5 = 7}`, `m = 0`, `m_dom = 2`, `(s, t) = (4, 5)`
  have hdom1 : rename (update id 7 5) (upperB (evalP R) 2) ≠ 0 :=
    rename_upperB_ne_zero_of_triangular hR (update id 7 5) 2 ![2, 1, 0] (by decide) ![5, 3, 2]
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h45 := dvd_Q_or_dvd_Aeq_on_hyperplane hR (p := 1) (q := 3) (by decide)
    hBQ hQ0 (update id 7 5) 0 2 hdom1 (by decide) (s := 4) (t := 5) (by decide) (by decide) (by decide)
    ![0, 2, 1] (by decide) 6 6 3 (by decide) (by decide) (Or.inr rfl)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ![0, 1, 2] (by decide) (by decide)
  -- Row 2: `H = {5 = 9}`, `m = 1`, `m_dom = 2`, `(s, t) = (4, 6)`
  have hdom2 : rename (update id 9 5) (upperB (evalP R) 2) ≠ 0 :=
    rename_upperB_ne_zero_of_triangular hR (update id 9 5) 2 ![1, 2, 0] (by decide) ![5, 3, 1]
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h46 := dvd_Q_or_dvd_Aeq_on_hyperplane hR (p := 1) (q := 3) (by decide)
    hBQ hQ0 (update id 9 5) 1 2 hdom2 (by decide) (s := 4) (t := 6) (by decide) (by decide) (by decide)
    ![0, 2, 1] (by decide) 5 6 3 (by decide) (by decide) (Or.inr rfl)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ![0, 1, 2] (by decide) (by decide)
  -- Row 3: `H = {7 = 10}`, `m = 3`, `m_dom = 1`, `(s, t) = (5, 6)`
  have hdom3 : rename (update id 10 7) (upperB (evalP R) 1) ≠ 0 :=
    rename_upperB_ne_zero_of_triangular hR (update id 10 7) 1 ![0, 2, 1] (by decide) ![5, 2, 1]
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h56 := dvd_Q_or_dvd_Aeq_on_hyperplane hR (p := 1) (q := 3) (by decide)
    hBQ hQ0 (update id 10 7) 3 1 hdom3 (by decide) (s := 5) (t := 6) (by decide) (by decide) (by decide)
    ![0, 2, 1] (by decide) 4 4 1 (by decide) (by decide) (Or.inl rfl)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ![0, 1, 2] (by decide) (by decide)
  exact false_of_three_dichotomies (by decide) (by decide) (by decide) hR hBQ h45 h46 h56

private theorem rename_gen2_zs_seven (R : MvPolynomial (Fin 8) K) :
    rename (Symmetry.gen 2) (zs 7 R) = zs 7 (rename (Symmetry.gen 2) R) := by
  change rename (Symmetry.gen 2) (aeval (update X 7 0) R) =
    aeval (update X 7 0) (rename (Symmetry.gen 2) R)
  induction R using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp, aeval_X, rename_X, aeval_X]
    congr 1
    fin_cases k <;> simp [Symmetry.gen, Symmetry.genFun, update]

/-- **Reversal case (`(p, q) = (1, 2)`)**: `¬ ((X 1 - X 2) ∣ zs 7 R)` for any `GoodRule R`,
via the proved cube order reversal `Symmetry.gen 2 = ![0, 3, 2, 1, 6, 5, 4, 7]`. -/
theorem not_dvd_X1_sub_X2_zs_seven [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : GoodRule R) :
    ¬ ((X 1 - X 2) ∣ zs 7 R) := by
  intro hdvd
  set R' := rename (Symmetry.gen 2) R
  have hPM' : PolyMA R' := fun v ↦ by
    have hd := degreeOf_rename_of_injective (p := R) (Symmetry.gen 2).injective (Symmetry.gen 2 v)
    rw [show Symmetry.gen 2 (Symmetry.gen 2 v) = v from Symmetry.genFun_genFun 2 v] at hd
    rw [hd]; exact hR.1 _
  have hR' : GoodRule R' :=
    ⟨hPM', (irreducible_rename_iff R).mpr hR.2.1, vars_rename_eq_univ R hR.2.2.1,
      (genericAgree_rename_iff R).mpr hR.2.2.2⟩
  obtain ⟨Q, hQ⟩ := hdvd
  have hdvd' : (X 2 - X 3) ∣ zs 7 R' := by
    refine ⟨-rename (Symmetry.gen 2) Q, ?_⟩
    rw [← rename_gen2_zs_seven R, hQ, map_mul, map_sub, rename_X, rename_X]
    have h1 : Symmetry.gen 2 1 = 3 := by
      rw [show Symmetry.gen 2 1 = _ from congrFun reversal_values 1]; rfl
    have h2 : Symmetry.gen 2 2 = 2 := by
      rw [show Symmetry.gen 2 2 = _ from congrFun reversal_values 2]; rfl
    rw [h1, h2]
    ring
  exact not_dvd_X2_sub_X3_zs_seven hR' hdvd'

/-! ## 6. General `y₀ : K` via common translation and factor-free exclusion -/

private theorem aeval_transl_evalAtExit (R : MvPolynomial (Fin 8) K) (y₀ : K) :
    aeval (transl y₀) (evalAtExit R y₀) = zs 7 (aeval (transl y₀) R) := by
  change aeval (transl y₀) (aeval (update X 7 (C y₀)) R) =
    aeval (update X 7 0) (aeval (transl y₀) R)
  induction R using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp, aeval_X, aeval_X]
    congr 1
    by_cases hk : k = 7
    · subst hk; simp [transl]
    · simp [transl, update_of_ne hk]

/-- **Tower Lemma 111.1 (no singleton difference factor)**: for `[Field K] [CharZero K]`,
any `GoodRule R`, and any `y₀ : K`, none of `X 1 - X 2`, `X 1 - X 3`, `X 2 - X 3` divides
`evalAtExit R y₀`. -/
theorem noSingletonDiffFactor_of_goodRule [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hR : GoodRule R) (y₀ : K) : NoSingletonDiffFactor (evalAtExit R y₀) := by
  set R' := aeval (transl y₀) R
  have hR' : GoodRule R' := goodRule_aeval_transl hR y₀
  have htrans : ∀ (i j : Fin 8), (X i - X j) ∣ evalAtExit R y₀ → (X i - X j) ∣ zs 7 R' := by
    intro i j ⟨Q, hQ⟩
    refine ⟨aeval (transl y₀) Q, ?_⟩
    rw [← aeval_transl_evalAtExit, hQ, map_mul, map_sub, aeval_X, aeval_X]
    simp only [transl]
    ring
  refine ⟨fun h ↦ not_dvd_X1_sub_X2_zs_seven hR' (htrans 1 2 h),
    fun h ↦ not_dvd_X1_sub_X3_zs_seven hR' (htrans 1 3 h),
    fun h ↦ not_dvd_X2_sub_X3_zs_seven hR' (htrans 2 3 h)⟩

/-- **Factor-free constant-exit zero-gradient exclusion**:
eliminates `NoSingletonDiffFactor (evalAtExit R y₀)` from
`O2ResidualWeightedNormal.false_of_constantExit_zeroGrad_of_noDiffFactor`.
For `[Field K] [CharZero K]` and a `GoodRule R` with constant exit `y₀`, nonzero lower level
pivot, doubly singular upper pivot, and vanishing six lower level gradients, the generic Hessian
normal form cannot satisfy `FlatnessCubicsZero`. -/
theorem false_of_goodRule_constantExit_zeroGrad_flatnessCubicsZero [CharZero K]
    {R : MvPolynomial (Fin 8) K} (hR : GoodRule R)
    {y₀ : K} (hLP : HasLowerPivotNonzero R) (hUp : HasDoublySingularUpperPivot R y₀)
    (hZG : HasConstantExitZeroGrad R y₀)
    (hcub : ∀ F₀ : Fin 2 → Fin 2 → MvPolynomial (Fin 3) K,
      (∀ a b v, (F₀ a b).degreeOf v ≤ 1) → evalAtExit R y₀ = w2Poly3 F₀ →
      FlatnessCubicsZero (genCoeff (F₀ 0 0)) (genCoeff (F₀ 0 1))
        (genCoeff (F₀ 1 0)) (genCoeff (F₀ 1 1))) : False :=
  false_of_constantExit_zeroGrad_of_noDiffFactor hR.1 hR.2.1 (hR.2.2.1 ▸ Finset.mem_univ 7)
    hR.2.2.2 hLP hUp hZG (noSingletonDiffFactor_of_goodRule hR y₀) hcub

end

end IntegrableSystems.CubeType.O2ResidualWeightedFactors
